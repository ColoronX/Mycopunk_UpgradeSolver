use core::ptr;

const MAX_SHAPE_CELLS: usize = 32;
const MAX_CELLS: usize = 4096;
const MAX_SHAPES: usize = 4096;
const MAX_ROWS: usize = 4_000_000;
const MAX_NODES: usize = 22_000_000;
const MAX_SOLUTIONS: usize = 200;
const MAX_TASKS: usize = 8192;

const AXIAL_DIRS: [(i32, i32); 6] = [(1, 0), (1, -1), (0, -1), (-1, 0), (-1, 1), (0, 1)];

#[derive(Clone, Copy, PartialEq, Eq)]
struct Axial {
    q: i32,
    r: i32,
}

#[inline(always)]
fn axial_lt(a: Axial, b: Axial) -> bool {
    a.q < b.q || (a.q == b.q && a.r < b.r)
}

#[inline(always)]
fn oddq_to_axial(col: i32, row: i32) -> Axial {
    Axial {
        q: col,
        r: row - (col + (col & 1)) / 2,
    }
}

#[inline(always)]
fn axial_to_oddq(a: Axial) -> (i32, i32) {
    (a.q, a.r + (a.q + (a.q & 1)) / 2)
}

#[inline(always)]
fn rotate_axial(a: Axial) -> Axial {
    Axial {
        q: -a.r,
        r: a.q + a.r,
    }
}

fn normalize_and_sort_axial(src: &[Axial], dst: &mut [Axial; MAX_SHAPE_CELLS], n: usize) {
    let mut min_a = src[0];
    for i in 1..n {
        if axial_lt(src[i], min_a) {
            min_a = src[i];
        }
    }
    for i in 0..n {
        dst[i] = Axial {
            q: src[i].q - min_a.q,
            r: src[i].r - min_a.r,
        };
    }
    for i in 1..n {
        let key = dst[i];
        let mut j = i;
        while j > 0 && axial_lt(key, dst[j - 1]) {
            dst[j] = dst[j - 1];
            j -= 1;
        }
        dst[j] = key;
    }
}

fn axial_list_lt(a: &[Axial; MAX_SHAPE_CELLS], b: &[Axial; MAX_SHAPE_CELLS], n: usize) -> bool {
    for i in 0..n {
        if a[i] != b[i] {
            return axial_lt(a[i], b[i]);
        }
    }
    false
}

fn axial_list_eq(a: &[Axial; MAX_SHAPE_CELLS], b: &[Axial; MAX_SHAPE_CELLS], n: usize) -> bool {
    for i in 0..n {
        if a[i] != b[i] {
            return false;
        }
    }
    true
}

fn luby(i: u32) -> u32 {
    let mut k = 1u32;
    let mut size = 1u32;
    while size < i {
        k += 1;
        size = (1u32 << k) - 1;
    }
    if i == size {
        1u32 << (k - 1)
    } else {
        luby(i - (1u32 << (k - 1)) + 1)
    }
}

#[inline(always)]
fn xorshift64(state: &mut u64) -> u64 {
    let mut x = *state;
    if x == 0 {
        x = 0x9E37_79B9_7F4A_7C15;
    }
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *state = x;
    x
}

#[derive(Clone, Copy)]
struct Task {
    col0: u16,
    col1: u16,       // 0 = depth-1 task
    skip_count: u16, // >0 only when col0 is a multi-copy type column
    row0: u32,
    row1: u32,
}

#[derive(Clone, Copy)]
struct ShapeSpec {
    prism: bool,
    no_edge: bool,
    adj_to: i16,
    has_adj: bool,
    n_cells: u8,
    rot_count: u8,
    rots: [[Axial; MAX_SHAPE_CELLS]; 6],
}

impl ShapeSpec {
    const EMPTY: Self = Self {
        prism: false,
        no_edge: false,
        adj_to: -1,
        has_adj: false,
        n_cells: 0,
        rot_count: 0,
        rots: [[Axial { q: 0, r: 0 }; MAX_SHAPE_CELLS]; 6],
    };

    fn is_same_type(&self, other: &Self) -> bool {
        if self.has_adj || other.has_adj {
            return false;
        }
        if self.prism != other.prism
            || self.no_edge != other.no_edge
            || self.n_cells != other.n_cells
            || self.rot_count != other.rot_count
        {
            return false;
        }
        let nc = self.n_cells as usize;
        for r in 0..(self.rot_count as usize) {
            if !axial_list_eq(&self.rots[r], &other.rots[r], nc) {
                return false;
            }
        }
        true
    }
}

struct DlxSolver {
    // Column headers (0 = root, 1..=num_types = shape types, num_types+1..=num_cols = board cells)
    h_l: Vec<u16>,
    h_r: Vec<u16>,
    col_size: Vec<u32>,

    // Row-contiguous DLX data nodes (Struct-of-Arrays)
    u: Vec<u32>,
    d: Vec<u32>,
    row: Vec<u32>,
    col: Vec<u16>,
    row_start: Vec<u32>,
    row_type: Vec<u16>,

    // Stacks for hide_row/unhide_row and column row snapshots
    hide_stack: Vec<u32>,
    iter_buf: Vec<u32>,

    // Shape-type metadata
    need: Vec<u16>,
    type_size: Vec<u16>,
    type_is_prism: Vec<bool>,
    type_member_start: Vec<u16>,
    type_members: Vec<u16>,
    shape_to_type: Vec<u16>,

    // Symmetric adjacency CSR graph on type indices
    adj_start: Vec<u16>,
    adj_list: Vec<u16>,
    has_adj: bool,

    // Hex neighbor CSR graph on board cells
    nbr_start: Vec<u32>,
    nbr_list: Vec<u16>,

    // Scratch arrays for adj_to stamping & prism BFS
    stamp: Vec<u32>,
    cur_stamp: u32,
    is_occupied: Vec<u8>,
    is_prism_cell: Vec<u8>,
    bfs_seen: Vec<u32>,
    bfs_stamp: u32,
    bfs_queue: Vec<u16>,

    // Problem dimensions & counts
    prepared: bool,
    total_cells: usize,
    shape_count: usize,
    num_types: usize,
    num_cols: usize,
    row_count: usize,
    node_count: usize,
    total_req: u32,
    total_prisms: u16,
    total_prism_area: u32,

    // Dynamic search state
    rem_shapes: usize,
    rem_req: u32,
    empty_cells: u32,
    placed_prisms: u16,
    placed_prism_cells: u32,
    rem_prism_area: u32,
    chosen_rows: Vec<u32>,

    // Solutions (flat: sol_count * shape_count) & task list
    sol_rows: Vec<u32>,
    sol_count: usize,
    max_sols: usize,
    tasks: Vec<Task>,

    // Search telemetry & randomized portfolio controls
    nodes: u64,
    budget_limit: u64,
    aborted: bool,
    randomized: bool,
    rng: u64,

    // Setup scratch
    specs: Vec<ShapeSpec>,
}

impl DlxSolver {
    fn new() -> Self {
        Self {
            h_l: Vec::new(),
            h_r: Vec::new(),
            col_size: Vec::new(),
            u: Vec::new(),
            d: Vec::new(),
            row: Vec::new(),
            col: Vec::new(),
            row_start: Vec::new(),
            row_type: Vec::new(),
            hide_stack: Vec::new(),
            iter_buf: Vec::new(),
            need: Vec::new(),
            type_size: Vec::new(),
            type_is_prism: Vec::new(),
            type_member_start: Vec::new(),
            type_members: Vec::new(),
            shape_to_type: Vec::new(),
            adj_start: Vec::new(),
            adj_list: Vec::new(),
            has_adj: false,
            nbr_start: Vec::new(),
            nbr_list: Vec::new(),
            stamp: Vec::new(),
            cur_stamp: 0,
            is_occupied: Vec::new(),
            is_prism_cell: Vec::new(),
            bfs_seen: Vec::new(),
            bfs_stamp: 0,
            bfs_queue: Vec::new(),
            prepared: false,
            total_cells: 0,
            shape_count: 0,
            num_types: 0,
            num_cols: 0,
            row_count: 0,
            node_count: 0,
            total_req: 0,
            total_prisms: 0,
            total_prism_area: 0,
            rem_shapes: 0,
            rem_req: 0,
            empty_cells: 0,
            placed_prisms: 0,
            placed_prism_cells: 0,
            rem_prism_area: 0,
            chosen_rows: Vec::new(),
            sol_rows: Vec::new(),
            sol_count: 0,
            max_sols: 0,
            tasks: Vec::new(),
            nodes: 0,
            budget_limit: 0,
            aborted: false,
            randomized: false,
            rng: 0,
            specs: Vec::new(),
        }
    }

    #[inline(always)]
    fn cell_col(&self, cell: usize) -> usize {
        self.num_types + 1 + cell
    }

    #[inline(always)]
    fn col_to_cell(&self, col: usize) -> usize {
        col - (self.num_types + 1)
    }

    #[inline(always)]
    fn append_node(&mut self, col: usize, row: usize) -> bool {
        if self.node_count >= MAX_NODES {
            return false;
        }
        let idx = self.node_count;
        self.node_count += 1;
        let last = self.u[col] as usize;
        self.u.push(last as u32);
        self.d.push(col as u32);
        self.col.push(col as u16);
        self.row.push(row as u32);
        self.d[last] = idx as u32;
        self.u[col] = idx as u32;
        self.col_size[col] += 1;
        true
    }

    #[inline(always)]
    fn cover(&mut self, c: usize) {
        unsafe {
            let r = *self.h_r.get_unchecked(c) as usize;
            let l = *self.h_l.get_unchecked(c) as usize;
            *self.h_r.get_unchecked_mut(l) = r as u16;
            *self.h_l.get_unchecked_mut(r) = l as u16;

            let mut i = *self.d.get_unchecked(c) as usize;
            while i != c {
                let rw = *self.row.get_unchecked(i) as usize;
                let rs = *self.row_start.get_unchecked(rw) as usize;
                let re = *self.row_start.get_unchecked(rw + 1) as usize;
                for j in rs..re {
                    if j == i {
                        continue;
                    }
                    let uj = *self.u.get_unchecked(j) as usize;
                    let dj = *self.d.get_unchecked(j) as usize;
                    *self.d.get_unchecked_mut(uj) = dj as u32;
                    *self.u.get_unchecked_mut(dj) = uj as u32;
                    let cj = *self.col.get_unchecked(j) as usize;
                    *self.col_size.get_unchecked_mut(cj) -= 1;
                }
                i = *self.d.get_unchecked(i) as usize;
            }
        }
    }

    #[inline(always)]
    fn uncover(&mut self, c: usize) {
        unsafe {
            let mut i = *self.u.get_unchecked(c) as usize;
            while i != c {
                let rw = *self.row.get_unchecked(i) as usize;
                let rs = *self.row_start.get_unchecked(rw) as usize;
                let re = *self.row_start.get_unchecked(rw + 1) as usize;
                let mut j = re;
                while j > rs {
                    j -= 1;
                    if j == i {
                        continue;
                    }
                    let uj = *self.u.get_unchecked(j) as usize;
                    let dj = *self.d.get_unchecked(j) as usize;
                    let cj = *self.col.get_unchecked(j) as usize;
                    *self.col_size.get_unchecked_mut(cj) += 1;
                    *self.d.get_unchecked_mut(uj) = j as u32;
                    *self.u.get_unchecked_mut(dj) = j as u32;
                }
                i = *self.u.get_unchecked(i) as usize;
            }

            let r = *self.h_r.get_unchecked(c) as usize;
            let l = *self.h_l.get_unchecked(c) as usize;
            *self.h_r.get_unchecked_mut(l) = c as u16;
            *self.h_l.get_unchecked_mut(r) = c as u16;
        }
    }

    #[inline(always)]
    fn hide_row(&mut self, rw: usize) {
        unsafe {
            let rs = *self.row_start.get_unchecked(rw) as usize;
            let re = *self.row_start.get_unchecked(rw + 1) as usize;
            for j in rs..re {
                let uj = *self.u.get_unchecked(j) as usize;
                let dj = *self.d.get_unchecked(j) as usize;
                *self.d.get_unchecked_mut(uj) = dj as u32;
                *self.u.get_unchecked_mut(dj) = uj as u32;
                let cj = *self.col.get_unchecked(j) as usize;
                *self.col_size.get_unchecked_mut(cj) -= 1;
            }
        }
        self.hide_stack.push(rw as u32);
    }

    #[inline(always)]
    fn unhide_to(&mut self, mark: usize) {
        while self.hide_stack.len() > mark {
            let rw = self.hide_stack.pop().unwrap() as usize;
            unsafe {
                let rs = *self.row_start.get_unchecked(rw) as usize;
                let re = *self.row_start.get_unchecked(rw + 1) as usize;
                let mut j = re;
                while j > rs {
                    j -= 1;
                    let uj = *self.u.get_unchecked(j) as usize;
                    let dj = *self.d.get_unchecked(j) as usize;
                    let cj = *self.col.get_unchecked(j) as usize;
                    *self.col_size.get_unchecked_mut(cj) += 1;
                    *self.d.get_unchecked_mut(uj) = j as u32;
                    *self.u.get_unchecked_mut(dj) = j as u32;
                }
            }
        }
    }

    fn check_prisms(&mut self, all_placed: bool) -> bool {
        let mut start = usize::MAX;
        for c in 0..self.total_cells {
            if self.is_prism_cell[c] != 0 {
                start = c;
                break;
            }
        }
        if start == usize::MAX {
            return true;
        }

        self.bfs_stamp = self.bfs_stamp.wrapping_add(1);
        if self.bfs_stamp == 0 {
            self.bfs_seen.fill(0);
            self.bfs_stamp = 1;
        }
        let mark = self.bfs_stamp;

        let mut head = 0usize;
        let mut tail = 0usize;
        self.bfs_seen[start] = mark;
        self.bfs_queue[tail] = start as u16;
        tail += 1;

        let mut seen_prism = 1u32;
        let mut seen_empty = 0u32;

        while head < tail {
            let cur = self.bfs_queue[head] as usize;
            head += 1;
            let ns = self.nbr_start[cur] as usize;
            let ne = self.nbr_start[cur + 1] as usize;
            for idx in ns..ne {
                let nb = self.nbr_list[idx] as usize;
                if self.bfs_seen[nb] == mark {
                    continue;
                }
                if self.is_prism_cell[nb] != 0 {
                    self.bfs_seen[nb] = mark;
                    self.bfs_queue[tail] = nb as u16;
                    tail += 1;
                    seen_prism += 1;
                } else if !all_placed && self.is_occupied[nb] == 0 {
                    self.bfs_seen[nb] = mark;
                    self.bfs_queue[tail] = nb as u16;
                    tail += 1;
                    seen_empty += 1;
                }
            }
        }

        if seen_prism < self.placed_prism_cells {
            return false;
        }
        if !all_placed && seen_empty < self.rem_prism_area {
            return false;
        }
        true
    }

    fn apply_adj_forward_check(&mut self, rw: usize, t: usize) -> bool {
        let as_idx = self.adj_start[t] as usize;
        let ae_idx = self.adj_start[t + 1] as usize;
        if as_idx == ae_idx {
            return true;
        }

        self.cur_stamp = self.cur_stamp.wrapping_add(1);
        if self.cur_stamp == 0 {
            self.stamp.fill(0);
            self.cur_stamp = 1;
        }
        let st = self.cur_stamp;

        let rs = self.row_start[rw] as usize;
        let re = self.row_start[rw + 1] as usize;
        for j in (rs + 1)..re {
            let cell = self.col_to_cell(self.col[j] as usize);
            let ns = self.nbr_start[cell] as usize;
            let ne = self.nbr_start[cell + 1] as usize;
            for k in ns..ne {
                self.stamp[self.nbr_list[k] as usize] = st;
            }
        }

        for a_i in as_idx..ae_idx {
            let peer_t = self.adj_list[a_i] as usize;
            if self.need[peer_t] == 0 {
                continue;
            }
            let peer_col = peer_t + 1;
            let mut node = self.d[peer_col] as usize;
            while node != peer_col {
                let next_node = self.d[node] as usize;
                let pr = self.row[node] as usize;
                let prs = self.row_start[pr] as usize;
                let pre = self.row_start[pr + 1] as usize;
                let mut touches = false;
                for j in (prs + 1)..pre {
                    let cell = self.col_to_cell(self.col[j] as usize);
                    if self.stamp[cell] == st {
                        touches = true;
                        break;
                    }
                }
                if !touches {
                    self.hide_row(pr);
                }
                node = next_node;
            }
            if self.col_size[peer_col] == 0 {
                return false;
            }
        }
        true
    }

    #[inline(always)]
    fn pick_best_column(&mut self) -> (usize, u32) {
        let mut best_c = 0usize;
        let mut best_eff = u32::MAX;
        let mut tie_count = 0u32;

        let mut c = self.h_r[0] as usize;
        while c != 0 {
            let sz = unsafe { *self.col_size.get_unchecked(c) };
            let eff = if c <= self.num_types {
                let nd = unsafe { *self.need.get_unchecked(c - 1) } as u32;
                if sz < nd {
                    return (c, 0);
                }
                sz - nd + 1
            } else {
                sz
            };

            if eff == 0 {
                return (c, 0);
            }
            if eff < best_eff {
                best_eff = eff;
                best_c = c;
                tie_count = 1;
                if eff == 1 && !self.randomized {
                    return (c, 1);
                }
            } else if eff == best_eff && self.randomized {
                tie_count += 1;
                if (xorshift64(&mut self.rng) as u32) % tie_count == 0 {
                    best_c = c;
                }
            }
            c = unsafe { *self.h_r.get_unchecked(c) } as usize;
        }
        (best_c, best_eff)
    }

    fn record_solution(&mut self) {
        if self.sol_count >= self.max_sols {
            return;
        }
        let base = self.sol_count * self.shape_count;
        self.sol_rows.resize(base + self.shape_count, 0);
        let mut cursor = vec![0u16; self.num_types];
        for &rw in &self.chosen_rows {
            let t = self.row_type[rw as usize] as usize;
            let m_idx = (self.type_member_start[t] + cursor[t]) as usize;
            let orig_shape = self.type_members[m_idx] as usize;
            cursor[t] += 1;
            self.sol_rows[base + orig_shape] = rw;
        }
        self.sol_count += 1;
    }

    #[inline(always)]
    fn snapshot_col_rows(&mut self, c: usize, shuffle: bool) -> (usize, usize) {
        let start = self.iter_buf.len();
        let mut i = self.d[c] as usize;
        while i != c {
            self.iter_buf.push(self.row[i]);
            i = self.d[i] as usize;
        }
        let end = self.iter_buf.len();

        if shuffle && end > start + 1 {
            let len = end - start;
            let mut k = len - 1;
            while k > 0 {
                let r = (xorshift64(&mut self.rng) as usize) % (k + 1);
                self.iter_buf.swap(start + k, start + r);
                k -= 1;
            }
        }
        (start, end)
    }

    fn place_and_recurse(&mut self, rw: usize, already_covered_col: usize, prism_verified: bool) {
        let t = self.row_type[rw] as usize;
        let type_col = t + 1;
        let rs = self.row_start[rw] as usize;
        let re = self.row_start[rw + 1] as usize;
        let sz = self.type_size[t] as u32;
        let is_prism = self.type_is_prism[t];

        let mut covered_type = false;
        if already_covered_col != type_col {
            self.need[t] -= 1;
            if self.need[t] == 0 {
                self.cover(type_col);
                covered_type = true;
            }
        }

        for j in (rs + 1)..re {
            let cc = self.col[j] as usize;
            if cc != already_covered_col {
                self.cover(cc);
            }
        }

        if self.total_prisms > 1 {
            for j in (rs + 1)..re {
                let cell = self.col_to_cell(self.col[j] as usize);
                self.is_occupied[cell] = 1;
                if is_prism {
                    self.is_prism_cell[cell] = 1;
                }
            }
            if is_prism {
                self.placed_prisms += 1;
                self.placed_prism_cells += sz;
                self.rem_prism_area -= sz;
            }
        }

        self.rem_shapes -= 1;
        self.rem_req -= sz;
        self.empty_cells -= sz;
        self.chosen_rows.push(rw as u32);

        let hide_mark = self.hide_stack.len();
        let ok = if self.has_adj {
            self.apply_adj_forward_check(rw, t)
        } else {
            true
        };

        if ok {
            self.search(prism_verified);
        }

        self.unhide_to(hide_mark);

        self.chosen_rows.pop();
        self.empty_cells += sz;
        self.rem_req += sz;
        self.rem_shapes += 1;

        if self.total_prisms > 1 {
            if is_prism {
                self.rem_prism_area += sz;
                self.placed_prism_cells -= sz;
                self.placed_prisms -= 1;
            }
            for j in (rs + 1)..re {
                let cell = self.col_to_cell(self.col[j] as usize);
                self.is_occupied[cell] = 0;
                if is_prism {
                    self.is_prism_cell[cell] = 0;
                }
            }
        }

        let mut j = re;
        while j > rs + 1 {
            j -= 1;
            let cc = self.col[j] as usize;
            if cc != already_covered_col {
                self.uncover(cc);
            }
        }

        if already_covered_col != type_col {
            if covered_type {
                self.uncover(type_col);
            }
            self.need[t] += 1;
        }
    }

    fn search(&mut self, mut prism_verified: bool) {
        if self.sol_count >= self.max_sols || self.aborted {
            return;
        }

        self.nodes += 1;
        if self.budget_limit > 0 && self.nodes >= self.budget_limit {
            self.aborted = true;
            return;
        }

        if !prism_verified && self.placed_prisms > 0 {
            if self.placed_prisms == self.total_prisms {
                if !self.check_prisms(true) {
                    return;
                }
                prism_verified = true;
            } else if !self.check_prisms(false) {
                return;
            }
        }

        if self.rem_shapes == 0 {
            self.record_solution();
            return;
        }

        if self.empty_cells < self.rem_req {
            return;
        }

        let (c, eff) = self.pick_best_column();
        if c == 0 {
            if self.rem_shapes == 0 {
                self.record_solution();
            }
            return;
        }
        if eff == 0 {
            return;
        }

        let is_type_col = c <= self.num_types;
        if is_type_col && self.need[c - 1] > 1 {
            let t = c - 1;
            let (snap_s, snap_e) = self.snapshot_col_rows(c, self.randomized);
            let hide_mark = self.hide_stack.len();

            for idx in snap_s..snap_e {
                if self.sol_count >= self.max_sols || self.aborted {
                    break;
                }
                if self.col_size[c] < self.need[t] as u32 {
                    break;
                }
                let rw = self.iter_buf[idx] as usize;
                self.place_and_recurse(rw, 0, prism_verified);
                self.hide_row(rw);
            }

            self.unhide_to(hide_mark);
            self.iter_buf.truncate(snap_s);
        } else {
            if is_type_col {
                self.need[c - 1] = 0;
            }
            let (snap_s, snap_e) = if self.randomized {
                self.snapshot_col_rows(c, true)
            } else {
                (0, 0)
            };

            self.cover(c);

            if snap_e > snap_s {
                for idx in snap_s..snap_e {
                    if self.sol_count >= self.max_sols || self.aborted {
                        break;
                    }
                    let rw = self.iter_buf[idx] as usize;
                    self.place_and_recurse(rw, c, prism_verified);
                }
            } else {
                let mut i = self.d[c] as usize;
                while i != c {
                    if self.sol_count >= self.max_sols || self.aborted {
                        break;
                    }
                    let rw = self.row[i] as usize;
                    self.place_and_recurse(rw, c, prism_verified);
                    i = self.d[i] as usize;
                }
            }

            self.uncover(c);
            if snap_e > snap_s {
                self.iter_buf.truncate(snap_s);
            }
            if is_type_col {
                self.need[c - 1] = 1;
            }
        }
    }

    fn build_tasks(&mut self, min_tasks: usize) -> usize {
        self.tasks.clear();
        if self.shape_count == 0 || self.total_req > self.total_cells as u32 {
            return 0;
        }

        self.randomized = false;
        let (c0, eff0) = self.pick_best_column();
        if c0 == 0 || eff0 == 0 {
            return 0;
        }

        let is_multi_type0 = c0 <= self.num_types && self.need[c0 - 1] > 1;
        let (s0, e0) = self.snapshot_col_rows(c0, false);
        let len0 = e0 - s0;

        if is_multi_type0 || self.shape_count == 1 || len0 >= min_tasks {
            let limit = if is_multi_type0 {
                let nd = self.need[c0 - 1] as usize;
                if len0 < nd { 0 } else { len0 - nd + 1 }
            } else {
                len0
            };
            let capped = core::cmp::min(limit, MAX_TASKS);
            for k in 0..capped {
                self.tasks.push(Task {
                    col0: c0 as u16,
                    col1: 0,
                    skip_count: if is_multi_type0 { k as u16 } else { 0 },
                    row0: self.iter_buf[s0 + k],
                    row1: 0,
                });
            }
            self.iter_buf.truncate(s0);
            return self.tasks.len();
        }

        let is_type0 = c0 <= self.num_types;
        if is_type0 {
            self.need[c0 - 1] = 0;
        }
        self.cover(c0);

        for k0 in 0..len0 {
            let rw0 = self.iter_buf[s0 + k0] as usize;
            let t0 = self.row_type[rw0] as usize;
            let tc0 = t0 + 1;
            let rs0 = self.row_start[rw0] as usize;
            let re0 = self.row_start[rw0 + 1] as usize;

            let mut cov_t0 = false;
            if c0 != tc0 {
                self.need[t0] -= 1;
                if self.need[t0] == 0 {
                    self.cover(tc0);
                    cov_t0 = true;
                }
            }
            for j in (rs0 + 1)..re0 {
                let cc = self.col[j] as usize;
                if cc != c0 {
                    self.cover(cc);
                }
            }
            let hide_mark = self.hide_stack.len();
            let adj_ok = if self.has_adj {
                self.apply_adj_forward_check(rw0, t0)
            } else {
                true
            };

            if adj_ok {
                let (c1, eff1) = self.pick_best_column();
                if c1 != 0 && eff1 > 0 {
                    let is_multi_type1 = c1 <= self.num_types && self.need[c1 - 1] > 1;
                    let reserve = len0 - 1 - k0;
                    let l1 = self.col_size[c1] as usize;

                    if !is_multi_type1 && self.tasks.len() + l1 + reserve <= MAX_TASKS {
                        let mut i = self.d[c1] as usize;
                        while i != c1 {
                            self.tasks.push(Task {
                                col0: c0 as u16,
                                col1: c1 as u16,
                                skip_count: 0,
                                row0: rw0 as u32,
                                row1: self.row[i],
                            });
                            i = self.d[i] as usize;
                        }
                    } else if self.tasks.len() < MAX_TASKS {
                        self.tasks.push(Task {
                            col0: c0 as u16,
                            col1: 0,
                            skip_count: 0,
                            row0: rw0 as u32,
                            row1: 0,
                        });
                    }
                }
            }

            self.unhide_to(hide_mark);
            let mut j = re0;
            while j > rs0 + 1 {
                j -= 1;
                let cc = self.col[j] as usize;
                if cc != c0 {
                    self.uncover(cc);
                }
            }
            if c0 != tc0 {
                if cov_t0 {
                    self.uncover(tc0);
                }
                self.need[t0] += 1;
            }
        }

        self.uncover(c0);
        if is_type0 {
            self.need[c0 - 1] = 1;
        }
        self.iter_buf.truncate(s0);
        self.tasks.len()
    }

    fn execute_task(&mut self, task: Task) {
        let c0 = task.col0 as usize;
        let rw0 = task.row0 as usize;
        let pv = self.total_prisms <= 1;

        if task.col1 == 0 {
            let is_multi0 = c0 <= self.num_types && self.need[c0 - 1] > 1;
            if is_multi0 {
                let hide_mark = self.hide_stack.len();
                let mut i = self.d[c0] as usize;
                let mut skipped = 0u16;
                while i != c0 && skipped < task.skip_count {
                    let next_i = self.d[i] as usize;
                    let hr = self.row[i] as usize;
                    self.hide_row(hr);
                    skipped += 1;
                    i = next_i;
                }
                self.place_and_recurse(rw0, 0, pv);
                self.unhide_to(hide_mark);
            } else {
                let is_type0 = c0 <= self.num_types;
                if is_type0 {
                    self.need[c0 - 1] = 0;
                }
                self.cover(c0);
                self.place_and_recurse(rw0, c0, pv);
                self.uncover(c0);
                if is_type0 {
                    self.need[c0 - 1] = 1;
                }
            }
            return;
        }

        let c1 = task.col1 as usize;
        let rw1 = task.row1 as usize;
        let is_type0 = c0 <= self.num_types;
        if is_type0 {
            self.need[c0 - 1] = 0;
        }
        self.cover(c0);

        let t0 = self.row_type[rw0] as usize;
        let tc0 = t0 + 1;
        let rs0 = self.row_start[rw0] as usize;
        let re0 = self.row_start[rw0 + 1] as usize;
        let sz0 = self.type_size[t0] as u32;
        let is_p0 = self.type_is_prism[t0];

        let mut cov_t0 = false;
        if c0 != tc0 {
            self.need[t0] -= 1;
            if self.need[t0] == 0 {
                self.cover(tc0);
                cov_t0 = true;
            }
        }
        for j in (rs0 + 1)..re0 {
            let cc = self.col[j] as usize;
            if cc != c0 {
                self.cover(cc);
            }
        }
        if self.total_prisms > 1 {
            for j in (rs0 + 1)..re0 {
                let cell = self.col_to_cell(self.col[j] as usize);
                self.is_occupied[cell] = 1;
                if is_p0 {
                    self.is_prism_cell[cell] = 1;
                }
            }
            if is_p0 {
                self.placed_prisms += 1;
                self.placed_prism_cells += sz0;
                self.rem_prism_area -= sz0;
            }
        }

        self.rem_shapes -= 1;
        self.rem_req -= sz0;
        self.empty_cells -= sz0;
        self.chosen_rows.push(rw0 as u32);

        let hide_mark = self.hide_stack.len();
        let ok0 = if self.has_adj {
            self.apply_adj_forward_check(rw0, t0)
        } else {
            true
        };

        if ok0 {
            let is_type1 = c1 <= self.num_types;
            if is_type1 {
                self.need[c1 - 1] = 0;
            }
            self.cover(c1);
            self.place_and_recurse(rw1, c1, pv);
            self.uncover(c1);
            if is_type1 {
                self.need[c1 - 1] = 1;
            }
        }

        self.unhide_to(hide_mark);
        self.chosen_rows.pop();
        self.empty_cells += sz0;
        self.rem_req += sz0;
        self.rem_shapes += 1;

        if self.total_prisms > 1 {
            if is_p0 {
                self.rem_prism_area += sz0;
                self.placed_prism_cells -= sz0;
                self.placed_prisms -= 1;
            }
            for j in (rs0 + 1)..re0 {
                let cell = self.col_to_cell(self.col[j] as usize);
                self.is_occupied[cell] = 0;
                if is_p0 {
                    self.is_prism_cell[cell] = 0;
                }
            }
        }

        let mut j = re0;
        while j > rs0 + 1 {
            j -= 1;
            let cc = self.col[j] as usize;
            if cc != c0 {
                self.uncover(cc);
            }
        }
        if c0 != tc0 {
            if cov_t0 {
                self.uncover(tc0);
            }
            self.need[t0] += 1;
        }
        self.uncover(c0);
        if is_type0 {
            self.need[c0 - 1] = 1;
        }
    }
}

static mut DLX: Option<DlxSolver> = None;
static mut DATA_BUFFER: Option<Vec<u8>> = None;
static mut LAST_NODES: u64 = 0;
static mut PORTFOLIO_EXHAUSTED: i32 = 0;
static mut PORTFOLIO_RESTART_IDX: u32 = 1;
static mut PORTFOLIO_RNG: u64 = 0;

#[inline(always)]
unsafe fn get_dlx() -> &'static mut DlxSolver {
    let slot = &mut *ptr::addr_of_mut!(DLX);
    slot.get_or_insert_with(DlxSolver::new)
}

#[inline(always)]
unsafe fn get_buf() -> &'static mut Vec<u8> {
    let slot = &mut *ptr::addr_of_mut!(DATA_BUFFER);
    slot.get_or_insert_with(|| vec![0u8; 65536])
}

unsafe fn write_solutions_to_buffer(solver: &DlxSolver) -> usize {
    let buf = get_buf();
    buf.clear();
    buf.push(solver.sol_count as u8);

    for s in 0..solver.sol_count {
        let base = s * solver.shape_count;
        for m in 0..solver.shape_count {
            let rw = solver.sol_rows[base + m] as usize;
            let rs = solver.row_start[rw] as usize + 1;
            let re = solver.row_start[rw + 1] as usize;
            buf.push((re - rs) as u8);
            for j in rs..re {
                let cell = solver.col_to_cell(solver.col[j] as usize) as u16;
                buf.push((cell & 0xFF) as u8);
                buf.push((cell >> 8) as u8);
            }
        }
    }
    solver.sol_count
}

unsafe fn setup_dlx(
    w: i32,
    h: i32,
    shape_count: usize,
    disable_rotation: i32,
    min_tasks: usize,
    build_task_list: bool,
) -> i32 {
    let solver = get_dlx();
    solver.prepared = false;

    let total_cells = (w as usize).saturating_mul(h as usize);
    if total_cells == 0 || total_cells > MAX_CELLS || shape_count > MAX_SHAPES {
        return -1;
    }

    solver.total_cells = total_cells;
    solver.shape_count = shape_count;
    solver.sol_count = 0;
    solver.sol_rows.clear();
    solver.nodes = 0;
    solver.hide_stack.clear();
    solver.iter_buf.clear();
    solver.chosen_rows.clear();
    solver.tasks.clear();
    solver.placed_prisms = 0;
    solver.placed_prism_cells = 0;
    solver.aborted = false;
    solver.budget_limit = 0;
    solver.randomized = false;

    if shape_count == 0 {
        solver.prepared = true;
        return 0;
    }

    solver.is_occupied.clear();
    solver.is_occupied.resize(total_cells, 0);
    solver.is_prism_cell.clear();
    solver.is_prism_cell.resize(total_cells, 0);
    solver.stamp.clear();
    solver.stamp.resize(total_cells, 0);
    solver.bfs_seen.clear();
    solver.bfs_seen.resize(total_cells, 0);
    solver.bfs_queue.clear();
    solver.bfs_queue.resize(total_cells, 0);
    solver.cur_stamp = 0;
    solver.bfs_stamp = 0;

    // Precompute hex neighbor CSR graph.
    solver.nbr_start.clear();
    solver.nbr_list.clear();
    solver.nbr_start.reserve(total_cells + 1);
    solver.nbr_list.reserve(total_cells * 6);
    for i in 0..total_cells {
        solver.nbr_start.push(solver.nbr_list.len() as u32);
        let x = (i as i32) % w;
        let y = (i as i32) / w;
        let a = oddq_to_axial(x, y);
        for (dq, dr) in AXIAL_DIRS {
            let (nx, ny) = axial_to_oddq(Axial {
                q: a.q + dq,
                r: a.r + dr,
            });
            if nx >= 0 && nx < w && ny >= 0 && ny < h {
                solver.nbr_list.push((ny * w + nx) as u16);
            }
        }
    }
    solver.nbr_start.push(solver.nbr_list.len() as u32);

    // Parse shapes from DATA_BUFFER.
    let buf = get_buf();
    let buf_len = buf.len();
    let mut buf_off = 0usize;
    let mut base = [Axial { q: 0, r: 0 }; MAX_SHAPE_CELLS];
    let mut cur = [Axial { q: 0, r: 0 }; MAX_SHAPE_CELLS];
    let mut norm = [Axial { q: 0, r: 0 }; MAX_SHAPE_CELLS];

    solver.specs.clear();
    solver.specs.resize(shape_count, ShapeSpec::EMPTY);

    let mut total_req = 0u32;
    let mut total_prisms = 0u16;
    let mut total_prism_area = 0u32;
    let rotations = if disable_rotation != 0 { 1 } else { 6 };

    for s in 0..shape_count {
        if buf_off + 5 > buf_len {
            return -1;
        }
        let prism = buf[buf_off] == 1;
        buf_off += 1;
        let adj_raw = u16::from_le_bytes([buf[buf_off], buf[buf_off + 1]]) as i16;
        buf_off += 2;
        let no_edge = buf[buf_off] == 1;
        buf_off += 1;
        let n_cells = buf[buf_off] as usize;
        buf_off += 1;

        if n_cells == 0 || n_cells > MAX_SHAPE_CELLS || buf_off + n_cells * 2 > buf_len {
            return -1;
        }

        for c in 0..n_cells {
            let col = buf[buf_off] as i32;
            let row = buf[buf_off + 1] as i32;
            buf_off += 2;
            base[c] = oddq_to_axial(col, row);
            cur[c] = base[c];
        }

        let adj_to = if adj_raw >= 0
            && (adj_raw as usize) < shape_count
            && (adj_raw as usize) != s
        {
            adj_raw
        } else {
            -1
        };

        let spec = &mut solver.specs[s];
        spec.prism = prism;
        spec.no_edge = no_edge;
        spec.adj_to = adj_to;
        spec.has_adj = false;
        spec.n_cells = n_cells as u8;

        let mut rot_count = 0usize;
        for _r in 0..rotations {
            normalize_and_sort_axial(&cur, &mut norm, n_cells);
            let mut dup = false;
            for k in 0..rot_count {
                if axial_list_eq(&spec.rots[k], &norm, n_cells) {
                    dup = true;
                    break;
                }
            }
            if !dup {
                spec.rots[rot_count] = norm;
                rot_count += 1;
            }
            for c in 0..n_cells {
                cur[c] = rotate_axial(cur[c]);
            }
        }
        for i in 1..rot_count {
            let key = spec.rots[i];
            let mut j = i;
            while j > 0 && axial_list_lt(&key, &spec.rots[j - 1], n_cells) {
                spec.rots[j] = spec.rots[j - 1];
                j -= 1;
            }
            spec.rots[j] = key;
        }
        spec.rot_count = rot_count as u8;

        total_req += n_cells as u32;
        if prism {
            total_prisms += 1;
            total_prism_area += n_cells as u32;
        }
    }

    solver.total_req = total_req;
    solver.total_prisms = total_prisms;
    solver.total_prism_area = total_prism_area;
    solver.rem_shapes = shape_count;
    solver.rem_req = total_req;
    solver.empty_cells = total_cells as u32;
    solver.rem_prism_area = total_prism_area;

    if total_req > total_cells as u32 {
        solver.prepared = true;
        return 0;
    }

    let mut any_adj = false;
    for s in 0..shape_count {
        let t = solver.specs[s].adj_to;
        if t >= 0 {
            solver.specs[s].has_adj = true;
            solver.specs[t as usize].has_adj = true;
            any_adj = true;
        }
    }
    solver.has_adj = any_adj;

    // Group identical unconstrained shapes into shape types with multiplicity `need`.
    let mut assigned = vec![false; shape_count];
    solver.need.clear();
    solver.type_size.clear();
    solver.type_is_prism.clear();
    solver.type_member_start.clear();
    solver.type_members.clear();
    solver.shape_to_type.clear();
    solver.shape_to_type.resize(shape_count, 0);

    let mut num_types = 0usize;
    for i in 0..shape_count {
        if assigned[i] {
            continue;
        }
        let t = num_types;
        num_types += 1;
        solver.type_member_start.push(solver.type_members.len() as u16);
        solver.type_members.push(i as u16);
        solver.shape_to_type[i] = t as u16;
        assigned[i] = true;
        let mut count = 1u16;

        if !solver.specs[i].has_adj {
            for j in (i + 1)..shape_count {
                if assigned[j] {
                    continue;
                }
                if solver.specs[i].is_same_type(&solver.specs[j]) {
                    solver.type_members.push(j as u16);
                    solver.shape_to_type[j] = t as u16;
                    assigned[j] = true;
                    count += 1;
                }
            }
        }

        solver.need.push(count);
        solver.type_size.push(solver.specs[i].n_cells as u16);
        solver.type_is_prism.push(solver.specs[i].prism);
    }
    solver.type_member_start.push(solver.type_members.len() as u16);
    solver.num_types = num_types;

    // Build symmetric CSR adjacency list on type indices.
    solver.adj_start.clear();
    solver.adj_list.clear();
    if any_adj {
        let mut deg = vec![0u16; num_types];
        for s in 0..shape_count {
            let tgt = solver.specs[s].adj_to;
            if tgt >= 0 {
                if solver.specs[tgt as usize].adj_to == (s as i16) && s > (tgt as usize) {
                    continue;
                }
                deg[solver.shape_to_type[s] as usize] += 1;
                deg[solver.shape_to_type[tgt as usize] as usize] += 1;
            }
        }
        let mut pos = 0u16;
        for t in 0..num_types {
            solver.adj_start.push(pos);
            pos += deg[t];
            deg[t] = solver.adj_start[t];
        }
        solver.adj_start.push(pos);
        solver.adj_list.resize(pos as usize, 0);

        for s in 0..shape_count {
            let tgt = solver.specs[s].adj_to;
            if tgt >= 0 {
                if solver.specs[tgt as usize].adj_to == (s as i16) && s > (tgt as usize) {
                    continue;
                }
                let ts = solver.shape_to_type[s] as usize;
                let tt = solver.shape_to_type[tgt as usize] as usize;
                solver.adj_list[deg[ts] as usize] = tt as u16;
                deg[ts] += 1;
                solver.adj_list[deg[tt] as usize] = ts as u16;
                deg[tt] += 1;
            }
        }
    } else {
        solver.adj_start.resize(num_types + 1, 0);
    }

    let num_cols = num_types + total_cells;
    if num_cols >= u16::MAX as usize {
        return -1;
    }
    let exact_cover = total_req == total_cells as u32;
    solver.num_cols = num_cols;

    let num_primary = if exact_cover { num_cols } else { num_types };
    solver.col_size.clear();
    solver.col_size.resize(num_cols + 1, 0);
    solver.h_l.clear();
    solver.h_r.clear();
    solver.h_l.resize(num_cols + 1, 0);
    solver.h_r.resize(num_cols + 1, 0);

    for c in 0..=num_primary {
        solver.h_l[c] = if c == 0 { num_primary as u16 } else { (c - 1) as u16 };
        solver.h_r[c] = if c == num_primary { 0 } else { (c + 1) as u16 };
    }
    for c in (num_primary + 1)..=num_cols {
        solver.h_l[c] = c as u16;
        solver.h_r[c] = c as u16;
    }

    solver.u.clear();
    solver.d.clear();
    solver.col.clear();
    solver.row.clear();
    for c in 0..=num_cols {
        solver.u.push(c as u32);
        solver.d.push(c as u32);
        solver.col.push(c as u16);
        solver.row.push(0);
    }

    solver.node_count = num_cols + 1;
    solver.row_count = 0;
    solver.row_start.clear();
    solver.row_type.clear();
    solver.row_start.push(solver.node_count as u32);

    // Populate DLX rows for each unique shape type.
    let mut cell_buf = [0usize; MAX_SHAPE_CELLS];
    for t in 0..num_types {
        let rep = solver.type_members[solver.type_member_start[t] as usize] as usize;
        let spec = solver.specs[rep];
        let nc = spec.n_cells as usize;
        let rc = spec.rot_count as usize;
        let type_col = t + 1;

        for r in 0..rc {
            let offs = &spec.rots[r];
            for py in 0..h {
                for px in 0..w {
                    let tgt = oddq_to_axial(px, py);
                    let mut ok = true;
                    for c in 0..nc {
                        let (cx, cy) = axial_to_oddq(Axial {
                            q: tgt.q + offs[c].q,
                            r: tgt.r + offs[c].r,
                        });
                        if cx >= 0 && cx < w && cy >= 0 && cy < h {
                            if spec.no_edge && (cx == w - 1 || cy == 0) {
                                ok = false;
                                break;
                            }
                            cell_buf[c] = (cy * w + cx) as usize;
                        } else {
                            ok = false;
                            break;
                        }
                    }

                    if ok {
                        if solver.row_count >= MAX_ROWS {
                            return -1;
                        }
                        let rw = solver.row_count;
                        solver.row_type.push(t as u16);
                        if !solver.append_node(type_col, rw) {
                            return -1;
                        }
                        for c in 0..nc {
                            let cc = solver.cell_col(cell_buf[c]);
                            if !solver.append_node(cc, rw) {
                                return -1;
                            }
                        }
                        solver.row_count += 1;
                        solver.row_start.push(solver.node_count as u32);
                    }
                }
            }
        }

        if solver.col_size[type_col] < solver.need[t] as u32 {
            solver.prepared = true;
            return 0;
        }
    }

    if exact_cover {
        for cell in 0..total_cells {
            if solver.col_size[solver.cell_col(cell)] == 0 {
                solver.prepared = true;
                return 0;
            }
        }
    }

    solver.prepared = true;
    if build_task_list {
        solver.build_tasks(min_tasks) as i32
    } else {
        1
    }
}

/// Ensures `DATA_BUFFER` has at least `min_bytes` capacity and returns its live pointer.
#[no_mangle]
pub unsafe extern "C" fn ensure_buffer(min_bytes: usize) -> *mut u8 {
    let buf = get_buf();
    if buf.len() < min_bytes {
        buf.resize(min_bytes, 0);
    }
    buf.as_mut_ptr()
}

#[no_mangle]
pub unsafe extern "C" fn get_buffer_ptr() -> *const u8 {
    get_buf().as_ptr()
}

#[no_mangle]
pub unsafe extern "C" fn get_buffer_size() -> usize {
    get_buf().len()
}

#[no_mangle]
pub extern "C" fn get_last_nodes() -> f64 {
    unsafe { LAST_NODES as f64 }
}

#[no_mangle]
pub extern "C" fn get_portfolio_exhausted() -> i32 {
    unsafe { PORTFOLIO_EXHAUSTED }
}

#[no_mangle]
pub extern "C" fn get_portfolio_restart_idx() -> u32 {
    unsafe { PORTFOLIO_RESTART_IDX }
}

#[no_mangle]
pub extern "C" fn get_rng_lo() -> u32 {
    unsafe { PORTFOLIO_RNG as u32 }
}

#[no_mangle]
pub extern "C" fn get_rng_hi() -> u32 {
    unsafe { (PORTFOLIO_RNG >> 32) as u32 }
}

#[no_mangle]
pub extern "C" fn check_supported(w: i32, h: i32) -> i32 {
    if w <= 0 || h <= 0 {
        return 0;
    }
    let total = w.saturating_mul(h);
    if total > 0 && (total as usize) <= MAX_CELLS {
        1
    } else {
        0
    }
}

#[no_mangle]
pub unsafe extern "C" fn prepare_solver(
    w: i32,
    h: i32,
    shape_count: i32,
    disable_rotation: i32,
    min_tasks: i32,
) -> i32 {
    LAST_NODES = 0;
    PORTFOLIO_EXHAUSTED = 0;
    if w <= 0 || h <= 0 || shape_count < 0 || (shape_count as usize) > MAX_SHAPES {
        return -1;
    }
    let mt = if min_tasks <= 1 { 1usize } else { min_tasks as usize };
    setup_dlx(w, h, shape_count as usize, disable_rotation, mt, true)
}

#[no_mangle]
pub unsafe extern "C" fn run_task_range(start_task: i32, end_task: i32, max_sols: i32) -> i32 {
    let solver = get_dlx();
    if !solver.prepared || start_task < 0 || end_task < start_task {
        return -1;
    }

    let s = start_task as usize;
    let e = core::cmp::min(end_task as usize, solver.tasks.len());
    solver.sol_count = 0;
    solver.sol_rows.clear();
    solver.nodes = 0;
    solver.budget_limit = 0;
    solver.aborted = false;
    solver.randomized = false;
    solver.max_sols = core::cmp::min(if max_sols <= 0 { 1 } else { max_sols as usize }, MAX_SOLUTIONS);

    for t in s..e {
        if solver.sol_count >= solver.max_sols {
            break;
        }
        let task = solver.tasks[t];
        solver.execute_task(task);
    }

    LAST_NODES = solver.nodes;
    write_solutions_to_buffer(solver) as i32
}

#[no_mangle]
pub unsafe extern "C" fn run_portfolio_slice(
    seed_lo: u32,
    seed_hi: u32,
    restart_idx: u32,
    base_budget: u32,
    slice_node_limit: u32,
    max_sols: i32,
) -> i32 {
    let solver = get_dlx();
    if !solver.prepared {
        return -1;
    }

    let mut rng = ((seed_hi as u64) << 32) | (seed_lo as u64);
    if rng == 0 {
        rng = 0xD1B5_4A32_D192_ED03;
    }

    solver.rng = rng;
    solver.randomized = true;
    solver.sol_count = 0;
    solver.sol_rows.clear();
    solver.max_sols = core::cmp::min(if max_sols <= 0 { 1 } else { max_sols as usize }, MAX_SOLUTIONS);

    let base = if base_budget < 256 { 256u64 } else { base_budget as u64 };
    let slice_limit = if slice_node_limit < 1000 { 1000u64 } else { slice_node_limit as u64 };
    let mut total_nodes = 0u64;
    let mut r_idx = if restart_idx == 0 { 1 } else { restart_idx };
    let mut exhausted = 0i32;
    let pv = solver.total_prisms <= 1;

    while total_nodes < slice_limit && solver.sol_count < solver.max_sols {
        let run_budget = base.saturating_mul(luby(r_idx) as u64);
        let remaining_slice = slice_limit - total_nodes;
        solver.nodes = 0;
        solver.aborted = false;
        solver.budget_limit = core::cmp::min(run_budget, remaining_slice.max(base));

        let _ = xorshift64(&mut solver.rng);
        solver.search(pv);

        total_nodes += solver.nodes;
        if !solver.aborted && solver.sol_count < solver.max_sols {
            exhausted = 1;
            break;
        }
        r_idx = r_idx.wrapping_add(1);
        if r_idx == 0 {
            r_idx = 1;
        }
    }

    LAST_NODES = total_nodes;
    PORTFOLIO_EXHAUSTED = exhausted;
    PORTFOLIO_RESTART_IDX = r_idx;
    PORTFOLIO_RNG = solver.rng;

    write_solutions_to_buffer(solver) as i32
}

#[no_mangle]
pub unsafe extern "C" fn run_solver(
    w: i32,
    h: i32,
    shape_count: i32,
    max_sols: i32,
    disable_rotation: i32,
) -> i32 {
    LAST_NODES = 0;
    if w <= 0 || h <= 0 || shape_count < 0 || (shape_count as usize) > MAX_SHAPES {
        return -1;
    }
    if max_sols > MAX_SOLUTIONS as i32 {
        return -1;
    }
    let status = setup_dlx(w, h, shape_count as usize, disable_rotation, 0, false);
    if status < 0 {
        return -1;
    }
    let solver = get_dlx();
    if status == 0 {
        let buf = get_buf();
        buf.clear();
        buf.push(0);
        return 0;
    }

    solver.sol_count = 0;
    solver.sol_rows.clear();
    solver.nodes = 0;
    solver.budget_limit = 0;
    solver.aborted = false;
    solver.randomized = false;
    solver.max_sols = if max_sols <= 0 { 1 } else { max_sols as usize };

    solver.search(solver.total_prisms <= 1);
    LAST_NODES = solver.nodes;
    write_solutions_to_buffer(solver) as i32
}