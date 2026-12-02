# Mycopunk_UpgradeSolver
Tool made to solve upgrade layouts in the Mycopunk hexagonal upgrade grid and generate C# `HexMap` pattern code.

Based on the `mycopunk_find_upgrade_layout` tool made by Shun Sato, all credits to him.

## Active Deployment
### https://coloronx.github.io/Mycopunk_UpgradeSolver/

## Features
- **High-Speed Rust WASM Solver:** Row-contiguous Dancing Links (Algorithm X / DLX) engine compiled to WebAssembly, supporting grids up to **64×64 (4,096 cells)** and **4,096 shapes**.
- **Multi-Threaded Parallel Engine:** Warm Web Worker pool combining deterministic work-stealing (for exhaustive search / UNSAT proofs) with randomized Luby-restart portfolio workers (to solve large dense grids in seconds), plus a **Legacy** JS Worker fallback.
- **Upgrade Constraints:** Supports **Prism** (connected component), **Adj to** (pairwise adjacency), **Boundary**, and **No Rotation** search constraints, with automatic symmetry breaking for duplicate shapes.
- **Interactive Grid & Zoom:** Click/drag to draw shapes (`Enter` to add), zoom only the grid with mouse wheel / 2-finger pinch / `+` `-` `0` / corner controls, and pan with middle-click or `Shift`+drag.
- **C# Code Export:** Generates ready-to-use `HexMap` C# pattern code with optional automatic cell connections.
- **Themes:** 5 built-in themes (`dark`, `darksand`, `pastel`, `light`, `github`).

## Building from Source

### Prerequisites
- [Rust & Cargo](https://rustup.rs/) with the `wasm32-unknown-unknown` target
- Any static local HTTP server (required because browsers block `fetch('engine.wasm')` over `file://`)

### 1. Build the WASM Solver
Ensure `Cargo.toml` and `src/lib.rs` are in the project root, then compile:

```bash
rustup target add wasm32-unknown-unknown
cargo build --target wasm32-unknown-unknown --release
```

Copy the compiled module next to `index.html`:

```bash
# Linux / macOS
cp target/wasm32-unknown-unknown/release/engine.wasm ./engine.wasm

# Windows (PowerShell)
Copy-Item target\wasm32-unknown-unknown\release\engine.wasm .\engine.wasm
```


### 2. Run Locally
Serve the repository root with any static HTTP server:

```bash
python -m http.server 8000
```

Then open `http://localhost:8000` in your browser. If `engine.wasm` is missing, the app automatically falls back to the JS Web Worker.
