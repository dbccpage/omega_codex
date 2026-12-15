# Omega Codex Reader — Self-Contained Design Tokens

This file owns all visual tokens for `omega_engine_applications/omega_codex_apps/codex_reader/web` so the application never depends on external repositories.

## Typography

- **UI & Body:** `"DM Sans", "Segoe UI Variable", system-ui, sans-serif`
- **Display Titles:** `"Baskervville", Georgia, "Palatino Linotype", serif`
- **Code, IDs, Paths, SHAs:** `"JetBrains Mono", "IBM Plex Mono", ui-monospace, monospace`

## Theme Palette (`html[data-theme="light" | "medium" | "dark"]`)

| Token | Light | Medium (Paper / Dim) | Dark | Role |
|---|---|---|---|---|
| `--bg` | `#f8f9fa` | `#f3efe4` | `#09090b` | Page canvas |
| `--panel` | `#ffffff` | `#fbf8ef` | `#111318` | Card & table container surface |
| `--panel-subtle` | `#f1f5f4` | `#ebe5d5` | `#181b22` | Nested block / table header |
| `--border` | `#d8e0de` | `#cfc6b2` | `#242933` | 1px hairlines |
| `--ink` | `#112224` | `#173a37` | `#f4f6f7` | Primary text |
| `--muted` | `#526466` | `#4d615c` | `#94a3a8` | Secondary labels & metadata |
| `--accent` | `#0d6e78` | `#0d6e78` | `#22a6b3` | Primary teal accent (1 filled CTA per view) |
| `--accent-hover` | `#09545c` | `#09545c` | `#198a96` | Primary hover |
| `--status-derived` | `#1f7a5a` | `#26745d` | `#34d399` | Verified / derived badge |
| `--status-owed` | `#b45309` | `#94651c` | `#fbbf24` | Priced / host terms / warning badge |
| `--status-open` | `#b91c1c` | `#a54427` | `#f87171` | Open proof obligation / missing path |
| `--status-planned` | `#4b5563` | `#64748b` | `#94a3b8` | Planned / imagined / neutral badge |

## Interaction & Layout Rules

- **Frame:** `max-width: 1760px`, `24px` outer gutters, minimal chrome header with snapshot SHA badge, search bar, and 3-way theme selector (`Light` / `Medium` / `Dark`).
- **Cards:** Bordered card layout (`border: 1px solid var(--border)`, `border-radius: 12px`, `padding: 1.25rem`).
- **One primary filled button per view:** Primary action uses `--accent`; navigation rows and obligations are links or bordered ghost controls.
- **Z-index discipline:** Dropdown filter popovers use `relative z-30`; sticky table headers use `sticky top-0 z-10`.
- **Charts:** Apache ECharts (`echarts`), 1 chart per row (`grid-cols-1`) with theme-aware tooltips and click-to-filter drill-down.
- **No emoji, no decorative illustrations.**
