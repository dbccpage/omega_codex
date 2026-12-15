// The ContextOutcome wire as the web reads it (UX-07). This is a reading of
// the Rust type omega_types::context_outcome::ContextOutcome (BS-05), which
// owns the shape; it is not a second schema. tests/solve_residual.test.mjs
// parses every golden fixture that Rust writes, so a drift between the two
// fails there. The engine's type is authority for the shape; when it
// changes, this file is reconciled to it, never the other way round.
// AuthorityEffect: None.

export type PriceUnit = "microusd" | "work_units" | "instrument_cost";
export type PriceWire = "unknown" | { unit: PriceUnit; value: string };
export type ResidualCause = "compute" | "no_known_answer" | "time";

export type ResidualWire = {
  cause: ResidualCause;
  scope_refused: string[];
  scope_not_refused: string[];
  price: PriceWire;
  replay_ref: string | null;
  would_change: string[];
};

export type ContextOutcomeWire =
  | { kind: "resolved"; result: unknown }
  | { kind: "residual"; residual: ResidualWire }
  | { kind: "refused"; code: string; scope: string }
  | { kind: "stopped"; by: string; at_step: string | number };

// BS-06 census, when a run record carries one (not yet on the BS-05 wire).
// The identity is BS-06's, verbatim: open = eligible - selected - pruned.
export type CensusWire = { eligible: string | number; selected: string | number; pruned: string | number; open: string | number };

export type PriceView = { known: false; text: "unknown" } | { known: true; unit: PriceUnit; text: string };

export type OutcomeView =
  | { kind: "resolved"; headline: string; result: unknown }
  | {
      kind: "residual";
      headline: string;
      cause: ResidualCause;
      causeLabel: string;
      established: string[];
      declined: string[];
      price: PriceView;
      replay: string;
      wouldChange: string[];
    }
  | { kind: "refused"; headline: string; code: string; scope: string }
  | { kind: "stopped"; headline: string; by: string; atStep: string };

export type ViewRefusal = { ok: false; code: string; detail: string };
export type Viewed<T> = { ok: true; view: T } | ViewRefusal;
