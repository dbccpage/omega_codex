import RelationalDecompositions

/-!
# CochainHodgeAndFsp — ExactRat, WIR Bridge, Cochain/Hodge/DHNF, TSNF, BSS-NF & MIC-NF

AuthorityEffect: None. `certified_implies_authorized: false`.

Promotes Section 1 (`ExactRat`), Section 8 (`WIR-Relvar Bridge`), Section 9
(cochain exactness, `GBQNF`, `MSSN-BQNF` `K0` nilpotence, rational quotient,
binary sign switching, `HodgeComplex` / `DHNF` uniqueness, `TSNF` 2-simplex
nilpotence), and Section 10 (`BSS-NF` odd-cycle obstruction, `MIC-NF` meron
involution cancellation) from staged `atlas/ANA-057-NORMAL-FORMS/lean4/NormalForms.lean`.

Discharges:
- `obl.bridge.lossless_relvar_encoding`: `wir_bridge_lossless`.
- `obl.bssnf.holonomy_soundness`: `bssnf_walk_holonomy`, `bssnf_odd_cycle_obstruction`.
- `obl.micnf.involution_cancellation_soundness`: `micnf_paired_cancels`,
  `micnf_survivor_sum_eq`, `micnf_partition_sum_positive`.
- `mssn.bqnf.nilpotence`: `mssn_k0_nilpotence`.
- `DHNF` abstract Hodge orthogonality & uniqueness: `dhnf_decomposition_unique`.

Exact duplicates of extremum/quantile routing (`NF-10`, `NF-11`) stay exclusively
in `NormalFormsCore.lean`. No Mathlib, no `sorry`, no `admit`, no custom `axiom`,
no `native_decide`, no `Classical.choice`.
-/

set_option autoImplicit false

namespace NormalForms.CochainHodgeAndFsp

open NormalForms.RelationalDecompositions

/-! ## 1. Exact Rational Arithmetic -/

structure ExactRat where
  num : Int
  den : Nat
  denPos : 0 < den
  deriving Repr

def ExactRat.zero : ExactRat := ⟨0, 1, by omega⟩
def ExactRat.one : ExactRat := ⟨1, 1, by omega⟩
def ExactRat.ofInt (z : Int) : ExactRat := ⟨z, 1, by omega⟩

def ExactRat.equiv (p q : ExactRat) : Prop :=
  p.num * Int.ofNat q.den = q.num * Int.ofNat p.den

def ExactRat.equivB (p q : ExactRat) : Bool :=
  decide (p.num * Int.ofNat q.den = q.num * Int.ofNat p.den)

def ExactRat.le (p q : ExactRat) : Prop :=
  p.num * Int.ofNat q.den ≤ q.num * Int.ofNat p.den

def ExactRat.leB (p q : ExactRat) : Bool :=
  decide (p.num * Int.ofNat q.den ≤ q.num * Int.ofNat p.den)

def ExactRat.add (p q : ExactRat) : ExactRat :=
  ⟨p.num * Int.ofNat q.den + q.num * Int.ofNat p.den,
   p.den * q.den,
   Nat.mul_pos p.denPos q.denPos⟩

def ExactRat.neg (p : ExactRat) : ExactRat :=
  ⟨-p.num, p.den, p.denPos⟩

def ExactRat.sub (p q : ExactRat) : ExactRat :=
  ExactRat.add p (ExactRat.neg q)

def ExactRat.abs (p : ExactRat) : ExactRat :=
  ⟨Int.ofNat p.num.natAbs, p.den, p.denPos⟩

def ExactRat.l1Norm : List ExactRat → ExactRat
  | [] => ExactRat.zero
  | x :: xs => ExactRat.add (ExactRat.abs x) (ExactRat.l1Norm xs)

theorem ExactRat.equiv_refl (p : ExactRat) : ExactRat.equiv p p := rfl

theorem ExactRat.equiv_symm {p q : ExactRat} (h : ExactRat.equiv p q) : ExactRat.equiv q p :=
  h.symm

theorem ExactRat.equiv_trans {p q r : ExactRat}
    (h1 : ExactRat.equiv p q) (h2 : ExactRat.equiv q r) : ExactRat.equiv p r := by
  unfold ExactRat.equiv at *
  have hqd : Int.ofNat q.den ≠ 0 :=
    Int.ofNat_ne_zero.mpr (Nat.ne_of_gt q.denPos)
  have hmul : (p.num * Int.ofNat r.den) * Int.ofNat q.den =
              (r.num * Int.ofNat p.den) * Int.ofNat q.den := by
    calc
      (p.num * Int.ofNat r.den) * Int.ofNat q.den
          = (p.num * Int.ofNat q.den) * Int.ofNat r.den := by
              rw [Int.mul_assoc, Int.mul_comm (Int.ofNat r.den) (Int.ofNat q.den), ← Int.mul_assoc]
      _   = (q.num * Int.ofNat p.den) * Int.ofNat r.den := by rw [h1]
      _   = (q.num * Int.ofNat r.den) * Int.ofNat p.den := by
              rw [Int.mul_assoc, Int.mul_comm (Int.ofNat p.den) (Int.ofNat r.den), ← Int.mul_assoc]
      _   = (r.num * Int.ofNat q.den) * Int.ofNat p.den := by rw [h2]
      _   = (r.num * Int.ofNat p.den) * Int.ofNat q.den := by
              rw [Int.mul_assoc, Int.mul_comm (Int.ofNat q.den) (Int.ofNat p.den), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hqd hmul

/-! ## 2. WIR-to-Relvar Bridge (`obl.bridge.lossless_relvar_encoding`) -/

inductive WIRCol where
  | source_id
  | target_id
  deriving DecidableEq, Repr

def wirToRelvar {V : Type} (edges : List (V × V)) : Relation WIRCol V :=
  edges.map (fun p => fun col => match col with | .source_id => p.1 | .target_id => p.2)

def relvarToWIR {V : Type} (r : Relation WIRCol V) : List (V × V) :=
  r.map (fun t => (t .source_id, t .target_id))

theorem wir_bridge_lossless {V : Type} (edges : List (V × V)) :
    relvarToWIR (wirToRelvar edges) = edges := by
  induction edges with
  | nil => rfl
  | cons p ps ih =>
    unfold wirToRelvar relvarToWIR at *
    dsimp [List.map]
    rw [ih]

/-! ## 3. Cochain Complex, GBQNF, MSSN `K0`, Rational Quotient & Sign Switching -/

inductive GbqnfTerminal where
  | Preserve
  | Repair
  | Invalidate
  | Escalate
  | ClosureFailure
  deriving DecidableEq, Repr

structure CochainComplex (C0 C1 C2 : Type) where
  zero1 : C1
  zero2 : C2
  d0 : C0 → C1
  d1 : C1 → C2
  nilpotent : ∀ α : C0, d1 (d0 α) = zero2

def CochainComplex.IsExact {C0 C1 C2 : Type} (K : CochainComplex C0 C1 C2) (ω : C1) : Prop :=
  ∃ α : C0, K.d0 α = ω

def CochainComplex.IsClosed {C0 C1 C2 : Type} (K : CochainComplex C0 C1 C2) (ω : C1) : Prop :=
  K.d1 ω = K.zero2

theorem cochain_exact_implies_closed {C0 C1 C2 : Type}
    (K : CochainComplex C0 C1 C2) (ω : C1) (hex : K.IsExact ω) : K.IsClosed ω := by
  match hex with
  | ⟨α, hα⟩ => rw [← hα]; exact K.nilpotent α

def routeGBQNF {C0 C1 C2 : Type} [DecidableEq C1] [DecidableEq C2]
    (K : CochainComplex C0 C1 C2) (ω : C1) (alphaWitness : Option C0) : GbqnfTerminal :=
  if ω = K.zero1 then .Preserve
  else if K.d1 ω ≠ K.zero2 then .ClosureFailure
  else
    match alphaWitness with
    | some α => if K.d0 α = ω then .Repair else .Invalidate
    | none => .Escalate

theorem gbqnf_exact_witness_repairs {C0 C1 C2 : Type} [DecidableEq C1] [DecidableEq C2]
    (K : CochainComplex C0 C1 C2) (ω : C1) (α : C0) (hnz : ω ≠ K.zero1) :
    routeGBQNF K ω (some α) = .Repair ↔ K.d0 α = ω := by
  dsimp [routeGBQNF]
  rw [ite_eq_right hnz]
  cases decEq (K.d0 α) ω with
  | isTrue h =>
    have closed : K.d1 ω = K.zero2 := cochain_exact_implies_closed K ω ⟨α, h⟩
    rw [ite_eq_right (fun hne => hne closed), ite_eq_left h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  | isFalse h =>
    cases decEq (K.d1 ω) K.zero2 with
    | isTrue closed =>
      rw [ite_eq_right (fun hne => hne closed), ite_eq_right h]
      exact ⟨fun hcon => GbqnfTerminal.noConfusion hcon, fun heq => False.elim (h heq)⟩
    | isFalse hopen =>
      rw [ite_eq_left hopen]
      exact ⟨fun hcon => GbqnfTerminal.noConfusion hcon, fun heq => False.elim (h heq)⟩

def d1_K0 (b : Fin 5 → Int) : Fin 4 → Int
  | ⟨0, _⟩ => -(b ⟨0, by omega⟩) - (b ⟨2, by omega⟩) - (b ⟨3, by omega⟩)
  | ⟨1, _⟩ =>  (b ⟨0, by omega⟩) - (b ⟨1, by omega⟩) - (b ⟨4, by omega⟩)
  | ⟨2, _⟩ =>  (b ⟨1, by omega⟩) + (b ⟨2, by omega⟩)
  | ⟨3, _⟩ =>  (b ⟨3, by omega⟩) + (b ⟨4, by omega⟩)

def d2_K0 (c : Int) : Fin 5 → Int
  | ⟨0, _⟩ =>  c
  | ⟨1, _⟩ =>  c
  | ⟨2, _⟩ => -c
  | ⟨3, _⟩ =>  0
  | ⟨4, _⟩ =>  0

theorem mssn_k0_nilpotence (c : Int) (v : Fin 4) : d1_K0 (d2_K0 c) v = 0 := by
  match v with
  | ⟨0, _⟩ => dsimp [d1_K0, d2_K0]; omega
  | ⟨1, _⟩ => dsimp [d1_K0, d2_K0]; omega
  | ⟨2, _⟩ => dsimp [d1_K0, d2_K0]; omega
  | ⟨3, _⟩ => dsimp [d1_K0, d2_K0]

structure RationalQuotientNormalizer (C0 C1 : Type) where
  sub : C1 → C1 → C1
  d0 : C0 → C1
  norm : C1 → C1
  gauge : C1 → C0
  isCanonicalRep : C1 → Prop
  soundness : ∀ c, sub c (norm c) = d0 (gauge c)
  repFixed : ∀ c, isCanonicalRep c → norm c = c
  normIsRep : ∀ c, isCanonicalRep (norm c)
  completeness : ∀ c1 c2, (∃ α, sub c1 c2 = d0 α) → norm c1 = norm c2

theorem rational_quotient_idempotent {C0 C1 : Type}
    (N : RationalQuotientNormalizer C0 C1) (c : C1) :
    N.norm (N.norm c) = N.norm c :=
  N.repFixed (N.norm c) (N.normIsRep c)

structure GraphEdge (V : Type) where
  u : V
  v : V
  deriving DecidableEq, Repr

def applySignSwitch {V : Type} (α : V → Bool) (s : GraphEdge V → Bool) (e : GraphEdge V) : Bool :=
  xor (s e) (xor (α e.u) (α e.v))

theorem sign_switch_involutive {V : Type} (α : V → Bool) (s : GraphEdge V → Bool) (e : GraphEdge V) :
    applySignSwitch α (applySignSwitch α s) e = s e := by
  unfold applySignSwitch
  cases s e <;> cases α e.u <;> cases α e.v <;> rfl

theorem sign_switch_compose {V : Type} (α β : V → Bool) (s : GraphEdge V → Bool) (e : GraphEdge V) :
    applySignSwitch α (applySignSwitch β s) e =
      applySignSwitch (fun v => xor (α v) (β v)) s e := by
  dsimp [applySignSwitch]
  cases s e <;> cases α e.u <;> cases α e.v <;> cases β e.u <;> cases β e.v <;> rfl

/-! ## 4. Discrete Hodge Complex (`DHNF`) & TSNF 2-Simplex Nilpotence -/

structure HodgeComplex (C0 C1 C2 : Type) where
  zero0 : C0
  zero1 : C1
  zero2 : C2
  add1 : C1 → C1 → C1
  neg1 : C1 → C1
  sub0 : C0 → C0 → C0
  sub2 : C2 → C2 → C2
  d0 : C0 → C1
  d1 : C1 → C2
  d0star : C1 → C0
  d1star : C2 → C1
  ip0 : C0 → C0 → Int
  ip1 : C1 → C1 → Int
  ip2 : C2 → C2 → Int
  add1_comm : ∀ x y, add1 x y = add1 y x
  add1_assoc : ∀ x y z, add1 (add1 x y) z = add1 x (add1 y z)
  add1_zero : ∀ x, add1 x zero1 = x
  add1_neg : ∀ x, add1 x (neg1 x) = zero1
  d0_sub : ∀ p1 p2, d0 (sub0 p1 p2) = add1 (d0 p1) (neg1 (d0 p2))
  d1star_sub : ∀ q1 q2, d1star (sub2 q1 q2) = add1 (d1star q1) (neg1 (d1star q2))
  ip1_symm : ∀ x y, ip1 x y = ip1 y x
  ip1_add_left : ∀ x y z, ip1 (add1 x y) z = ip1 x z + ip1 y z
  ip1_neg_left : ∀ x y, ip1 (neg1 x) y = -(ip1 x y)
  ip1_zero_left : ∀ y, ip1 zero1 y = 0
  ip1_posdef : ∀ x, ip1 x x = 0 → x = zero1
  ip0_zero_right : ∀ p, ip0 p zero0 = 0
  ip2_zero_right : ∀ q, ip2 q zero2 = 0
  adj_d0 : ∀ p v, ip1 (d0 p) v = ip0 p (d0star v)
  adj_d1 : ∀ q v, ip1 (d1star q) v = ip2 q (d1 v)
  nilpotent : ∀ p, d1 (d0 p) = zero2

def HodgeComplex.IsHarmonic {C0 C1 C2 : Type} (H : HodgeComplex C0 C1 C2) (h : C1) : Prop :=
  H.d1 h = H.zero2 ∧ H.d0star h = H.zero0

theorem hodge_exact_ortho_coexact {C0 C1 C2 : Type}
    (H : HodgeComplex C0 C1 C2) (p : C0) (q : C2) :
    H.ip1 (H.d0 p) (H.d1star q) = 0 := by
  rw [H.ip1_symm, H.adj_d1, H.nilpotent, H.ip2_zero_right]

theorem hodge_exact_ortho_harmonic {C0 C1 C2 : Type}
    (H : HodgeComplex C0 C1 C2) (p : C0) (h : C1) (hh : H.IsHarmonic h) :
    H.ip1 (H.d0 p) h = 0 := by
  rw [H.adj_d0, hh.2, H.ip0_zero_right]

theorem hodge_coexact_ortho_harmonic {C0 C1 C2 : Type}
    (H : HodgeComplex C0 C1 C2) (q : C2) (h : C1) (hh : H.IsHarmonic h) :
    H.ip1 (H.d1star q) h = 0 := by
  rw [H.adj_d1, hh.1, H.ip2_zero_right]

private theorem hodge_sub_eq_zero_iff {C0 C1 C2 : Type}
    (H : HodgeComplex C0 C1 C2) (x y : C1)
    (hsub : H.add1 x (H.neg1 y) = H.zero1) : x = y := by
  have h1 : H.add1 (H.add1 x (H.neg1 y)) y = H.add1 H.zero1 y := congrArg (fun z => H.add1 z y) hsub
  rw [H.add1_assoc, H.add1_comm (H.neg1 y) y, H.add1_neg, H.add1_zero] at h1
  rw [H.add1_comm H.zero1 y, H.add1_zero] at h1
  exact h1

theorem dhnf_decomposition_unique {C0 C1 C2 : Type}
    (H : HodgeComplex C0 C1 C2)
    (p1 p2 : C0) (h1 h2 : C1) (q1 q2 : C2)
    (hh1 : H.IsHarmonic h1) (hh2 : H.IsHarmonic h2)
    (heq : H.add1 (H.add1 (H.d0 p1) h1) (H.d1star q1) =
           H.add1 (H.add1 (H.d0 p2) h2) (H.d1star q2)) :
    H.d0 p1 = H.d0 p2 ∧ h1 = h2 ∧ H.d1star q1 = H.d1star q2 := by
  have dot (w : C1) := congrArg (fun v => H.ip1 v w) heq
  have separate (x y w : C1) (hw : w = H.add1 x (H.neg1 y))
      (h : H.ip1 x w = H.ip1 y w) : x = y := by
    apply hodge_sub_eq_zero_iff H
    rw [← hw]
    apply H.ip1_posdef
    calc
      H.ip1 w w = H.ip1 (H.add1 x (H.neg1 y)) w := congrArg (fun v => H.ip1 v w) hw
      _ = 0 := by rw [H.ip1_add_left, H.ip1_neg_left, h]; omega
  have e : H.d0 p1 = H.d0 p2 := by
    apply separate _ _ _ (H.d0_sub p1 p2)
    have h := dot (H.d0 (H.sub0 p1 p2))
    rw [H.ip1_add_left, H.ip1_add_left, H.ip1_add_left, H.ip1_add_left] at h
    rw [H.ip1_symm h1, H.ip1_symm h2, H.ip1_symm (H.d1star q1), H.ip1_symm (H.d1star q2)] at h
    rw [hodge_exact_ortho_harmonic H _ _ hh1, hodge_exact_ortho_harmonic H _ _ hh2,
        hodge_exact_ortho_coexact H _ q1, hodge_exact_ortho_coexact H _ q2] at h
    omega
  have c : H.d1star q1 = H.d1star q2 := by
    apply separate _ _ _ (H.d1star_sub q1 q2)
    have h := dot (H.d1star (H.sub2 q1 q2))
    rw [H.ip1_add_left, H.ip1_add_left, H.ip1_add_left, H.ip1_add_left] at h
    rw [H.ip1_symm h1, H.ip1_symm h2] at h
    rw [hodge_coexact_ortho_harmonic H _ _ hh1, hodge_coexact_ortho_harmonic H _ _ hh2,
        hodge_exact_ortho_coexact H p1 _, hodge_exact_ortho_coexact H p2 _] at h
    omega
  refine ⟨e, separate h1 h2 _ rfl ?_, c⟩
  have h := dot (H.add1 h1 (H.neg1 h2))
  rw [H.ip1_add_left, H.ip1_add_left, H.ip1_add_left, H.ip1_add_left, e, c] at h
  omega

def triangleBoundaryOfBoundary (eval : Nat → Int) (a b c : Nat) : Int :=
  (eval c - eval b) - (eval c - eval a) + (eval b - eval a)

theorem tsnf_boundary_nilpotence_2simplex (eval : Nat → Int) (a b c : Nat) :
    triangleBoundaryOfBoundary eval a b c = 0 := by
  unfold triangleBoundaryOfBoundary
  omega

/-! ## 5. FSP: BSS-NF Cycle Holonomy & MIC-NF Meron Involution Cancellation -/

structure SignedEdge (V : Type) where
  src : V
  dst : V
  bit : Bool
  deriving DecidableEq, Repr

def SatisfiesGauge {V : Type} (α : V → Bool) (edges : List (SignedEdge V)) : Prop :=
  ∀ e, memP e edges → xor (α e.src) (α e.dst) = e.bit

def IsWalk {V : Type} : V → V → List (SignedEdge V) → Prop
  | u, v, [] => u = v
  | u, v, e :: rest => e.src = u ∧ IsWalk e.dst v rest

def walkHolonomy {V : Type} : List (SignedEdge V) → Bool
  | [] => false
  | e :: rest => xor e.bit (walkHolonomy rest)

theorem bssnf_walk_holonomy {V : Type} (α : V → Bool) :
    ∀ (u v : V) (es : List (SignedEdge V)),
      IsWalk u v es → SatisfiesGauge α es →
      walkHolonomy es = xor (α u) (α v)
  | u, v, [], hwalk, _ => by
    rw [hwalk]; unfold walkHolonomy; cases α v <;> rfl
  | u, v, e :: rest, ⟨hsrc, hrest⟩, hgauge => by
    have he : xor (α e.src) (α e.dst) = e.bit := hgauge e (Or.inl rfl)
    have hsub : SatisfiesGauge α rest := fun e' hm => hgauge e' (Or.inr hm)
    have ih := bssnf_walk_holonomy α e.dst v rest hrest hsub
    unfold walkHolonomy
    rw [ih, ← he, hsrc]
    cases α u <;> cases α e.dst <;> cases α v <;> rfl

theorem bssnf_odd_cycle_obstruction {V : Type} (v0 : V) (C : List (SignedEdge V))
    (hcycle : IsWalk v0 v0 C) (hodd : walkHolonomy C = true) :
    ¬ ∃ α : V → Bool, SatisfiesGauge α C := by
  intro ⟨α, hgauge⟩
  have heven := bssnf_walk_holonomy α v0 v0 C hcycle hgauge
  rw [hodd] at heven
  cases h : α v0 <;> rw [h] at heven <;> exact Bool.noConfusion heven

def signedVal (w : Nat) (s : Bool) : Int :=
  match s with
  | true => Int.ofNat w
  | false => -(Int.ofNat w)

def sumSigned {α : Type} (w : α → Nat) (s : α → Bool) : List α → Int
  | [] => 0
  | x :: xs => signedVal (w x) (s x) + sumSigned w s xs

def sumPosWeights {α : Type} (w : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => w x + sumPosWeights w xs

theorem sumSigned_append {α : Type} (w : α → Nat) (s : α → Bool) :
    ∀ xs ys : List α, sumSigned w s (xs ++ ys) = sumSigned w s xs + sumSigned w s ys
  | [], ys => by dsimp [sumSigned]; omega
  | x :: xs, ys => by dsimp [sumSigned]; rw [sumSigned_append w s xs ys]; omega

def flattenPairs {α : Type} : List (α × α) → List α
  | [] => []
  | (x, y) :: rest => x :: y :: flattenPairs rest

structure MeronInvolutionWitness (α : Type) where
  weight : α → Nat
  sign : α → Bool
  xi : α → α
  paired : List (α × α)
  survivors : List α
  weightPos : ∀ x, 0 < weight x
  pairMatchesXi : ∀ p, memP p paired → p.2 = xi p.1
  involutive : ∀ p, memP p paired → xi (xi p.1) = p.1
  fixedPointFree : ∀ p, memP p paired → xi p.1 ≠ p.1
  signReversing : ∀ p, memP p paired → sign (xi p.1) = !(sign p.1)
  weightPreserving : ∀ p, memP p paired → weight (xi p.1) = weight p.1
  survivorsPositive : ∀ y, memP y survivors → sign y = true
  survivorsNonEmpty : ∃ y, memP y survivors

theorem micnf_paired_cancels {α : Type} (M : MeronInvolutionWitness α) :
    ∀ ps : List (α × α),
      (∀ p, memP p ps → memP p M.paired) →
      sumSigned M.weight M.sign (flattenPairs ps) = 0
  | [], _ => rfl
  | (x, y) :: rest, hsub => by
    have hp : memP (x, y) M.paired := hsub (x, y) (Or.inl rfl)
    have hy : y = M.xi x := M.pairMatchesXi (x, y) hp
    have hs : M.sign (M.xi x) = !(M.sign x) := M.signReversing (x, y) hp
    have hw : M.weight (M.xi x) = M.weight x := M.weightPreserving (x, y) hp
    have hrest := micnf_paired_cancels M rest (fun p hm => hsub p (Or.inr hm))
    dsimp [flattenPairs, sumSigned]
    rw [hrest, hy, hs, hw]
    cases M.sign x <;> dsimp [signedVal, Bool.not] <;> omega

theorem micnf_survivor_sum_eq {α : Type} (M : MeronInvolutionWitness α) :
    ∀ ys : List α, (∀ y, memP y ys → M.sign y = true) →
      sumSigned M.weight M.sign ys = Int.ofNat (sumPosWeights M.weight ys)
  | [], _ => rfl
  | y :: ys, hpos => by
    have hy : M.sign y = true := hpos y (Or.inl rfl)
    have ih := micnf_survivor_sum_eq M ys (fun z hz => hpos z (Or.inr hz))
    dsimp [sumSigned, sumPosWeights]
    rw [hy, ih]
    dsimp [signedVal]

theorem micnf_partition_sum_positive {α : Type} (M : MeronInvolutionWitness α) :
    sumSigned M.weight M.sign (flattenPairs M.paired ++ M.survivors) =
      Int.ofNat (sumPosWeights M.weight M.survivors) ∧
    0 < sumPosWeights M.weight M.survivors := by
  constructor
  · rw [sumSigned_append, micnf_paired_cancels M M.paired (fun _ h => h),
        micnf_survivor_sum_eq M M.survivors M.survivorsPositive]
    omega
  · match M.survivorsNonEmpty with
    | ⟨y0, hy0⟩ =>
      have hpos : ∀ ys : List α, memP y0 ys → 0 < sumPosWeights M.weight ys := by
        intro ys
        induction ys with
        | nil => intro h; exact False.elim h
        | cons z zs ih =>
          intro h
          dsimp [sumPosWeights]
          cases h with
          | inl _ => have hz := M.weightPos z; omega
          | inr hmem => have hzs := ih hmem; omega
      exact hpos M.survivors hy0

#print axioms ExactRat.equiv_refl
#print axioms ExactRat.equiv_symm
#print axioms ExactRat.equiv_trans
#print axioms wir_bridge_lossless
#print axioms cochain_exact_implies_closed
#print axioms gbqnf_exact_witness_repairs
#print axioms mssn_k0_nilpotence
#print axioms rational_quotient_idempotent
#print axioms sign_switch_involutive
#print axioms sign_switch_compose
#print axioms hodge_exact_ortho_coexact
#print axioms hodge_exact_ortho_harmonic
#print axioms hodge_coexact_ortho_harmonic
#print axioms dhnf_decomposition_unique
#print axioms tsnf_boundary_nilpotence_2simplex
#print axioms bssnf_walk_holonomy
#print axioms bssnf_odd_cycle_obstruction
#print axioms sumSigned_append
#print axioms micnf_paired_cancels
#print axioms micnf_survivor_sum_eq
#print axioms micnf_partition_sum_positive

end NormalForms.CochainHodgeAndFsp
