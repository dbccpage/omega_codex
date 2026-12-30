import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.HullPolytopes
import Gln.GaussianModel.MaassForms.Variety.Divisor.Petridis
import Gln.GaussianModel.MaassForms.Variety.Hull.CoveringsInclusions

noncomputable section

namespace FormsAsCovers.Blur.Long
open GaussianFoundations GaussianFoundations.Galois Maass Grand.Count Filter Topology

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {I : Type} {Λ Λ' : ℝ}

variable (k) in
def Inside (X Y : Sys Ω) : Prop := ∀ ⦃M : Sys Ω⦄ ⦃Λ Λ'⦄, M.Over k ⊤ → 0 ≤ Λ → Λ ≤ Λ' → (X * M).hull k Λ' - (X * M).hull k Λ ≤ (Y * M).hull k Λ' - (Y * M).hull k Λ

theorem Inside.of_incl [Complete Ω] {X Y : Sys Ω} (h : Sys.Incl k 0 X Y) (r : k.Rich) (x : X.Over k ⊤) (y : Y.Over k ⊤) : Inside k X Y := fun M Λ Λ' m l o => by
  obtain ⟨Q, N, A, N', A', q, z, e, e', le, d, g⟩ := h.mul_right M
  have n := (Sys.over_sys.1 (e ▸ (x.mul m).mul (Sys.over_const q z))).1
  have same {Λ} (l : 0 ≤ Λ) : (X * M).hull k Λ = (sys N A').hull k Λ := by
    rw [← Sys.hull_mul_const r (x.mul m).source (Sys.over_const q z) l, ← e]
    simpa using Sys.hull_mul_congr n (Sys.Over.one (F := k)).source l (by simpa using d)
  have rank : exc N A' = exc N' A' := by
    rw [zero_mul, exc, ← sup_assoc, sup_eq_left.2 le] at g
    exact le_antisymm (by gcongr) (by unfold exc; linarith)
  rw [same l, same (l.trans o), ← e']
  simp only [Sys.hull_eq_div, ← sub_div, Sys.rank_sys, rank]
  exact div_le_div_of_nonneg_right ((Sys.isSub_sys n le A').unnormalisedHull_sub_le (e' ▸ y.mul m).source l o) (exc_nonneg ..)

variable (k I) in
structure Evens where
  𝒰 : Ultrafilter I
  unbounded : Unbounded (𝒰 : Filter I)
  rich : k.Rich
  swaps : k.Swaps ⊤
  even : Submonoid (I → Sys Ω)
  systems {E : I → Sys Ω} : E ∈ even → Systems k 𝒰 E

namespace Evens
variable (𝓕 : Evens k I) (X Y : I → Sys Ω)

structure Incl : Prop where
  out : ∀ᶠ n in 𝓕.𝒰, Inside k (X n) (Y n)

structure Bounded : Prop where
  «over» : Systems k 𝓕.𝒰 X
  incl : ∃ E ∈ 𝓕.even, 𝓕.Incl X E

protected structure Pad where
  sys : I → Sys Ω
  unit : I → ℝ
  unit_pos (n : I) : 0 < unit n
  bounded : 𝓕.Bounded sys

variable {𝓕 X Y} {Z : I → Sys Ω}

theorem Pad.over (T : 𝓕.Pad) : Systems k 𝓕.𝒰 T.sys := T.bounded.over

namespace Incl
theorem refl : 𝓕.Incl X X := ⟨.of_forall fun _ _ _ _ _ _ _ => le_rfl⟩
theorem comp (h : 𝓕.Incl X Y) (h' : 𝓕.Incl Y Z) : 𝓕.Incl X Z := ⟨(h.1.and h'.1).mono fun _ h _ _ _ m l o => (h.1 m l o).trans (h.2 m l o)⟩

theorem mul_right (h : 𝓕.Incl X Y) (z : Systems k 𝓕.𝒰 Z) : 𝓕.Incl (X * Z) (Y * Z) :=
  ⟨(h.1.and z).mono fun _ h _ _ _ m l o => by simpa only [Pi.mul_apply, mul_assoc] using h.1 (h.2.mul m) l o⟩

theorem mul_left (h : 𝓕.Incl X Y) (z : Systems k 𝓕.𝒰 Z) : 𝓕.Incl (Z * X) (Z * Y) := by simpa only [mul_comm] using h.mul_right z

theorem hullIn_sub {κ} (h : 𝓕.Incl X Y) (x : Systems k 𝓕.𝒰 X) (y : Systems k 𝓕.𝒰 Y) (p : ∀ n, 0 < κ n) (l : 0 ≤ Λ) (o : Λ ≤ Λ') :
    hullIn k 𝓕.𝒰 X κ Λ' - hullIn k 𝓕.𝒰 X κ Λ ≤ hullIn k 𝓕.𝒰 Y κ Λ' - hullIn k 𝓕.𝒰 Y κ Λ :=
  le_of_tendsto_of_tendsto ((tendsto_hullIn x p (l.trans o)).sub (tendsto_hullIn x p l)) ((tendsto_hullIn y p (l.trans o)).sub (tendsto_hullIn y p l)) <| h.1.mono fun n h => by
    simpa only [mul_one, sub_div] using div_le_div_of_nonneg_right (h .one (mul_nonneg l (p n).le) (mul_le_mul_of_nonneg_right o (p n).le)) (p n).le

theorem hullIn_le {κ} (h : 𝓕.Incl X Y) (x : Systems k 𝓕.𝒰 X) (y : Systems k 𝓕.𝒰 Y) (p : ∀ n, 0 < κ n) (l : 0 ≤ Λ) : hullIn k 𝓕.𝒰 X κ Λ ≤ hullIn k 𝓕.𝒰 Y κ Λ := by
  simpa using h.hullIn_sub x y p le_rfl l
end Incl

theorem incl_mul [Complete Ω] (x : Systems k 𝓕.𝒰 X) (y : Systems k 𝓕.𝒰 Y) : 𝓕.Incl X (X * Y) :=
  ⟨(x.and y).mono fun _ h => .of_incl (Sys.incl_mul 𝓕.rich 𝓕.swaps _ h.2) 𝓕.rich h.1 (h.1.mul h.2)⟩

theorem Incl.bounded (h : 𝓕.Incl X Y) (x : Systems k 𝓕.𝒰 X) (y : 𝓕.Bounded Y) : 𝓕.Bounded X := ⟨x, y.2.imp fun _ => .imp_right h.comp⟩
theorem Bounded.one : 𝓕.Bounded 1 := ⟨.one, 1, one_mem _, .refl⟩

theorem Bounded.mul : 𝓕.Bounded X → 𝓕.Bounded Y → 𝓕.Bounded (X * Y) := fun ⟨x, _, m, a⟩ ⟨y, _, n, b⟩ =>
  ⟨x.mul y, _, mul_mem m n, (a.mul_right y).comp (b.mul_left (𝓕.systems m))⟩

theorem Bounded.pow (x : 𝓕.Bounded X) (j : ℕ) : 𝓕.Bounded (X ^ j) := by induction j <;> simp [pow_succ, one, mul, *]

end Evens

variable (k I) in
structure Padded extends Evens k I where
  hullOver : ℕ → (I → Sys Ω) → ℝ → ℝ
  late : ℕ → Filter toEvens.Pad
  [neBot : ∀ s, (late s).NeBot]
  tendsto (s : ℕ) {X : I → Sys Ω} {Λ : ℝ} : Systems k 𝒰 X → 0 ≤ Λ → Tendsto (fun T => hullIn k 𝒰 (T.sys * X) T.unit Λ) (late s) (𝓝 (hullOver s X Λ))
  small (s : ℕ) {X : I → Sys Ω} {Λ : ℝ} : Systems k 𝒰 X → 0 ≤ Λ → Tendsto (fun T => hullOver s (T.sys * X) Λ) (late s) (𝓝 (hullOver s X Λ))
  flat (s : ℕ) {E : I → Sys Ω} : E ∈ even → ∃ v ≥ 0, ∀ᶠ T in late s, ∀ Λ ≥ v,
    hullIn k 𝒰 (T.sys * E) T.unit Λ ≤ hullIn k 𝒰 (T.sys * E) T.unit v ∧ hullOver s (T.sys * E) Λ ≤ hullOver s (T.sys * E) v
  parts (s : ℕ) {X : I → Sys Ω} : toEvens.Bounded X → ∀ᶠ T in late s, ∀ (Y : I → Sys Ω) (θ : I → ℝ) c Λ, (∀ᶠ n in 𝒰, (Y n).IsSub k (T.sys n * X n) ∧
    (Y n).rank = (T.sys n * X n).rank ∧ (T.sys n * X n).size - (Y n).size ≤ θ n * T.unit n * (T.sys n * X n).rank) → Tendsto θ 𝒰 (𝓝 c) → 0 ≤ Λ →
    hullOver s X Λ ≤ hullOver s Y Λ + c

attribute [instance] Padded.neBot

namespace Padded
variable {𝓕 : Padded k I} {X Y : I → Sys Ω} {s : ℕ} {v : ℝ}

variable (𝓕) in
def dimOver (s : ℕ) (X : I → Sys Ω) : ℝ := limUnder atTop (𝓕.hullOver s X)

theorem hullOver_sub (s) (h : 𝓕.Incl X Y) (x : Systems k 𝓕.𝒰 X) (y : Systems k 𝓕.𝒰 Y) (l : 0 ≤ Λ) (o : Λ ≤ Λ') :
    𝓕.hullOver s X Λ' - 𝓕.hullOver s X Λ ≤ 𝓕.hullOver s Y Λ' - 𝓕.hullOver s Y Λ :=
  le_of_tendsto_of_tendsto' ((𝓕.tendsto s x (l.trans o)).sub (𝓕.tendsto s x l)) ((𝓕.tendsto s y (l.trans o)).sub (𝓕.tendsto s y l))
    fun T => (h.mul_left T.over).hullIn_sub (T.over.mul x) (T.over.mul y) T.unit_pos l o

theorem eq_dimOver (x : Systems k 𝓕.𝒰 X) (p : 0 ≤ v) (h : ∀ Λ ≥ v, 𝓕.hullOver s X Λ ≤ 𝓕.hullOver s X v) (l : v ≤ Λ) : 𝓕.hullOver s X Λ = 𝓕.dimOver s X :=
  have e Λ (l : v ≤ Λ) := (h Λ l).antisymm' <|
    le_of_tendsto_of_tendsto' (𝓕.tendsto s x p) (𝓕.tendsto s x (p.trans l)) fun T => hullIn_mono (T.over.mul x) T.unit_pos p l
  ((tendsto_const_nhds.congr' (eventually_atTop.2 ⟨v, e⟩)).limUnder_eq.trans (e Λ l)).symm

theorem eventually_flat (s) (x : 𝓕.Bounded X) : ∀ᶠ v in atTop, ∀ᶠ T in 𝓕.late s, (∀ Λ ≥ v, hullIn k 𝓕.𝒰 (T.sys * X) T.unit Λ = hullIn k 𝓕.𝒰 (T.sys * X) T.unit v) ∧
    𝓕.hullOver s (T.sys * X) v = 𝓕.dimOver s (T.sys * X) := by
  obtain ⟨x, E, m, i⟩ := x
  obtain ⟨v, p, h⟩ := 𝓕.flat s m
  refine eventually_atTop.2 ⟨v, fun w o => h.mono fun T h => ?_⟩
  replace x := T.over.mul x
  replace i := i.mul_left T.over
  have y := T.over.mul (𝓕.systems m)
  have e {Λ} (l : v ≤ Λ) := (hullIn_mono x T.unit_pos p l).antisymm' (by linarith [(h Λ l).1, i.hullIn_sub x y T.unit_pos p l])
  exact ⟨fun Λ l => by rw [e o, e (o.trans l)], eq_dimOver x p (fun Λ l => by linarith [(h Λ l).2, hullOver_sub s i x y p l]) o⟩

theorem hullOver_eq (s) (x : 𝓕.Bounded X) : ∀ᶠ Λ in atTop, 𝓕.hullOver s X Λ = 𝓕.dimOver s X :=
  have ⟨v, p, h⟩ := ((eventually_ge_atTop 0).and (eventually_flat s x)).exists
  eventually_atTop.2 ⟨v, fun _ => eq_dimOver x.over p fun Λ l =>
    le_of_tendsto_of_tendsto (𝓕.tendsto s x.over (p.trans l)) (𝓕.tendsto s x.over p) (h.mono fun _ h => (h.1 Λ l).le)⟩

theorem tendsto_dimOver_pad (s) (x : 𝓕.Bounded X) : Tendsto (fun T => 𝓕.dimOver s (T.sys * X)) (𝓕.late s) (𝓝 (𝓕.dimOver s X)) :=
  have ⟨_, p, h, e⟩ := ((eventually_ge_atTop 0).and ((eventually_flat s x).and (hullOver_eq s x))).exists
  e ▸ (𝓕.small s x.over p).congr' (h.mono fun _ => And.right)

theorem dimOver_nonneg (x : 𝓕.Bounded X) : 0 ≤ 𝓕.dimOver s X :=
  have ⟨_, p, e⟩ := ((eventually_ge_atTop 0).and (hullOver_eq s x)).exists
  e ▸ ge_of_tendsto' (𝓕.tendsto s x.over p) fun T => hullIn_nonneg (T.over.mul x.over) T.unit_pos p

theorem dimOver_le (h : 𝓕.Incl X Y) (x : 𝓕.Bounded X) (y : 𝓕.Bounded Y) : 𝓕.dimOver s X ≤ 𝓕.dimOver s Y :=
  have ⟨_, p, e, e'⟩ := ((eventually_ge_atTop 0).and ((hullOver_eq s x).and (hullOver_eq s y))).exists
  e ▸ e' ▸ le_of_tendsto_of_tendsto' (𝓕.tendsto s x.over p) (𝓕.tendsto s y.over p) fun T => (h.mul_left T.over).hullIn_le (T.over.mul x.over) (T.over.mul y.over) T.unit_pos p

theorem dimOver_le_mul [Complete Ω] (x : 𝓕.Bounded X) (y : 𝓕.Bounded Y) : 𝓕.dimOver s X ≤ 𝓕.dimOver s (X * Y) := dimOver_le (Evens.incl_mul x.over y.over) x (x.mul y)

theorem dimOver_congr (h : ∀ᶠ n in 𝓕.𝒰, X n = Y n) (y : 𝓕.Bounded Y) : 𝓕.dimOver s X = 𝓕.dimOver s Y :=
  have i : 𝓕.Incl X Y := ⟨h.mono fun _ e _ _ _ _ _ _ => by rw [e]⟩
  have x := i.bounded (y.over.mp (h.mono fun _ e h => e ▸ h)) y
  (dimOver_le i x y).antisymm (dimOver_le ⟨h.mono fun _ e _ _ _ _ _ _ => by rw [e]⟩ y x)

end Padded
end FormsAsCovers.Blur.Long
