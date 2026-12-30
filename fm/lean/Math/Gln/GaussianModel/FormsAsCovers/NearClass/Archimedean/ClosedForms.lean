import Gln.GaussianModel.FormsAsCovers.NearClass.Archimedean.LocalToSheaf
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.Main

namespace FormsAsCovers.Near.Arch

open Tests Space Sheaves Filter Topology Finset Infinity Infinity.Norm Setup
open MvPolynomial (X)

noncomputable section

variable {P κ : Type} [Fintype κ] {Y : Space P} {n : ℕ} {F : Setup Y} (A : Norm.Atlas n F.toFibre) (m : ℕ) (τ W D : P → ℝ) (u : κ → P → ℝ)

def trim (z W D : P → ℝ) (l : ℕ) : P → ℝ := D ⊓ (((2 * l + 4 : ℝ) • z - W) ⊔ 0)

structure Patches (P : Type) where
  (c r : ℕ → ℝ)
  (w e G : ℕ → P → ℝ)
  Θ : ℕ → Poly P

def Patches.cycle (π : Patches P) (D : P → ℝ) (i : ℕ) : Poly P := X (π.w i * (D ⊓ π.e i)) * π.Θ i

def Patches.upto (π : Patches P) (D : P → ℝ) (N : ℕ) : Poly P := ∑ i ∈ range N, π.c i • π.cycle D i

structure Expansion (π : Patches P) where
  R : ℕ → ℝ
  one_le (l) : 1 ≤ R l
  d : ℕ → F.coords
  d_eq (l) : F.z * (d l).1 = trim F.z W D l
  sized (l) : Sized (d l) (R l)
  f : ℕ → F.coords
  abs_le (i p) : |(f i).1 p| ≤ 1
  dom (i l) : F.Dom (π.r i * R l) (trim F.z W D l * (f i).1 - π.w i * (trim F.z W D l ⊓ π.e i))
  escape (i U) : IsFinite F τ U → A.Escapes W U → ∀ᶠ p in F.near F.z U, (f i).1 p = 0 ∧ π.e i p = 0
  h : Point n → ℕ → Fn n
  θ : Point n → ℕ → ExteriorFockSpace (Idx n)
  patch : ∀ x ∈ A.points W, ∀ i, (θ x i = 0 ∧ Around A x fun p _ => (f i).1 p = 0 ∧ π.e i p = 0) ∨
    HasForm A x (m + 1) (π.Θ i) (θ x i) ∧ |(h x i).1 x| ≤ 1 ∧ Around A x fun p y => (f i).1 p = (h x i).1 y
  length : ∀ x ∈ A.points W, ∀ i, A.JetLE x (m + 1) (0, (times x (h x i) (θ x i)).2) (π.r i)
  edge (i) : ∀ ε > 0, ∀ᶠ l : ℕ in atTop, ∀ x ∈ A.points (π.G i ⊓ (W - (l : ℝ) • F.z)), Size (A.short x) (2 * (m + 1)) (θ x i) ε
  decays_between_cutoffs : ∀ ε > 0, ∀ᶠ l : ℕ in atTop, ∀ i, ∀ x ∈ A.points (W - (l : ℝ) • F.z), Size (A.short x) (2 * (m + 1)) (θ x i) (π.r i * (ε / R l)) ∨
    Around A x fun p _ => (f i).1 p = π.w i p ∧ (π.w i p ≠ 0 → D p ≤ π.e i p)
  closed (i) : ∀ ε > 0, ∀ᶠ l : ℕ in atTop, ∀ x ∈ A.points (W - (l : ℝ) • F.z), A.JetLE x (m + 1) (0, (times x (h x i) (θ x i)).2) (ε / R l)
  η : Point n → Jet n
  limit : A.Limit W (m + 1) η
  decays : ∀ ε > 0, ∀ᶠ l : ℕ in atTop, ∀ x ∈ A.points (W - (l : ℝ) • F.z), A.JetLE x (m + 1) (η x) (ε / R l)
  B : ℝ
  nonneg : 0 ≤ B
  bounded : ∀ x ∈ A.points W, Size (A.short x) (2 * (m + 1)) (η x).1 B
  base : ∀ x ∈ A.points W, ∃ (β : κ → Fn n) (w : κ → ExteriorFockSpace (Idx n)),
    (∀ k, Size (A.short x) (2 * (m + 1)) (w k) B ∧ |(β k).1 x| ≤ B ∧ Around A x fun p y => u k p = D p * (β k).1 y) ∧
    A.Sums x (m + 1) (fun i => π.c i • (0, (times x (h x i) (θ x i)).2)) (∑ k, (0, (times x (β k) (w k)).2) - (0, (η x).2))

variable (F) in
structure Tidy (π : Patches P) (a : ℕ → ℝ) : Prop where
  div : W ∈ Y.Div
  depth : W ≤ τ
  nonneg : 0 ≤ D
  le : D ≤ W ⊔ 0
  tame : D ∈ F.Tame
  base (k) : u k ∈ F.Tame
  weight (i p) : |π.w i p| ≤ 1
  tube (i) : 0 ≤ π.e i ∧ π.G i ≤ π.e i
  one_le (i) : 1 ≤ π.r i
  r_le (i) : π.r i ≤ a i
  dom (i) : F.Dom (π.r i) (π.w i * (D ⊓ π.e i))
  bounded (i) : Bounded F (π.Θ i) (a i)
  summable : Summable fun i => |π.c i| * (π.r i * a i)

variable {A m τ W D u} {π : Patches P} {a : ℕ → ℝ} {U : Ultrafilter P} {l i : ℕ} {ε : ℝ}

theorem cls_zero {L} {v : P → ℝ} (e : v =ᶠ[L] 0) (h : v ∈ F.Tame) : F.cls L (X v) = 0 := (flat_zero e).cls h

theorem pos_of_deep {p} (h : 0 < (W - (l : ℝ) • F.z) p) : 0 < W p := (mul_nonneg l.cast_nonneg (F.nonneg p)).trans_lt (sub_pos.1 h)

theorem based_of_norm {ζ a b} (p : 0 ≤ a) (h : ‖F.cls (F.near F.z U) ζ‖ ≤ b) : Based F U u ζ a b := ⟨0, fun _ => ⟨zero_mem _, by simpa⟩, by simpa⟩

namespace Tidy
variable (t : Tidy F τ W D u π a)
include t
omit [Fintype κ]

theorem pos (i) : 0 < π.r i := one_pos.trans_le (t.one_le i)
theorem tame_patch (i) : π.w i * (D ⊓ π.e i) ∈ F.Tame := ⟨_, (t.pos i).le, t.dom i⟩
theorem trim_nonneg (l) : 0 ≤ trim F.z W D l := le_inf t.nonneg le_sup_right
theorem bounded_cycle (i) : Bounded F (π.cycle D i) (π.r i * (F.R * fee F) * a i) := (bounded_X (t.dom i) (t.pos i)).mul (t.bounded i)

theorem trim_eq (h : ∀ᶠ p in U, W p ≤ (l + 1) * F.z p) : trim F.z W D l =ᶠ[F.near F.z U] D :=
  ⟨(l + 2 : ℝ) • F.z - W, by have := t.div; have := F.dom.div; divisor, h.mono fun p h => by dsimp; linarith,
    fun p _ _ q => min_eq_left ((t.le p).trans (max_le_max_right _ (by dsimp at q ⊢; linarith)))⟩

theorem cycle_off (h : ∀ᶠ p in F.near F.z U, π.e i p = 0) : F.cls (F.near F.z U) (π.cycle D i) = 0 := by
  rw [Patches.cycle, map_mul, cls_zero (h.mono fun p e => by simp [e, show 0 ≤ D p from t.nonneg p]) (t.tame_patch i), zero_mul]

end Tidy

namespace Expansion
variable (E : Expansion A m τ W D u π)

def gap (i l : ℕ) : P → ℝ := trim F.z W D l * (E.f i).1 - π.w i * (trim F.z W D l ⊓ π.e i)

variable (t : Tidy F τ W D u π a)
include E t

theorem tame_gap (i l) : E.gap i l ∈ F.Tame := ⟨_, (mul_pos (t.pos i) (E.sized l).pos).le, E.dom i l⟩

theorem gap_off (h : ∀ᶠ p in F.near F.z U, (E.f i).1 p = 0 ∧ π.e i p = 0) : F.cls (F.near F.z U) (X (E.gap i l)) = 0 :=
  cls_zero (h.mono fun p e => by simp [gap, e, show 0 ≤ trim F.z W D l p from t.trim_nonneg l p]) (E.tame_gap t i l)

theorem gap_add (h : ∀ᶠ p in U, W p ≤ (l + 1) * F.z p) (i) : F.cls (F.near F.z U) (X (E.gap i l) * π.Θ i) + F.cls (F.near F.z U) (π.cycle D i) =
    F.co (F.near F.z U) (E.d l * E.f i) * F.cls (F.near F.z U) (π.Θ i) := by
  rw [Patches.cycle, map_mul, map_mul, ← add_mul, ← Setup.cls_add (E.tame_gap t i l) (t.tame_patch i), ← co_apply,
    cls_congr ((t.trim_eq h).mono fun p e => ?_) (add_mem (E.tame_gap t i l) (t.tame_patch i)) (E.d l * E.f i).2.one]
  rw [Subalgebra.coe_mul, ← mul_assoc, E.d_eq]; simp [gap, e]

theorem norm_gap (pε : 0 < ε) : ∀ᶠ l : ℕ in atTop, ∀ U, IsFinite F τ U → (∀ᶠ p in U, 0 < (W - (l : ℝ) • F.z) p) → ∀ i,
    ‖F.cls (F.near F.z U) (X (E.gap i l) * π.Θ i)‖ ≤ π.r i * a i * ε := by
  have := local_to_sheaf_const_pos F; have := F.one_le; have := rate_pos (F := F)
  filter_upwards [E.decays_between_cutoffs (ε / (F.R * fee F * rate F ^ (m + 1))) (by positivity)] with l decays_between_cutoffs U fin deep i
  have := t.pos i; have := (E.sized l).pos
  grw [← t.r_le, map_mul]
  obtain esc | ⟨x, mem, conv⟩ := Atlas.escapes_or (A := A) deep
  · rw [E.gap_off t (E.escape i U fin ⟨deep.mono fun _ => pos_of_deep, esc.2⟩), zero_mul, norm_zero]; positivity
  obtain s | e := decays_between_cutoffs i x mem
  · obtain ⟨-, off⟩ | ⟨form, -⟩ := E.patch x (conv.mem_points mem.1 (deep.mono fun _ => pos_of_deep)) i
    · rw [E.gap_off t (off.near conv mem.1), zero_mul, norm_zero]; positivity
    exact (norm_mul_le_of_le ((bounded_X (E.dom i l) (by positivity)).cls _) (form.norm_le conv mem.1 fin.1 s)).trans_eq (by field_simp)
  rw [cls_zero ((e.near conv mem.1).mono fun p e => ?_) (E.tame_gap t i l), zero_mul, norm_zero]
  · positivity
  by_cases z : π.w i p = 0
  · simp [gap, e.1, z]
  · simp [gap, e.1, show trim F.z W D l p ≤ π.e i p from (min_le_left ..).trans (e.2 z), mul_comm]

theorem norm_edge (i) (pε : 0 < ε) : ∀ᶠ l : ℕ in atTop, ∀ U, IsFinite F τ U → (∀ᶠ p in U, 0 < (π.G i ⊓ (W - (l : ℝ) • F.z)) p) →
    ‖F.cls (F.near F.z U) (π.Θ i)‖ ≤ ε := by
  have := rate_pos (F := F)
  filter_upwards [E.edge i (ε / rate F ^ (m + 1)) (by positivity)] with l edge U fin on
  have band := on.mono fun p q => pos_of_deep (lt_min_iff.1 q).2
  have no (h : ∀ᶠ p in F.near F.z U, (E.f i).1 p = 0 ∧ π.e i p = 0) : False :=
    let ⟨p, q, e⟩ := (on.and (le_near fin.1 h)).exists; ((lt_min_iff.1 q).1.trans_le ((t.tube i).2 p)).ne' e.2
  obtain esc | ⟨x, mem, conv⟩ := Atlas.escapes_or (A := A) on
  · exact (no (E.escape i U fin ⟨band, esc.2⟩)).elim
  obtain ⟨-, off⟩ | ⟨form, -⟩ := E.patch x (conv.mem_points mem.1 band) i
  · exact (no (off.near conv mem.1)).elim
  exact (form.norm_le conv mem.1 fin.1 (edge x mem)).trans_eq (by field_simp)

theorem based_cycle (i) (pε : 0 < ε) : ∀ᶠ l : ℕ in atTop, ∀ U, IsFinite F τ U → (∀ᶠ p in U, 0 < (W - (l : ℝ) • F.z) p) →
    Based F U (fun _ : Unit => D) (π.cycle D i) (a i) (2 * ε) := by
  have := rate_pos (F := F); have := F.K_pos; have pa := (t.pos i).trans_le (t.r_le i); have := t.pos i
  filter_upwards [eventually_forall_ge_atTop.2 ((E.norm_gap t (ε := ε / (π.r i * a i)) (by positivity)).and
    (E.closed i (ε / (F.K * rate F ^ (m + 1) + 3 * rate F ^ (m + 2))) (by positivity)))] with l₀ late U fin deep
  obtain ⟨l, le, deep, shallow⟩ : ∃ l ≥ l₀, (∀ᶠ p in U, 0 < (W - (l : ℝ) • F.z) p) ∧ ∀ᶠ p in U, W p ≤ (l + 1) * F.z p := by
    by_contra no
    obtain ⟨L, lt⟩ := fin.2
    have all : ∀ l ≥ l₀, ∀ᶠ p in U, 0 < (W - (l : ℝ) • F.z) p := Nat.le_induction deep fun l le h =>
      (U.eventually_not.2 fun k => no ⟨l, le, h, k⟩).mono (by simp)
    obtain ⟨p, x, y⟩ := (lt.and (all (l₀ + L) (by simp))).exists
    have := mul_nonneg l₀.cast_nonneg (show 0 ≤ F.z p from F.nonneg p); have : W p ≤ τ p := t.depth p
    simp at y; linarith
  obtain ⟨gap, closed⟩ := late l le
  have band := deep.mono fun _ => pos_of_deep
  have no (h : ∀ᶠ p in F.near F.z U, (E.f i).1 p = 0 ∧ π.e i p = 0) : Based F U (fun _ : Unit => D) (π.cycle D i) (a i) (2 * ε) :=
    based_of_norm pa.le (by rw [t.cycle_off (h.mono fun _ => And.right), norm_zero]; positivity)
  obtain esc | ⟨x, mem, conv⟩ := Atlas.escapes_or (A := A) deep
  · exact no (E.escape i U fin ⟨band, esc.2⟩)
  obtain ⟨-, off⟩ | ⟨form, one, eq⟩ := E.patch x (conv.mem_points mem.1 band) i
  · exact no (off.near conv mem.1)
  obtain ⟨Λ, norm, prod, -⟩ := (E.sized l).exists_linear conv mem.1 fin.1 m
  refine ⟨fun _ => (E.h x i).1 x • π.Θ i, fun _ => ⟨F.polys.smul_mem form.mem _, by grw [map_smul, norm_smul, (t.bounded i).cls, Real.norm_eq_abs, one, one_mul]⟩, ?_⟩
  have flat := prod (f := 1) (h := 1) form (.of_forall fun _ _ _ => rfl)
  rw [one_times, mul_one, ← co_apply, cls_congr (E.d_eq l ▸ t.trim_eq shallow) (E.d l).2.one t.tame] at flat
  refine (congrArg _ ?_).trans_le ((norm_sub_le_of_le (norm _ _ (closed x mem)) (gap U fin deep i)).trans_eq (by have := (E.sized l).pos; field_simp; ring))
  rw [show (0, (times x (E.h x i) (E.θ x i)).2) = times x (E.h x i) (E.θ x i) - (E.h x i).1 x • (E.θ x i, 0) by simp [times],
    map_sub Λ, map_smul, flat, prod form eq, ← E.gap_add t shallow]
  simp only [univ_unique, sum_singleton, map_sub, map_mul, map_smul, mul_smul_comm]; ring

end Expansion
end
end FormsAsCovers.Near.Arch
