import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Diagonal.Germs
import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Triangulation.Main
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Relations.LineDifferences
import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.Building

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Lam Vertex Function Filter MvPolynomial
open Bundles (IsTrop IsVertical Alone fine)
open scoped NNReal

variable [Datum] {ι : Type} {F : Pt ι → ℝ} {v : Corner ι} {x y : Pt ι} {z : ι → Hs}

theorem pos_comp_smul (γ : ι → Γ) (z : ι → Hs) : pos ∘ (γ • z) = γ • (pos ∘ z) := funext fun i => by
  simp only [comp_apply, Pi.smul_apply', smul_pos_eq, Bundles.smul_point]

theorem IsPiecewiseLinear.rational (h : IsPiecewiseLinear F) (x) : ∃ q : ℚ, F x = q := by
  induction h with
  | one => exact ⟨1, by simp⟩
  | coord i u => exact (x i).exists_rat u
  | smul c _ a => obtain ⟨q, a⟩ := a; exact ⟨c * q, by simp [a]⟩
  | add _ _ a b => obtain ⟨q, a⟩ := a; obtain ⟨r, b⟩ := b; exact ⟨q + r, by simp [a, b]⟩
  | sup _ _ a b => obtain ⟨q, a⟩ := a; obtain ⟨r, b⟩ := b; exact ⟨q ⊔ r, by simp [a, b]⟩

theorem IsPiecewiseLinear.combination {α : Type} (s : Finset α) (q : α → ℚ) {F : α → Pt ι → ℝ} (h : ∀ a, IsPiecewiseLinear (F a)) : IsPiecewiseLinear fun z => ∑ a ∈ s, q a * F a z := by
  induction s using Finset.cons_induction with
  | empty => simpa using IsPiecewiseLinear.smul (ι := ι) 0 .one
  | cons a s _ k => simpa only [Finset.sum_cons] using ((h a).smul _).add k

namespace Mesh

variable (M : Mesh ι)

def around (v : Corner ι) : Finset (Pt ι) := (M.finite v).toFinset

theorem mem_around : x ∈ M.around v ↔ ∃ z, v.Sees z ∧ M.hat x z ≠ 0 := Set.Finite.mem_toFinset _

theorem smul_mem_around (γ : ι → Γ) (h : x ∈ M.around v) : γ • x ∈ M.around (γ • v) :=
  let ⟨z, s, h⟩ := M.mem_around.1 h; M.mem_around.2 ⟨γ • z, by simpa [Corner.Sees] using s, by rwa [M.smul]⟩

variable {M} in
theorem Linear.eq_sum_around (h : M.Linear F) (s : v.Sees y) : F y = ∑ x ∈ M.around v, F x * M.hat x y := by
  rw [h, M.finsum_eq fun x n => M.mem_around.2 ⟨y, s, n⟩]; simp only [mul_comm]

variable [Fintype ι]

def Within (x : Pt ι) (R : ℕ) : Prop := ∀ v, x ∈ M.around v → v.star ⊆ region (ι → Hs) R

theorem eventually_within (x) : ∀ᶠ R in atTop, M.Within x R := by
  filter_upwards [(Set.Finite.pi' fun i => finite_star (lead x i)).eventually_all.2 fun (v : Corner ι) _ =>
    v.exists_region.elim fun R h => (eventually_ge_atTop R).mono fun _ l => h.trans (region_mono l)] with R h v m
  obtain ⟨z, s, n⟩ := M.mem_around.1 m
  exact h v fun i => (z i).near (M.pos_of_hat n (sees_lead x i).ne').ne' (s i).ne'

variable {M} in
theorem Within.mem {R} (h : M.Within x R) (n : M.hat x (pos ∘ z) ≠ 0) : z ∈ region (ι → Hs) R :=
  h _ (M.mem_around.2 ⟨_, sees_lead _, n⟩) (sees_lead _)

end Mesh

variable [Fintype ι]

theorem IsPiecewiseLinear.exists_isTrop (h : IsPiecewiseLinear F) : ∃ n : ℕ, n ≠ 0 ∧ IsTrop fun z : ι → Hs => n * F (pos ∘ z) := by
  induction h with
  | one => exact ⟨1, one_ne_zero, .nat_mul .one 1⟩
  | coord i u => exact ⟨1, one_ne_zero, .nat_mul ((Bundles.building.trop u).comp (isFn_apply i)) 1⟩
  | smul c _ a =>
    obtain ⟨n, p, a⟩ := a
    refine ⟨c.den * n, by simpa, ?_⟩; convert a.int_mul c.num using 2; rw [Rat.cast_def]; push_cast; field_simp
  | add _ _ a b =>
    obtain ⟨n, p, a⟩ := a; obtain ⟨m, q, b⟩ := b
    refine ⟨n * m, mul_ne_zero p q, ?_⟩; convert (a.nat_mul m).add (b.nat_mul n) using 2; push_cast; ring
  | sup _ _ a b =>
    obtain ⟨n, p, a⟩ := a; obtain ⟨m, q, b⟩ := b
    refine ⟨n * m, mul_ne_zero p q, ?_⟩; convert (a.nat_mul m).sup (b.nat_mul n) using 2
    rw [mul_max_of_nonneg _ _ (by positivity)]; push_cast; ring_nf

theorem exists_lines {δ : (ι → G) → (ι → Hs) → ℝ} {n : ℕ} (p : n ≠ 0) (h : IsVertical (ι → Γ) fun g z => n * δ g z) :
    ∃ μ ν : Lines ι, Line.Like μ.1 ν.1 ∧ Positive ν ∧ ∀ g z, μ.1.ω g z = (ℓ : ℝ≥0) ^ δ g z * ν.1.ω g z := by
  obtain ⟨μ, -, ν, a, -, q, e⟩ := Relations.exists_of_isVertical h
  obtain ⟨N, b⟩ := h.exists_le
  have n0 : (n : ℝ) ≠ 0 := by simpa
  replace b g z : |δ g z| ≤ N := .trans (by rw [abs_mul]; exact le_mul_of_one_le_left (abs_nonneg _) (by simp; omega)) (b g z)
  let ξ : PiLine ι := { ν with
    ω g z := (ℓ : ℝ≥0) ^ δ g z * ν.ω g z
    keeps γ g z := by rw [mul_left_comm, ν.keeps, mul_left_cancel₀ n0 (h.smul ..)]
    step R := by simpa [n0] using (h.step R).map₂ (ν.step R) fun a b z => (ℓ : ℝ≥0) ^ (a z / n) * b z
    nef g R := by
      obtain ⟨m, m0, k⟩ := (μ.nef g).mul ((ν.nef g).npow (n - 1)) R
      refine ⟨n * m, by positivity, ?_⟩; rw [pow_mul]; convert k using 2; ext z : 1
      simp only [Pi.pow_apply, Pi.mul_apply]; rw [e, mul_assoc, mul_pow_sub_one p, mul_pow, mul_comm (n : ℝ), NNReal.rpow_mul_natCast] }
  have l : Line.Like ξ ν := by
    refine ⟨⟨rfl, (ℓ : ℝ≥0) ^ (N : ℝ), fun g z => ?_⟩, ⟨rfl, (ℓ : ℝ≥0) ^ (N : ℝ), fun g z => ?_⟩⟩ <;> obtain ⟨x, y⟩ := abs_le.1 (b g z)
    · exact mul_le_mul_left (Bundles.ell_rpow_strictMono.monotone y) _
    · simp only [ξ]; rw [← mul_assoc, ← NNReal.rpow_add ell_pos.ne']
      exact le_mul_of_one_le_left' (NNReal.one_le_rpow one_lt_ell.le (by linarith))
  exact ⟨⟨ξ, admissible_of_like l a⟩, ⟨ν, a⟩, l, q, fun _ _ => rfl⟩

open Classical in
def orbitSum (Z : Set (ι → G)) (F : Pt ι → ℝ) (g : ι → G) (z : ι → Hs) : ℝ := ∑ᶠ γ : ι → Γ, if γ • g ∈ Z then F (pos ∘ (γ • z)) else 0

theorem IsPiecewiseLinear.exists_orbit (h : IsPiecewiseLinear F) {R} (r : ∀ z, F (pos ∘ z) ≠ 0 → z ∈ region (ι → Hs) R) {Z C : Set (ι → G)} (m : MeasurableSet Z)
    (c : IsCompact C) (s : Z ⊆ C) : ∃ μ ν : Lines ι, Line.Like μ.1 ν.1 ∧ ∀ (o : Germ ι) (f : _ → ℝ),
      (∀ᶠ g in o.𝒰, ∀ z ∈ o.v.star, orbitSum Z F g z = f z) → o.Has 0 (fun z => (ℓ : ℝ≥0) ^ f z) (o.res (X μ - X ν)) := by
  classical
  obtain ⟨n, p, t⟩ := h.exists_isTrop
  obtain ⟨μ, ν, l, q, e⟩ := exists_lines (δ := orbitSum Z F) p <| by
    simp only [orbitSum, mul_finsum]
    refine Bundles.isVertical_finsum (R := R) (φ := fun g z => n * if g ∈ Z then F (pos ∘ z) else 0)
      (fun R => (isStep_mem m).mono fun g g' e => by simp only [e]) (fun g => ?_) c fun g z n => by grind
    by_cases m : g ∈ Z <;> simp [m, t, IsTrop.zero]
  have p : Positive μ := fun g z => e g z ▸ mul_pos (NNReal.rpow_pos ell_pos) (q g z)
  exact ⟨μ, ν, l, fun o f k => ⟨μ, ν, q, fun _ => p, .of_positive p .zero, .of_positive .zero p, by simp, k.mono fun g k z m => by rw [e, k z m]⟩⟩

theorem Trop.fine {f : (ι → Hs) → ℝ} (h : Trop f) (v : Corner ι) : ∀ᶠ Z in fine (ι → G), MeasurableSet Z →
    ∃ p, ∀ o : Germ ι, o.v = v → Z ∈ o.𝒰 → o.Has 0 (fun z => (ℓ : ℝ≥0) ^ f z) (o.res p) := by
  classical
  obtain ⟨R₀, r⟩ := v.exists_region
  obtain ⟨F, h, e⟩ := h R₀
  obtain ⟨M, l⟩ := exists_mesh {F} (by simpa)
  obtain ⟨R, le, w⟩ := ((eventually_ge_atTop R₀).and ((M.around v).eventually_all.2 fun x _ => M.eventually_within x)).exists
  choose q k using h.rational
  have b z (n : ∑ x ∈ M.around v, q x * M.hat x (pos ∘ z) ≠ 0) : z ∈ region (ι → Hs) R :=
    let ⟨x, m, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero n; (w x m).mem (right_ne_zero_of_mul n)
  refine Bundles.fine_of_compact fun C c => (Bundles.fine_alone (ι → Hs) (ι → Γ) _ R).mono fun Z a s m => ?_
  obtain ⟨μ, ν, -, H⟩ := (IsPiecewiseLinear.combination (M.around v) q M.isPiecewiseLinear₂).exists_orbit b m c s
  refine ⟨_, fun o ov u => H o f (mem_of_superset u fun g i z j => ?_)⟩; rw [ov] at j
  rw [orbitSum, finsum_eq_single _ 1 fun γ n => ite_eq_right_iff.2 fun y => by_contra fun t => n (a γ g i y z (region_mono le (r j)) (b _ t))]
  rw [e z (r j), (l F (by simp)).eq_sum_around j]; simp [i, k]

end SteinbergRankThree.Picard.Minors
