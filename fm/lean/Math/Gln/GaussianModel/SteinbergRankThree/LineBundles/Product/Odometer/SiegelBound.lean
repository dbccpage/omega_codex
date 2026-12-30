import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Main
import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.Lemmas
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.TaylorPolynomials
import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.ProductJets
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.ThreeCircles

noncomputable section
namespace SteinbergRankThree.Lam
open GaussianFoundations Maass RankTwoForms Half Filter Topology MeasureTheory MulOpposite
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H : Type} [Leaf P]

theorem exists_near_taylor {x : P} {R} (m : x ∈ region P R) : ∃ C > 0, ∀ (𝕜 : Coef) (n : ℕ) (f), 𝕜.Has x → IsFn 𝕜 f →
    (∀ z ∈ region P (R + 1), (ℓ : ℝ≥0)⁻¹ ^ n * ‖f z - taylorPoly (C * n) x f z‖₊ ≤ 1) →
      ∀ z ∈ region P R, ‖f z - taylorPoly (C * n) x f z‖₊ ≤ ((ℓ : ℝ≥0)⁻¹ ^ n) ^ 2 := by
  obtain ⟨C, h⟩ := small_of_taylor m
  refine ⟨3 * C + 1, by simp, fun 𝕜 n f k a l z m => ?_⟩
  have b := (isLinear_taylorPoly k ((3 * C + 1) * n)).isFn a
  have c : (ℓ : Cl) ^ n ∈ 𝕜 := pow_mem (natCast_mem ..) n
  have := ell_pos
  specialize h 𝕜 (n * 3) ((ℓ : Cl) ^ n • (f - taylorPoly ((3 * C + 1) * n) x f))
    ⟨(isFn_const c).mul (a.sub b), by simpa [nnnorm_ell] using l⟩ (fun d l => ?_) z m
  · have : d.degree < (3 * C + 1) * n := by lia
    simp [taylor_const_smul (f := f - _) c (a.sub b), a.taylor_sub b, coeff_taylorPoly, this]
  · rw [pow_mul, pow_succ'] at h
    exact le_of_mul_le_mul_left (le_trans (by simp [nnnorm_ell]) h) (by positivity)

variable [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsLamination P Γ H]

def HasSizeBetween (W : Set H) (R : ℕ) (ρ : σ → H → P → ℝ≥0) (t : ℝ) : Prop :=
  ∀ᶠ i in σ.𝒰, ∀ g ∈ W, ∀ z ∈ region P R, size (-t) i ≤ ρ i g z ∧ ρ i g z ≤ size t i

omit [TopologicalSpace H] [MeasureSpace H] [MulAction Γ H] [IsLamination P Γ H] in
theorem Polarisation.exists_hasSizeBetween (p : Polarisation P Γ) (W : Set H) (R) : ∃ C > 0, ∀ w ≥ 0, HasSizeBetween (σ := σ) W R (p.weight w) (C * w) := by
  have n := p.ample.nef ⊥ R
  obtain ⟨⟨a, h⟩, b, o, k⟩ := And.intro (exists_nef_le n) ((domain_region ⊥ R).exists_pos n fun z _ => p.pos z)
  refine (exists_pow_exponent_le_size_mul (σ := σ) (a ⊔ b⁻¹)).imp fun C l => ⟨l.1, fun w u => ?_⟩
  obtain rfl | u := u.eq_or_lt
  · simp [HasSizeBetween]
  filter_upwards [l.2 w u] with i l g _ z m
  unfold weight; constructor
  · grw [← k z m, size_neg, inv_le_comm₀ (size_pos ..) (by positivity), ← l, ← le_sup_right, inv_pow]
  · grw [h z m, ← l, ← le_sup_left]

namespace Label

variable (L : Label K P Γ H) (p : Polarisation P Γ)

theorem exists_realDim_sections_le_of_hasSizeBetween : ∃ R, ∃ C > (0 : ℝ), ∀ (j : Cocycle σ P Γ) ρ, IsMetric ρ → j.Keeps ρ → ∀ t > 0, HasSizeBetween L.window R ρ t →
    realModuleDim₂ (L.sections j) ≤ C * t ^ Fintype.card (Var P) := by
  lamination_instances P Γ H
  obtain ⟨⟨x⟩, R₀, ctl⟩ := And.intro (Leaf.nonempty (P := P)) (L.exists_region_controls isOpen_univ (by simpa using L.nonempty))
  obtain ⟨R, r, m⟩ : ∃ R ≥ R₀, x ∈ region P R := ⟨_, le_sup_left, level_le.1 le_sup_right⟩
  obtain ⟨C, c, near⟩ := exists_near_taylor m
  have u := L.unit_pos
  refine ⟨R + 1, L.unit * (volume.real L.window + 1) * (C * 2) ^ Fintype.card (Var P), by positivity, fun j ρ w k t p b => ?_⟩
  have T := isProjection_taylorPoly (σ := σ) (n := fun i => C * expo (2 * t) i) (t := C * (2 * t))
    (by simpa [mul_div_assoc] using (tendsto_exponent_div (σ := σ) (t := 2 * t) (by positivity)).const_mul (C : ℝ)) (by positivity) x
  have step {s} (m : s ∈ L.sections j) (e : L.app (fun i => taylorPoly (C * expo (2 * t) i) x) s = 0) (l : L.Le s ρ) :
      L.Le s fun i g z => size (-t) i * ρ i g z := by
    refine ctl j _ _ (by ordinary) (by ordinary) ((isMetric_stair fun n => if n ≤ R then -t else 0).mul w).1
      (.of_forall fun i g _ z m => by simp [stair, level_le, region_mono r m]) s m ?_
    rw [l.only_univ]
    refine (Cuts.Models.var ()).le (s := fun _ => s) (fun _ => w.1) (fun _ => l) ?_
    filter_upwards [((Cuts.Models.var ()).app T.isOper).null (s := fun _ => s) e fun _ => ρ, Coef.eventually_has x] with 𝕜 h has
    filter_upwards [h, L.shadow_obeys 𝕜 _ _] with y h ⟨g, f, o⟩ R' ε e
    filter_upwards [h (R + 1) (-t + -t), o () (R + 1), o () R', b, inv_pow_exponent_le_size (s := 2 * t) (t := -t) (by linarith)] with i h o o' b n z m
    refine le_mul_of_one_le_of_le (one_le_size.2 e.le) ?_
    dsimp only [stair]
    split_ifs with v; swap
    · simpa using o'.2 z m
    rw [level_le] at v
    have v' := region_mono R.le_succ v
    grw [← (b _ (g i) z v').1, ← size_add, ← sub_add_cancel (y.f i () z) (taylorPoly (C * expo (2 * t) i) x (y.f i ()) z),
      IsUltrametricDist.nnnorm_add_le_max, h z v', near 𝕜 _ _ has o.1 (fun z v => ?_) z v, n, size_add, sq, max_self]
    grw [n, sub_eq_add_neg, IsUltrametricDist.nnnorm_add_le_max, nnnorm_neg, h z v, o.2 z v, (b _ (g i) z v).2, max_eq_left (size_mono (by linarith))]
    simp [← size_add]
  have : dim (L.sections j) ≤ dim (LinearMap.range (L.only .univ * L.app fun i => taylorPoly (C * expo (2 * t) i) x)) := by
    refine (dim_map_eq fun s m e => ?_).ge.trans (dim_mono LinearMap.map_le_range)
    rw [Module.End.mul_apply, Cuts.only_app _ T.isOper, (mem_sections.1 m).1] at e
    obtain ⟨a, l⟩ := exists_le_of_mem m w k
    have h (n : ℕ) : L.Le s fun i g z => size (a - n * t) i * ρ i g z := by
      induction n with
      | zero => simpa
      | succ n l =>
        have := step (Submodule.smul_mem _ (op (dilate K (n * t - a))) m) (by simp [e]) ((Cuts.le_dilate.2 l).trans fun i g z => by
          simp [← mul_assoc, ← size_add])
        exact Cuts.le_dilate.1 (this.trans fun i g z => by simp only [← mul_assoc, ← size_add]; gcongr; push_cast; linarith)
    exact Cuts.eq_zero_of_le w.1 fun v => (h ⌈(a - v) / t⌉₊).trans fun i g z => by
      dsimp only; gcongr; grw [← Nat.le_ceil, div_mul_cancel₀ _ p.ne', sub_sub_cancel]
  rw [L.dim_range .univ T] at this
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) this).trans ?_
  rw [Set.univ_inter, mul_assoc _ (_ ^ _), ← mul_pow, ← mul_assoc (C : ℝ)]
  gcongr
  exacts [by simp, div_le_self (by positivity) (mod_cast Nat.factorial_pos _)]

theorem exists_realDim_sections_cocycle_le_pow : ∃ C : ℝ, ∀ w > 0, realModuleDim₂ (L.sections (p.cocycle w)) ≤ C * w ^ Fintype.card (Var P) := by
  obtain ⟨R, C, -, h⟩ := L.exists_realDim_sections_le_of_hasSizeBetween
  obtain ⟨c, o, k⟩ := p.exists_hasSizeBetween (σ := σ) L.window R
  exact ⟨C * c ^ _, fun w u => (h _ _ (p.isMetric w) (p.keeps_weight w) _ (mul_pos o u) (k w u.le)).trans_eq (by rw [mul_pow, mul_assoc])⟩

theorem exists_realModuleDim_sections_le (j : Cocycle σ P Γ) :
    ∃ C > (0 : ℝ), ∀ w ≥ 0, realModuleDim₂ (L.sections (j * p.cocycle w)) ≤ C * (1 + w) ^ Fintype.card (Var P) := by
  obtain ⟨R, C, pos, h⟩ := L.exists_realDim_sections_le_of_hasSizeBetween
  obtain ⟨c, o, k⟩ := p.exists_hasSizeBetween (σ := σ) L.window R
  obtain ⟨ρ, m, e⟩ := j.exists_kept_metric H
  obtain ⟨t, l, a, b⟩ := ((eventually_ge_atTop c).and <|
    (tendsto_neg_atTop_atBot.eventually (m.eventually_ge R L.bounded)).and (m.1.eventually_le R L.bounded)).exists
  have := o.trans_le l
  refine ⟨C * t ^ Fintype.card (Var P), by positivity, fun w u =>
    (h _ _ (m.mul (p.isMetric w)) (e.mul (p.keeps_weight w)) (t * (1 + w)) (by positivity) ?_).trans_eq (by rw [mul_pow, mul_assoc])⟩
  filter_upwards [a, b, k w u] with i a b k g m z n
  constructor
  · grw [← a g (subset_closure m) z n, ← (k g m z n).1, ← size_add, size_le_size]; nlinarith
  · grw [b g (subset_closure m) z n, (k g m z n).2, ← size_add, size_le_size]; nlinarith

end Label
end SteinbergRankThree.Lam
