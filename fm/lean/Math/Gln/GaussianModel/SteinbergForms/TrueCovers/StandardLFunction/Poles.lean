import Gln.GaussianModel.SteinbergForms.TrueCovers.Patching.Main
import Gln.GaussianModel.SteinbergForms.Automorphic.Main
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Curve.SymmetricPowers

noncomputable section
namespace SteinbergForms.Actual.Poles

section
open Automorphic Automorphic.Curve Automorphic.Local GaussianFoundations GaussianFoundations.HeckeCharacters₂ Filter Finset GaussianFoundations.Zeros.LFun GaussianFoundations.Motives.Conductors
open Complex (I exp)
variable {F G : Type} [Field F] [NumberField F] [Group G] [TopologicalSpace G] [MeasurableSpace G] (W : Weil F G)

theorem exists_continuation {κ : Type} {J : Finset κ} {n : ℕ} {χ : G → ℂ} (k : IsChar n χ) (P : Place F → Prop) (γ : Place F → κ → ℂ)
    (unit : ∀ v, P v → ∀ j, ‖γ v j‖ = 1) (roots : ∀ᶠ v in cofinite, P v ∧ ∀ k : ℕ, χ (W.Fr v ^ k) = ∑ j ∈ J, γ v j ^ k) :
    ∃ (L : ℂ → ℂ), DifferentiableOn ℂ L {s | 0 < s.re} ∧ (∀ s : ℂ, 1 < s.re →
      HasProd (fun v : Subtype P => ∏ j ∈ J, (1 - γ v j * (pnorm v.1 : ℂ) ^ (-s))⁻¹) (L s / ((W.poles χ).map fun τ : ℝ => s - (1 + τ * I)).prod)) ∧
        ∀ s : ℂ, 0 < s.re → L s = 0 → s.re = 1 / 2 := by
  classical
  let δ v j := if P v then γ v j else 0
  have one v j : ‖δ v j‖ ≤ 1 := by by_cases h : P v <;> simp [δ, h, unit]
  let g (x : Power F) := ∑ j ∈ J, δ x.1 j ^ (x.2 : ℕ)
  have card x : ‖g x‖ ≤ #J := (norm_sum_le_of_le J fun j _ => (norm_pow ..).trans_le (pow_le_one₀ (norm_nonneg _) (one x.1 j))).trans (by simp)
  obtain ⟨a, d, bound, e⟩ := exists_mangoldt (Nat.cast_nonneg _) card
  obtain ⟨Λ, c⟩ := W.completed k
  have le ξ : ‖W.terms χ ξ‖ ≤ n * (Module.finrank ℚ F : ℝ) := by
    have : MeasureTheory.IsFiniteMeasure (W.μ ξ) := ⟨(W.mass ξ).trans_lt (by simp)⟩
    refine (MeasureTheory.norm_integral_le_of_norm_le_const (.of_forall k.norm_le)).trans ?_
    gcongr; exact ENNReal.toReal_le_of_le_ofReal (by simp) (by simpa using W.mass ξ)
  have small {s} := abscissa_small (s := s) (b := a - W.terms χ) (fun ξ => norm_sub_le_of_le (bound ξ) (le ξ))
    ((Local.large (W := W) (g := g) k (roots.mono fun v h _ => by simp [g, δ, h])).mono fun p z hp j pos => sub_eq_zero.2 (mul_left_cancel₀
      (Complex.ofReal_ne_zero.2 (ArithmeticFunction.vonMangoldt_ne_zero_iff.2 (hp.isPrimePow.pow pos.ne'))) ((e _).trans (z hp j pos).symm)))
  have ne {s : ℂ} (p : 0 < s.re) : ((W.poles χ).map fun τ : ℝ => s - τ * I).prod ≠ 0 := by
    simp only [ne_eq, Multiset.prod_eq_zero_iff, Multiset.mem_map, sub_eq_zero]; rintro ⟨τ, -, rfl⟩; simp at p
  have diff (P : Multiset ℝ) : Differentiable ℂ fun s => (P.map fun τ : ℝ => s - τ * I).prod := by induction P using Multiset.induction <;> simp; fun_prop
  refine ⟨fun s => Λ s * exp (LSeries (logCoeff (a - W.terms χ)) s - arch k0 (W.terms χ) s - W.scale χ * s) / ((W.poles χ).map fun τ : ℝ => s - τ * I).prod,
    fun s p => (((c.entire s).fun_mul (((LSeries_hasDerivAt (small p)).fun_sub (hasDerivAt_archimedean_k0 c.measurable le p)).differentiableAt.fun_sub
      (by fun_prop)).cexp).fun_div (diff _ s) (ne p)).differentiableWithinAt, fun s l => ?_,
    fun s p z => c.riemann s (by simpa only [div_eq_zero_iff, ne p, mul_eq_zero, Complex.exp_ne_zero, or_false] using z)⟩
  have lt v j : ‖δ v j * (pnorm v : ℂ) ^ (-s)‖ < 1 := by
    grw [norm_mul, one, one_mul, Complex.norm_natCast_cpow_of_pos (one_lt_pnorm v).le]
    exact Real.rpow_lt_one_of_one_lt_of_neg (z := -s.re) (mod_cast one_lt_pnorm v) (by linarith)
  have prod := ((hasSum_powers card e l).prod_fiberwise fun v => (hasSum_sum (s := J) fun i _ =>
    (PNat.coe_injective.hasSum_iff fun n z => by simp [show n = 0 by by_contra p; exact z ⟨⟨n, by omega⟩, rfl⟩]).2
      (Complex.hasSum_taylorSeries_neg_log (lt v i))).congr_fun fun j => by
        simp only [g, Function.comp, size, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul, Complex.cpow_neg, sum_div]
        congr! 1; ring).cexp
  refine (hasProd_subtype_iff_mulIndicator (f := fun v => ∏ j ∈ J, (1 - γ v j * (pnorm v : ℂ) ^ (-s))⁻¹) (s := {v | P v})).2 ?_
  convert prod using 1
  · ext v
    simp only [Function.comp, Complex.exp_sum, Complex.exp_neg, Complex.exp_log (isUnit_one_sub_of_norm_lt_one (lt v _)).ne_zero]
    by_cases h : P v <;> simp [δ, h]
  have n := ne (s := s - 1) (by simpa)
  have n' := ne (one_pos.trans l)
  rw [show logCoeff (a - W.terms χ) = logCoeff a - logCoeff (W.terms χ) from funext fun _ => mul_sub ..]
  beta_reduce
  rw [LSeries_sub (LSeriesSummable_of_abscissaOfAbsConv_lt_re (abscissa_lt bound l)) (LSeriesSummable_of_abscissaOfAbsConv_lt_re (abscissa_lt le l)), c.eq s l]
  unfold LGroup.terms
  simp only [Multiset.prod_map_mul, logLocalFactorProduct, Complex.exp_add, Complex.exp_sub, ← sub_sub, sub_right_comm s (_ * I) 1]
  generalize ((W.poles χ).map fun τ : ℝ => s - τ * I).prod = A at n'
  generalize ((W.poles χ).map fun τ : ℝ => s - 1 - τ * I).prod = B at n
  field_simp

end

open GaussianFoundations GaussianFoundations.Integers LanglandsGroupTheory Filter Topology Matrix
open Automorphic (U IsChar)
open GaussianFoundations.Ideles (Place)

theorem not_trace {G : Type} [Group G] {n a b : ℕ} {ρ : G →* U n} (s : IsStrong ρ) (σ : G →* U (a + 1)) (τ : G →* U (b + 1)) :
    ¬∀ g, (ρ g).1.trace = (σ g).1.trace + (τ g).1.trace := fun h => by
  have dim : a + 1 + (b + 1) = n := Nat.cast_injective (R := ℂ) (by simpa using (h 1).symm)
  have : NeZero n := ⟨by omega⟩
  let e := reindexAlgEquiv ℂ ℂ (finSumFinEquiv.trans (finCongr dim))
  have star (A) : star (e A) = e Aᴴ := rfl
  let π : G →* U n := .mk' (fun g => ⟨e (fromBlocks (σ g) 0 0 (τ g)), by
    rw [mem_unitaryGroup_iff, star, ← map_mul, fromBlocks_conjTranspose, fromBlocks_multiply]; simp [← star_eq_conjTranspose]⟩)
      fun _ _ => Subtype.ext (.trans (by simp [fromBlocks_multiply]) (map_mul e ..))
  obtain ⟨u, k⟩ := Patch.exists_conj ρ π (fun g => (Equiv.sum_comp _ (fromBlocks (σ g).1 0 0 (τ g).1).diag).trans ((Fintype.sum_sum_type _).trans (h g).symm))
    fun M c => s 1 one_pos M (by simpa only [pow_one])
  let f := e.trans (Unitary.conjStarAlgAut ℂ _ u⁻¹).toAlgEquiv
  obtain ⟨c, eq⟩ := s 1 one_pos (f (fromBlocks 1 0 0 0)) fun g => by
    rw [pow_one, show ρ g = u⁻¹ * π g * u⁻¹⁻¹ by simp [k, mul_assoc]]
    exact Commute.map (y := fromBlocks (σ g).1 0 0 (τ g).1) (by simp [Commute, SemiconjBy, fromBlocks_multiply]) f
  rw [← map_one f, ← map_smul, f.injective.eq_iff] at eq
  exact one_ne_zero ((show 1 = c by simpa using congr($eq (.inl 0) (.inl 0))).trans (by simpa using congr($eq.symm (.inr 0) (.inr 0))))

variable {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow} {N : Cover Θ Z} {Λ : Labels N ℚ} {n : ℕ} {ρ : Λ.group →ₜ* U n}
  {α β γ : Place ℚ → Multiset ℂ} (abs : IsAbsolute N) (eigen : FiniteCoverTheory.Statement.HasEigenvalues Λ ρ α) (strong : IsStrong ρ)
include abs eigen strong

theorem not_sum (b : Represents Θ β) (c : Represents Θ γ) (y : ∀ v, β v ≠ 0) (z : ∀ v, γ v ≠ 0) : ¬∀ᶠ v in cofinite, (α v).sum = (β v).sum + (γ v).sum := fun h => by
  have get {β : Place ℚ → Multiset ℂ} (b : Represents Θ β) (y : ∀ v, β v ≠ 0) : ∃ d σ, FiniteCoverTheory.Statement.HasEigenvalues (d := d + 1) Λ σ β := by
    obtain ⟨_ | d, σ, e⟩ := (b.absolute abs).2 Λ
    · obtain ⟨p, e, u, f⟩ := (Patch.eventually_place.2 (e.and Λ.eventually_exists)).exists
      exact (y _ ((e u f).symm.trans (by simp))).elim
    · exact ⟨d, σ, e⟩
  obtain ⟨⟨_, σ, b⟩, _, τ, c⟩ := And.intro (get b y) (get c z)
  refine not_trace (ρ := ρ.1) strong σ.1 τ.1 fun z => by_contra fun ne => ?_
  let π := ρ.prod (σ.prod τ)
  obtain ⟨A, a, B, o, mul⟩ := mem_nhds_prod_iff.1 (continuous_mul.tendsto' (π z, 1) _ (mul_one _) ((isClosed_eq continuous_fst.subtype_val.matrix_trace
    (continuous_snd.fst.subtype_val.matrix_trace.add continuous_snd.snd.subtype_val.matrix_trace)).isOpen_compl.mem_nhds ne))
  have dense := dense_in_subgroup (N := N) (Q := fun g => (π g).1.1.trace = (π g).2.1.1.trace + (π g).2.2.1.trace) Λ.isOpen
    ((Patch.eventually_split (Λ := Λ) (Q := fun _ g => (ρ g).1.trace = (σ g).1.trace + (τ g).1.trace) (by
      filter_upwards [eigen, b, c, h] with v a b c h u f
      simp only [trace_eq_sum_roots_charpoly, a u f, b u f, c u f, h])).mono fun _ e u f => (e u f).choose_spec.2) (π.continuous.tendsto z a)
  obtain ⟨j, near, y, m, e⟩ := (((mapClusterPt_one_atTop_pow (π ⟨_, RayClassTheory.real_mem Λ.isOpen 1⟩)).frequently o).and_eventually dense).exists
  rw [map_mul, map_pow] at e
  exact mul (Set.mk_mem_prod m near) e

theorem poles_eq {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] {W : Automorphic.Weil ℚ G} (k : Analysis.Carries Θ W) {d f θ} (c : IsChar (d + 2) f)
    (e : ∀ᶠ v in cofinite, (α v).sum = f (W.Fr v)) (t : IsChar 1 θ) : W.poles (θ * f) = 0 := Multiset.eq_zero_of_forall_notMem fun τ m => by
  obtain ⟨β, b, p⟩ := k.represents (t.star.mul (W.pole (d := d + 1) ((t.mul c).of_eq (one_mul _) fun _ => rfl) m))
  obtain ⟨γ, c, q⟩ := k.represents (t.star.mul (Automorphic.Conductor.matches_power W τ).1)
  refine not_sum abs eigen strong b c (fun v z => ?_) (fun v z => ?_) (e.mono fun v e => ?_)
  · have := p v 0
    rw [pow_zero, (t.star.mul (W.pole (d := d + 1) ((t.mul ‹IsChar (d + 2) f›).of_eq (one_mul _) fun _ => rfl) m)).map_one, z] at this
    exact Nat.cast_ne_zero.2 (by simp) this
  · have := q v 0
    rw [pow_zero, (t.star.mul (Automorphic.Conductor.matches_power W τ).1).map_one, z] at this
    exact Nat.cast_ne_zero.2 (by simp) this
  refine e.trans (.trans ?_ (congr($(p v 1) + $(q v 1)).trans (by simp [Forms.powerSum])))
  simp [mul_sub, ← mul_assoc, Complex.conj_mul', t.norm_eq]

end SteinbergForms.Actual.Poles
