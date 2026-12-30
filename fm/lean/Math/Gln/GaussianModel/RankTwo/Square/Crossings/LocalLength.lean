import Gln.GaussianModel.RankTwo.Square.Crossings.DepthUnit

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Crossings GaussianFoundations.Places GaussianFoundations.Graphs Filter Topology MeasureTheory Set
open Real (exp log)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {r : RayPrime} {v : L.Place} {a u ε M N R : ℝ} {ψ φ f g f' g' : Posn → ℝ}

private theorem near {f g x y : ℝ} (n : 0 ≤ f) (d : min y x = 0) (e : 0 ≤ ε) :
    |max (f - g) 0 - x| ≤ |y - g| + |x - f| ∧ |max (g - f - ε) 0 - y| ≤ |y - g| + |x - f| + if g = 0 then 0 else ε := by
  have a := abs_le.1 (le_refl |y - g|); have b := abs_le.1 (le_refl |x - f|)
  generalize |y - g| = s, |x - f| = t at *
  simp only [abs_le]; grind

private theorem exists_apart (q : Profile ψ) (p : Profile φ) (d : ψ ⊓ φ = 0) (q' : Profile g) (p' : Profile f) (c : Continuous g) (c' : Continuous f)
    (s : g.support ⊆ Prod.fst ⁻¹' Ioo (-R) R) (pos : 0 < R) (e : 0 < ε) (lg : ∫ σ, |ψ σ - g σ| ≤ ε) (lf : ∫ σ, |φ σ - f σ| ≤ ε) :
    ∃ f' g', Profile f' ∧ Profile g' ∧ Continuous f' ∧ Continuous g' ∧ f' ≤ f ∧ g' ≤ g ∧ ∫ σ, |f' σ - φ σ| ≤ 2 * ε ∧
      ∫ σ, |g' σ - ψ σ| ≤ (2 + 2 * R) * ε ∧ tsupport f' ⊆ (tsupport g')ᶜ := by
  have i : Integrable fun σ => |ψ σ - g σ| := (q.2.sub q'.2).abs
  have j : Integrable fun σ => |φ σ - f σ| := (p.2.sub p'.2).abs
  have k : Integrable (slabStrip (-R, 0) (2 * R) 2 ε) := (profile_slabStrip e.le).2
  let f' σ := max (f σ - g σ) 0; let g' σ := max (g σ - f σ - ε) 0
  have l₁ σ : f' σ ≤ f σ := max_le (sub_le_self _ (q'.1 σ)) (p'.1 σ)
  have l₂ σ : g' σ ≤ g σ := max_le (by linarith [p'.1 σ]) (q'.1 σ)
  have c₁ : Continuous f' := by fun_prop
  have c₂ : Continuous g' := by fun_prop
  have p₁ : Profile f' := p'.of_le c₁.aestronglyMeasurable (fun _ => le_max_right ..) l₁
  have p₂ : Profile g' := q'.of_le c₂.aestronglyMeasurable (fun _ => le_max_right ..) l₂
  refine ⟨f', g', p₁, p₂, c₁, c₂, l₁, l₂, (integral_mono (p₁.2.sub p.2).abs (i.add j) fun σ => ?_).trans (by rw [integral_add' i j]; linarith),
    (integral_mono (p₂.2.sub q.2).abs ((i.add j).add k) fun σ => ?_).trans ?_, fun σ x y => ?_⟩
  · exact (near (p'.1 σ) (congrFun d σ) le_rfl).1
  · exact (near (p'.1 σ) (congrFun d σ) e.le).2.trans (add_le_add le_rfl (by
      split_ifs with z; exacts [(profile_slabStrip e.le).1 σ, (indicator_of_mem (mem_positionBox.2 ⟨(s z).1, by linarith [(s z).2],
        by simpa using (Posn.norm_turn_le σ.2).trans_lt two_inv_lt_one⟩) fun _ => ε).ge]))
  · rw [integral_add' (i.add j) k, integral_add' i j, ← mass.eq_1 (slabStrip _ _ _ _), mass_slabStrip (by positivity) two_pos, turnVol_two]; linarith
  have x : g σ ≤ f σ := closure_minimal (s := f'.support) (fun σ h => le_of_lt (α := ℝ) (by simpa [f'] using h)) (isClosed_le c c') x
  have y : f σ + ε ≤ g σ := closure_minimal (s := g'.support) (fun σ h => le_of_lt (α := ℝ) (by simpa [g', add_comm] using h)) (isClosed_le (c'.add_const ε) c) y
  linarith

private theorem cross_le_add (q : Profile ψ) (p : Profile φ) (q' : Profile g) (p' : Profile f) (s : g.support ⊆ Prod.fst ⁻¹' Ioo (-R) R) (b : ∀ σ, φ σ ≤ M)
    (b' : ∀ σ, g σ ≤ N) (l₁ : f' ∈ Icc 0 f) (l₂ : g' ∈ Icc 0 g) (t) :
    cross t g' f' ≤ cross t ψ φ + exp R * (M * (∫ σ, |ψ σ - g σ|) + N * ∫ σ, |φ σ - f σ|) := by
  have i : Integrable fun σ => M * |ψ σ - g σ| := (q.2.sub q'.2).abs.const_mul M
  have j : Integrable fun σ => N * |φ (σ + t) - f (σ + t)| := ((p.2.sub p'.2).abs.const_mul N).comp_add_right t
  have x : Integrable fun σ : Posn => exp (min σ.1 (σ + t).1) * ψ σ * φ (σ + t) :=
    (q.integrable_mul (by fun_prop)).mul_bdd (p.2.comp_add_right t).1 (.of_forall fun σ => (Real.norm_of_nonneg (p.1 _)).trans_le (b _))
  have y := (i.add j).const_mul (exp R)
  refine (integral_mono_of_nonneg (.of_forall fun σ => mul_nonneg (mul_nonneg (Real.exp_nonneg _) (l₂.1 _)) (l₁.1 _)) (x.add y) (.of_forall fun σ => ?_)).trans_eq ?_
  · have := q.1 σ; have := q'.1 σ; have := p.1 (σ + t); have := (p.1 σ).trans (b σ); have := (q'.1 σ).trans (b' σ); have := p'.1 (σ + t)
    simp only [Pi.add_apply]
    have : 0 ≤ g' σ := l₂.1 σ
    grw [l₁.2 (σ + t), l₂.2 σ]
    obtain z | z := eq_or_ne (g σ) 0
    · rw [z, mul_zero, zero_mul]; positivity
    have h : g σ * f (σ + t) ≤ ψ σ * φ (σ + t) + (M * |ψ σ - g σ| + N * |φ (σ + t) - f (σ + t)|) := by
      grw [← b (σ + t), ← b' σ, ← neg_le_abs, ← neg_le_abs]; linarith
    grw [mul_assoc, h, mul_add, mul_assoc]; gcongr; exact min_le_of_left_le (s z).2.le
  rw [integral_add' x y, integral_const_mul, integral_add' i j, integral_const_mul, integral_const_mul, integral_add_right_eq_self fun σ => |φ σ - f σ|, cross]

namespace OnOrbit
variable (o : Q.OnOrbit r v u)
include o

theorem integral_le {f : Posn → ℝ} {s : Finset ℤ} (p : ∀ d, 0 ≤ f d) (z : ∀ n ∉ s, f (n • r.frob) = 0) :
    ∫ z, f (posFlow.out z) ∂Q.curve.κ v ≤ u * ∑ n ∈ s, exp (min 0 (n * log r)) * f (n • r.frob) := by
  have b (n : ℤ) : Q.curve.κ v (level _ (n * log r)) ≠ ⊤ ∧ (Q.curve.κ v).real (level _ (n * log r)) ≤ exp (min 0 (n * log r)) * u := by
    obtain rfl | z := eq_or_ne n 0
    · simp [Measure.real, o.unit_pos.le, show Q.curve.κ v (level _ 0) = 0 from measure_eq_zero_iff_ae_notMem.2
        (o.ae_zsmul.mono fun _ ⟨n, z, e⟩ => by simp [e, z, (log_prime_pos r).ne', -Real.log_eq_zero])]
    exact ⟨o.radon.level (mul_ne_zero (mod_cast z) (log_prime_pos r).ne'), (o.level_int z).le⟩
  have i n (_ : n ∈ s) := (integrableOn_const (C := f (n • r.frob)) (b n).1).integrable_indicator (measurableSet_level _)
  refine (integral_mono_of_nonneg (.of_forall fun _ => p _) (integrable_finsetSum s i) (o.ae_zsmul.mono fun x ⟨n, _, e⟩ => ?_)).trans ?_
  · by_cases m : n ∈ s <;> simp [indicator, e, (log_prime_pos r).ne', -Real.log_eq_zero, m, z]
  rw [integral_finsetSum s i, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [integral_indicator_const _ (measurableSet_level _)]
  exact (mul_le_mul_of_nonneg_right (b n).2 (p _)).trans_eq (by ring)

theorem crossTo_le_sum {s : Finset ℤ} (q : Profile ψ) (p : Profile φ) (c : Continuous ψ) (c' : Continuous φ) (d : tsupport φ ⊆ (tsupport ψ)ᶜ)
    (z : ∀ n ∉ s, ∀ σ, ψ σ * φ (σ + n • r.frob) = 0) : crossTo Q.curve (φ ∘ posFlow.out) (ψ ∘ posFlow.out) v a ≤ u * ∑ n ∈ s, cross (n • r.frob) ψ φ := by
  have w : Zeros.Within univ (ψ ∘ posFlow.out) := ⟨c, q.raw.3, q.raw.1, subset_univ _⟩
  have w' : Zeros.Within (tsupport (ψ ∘ posFlow.out))ᶜ (φ ∘ posFlow.out) := ⟨c', p.raw.3, p.raw.1, d⟩
  obtain ⟨b, e⟩ := o.bounded w w'
  trans Q.curve.crossLen (ψ ∘ posFlow.out) (φ ∘ posFlow.out) v
  · rw [crossLen_eq q.raw p.raw (crossTail_of_le q.raw p.raw e (le_max_right a b)), crossTo, crossTail_comm p.raw q.raw]
    exact setIntegral_mono_set (antitone_crossTail q.raw p.raw).intervalIntegrable.1 (.of_forall fun _ => crossTail_nonneg q.raw p.raw)
      (Ioc_subset_Ioc_right (le_max_left ..)).eventuallyLE
  rw [o.len w w']
  convert o.integral_le (f := fun d => ∫ σ : Posn, exp σ.1 * ψ σ * φ (σ + d)) (s := s)
    (fun d => integral_nonneg fun σ => mul_nonneg (mul_nonneg (Real.exp_nonneg _) (q.1 _)) (p.1 _)) (fun n m => by simp [mul_assoc, z n m]) using 3 with x n
  · exact posFlow.integral_out fun σ => exp σ.1 * ψ σ * φ (σ + posFlow.out x)
  simp only [cross, ← integral_const_mul, ← mul_assoc, ← Real.exp_add]
  congr! 5; rw [Prod.fst_add, Prod.smul_fst, r.frob_fst, zsmul_eq_mul]; grind

theorem crossTo_le (q : Profile ψ) (p : Profile φ) (b : BddAbove (range φ)) (d : ψ ⊓ φ = 0) (n : 0 ≤ a) :
    crossTo Q.curve (φ ∘ posFlow.out) (ψ ∘ posFlow.out) v a ≤ u * ∑' n : ℤ, cross (n • r.frob) ψ φ := by
  obtain ⟨R, pos, h⟩ := (q.sup p).exists_bound
  obtain ⟨sψ, sφ⟩ : ψ.support ⊆ Prod.fst ⁻¹' Ioo (-R) R ∧ φ.support ⊆ Prod.fst ⁻¹' Ioo (-R) R := by
    constructor <;> exact fun σ (m : _ ≠ _) => abs_lt.1 <| σ.abs_fst_le.trans_lt (h σ (by have := p.1 σ; have := q.1 σ; rw [Pi.sup_apply]; grind))
  obtain ⟨s, z⟩ : ∃ s : Finset ℤ, ∀ {f g : Posn → ℝ}, g.support ⊆ Prod.fst ⁻¹' Ioo (-R) R → f.support ⊆ Prod.fst ⁻¹' Ioo (-R) R → ∀ n ∉ s, ∀ σ, g σ * f (σ + n • r.frob) = 0 := by
    refine ⟨.Icc ⌈-2 * R / log r⌉ ⌊2 * R / log r⌋, fun a b n m σ => by_contra fun z => m ?_⟩
    have a := a (left_ne_zero_of_mul z); have b := b (right_ne_zero_of_mul z)
    rw [mem_preimage, Prod.fst_add, Prod.smul_fst, r.frob_fst, zsmul_eq_mul] at b
    rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ (log_prime_pos r), le_div_iff₀ (log_prime_pos r)]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  rw [tsum_eq_sum (s := s) fun n m => by simp [cross, mul_assoc, z sψ sφ n m]]
  obtain ⟨M, m, b⟩ := b.exists_ge 0
  rw [forall_mem_range] at b
  have key {ε} (e : 0 < ε) : ∃ f g, Profile f ∧ Profile g ∧ ∫ σ, |f σ - φ σ| ≤ 2 * ε ∧ ∫ σ, |g σ - ψ σ| ≤ (2 + 2 * R) * ε ∧
      crossTo Q.curve (f ∘ posFlow.out) (g ∘ posFlow.out) v a ≤ u * ∑ n ∈ s, (cross (n • r.frob) ψ φ + exp R * (M * ε + ε)) := by
    obtain ⟨g, q', c, sg, lg⟩ := q.exists_continuous (isOpen_Ioo.preimage continuous_fst) sψ e
    obtain ⟨N, one, b'⟩ := (c.bddAbove_range_of_hasCompactSupport q'.3).exists_ge 1
    rw [forall_mem_range] at b'
    obtain ⟨f, p', c', sf, lf⟩ := p.exists_continuous (isOpen_Ioo.preimage continuous_fst) sφ (div_pos e (one_pos.trans_le one))
    obtain ⟨f', g', p₁, p₂, c₁, c₂, l₁, l₂, x, y, d⟩ := exists_apart q p d q' p' c c' sg pos e lg.le (lf.le.trans (div_le_self e.le one))
    refine ⟨f', g', p₁, p₂, x, y, (o.crossTo_le_sum (s := s) p₂ p₁ c₂ c₁ d
      (z (fun σ h => sg (((p₂.1 σ).lt_of_ne' h).trans_le (l₂ σ)).ne') fun σ h => sf (((p₁.1 σ).lt_of_ne' h).trans_le (l₁ σ)).ne')).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) o.unit_pos.le)⟩
    grw [cross_le_add q p q' p' sg b b' ⟨p₁.1, l₁⟩ ⟨p₂.1, l₂⟩, lf, lg, mul_div_cancel₀ _ (by positivity)]
  choose f g p' q' x y l using fun k : ℕ => key (Nat.one_div_pos_of_nat (n := k))
  exact le_of_tendsto_of_tendsto' (Approx.crossTo (.of_le (fun k => (p' k).raw) p.raw fun k => dist_comp_out_eq_integral.trans_le (x k))
    (.of_le (fun k => (q' k).raw) q.raw fun k => dist_comp_out_eq_integral.trans_le (y k)) n v)
    ((Continuous.tendsto' (f := fun ε => u * ∑ n ∈ s, (cross (n • r.frob) ψ φ + exp R * (M * ε + ε))) (by fun_prop) 0 _ (by simp)).comp
      tendsto_one_div_add_atTop_nhds_zero_nat) l

end RankTwoForms.Square.OnOrbit
