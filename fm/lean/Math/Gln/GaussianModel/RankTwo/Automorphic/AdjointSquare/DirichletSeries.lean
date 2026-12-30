import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.Defs
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Moments

noncomputable section
namespace Automorphic.Adjoint
open NumberField Finset Filter Topology ComplexConjugate
open Complex (I)
variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} {S : Finset (Place F)} {a : Ideal (𝓞 F) → ℂ} {v : Place F} {s : ℂ} {σ : ℝ}

theorem term_le (a : Ideal (𝓞 F) → ℂ) (ψ : Hecke F) (l : σ ≤ s.re) (𝔫) :
    ‖a 𝔫 * ψ.χ 𝔫 / (𝔫.absNorm : ℂ) ^ s‖ ≤ ‖a 𝔫‖ ^ 1 / (𝔫.absNorm : ℝ) ^ σ := by
  by_cases h : 𝔫 = ⊥
  · rw [h, ψ.χ_bot, mul_zero, zero_div, norm_zero]; positivity
  have := one_le_absNorm h
  grw [norm_div, norm_mul, ψ.norm_le, mul_one, pow_one, Complex.norm_natCast_cpow_of_pos (mod_cast absNorm_pos h)]
  gcongr

section
variable (m : Moment a 1)
include m

theorem twisted_le (l : 1 < σ) : ∃ C, ∀ ψ (s : ℂ), σ ≤ s.re → ‖twisted a ψ s‖ ≤ C :=
  ⟨_, fun ψ _ u => tsum_of_norm_bounded (moment_iff.1 m σ l).hasSum (term_le a ψ u)⟩

theorem differentiableOn_twisted (ψ) : DifferentiableOn ℂ (twisted a ψ) {s | 1 < s.re} := fun s l => by
  obtain ⟨σ, l, u⟩ := exists_between l.out
  refine ((Complex.differentiableOn_tsum_of_summable_norm (moment_iff.1 m σ l) (fun 𝔫 => ?_) (GaussianFoundations.HeckeCharacters₂.isOpen_re σ)
    fun 𝔫 s u => term_le a ψ u.out.le 𝔫).differentiableAt ((GaussianFoundations.HeckeCharacters₂.isOpen_re σ).mem_nhds u)).differentiableWithinAt
  simp only [mul_div_assoc, ← ψ.term_apply, ψ.term_eq]; fun_prop

theorem tail_le : ∃ C ≥ 0, ∀ (ψ : Hecke F) (s : ℂ), ∀ Z > 0, 2 ≤ s.re →
    ‖twisted a ψ s - ∑ 𝔫 ∈ ideals F Z, a 𝔫 * ψ.χ 𝔫 / (𝔫.absNorm : ℂ) ^ s‖ ≤ C * Z ^ (2 - s.re) := by
  have h := (moment_iff.1 m 2 one_lt_two).hasSum
  refine ⟨_, h.nonneg fun _ => by positivity, fun ψ s Z p l => ?_⟩
  rw [twisted, ← ((m.twist ψ).summable le_rfl (by linarith)).sum_add_tsum_compl (s := ideals F Z), add_sub_cancel_left,
    _root_.tsum_subtype _ fun 𝔫 => a 𝔫 * ψ.χ 𝔫 / (𝔫.absNorm : ℂ) ^ s]
  refine tsum_of_norm_bounded (h.mul_right _) fun 𝔫 => ?_
  by_cases i : 𝔫 ∈ ideals F Z
  · rw [Set.indicator_of_notMem (by simpa), norm_zero]; positivity
  grw [norm_indicator_le_norm_self]
  by_cases b : 𝔫 = ⊥
  · simp [b]
  have u : Z < 𝔫.absNorm := by simpa [mem_ideals, b] using i
  grw [term_le a ψ le_rfl, ← Real.rpow_le_rpow_of_nonpos p u.le (by linarith), Real.rpow_sub (absNorm_pos b),
    div_mul_div_cancel₀ (Real.rpow_pos_of_pos (absNorm_pos b) _).ne']

theorem twisted_ge (one : a ⊤ = 1) : ∀ᶠ c in atTop, ∀ ψ (s : ℂ), s.re = c → 1 / 2 ≤ ‖twisted a ψ s‖ := by
  obtain ⟨C, -, le⟩ := tail_le m
  have t := ((tendsto_rpow_atBot_of_base_gt_one (3 / 2) (by norm_num)).comp (tendsto_atBot_add_const_left _ 2 tendsto_neg_atTop_atBot)).const_mul C
  filter_upwards [t.eventually_le_const (u := 1 / 2) (by simp), eventually_ge_atTop 2] with c u l ψ s e
  subst e
  have : ideals F (3 / 2) = {⊤} := by
    ext 𝔫
    rw [mem_ideals, mem_singleton, ne_eq, ← Ideal.absNorm_eq_zero_iff, ← Ideal.absNorm_eq_one_iff, le_div_iff₀ two_pos]
    norm_cast; omega
  have h := (le ψ s (3 / 2) (by norm_num) l).trans u
  rw [this, norm_sub_rev] at h
  grw [← norm_sub_norm_le] at h
  simp [one] at h; linarith

end

def localCoeff (f : Eigenform F) (v : Place F) (k : ℕ) : ℂ := ∑ j ∈ range (k + 1), sym (f.α v / f.β v) (f.β v / f.α v) j

theorem adjoint_eq : adjoint f S = euler (without S (localCoeff f)) := rfl

theorem local_zero (v) : without S (localCoeff f) v 0 = 1 := without_zero (by simp [localCoeff]) v

theorem adjoint_top : adjoint f S ⊤ = 1 := euler_top local_zero

theorem ratio_le (h : ¬v.asIdeal ∣ f.level) : ‖f.α v / f.β v‖ ≤ rootSize f v ^ 2 ∧ ‖f.β v / f.α v‖ ≤ rootSize f v ^ 2 := by
  have e := norm_mul (f.α v) _ ▸ norm_det f h
  simp only [norm_div]
  rw [div_eq_mul_inv, div_eq_mul_inv, inv_eq_of_mul_eq_one_left e, inv_eq_of_mul_eq_one_right e, ← sq, ← sq]
  exact ⟨by grw [norm_α_le], by grw [norm_β_le]⟩

variable [HasSaving]

theorem rootSize_le (h : ¬v.asIdeal ∣ f.level) : rootSize f v ^ 2 ≤ pnorm v := by
  obtain ⟨θ, l, le⟩ := HasSaving.generic f
  have one := one_le_two.trans (two_le_pnorm v)
  rw [← Real.le_sqrt' (rootSize_pos f v)]
  exact max_le (Real.one_le_sqrt.2 one) ((max_le_iff.2 (le v h)).trans (by rw [Real.sqrt_eq_rpow]; gcongr))

theorem moment_adjoint (h : ∀ v ∉ S, ¬v.asIdeal ∣ f.level) : Moment (adjoint f S) 1 := by
  classical
  refine moment_iff.2 fun σ l => summable_of_local (d := fun v k => ‖without S (localCoeff f) v k‖ / ((pnorm v : ℝ) ^ σ) ^ k)
    (by simp [adjoint_top]) (fun v k 𝔫 n => ?_) (by simp [local_zero]) ?_
  · rw [adjoint_eq, euler_pow_mul local_zero n, norm_mul, map_mul, map_pow, Nat.cast_mul, Real.mul_rpow, Nat.cast_pow, ← Real.rpow_pow_comm] <;>
      first | positivity | ring
  refine (summable_prod_geometric (u := fun v => if v ∈ S then 0 else rootSize f v ^ 2 / (pnorm v : ℝ) ^ σ) (fun v => by positivity)
    (fun v => ?_) ?_ 2).of_nonneg_of_le (fun _ => by positivity) fun ⟨v, k⟩ => ?_
  · split; simp
    exact (div_lt_one (Real.rpow_pos_of_pos (pnorm_pos v) _)).2
      ((rootSize_le (h v ‹_›)).trans_lt (Real.self_lt_rpow_of_one_lt (mod_cast one_lt_pnorm v) l))
  · refine ((((moment_iff.1 (HasSaving.second f h) σ l).comp_injective IsDedekindDomain.HeightOneSpectrum.asIdeal_injective).mul_left 8).add
      ((summable_pnorm F l).mul_left 2)).of_nonneg_of_le (fun _ => by positivity) fun v => ?_
    dsimp; split; positivity
    have := rootSize_pow_le f (h v ‹_›) 1 1
    simp only [pow_one, mul_one, sym_one] at this
    grw [this, coeff_prime f ‹_›]; exact le_of_eq (by ring)
  by_cases m : v ∈ S
  · simp [m, sym_zero_zero]
  obtain ⟨a, b⟩ := ratio_le (h v m)
  have : ‖localCoeff f v (k + 1)‖ ≤ ∑ _ ∈ range (k + 2), ((k + 1 : ℕ) + 1) * (rootSize f v ^ 2) ^ (k + 1) := norm_sum_le_of_le _ fun j i => by
    have := mem_range_succ_iff.1 i
    grw [norm_sym_le a b]; gcongr; exact one_le_pow₀ (one_le_rootSize f v)
  grw [without_of_notMem m, this]; simp [m]; exact le_of_eq (by ring)

omit [HasSaving] in
theorem rankinFactor_eq [HasUnitarity] (h : ¬v.asIdeal ∣ f.level) (c s : ℂ) : let z := c * (pnorm v : ℂ) ^ (-s)
    rankinFactor f v c s = (1 - f.α v / f.β v * z)⁻¹ * (1 - f.β v / f.α v * z)⁻¹ * (1 - z)⁻¹ * (1 - z)⁻¹ := by
  have sum := HasUnitarity.out f v h
  have prod := Complex.inv_eq_conj (norm_det f h)
  obtain ⟨a, b⟩ := mul_ne_zero_iff.1 (norm_ne_zero_iff.1 ((norm_det f h).trans_ne one_ne_zero))
  rw [map_add] at sum; rw [map_mul, mul_inv] at prod
  have : (conj (f.α v) - (f.α v)⁻¹) * (conj (f.α v) - (f.β v)⁻¹) = 0 := by linear_combination conj (f.α v) * sum + prod
  simp only [rankinFactor, eulerFactor_one, eq_sub_of_add_eq' sum]
  rcases mul_eq_zero.1 this with e | e <;>
    simp only [sub_eq_zero.1 e, add_sub_cancel_left, add_sub_cancel_right, mul_inv_cancel₀ a, mul_inv_cancel₀ b] <;> ring_nf

def omitted (S : Finset (Place F)) (ψ : Hecke F) (s : ℂ) : ℂ := ∏ v ∈ S, (1 - ψ.term s v.asIdeal)

theorem quartic_eq [HasUnitarity] (h : ∀ v ∉ S, ¬v.asIdeal ∣ f.level) (Q : Quartic f S) (ψ) (l : 3 < s.re) :
    Q.R ψ s = twisted (adjoint f S) ψ s * (omitted S ψ s * ψ.series s) * ((s - drift ψ * I) * (s - drift ψ * I - 1)) := by
  classical
  have one : 1 < s.re := by linarith
  have fin : HasProd (fun v => if v ∈ S then 1 - ψ.term s v.asIdeal else 1) (omitted S ψ s) := by
    convert hasProd_prod_of_ne_finset_one (s := S) (L := .unconditional _) _ <;> simp +contextual [omitted]
  refine (div_eq_iff (by apply mul_ne_zero <;> apply Complex.ne_zero_of_re_pos <;> simp <;> linarith)).1
    (((hasProd_subtype_iff_mulIndicator (s := {v | v ∉ S}) (f := fun v => rankinFactor f v (ψ.χ v.asIdeal) s)).1 (Q.eq ψ l)).unique ?_)
  refine ((hasProd_twist local_zero (moment_adjoint h) ψ one).mul (fin.mul (ψ.hasProd one))).congr_fun fun v => ?_
  have e : ψ.χ v.asIdeal * (pnorm v : ℂ) ^ (-s) = ψ.term s v.asIdeal := by rw [Complex.cpow_neg]; rfl
  have lt := ψ.norm_term_lt (one_pos.trans one) v
  by_cases m : v ∈ S
  · have : 1 - ψ.term s v.asIdeal ≠ 0 := fun z => by simp [← sub_eq_zero.1 z] at lt
    simp [m, ← mul_pow, this, tsum_geometric_of_norm_lt_one]
  have small {w : ℂ} (u : ‖w‖ ≤ rootSize f v ^ 2) : ‖w * ψ.term s v.asIdeal‖ < 1 := by
    grw [norm_mul, u, rootSize_le (h v m), ψ.norm_term_le (by linarith), mul_inv_lt_iff₀ (Real.rpow_pos_of_pos (pnorm_pos v) _), one_mul]
    exact Real.self_lt_rpow_of_one_lt (mod_cast one_lt_pnorm v) one
  have two := hasSum_sym (small (ratio_le (h v m)).1) (small (ratio_le (h v m)).2)
  have geo := hasSum_geometric_of_norm_lt_one lt
  rw [Set.mulIndicator_of_mem m, rankinFactor_eq (h v m), e, without_of_notMem m]
  simp only [m, ↓reduceIte, one_mul]; congr 1
  rw [← two.tsum_eq, ← geo.tsum_eq, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm two.summable.norm geo.summable.norm]
  refine tsum_congr fun k => ?_
  rw [localCoeff, sum_mul]
  exact sum_congr rfl fun j i => by rw [mul_assoc, pow_mul_pow_sub _ (mem_range_succ_iff.1 i)]

end Automorphic.Adjoint
