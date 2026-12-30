import Gln.Reciprocity.FontaineMazur.Gaussian.Zeta
import Gln.Reciprocity.FontaineMazur.Gaussian.Residue.FiniteStage
import Gln.ForMathlib.LFunction.Artin.PrimeSums

noncomputable section

open Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP DigitProfile FiltrationCone
  LatticeBox HeightUpperBound FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Gaussian

open IsDedekindDomain

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {D : ℝ → ℝ} {V W : Vec} {z ε : ℝ}
  {A : Index → ℕ} {E : ∀ i : Index, SampleSpace → Fin i.m → ZMod (A i)}

open MeasureTheory in
theorem tendsto_lebesgueWeight (hD : IsStep D) (nonneg : 0 ≤ D) :
    Tendsto (fun N => lebesgueWeight (atDigits N (count D)) / N) atTop (𝓝 (wt D)) := by
  obtain ⟨n, lo, pos, hi, inside⟩ := (under_count hD).exists_isSupportedIn
  have measurable := hD.regular.measurable
  refine (tendsto_integral_of_dominated_convergence (F := fun (N : ℕ) u => Real.exp u * (⌊D u * N⌋₊ / N))
    _ (fun N => Measurable.aestronglyMeasurable (by measurability)) hD.regular.integrable_exp_mul
    (fun N => .of_forall fun u => ?_) (.of_forall fun u =>
      ((tendsto_nat_floor_mul_div_atTop (nonneg u)).comp tendsto_natCast_atTop_atTop).const_mul _)).congr'
    ((eventually_gt_atTop 0).mono fun N hN => ?_)
  · rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    exact div_le_of_le_mul₀ N.cast_nonneg (nonneg u) (Nat.floor_le (mul_nonneg (nonneg u) N.cast_nonneg))
  · have compact := (inside N hN).isCompactlySupported pos
    dsimp only
    rw [atDigits_count hD hN] at compact ⊢
    rw [lebesgueWeight_ofCount compact, ← Real.range_exp, ← Set.image_univ,
      integral_image_eq_integral_abs_deriv_smul .univ (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt)
        Real.exp_injective.injOn, ← integral_div]
    simp [digits, Real.exp_pos, mul_div_assoc]

structure IsDigitEnlargement (V W : Vec) (o : Cone X) : Prop where
  isFull : ∀ {D}, IsFull X D V → IsFull X D W
  opposite : IsOpposite (information X V) o
  height : HeightAtMost o 0
  splits : ∀ {D a}, Under D a → Splits (information X V) o (zeta X V a)
  eq : ∀ {D a} {ϱ : ℝ≥0}, IsFull X D V → Under D a → (∀ N > 0, atDigits N a ≤ ϱ • 1) →
    zeta X W a ∔ ϱ • o = zeta X V a ∔ ϱ • o

theorem IsDigitEnlargement.count_eq {o : Cone X} (h : IsDigitEnlargement V W o) (hD : IsStep D) (full : IsFull X D V) :
    zeta X W (count D) ∔ o = zeta X V (count D) ∔ o := by
  simpa using h.eq (ϱ := 1) full (under_count hD) fun N pos => by simpa using atDigits_count_le_one hD pos

def saving (𝔭 : HeightOneSpectrum (𝓞 F)) (ξ η u : Cone X) : ℝ :=
  (pairing 𝔭).pair ξ u + (pairing 𝔭).pair η u - (pairing 𝔭).pair (ξ ∔ η) u

variable (hA : IsSide z A) (hE : ∀ i, Uniform (E i))
include hA hE

theorem isDigitEnlargement_limit {o : Index → X} (h : ∀ᶠ i in stages, Enlarges (box E i) (W i) (o i)) :
    Rep o (limit o) ∧ IsDigitEnlargement (box E) W (limit o) := by
  have hI := (hA.rep_info X hE).congr (y := fun i => info X (box E i))
    (.of_forall fun i => (info_comp_of_injective leastResidue_injective).symm)
  have ho := hI.of_norm_le (h.mono fun i h => h.opposite.norm_eq.le)
  exact ⟨ho, fun full => full.mp (h.mono fun _ h => h.full), hI.isOpposite ho (h.mono fun _ h => h.opposite),
    ho.heightAtMost_zero (h.mono fun _ h => h.centred) (h.mono fun _ h => h.height),
    fun ha => hI.splits ho (ha.rep X _) (h.mono fun _ h => h.splits _),
    fun full ha le => ((ha.rep X _).coneAdd (ho.smul _)).unique ((ha.rep X _).coneAdd (ho.smul _))
      ((full.full ha).mp (h.mono fun i h full => h.eq full (le _ i.N_pos)))⟩

variable (hD : IsStep D) (nonneg : 0 ≤ D) (full : IsFull X D (box E)) (hε : 0 < ε)
include hD nonneg full hε

theorem eventually_exists_isDigitEnlargement {z' : ℝ} (hz : 0 < z') : ∀ᶠ ℓ : ℕ in atTop, ℓ.Prime →
    ∃ W o u, HasSize (z' + z) W ∧ IsDigitEnlargement (box E) W o ∧ ∀ 𝔭 : HeightOneSpectrum (𝓞 F),
      𝔭.residueChar = ℓ → (z' * wt D - ε) / Real.log ℓ ≤ saving 𝔭 (zeta X W (count D)) o u := by
  obtain ⟨n, lo, pos, hi, inside⟩ := (under_count hD).exists_isSupportedIn
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const pos).eventually_ge_atTop (hi.toNNReal : ℝ)]
    with ℓ short prime
  have hlog : 0 < Real.log ℓ := Real.log_pos (mod_cast prime.one_lt)
  have side := (isSide_pow prime hz.le).mul hA
  rw [sub_div, mul_div_right_comm]
  have hρ := div_pos hz hlog
  generalize z' / Real.log ℓ = ρ at side hρ
  lift ρ to ℝ≥0 using hρ.le
  have small := tendsto_const_div_atTop_nhds_zero_nat (n : ℝ)
  obtain ⟨c, hc, long, loss⟩ := ((eventually_gt_atTop 0).and ((small.eventually_lt_const hρ).and
    ((small.mul_const (wt D)).eventually_le_const ((zero_mul _).trans_lt (div_pos hε hlog))))).exists
  have divisible : ∀ᶠ i : Index in stages, c ∣ i.m :=
    eventually_stages (.of_forall fun _ => ⟨c, hc, fun _ _ => id⟩)
  choose! W o J enlarges uniform norm gain using fun (i : Index) (dvd : c ∣ i.m) =>
    exists_enlarges X (hA.pos i) prime.pos ⌊(ρ * i.N : ℝ)⌋₊ (Nat.mul_div_cancel' dvd).symm (hE i)
  obtain ⟨ho, enlarged⟩ := isDigitEnlargement_limit hA hE (divisible.mono enlarges)
  have floor (i : Index) : (⌊(ρ * i.N : ℝ)⌋₊ : ℝ) ≤ ρ * i.N := Nat.floor_le (by positivity)
  have hu := (rep_limit (x := J) (C := ρ * Real.log ℓ) (divisible.mono fun i dvd => by
    grw [norm i dvd, floor]; linarith)).smul (ρ * c * hi.toNNReal)
  refine ⟨W, _, (ρ * c * hi.toNNReal) • limit J, side.hasSize_of_uniformMod (divisible.mono uniform), enlarged,
    fun 𝔭 above => le_trans (b := (ρ - n / c) * wt D) (by linarith) ?_⟩
  have hy := (under_count hD).rep X W
  refine le_of_tendsto_of_tendsto (((tendsto_floor_mul_div hρ.le).sub_const _).mul
    ((tendsto_lebesgueWeight hD nonneg).comp tendsto_N))
    (((hy.tendsto_pair hu 𝔭).add (ho.tendsto_pair hu 𝔭)).sub ((hy.coneAdd ho).tendsto_pair hu 𝔭)) ?_
  filter_upwards [divisible, full, (tendsto_floor_mul_div hρ.le).eventually_const_le long] with i dvd full long
  have := i.N_pos
  have := i.m_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at long
  rw [← add_div, ← sub_div, le_div_iff₀ (by positivity), smul_smul]
  refine le_of_eq_of_le ?_ (gain i dvd 𝔭 above full (atDigits_count_le_one hD i.N_pos) pos
    ((inside _ i.N_pos).mono le_rfl le_rfl hi.le_coe_toNNReal) short (by exact_mod_cast long) ?_)
  · rw [Nat.cast_div_charZero dvd, Nat.cast_mul, Function.comp_apply]
    field_simp
  · rw [← NNReal.coe_le_coe]
    simp only [NNReal.coe_mul, NNReal.coe_natCast]
    grw [floor]
    linarith

theorem SharpHeights.exists_isDigitEnlargement (sharp : SharpHeights X) (z₀ : ℝ) (𝔭 : HeightOneSpectrum (𝓞 F)) :
    ∃ z' ≥ z₀, ∃ W o, HasSize z' W ∧ IsDigitEnlargement (box E) W o ∧ ∀ w, HeightAtMost (zeta X (box E) (count D) ∔ o)
      ((z - deg D) * wt D + Q D + ε - 𝔭.normalizedLogNorm * saving 𝔭 (zeta X W (count D)) o w) := by
  classical
  obtain ⟨z', height, le, lt⟩ :=
    ((sharp D hD nonneg).and_eventually ((eventually_ge_atTop z₀).and (eventually_gt_atTop z))).exists
  obtain ⟨ℓ, prime, h, other, large⟩ := ((frequently_atTop.2 Nat.exists_infinite_primes).and_eventually
    ((eventually_exists_isDigitEnlargement hA hE hD nonneg full hε (sub_pos.2 lt)).and
      ((eventually_gt_atTop 𝔭.residueChar).and (eventually_gt_atTop (discr F).natAbs)))).exists
  obtain ⟨W, o, u, hW, enlarged, gain⟩ := h prime
  rw [sub_add_cancel] at hW
  refine ⟨z', le, W, o, hW, enlarged, fun w => ?_⟩
  have new : 𝔭 ∉ primesAbove F {ℓ} := by simpa using other.ne
  have total : (z' - z) * wt D - ε ≤ ∑ 𝔮 ∈ primesAbove F {ℓ},
      𝔮.normalizedLogNorm * saving 𝔮 (zeta X W (count D)) o (if 𝔮 = 𝔭 then w else u) := by
    refine le_of_eq_of_le ?_ (Finset.sum_le_sum fun 𝔮 mem => mul_le_mul_of_nonneg_left
      ((gain 𝔮 (by simpa using mem)).trans_eq (by rw [if_neg (ne_of_mem_of_not_mem mem new)]))
      𝔮.normalizedLogNorm_pos.le)
    rw [← Finset.sum_mul, sum_normalizedLogNorm_eq_log prime fun dvd =>
      discr_ne_zero F (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd large),
      mul_div_cancel₀ _ (Real.log_pos (mod_cast prime.one_lt)).ne']
  rw [← enlarged.count_eq hD full]
  refine ((height W hW).coneAdd_sub enlarged.height (insert 𝔭 (primesAbove F {ℓ}))
    fun 𝔮 => if 𝔮 = 𝔭 then w else u).mono ?_
  rw [Finset.sum_insert new, if_pos rfl]
  simp only [saving] at total ⊢
  linarith

end FontaineMazurTheory.Gaussian
