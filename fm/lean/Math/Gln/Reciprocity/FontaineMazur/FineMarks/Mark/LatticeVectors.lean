import Gln.Reciprocity.FontaineMazur.FineMarks.Mark.ExactCongruences
import Gln.Reciprocity.FontaineMazur.FineMarks.Mark.WeilPolynomials
import Gln.Reciprocity.FontaineMazur.Boxes.CoefficientField

noncomputable section

open Polynomial NumberField Finset Filter Topology FontaineMazurTheory.Boxes

namespace FontaineMazurTheory.Fine

variable {B : Base} {r : ℕ} {ϱ p : ℝ} {P : (𝓞 B.E)[X]}

theorem exists_norm_emb_sub_le (x : B.Space) : ∃ a, ‖B.emb a - x‖ ≤ ∑ i, ‖B.basis i‖ := by
  obtain ⟨a, h⟩ := B.exists_basis.choose_spec.le (ZSpan.floor B.basis x).2
  exact ⟨a, by rw [h, norm_sub_rev]; exact ZSpan.norm_fract_le B.basis x⟩

theorem IsWeil.isPurePoly (h : IsWeil r ϱ P) (pos : 0 < ϱ) : IsPurePoly B.emb r ϱ P where
  natDegree_le := h.natDegree_eq.le
  coeff_le n := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun w => h.coeff_le pos _ n
  exists_inv := by
    have (w : InfinitePlace B.E) : ‖B.emb (P.coeff 0) w‖ = ϱ ^ r := h.norm_coeff_zero _
    refine ⟨(B.emb (P.coeff 0))⁻¹, funext fun w => mul_inv_cancel₀ (norm_pos_iff.1 (by rw [this]; positivity)), ?_⟩
    rw [← le_div_iff₀ (by positivity), pi_norm_le_iff_of_nonneg (by positivity)]
    simp [this]

theorem IsWeil.nearUnipotent (h : IsWeil r ϱ P) (pos : 0 < ϱ) {ι : InfinitePlace B.E} {η η' : ℝ}
    (near : ‖(rootsAt (B.embedding ι) P).sum / ϱ - r‖ ≤ η) (le : 3 ^ r * √(2 * η) ≤ η') :
    NearUnipotent B.emb (Pi.single ι 1) r ϱ η' P := fun n => by
  have : ((X - 1) ^ r : B.Space[X]).coeff n ι = ((X - 1) ^ r : ℂ[X]).coeff n := by
    have := (coeff_map (p := ((X - 1) ^ r : B.Space[X])) (Pi.evalRingHom _ ι) n).symm
    rwa [Polynomial.map_pow, Polynomial.map_sub, map_X, Polynomial.map_one] at this
  rw [← Pi.single_mul_left, Pi.norm_single, one_mul, Pi.sub_apply, this]
  exact (h.coeff_sub_le pos near n).trans le

variable {M : Type} [AddCommGroup M] [Module B.Adic M] (ψ : Module.End B.Adic M) (e : M)

def applyPoly : (𝓞 B.E)[X] →+ M := .mk' (fun A => aeval ψ (A.map (algebraMap _ B.Adic)) e) (by simp)

theorem applyPoly_apply (A : (𝓞 B.E)[X]) : applyPoly ψ e A = aeval ψ (A.map (algebraMap _ B.Adic)) e := rfl

theorem applyPoly_monomial (j : ℕ) (a : 𝓞 B.E) :
    applyPoly ψ e (monomial j a) = algebraMap _ B.Adic a • (ψ ^ j) e := by simp [applyPoly_apply]

def IsHighIterateCombination (p ϱ : ℝ) (u : B.Space) (H D : ℕ) (c : ℝ) (x : M) : Prop :=
  ∃ A : ℕ → 𝓞 B.E, x = ∑ j ∈ Icc H D, algebraMap _ B.Adic (A j) • (ψ ^ j) e ∧
    ∑ j ∈ Icc H D, (ϱ ^ j * ‖u * B.emb (A j)‖) ^ p ≤ c

variable {ψ e} {u : B.Space} {H D : ℕ} {c c' : ℝ}

theorem IsHighIterateCombination.mono {x : M} (h : IsHighIterateCombination ψ e p ϱ u H D c x) (le : c ≤ c') :
    IsHighIterateCombination ψ e p ϱ u H D c' x := h.imp fun _ h => ⟨h.1, h.2.trans le⟩

theorem HasHighDegreeTerms.add {I : Ideal (𝓞 B.E)[X]} {Q Q' : (𝓞 B.E)[X]} (h : HasHighDegreeTerms B.emb p ϱ u I H D c Q)
    (h' : HasHighDegreeTerms B.emb p ϱ u I H D c' Q') (pos : 0 < p) (le : p ≤ 1) : HasHighDegreeTerms B.emb p ϱ u I H D (c + c') (Q + Q') := by
  obtain ⟨A, dvd, deg, mem, size⟩ := h
  obtain ⟨A', dvd', deg', mem', size'⟩ := h'
  refine ⟨A + A', dvd.add dvd', natDegree_add_le_of_degree_le deg deg', add_sub_add_comm Q Q' A A' ▸ I.add_mem mem mem', ?_⟩
  rw [map_add, mul_add]
  exact (coeffSum_add_le pos le _ _).trans (add_le_add size size')

theorem HasHighDegreeTerms.isHighIterateCombination_applyPoly {Q : (𝓞 B.E)[X]} (h : HasHighDegreeTerms B.emb p ϱ u (.span {P}) H D c Q) (pos : 0 < p) (hϱ : 0 ≤ ϱ)
    (kills : applyPoly ψ e P = 0) : IsHighIterateCombination ψ e p ϱ u H D c (applyPoly ψ e Q) := by
  obtain ⟨A, dvd, deg, mem, size⟩ := h
  obtain ⟨F, hF⟩ := Ideal.mem_span_singleton'.1 mem
  have eq : applyPoly ψ e Q = applyPoly ψ e A := by
    rw [← sub_eq_zero, ← map_sub, ← hF, applyPoly_apply, Polynomial.map_mul, map_mul, Module.End.mul_apply,
      ← applyPoly_apply ψ e, kills, map_zero]
  refine ⟨A.coeff, ?_, le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) ((sum_le_coeffSum pos _ _).trans size)⟩
  · simp only [eq, ← applyPoly_monomial, ← map_sum]
    congr 1
    ext j : 1
    simp only [finsetSum_coeff, coeff_monomial, sum_ite_eq', mem_Icc, left_eq_ite_iff, not_and_or, not_le]
    exact fun h => h.elim (X_pow_dvd_iff.1 dvd j) fun h => coeff_eq_zero_of_natDegree_lt (deg.trans_lt h)
  · rw [coeff_C_mul, coeff_scaled, mul_smul_comm, norm_smul, Real.norm_of_nonneg (by positivity)]

variable (ψ e) in
structure AreVectors (ι : InfinitePlace B.E) (p ϱ : ℝ) (u : B.Space) (H D : ℕ) (c ε : ℝ) (ω ω' : 𝓞 B.E) : Prop where
  near : ‖u * B.emb ω - Pi.single ι 1‖ ^ p ≤ ε
  near' : ‖ϱ • u * B.emb ω' - Pi.single ι 1‖ ^ p ≤ ε
  late : IsHighIterateCombination ψ e p ϱ u H D c (algebraMap _ B.Adic ω • e)
  highIterateCombination_smul : IsHighIterateCombination ψ e p ϱ u H D c (algebraMap _ B.Adic ω' • ψ e)
  short : IsHighIterateCombination ψ e p ϱ u H D (c * ε) (algebraMap _ B.Adic ω' • ψ e - algebraMap _ B.Adic ω • e)

theorem exists_areVectors (ι : InfinitePlace B.E) (pos : 0 < p) (le : p ≤ 1) (e : M) (r : ℕ) :
    ∃ c > 0, ∀ ε > 0, ε ≤ 1 → ∃ η > 0, ∃ D : ℕ, ∀ {ϱ H P u} {ψ : Module.End B.Adic M}, 1 ≤ ϱ → 0 < H → IsWeil r ϱ P →
      applyPoly ψ e P = 0 → ‖(rootsAt (B.embedding ι) P).sum / ϱ - r‖ ≤ η → IsUnit u →
      ‖u‖ * 2 ^ r * ϱ ^ (r * H + D) ≤ η → ∃ ω ω', AreVectors ψ e ι p ϱ u H (r * H + D) c ε ω ω' := by
  obtain ⟨L, hL, h⟩ := exists_vectors (exists_norm_emb_sub_le (B := B)) pos le (e := Pi.single ι 1)
    (by simp [Pi.norm_single]) r
  refine ⟨L * 3, by positivity, fun ε hε one => ?_⟩
  obtain ⟨η', hη', D, h⟩ := h ε hε one
  have cont : Continuous fun η : ℝ => 3 ^ r * √(2 * η) := by fun_prop
  obtain ⟨η, hη, small, small'⟩ :=
    (((cont.tendsto' 0 0 (by simp)).eventually_le_const hη').and (eventually_le_nhds hη')).exists_gt
  refine ⟨η, hη, D, fun {ϱ H P u ψ} hϱ hH hP kills near hu fine => ?_⟩
  have hϱ' : 0 < ϱ := by positivity
  obtain ⟨F, hF, dvd⟩ := hP.exists_pow hH
  obtain ⟨ω, ω', h₁, h₂, h₃, h₄⟩ := h (.span {P}) hϱ (hP.isPurePoly hϱ') (hF.isPurePoly (by positivity))
    (Ideal.mem_span_singleton_self P) (Ideal.mem_span_singleton.2 dvd) (hP.nearUnipotent hϱ' near small) hu
    (fine.trans small')
  refine ⟨ω, ω', h₁, by rwa [smul_mul_assoc, ← mul_smul_comm], ?_, ?_, ?_⟩
  · simpa [applyPoly_apply] using (h₃.isHighIterateCombination_applyPoly pos hϱ'.le kills).mono (c' := L * 3) (by linarith)
  · simpa [applyPoly_apply] using ((h₃.add h₄ pos le).isHighIterateCombination_applyPoly pos hϱ'.le kills).mono (c' := L * 3) (by nlinarith)
  · simpa [applyPoly_apply] using (h₄.isHighIterateCombination_applyPoly pos hϱ'.le kills).mono (c' := L * 3 * ε) (by nlinarith)

end FontaineMazurTheory.Fine
