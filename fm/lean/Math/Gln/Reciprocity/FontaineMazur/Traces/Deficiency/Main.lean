import Gln.Reciprocity.FontaineMazur.Traces.Deficiency.Growth
import Gln.Reciprocity.FontaineMazur.Traces.Deficiency.Eigenvalues
import Gln.Reciprocity.FontaineMazur.Traces.Deficiency.Conjugates
import Gln.Reciprocity.FontaineMazur.Traces.Deficiency.PrimePowerPrediction
import Gln.Reciprocity.FontaineMazur.Traces.Deficiency.RationalExponent

noncomputable section

open Finset Real Filter NumberField Polynomial
open scoped ComplexConjugate

namespace FontaineMazurTheory.Traces.Rep.Growth

open Deficiency

variable {R : Rep} {E : Type} [Field E] [NumberField E] (G : R.Growth E) {p : ℕ}

theorem exists_companion (p : ℕ) : ∃ M : Matrix (Fin R.r) (Fin R.r) (𝓞 E), R.Good p →
    M.charpoly = G.poly p ∧ G.ι M.det = (R.ρ (R.frob p)).det ∧ ∀ j, G.ι (M ^ j).trace = R.trace p j := by
  by_cases good : R.Good p
  · obtain ⟨M, poly, det, pow⟩ :=
      Eigenvalues.exists_companion (Eigenvalues.injective_of_charZero G.ι) (G.map_poly good)
    exact ⟨M, fun _ => ⟨poly, det, fun j => by rw [(pow j).2, Rep.trace, map_pow]⟩⟩
  · exact ⟨0, fun h => (good h).elim⟩

def companion (p : ℕ) : Matrix (Fin R.r) (Fin R.r) (𝓞 E) := (G.exists_companion p).choose

theorem companion_spec (good : R.Good p) : (G.companion p).charpoly = G.poly p ∧
    G.ι (G.companion p).det = (R.ρ (R.frob p)).det ∧ ∀ j, G.ι (G.companion p ^ j).trace = R.trace p j :=
  (G.exists_companion p).choose_spec good

def eigenvalue (p : ℕ) (a : (E →+* ℂ) × Fin R.r) : ℂ :=
  (Eigenvalues.exists_charpoly_eq_prod ((G.companion p).map (a.1.comp (algebraMap (𝓞 E) E)))).choose a.2

theorem charpoly_eq_prod (p : ℕ) (σ : E →+* ℂ) :
    ((G.companion p).map (σ.comp (algebraMap (𝓞 E) E))).charpoly = ∏ i, (X - C (G.eigenvalue p (σ, i))) :=
  (Eigenvalues.exists_charpoly_eq_prod _).choose_spec

theorem isRoot_iff {σ : E →+* ℂ} {α : ℂ} :
    ((G.companion p).charpoly.map (σ.comp (algebraMap (𝓞 E) E))).IsRoot α ↔
      ∃ i, G.eigenvalue p (σ, i) = α := by
  rw [← Matrix.charpoly_map, charpoly_eq_prod, isRoot_prod]
  simp only [root_X_sub_C, mem_univ, true_and]

theorem rootsLE_iff (good : R.Good p) {B : ℝ} : RootsLE (G.poly p) B ↔ ∀ a, ‖G.eigenvalue p a‖ ≤ B := by
  simp only [RootsLE, ← (G.companion_spec good).1, isRoot_iff]
  simp

theorem map_trace (p j : ℕ) (σ : E →+* ℂ) :
    σ ((G.companion p ^ j).trace : 𝓞 E) = ∑ i, G.eigenvalue p (σ, i) ^ j := by
  rw [← Eigenvalues.trace_pow (G.charpoly_eq_prod p σ), ← Matrix.map_pow, ← AddMonoidHom.map_trace]; rfl

theorem isIntegral_eigenvalue (p : ℕ) (a) : IsIntegral ℤ (G.eigenvalue p a) := by
  let _ := (a.1.comp (algebraMap (𝓞 E) E)).toAlgebra
  exact isIntegral_trans (A := 𝓞 E) _ ⟨_, (G.companion p).charpoly_monic,
    (eval_map _ _).symm.trans ((G.isRoot_iff (σ := a.1)).2 ⟨a.2, rfl⟩)⟩

theorem exists_eq_conj (p : ℕ) (a) : ∃ a', G.eigenvalue p a' = conj (G.eigenvalue p a) := by
  have := ((G.isRoot_iff (p := p) (σ := a.1)).2 ⟨a.2, rfl⟩).map (f := starRingEnd ℂ)
  rw [Polynomial.map_map, ← RingHom.comp_assoc, isRoot_iff] at this
  exact this.elim fun _ h => ⟨_, h⟩

theorem norm_trace_le (good : R.Good p) (j : ℕ) (σ : E →+* ℂ) :
    ‖σ ((G.companion p ^ j).trace : 𝓞 E)‖ ≤ R.r * ((p : ℝ) ^ G.κ) ^ j := by
  rw [map_trace]
  refine (norm_sum_le_of_le (n := fun _ => ((p : ℝ) ^ G.κ) ^ j) _ fun i _ => ?_).trans (by simp)
  grw [norm_pow, (G.rootsLE_iff good).1 (G.rootsLE good)]

theorem trace_mem_tame (k : ℕ) (σ : E →+* ℂ) :
    (fun t : ℕ × ℕ => σ ((G.companion t.1 ^ (t.2 * k)).trace : 𝓞 E)) ∈ tame R := by
  refine conjugate_mem_tame (f := fun g => (R.ρ (g ^ k)).trace) (K := R.r + k * ⌈G.κ⌉₊) G.ι
    (trace_mem R k) (fun d ν => ?_) (fun d ν => ?_) σ
  · rw [(G.companion_spec ν.good).2.2, ← pow_mul, R.trace_pow_of_isConj ν.isConj]
  · refine (canonicalEmbedding.norm_le_iff _ _).2 fun σ => (G.norm_trace_le ν.good _ σ).trans ?_
    have := G.κ_nonneg
    dsimp only
    grw [pow_mul, rpow_pow_comm ν.p.cast_nonneg, ν.le, ← exp_mul, ← exp_nat_mul, le_exp_self R.r, ← exp_add]
    gcongr
    calc _ ≤ (R.r : ℝ) + k * (d * ⌈G.κ⌉₊) := by grw [← Nat.le_ceil]
      _ ≤ _ := by norm_cast; nlinarith [Nat.zero_le (R.r * d), Nat.zero_le (k * ⌈G.κ⌉₊)]

include G in
theorem pow_mem_tame : (fun t : ℕ × ℕ => (t.1 : ℂ) ^ t.2) ∈ tame R := by
  simpa using conjugate_mem_tame (z := fun t => (t.1 : 𝓞 E) ^ t.2) (f := R.χ) (K := 1) G.ι
    (character_mem R)
    (fun d ν => by simp [← isConj_iff_eq.1 (R.χ.map_isConj ν.isConj), R.χ_frob ν.good])
    (fun d ν => (canonicalEmbedding.norm_le_iff _ _).2 fun σ => by
      simpa using ν.le.trans (exp_le_exp.2 (lt_add_one _).le)) (Classical.arbitrary _)

theorem exists_spectrum : ∃ S : Spectrum, S.Good = R.Good ∧ S.θ = G.κ * 2 ∧
    ∀ p, ∃ a, S.b p = ‖G.eigenvalue p a‖ ^ 2 ∧ ∀ a', ‖G.eigenvalue p a'‖ ≤ ‖G.eigenvalue p a‖ := by
  have : Nonempty (Fin R.r) := ⟨⟨0, R.r_pos⟩⟩
  choose top largest using fun p => Finite.exists_max fun a => ‖G.eigenvalue p a‖
  let I := ((E →+* ℂ) × Fin R.r) × ((E →+* ℂ) × Fin R.r)
  let β (p) (i : I) := G.eigenvalue p i.1 * G.eigenvalue p i.2
  have sum (p j) : ∑ i, β p i ^ j = (∑ σ : E →+* ℂ, σ ((G.companion p ^ j).trace : 𝓞 E)) ^ 2 := by
    simp only [map_trace, β, mul_pow]
    rw [← Fintype.sum_prod_type (G.eigenvalue p · ^ j), sq, sum_mul_sum, Fintype.sum_prod_type]
  obtain ⟨W, hW, one, mem⟩ := exists_tame (R := R) (((Set.finite_Iic (Fintype.card I)).image
    fun m (t : ℕ × ℕ) => elem (β t.1 · ^ t.2) m).insert _) (Set.insert_subset G.pow_mem_tame <| by
      rintro _ ⟨m, -, rfl⟩
      convert elem_mem (tame R) (z := fun i (t : ℕ × ℕ) => β t.1 i ^ t.2) (fun k _ => ?_) m using 0
      · rw [_root_.funext (elem_apply _ m)]; rfl
      convert pow_mem (sum_mem fun σ (_ : σ ∈ univ) => G.trace_mem_tame k σ) 2 using 1
      ext t
      simp only [Finset.sum_apply, Pi.pow_apply, ← pow_mul, sum])
  refine ⟨{
    I, β, W
    Good := R.Good
    prime := And.left
    eventually_good := (eventually_ge_atTop R.first).mono fun _ le prime => ⟨prime, le⟩
    isIntegral p i := (G.isIntegral_eigenvalue p _).mul (G.isIntegral_eigenvalue p _)
    rational p j := ?_
    b p := ‖G.eigenvalue p (top p)‖ ^ 2
    norm_le p i := by rw [norm_mul, sq]; gcongr <;> apply largest
    exists_eq p := ?_
    θ := G.κ * 2
    θ_nonneg := by linarith [G.κ_nonneg]
    le_rpow {p} good := by
      grw [rpow_mul p.cast_nonneg, rpow_two, (G.rootsLE_iff good).1 (G.rootsLE good)]
    one_mem := one
    pow_mem := mem (.inl rfl)
    elem_mem m hm := mem (.inr ⟨m, hm, rfl⟩)
    predictable := hW.predictable one }, rfl, rfl, fun p => ⟨top p, rfl, largest p⟩⟩
  · rw [sum]
    refine pow_mem (Algebra.mem_bot.2 ⟨Algebra.trace ℚ E ((G.companion p ^ j).trace : 𝓞 E), ?_⟩) 2
    rw [trace_eq_sum_embeddings]
    exact (Fintype.sum_equiv (RingHom.equivRatAlgHom E ℂ) _ _ fun _ => rfl).symm
  · obtain ⟨a, ha⟩ := G.exists_eq_conj p (top p)
    exact ⟨(top p, a), by simp [β, ha, Complex.mul_conj']⟩

theorem exists_nearly (pos : 0 < G.κ) : ∃ S : Spectrum, S.Nearly ∧ S.Good = R.Good ∧ S.θ = G.κ * 2 ∧
    ∀ p, ∃ a, S.b p = ‖G.eigenvalue p a‖ ^ 2 := by
  obtain ⟨S, same, θ, top⟩ := G.exists_spectrum
  refine ⟨S, fun ϑ hϑ => (G.nearly pos _ (half_pos hϑ)).mono fun n => le_trans ?_, same, θ,
    fun p => (top p).imp fun _ => And.left⟩
  rw [Nat.cast_le, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun p hp => ?_) ((Set.finite_Iic ⌊exp n⌋₊).subset fun p hp => Nat.le_floor hp.2.1)
  obtain ⟨le, good, low⟩ := Spectrum.mem_below.1 hp
  obtain ⟨a, eq, largest⟩ := top p
  rw [same] at good
  rw [eq, show S.θ - ϑ = (G.κ - ϑ / 2) * 2 by linarith, rpow_mul p.cast_nonneg, rpow_two] at low
  exact ⟨good, le, (G.rootsLE_iff good).2 fun a' =>
    (largest a').trans (le_of_sq_le_sq low.le (by positivity))⟩

theorem rational_and_attained (pos : 0 < G.κ) : (∃ x : ℚ, G.κ = x) ∧ ∃ C : ℕ, ∀ᶠ y : ℝ in atTop,
    ({p : ℕ | R.Good p ∧ p ≤ exp y ∧ ∀ a, ‖G.eigenvalue p a‖ < (p : ℝ) ^ G.κ}.ncard : ℝ) ≤ y ^ C := by
  obtain ⟨S, nearly, same, θ, top⟩ := G.exists_nearly pos
  obtain ⟨x, hx⟩ := not_not.1 nearly.not_irrational
  obtain ⟨C, few⟩ := nearly.fewPrimesBelow_rpow
  refine ⟨⟨x / 2, by push_cast; linarith⟩, C, few.mono fun y => le_trans ?_⟩
  rw [Nat.cast_le, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard fun p ⟨good, le, low⟩ => Spectrum.mem_below.2 ⟨le, same ▸ good, ?_⟩
  obtain ⟨a, eq⟩ := top p
  simp only [eq, θ, rpow_mul p.cast_nonneg, rpow_two]
  gcongr
  exact low a

theorem κ_eq_zero (det : ∀ g, (R.ρ g).det = 1) : G.κ = 0 := by
  by_contra ne
  obtain ⟨S, nearly, same, θ, top⟩ := G.exists_nearly (G.κ_nonneg.lt_of_ne' ne)
  suffices S.θ = 0 from ne (by linarith)
  refine nearly.θ_eq_zero fun p good => ?_
  rw [same] at good
  have one : (G.companion p).det = 1 :=
    Eigenvalues.injective_of_charZero G.ι (by rw [(G.companion_spec good).2.1, det, map_one])
  have unit (a) : IsIntegral ℤ (G.eigenvalue p a)⁻¹ := by
    have := Eigenvalues.det_eq (G.charpoly_eq_prod p a.1)
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, one, map_one, ← mul_prod_erase _ _ (mem_univ a.2)] at this
    rw [inv_eq_of_mul_eq_one_right this.symm]
    exact .prod _ fun _ _ => G.isIntegral_eigenvalue _ _
  obtain ⟨a, eq⟩ := top p
  obtain ⟨a', ha'⟩ := G.exists_eq_conj p a
  rw [eq, Complex.ofReal_pow, ← Complex.mul_conj', ← ha', mul_inv]
  exact (unit a).mul (unit a')

theorem finite_traces (G : R.Growth E) (det : ∀ g, (R.ρ g).det = 1) :
    ((R.trace · 1) '' {p | R.Good p}).Finite := by
  refine (((Embeddings.finite_of_norm_le E ℂ R.r).preimage
    RingOfIntegers.coe_injective.injOn).image G.ι).subset ?_
  rintro _ ⟨p, good, rfl⟩
  refine ⟨_, ⟨RingOfIntegers.isIntegral_coe _, fun σ => ?_⟩, (G.companion_spec good).2.2 1⟩
  exact (G.norm_trace_le good 1 σ).trans (by simp [G.κ_eq_zero det])

end FontaineMazurTheory.Traces.Rep.Growth
