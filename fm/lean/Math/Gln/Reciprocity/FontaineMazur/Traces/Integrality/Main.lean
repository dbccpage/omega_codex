import Gln.Reciprocity.FontaineMazur.Traces.Integrality.TraceSpan
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.FontaineMazur.Traces.Integrality.PowerSums
import Gln.Reciprocity.FontaineMazur.Traces.Deficiency.Eigenvalues

noncomputable section

open Finset Real Filter NumberField

namespace FontaineMazurTheory.Traces

namespace Integers

theorem exists_isIntegral_trace {K : Type*} [Field K] [CharZero K] {A : Submodule ℤ K} (fg : A.FG)
    (r : ℕ) : ∃ J : ℕ, 1 ≤ J ∧ ∀ M : Matrix (Fin r) (Fin r) K,
      (∀ j, 1 ≤ j → j ≤ J → (M ^ j).trace ∈ A) → IsIntegral ℤ M.trace := by
  let f := algebraMap K (AlgebraicClosure K)
  obtain ⟨J, h⟩ := exists_forall_isIntegral (Fin r)
    ((fg.sup (Submodule.fg_span_singleton (r : K))).map f.toAddMonoidHom.toIntLinearMap)
  refine ⟨J + 1, by omega, fun M mem => ?_⟩
  obtain ⟨α, hα⟩ := Eigenvalues.exists_charpoly_eq_prod (f.mapMatrix M)
  have trace (j : ℕ) : f (M ^ j).trace = ∑ i, α i ^ j := by
    rw [← Eigenvalues.trace_pow hα, ← map_pow]
    exact AddMonoidHom.map_trace f _
  have integral := h α fun j le => ⟨(M ^ j).trace, by
    rcases j.eq_zero_or_pos with rfl | pos
    · exact Submodule.mem_sup_right (by simp)
    · exact Submodule.mem_sup_left (mem j pos (by omega)), trace j⟩
  have one := trace 1
  simp only [pow_one] at one
  obtain ⟨P, monic, root⟩ := IsIntegral.sum (s := univ) α fun i _ => integral i
  refine ⟨P, monic, f.injective ?_⟩
  rw [Polynomial.hom_eval₂, one, map_zero, ← root]
  congr 1

theorem norm_le_of_elimination {ι β : Type*} (f : (ι → ℤ) →+ ℂ) (e : β → ℤ) (t : Finset β)
    {b : β → ι → ℤ} {H : ℝ} (two : 2 ≤ H) (hb : ∀ k ∈ t, (∀ i, ‖b k i‖ ≤ H) ∧ ‖f (b k)‖ ≤ H)
    (ha : ∀ i, ‖(∑ k ∈ t, e k • b k) i‖ ≤ H) : ‖f (∑ k ∈ t, e k • b k)‖ ≤ H ^ 4 ^ #t := by
  induction t using Finset.cons_induction generalizing b H with
  | empty => simp; linarith
  | cons k₀ t notMem ih =>
  have one : 1 ≤ H := by linarith
  obtain ⟨first, rest⟩ := (forall_mem_cons _ _).1 hb
  rw [card_cons]
  by_cases zero : b k₀ = 0
  · rw [sum_cons, zero, smul_zero, zero_add] at ha ⊢
    exact (ih two rest ha).trans (pow_le_pow_right₀ one (by gcongr <;> omega))
  obtain ⟨i₀, ne⟩ := Function.ne_iff.1 zero
  let T : (ι → ℤ) →+ ι → ℤ := .mk' (fun x => b k₀ i₀ • x - x i₀ • b k₀) fun x y => by
    simp only [Pi.add_apply]; module
  have hT (x) : T x = b k₀ i₀ • x - x i₀ • b k₀ := rfl
  have product {M : Type} [NormedAddCommGroup M] {c : ℤ} {x : M} (hc : ‖c‖ ≤ H) (hx : ‖x‖ ≤ H) :
      ‖c • x‖ ≤ H * H := (norm_zsmul_le _ _).trans (by gcongr)
  have cube : H * H + H * H ≤ H ^ 3 := by nlinarith
  have coords {x : ι → ℤ} (hx : ∀ i, ‖x i‖ ≤ H) (i) : ‖T x i‖ ≤ H ^ 3 :=
    (norm_sub_le_of_le (product (first.1 i₀) (hx i)) (product (hx i₀) (first.1 i))).trans cube
  have image : ∑ k ∈ t, e k • T (b k) = T (∑ k ∈ t.cons k₀ notMem, e k • b k) := by
    simp only [sum_cons, map_add, map_sum, map_zsmul, hT (b k₀), sub_self, smul_zero, zero_add]
  generalize ∑ k ∈ t.cons k₀ notMem, e k • b k = a at *
  have le := ih (b := fun k => T (b k)) (H := H ^ 3) (by nlinarith) (fun k hk => ⟨coords (rest k hk).1, by
    rw [hT, map_sub, map_zsmul, map_zsmul]
    exact (norm_sub_le_of_le (product (first.1 i₀) (rest k hk).2)
      (product ((rest k hk).1 i₀) first.2)).trans cube⟩) (by rw [image]; exact coords ha)
  rw [image, hT, map_sub, map_zsmul, map_zsmul, pow_right_comm] at le
  have large : H ≤ H ^ 4 ^ #t := le_self_pow₀ one (by positivity)
  rw [pow_succ, pow_mul]
  generalize H ^ 4 ^ #t = G at *
  have : 0 ≤ G := by linarith
  calc ‖f a‖ ≤ ‖b k₀ i₀ • f a‖ := by
        rw [norm_smul, Int.norm_eq_abs]
        exact le_mul_of_one_le_left (norm_nonneg _) (mod_cast Int.one_le_abs ne)
    _ ≤ G ^ 3 + H * H := (norm_le_norm_sub_add _ _).trans (add_le_add le (product (ha i₀) first.2))
    _ ≤ G ^ 3 * 2 := by linarith [pow_le_pow_left₀ (by linarith) large 3, mul_self_nonneg H]
    _ ≤ _ := by rw [pow_succ G 3]; gcongr; linarith

end Integers

open Integers

theorem IsSmall.norm_le {K : Type} [AddCommGroup K] {Λ : ℝ} {s : Set K} (small : IsSmall Λ s)
    (one : 1 ≤ Λ) (σ : K →+ ℂ) {t : Finset K} (ht : ∀ b ∈ t, b ∈ s ∧ ‖σ b‖ ≤ exp Λ) {a : K}
    (ha : a ∈ s) (span : a ∈ Submodule.span ℤ (t : Set K)) : ‖σ a‖ ≤ exp (4 ^ #t * Λ) := by
  obtain ⟨d, μ, -, indep, mem⟩ := small
  choose! c eq bound using mem
  obtain ⟨e, -, sum⟩ := Submodule.mem_span_finset.1 span
  replace eq (b) (hb : b ∈ s) : Fintype.linearCombination ℤ μ (c b) = b := (eq b hb).symm
  have coords : ∑ b ∈ t, e b • c b = c a := indep.fintypeLinearCombination_injective <| by
    rw [eq a ha, ← sum, map_sum]
    exact sum_congr rfl fun b hb => by rw [map_zsmul, eq b (ht b hb).1]
  have := norm_le_of_elimination (σ.comp (Fintype.linearCombination ℤ μ).toAddMonoidHom) e t (b := c)
    (H := exp Λ) (by linarith [add_one_le_exp Λ])
    (fun b hb => ⟨bound b (ht b hb).1, by simpa [eq b (ht b hb).1] using (ht b hb).2⟩)
    (by rw [coords]; exact bound a ha)
  rw [coords, ← exp_nat_mul] at this
  simpa [eq a ha] using this

namespace Rep

variable {R : Rep}

theorem SmallTraces.eventually_norm_le (small : R.SmallTraces) {t : Finset ℚ_[R.ℓ]}
    (ht : ∀ b ∈ t, ∃ p, R.Good p ∧ ↑(R.trace p 1) = b) (σ : ℚ_[R.ℓ] →+ ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, R.Good p → ↑(R.trace p 1) ∈ Submodule.span ℤ (t : Set ℚ_[R.ℓ]) →
      ‖σ (R.trace p 1)‖ ≤ exp ((p : ℝ) ^ ε) := by
  obtain ⟨C, hC, small⟩ := small.exists_isSmall
  choose! q good eq using ht
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have grows := (tendsto_pow_atTop hC.ne').comp (tendsto_log_atTop.comp cast)
  filter_upwards [cast.eventually small, cast.eventually (eventually_log_pow_le (4 ^ #t) C hε),
    grows.eventually_ge_atTop 1, t.eventually_all.2 fun b _ => (cast.eventually_ge_atTop (q b)).and
      ((tendsto_exp_atTop.comp grows).eventually_ge_atTop ‖σ b‖)] with p small le one large hp span
  obtain ⟨s, hs, mem, mem'⟩ := small p 1 hp le_rfl (pow_one _).le
  exact (hs.norm_le one σ (fun b hb => ⟨eq b hb ▸ mem' _ (good b hb) (large b hb).1, (large b hb).2⟩)
    mem span).trans (exp_le_exp.2 le)

theorem exists_integralTraces (bounded : R.BoundedConductor) (small : R.SmallTraces) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (ι : E →+* ℚ_[R.ℓ]), R.IntegralTraces ι := by
  obtain ⟨A, k, fg, few⟩ := exists_card_outside_le bounded small
  obtain ⟨J, hJ, integral⟩ := exists_isIntegral_trace fg R.r
  set kept := {p | R.Good p ∧ ∀ j, 1 ≤ j → j ≤ J → ↑(R.trace p j) ∈ A}
  replace integral (p) (hp : p ∈ kept) : IsIntegral ℤ (R.trace p 1 : ℚ_[R.ℓ]) := by
    have e (j : ℕ) : (PadicInt.Coe.ringHom.mapMatrix (R.ρ (R.frob p)) ^ j).trace = R.trace p j := by
      rw [← map_pow, ← map_pow]
      exact (AddMonoidHom.map_trace PadicInt.Coe.ringHom _).symm
    rw [← e, pow_one]
    exact integral _ fun j a b => e j ▸ hp.2 j a b
  obtain ⟨t, sub, span⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℤ)
    ((fun p => (R.trace p 1 : ℚ_[R.ℓ])) '' kept)).1 <| fg.of_le <| Submodule.span_le.2 <|
      Set.image_subset_iff.2 fun p hp => hp.2 1 le_rfl hJ
  let E := IntermediateField.adjoin ℚ (t : Set ℚ_[R.ℓ])
  have finite : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin fun b hb => by
    obtain ⟨p, hp, rfl⟩ := sub hb
    exact (integral p hp).tower_top
  have : NumberField E := { to_finiteDimensional := finite }
  refine ⟨E, inferInstance, this, algebraMap E _, {p | R.Good p ∧ p ∉ kept},
    ⟨1 / 2, by norm_num, ?_⟩, fun ε hε => ?_⟩
  · filter_upwards [eventually_ge_atTop 1, eventually_log_pow_le (2 * J ^ k) k one_half_pos]
      with X one le
    rw [mul_assoc, ← mul_pow, ← log_pow] at le
    refine le_trans (Nat.cast_le.2 ?_) ((few _ (one_le_pow₀ one)).trans le)
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard fun p ⟨⟨good, notMem⟩, le⟩ => mem_outside.2 ⟨good, ?_⟩
    contrapose! notMem
    exact ⟨good, fun j a b => notMem j a
      ((pow_le_pow_left₀ p.cast_nonneg le j).trans (pow_le_pow_right₀ one b))⟩
  choose τ hτ using fun σ : E →+* ℂ => (Module.Baer.of_divisible ℂ).extension_property_addMonoidHom
    (algebraMap E ℚ_[R.ℓ]).toAddMonoidHom (algebraMap E ℚ_[R.ℓ]).injective σ.toAddMonoidHom
  filter_upwards [eventually_ge_atTop R.first, Filter.eventually_all.2 fun σ => small.eventually_norm_le
    (t := t) (fun b hb => (sub hb).imp fun _ h => ⟨h.1.1, h.2⟩) (τ σ) hε] with p first bound prime notMem
  have hp : p ∈ kept := by_contra fun h => notMem ⟨⟨prime, first⟩, h⟩
  have mem := span.le (Submodule.subset_span ⟨p, hp, rfl⟩)
  let a : E := ⟨R.trace p 1, (Submodule.span_le (p := E.toSubfield.toAddSubgroup.toIntSubmodule)).2
    (IntermediateField.subset_adjoin ℚ _) mem⟩
  refine ⟨⟨a, (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap E ℚ_[R.ℓ]).injective).1 (integral p hp)⟩, rfl,
    (canonicalEmbedding.norm_le_iff _ _).2 fun σ => ?_⟩
  exact (congrArg norm (DFunLike.congr_fun (hτ σ) a)).ge.trans (bound σ hp.1 mem)

end Rep

end FontaineMazurTheory.Traces
