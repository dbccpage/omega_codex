import Gln.PCurvature.GrothendieckKatz.Line.Defs

noncomputable section

open Polynomial
open scoped PowerSeries

namespace GrothendieckKatz

namespace Krull

variable {R ι : Type} [CommRing R] [Fintype ι]

theorem exists_smul_mem_span_flip [IsDomain R] {α : Type} {v : ι → α → R}
    (hv : LinearIndependent R v) (w : ι → R) :
    ∃ Δ : R, Δ ≠ 0 ∧ Δ • w ∈ Submodule.span R (Set.range (flip v)) := by
  let K := FractionRing R
  let f (β : Type) := (Algebra.linearMap R K).compLeft β
  have hf (β : Type) : Function.Injective (f β) := (IsFractionRing.injective R K).comp_left
  have hK : LinearIndependent K (f α ∘ v) :=
    (LinearIndependent.iff_fractionRing R K).1 (hv.map' _ (LinearMap.ker_eq_bot.2 (hf α)))
  have hspan : Submodule.span K (Set.range (f ι ∘ flip v)) = ⊤ :=
    span_flip_eq_top_iff_linearIndependent.2 hK
  obtain ⟨Δ, hΔ⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors R) K _ (f ι w)
    (hspan.ge Submodule.mem_top)
  refine ⟨Δ, nonZeroDivisors.coe_ne_zero Δ, ?_⟩
  rwa [Set.range_comp, Submonoid.smul_def, ← map_smul,
    Submodule.apply_mem_span_image_iff_mem_span (hf ι)] at hΔ

theorem exists_smul_relation_eq_zero [IsDomain R] {v : ι → R⟦X⟧} (hv : LinearIndependent R v)
    (i : ι) : ∃ Δ : R, Δ ≠ 0 ∧ ∀ (I : Ideal R) (c : ι → R ⧸ I),
      ∑ j, c j • PowerSeries.map (Ideal.Quotient.mk I) (v j) = 0 → Δ • c i = 0 := by
  classical
  have hcoeff : LinearIndependent R fun j m => PowerSeries.coeff m (v j) :=
    hv.map' (LinearMap.pi fun m => PowerSeries.coeff (R := R) m)
      (LinearMap.ker_eq_bot.2 fun f g hfg => PowerSeries.ext (congrFun hfg))
  obtain ⟨Δ, hΔ, hmem⟩ := exists_smul_mem_span_flip hcoeff (Pi.single i 1)
  refine ⟨Δ, hΔ, fun I c hc => ?_⟩
  suffices Δ • Pi.single i (1 : R) ∈ LinearMap.ker (Fintype.linearCombination R c) by
    simpa using this
  refine Submodule.span_le.2 (Set.range_subset_iff.2 fun m => ?_) hmem
  simpa [Fintype.linearCombination_apply, flip, Algebra.smul_def, mul_comm]
    using congrArg (PowerSeries.coeff m) hc

theorem not_linearIndependent_of_relations [IsDomain R] [IsNoetherianRing R] {I : Ideal R}
    (hI : I ≠ ⊤) {v : ι → R⟦X⟧} (h : ∀ N : ℕ, ∃ (c : ι → R ⧸ I ^ N) (i : ι), c i = 1 ∧
      ∑ j, c j • PowerSeries.map (Ideal.Quotient.mk (I ^ N)) (v j) = 0) :
    ¬ LinearIndependent R v := by
  intro hv
  choose Δ hΔ hkill using exists_smul_relation_eq_zero hv
  refine Finset.prod_ne_zero_iff.2 (fun i (_ : i ∈ Finset.univ) => hΔ i) ?_
  rw [← Ideal.mem_bot, ← I.iInf_pow_eq_bot_of_isDomain hI, Ideal.mem_iInf]
  intro N
  obtain ⟨c, i, hi, hc⟩ := h N
  refine Ideal.prod_mem _ (Finset.mem_univ i) (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
  simpa [hi, Algebra.smul_def] using hkill i _ c hc

theorem linearIndependent_pow_of_transcendental {S : Type} [CommRing S] [Algebra R S] {y : S}
    (hy : Transcendental R y) : LinearIndependent R fun n : ℕ => y ^ n := by
  simpa [Function.comp_def] using (basisMonomials R).linearIndependent.map' (aeval y).toLinearMap
    (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 hy))

theorem linearIndependent_monomials {y : R⟦X⟧} (hy : Transcendental R[X] y) :
    LinearIndependent R fun n : ℕ × ℕ => PowerSeries.X ^ n.1 * y ^ n.2 := by
  have : IsScalarTower R R[X] R⟦X⟧ :=
    .of_algebraMap_eq fun r => ((coeToPowerSeries.algHom R).commutes r).symm
  simpa [Algebra.smul_def, PowerSeries.algebraMap_apply'] using linearIndependent_smul
    (linearIndependent_pow_of_transcendental (transcendental_X R))
    (linearIndependent_pow_of_transcendental hy)

theorem coe_eq_sum_smul_X_pow {P : R[X]} {δ : ℕ} (hP : P.natDegree ≤ δ) :
    (P : R⟦X⟧) = ∑ a : Fin (δ + 1), P.coeff a • (PowerSeries.X : R⟦X⟧) ^ (a : ℕ) := by
  rw [← eval₂_C_X_eq_coe, eval₂_eq_sum_range' _ (Nat.lt_add_one_of_le hP), Finset.sum_range]
  simp only [PowerSeries.smul_eq_C_mul]

end Krull

theorem isAlgebraic_of_bounded_relations {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (𝔪 : Ideal R) [𝔪.IsMaximal] {y : R⟦X⟧} (d δ : ℕ)
    (h : ∀ N : ℕ, ∃ P : ℕ → (R ⧸ 𝔪 ^ N)[X], (P 0).Monic ∧ (∀ j ≤ d, (P j).natDegree ≤ δ) ∧
      ∑ j ∈ Finset.range (d + 1),
        (P j : (R ⧸ 𝔪 ^ N)⟦X⟧) * PowerSeries.map (Ideal.Quotient.mk _) y ^ (d - j) = 0) :
    IsAlgebraic R[X] y := by
  by_contra hy
  have hrev : Function.Injective fun j : Fin (d + 1) => d - (j : ℕ) :=
    fun i j (hij : d - (i : ℕ) = d - j) => by omega
  refine Krull.not_linearIndependent_of_relations (Ideal.IsMaximal.ne_top ‹_›) (fun N => ?_)
    ((Krull.linearIndependent_monomials hy).comp _ ((Fin.val_injective (n := δ + 1)).prodMap hrev))
  obtain ⟨P, hmonic, hdeg, hP⟩ := h N
  refine ⟨fun n => (P n.2).coeff n.1,
    (⟨(P 0).natDegree, Nat.lt_add_one_of_le (hdeg 0 d.zero_le)⟩, 0), hmonic, ?_⟩
  rw [← hP, Fintype.sum_prod_type_right, Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Krull.coe_eq_sum_smul_X_pow (hdeg j j.is_le), Finset.sum_mul]

end GrothendieckKatz
