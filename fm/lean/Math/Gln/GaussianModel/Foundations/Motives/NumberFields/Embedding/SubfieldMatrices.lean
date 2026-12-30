import Gln.GaussianModel.Foundations.ChargedBits.LargeMatrices

noncomputable section
namespace GaussianFoundations.Motives.Fields.NumberFieldEmbedding
open NumberField IsDedekindDomain Module
open Finsupp hiding some
variable {K E F : Type} [Field K] [Field E] [Field F] (f : K →+* E)

def under (w : HeightOneSpectrum (𝓞 E)) : HeightOneSpectrum (𝓞 K) := letI := f.toAlgebra; w.under (𝓞 K)

theorem under_comp (g : E →+* F) : under (g.comp f) = under f ∘ under g := rfl

theorem under_surjective : (under f).Surjective := fun v => by
  let _ := f.toAlgebra
  obtain ⟨P, p, h⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 E)))
  exact ⟨⟨P, p, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩, HeightOneSpectrum.ext h.1.symm⟩

variable [NumberField K] [NumberField E]

def weight : Spot K → ℕ
  | some p => p.asIdeal.ramificationIdx ℤ * p.asIdeal.inertiaDeg ℤ
  | none => finrank ℚ K

theorem weight_pos : ∀ u : Spot K, 0 < weight u
  | some p => mul_pos (p.asIdeal.ramificationIdx_pos ℤ) (p.asIdeal.inertiaDeg_pos ℤ)
  | none => finrank_pos

theorem weight_le (p) : weight (K := K) (some p) ≤ finrank ℚ K := by
  have := (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 K) (p.asIdeal.under ℤ)).fintype
  rw [← RingOfIntegers.rank, ← Ideal.sum_ramification_inertia_eq_finrank (p.asIdeal.under ℤ)]
  exact Finset.single_le_sum_of_canonicallyOrdered (f := fun q : (p.asIdeal.under ℤ).primesOver (𝓞 K) => q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ)
    (Finset.mem_univ ⟨p.asIdeal, p.isPrime, ⟨rfl⟩⟩)

theorem weight_tower [Algebra K E] (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 E)) [w.asIdeal.LiesOver v.asIdeal] :
    weight (some w) = weight (some v) * (w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K)) := by
  rw [weight, weight, Ideal.ramificationIdx_tower v.asIdeal w.asIdeal, Ideal.inertiaDeg_tower (R := ℤ) v.asIdeal w.asIdeal]; ring

theorem abs_map_le (v : Spot E) {x : K} {c : ℝ} (h : Spot.abs (v.map (under f)) x ≤ Real.exp c) :
    v.abs (f x) ≤ Real.exp (weight v / weight (v.map (under f)) * c) := by
  let _ := f.toAlgebra
  obtain ⟨k, e, l⟩ : ∃ k, weight v = weight (v.map (under f)) * k ∧ v.abs (f x) ≤ Spot.abs (v.map (under f)) x ^ k := by
    obtain _ | w := v
    · refine ⟨finrank K E, (finrank_mul_finrank ℚ K E).symm, ?_⟩
      simp only [Option.map, Spot.abs, ← pow_mul, finrank_mul_finrank]
      exact pow_le_pow_left₀ (house_nonneg _) ((canonicalEmbedding.norm_le_iff ..).2 fun σ => norm_embedding_le_house x (σ.comp f)) _
    have : w.asIdeal.LiesOver (under f w).asIdeal := ⟨rfl⟩
    refine ⟨_, weight_tower (under f w) w, ?_⟩
    have := (FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap (under f w) w x).le
    simpa only [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding] using! this
  rw [e, Nat.cast_mul, mul_div_cancel_left₀ _ (mod_cast (weight_pos _).ne'), Real.exp_nat_mul]
  exact l.trans (pow_le_pow_left₀ (Spot.abs_nonneg ..) h k)

theorem exists_fibre (u : Spot K) : ∃ s : Finset (Spot E), (∀ v, v ∈ s ↔ v.map (under f) = u) ∧ finrank ℚ K * ∑ v ∈ s, weight v = finrank ℚ E * weight u := by
  obtain _ | v := u
  · exact ⟨{none}, by simp, by simp [weight, mul_comm]⟩
  let _ := f.toAlgebra
  let i (q : v.asIdeal.primesOver (𝓞 E)) : HeightOneSpectrum (𝓞 E) := ⟨q, q.2.1, Ideal.ne_bot_of_mem_primesOver v.ne_bot q.2⟩
  have e q := have : (i q).asIdeal.LiesOver v.asIdeal := q.2.2; weight_tower v (i q)
  classical
  refine ⟨Finset.univ.image fun q => some (i q), ?_, ?_⟩
  · rintro (_ | w) <;> simp
    exact ⟨fun ⟨_, h, e⟩ => e ▸ HeightOneSpectrum.ext h.2.1.symm, fun h => ⟨w.asIdeal, ⟨w.isPrime, ⟨congr($(h.symm).1)⟩⟩, rfl⟩⟩
  rw [Finset.sum_image (by simp [Set.InjOn, i]), ← RingOfIntegers.rank, ← RingOfIntegers.rank,
    ← finrank_mul_finrank' (S := 𝓞 K) (𝓞 E), ← Ideal.sum_ramification_inertia_eq_finrank v.asIdeal]
  simp only [e, ← Finset.mul_sum]; simp only [i]; ring

theorem exists_restrict {L : Lin} [World L] (𝓜 : LargeMatrices E L) {s : Spot K → Finset (Spot E)} (hs : ∀ u v, v ∈ s u ↔ v.map (under f) = u) :
    ∃ φ : Large K →+* Large E, (∀ a n, (φ a).1 n = (a.1 n).map f) ∧ ∀ {a D}, SizeLe a.1 D → deg (Sum.elim (fun _ => 0) fun _ =>
      linearCombination ℝ (fun u => (weight u : ℝ)⁻¹ • ∑ v ∈ s u, (weight v : ℝ) • 𝓜.div v) D) (𝓜.graph (φ a)) = 0 := by
  classical
  let P := linearCombination ℝ fun u => (weight u : ℝ)⁻¹ • ∑ v ∈ s u, single v (weight v : ℝ)
  have e D v : P D v = weight v / weight (v.map (under f)) * D (v.map (under f)) := by
    induction D using Finsupp.induction_linear with
    | zero => simp
    | add _ _ a b => simp [a, b, mul_add]
    | single u c => by_cases h : v.map (under f) = u <;> simp [P, single_apply, hs, eq_comm (a := u), h]; ring
  refine ⟨(RingHom.pi fun n => f.mapMatrix.comp (Pi.evalRingHom _ n)).restrict (Large K) (Large E) fun a ⟨D, h⟩ =>
    ⟨P D, fun v n i j => by rw [e, mul_assoc]; exact abs_map_le f v (h ..)⟩, fun _ _ => rfl, fun {a D} h => ?_⟩
  refine Eq.trans (by simp [P, apply_linearCombination, Function.comp_def]; rfl) (𝓜.deg_graph (D := P D) (a := ⟨fun n => (a.1 n).map f, ?_⟩) fun v c l => ?_)
  have p : (0 : ℝ) < weight v / weight (v.map (under f)) := div_pos (mod_cast weight_pos _) (mod_cast weight_pos _)
  exact (h _ _ ((lt_div_iff₀' p).2 (e D v ▸ l))).mono fun n h i j => (abs_map_le f v (h i j)).trans_eq (by rw [← mul_assoc, mul_div_cancel₀ _ p.ne'])

end GaussianFoundations.Motives.Fields.NumberFieldEmbedding
