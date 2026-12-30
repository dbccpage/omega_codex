import Gln.Reciprocity.AllWeights.AutomorphicForms.AdmissibleFields.ProjectionFormula

set_option maxHeartbeats 400000

noncomputable section

open NumberField IsDedekindDomain Filter

namespace ReciprocityAllWeights.AdmissibleFields₃

variable {F K E : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Field E] [NumberField E] [Algebra F K]

theorem exists_over (v : Place F) : ∃ w : Place K, w.under (𝓞 F) = v := by
  have pos : 0 < Module.finrank F K := Module.finrank_pos
  rw [← sum_over K v] at pos
  obtain ⟨w, mem, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero pos.ne'
  exact ⟨w, (finite_over K v).mem_toFinset.1 mem⟩

theorem eq_one_of_finrank_eq_one (rank : Module.finrank F K = 1) (w : Place K) :
    w.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ w.asIdeal.inertiaDeg (𝓞 F) = 1 :=
  (exhaust (v := w.under (𝓞 F)) {w} (fun _ => 1) (fun u mem => by rw [Finset.mem_singleton.1 mem]) (fun u _ => inertiaDeg_pos u)
    (by rw [Finset.sum_singleton, rank]) w rfl).2

section
variable [Algebra K E] [Algebra F E] [IsScalarTower F K E]

theorem under_under (w : Place E) : (w.under (𝓞 K)).under (𝓞 F) = w.under (𝓞 F) :=
  HeightOneSpectrum.ext <| by
    change (w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 E))).comap (algebraMap (𝓞 F) (𝓞 K)) = w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E))
    rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]

theorem inertiaDeg_tower (w : Place E) :
    w.asIdeal.inertiaDeg (𝓞 F) = (w.under (𝓞 K)).asIdeal.inertiaDeg (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 K) :=
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  Ideal.inertiaDeg_tower ..

theorem ramificationIdx_tower (w : Place E) :
    w.asIdeal.ramificationIdx (𝓞 F) = (w.under (𝓞 K)).asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.ramificationIdx (𝓞 K) :=
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  Ideal.ramificationIdx_tower ..

end

theorem exists_tower {𝒜 : ∀ (K : Type) [Field K] [NumberField K], Prop}
    (quadratic : ∀ {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E], 𝒜 K → Module.finrank K E = 2 → 𝒜 E)
    (hF : 𝒜 F) (T : Finset (Place F)) (v : Place F) (k : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra F K), 𝒜 K ∧ ∀ w : Place K, w.under (𝓞 F) ∈ T →
      w.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ (w.under (𝓞 F) = v → w.asIdeal.inertiaDeg (𝓞 F) = 1) ∧
        (w.under (𝓞 F) ≠ v → w.asIdeal.inertiaDeg (𝓞 F) = 2 ^ k) := by
  classical
  induction k with
  | zero =>
    refine ⟨F, inferInstance, inferInstance, inferInstance, hF, fun w _ => ?_⟩
    have one := eq_one_of_finrank_eq_one (F := F) (K := F) (Module.finrank_self F) w
    exact ⟨one.1, fun _ => one.2, fun _ => one.2⟩
  | succ k ih =>
    obtain ⟨K, _, _, _, hK, low⟩ := ih
    obtain ⟨E, _, _, _, rank, high⟩ :=
      exists_field K 2 le_rfl (T.biUnion fun t => (finite_over K t).toFinset) fun u => u.under (𝓞 F) = v
    obtain ⟨_, _⟩ : ∃ _ : Algebra F E, IsScalarTower F K E :=
      let _ : Algebra F E := ((algebraMap K E).comp (algebraMap F K)).toAlgebra
      ⟨_, .of_algebraMap_eq' rfl⟩
    refine ⟨E, inferInstance, inferInstance, inferInstance, quadratic hK rank, fun w mem => ?_⟩
    rw [← under_under (K := K) w] at mem ⊢
    obtain ⟨e₁, split₁, inert₁⟩ := low _ mem
    obtain ⟨e₂, inert₂, split₂⟩ := high (w.under (𝓞 K)) (Finset.mem_biUnion.2 ⟨_, mem, (finite_over K _).mem_toFinset.2 rfl⟩)
    rw [ramificationIdx_tower (K := K) w, inertiaDeg_tower (K := K) w]
    refine ⟨by rw [e₁, e₂ w rfl], fun e => ?_, fun ne => by rw [inert₁ ne, inert₂ ne w rfl, pow_succ]⟩
    obtain ⟨w₁, w₂, -, both, one, two⟩ := split₂ e
    rw [split₁ e, one_mul]
    rcases (both w).1 rfl with eq | eq
    · rw [eq, one]
    · rw [eq, two]

end ReciprocityAllWeights.AdmissibleFields₃

namespace ReciprocityAllWeights.Setting.Within

variable {S : Setting} {𝒜 : ∀ (K : Type) [Field K] [NumberField K], Prop} (L : S.Within 𝒜) {F : Type} [Field F] [NumberField F] {Y Z : System F}
include L

theorem eq_of_induced_baseChange_eq (hF : 𝒜 F) {v : Place F} (unramified : S.char v ∉ ramifiedPrimes F) (hY : 0 ∉ Y v) (hZ : 0 ∉ Z v)
    (h : ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], 𝒜 K → S.char v ∉ ramifiedPrimes K →
      induced (baseChange K Y) (v.under (𝓞 ℚ)) = induced (baseChange K Z) (v.under (𝓞 ℚ))) : Y v = Z v := by
  classical
  refine multiset_eq_of_pos hY hZ fun n pos => ?_
  have fpos := residueDegree_pos v
  obtain ⟨K, _, _, _, hK, type⟩ := AdmissibleFields₃.exists_tower L.quadratic hF (S.above F (S.char v)) v (residueDegree v * n)
  have below (w : Place K) (e : S.char w = S.char v) := type w ((L.field F).mem_above.2 ((L.char_under w).trans e))
  have each (X : System F) (w : Place K) (mem : w ∈ S.above K (S.char v)) :
      (residueDegree w : ℂ) * powerSum (residueDegree w) (baseChange K X w) (residueDegree v * n) =
        if w.under (𝓞 F) = v then (residueDegree v : ℂ) * ((X v).map (· ^ n)).sum else 0 := by
    obtain ⟨-, split, inert⟩ := below w ((L.field K).mem_above.1 mem)
    split_ifs with under
    · have one := split under
      rw [residueDegree_tower (F := F) w, under, one, mul_one, powerSum, if_pos (dvd_mul_right ..), Nat.mul_div_cancel_left _ fpos]
      simp [baseChange, under, one]
    · have big : residueDegree v * n < w.asIdeal.inertiaDeg (𝓞 F) := by
        rw [inert under]
        exact Nat.lt_two_pow_self
      rw [powerSum, if_neg, mul_zero]
      refine fun dvd => (Nat.le_of_dvd (Nat.mul_pos fpos pos) dvd).not_gt (big.trans_le ?_)
      rw [residueDegree_tower (F := F) w]
      exact Nat.le_mul_of_pos_left _ (residueDegree_pos _)
  have value (X : System F) : ((induced (baseChange K X) (v.under (𝓞 ℚ))).map (· ^ (residueDegree v * n))).sum =
      (((S.above K (S.char v)).filter fun w => w.under (𝓞 F) = v).card : ℂ) * ((residueDegree v : ℂ) * ((X v).map (· ^ n)).sum) := by
    rw [(L.field K).sum_induced, L.char_under, Finset.sum_congr rfl (each X), ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have count : ((S.above K (S.char v)).filter fun w => w.under (𝓞 F) = v).card ≠ 0 := by
    obtain ⟨w, under⟩ := AdmissibleFields₃.exists_over (K := K) v
    exact Finset.card_ne_zero_of_mem (Finset.mem_filter.2 ⟨(L.field K).mem_above.2 (by rw [← under, L.char_under]), under⟩)
  have := (value Y).symm.trans
    ((congrArg _ (congrArg _ (h K hK (L.notMem_ramifiedPrimes unramified fun w e => (below w e).1)))).trans (value Z))
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 fpos.ne') (mul_left_cancel₀ (Nat.cast_ne_zero.2 count) this)

end ReciprocityAllWeights.Setting.Within
