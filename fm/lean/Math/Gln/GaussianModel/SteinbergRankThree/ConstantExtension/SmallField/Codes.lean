import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Codes.Frobenius

namespace SteinbergRankThree.Constants.Small
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Maass Filter MeasureTheory
open GaussianFoundations.Ideles (Place)
open RankTwoForms (finitary)

variable {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z}

omit [Sheaves L] [Places L] in
theorem Codes.exists_finitary {F : Type} [Field F] [NumberField F] {div : Place F → L.Div} {n} (C : RayClassTheory.IdeleCode div n) :
    ∃ T, Neutral T ∧ ∃ C' : RayClassTheory.IdeleCode div n, Continuous C'.A ∧ ∀ d, C'.A d = turn T (C.A d) ∧ finitary (C'.A d) := by
  obtain ⟨ne, level, uniform, bdl, ht, congruent⟩ := C.isTheta
  obtain ⟨d, dense⟩ := TopologicalSpace.exists_dense_seq (Ideles.Class F)
  obtain ⟨T, t, -, p, o⟩ := RankTwoForms.exists_merge (fun k => C.A (d k)) Set.countable_empty (Set.notMem_empty (Classical.arbitrary _))
  have iso : Isometry (turn T : L.Sub Unit → _) := (turnEmb p).isometry
  have c : Continuous fun d => turn T (C.A d) := iso.continuous.comp <| continuous_iff_continuousAt.2 fun z => by
    rw [ContinuousAt, ← map_mul_left_nhds_one z]
    exact Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => (uniform ε e).mono fun _ h => h z
  exact ⟨T, t, ⟨C.D, C.div_eq, C.level, fun d => turn T (C.A d), ⟨ne, fun u m z => by rw [level u m z], by simpa only [iso.dist_eq] using uniform,
    fun z => Bdl.turn t.1 (bdl z), ht.imp fun _ h z => (ht_turn p t (bdl z)).trans_le (h z), by simpa only [distAt_turn p t] using congruent⟩,
    fun u h => C.faithful u fun z => iso.injective (h z)⟩, c,
    fun z => ⟨rfl, _, Set.toFinite (insert _ ∅), dense.induction_on (p := fun z => On _ (turn T (C.A z))) z ((On.closed _ _).preimage c) o⟩⟩

theorem eventually_codes {F : Type} [Field F] [NumberField F] {A : Artin Z F} {div} (𝒜 : Arithmetic N A div)
    (theta : ∀ t, finitary (Θ.A t)) : ∀ᶠ 𝔽 : SmallField N in atTop, ∀ ⦃L' : Lin⦄ [World L'] [Sheaves L'] [Places L'] [Integers.Large L']
      ⦃j : PartialFieldEmb 𝔽.field L'⦄ ⦃D : PrimeDivisors L' (Option (Place F))⦄, KeepsHeights j →
        (∀ᶠ p in cofinite, Carries j ((Module.finrank ℚ F : ℝ) • div p) (D.div (some p))) →
          ∃ (Θ' : Integers.Theta L') (div' : _), (∀ t, Θ'.A t = j (Θ.A t)) ∧ ∀ ⦃Z' : Flow⦄ ⦃N' : Cover Θ' Z'⦄ ⦃f⦄ (e : Extends 𝔽 N' j f),
            (∀ A : Artin Z F, A.IsTrue N div → Arithmetic N' (A.comap f e.onto e.pos) div') ∧
              ∀ W : Weil Z, W.IsEuler N → (W.comap f e.onto e.pos).IsEuler N' := by
  have codes n : ∀ᶠ 𝔽 : SmallField N in atTop, n ≠ 0 → ∃ C : RayClassTheory.IdeleCode div n, ∀ d, 𝔽.field (C.A d) := eventually_imp_distrib_left.2 fun ne => by
    obtain ⟨C, h⟩ := 𝒜.codes ne
    obtain ⟨T, t, C', c, k⟩ := Codes.exists_finitary C
    filter_upwards [SmallField.eventually_forall_mem (TopologicalSpace.isSeparable_range c) (fun d => (k d).1 ▸ N.act.turn_mem t (h d).1) fun d => (k d).2] with 𝔽 m
    exact ⟨C', m⟩
  filter_upwards [eventually_countable_forall.2 codes, Codes.eventually_faithful N,
    SmallField.eventually_forall_mem (TopologicalSpace.isSeparable_range Θ.uniformContinuous.continuous) (fun t => N.le (Θ.mem t)) theta]
    with 𝔽 codes faithful mem L' _ _ _ _ j D keeps carries
  obtain ⟨Θ', theta, primes⟩ := Constants.Codes.exists_theta carries keeps 𝒜.factors mem
  obtain ⟨M, t, le⟩ := 𝒜.fields
  have k := primes ▸ Constants.Codes.carries carries 𝒜.factors
  refine ⟨Θ', Constants.Codes.factor D, theta, fun _ _ _ e => ⟨fun A true => ⟨primes ▸ Constants.Codes.factors D 𝒜.factors, Codes.fields e faithful k t le, fun ne => ?_⟩,
    fun W euler F _ _ i => Codes.isEuler e faithful k (euler F i)⟩⟩
  obtain ⟨C, h⟩ := codes _ ne
  obtain ⟨C', eq⟩ := Constants.Codes.exists_code carries keeps C h
  exact ⟨C', fun d => ⟨eq d ▸ e.mem (h d), fun z c r => by rw [eq, eq, e.act z (h d), true.theta C.isThetaCode (𝔽.le <| h ·) (Artin.mem_comap.1 r)]⟩⟩

end SteinbergRankThree.Constants.Small
