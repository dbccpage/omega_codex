import Gln.GaussianModel.Foundations.Statement.Representations
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Weights.Statement

noncomputable section
namespace SteinbergRankThree.Full
open NumberField IsDedekindDomain Filter Topology GaussianFoundations.SlidingFunctions Weights.Statement

variable (K : Type) [Field K] [NumberField K]

structure Copy where
  k : IntermediateField ℚ Qbar
  [numberField : NumberField k]
  finrank_eq : Module.finrank ℚ k = Module.finrank ℚ K
  place : Place K ≃ Place k
  normOf_eq (v) : normOf (place v) = ResidueFieldSize v
  galois : k.fixingSubgroup →ₜ* NumberFieldGaloisGroup K
  frobenius {v σ} : IsFrobAt (place v) σ → IsFrobeniusAt v (galois σ)
  inertia {v σ} : InInertiaAt (place v) σ → IsInertiaAt v (galois σ)

attribute [instance] Copy.numberField

theorem nonempty_copy : Nonempty (Copy K) := by
  let Ω := AlgebraicClosure K
  have E : Ω ≃+* Qbar :=
    have : IsAlgClosure ℚ Qbar := AlgebraicClosure.instIsAlgClosure ℚ
    have : IsAlgClosure ℚ Ω := ⟨inferInstance, .trans ℚ K Ω⟩
    (IsAlgClosure.equiv ℚ Ω Qbar).toRingEquiv
  obtain ⟨k, e, val⟩ : ∃ (k : IntermediateField ℚ Qbar) (e : K ≃+* k), ∀ x, e x = E (algebraMap K Ω x) :=
    let i := (E.toRingHom.comp (algebraMap K Ω)).toRatAlgHom
    ⟨i.fieldRange, (AlgEquiv.ofInjectiveField i).toRingEquiv, fun _ => rfl⟩
  have : NumberField k := .of_ringEquiv K _ e
  let r : k.fixingSubgroup →* NumberFieldGaloisGroup K := .mk' (fun σ => .ofRingEquiv (f := E.trans (σ.1.toRingEquiv.trans E.symm)) fun x =>
    E.symm_apply_eq.2 (by change σ.1 (E _) = _; rw [← val]; exact σ.2 (e x))) fun σ τ => AlgEquiv.ext fun _ =>
      congrArg (E.symm <| σ.1 ·) (E.apply_symm_apply _).symm
  have app σ x : E (r σ x) = σ.1 (E x) := E.apply_symm_apply _
  let o := RingOfIntegers.mapRingEquiv e
  let O := RingOfIntegers.mapRingEquiv E
  let t := HeightOneSpectrum.equivOfRingEquiv o
  have norm v : normOf (t v) = ResidueFieldSize v :=
    (Nat.card_congr (Ideal.quotientEquiv v.asIdeal (t v).asIdeal o (Ideal.map_comap_of_equiv _).symm).toEquiv).symm
  have smul (σ : k.fixingSubgroup) x : O (r σ • x) = σ.1 • O x := RingOfIntegers.ext (app σ x)
  have lies {v} {𝔓 : Ideal (𝓞 Qbar)} (h : 𝔓.LiesOver (t v).asIdeal) : (𝔓.comap O).LiesOver v.asIdeal := ⟨Ideal.ext fun x => by
    have : O (algebraMap _ _ x) = algebraMap _ _ (o x) := RingOfIntegers.ext (val x).symm
    rw [Ideal.mem_comap, Ideal.mem_comap, this, ← Ideal.mem_comap, ← Ideal.under_def, ← h.over]
    exact iff_of_eq (congrArg (· ∈ v.asIdeal) (o.symm_apply_apply x).symm)⟩
  suffices c : ContinuousAt r 1 from ⟨k, e.toAddEquiv.toLinearEquiv (map_rat_smul e) |>.finrank_eq.symm, t, norm, ⟨r, continuous_of_continuousAt_one r c⟩,
    fun ⟨𝔓, _, l, h⟩ => ⟨_, inferInstance, lies l, fun x => show O (r _ • x - _) ∈ 𝔓 by simpa [smul, norm] using h (O x)⟩,
    fun ⟨𝔓, _, l, h⟩ => ⟨_, inferInstance, lies l, fun x => show O (r _ • x - _) ∈ 𝔓 by simpa [smul] using h (O x)⟩⟩
  rw [ContinuousAt, map_one]
  intro U m
  obtain ⟨F, _, sub⟩ := (krullTopology_mem_nhds_one_iff K Ω U).1 m
  let b := Module.finBasis K F
  have : ∀ᶠ σ : k.fixingSubgroup in 𝓝 1, ∀ i, σ.1 (E (b i)) = E (b i) := eventually_all.2 fun i =>
    have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
    ((stabilizer_isOpen_of_isIntegral (K := ℚ) (E (b i))).preimage continuous_subtype_val).mem_nhds rfl
  refine mem_map.2 (this.mono fun σ h => ?_)
  have : (r σ).toLinearMap ∘ₗ F.val.toLinearMap = F.val.toLinearMap := b.ext fun i => E.injective ((app ..).trans (h i))
  exact sub fun x => congr($this x)

end SteinbergRankThree.Full
