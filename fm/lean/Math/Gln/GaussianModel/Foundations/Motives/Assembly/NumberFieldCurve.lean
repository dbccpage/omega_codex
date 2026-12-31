import Gln.GaussianModel.Foundations.Motives.Assembly.EulerLFunctions
import Gln.GaussianModel.Foundations.Motives.Reductions.Tower

namespace GaussianFoundations.Motives
open Filter MeasureTheory Integers Set NumberField
open Rules (IsOpenProfile comass)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Z : Flow} {F : Frobenii Θ.primes} {M : Cover Θ Z}

theorem Join.isOpenProfile_constIndicatorProfile_of_pos {h a b : ℝ} {U : Set Z} (p : 0 < h) (o : IsOpen U) (s : U ⊆ Z.pos ⁻¹' Icc a b) : IsOpenProfile (constIndicatorProfile h U) where
  nonneg := indicator_nonneg fun _ _ => p.le
  lsc := o.lowerSemicontinuous_indicator p.le
  bdd := ⟨h, forall_mem_range.2 (indicator_le_self' fun _ _ => p.le)⟩
  compact := .intro (Z.isCompact_preimage_pos isCompact_Icc) fun _ n => indicator_of_notMem (fun m => n (s m)) _

theorem HasTower.numberFields (H : HasTower F M) : ∃ C : ℝ, ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E],
    ∃ (Z : Flow) (N : Cover Θ Z) (c : FullCurve Θ.primes Z) (e : Z.ker ≃* (E ≃ₐ[ℚ] E)), Z.Lie ∧ c.BelongsTo N ∧
      (∀ p : Nat.Primes, ¬(p.1 : ℤ) ∣ discr E → p ∈ c.good ∧ ∀ᵐ v ∂placesOver Θ.primes p,
        ∃ 𝔭 : Ideal (𝓞 E), 𝔭.IsPrime ∧ (p.1 : 𝓞 E) ∈ 𝔭 ∧ ∀ x : 𝓞 E, e (c.colour (p, v)) • x - x ^ p.1 ∈ 𝔭) ∧
      ∀ (g : Z.ker) (ξ : ℝ), ∀ h > 0, ∀ ι ∈ Ioc (0 : ℝ) (1 / 2),
        let ψ := constIndicatorProfile h {z | Z.pos z ∈ Ioo ξ (ξ + ι) ∧ Z.phase z = g}
        c.energy ψ ≤ .ofReal (C * h * comass ψ * (genus E + Real.log ι⁻¹)) := by
  obtain ⟨T, H⟩ := H
  refine T.energy_strip.imp fun C hC E _ _ _ => ?_
  obtain ⟨K, ⟨i⟩⟩ : ∃ K : IntermediateField ℚ Qbar, Nonempty (E ≃ₐ[ℚ] K) := ⟨_, ⟨(IsAlgClosed.lift : E →ₐ[ℚ] Qbar).equivFieldRange⟩⟩
  have : NumberField K := .of_ringEquiv _ _ i.toRingEquiv
  have : IsGalois ℚ K := .of_algEquiv i
  have disc := discr_eq_discr_of_algEquiv E i
  obtain ⟨Y, q, c, lie, (e : ∀ z, c (q z) = GalQ.res K (T.galois z)), inj, real, good⟩ :=
    T.exists_finite_curve ⟨GalQ.res K, InfiniteGalois.restrictNormalHom_continuous K⟩
  obtain ⟨N, b, -⟩ := H Y q lie
  have phase z : c (Y.phase z) = c z := by rw [Y.phase_apply, map_mul, ← real, e, T.galois_real, map_one, one_mul]
  let j : Y.ker ≃* Gal(K/ℚ) := .ofBijective (c.toMonoidHom.comp Y.ker.subtype) ⟨fun x y h => Subtype.ext (inj x y (x.2.trans y.2.symm) h),
    (GalQ.res_surjective K).forall.2 fun σ => let ⟨z, a, b⟩ := T.exists_galois_eq σ 0; ⟨⟨q z, (q.pos_hom z).trans a⟩, b ▸ e z⟩⟩
  refine ⟨Y, N, T.curve q lie, j.trans i.symm.autCongr, lie, b, fun p n => ?_, fun g ξ h pos ι m => ?_⟩
  · have u := (inertia_le_iff_not_dvd K p.2).2 (disc ▸ n)
    refine ⟨good p (T.pos_inertia p) fun σ m => (GalQ.res_eq_one K).2 (u m), ?_⟩
    filter_upwards [F.isFrobenius p, T.galois_frob p] with v (f : IsFrobMod p _) g
    obtain ⟨P, _, m, h⟩ := f.res K u
    have : j ((T.curve q lie).colour (p, v)) = GalQ.res K (F (p, v)) := (phase _).trans (by rw [T.frob_curve, e, g])
    refine ⟨P.comap (RingOfIntegers.mapRingEquiv i.toRingEquiv), inferInstance, by simpa using m, fun x => ?_⟩
    rw [Ideal.mem_comap, map_sub, map_pow, MulEquiv.trans_apply, this]
    convert h (RingOfIntegers.mapRingEquiv i.toRingEquiv x) using 2
    exact RingOfIntegers.ext (i.apply_symm_apply _)
  intro ψ
  obtain ⟨σ, s⟩ := GalQ.res_surjective K (c g)
  have k z : Y.phase z = g ↔ c z = c g := ⟨fun h => by rw [← h, phase], fun h => inj _ _ ((Y.pos_phase z).trans g.2.symm) ((phase z).trans h)⟩
  have o : IsOpenProfile ψ := Join.isOpenProfile_constIndicatorProfile_of_pos pos (by
    simp only [k]; exact (isOpen_Ioo.preimage Y.continuous_pos).and ((isOpen_discrete {c g}).preimage c.continuous)) fun _ h => Ioo_subset_Icc_self h.1
  have x : ψ ∘ q = constIndicatorProfile h {z | Z.pos z ∈ Ioo ξ (ξ + ι) ∧ σ⁻¹ * T.galois z ∈ K.fixingSubgroup} := by
    classical
    ext z; simp only [ψ, constIndicatorProfile, Function.comp, indicator, mem_ofPred, k, q.pos_hom, e, ← GalQ.res_eq_one, map_mul, map_inv, s, inv_mul_eq_one, eq_comm (a := c g)]
  rw [T.energy_curve q lie o, ← q.comass_comp o.lsc.measurable, x, show genus E = genus K by simp only [genus, rootDiscr_def, disc, i.toLinearEquiv.finrank_eq]]
  exact hC K σ ξ h pos ι m

end GaussianFoundations.Motives
