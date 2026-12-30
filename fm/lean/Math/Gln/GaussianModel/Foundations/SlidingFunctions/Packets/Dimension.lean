import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.Positions
import Gln.GaussianModel.Foundations.SlidingFunctions.FunctionSpace.Linear

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Packets
open GaussianFoundations.Motives Systems Filter MeasureTheory Module Set
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {ℓ : ℕ} [Fact ℓ.Prime]
  {k : IntermediateField ℚ Qbar} [NumberField k] {S : System k ℓ} {ι : ℚ_[ℓ] →+* ℂ} {R : Digits L ℓ} (c : Lead R) {M : Coefs ℓ}

theorem slides_iff [Space T c M] (t : M.t = 0) {φ : Z → ℝ} (m : Measurable φ) (b : IsLocallyBounded φ) :
    T.Slides c (fun ζ => M.form 0 (T.galois ζ)) φ ↔ ∃ ψ : C(Z, ℝ), T.Slide c M (fun _ => ψ) ∧ φ =ᵐ[volume] ψ := by
  rw [← T.slide_iff_slides (φ := fun _ => φ) t]
  refine ⟨fun h => ?_, fun ⟨ψ, h, e⟩ => Space.congr h fun _ => ⟨m, b, e.symm⟩⟩
  obtain ⟨ψ, e⟩ := Space.exists_continuous h
  exact ⟨ψ 0, Space.congr h fun _ => ⟨(ψ 0).2.measurable, Means.locallyBounded (ψ 0).2, e 0⟩, e 0⟩

theorem slides_iff_complex [Space T c M] (t : M.t = 0) {φ : Z → ℂ} (m : Measurable φ) (b : IsLocallyBounded φ) :
    T.Slides c (fun ζ => M.form 0 (T.galois ζ)) (fun ζ => (φ ζ).re) ∧ T.Slides c (fun ζ => M.form 0 (T.galois ζ)) (fun ζ => (φ ζ).im) ↔
      ∃ ψ ∈ (slides T c M).map (.proj 0), φ =ᵐ[volume] ψ := by
  rw [slides_iff T c t (by fun_prop) fun B => (b B).imp fun _ h z l => (Complex.abs_re_le_norm _).trans (h z l),
    slides_iff T c t (by fun_prop) fun B => (b B).imp fun _ h z l => (Complex.abs_im_le_norm _).trans (h z l)]
  refine ⟨fun ⟨⟨x, a, e⟩, y, b, f⟩ => ⟨_, ⟨_, add_mem (mem_slides a) (Submodule.smul_mem _ Complex.I (mem_slides b)), rfl⟩,
    (e.and f).mono fun _ h => by simpa [Complex.ext_iff] using h⟩, ?_⟩
  rintro ⟨_, ⟨Φ, h, rfl⟩, e⟩
  have part (r : ℂ →L[ℝ] ℝ) : ∃ ψ : C(Z, ℝ), T.Slide c M (fun _ => ψ) ∧ r ∘ φ =ᵐ[volume] ψ :=
    ⟨⟨_, r.continuous.comp (h.1 0)⟩, (T.slide_iff_slides t).2 ((T.slide_iff_slides t).1 (h.2 r.toLinearMap)), e.fun_comp r⟩
  exact ⟨part Complex.reCLM, part Complex.imCLM⟩

variable [Calculus] [IntegerFacts] [Relations] [Weights] [Earlier T]

theorem slides_eq [Space T c M] (of : M.IsModuleOfSystem S) (t : M.t = 0) {w : Motive S ι → ℤ} {ψ : Motive S ι → Z → ℂ} (wt : ∀ U, OfWeight U.char (w U))
    (h : ∀ U, IsPartner T k.fixingSubgroup (w U) U.char (ψ U)) :
    M.s ≤ finrank ℂ (slides T c M) ∧ (slides T c M).map (.proj 0) = ⨆ U, translates ⊤ fun z => size (w U) z * ψ U z := by
  classical
  have := Earlier.means (T := T) c (IntegerFacts.integral of t)
  obtain ⟨_, le⟩ := finrank_slides T c M
  let Φ (U z) := size (w U) z * ψ U z
  have irr (U) : IsIrr (pre T k.fixingSubgroup) (Φ U) := (h U).unitary.isIrr.twist ⟨⟨fun z => size (w U) z, by simp [size]⟩, by simp [size_mul]⟩
  have agree (U) : Matches T 0 U.char (Φ U) := Eventually.mono (h U).agrees fun z e j => by simp only [e]; simp [Φ, size]
  have sub : ⨆ U, translates ⊤ (Φ U) ≤ (slides T c M).map (.proj 0) := iSup_le fun U => translates_le.2 fun z _ => by
    obtain ⟨P, has⟩ := exists_hasPacket T U.isMotive (wt U)
    have := slides_of_tendsToZeroInMeanSquare T c U.char_mem (wt U) ((S.relations ι).spans of t _ U.char_mem) rfl has.periodic has.fades
    rw [has.agrees.unique (h U).agrees has.periodic (h U).periodic] at this
    exact ⟨_, slides_translate (mem_slidingSubmodule.1 this) z, by simp [Φ]⟩
  choose U eq using fun u : parts k.fixingSubgroup (S.char ι) => Links.mem_pieces.1 (mem_parts.1 u.2)
  have := Submodule.finiteDimensional_of_le sub
  have big : M.s ≤ finrank ℂ ↥(⨆ U, translates ⊤ (Φ U)) := by
    refine le_of_eq_of_le ((finrank_finset (X := Finset.univ.image fun u => Φ (U u)) (Finset.forall_mem_image.2 fun _ _ => irr _)).trans ?_).symm
      (Submodule.finrank_mono (translates_le.2 fun g m => ?_))
    · rw [Links.s_eq of ι, index_pre, ← Finset.sum_coe_sort (parts ..), Finset.sum_image fun u _ v _ e => Subtype.ext <| by
        simpa only [eq] using (agree (U u)).inj (by rw [show Φ (U u) = _ from e]; exact agree (U v)) (U u).isMotive.mem_adic (U v).isMotive.mem_adic]
      simp only [← (agree _).dim_eq, eq]
    exact sum_mem (S := (⨆ U, translates ⊤ (Φ U)).comap (.funLeft ℂ ℂ (· * g)))
      (Finset.forall_mem_image.2 fun u _ => Submodule.mem_iSup_of_mem (U u) (translate_mem _ m))
  have := Submodule.finrank_map_le (.proj 0) (slides T c M)
  exact ⟨(big.trans (Submodule.finrank_mono sub)).trans this, (Submodule.eq_of_le_of_finrank_le sub ((this.trans le).trans big)).symm⟩

theorem theorem2 (of : M.IsModuleOfSystem S) (t : M.t = 0) (top : k.fixingSubgroup = ⊤) : T.SlidingFunctionCoherence S c fun ζ => M.form 0 (T.galois ζ) := by
  have := Earlier.space (T := T) c (IntegerFacts.integral of t)
  refine ⟨Earlier.coherence c (IntegerFacts.integral of t), ?_, fun ι w π Φ h eq φ m b => ?_⟩
  · obtain ⟨ι⟩ : Nonempty (ℚ_[ℓ] →+* ℂ) := inferInstance
    choose w _ wt using fun U : Motive S ι => PureMotives.exists_weight U.isMotive
    choose ψ h using fun U : Motive S ι => exists_isPartner T U.isMotive (wt U)
    obtain ⟨𝒮, _, le, mem⟩ := Space.finrank_le (T := T) (c := c) (M := M)
    have : Unique M.TypeIndex := ⟨⟨0⟩, fun i => Fin.ext (by have := i.2; simp; omega)⟩
    let e := LinearEquiv.funUnique M.TypeIndex ℝ C(Z, ℝ)
    refine ⟨𝒮.map e.toLinearMap, inferInstance, ?_, fun φ m b => (slides_iff T c t m b).trans
      (exists_congr fun ψ => and_congr_left' ((Submodule.mem_map_equiv 𝒮 (e := e)).trans (mem _)).symm)⟩
    rw [e.finrank_map_eq, le.antisymm ((slides_eq T c of t wt h).1.trans (finrank_slides_le mem).2), Links.s_eq of ι, Links.finrank_entries ι,
      Subgroup.index_eq_one.2 top, one_mul]
  choose ψ part tr using fun U => partner_of_realises (h U)
  have eq (U z) : size (w U) z * ψ U z = Φ U z := by
    have := eq U (Z.pos z) ⟨Z.phase z, by simp [Frobenius.above, top]⟩
    rw [Z.real_mul_phase, tr] at this
    exact (this.trans (congrArg _ ((part U).real_mul ..))).symm
  rw [slides_iff_complex T c t m b, (slides_eq T c of t (fun U => PureSystem.hasWeight_iff.1 (h U).weight) part).2]
  simp only [eq, translates, ← Submodule.span_iUnion]
  congr! 5; ext; simp [eq_comm]

end GaussianFoundations.SlidingFunctions.Packets
