import Gln.Reciprocity.FontaineMazur.Automorphy.NumberFields.Induction

open Filter
open NumberField hiding Place

namespace FontaineMazurTheory.InducesExactly

open Character Character.Euler Traces.Galois Automorphy Automorphy.Completion Automorphy.Parameters Automorphy.CMFields Local.Parameters

theorem inducedParameter_ne_zero {x y : WeilDeligneTheory.Pt} {s : CharactersWithLocalConditions.G} (o : WeilDeligneTheory.Ov x y s) (a : WeilDeligneTheory.IrrF y × ℝ) : WeilDeligneTheory.induceIndecomposable x y s a.1 ≠ 0 := fun zero => by
  obtain ⟨ψ, pos, empty⟩ : ∃ ψ : WeilDeligneTheory.Par y, 0 < SymmetricPowerDeduction.Loc.parameterDim ψ ∧ AutomorphicRepresentationsGL.indP x y s ψ = 0 :=
    ⟨{a}, LocalHarmonicAnalysis.BernsteinZelevinskyTheory.dim_segmentParameter_pos LocalCoefficients.wlf a, (Multiset.singleton_bind ..).trans (Multiset.map_eq_zero.2 zero)⟩
  obtain ⟨T, _, r, reps⟩ := o.reps WeilDeligneTheory.weil
  have : Nonempty T := (reps.ex 1 (one_mem _)).nonempty
  have rank : WeilDeligneTheory.chP y ψ 1 = SymmetricPowerDeduction.Loc.parameterDim ψ := by
    obtain ⟨ρ, -, eq⟩ := LocalLanglandsCorrespondence.recs.isWeilChar_paramChar ψ
    rw [eq, WeilDeligneTheory.ch, WeilDeligneTheory.subgroupExtendByZero₃, dif_pos (one_mem _)]
    exact (congrArg Matrix.trace ρ.map_one).trans (by simp)
  have trace : WeilDeligneTheory.chP x (AutomorphicRepresentationsGL.indP x y s ψ) 1 = 0 := by rw [empty]; rfl
  rw [LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.paramChar_induced o, o.ind_eq WeilDeligneTheory.weil reps (WeilDeligneTheory.isWeilCharacter_iff.1 (LocalLanglandsCorrespondence.recs.isWeilChar_paramChar ψ))] at trace
  simp only [mul_one, inv_mul_cancel, rank] at trace
  simp [pos.ne'] at trace

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ w : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ →+* ℂ} {τ : CharactersWithLocalConditions.G → PadicAlgCl ℓ} {π : AutomorphicRepresentationsGL.UC F} [Correspondence]

theorem tempered_of_temperedAE (hF : InducesExactly F) (h : TotallyRealAndCMFunctoriality.IsTemperedAlmostEverywhere π) : TotallyRealAndCMFunctoriality.Tempered π := by
  classical
  obtain ⟨S, -, induced, finite, real⟩ := hF.exists_tempered h
  replace real := real realPlace
  rw [re_of_isInd induced] at real
  refine ⟨fun v a mem => ?_, fun v a mem => real a (Multiset.mem_add.2 (.inl (Multiset.mem_sum.2 ⟨v, Finset.mem_univ _, mem⟩))), fun v a mem => ?_⟩
  · have above := liesOver_placeAt_iff (p := ⟨_, v.residueChar_prime⟩) (v := v) |>.2 rfl
    obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero (inducedParameter_ne_zero (AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver above) a)
    refine finite _ (c, a.2) ?_
    rw [induced.1]
    exact Multiset.mem_sum.2 ⟨v, (AutomorphicRepresentationsGL.finite_placeLiesOver _ _).mem_toFinset.2 above, Multiset.mem_bind.2 ⟨a, mem, Multiset.mem_map_of_mem _ hc⟩⟩
  · obtain ⟨c, hc⟩ : ∃ c, c ∈ SymmetricPowerDeduction.RI.D a.1.natAbs a.2.im := Multiset.exists_mem_of_ne_zero (by unfold SymmetricPowerDeduction.RI.D; split_ifs <;> simp)
    exact real (c, a.2.re) (Multiset.mem_add.2 (.inr (Multiset.mem_sum.2 ⟨v, Finset.mem_univ _, Multiset.mem_bind.2 ⟨a, mem, Multiset.mem_map_of_mem _ hc⟩⟩)))

theorem tempered (hF : InducesExactly F) (h : IsAttached σ w τ π) : TotallyRealAndCMFunctoriality.Tempered π :=
  let ⟨_, h, sat⟩ := h
  hF.tempered_of_temperedAE <| (sat.and h.eventually_unitary).mono fun _ ⟨k, _, unit⟩ =>
    tempered_of_unramified (unramified_of_hasSatake k).1 ((unramified_of_hasSatake k).2 ▸ unit)

end FontaineMazurTheory.InducesExactly
