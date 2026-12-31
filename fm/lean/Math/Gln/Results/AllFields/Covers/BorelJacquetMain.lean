import Gln.Results.AllFields.Covers.BorelJacquetStatement
import Gln.Results.Clauses.GaloisRepresentations.Covers.EveryPlaceMain
import Gln.Results.Clauses.NumberFields.ReciprocityModels.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter LocalLanglandsTheory MainClauses.ArithmeticGeometry CoverRepresentations.CoverEveryPlace in
theorem MainClauses.ArithmeticGeometry.AllSums.borelJacquetCompatibility_holds : MainClauses.ArithmeticGeometry.AllSums.BorelJacquetCompatibility := fun F _ _ => by
  obtain ⟨⟨k, _, ⟨σ⟩⟩, -, E⟩ := CoverRepresentations.CoverEveryPlace.result.2.2.2.1 F
  obtain ⟨a, ε, rec, l⟩ := models.2.1.2.2.1
  have M : Model.Forms rec σ := ((models.2.2.2.2 a ε rec l).1 k F σ).1
  have ram := ((models.2.2.2.2 a ε rec l).2 F).1
  have : Infinite (AutomorphicTensorProduct.Pl k) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  have : Infinite (RamanujanSelberg.Pl F) := Infinite.of_injective _ (AutomorphicRepresentationsGL.plE σ).symm.injective
  have sph (A : AutomorphicTensorProduct.Isob k) := (CoverRepresentations.ae σ).2 (LocalLanglandsTheory.Dict.sph_ae compatibilityPrerequisites_holds.inn.glob A)
  have key {n} (h : 0 < n) {π₀ : AutomorphicRepresentationsGL.Cusp k (Fin n)} {π : AutomorphicRepresentation.Rep F n} (c : Model.Carries σ π₀ π) (b) :
      π.IsUnitaryCuspidalWithSatake b ↔ π₀.Unitary ∧ satake σ {AutomorphicTensorProduct.cf π₀ h} =ᶠ[cofinite] b := by
    have o := M.cuspidal n h π₀ π c
    refine (and_iff_right o.cuspidal).trans (and_congr o.unitary (eventually_congr ((sph {AutomorphicTensorProduct.cf π₀ h}).mono fun v s => ?_)))
    exact (o.satake v _).trans ((and_iff_right (s _ (Multiset.mem_singleton_self _))).trans (Eq.congr_left (Multiset.singleton_bind _ _).symm))
  have one (n) (h : n ≥ 1) (φ : FormsOfAllRanks.Statement.Eigenform n F) : ∃! π : AutomorphicRepresentation.Rep F n, π.IsUnitaryCuspidalWithSatake (FormsAsCovers.Statement.params φ) := by
    obtain ⟨⟨⟨d, π₀⟩, p⟩, x, u⟩ := (E k σ).1 n h φ
    obtain rfl : n = d := by
      obtain ⟨v, e, s⟩ := (x.2.and (sph _)).exists
      simpa [FormsAsCovers.Statement.params, AutomorphicTensorProduct.rank] using (congrArg Multiset.card e).symm.trans (LocalLanglandsTheory.Dict.card_satake_eq_rank₄ compatibilityPrerequisites_holds.inn.glob s)
    obtain ⟨π, c, w⟩ := (M.bijection n).1 p π₀
    refine ⟨π, (key p c _).2 x, fun π' y => w π' ?_⟩
    obtain ⟨π₁, c', -⟩ := (M.bijection n).2 π' y.1
    exact Eigen.auxiliaryMap_injective (u (AutomorphicTensorProduct.cf π₁ p) ((key p c' _).1 y)) ▸ c'
  have back (n) (π : AutomorphicRepresentation.Rep F n) (c : π.Cuspidal) (u : π.Unitary) : ∃ φ : FormsOfAllRanks.Statement.Eigenform n F, π.HasSatakeFamily (FormsAsCovers.Statement.params φ) ∧
      ∀ b, π.HasSatakeFamily b → b =ᶠ[cofinite] FormsAsCovers.Statement.params φ := by
    obtain ⟨π₀, x, -⟩ := (M.bijection n).2 π c
    obtain ⟨φ, y⟩ := (E k σ).2 (AutomorphicTensorProduct.cf π₀ c.1) ((M.cuspidal n c.1 π₀ π x).unitary.1 u)
    exact ⟨φ, ((key c.1 x _).2 y).2.2, fun b s => ((key c.1 x b).1 ⟨c, u, s⟩).2.symm.trans y.2⟩
  refine ⟨fun n h => ⟨one n h, fun π c u => (back n π c u).imp fun _ => And.left⟩, fun α => ⟨fun ⟨S, m, c, e⟩ => ?_, fun ⟨r, m, π, b, c, e⟩ => ?_⟩⟩
  · obtain ⟨r, b, rfl⟩ := Param.enumerate m
    choose g p using fun i => (c (b i) (Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))).1
    choose φ q using fun i => eigenform (g i) (b := b i) (S.eventually_cofinite_notMem.mono (p i))
    choose π x _ using fun i => one _ (g i).pos (φ i)
    refine ⟨r, _, π, b, fun i => ⟨(x i).1, (x i).2.1, ((x i).2.2.and (q i)).mono fun v y => y.2 ▸ y.1⟩, S.eventually_cofinite_notMem.mono fun v j => (e v j).trans ?_⟩
    exact Multiset.bind_map ..
  · choose φ _ q using fun i => back _ (π i) (c i).1 (c i).2.1
    choose g p using fun i => Eigen.every_form (c i).1.1 (φ i)
    have fin := eventually_cofinite.1 (e.and (eventually_all.2 fun i => (c i).2.2.and ((q i _ (c i).2.2).and (φ i).S.eventually_cofinite_notMem)))
    have s (v) (j : v ∉ fin.toFinset) := not_not.1 (mt fin.mem_toFinset.2 j)
    refine ⟨fin.toFinset, Finset.univ.val.map b, fun _ j => ?_, fun v j => (s v j).1.trans (.symm (by exact Multiset.bind_map ..))⟩
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 j
    exact ⟨⟨g i, fun v j => ((s v j).2 i).2.1 ▸ p i v ((s v j).2 i).2.2⟩, fun v j => (ram _ (π i) (c i).1 (c i).2.1).2.2 v _ ((s v j).2 i).1⟩
