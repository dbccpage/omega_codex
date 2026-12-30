import Gln.GaussianModel.SteinbergForms.Model.CartanDecomposition
import Gln.GaussianModel.SteinbergForms.Model.FixingAdeles

noncomputable section
namespace SteinbergForms.Canonical.Share
open NumberField GaussianFoundations.Ideles Filter Topology MeasureTheory Set
open scoped Pointwise MatrixGroups

theorem isProperMap_of_ker {A B : Type} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup A] (f : A →* B) (o : IsOpenQuotientMap f)
    (c : IsCompact (f.ker : Set A)) : IsProperMap f := by
  have e (S) : f ⁻¹' (f '' S) = S * f.ker := Set.ext fun x =>
    ⟨fun ⟨y, m, e⟩ => ⟨y, m, y⁻¹ * x, by simp [e], by simp⟩, fun ⟨y, m, z, k, e⟩ => ⟨y, m, by simpa [← e] using k⟩⟩
  exact isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨o.continuous, fun S h => o.isQuotientMap.isClosed_preimage.1 (e S ▸ h.mul_right_of_isCompact c),
    o.surjective.forall.2 fun a => by rw [← image_singleton, e]; exact isCompact_singleton.mul c⟩

variable [Datum]

theorem isCompact_ker_toG : IsCompact (Full.toG.ker : Set (NormOneGroup D FullAdeleRing)) := by
  classical
  have c := (isCompact_univ_pi fun v : lams => (ramified_D (v := v.1) (by_contra (notMem_excludedPlaces · v.2))).isCompact_reducedNorm_eq_one).image
    (f := fun x => (1 + ∑ v : lams, Addr.single v.1 (Finset.notMem_empty _) (x v - 1) : Full D)) (by fun_prop)
  generalize e : _ '' _ = C at c
  have sum {r : FullAdeleRing} (h : FullAdeleRing.away lams r = 0) : (∑ v : lams, Scal.single ∅ v.1 1) * r = r := Scal.ext (by simpa [eq_comm] using congrArg Away.inf h) fun v k => by
    by_cases m : v ∈ lams
    · rw [map_mul, map_sum, Fintype.sum_eq_single ⟨v, m⟩ fun w d => Scal.fin_single_ne _ (fun e => d (Subtype.ext e.symm)) _]; simp
    · rw [map_mul, show Away.fin v k r = 0 by simpa using congrArg (Away.fin v m) h, mul_zero]
  have mem {g} (h : g ∈ Full.toG.ker) : g.1.1 ∈ C := by
    refine e ▸ ⟨fun v => Addr.fin v.1 (Finset.notMem_empty _) g.1.1, fun v _ => by simp, ?_⟩
    have z : Alg.map (FullAdeleRing.away lams) (g.1.1 - 1) = 0 := by rw [map_sub, map_one, sub_eq_zero]; exact agree.injective (congr(($h).1.1).trans (map_one _).symm)
    have s (v : lams) : Addr.single v.1 (Finset.notMem_empty _) (Addr.fin v.1 (Finset.notMem_empty _) g.1.1 - 1) = Scal.single ∅ v.1 1 • (g.1.1 - 1) := by
      rw [← Addr.single_fin (Finset.notMem_empty _), map_sub (Addr.fin ..), map_one]
    simp only [s, ← Finset.sum_smul]
    exact add_eq_of_eq_sub' (Alg.ext_coord fun i => by
      generalize g.1.1 - 1 = y at z; rw [map_smul]; exact sum (by simpa [Alg.coord_map] using congr(Alg.coords $z i)))
  exact ((isClosed_G (B := D) (R := FullAdeleRing)).isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_units_inv c c)).of_isClosed_subset
    (isClosed_singleton.preimage Full.continuous_toG) fun g h => ⟨mem h, mem (g := g⁻¹) (inv_mem h)⟩

theorem isProperMap_toGc : IsProperMap Full.toGc := G.isProperMap_toGc.comp (isProperMap_of_ker Full.toG
  ⟨Full.toG_surjective, Full.continuous_toG, Full.toG.isOpenMap_of_sigmaCompact Full.toG_surjective Full.continuous_toG⟩ isCompact_ker_toG)

theorem singleton_notMem : {1} ∉ 𝓝 (1 : LeafGroup) := fun h => by
  have ne : (0 : Fin n) ≠ 1 := zero_ne_one
  have c : Continuous fun t : ℂ => Matrix.SpecialLinearGroup.transvection ne t := .subtype_mk (continuous_const.add (continuous_matrix fun i j => by
    simp only [Matrix.single, Matrix.of_apply]; split <;> fun_prop)) _
  obtain ⟨t, e, z⟩ := ((((G.continuous_toGc.comp (G.continuous_real.comp (continuous_pi fun _ : InfinitePlace F => c))).tendsto' 0 1
    (by simp [← Pi.one_def])).eventually_mem h).filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  exact z ((Matrix.SpecialLinearGroup.transvection_mem_center_iff ne t).1 (by
    simpa only [Function.comp_apply, G.realPart_real] using (G.mem_unseen.1 (G.toGc_eq_one.1 e)).1 (Classical.arbitrary _)))

theorem null_fibre {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
    (μ : Measure A) [μ.IsHaarMeasure] (f : A →* LeafGroup) (c : Continuous f) (s : Function.Surjective f) (h) : μ (f ⁻¹' {h}) = 0 := by
  by_contra z
  refine singleton_notMem (mem_of_superset (map_one f ▸ (f.isOpenMap_of_sigmaCompact s c).image_mem_nhds
    (μ.div_mem_nhds_one_of_haar_pos _ (isClosed_singleton.preimage c).measurableSet (pos_iff_ne_zero.2 z))) ?_)
  rintro _ ⟨_, ⟨x, (a : f x = h), y, (b : f y = h), rfl⟩, rfl⟩; simp [a, b]

end SteinbergForms.Canonical.Share
