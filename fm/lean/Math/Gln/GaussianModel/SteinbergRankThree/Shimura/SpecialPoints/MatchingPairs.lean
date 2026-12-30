import Gln.GaussianModel.SteinbergRankThree.Shimura.Defs
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.LocalNorms
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.HasseSchilling
import Mathlib.FieldTheory.Galois.Infinite

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Motives Filter Topology Special
open GaussianFoundations.Ideles (Idele atFin)

variable {Z : Flow} {W : Weil Z} {z : Z} {F : Type} [Field F] [NumberField F]

namespace Special

theorem tendsto_of_rel {A : Artin Z F} {ι : Type} {l : Filter ι} {w : ι → Z} {a : ι → Ideles.Class F} {c} (h : ∀ᶠ i in l, (w i, a i) ∈ A.rel)
    (r : (z, c) ∈ A.rel) (t : Tendsto w l (𝓝 z)) : Tendsto a l (𝓝 c) := tendsto_iff_ultrafilter .. |>.2 fun 𝒰 l => by
  obtain ⟨c, -, k : Tendsto a 𝒰 _⟩ := (Ideles.Facts.isCompact_preimage_pos (isCompact_closedBall (Z.pos z) 1)).ultrafilter_le_nhds' (𝒰.map a) <| l <| by
    filter_upwards [h, (Z.continuous_pos.tendsto _).comp t (Metric.closedBall_mem_nhds _ one_pos)] with y h m
    simpa [← A.pos_eq h] using m
  rwa [A.unique (A.closed.mem_of_tendsto ((t.mono_left l).prodMk_nhds k) (l h)) r] at k

theorem exists_idele {A : Artin Z F} : z ∈ A.group ↔ ∃ t : Idele F, (z, (t : Ideles.Class F)) ∈ A.rel :=
  A.mem_group.trans QuotientGroup.mk_surjective.exists

theorem group_eq_comap (W : Weil Z) (i : F →+* Qbar) : (W.artin i).group = i.toRatAlgHom.fieldRange.fixingSubgroup.comap W.gal.toMonoidHom := by
  ext; simp [W.mem_group]

end Special

variable [Datum] {h : Addrˣ}

namespace Weil

theorem isClosed_pairs : IsClosed (W.pairs : Set (Z × Addrˣ)) := IsSeqClosed.isClosed fun f φ m l => by
  choose t r e using fun n => W.mem_pairs.1 (m n)
  obtain ⟨c, k⟩ := (Artin.mem_group _).1 <| (Subgroup.isClosed_of_isOpen _ (W.artin embE).isOpen_group).mem_of_tendsto l.fst_nhds <|
    .of_forall fun n => exists_idele.2 ⟨_, r n⟩
  have i : Continuous (Away.idele (v := lam)) := .units_map _ (Away.continuous_adele.add continuous_const)
  have i : Continuous fun h => (Away.idele (unitReducedNorm₂ h) : Ideles.Class E) := QuotientGroup.continuous_mk.comp (i.comp continuous_unitNrd)
  obtain ⟨u, e⟩ := (isClosedEmbedding_atFin lam).isClosed_range.mem_of_tendsto
    (((i.tendsto _).comp l.snd_nhds).inv.mul (tendsto_of_rel (.of_forall r) k l.fst_nhds)) <|
    .of_forall fun n => ⟨_, eq_inv_mul_of_mul_eq (congrArg QuotientGroup.mk (awayIdele_mul (u := unitReducedNorm₂ (f n).2) (e n)))⟩
  exact W.mem_pairs.2 ⟨Away.idele (unitReducedNorm₂ φ.2) * atFin lam u, by rwa [QuotientGroup.mk_mul, mul_eq_of_eq_inv_mul e],
    by rw [Units.val_mul, map_mul, proj_atFin]; simp⟩

@[simp] theorem one_mem_pairs : (1, h) ∈ W.pairs ↔ h ∈ Gt := by
  rw [mem_pairs]
  refine ⟨fun ⟨t, r, e⟩ => ?_, fun ⟨δ, e⟩ => ⟨Ideles.diag (Units.map divisionReducedNorm δ), ?_, by simpa using congrArg Units.val e⟩⟩
  · obtain ⟨a, rfl⟩ := (QuotientGroup.eq_one_iff _).1 ((W.artin embE).eq_one r)
    exact mem_Gt_iff_reducedNorm.2 ⟨a, e.symm⟩
  · rw [show (Ideles.diag (Units.map divisionReducedNorm δ) : Ideles.Class E) = 1 from (QuotientGroup.eq_one_iff _).2 ⟨_, rfl⟩]; exact one_mem _

theorem exists_pair_iff : (∃ h, (z, h) ∈ W.pairs) ↔ z ∈ (W.artin embE).group := by
  simp only [mem_pairs, exists_idele]
  exact ⟨fun ⟨_, t, r, _⟩ => ⟨t, r⟩, fun ⟨t, r⟩ =>
    (unitNrd_surjective (Units.map (Away.proj lam).toMonoidHom t)).imp fun _ e => ⟨t, r, congrArg Units.val e.symm⟩⟩

theorem exists_pair (h) : ∃ z, (z, h) ∈ W.pairs ∧ Z.exp z * modulus h = 1 := by
  obtain ⟨z, r⟩ := (W.artin embE).surjective (Away.idele (unitReducedNorm₂ h))
  refine ⟨z, W.mem_pairs.2 ⟨_, r, by simp⟩, ?_⟩
  rw [Flow.exp, Artin.pos_eq _ r, Ideles.pos_mk, Real.exp_neg, Real.exp_log (Ideles.inorm_pos _)]
  exact inv_mul_cancel₀ (modulus_pos h).ne'

theorem eventually_pair {V : Set Addrˣ} (n : V ∈ 𝓝 1) : ∀ᶠ z in 𝓝 1, ∃ h ∈ V, (z, h) ∈ W.pairs := by
  choose! a r using fun z => ((W.artin embE).mem_group (z := z)).1
  have r := ((W.artin embE).isOpen_group.eventually_mem (W.artin embE).group.one_mem).mono r
  have n := (Continuous.units_map (Away.proj lam).toMonoidHom Away.continuous_proj).tendsto' 1 _ (by simp) (isOpenMap_unitNrd.image_mem_nhds n)
  filter_upwards [r, tendsto_of_rel r (one_mem _) tendsto_id (QuotientGroup.isOpenMap_coe.image_mem_nhds n)] with z r ⟨t, ⟨h, m, e⟩, k⟩
  exact ⟨h, m, W.mem_pairs.2 ⟨t, k ▸ r, congrArg Units.val e.symm⟩⟩

instance normal_group : (W.artin embE).group.Normal where
  conj_mem z m g := W.mem_group.2 fun a => by
    let := embE.toAlgebra
    have e : embE _ = W.gal g⁻¹ (embE a) := (W.gal g⁻¹).restrictNormal_commutes E a
    rw [map_mul, map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← e, W.mem_group.1 m, e]; simp

theorem iSup_group : ⨆ x : Special, (W.artin x.emb).group = (W.artin embE).group := by
  have : IsAlgClosure ℚ Qbar := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have ind {F : Type} [Field F] [NumberField F] (i : F →+* Qbar) : (W.artin i).group.index = Module.finrank ℚ F := by
    rw [group_eq_comap, Subgroup.index_comap_of_surjective _ W.surjective, ← IntermediateField.finrank_eq_fixingSubgroup_index]
    exact (AlgEquiv.ofInjectiveField i.toRatAlgHom).toLinearEquiv.finrank_eq.symm
  have le := le_iSup fun x : Special => (W.artin x.emb).group
  have top : ⨆ x : Special, (W.artin x.emb).group ≤ (W.artin embE).group :=
    iSup_le fun x z m => W.mem_group.2 fun a => x.emb_algebraMap a ▸ W.mem_group.1 m _
  generalize ⨆ x : Special, (W.artin x.emb).group = S at *
  refine top.antisymm (by_contra fun n => ?_)
  have k (x : Special) : (W.artin x.emb).group = S := by
    have := Subgroup.relIndex_mul_index (le x)
    rw [← Subgroup.relIndex_mul_index top, ind, ind, ← Module.finrank_mul_finrank ℚ E x.F, ← mul_assoc, mul_comm, x.finrank] at this
    have := Nat.prime_mul_iff.1 (Nat.eq_of_mul_eq_mul_left Module.finrank_pos this ▸ Nat.prime_three)
    simp only [Subgroup.relIndex_eq_one, n, and_false, false_or] at this
    exact (le x).antisymm this.2
  obtain ⟨x, y, n⟩ := exists_range_ne
  have k := (k x).trans (k y).symm
  rw [group_eq_comap, group_eq_comap] at k
  have k := congrArg IntermediateField.fixedField (Subgroup.comap_injective (f := W.gal.toMonoidHom) W.surjective k)
  rw [InfiniteGalois.fixedField_fixingSubgroup, InfiniteGalois.fixedField_fixingSubgroup] at k
  exact n (congrArg IntermediateField.toSubfield k)

end Weil
end SteinbergRankThree
