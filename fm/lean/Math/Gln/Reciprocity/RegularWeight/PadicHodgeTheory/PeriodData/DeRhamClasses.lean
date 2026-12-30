import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodData.KummerIndependence
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.CocycleBasis

open scoped Matrix Classical

namespace PhiModuleTheory.X
open PadicHodge NormedDualRepresentation ConstantPeriodAction EigenFamilyIndependence SubgroupCharacterAction PeriodDescent InvariantVectorFamily

theorem gPer (p : ℕ) [Fact p.Prime] : GeneralPeriodExistence p := by
  intro E _ ι _ _ H V s y w hV hy hE hD
  choose UE ME hUEo hUE using hE
  choose UD ZD hUDo hUD using hD
  let U' : Subgroup (Γ p) := H ⊓ conjugatesFixer E ⊓ (⨅ σ, UE σ) ⊓ ⨅ l, ⨅ σ, UD l σ
  have hU'o : IsOpen (U' : Set (Γ p)) := by
    simp only [U', Subgroup.coe_inf, Subgroup.coe_iInf]
    exact ((hV.op.inter (DeRhamTensorComponents.isOpen_fixingSubgroup_embeddings E)).inter (isOpen_iInter_of_finite hUEo)).inter
      (isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite (hUDo l))
  have memU : ∀ u ∈ U', u ∈ H ∧ u ∈ conjugatesFixer E ∧ (∀ σ, u ∈ UE σ) ∧ ∀ l σ, u ∈ UD l σ := fun u hu => by
    simp only [U', Subgroup.mem_inf, Subgroup.mem_iInf] at hu
    exact ⟨hu.1.1.1, hu.1.1.2, hu.1.2, hu.2⟩
  let h : ℕ := 1 + ∑ z : Sg E × ι, (w z.1 z.2).toNat
  have hle : ∀ z : Sg E × ι, (w z.1 z.2).toNat ≤ h - 1 := fun z => by
    have := Finset.single_le_sum (f := fun z : Sg E × ι => (w z.1 z.2).toNat) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ z)
    simp only [h]; omega
  have h1 : 1 ≤ h := by simp only [h]; omega
  let P := {z : Sg E × ι // 0 ≤ w z.1 z.2}
  let e : P ≃ Fin (Nat.card P) := Finite.equivFin P
  let x0 : Fin (Nat.card P) → ι ⊕ Fin s → DDr E := fun k => componentIndexedVector ME ZD w h (e.symm k).1
  have hx0 : ∀ k, ∀ u ∈ U', cyclotomicTwistedAction₅ V y h u (x0 k) = x0 k := fun k u hu => by
    obtain ⟨uH, uA, uE, uD⟩ := memU u hu
    refine cyclotomicTwistedAction_eq_self_of_eq_smul V y h (fam_eig V y w ME ZD h1 uA ?_ (fun σ => hUE σ u (uE σ))
      (fun l σ => hUD l σ u uH (uD l σ)) _ (e.symm k).2 (hle _))
    rw [← (isContinuousRepOn_extensionRep hV hy).mul u uH u⁻¹ (H.inv_mem uH), mul_inv_cancel, (isContinuousRepOn_extensionRep hV hy).one]
  have hli0 : ∀ c : Fin (Nat.card P) → Qp p,
      (∀ i, deRhamTensorPeriodT E ^ h ∣ ∑ k, constDeRhamTensor E (c k) * x0 k (Sum.inl i)) → c = 0 := fun c hc => by
    have := fam_ind ME ZD w h1 (fun z => c (e z)) fun i => by
      rw [← Equiv.sum_comp e.symm]
      simpa [x0] using hc i
    funext k
    simpa using congrFun this (e.symm k)
  obtain ⟨z, hzH, hzli⟩ := descend V y h hV hy hU'o x0 hx0 hli0
  obtain ⟨r, bK, hr, hbK, hbli⟩ := FixedFieldIndependent.exists_linearIndependent_fixedField_index hV.op
  subst hr
  exact ⟨h, step3 V y h z hzH hzli bK hbK hbli⟩

end PhiModuleTheory.X
