import Gln.Reciprocity.RegularWeight.Families.Patching.AnnihilatorPullback
import Gln.Reciprocity.RegularWeight.Families.Patching.IndicatorOperators
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriKernels.Convolution
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriKernels.IwahoriIndicator
section

open EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace IwahoriSphericalScalar

variable {B T M : Type} [CommRing B] [CommRing T] [AddCommGroup M] [Module T M] [Module B M] (φ : B →+* T)
  (hf : ∀ (b : B) (x : M), b • x = φ b • x) {Pl : Type} [DecidableEq Pl] {K : Pl → Type}
  [∀ v, Field (K v)] (L : ∀ v, DiscretelyValuedFieldData (K v)) (m : ℕ) (Rv : ∀ v, HeckeRingModule (iwahoriSubgroup (L v) m) B M) (U : Pl → ℕ → T)
  (Nv : Pl → ℕ)

def gSet (S : Finset Pl) (v : Pl) : Module.End B M :=
  if v ∈ S then tEnd φ hf (clearedDeltaPow (L v).q (U v) m (Nv v)) else (Rv v).rho (ChangeOfWeight.IwahoriHeckeAction.maximalCompactIndicator (L v) m B)

variable (hU : ∀ v, ∀ k ≤ m, ∀ x, iwahoriOperatorU₂ (L v) (Rv v) k x = U v k • x)
  (hX : ∀ v w, v ≠ w → ∀ f g, GoodK (iwahoriSubgroup (L v) m) f → GoodK (iwahoriSubgroup (L w) m) g →
    Commute ((Rv v).rho f) ((Rv w).rho g))

theorem commute_placeFactor_of_ne (S : Finset Pl) (v w : Pl) (hw : w ≠ v) (X : Module.End B M) (hX' : LocOp φ hf L m Rv U v X) :
    Commute X (gSet φ hf L m Rv U Nv S w) := by
  unfold gSet
  split_ifs
  · exact (commute_clearedDeltaPow φ hf m _ (U w) _ X fun k hk => (hX'.2 w hw k hk).symm).symm
  · exact hX'.1 w hw _ (goodOneK (L w) m B)

include hU hX in
theorem locOp_placeFactor (S : Finset Pl) (v : Pl) : LocOp φ hf L m Rv U v (gSet φ hf L m Rv U Nv S v) := by
  unfold gSet
  split_ifs
  · exact loc_D φ hf L m Rv U hU hX v _ _
  · exact loc_rho φ hf L m Rv U hU hX v _ (goodOneK (L v) m B)

include hU hX in
theorem step [Fintype Pl] (c : T) (hunit : ∀ v j, IsUnit (iwahoriOperatorU₂ (L v) (Rv v) j))
    (hsp : ∀ v x, tEnd φ hf (clearedDeltaPow (L v).q (U v) m (Nv v)) x ∈ Submodule.span B {y | ∃ a ∈ Submonoid.closure
      {u | ∃ j ≤ m, u = iwahoriOperatorU₂ (L v) (Rv v) j ∨ u = Ring.inverse (iwahoriOperatorU₂ (L v) (Rv v) j)},
      ∃ x' : M, y = a ((Rv v).rho (ChangeOfWeight.IwahoriHeckeAction.maximalCompactIndicator (L v) m B) x')})
    (S : Finset Pl) (v : Pl) (hv : v ∉ S)
    (h : ∀ x, tEnd φ hf c ((((Finset.univ : Finset Pl).toList).map (gSet φ hf L m Rv U Nv S)).prod x) = 0) :
    ∀ x, tEnd φ hf c ((((Finset.univ : Finset Pl).toList).map (gSet φ hf L m Rv U Nv (insert v S))).prod x) = 0 := by
  have hnd : ((Finset.univ : Finset Pl).toList).Nodup := Finset.nodup_toList _
  have hvl : v ∈ (Finset.univ : Finset Pl).toList := Finset.mem_toList.mpr (Finset.mem_univ v)
  have hpull : ∀ S' : Finset Pl, (((Finset.univ : Finset Pl).toList).map (gSet φ hf L m Rv U Nv S')).prod =
      gSet φ hf L m Rv U Nv S' v * ((((Finset.univ : Finset Pl).toList).erase v).map (gSet φ hf L m Rv U Nv S')).prod :=
    fun S' => pull _ v _ hvl hnd fun w _ hw => commute_placeFactor_of_ne φ hf L m Rv U Nv S' v w hw _ (locOp_placeFactor φ hf L m Rv U Nv hU hX S' v)
  have hR : (((Finset.univ : Finset Pl).toList).erase v).map (gSet φ hf L m Rv U Nv (insert v S)) =
      (((Finset.univ : Finset Pl).toList).erase v).map (gSet φ hf L m Rv U Nv S) := List.map_congr_left fun w hw => by
    have hwv : w ≠ v := (hnd.mem_erase_iff.mp hw).1
    simp only [gSet, Finset.mem_insert, hwv, false_or]
  have hg1 : gSet φ hf L m Rv U Nv S v = (Rv v).rho (ChangeOfWeight.IwahoriHeckeAction.maximalCompactIndicator (L v) m B) := by simp only [gSet, hv, if_false]
  have hg2 : gSet φ hf L m Rv U Nv (insert v S) v = tEnd φ hf (clearedDeltaPow (L v).q (U v) m (Nv v)) := by
    simp only [gSet, Finset.mem_insert_self, if_true]
  have hRc : ∀ X, LocOp φ hf L m Rv U v X →
      Commute X ((((Finset.univ : Finset Pl).toList).erase v).map (gSet φ hf L m Rv U Nv S)).prod := fun X hX' =>
    Commute.list_prod_right _ _ fun y hy => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
      exact commute_placeFactor_of_ne φ hf L m Rv U Nv S v w (hnd.mem_erase_iff.mp hw).1 X hX'
  intro x
  rw [hpull, hR, hg2, Module.End.mul_apply]
  refine kill_step _ _ _ _ _ (fun x => ?_) (hsp v) (hRc _ (loc_D φ hf L m Rv U hU hX v _ _))
    (hRc _ (loc_rho φ hf L m Rv U hU hX v _ (goodOneK (L v) m B))) ?_ x
  · have := h x
    rwa [hpull, hg1, Module.End.mul_apply] at this
  · rintro s ⟨j, hj, rfl | rfl⟩
    · rw [opUM_eq_tEnd φ hf (L v) m (Rv v) (U v) (hU v) j hj]
      exact (tR_comm φ hf _ _).mul_right (hRc _ (loc_U φ hf L m Rv U hU hX v j hj))
    · refine inv_comm (hunit v j) ?_
      rw [opUM_eq_tEnd φ hf (L v) m (Rv v) (U v) (hU v) j hj]
      exact (tR_comm φ hf _ _).mul_right (hRc _ (loc_U φ hf L m Rv U hU hX v j hj))

end IwahoriSphericalScalar
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace IwahoriSphericalScalar

theorem unit_sum {A : Type} [CommRing A] [IsLocalRing A] (q : A) (hq : q ∈ IsLocalRing.maximalIdeal A) (i : ℕ) :
    IsUnit (∑ k ∈ Finset.range (i + 1), q ^ k) := by
  by_contra hx
  have hmem := (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hx)
  rw [Finset.sum_range_succ', pow_zero] at hmem
  have hs : ∑ k ∈ Finset.range i, q ^ (k + 1) ∈ IsLocalRing.maximalIdeal A :=
    Ideal.sum_mem _ fun k _ => by rw [pow_succ]; exact Ideal.mul_mem_left _ _ hq
  have h1 := (Ideal.add_mem_iff_right _ hs).mp hmem
  exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).mpr h1)

theorem scalarReplacement_of_relations (h1 : EichlerShimuraIwahori.IwahoriHeckeStatements.IwahoriHeckeIntertwinerRelations) (h2 : ChangeOfWeight.T.SphericalGenerationOverTorus) : ChangeOfWeight.IwahoriHeckeAction.PaC := by
  intro p _ A T M _ _ _ _ _ α hα m Pl _ _ K _ L
  letI : Module (ChangeOfWeight.IwahoriHeckeAction.Ap A p) M := Module.compHom M (ChangeOfWeight.IwahoriHeckeAction.apM p α hα)
  intro Rv Uv c z hp hq hU hX _ hc0 hz hzU hgen
  have hf : ∀ (b : ChangeOfWeight.IwahoriHeckeAction.Ap A p) (x : M), b • x = ChangeOfWeight.IwahoriHeckeAction.apM p α hα b • x := fun _ _ => rfl
  have hpB : IsUnit ((p : ℕ) : ChangeOfWeight.IwahoriHeckeAction.Ap A p) := by
    have := IsLocalization.Away.algebraMap_isUnit (S := ChangeOfWeight.IwahoriHeckeAction.Ap A p) ((p : ℕ) : A)
    simpa using this
  have hqA : ∀ v, ((L v).q : A) ∈ IsLocalRing.maximalIdeal A := fun v => by
    obtain ⟨f, hf0, hqe⟩ := hq v
    rw [hqe, Nat.cast_pow]
    exact Ideal.pow_mem_of_mem _ hp f hf0
  have hqB : ∀ v, IsUnit (((L v).q : ℕ) : ChangeOfWeight.IwahoriHeckeAction.Ap A p) := fun v => by
    obtain ⟨f, _, hqe⟩ := hq v
    rw [hqe, Nat.cast_pow]
    exact hpB.pow f
  have hidx : ∀ v, IsUnit (((∏ i ∈ Finset.range m, ∑ k ∈ Finset.range (i + 1), (L v).q ^ k : ℕ)) :
      ChangeOfWeight.IwahoriHeckeAction.Ap A p) := fun v => by
    have hA : IsUnit (((∏ i ∈ Finset.range m, ∑ k ∈ Finset.range (i + 1), (L v).q ^ k : ℕ)) : A) := by
      push_cast
      exact Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one
        fun i _ => unit_sum _ (hqA v) i
    have := hA.map (algebraMap A (ChangeOfWeight.IwahoriHeckeAction.Ap A p))
    rwa [map_natCast] at this
  have hunit : ∀ v j, IsUnit (iwahoriOperatorU₂ (L v) (Rv v) j) := fun v => (h1 (K v) (L v) m _ M (Rv v) (hqB v)).1
  let Nv : Pl → ℕ := fun v => Classical.choose (h2 (K v) (L v) m _ M (Rv v) (hqB v) (hidx v))
  have hsp : ∀ v x, tEnd (ChangeOfWeight.IwahoriHeckeAction.apM p α hα) hf (clearedDeltaPow (L v).q (Uv v) m (Nv v)) x ∈ Submodule.span _
      {y | ∃ a ∈ Submonoid.closure {u | ∃ j ≤ m, u = iwahoriOperatorU₂ (L v) (Rv v) j ∨ u = Ring.inverse (iwahoriOperatorU₂ (L v) (Rv v) j)},
        ∃ x' : M, y = a ((Rv v).rho (ChangeOfWeight.IwahoriHeckeAction.maximalCompactIndicator (L v) m _) x')} := fun v =>
    span_of _ hf (L v) m (Rv v) (Uv v) (hU v) (hunit v) (Nv v) _
      (Classical.choose_spec (h2 (K v) (L v) m _ M (Rv v) (hqB v) (hidx v)))
  have hall : ∀ S : Finset Pl, ∀ x, tEnd (ChangeOfWeight.IwahoriHeckeAction.apM p α hα) hf c
      ((((Finset.univ : Finset Pl).toList).map (gSet _ hf L m Rv Uv Nv S)).prod x) = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have e : gSet (ChangeOfWeight.IwahoriHeckeAction.apM p α hα) hf L m Rv Uv Nv ∅ = fun v => (Rv v).rho (ChangeOfWeight.IwahoriHeckeAction.maximalCompactIndicator (L v) m _) :=
        funext fun v => by simp [gSet]
      rw [e]
      exact hc0
    | insert v S hv ih =>
      exact step _ hf L m Rv Uv Nv hU hX c hunit hsp S v hv ih
  have e : gSet (ChangeOfWeight.IwahoriHeckeAction.apM p α hα) hf L m Rv Uv Nv Finset.univ =
      fun v => tEnd (ChangeOfWeight.IwahoriHeckeAction.apM p α hα) hf (clearedDeltaPow (L v).q (Uv v) m (Nv v)) :=
    funext fun v => by simp [gSet]
  have hk : ∀ x : M, (c * ∏ v, clearedDeltaPow (L v).q (Uv v) m (Nv v)) • x = 0 := fun x => by
    have := hall Finset.univ x
    have hl : (((Finset.univ : Finset Pl).toList).map fun v =>
        tEnd (ChangeOfWeight.IwahoriHeckeAction.apM p α hα) hf (clearedDeltaPow (L v).q (Uv v) m (Nv v))).prod =
        tEnd (ChangeOfWeight.IwahoriHeckeAction.apM p α hα) hf ((((Finset.univ : Finset Pl).toList).map fun v =>
          clearedDeltaPow (L v).q (Uv v) m (Nv v)).prod) := by
      rw [map_list_prod, List.map_map]; rfl
    rw [e, hl, Finset.prod_map_toList, tR_apply, tR_apply] at this
    rw [mul_smul]
    exact this
  have h0 := hz _ hk
  rw [map_mul, map_prod] at h0
  rcases mul_eq_zero.mp h0 with h | h
  · exact h
  · exact absurd h (Finset.prod_ne_zero_iff.mpr fun v _ => map_clearedDeltaPow_ne_zero z (L v).q (Uv v) m (Nv v) (hzU v) (hgen v))

end IwahoriSphericalScalar
end ChangeOfWeight

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace IwahoriHeckeAction

theorem iwahori_hyperspecial_of_relations (hB : PaB) (h1 : EichlerShimuraIwahori.IwahoriHeckeStatements.IwahoriHeckeIntertwinerRelations) (h2 : ChangeOfWeight.T.SphericalGenerationOverTorus) : ChangeOfWeight.T.IwahoriHyperspecialComparison :=
  asm (annihilatorPullback_of_parts (heckeAction_of_indicator_laws NearbyCycles.iwahoriConvolution_holds NearbyCycles.iwahoriCommutation_holds NearbyCycles.iwahoriIndicatorIdentity_holds NearbyCycles.torusOperatorHecke_holds) hB)
    (IwahoriSphericalScalar.scalarReplacement_of_relations h1 h2)

end IwahoriHeckeAction
end ChangeOfWeight
end
end
