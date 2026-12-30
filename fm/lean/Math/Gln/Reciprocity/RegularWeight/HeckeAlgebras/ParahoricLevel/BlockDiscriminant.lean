import Gln.Reciprocity.RegularWeight.Families.Patching.AnnihilatorPullback
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.IwahoriToParahoric
import Gln.Reciprocity.RegularWeight.Families.Patching.ProductOverPlacesKilling
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.BlockIdempotentChain
section

open EichlerShimuraIwahori.IwahoriHeckeStatements ChangeOfWeight.IwahoriSphericalScalar

noncomputable section
namespace SemistableCompatibility
namespace BlockDiscriminantElement

section sc
variable {T : Type} [CommRing T] {m : ℕ}
def distinctBlockPairs (β : SymplecticTransfer.Blocks m) : List (Fin m × Fin m) :=
  ((Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 ≠ p.2 ∧ β.blk p.1 = β.blk p.2).toList
def blockDiscriminantPow (q : ℕ) (U : ℕ → T) (β : SymplecticTransfer.Blocks m) (N : ℕ) : T :=
  ((distinctBlockPairs β).map fun p => clearedThetaProd q U m p.1 - (q : T) * clearedThetaProd q U m p.2).prod ^ N
end sc

section one
variable {B T M : Type} [CommRing B] [CommRing T] [AddCommGroup M] [Module T M] [Module B M] (f : B →+* T)
  (hf : ∀ (b : B) (x : M), b • x = f b • x) {K : Type} [Field K] (L : DiscretelyValuedFieldData K) (m : ℕ) (R : HeckeRingModule (iwahoriSubgroup L m) B M)
  (U : ℕ → T) (hU : ∀ k ≤ m, ∀ x, iwahoriOperatorU₂ L R k x = U k • x) (hunit : ∀ j, IsUnit (iwahoriOperatorU₂ L R j))

variable (β : SymplecticTransfer.Blocks m)

include hU hunit in
theorem deltaB_eq (N : ℕ) :
    ((distinctBlockPairs β).map fun p => thM L R p.1 - (L.q : B) • thM L R p.2).prod ^ N *
      tEnd f hf (prodRangeSucc U m) ^ ((distinctBlockPairs β).length * N) = tEnd f hf (blockDiscriminantPow L.q U β N) := by
  have h1 := prod_mul_pow (fun p => thM L R p.1 - (L.q : B) • thM L R p.2) (tEnd f hf (prodRangeSucc U m)) (distinctBlockPairs β)
    (fun p _ => g_comm f hf L m R U hU hunit p _)
  simp only [g_mul f hf L m R U hU hunit] at h1
  have h2 : ((distinctBlockPairs β).map fun p => tEnd f hf (clearedThetaProd L.q U m p.1 - (L.q : T) * clearedThetaProd L.q U m p.2)).prod =
      tEnd f hf (((distinctBlockPairs β).map fun p => clearedThetaProd L.q U m p.1 - (L.q : T) * clearedThetaProd L.q U m p.2).prod) := by
    rw [map_list_prod, List.map_map]; rfl
  have hc : Commute (((distinctBlockPairs β).map fun p => thM L R p.1 - (L.q : B) • thM L R p.2).prod)
      (tEnd f hf (prodRangeSucc U m) ^ (distinctBlockPairs β).length) := by
    refine Commute.pow_right (Commute.list_prod_left _ _ fun x hx => ?_) _
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    exact g_comm f hf L m R U hU hunit p _
  rw [blockDiscriminantPow, map_pow, ← h2, ← h1, hc.mul_pow, pow_mul]

include hU hunit in
theorem blockDiscriminantPow_apply_mem_of_prod_mem (N : ℕ) (S : Submodule B M)
    (hS : ∀ x, (((distinctBlockPairs β).map fun p => thM L R p.1 - (L.q : B) • thM L R p.2).prod ^ N) x ∈ S) :
    ∀ x, tEnd f hf (blockDiscriminantPow L.q U β N) x ∈ S := fun x => by
  rw [← deltaB_eq f hf L m R U hU hunit β N, Module.End.mul_apply]
  exact hS _


end one

section two
variable {T : Type} [CommRing T]

theorem blockDiscriminantPow_mem_subring (S : Subring T) (q : ℕ) (U : ℕ → T) {m : ℕ} (β : SymplecticTransfer.Blocks m) (N : ℕ) (h : ∀ k ≤ m, U k ∈ S) : blockDiscriminantPow q U β N ∈ S := by
  refine S.pow_mem (S.list_prod_mem fun x hx => ?_) _
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  exact S.sub_mem (clearedThetaProd_mem S q U m _ p.1.2 h) (S.mul_mem (natCast_mem S q) (clearedThetaProd_mem S q U m _ p.2.2 h))


variable {F : Type} [Field F] (z : T →+* F) (q : ℕ) (U : ℕ → T) (m : ℕ)

theorem map_blockDiscriminantPow_ne_zero (β : SymplecticTransfer.Blocks m) (N : ℕ) (hU : ∀ k ≤ m, z (U k) ≠ 0)
    (hg : ∀ a b : Fin m, a ≠ b → β.blk a = β.blk b → (q : F) ^ (a : ℕ) * z (U ((a : ℕ) + 1)) / z (U (a : ℕ)) ≠
      (q : F) * ((q : F) ^ (b : ℕ) * z (U ((b : ℕ) + 1)) / z (U (b : ℕ)))) : z (blockDiscriminantPow q U β N) ≠ 0 := by
  rw [blockDiscriminantPow, map_pow]
  refine pow_ne_zero _ fun h0 => ?_
  rw [map_list_prod, List.prod_eq_zero_iff, List.map_map] at h0
  obtain ⟨p, hp, hz⟩ := List.mem_map.mp h0
  have hne : p.1 ≠ p.2 ∧ β.blk p.1 = β.blk p.2 := by
    simpa [distinctBlockPairs] using hp
  simp only [Function.comp, map_sub, map_mul, map_natCast, map_clearedThetaProd z q U m hU _ p.1.2, map_clearedThetaProd z q U m hU _ p.2.2] at hz
  have hP := map_prodRangeSucc_ne_zero z U m hU
  apply hg p.1 p.2 hne.1 hne.2
  have : ((q : F) ^ (p.1 : ℕ) * z (U (p.1 + 1)) / z (U p.1) - (q : F) * ((q : F) ^ (p.2 : ℕ) * z (U (p.2 + 1)) /
    z (U p.2))) * z (prodRangeSucc U m) = 0 := by rw [← hz]; ring
  rcases mul_eq_zero.mp this with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h hP

end two

section three
variable {B T M : Type} [CommRing B] [CommRing T] [AddCommGroup M] [Module T M] [Module B M] (φ : B →+* T)
  (hf : ∀ (b : B) (x : M), b • x = φ b • x) {Pl : Type} {K : Pl → Type}
  [∀ v, Field (K v)] (L : ∀ v, DiscretelyValuedFieldData (K v)) (m : ℕ) (Rv : ∀ v, HeckeRingModule (iwahoriSubgroup (L v) m) B M) (U : Pl → ℕ → T)

variable (hU : ∀ v, ∀ k ≤ m, ∀ x, iwahoriOperatorU₂ (L v) (Rv v) k x = U v k • x)
  (hX : ∀ v w, v ≠ w → ∀ f g, GoodK (iwahoriSubgroup (L v) m) f → GoodK (iwahoriSubgroup (L w) m) g →
    Commute ((Rv v).rho f) ((Rv w).rho g))

theorem commute_blockDiscriminantPow (q : ℕ) (V : ℕ → T) (β : SymplecticTransfer.Blocks m) (N : ℕ) (X : Module.End B M)
    (h : ∀ k ≤ m, Commute (tEnd φ hf (V k)) X) : Commute (tEnd φ hf (blockDiscriminantPow q V β N)) X := by
  have hm := blockDiscriminantPow_mem_subring (Subring.comap (tEnd φ hf) (Subring.centralizer {X})) q V β N fun k hk => by
    rw [Subring.mem_comap, Subring.mem_centralizer_iff]
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact (h k hk).eq.symm
  rw [Subring.mem_comap, Subring.mem_centralizer_iff] at hm
  exact (hm X rfl).symm

include hU hX in
theorem locOp_blockDiscriminantPow (β : Pl → SymplecticTransfer.Blocks m) (v : Pl) (q : ℕ) (N : ℕ) :
    LocOp φ hf L m Rv U v (tEnd φ hf (blockDiscriminantPow q (U v) (β v) N)) :=
  ⟨fun w hw g hg => commute_blockDiscriminantPow φ hf m q (U v) (β v) N _ fun k hk => (loc_U φ hf L m Rv U hU hX v k hk).1 w hw g hg,
    fun w _ k _ => tR_comm φ hf _ _⟩

end three

end BlockDiscriminantElement
end SemistableCompatibility
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements SemistableCompatibility.ParahoricLifting ChangeOfWeight.IwahoriSphericalScalar SemistableCompatibility.IwahoriParahoricCosets SemistableCompatibility.BlockDiscriminantElement

noncomputable section
namespace SemistableCompatibility
namespace ParahoricAnnihilationProof

section good
variable {K : Type} [Field K] (L : DiscretelyValuedFieldData K) {m : ℕ} (β : SymplecticTransfer.Blocks m)

theorem goodOneP (A : Type) [CommRing A] : GoodK (iwahoriSubgroup L m) (parahoricIndicator₂ L β A) := by
  classical
  refine ⟨fun a ha b hb x => ?_, ?_⟩
  · have e : a * x * b ∈ blockParahoric L β ↔ x ∈ blockParahoric L β := by
      rw [Subgroup.mul_mem_cancel_right _ (iwahori_par L β hb), Subgroup.mul_mem_cancel_left _ (iwahori_par L β ha)]
    simp only [parahoricIndicator₂, e]
  · let ch : (Fin m → Fin m → Option L.rep) → GL (Fin m) K := fun k =>
      if h : ∃ g ∈ blockParahoric L β, keyT L m g = k then Classical.choose h else 1
    refine ⟨Finset.univ.image ch, fun x hx => ?_⟩
    have hxk : x ∈ blockParahoric L β := by
      by_contra hn
      exact hx (by simp only [parahoricIndicator₂, hn, if_false])
    have hex : ∃ g ∈ blockParahoric L β, keyT L m g = keyT L m x := ⟨x, hxk, rfl⟩
    have hs := Classical.choose_spec hex
    have hch : ch (keyT L m x) = Classical.choose hex := dif_pos hex
    refine ⟨ch (keyT L m x), Finset.mem_image_of_mem _ (Finset.mem_univ _), 1, (iwahoriSubgroup L m).one_mem,
      (ch (keyT L m x))⁻¹ * x, ?_, ?_⟩
    · rw [hch]; exact iwahoriSubgroup_of L m (mem_kmax_of_mem_blockParahoric L β hs.1) (mem_kmax_of_mem_blockParahoric L β hxk) hs.2
    · group

end good


variable {B T M : Type} [CommRing B] [CommRing T] [AddCommGroup M] [Module T M] [Module B M] (φ : B →+* T)
  (hf : ∀ (b : B) (x : M), b • x = φ b • x) {Pl : Type} [DecidableEq Pl] {K : Pl → Type}
  [∀ v, Field (K v)] (L : ∀ v, DiscretelyValuedFieldData (K v)) (m : ℕ) (Rv : ∀ v, HeckeRingModule (iwahoriSubgroup (L v) m) B M) (U : Pl → ℕ → T)
  (Nv : Pl → ℕ) (β : Pl → SymplecticTransfer.Blocks m)

def gSet (S : Finset Pl) (v : Pl) : Module.End B M :=
  if v ∈ S then tEnd φ hf (blockDiscriminantPow (L v).q (U v) (β v) (Nv v)) else (Rv v).rho (parahoricIndicator₂ (L v) (β v) B)

variable (hU : ∀ v, ∀ k ≤ m, ∀ x, iwahoriOperatorU₂ (L v) (Rv v) k x = U v k • x)
  (hX : ∀ v w, v ≠ w → ∀ f g, GoodK (iwahoriSubgroup (L v) m) f → GoodK (iwahoriSubgroup (L w) m) g →
    Commute ((Rv v).rho f) ((Rv w).rho g))

theorem commute_gSet_of_ne (S : Finset Pl) (v w : Pl) (hw : w ≠ v) (X : Module.End B M) (hX' : LocOp φ hf L m Rv U v X) :
    Commute X (gSet φ hf L m Rv U Nv β S w) := by
  unfold gSet
  split_ifs
  · exact (commute_blockDiscriminantPow φ hf m _ (U w) (β w) _ X fun k hk => (hX'.2 w hw k hk).symm).symm
  · exact hX'.1 w hw _ (goodOneP (L w) (β w) B)

include hU hX in
theorem locOp_gSet (S : Finset Pl) (v : Pl) : LocOp φ hf L m Rv U v (gSet φ hf L m Rv U Nv β S v) := by
  unfold gSet
  split_ifs
  · exact locOp_blockDiscriminantPow φ hf L m Rv U hU hX β v _ _
  · exact loc_rho φ hf L m Rv U hU hX v _ (goodOneP (L v) (β v) B)

include hU hX in
theorem step [Fintype Pl] (c : T) (hunit : ∀ v j, IsUnit (iwahoriOperatorU₂ (L v) (Rv v) j))
    (hsp : ∀ v x, tEnd φ hf (blockDiscriminantPow (L v).q (U v) (β v) (Nv v)) x ∈ Submodule.span B {y | ∃ a ∈ Submonoid.closure
      {u | ∃ j ≤ m, u = iwahoriOperatorU₂ (L v) (Rv v) j ∨ u = Ring.inverse (iwahoriOperatorU₂ (L v) (Rv v) j)},
      ∃ x' : M, y = a ((Rv v).rho (parahoricIndicator₂ (L v) (β v) B) x')})
    (S : Finset Pl) (v : Pl) (hv : v ∉ S)
    (h : ∀ x, tEnd φ hf c ((((Finset.univ : Finset Pl).toList).map (gSet φ hf L m Rv U Nv β S)).prod x) = 0) :
    ∀ x, tEnd φ hf c ((((Finset.univ : Finset Pl).toList).map (gSet φ hf L m Rv U Nv β (insert v S))).prod x) = 0 := by
  have hnd : ((Finset.univ : Finset Pl).toList).Nodup := Finset.nodup_toList _
  have hvl : v ∈ (Finset.univ : Finset Pl).toList := Finset.mem_toList.mpr (Finset.mem_univ v)
  have hpull : ∀ S' : Finset Pl, (((Finset.univ : Finset Pl).toList).map (gSet φ hf L m Rv U Nv β S')).prod =
      gSet φ hf L m Rv U Nv β S' v * ((((Finset.univ : Finset Pl).toList).erase v).map (gSet φ hf L m Rv U Nv β S')).prod :=
    fun S' => pull _ v _ hvl hnd fun w _ hw => commute_gSet_of_ne φ hf L m Rv U Nv β S' v w hw _ (locOp_gSet φ hf L m Rv U Nv β hU hX S' v)
  have hR : (((Finset.univ : Finset Pl).toList).erase v).map (gSet φ hf L m Rv U Nv β (insert v S)) =
      (((Finset.univ : Finset Pl).toList).erase v).map (gSet φ hf L m Rv U Nv β S) := List.map_congr_left fun w hw => by
    have hwv : w ≠ v := (hnd.mem_erase_iff.mp hw).1
    simp only [gSet, Finset.mem_insert, hwv, false_or]
  have hg1 : gSet φ hf L m Rv U Nv β S v = (Rv v).rho (parahoricIndicator₂ (L v) (β v) B) := by simp only [gSet, hv, if_false]
  have hg2 : gSet φ hf L m Rv U Nv β (insert v S) v = tEnd φ hf (blockDiscriminantPow (L v).q (U v) (β v) (Nv v)) := by
    simp only [gSet, Finset.mem_insert_self, if_true]
  have hRc : ∀ X, LocOp φ hf L m Rv U v X →
      Commute X ((((Finset.univ : Finset Pl).toList).erase v).map (gSet φ hf L m Rv U Nv β S)).prod := fun X hX' =>
    Commute.list_prod_right _ _ fun y hy => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
      exact commute_gSet_of_ne φ hf L m Rv U Nv β S v w (hnd.mem_erase_iff.mp hw).1 X hX'
  intro x
  rw [hpull, hR, hg2, Module.End.mul_apply]
  refine kill_step _ _ _ _ _ (fun x => ?_) (hsp v) (hRc _ (locOp_blockDiscriminantPow φ hf L m Rv U hU hX β v _ _))
    (hRc _ (loc_rho φ hf L m Rv U hU hX v _ (goodOneP (L v) (β v) B))) ?_ x
  · have := h x
    rwa [hpull, hg1, Module.End.mul_apply] at this
  · rintro s ⟨j, hj, rfl | rfl⟩
    · rw [opUM_eq_tEnd φ hf (L v) m (Rv v) (U v) (hU v) j hj]
      exact (tR_comm φ hf _ _).mul_right (hRc _ (loc_U φ hf L m Rv U hU hX v j hj))
    · refine inv_comm (hunit v j) ?_
      rw [opUM_eq_tEnd φ hf (L v) m (Rv v) (U v) (hU v) j hj]
      exact (tR_comm φ hf _ _).mul_right (hRc _ (loc_U φ hf L m Rv U hU hX v j hj))


theorem parahoricAnnihilation_of_generation (h1 : EichlerShimuraIwahori.IwahoriHeckeStatements.IwahoriHeckeIntertwinerRelations) (h2 : SemistableCompatibility.ParahoricLifting.T.ParahoricTorusGeneration) : SemistableCompatibility.ParahoricComparisonStatements.ParahoricAnnihilation := by
  intro p _ A T M _ _ _ _ _ α hα m Pl _ _ K _ L β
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
  let Nv : Pl → ℕ := fun v => Classical.choose (h2 (K v) (L v) m (β v) _ M (Rv v) (hqB v) (hidx v))
  have hsp : ∀ v x, tEnd (ChangeOfWeight.IwahoriHeckeAction.apM p α hα) hf (blockDiscriminantPow (L v).q (Uv v) (β v) (Nv v)) x ∈ Submodule.span _
      {y | ∃ a ∈ Submonoid.closure {u | ∃ j ≤ m, u = iwahoriOperatorU₂ (L v) (Rv v) j ∨ u = Ring.inverse (iwahoriOperatorU₂ (L v) (Rv v) j)},
        ∃ x' : M, y = a ((Rv v).rho (parahoricIndicator₂ (L v) (β v) _) x')} := fun v =>
    blockDiscriminantPow_apply_mem_of_prod_mem _ hf (L v) m (Rv v) (Uv v) (hU v) (hunit v) (β v) (Nv v) _
      (Classical.choose_spec (h2 (K v) (L v) m (β v) _ M (Rv v) (hqB v) (hidx v)))
  have hall : ∀ S : Finset Pl, ∀ x, tEnd (ChangeOfWeight.IwahoriHeckeAction.apM p α hα) hf c
      ((((Finset.univ : Finset Pl).toList).map (gSet _ hf L m Rv Uv Nv β S)).prod x) = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have e : gSet (ChangeOfWeight.IwahoriHeckeAction.apM p α hα) hf L m Rv Uv Nv β ∅ = fun v => (Rv v).rho (parahoricIndicator₂ (L v) (β v) _) :=
        funext fun v => by simp [gSet]
      rw [e]
      exact hc0
    | insert v S hv ih =>
      exact step _ hf L m Rv Uv Nv β hU hX c hunit hsp S v hv ih
  have e : gSet (ChangeOfWeight.IwahoriHeckeAction.apM p α hα) hf L m Rv Uv Nv β Finset.univ =
      fun v => tEnd (ChangeOfWeight.IwahoriHeckeAction.apM p α hα) hf (blockDiscriminantPow (L v).q (Uv v) (β v) (Nv v)) :=
    funext fun v => by simp [gSet]
  have hk : ∀ x : M, (c * ∏ v, blockDiscriminantPow (L v).q (Uv v) (β v) (Nv v)) • x = 0 := fun x => by
    have := hall Finset.univ x
    have hl : (((Finset.univ : Finset Pl).toList).map fun v =>
        tEnd (ChangeOfWeight.IwahoriHeckeAction.apM p α hα) hf (blockDiscriminantPow (L v).q (Uv v) (β v) (Nv v))).prod =
        tEnd (ChangeOfWeight.IwahoriHeckeAction.apM p α hα) hf ((((Finset.univ : Finset Pl).toList).map fun v =>
          blockDiscriminantPow (L v).q (Uv v) (β v) (Nv v)).prod) := by
      rw [map_list_prod, List.map_map]; rfl
    rw [e, hl, Finset.prod_map_toList, tR_apply, tR_apply] at this
    rw [mul_smul]
    exact this
  have h0 := hz _ hk
  rw [map_mul, map_prod] at h0
  rcases mul_eq_zero.mp h0 with h | h
  · exact h
  · exact absurd h (Finset.prod_ne_zero_iff.mpr fun v _ => map_blockDiscriminantPow_ne_zero z (L v).q (Uv v) m (β v) (Nv v) (hzU v) (hgen v))

end ParahoricAnnihilationProof
end SemistableCompatibility
end
end
