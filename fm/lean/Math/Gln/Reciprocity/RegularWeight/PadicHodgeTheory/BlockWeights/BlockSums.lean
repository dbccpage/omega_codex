import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.HodgeTateWeights
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.SymmetricPowerStatements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.BlockWeights.ProductInductionLaws
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
section

open scoped NumberField Pointwise Matrix TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink TensorProductLifting PadicHodge

noncomputable section
namespace DeRhamReciprocity.F
namespace BlockSumFinrank
variable {p : ℕ} [Fact p.Prime] {n N : ℕ} {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Γ p)}

def bk {A : Type} [CommRing A] (e : Fin n × I ≃ Fin N) :
    (I → Matrix (Fin n) (Fin n) A) →+* Matrix (Fin N) (Fin N) A :=
  (Matrix.reindexRingEquiv A e).toRingHom.comp (Matrix.blockDiagonalRingHom _ _ A)

theorem blockSum_map₂ {A B : Type} [CommRing A] [CommRing B] (e : Fin n × I ≃ Fin N) (f : A → B) (h : f 0 = 0)
    (M : I → Matrix (Fin n) (Fin n) A) : (bk e M).map f = bk e fun i => (M i).map f :=
  congrArg (Matrix.reindex _ _) (Matrix.blockDiagonal_map M f h)

theorem blockSum_mulVec_apply {A : Type} [CommRing A] (e : Fin n × I ≃ Fin N) (M : I → Matrix (Fin n) (Fin n) A)
    (x) (a i) : (bk e M *ᵥ x) (e (a, i)) = (M i *ᵥ fun b => x (e (b, i))) a := by
  have : ∀ q, bk e M (e (a, i)) (e q) = Matrix.blockDiagonal M (a, i) q :=
    fun q => congrArg₂ (Matrix.blockDiagonal M) (e.symm_apply_apply _) (e.symm_apply_apply q)
  simp only [Matrix.mulVec, dotProduct, ← e.sum_comp, this]
  simp [Fintype.sum_prod_type, Matrix.blockDiagonal_apply]

theorem finrank_pi_le_sum {K : Type} [Field K] (V : I → Type) [∀ i, AddCommGroup (V i)]
    [∀ i, Module K (V i)] : Module.finrank K (∀ i, V i) ≤ ∑ i, Module.finrank K (V i) := by
  by_cases f : Module.Finite K (∀ i, V i)
  · have := fun i => Module.Finite.of_surjective (LinearMap.proj (R := K) (φ := V) i)
      (Function.surjective_eval i)
    exact (Module.finrank_pi_fintype K).le
  · rw [Module.finrank_of_not_finite f]; exact Nat.zero_le _

theorem finrank_le_sum_of_blocks {K T : Type} [Field K] [AddCommGroup T] [Module K T] (e : Fin n × I ≃ Fin N)
    (S : Submodule K (Fin N → T)) (V : I → Submodule K (Fin n → T))
    (mem : ∀ x, x ∈ S ↔ ∀ i, (fun b => x (e (b, i))) ∈ V i) :
    Module.finrank K S ≤ ∑ i, Module.finrank K (V i) := by
  let E : S ≃ₗ[K] ∀ i, V i :=
    { toFun := fun x i => ⟨_, (mem x).1 x.2 i⟩
      invFun := fun y => ⟨(fun q : Fin n × I => (y q.2).1 q.1) ∘ e.symm,
        (mem _).2 fun i => (funext fun b => congrArg (fun q : Fin n × I => (y q.2).1 q.1)
          (e.symm_apply_apply (b, i)) : _ = (y i).1).symm ▸ (y i).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => Subtype.ext (funext fun l => congrArg x.1 (e.apply_symm_apply l))
      right_inv := fun y => funext fun i => Subtype.ext (funext fun b =>
        congrArg (fun q : Fin n × I => (y q.2).1 q.1) (e.symm_apply_apply (b, i))) }
  exact E.finrank_eq.trans_le (finrank_pi_le_sum _)

end BlockSumFinrank
end DeRhamReciprocity.F
end
end
section

open scoped NumberField Pointwise Matrix TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink TensorProductLifting PadicHodge

noncomputable section
namespace DeRhamReciprocity.F
namespace BlockSumCrystalline
open BlockSumFinrank
variable {p : ℕ} [Fact p.Prime] {n N : ℕ} {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Γ p)}

theorem isRepL_blockSum (e : Fin n × I ≃ Fin N) {ρ : I → LRep p n} {τ : LRep p N}
    (he : ∀ g ∈ H, (τ g).val = bk e fun i => (ρ i g).val) (h : ∀ i, IsRepL H (ρ i)) (i₀ : I) :
    IsRepL H τ := by
  refine ⟨(h i₀).1, fun a ha b hb => Units.ext ?_, ?_⟩
  · rw [Units.val_mul, he _ (mul_mem ha hb), he a ha, he b hb, ← map_mul]
    exact congrArg (bk e) (funext fun i => congrArg Units.val ((h i).2.1 a ha b hb))
  · refine ContinuousOn.congr ?_ fun g hg => he g hg
    exact (continuous_id.matrix_blockDiagonal.matrix_reindex _ _).comp_continuousOn
      (continuousOn_pi.2 fun i => (h i).2.2)

theorem admissible_blockSum {R B : Type} [CommRing R] [CommRing B] [Algebra R (Qp p)] [Algebra R B]
    (σ' : Γ p → B →ₐ[R] B) (e : Fin n × I ≃ Fin N) {ρ : I → LRep p n} {τ : LRep p N}
    (he : ∀ g ∈ H, (τ g).val = bk e fun i => (ρ i g).val) (h : ∀ i, Adm σ' H (ρ i)) :
    Adm σ' H τ := by
  choose W hW using h
  refine ⟨Units.map (bk e).toMonoidHom (MulEquiv.piUnits.symm W), fun g hg => ?_⟩
  change act _ _ _ (bk e fun i => (W i).val) = bk e fun i => (W i).val
  rw [act, he g hg, blockSum_map₂ _ _ (map_zero _), blockSum_map₂ _ _ (map_zero _), ← map_mul]
  exact congrArg (bk e) (funext fun i => hW i g hg)

theorem crystalline_blockSum (e : Fin n × I ≃ Fin N) {ρ : I → LRep p n} {τ : LRep p N}
    (he : ∀ g ∈ H, (τ g).val = bk e fun i => (ρ i g).val) (h : ∀ i, Crys H (ρ i)) (i₀ : I) :
    Crys H τ :=
  ⟨isRepL_blockSum e he (fun i => (h i).1) i₀, admissible_blockSum _ e he fun i => (h i).2⟩

theorem deRham_hodgeTate_blockSum (hL : T.HodgeTateDeRhamProperties p) (e : Fin n × I ≃ Fin N) {ρ : I → LRep p n} {τ : LRep p N}
    (he : ∀ g ∈ H, (τ g).val = bk e fun i => (ρ i g).val) (h : ∀ i, DeR H (ρ i)) (i₀ : I) :
    DeR H τ ∧ ∀ γ (M : I → Multiset ℤ), (∀ i, HasHT H (ρ i) γ (M i)) → HasHT H τ γ (∑ i, M i) := by
  have dτ : DeR H τ := ⟨isRepL_blockSum e he (fun i => (h i).1) i₀, admissible_blockSum _ e he fun i => (h i).2⟩
  refine ⟨dτ, fun γ M hM => ?_⟩
  obtain ⟨M', c, w⟩ := (hL.hodgeTateOfDeRham _ _ _ dτ).2 γ
  suffices M' = ∑ i, M i from this ▸ w
  have hN : N = n * Fintype.card I := by
    simpa using (Fintype.card_congr e).symm
  refine Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.2 fun a => ?_) (by
    rw [c, Multiset.card_sum, hN]
    simp [fun i => (hM i).card (hL.hodgeTateOfDeRham _ _ _ (h i)), mul_comm])
  have mem : ∀ x, x ∈ HodgeTateSpace H τ γ a ↔ ∀ i, (fun b => x (e (b, i))) ∈ HodgeTateSpace H (ρ i) γ a :=
    fun x => by
      refine ⟨fun hx i => ⟨fun g hg => funext fun b => ?_, fun c hc l => hx.2 c hc _⟩,
        fun hx => ⟨fun g hg => funext fun l => ?_, fun c hc l => ?_⟩⟩
      · have := congrFun (hx.1 g hg) (e (b, i))
        rwa [he g hg, blockSum_map₂ _ _ (map_zero _), Pi.smul_apply, blockSum_mulVec_apply] at this
      · obtain ⟨⟨b, i⟩, rfl⟩ := e.surjective l
        rw [he g hg, blockSum_map₂ _ _ (map_zero _), Pi.smul_apply, blockSum_mulVec_apply]
        exact congrFun ((hx i).1 g hg) b
      · obtain ⟨⟨b, i⟩, rfl⟩ := e.surjective l
        exact (hx i).2 c hc b
  rw [w a, Multiset.count_sum']
  exact (finrank_le_sum_of_blocks e _ _ mem).trans (Finset.sum_congr rfl fun i _ => hM i a).ge

end BlockSumCrystalline
end DeRhamReciprocity.F
end
end
section

open scoped NumberField Pointwise Matrix TensorProduct Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink TensorProductLifting PadicHodge

noncomputable section
namespace DeRhamReciprocity.F
namespace InducedBlockDecomposition
open BlockSumFinrank
variable {p : ℕ} [Fact p.Prime] {N d : ℕ} {I : Type} [Fintype I] {L M : Fld} {σ : I → G}
  {e : Fin N ≃ I × Fin d} {Z : Rep d (Ol p)} {B : Rep N (Ol p)}

def eP (e : Fin N ≃ I × Fin d) : Fin d × I ≃ Fin N := (Equiv.prodComm _ _).trans e.symm

theorem gen_val {m : ℕ} (ρ : Rep m (Ol p)) (g : G) (a b : Fin m) :
    (gen ρ g).val a b = algebraMap (Ol p) (Ql p) ((ρ g).val a b) := rfl

theorem cosetRepresentative_index_eq (hR : IsCosetRepresentativeSystem L M σ) {g : G} (hs : ∀ i, (σ i)⁻¹ * g * σ i ∈ Gal M) (a b : I)
    (h : (σ a)⁻¹ * g * σ b ∈ Gal M) : a = b := by
  have h1 : (σ a)⁻¹ * σ b ∈ Gal M := by
    have q : (σ a)⁻¹ * σ b = ((σ a)⁻¹ * g * σ b) * ((σ b)⁻¹ * g * σ b)⁻¹ := by group
    rw [q]; exact mul_mem h (inv_mem (hs b))
  obtain ⟨i, -, u⟩ := hR.2 (σ b) (hR.1 b)
  exact (u a h1).trans (u b (show (σ b)⁻¹ * σ b ∈ Gal M by rw [inv_mul_cancel]; exact one_mem _)).symm

theorem blk_eq (hR : IsCosetRepresentativeSystem L M σ) (hI : IsInducedInBasis L M σ e Z B) {g : G} (hg : g ∈ Gal L)
    (hs : ∀ i, (σ i)⁻¹ * g * σ i ∈ Gal M) :
    (gen B g).val = bk (eP e) fun i => (gen Z ((σ i)⁻¹ * g * σ i)).val := by
  ext s t
  have bv : ∀ (Q : I → Matrix (Fin d) (Fin d) (Ql p)), bk (eP e) Q s t =
      Matrix.blockDiagonal Q ((eP e).symm s) ((eP e).symm t) := fun _ => rfl
  have es : ∀ u, (eP e).symm u = ((e u).2, (e u).1) := fun _ => rfl
  rw [gen_val, hI g hg s t, bv, es, es, Matrix.blockDiagonal_apply]
  by_cases h : (e s).1 = (e t).1
  · simp only [h, if_true]
    rw [if_pos (hs _), gen_val]
  · rw [if_neg (fun m => h (cosetRepresentative_index_eq hR hs _ _ m)), if_neg h, map_zero]

end InducedBlockDecomposition
end DeRhamReciprocity.F
end
end
section

open scoped NumberField Pointwise Matrix TensorProduct Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink TensorProductLifting PadicHodge

noncomputable section
namespace DeRhamReciprocity.F
namespace InductionPotentiallyCrystalline
open BlockSumFinrank
variable {p : ℕ} [Fact p.Prime] {N d : ℕ} {I : Type} [Fintype I] {L M : Fld} {σ : I → G}
  {e : Fin N ≃ I × Fin d} {Z : Rep d (Ol p)} {B : Rep N (Ol p)} {ν : LocalLiftingRing.HodgeTateWeightFamily p}

theorem loc_ex (hL : T.HodgeTateDeRhamProperties p) [FiniteDimensional ℚ L] [FiniteDimensional ℚ M] (hR : IsCosetRepresentativeSystem L M σ)
    (hI : IsInducedInBasis L M σ e Z B) (hZ : IsPotCrystallineWithWeights M ν Z) {P : Ideal Zb} {j : Qb →+* Qp p} (hj : Ind j P) (i₀ : I) :
    ∃ H : Subgroup (Γ p), IsOpen (H : Set (Γ p)) ∧ H ≤ localGaloisComap j L P ∧ Crys H (localPullbackRep j B) ∧
      DeR H (localPullbackRep j B) ∧ HasHT H (localPullbackRep j B) 1 (inducedWeights σ ν j) := by
  choose Q hQ using fun i => exists_P (j.comp (σ i : Qb →+* Qb))
  have pc := fun i => hZ (Q i) (hQ i).max (Ind.mem (hQ i))
  choose K hMK fdK cK using fun i => (pc i).1
  let H : Subgroup (Γ p) := localGaloisComap j L P ⊓ ⨅ i, localGaloisComap (j.comp (σ i : Qb →+* Qb)) (K i) (Q i)
  have oH : IsOpen (H : Set (Γ p)) := by
    rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact (isOpen_localGaloisSubgroup hj L).inter (isOpen_iInter_of_finite fun i => by
      have := fdK i; exact isOpen_localGaloisSubgroup (hQ i) (K i))
  have hH1 : H ≤ localGaloisComap j L P := inf_le_left
  have hH2 : ∀ i, H ≤ localGaloisComap (j.comp (σ i : Qb →+* Qb)) (K i) (Q i) :=
    fun i => inf_le_right.trans (iInf_le _ i)
  have hH3 : ∀ i, H ≤ localGaloisComap (j.comp (σ i : Qb →+* Qb)) M (Q i) :=
    fun i => (hH2 i).trans (Subgroup.comap_mono (loc_mono (hMK i)))
  have blk : ∀ γ ∈ H, (localPullbackRep j B γ).val =
      bk (InducedBlockDecomposition.eP e) fun i => (localPullbackRep (j.comp (σ i : Qb →+* Qb)) Z γ).val := fun γ hγ => by
    have g1 : res j γ ∈ Gal L := (mem_localGaloisSubgroup_iff hj).1 (hH1 hγ)
    have gs : ∀ i, (σ i)⁻¹ * res j γ * σ i ∈ Gal M := fun i => by
      have := (hH3 i hγ).2
      rwa [res_comp] at this
    show (gen B (res j γ)).val = bk _ fun i => (gen Z (res (j.comp (σ i : Qb →+* Qb)) γ)).val
    simp only [res_comp]
    exact InducedBlockDecomposition.blk_eq hR hI g1 gs
  have cr : ∀ i, Crys H (localPullbackRep (j.comp (σ i : Qb →+* Qb)) Z) := fun i =>
    (local_properties_restrict_iso hL oH (hH2 i) (X := 1) (by simp)).1 ((cK i).2 _ (hQ i))
  have dr := fun i => (pc i).2.2 _ (hQ i)
  have rl := fun i => local_properties_restrict_iso hL oH (hH3 i) (X := 1) (ρ := localPullbackRep (j.comp (σ i : Qb →+* Qb)) Z)
    (ρ' := localPullbackRep (j.comp (σ i : Qb →+* Qb)) Z) (by simp)
  have sm := BlockSumCrystalline.deRham_hodgeTate_blockSum hL (InducedBlockDecomposition.eP e) blk (fun i => (rl i).2.2.1 (dr i).1) i₀
  exact ⟨H, oH, hH1, BlockSumCrystalline.crystalline_blockSum (InducedBlockDecomposition.eP e) blk cr i₀, sm.1,
    sm.2 1 _ fun i => (((rl i).2.2.2.1 (hL.hodgeTateOfDeRham _ _ _ (dr i).1)).2 1 _).1 (dr i).2⟩

theorem isPotCrystallineWithWeights_ind (hL : T.HodgeTateDeRhamProperties p) (fL : FiniteDimensional ℚ L) (fM : FiniteDimensional ℚ M)
    (hR : IsCosetRepresentativeSystem L M σ) (hI : IsInducedInBasis L M σ e Z B) (hB : IsRep (Gal L) B) (hZ : IsPotCrystallineWithWeights M ν Z) :
    IsPotCrystallineWithWeights L (inducedWeights σ ν) B := by
  intro P hP hp
  obtain ⟨i₀⟩ : Nonempty I := ⟨(hR.2 1 (one_mem _)).choose⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨j, hj⟩ := exists_ind hP hp
    obtain ⟨H, -, -, c, -⟩ := loc_ex hL hR hI hZ hj i₀
    exact exists_finite_cris_of_crys_pullL hL hj c
  · refine dR_of_forall_deR_hasHT ⟨fL, hP, hp⟩ fun j hj => ?_
    obtain ⟨H, oH, le, -, dH, hH⟩ := loc_ex hL hR hI hZ hj i₀
    have rB : IsRepL (localGaloisComap j L P) (localPullbackRep j B) := ((trans p).rep N P j L B hj fL).1
      ⟨fun a ha b hb => hB.1 a ha.2 b hb.2, hB.2.mono fun g hg => hg.2⟩
    have ds := hL.desc N _ _ _ le rB
    have ht := (local_properties_restrict_iso hL oH le (ρ := localPullbackRep j B) (ρ' := localPullbackRep j B) (X := 1) (by simp)).2.2.2.1
      (ds.2 (hL.hodgeTateOfDeRham _ _ _ dH))
    exact ⟨ds.1 dH, (ht.2 1 _).2 hH⟩

end InductionPotentiallyCrystalline
end DeRhamReciprocity.F
end
end
section

namespace DeRhamReciprocity.F
namespace ProductCrystallineReduction

theorem inductionPotCrystalline_holds : InductionPotCrystalline := by
  intro p N d _ L M I _ σ e ν Z B fL fM _ hR hI _ hB hZ
  exact InductionPotentiallyCrystalline.isPotCrystallineWithWeights_ind (PadicHodge.local_admissibility_laws p) fL fM hR hI hB hZ

end ProductCrystallineReduction
end DeRhamReciprocity.F

end
