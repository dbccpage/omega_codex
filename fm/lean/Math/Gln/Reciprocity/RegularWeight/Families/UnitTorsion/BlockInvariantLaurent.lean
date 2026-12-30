import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.MonomialModuleExistence
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.ScalarComposite
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.Statements
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace BlockInvariantLaurentImage
def spl (m : ℕ) : Fin (2 * m) ≃ Fin m ⊕ Fin m := (finCongr (two_mul m)).trans finSumFinEquiv.symm

theorem spl_false (m : ℕ) (a : Fin m) : (spl m).symm (.inl a) = posB m false a := by
  ext; simp [spl, posB]

theorem spl_true (m : ℕ) (a : Fin m) : (spl m).symm (.inr a) = posB m true a := by
  ext; simp [spl, posB, add_comm]

theorem posB_cases (m : ℕ) (x : Fin (2 * m)) : ∃ b a, x = posB m b a := by
  rcases h : spl m x with a | a
  · exact ⟨false, a, by rw [← spl_false, ← h, Equiv.symm_apply_apply]⟩
  · exact ⟨true, a, by rw [← spl_true, ← h, Equiv.symm_apply_apply]⟩

theorem mem_firstBlock_iff_lt (m : ℕ) (x : Fin (2 * m)) : x ∈ firstBlock m ↔ x.val < m := by
  unfold firstBlock
  constructor
  · intro h
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 h
    simp [posB]
  · intro h
    exact Finset.mem_image.2 ⟨⟨x.val, h⟩, Finset.mem_univ _, by ext; simp [posB]⟩

section
variable [Rank] {q : ℕ}
def lift (w₂ : NormFunctor.WQ (q + q) Rank.r) : NormFunctor.WQ q (2 * Rank.r) := fun i =>
  ((spl Rank.r).trans (Equiv.sumCongr (w₂ (Fin.castAdd q i))
    ((Fin.revPerm.trans (w₂ (Fin.natAdd q i))).trans Fin.revPerm))).trans (spl Rank.r).symm

theorem lift_false (w₂ : NormFunctor.WQ (q + q) Rank.r) (i : Fin q) (a : Fin Rank.r) :
    lift w₂ i (posB _ false a) = posB _ false (w₂ (Fin.castAdd q i) a) := by
  rw [← spl_false, ← spl_false]; simp [lift]

theorem lift_true (w₂ : NormFunctor.WQ (q + q) Rank.r) (i : Fin q) (a : Fin Rank.r) :
    lift w₂ i (posB _ true a) = posB _ true ((w₂ (Fin.natAdd q i) a.rev).rev) := by
  rw [← spl_true, ← spl_true]; simp [lift]

theorem lift_adm (w₂ : NormFunctor.WQ (q + q) Rank.r) :
    ∀ i x, ((lift w₂ • ((i, x) : PlaceRankIndex q (2 * Rank.r))).2 ∈ firstBlock Rank.r ↔ x ∈ firstBlock Rank.r) := by
  intro i x
  obtain ⟨b, a, rfl⟩ := posB_cases _ x
  show lift w₂ i (posB _ b a) ∈ firstBlock Rank.r ↔ _
  cases b
  · rw [lift_false, mem_firstBlock_iff_lt, mem_firstBlock_iff_lt]; simp [posB]
  · rw [lift_true, mem_firstBlock_iff_lt, mem_firstBlock_iff_lt]; simp [posB]
end

section
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {S : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L} {Λ₂ : AuxiliaryLocalData L l (q + q) U} {𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)}
  {𝒬₂ : GlobalLevelData Λ₂ Rank.r (GLa L Rank.r)} {twistedPlaceIndex : ∀ n, 𝒬t.I n → Pl L × ℕ} {ix₂ : ∀ n, 𝒬₂.I n → Pl L × ℕ × Bool}
  {A : Type} [CommRing A] {J : Ideal A} {ρ : ∀ n, 𝒬t.R J n →+* 𝒬₂.R J n}

theorem t_smul (n : ℕ) (w : NormFunctor.WQ (q + q) Rank.r) (z : PlaceRankIndex (q + q) Rank.r) :
    Units.map (MulSemiringAction.toRingHom (NormFunctor.WQ (q + q) Rank.r) (𝒬₂.R J n) w).toMonoidHom (𝒬₂.t J n z) = 𝒬₂.t J n (w • z) :=
  Units.ext (NormFunctor.DiamondLaurentRing.smul_t (NormFunctor.WQ (q + q) Rank.r) w z)

theorem unit_t (hR : IsRho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J ρ) (n : ℕ) (w₂ : NormFunctor.WQ (q + q) Rank.r) (z : PlaceRankIndex q (2 * Rank.r)) :
    Units.map (ρ n).toMonoidHom (𝒬t.t J n (lift w₂ • z)) =
      Units.map (MulSemiringAction.toRingHom (NormFunctor.WQ (q + q) Rank.r) (𝒬₂.R J n) w₂).toMonoidHom
        (Units.map (ρ n).toMonoidHom (𝒬t.t J n z)) := by
  obtain ⟨i, x⟩ := z
  obtain ⟨b, a, rfl⟩ := posB_cases _ x
  cases b
  · have e1 : lift w₂ • ((i, posB _ false a) : PlaceRankIndex q (2 * Rank.r)) = (i, posB _ false (w₂ (Fin.castAdd q i) a)) := by
      show (i, lift w₂ i (posB _ false a)) = _
      rw [lift_false]
    have h1 : ∀ a', Units.map (ρ n).toMonoidHom (𝒬t.t J n (i, posB _ false a')) = 𝒬₂.t J n (Fin.castAdd q i, a') :=
      fun a' => Units.ext (hR.fst n i a').2
    rw [e1, h1, h1, t_smul]
    rfl
  · have e1 : lift w₂ • ((i, posB _ true a) : PlaceRankIndex q (2 * Rank.r)) = (i, posB _ true ((w₂ (Fin.natAdd q i) a.rev).rev)) := by
      show (i, lift w₂ i (posB _ true a)) = _
      rw [lift_true]
    have h1 : ∀ a', Units.map (ρ n).toMonoidHom (𝒬t.t J n (i, posB _ true a')) = (𝒬₂.t J n (Fin.natAdd q i, a'.rev))⁻¹ :=
      fun a' => Units.ext (Units.inv_eq_of_mul_eq_one_left (hR.snd n i a').2).symm
    rw [e1, h1, h1, map_inv, t_smul, Fin.rev_rev]
    rfl

theorem rho_laurent_mapDomain_eq_smul (hR : IsRho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J ρ) (n : ℕ) (w₂ : NormFunctor.WQ (q + q) Rank.r) {O : Type} [CommRing O] [Algebra O A]
    (x : LaurentRingAtQ O q (2 * Rank.r)) : ρ n (𝒬t.laurentToHecke J n (AddMonoidAlgebra.mapDomain (fun e y => e ((lift w₂)⁻¹ • y)) x)) = w₂ • ρ n (𝒬t.laurentToHecke J n x) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [AddMonoidAlgebra.mapDomain_add, map_add, map_add, hx, hy, map_add, map_add, smul_add]
  | single e o =>
    rw [AddMonoidAlgebra.mapDomain_single, PackageSwapEquivalence.laurent_single_eq_mul_prod_zpow₂, PackageSwapEquivalence.laurent_single_eq_mul_prod_zpow₂, map_mul, map_mul,
      smul_mul', hR.o, PackageSwapEquivalence.o_fix]
    congr 1
    have key : Units.map (ρ n).toMonoidHom (∏ z, 𝒬t.t J n z ^ e ((lift w₂)⁻¹ • z)) =
        Units.map (MulSemiringAction.toRingHom (NormFunctor.WQ (q + q) Rank.r) (𝒬₂.R J n) w₂).toMonoidHom
          (Units.map (ρ n).toMonoidHom (∏ z, 𝒬t.t J n z ^ e z)) := by
      rw [map_prod, map_prod, map_prod, ← Equiv.prod_comp (MulAction.toPerm (lift w₂))]
      simp only [map_zpow, MulAction.toPerm_apply, inv_smul_smul, unit_t hR]
    exact congrArg Units.val key
end

theorem fix [Rank] {L : Fld} [NumberField L] [IsCMField L] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
    {S : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L} {Λ₂ : AuxiliaryLocalData L l (q + q) U} {𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)}
    {𝒬₂ : GlobalLevelData Λ₂ Rank.r (GLa L Rank.r)} {twistedPlaceIndex : ∀ n, 𝒬t.I n → Pl L × ℕ} {ix₂ : ∀ n, 𝒬₂.I n → Pl L × ℕ × Bool}
    {A : Type} [CommRing A] {J : Ideal A} {ρ : ∀ n, 𝒬t.R J n →+* 𝒬₂.R J n} (hR : IsRho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J ρ) (n : ℕ)
    {O : Type} [CommRing O] [Algebra O A] {x : LaurentRingAtQ O q (2 * Rank.r)} (hx : BlkInv (firstBlock Rank.r) x) :
    ∃ y : 𝒬₂.WeylInvariantLevelRing J n, InvariantRing.val _ _ y = ρ n (𝒬t.laurentToHecke J n x) :=
  ⟨⟨ρ n (𝒬t.laurentToHecke J n x), fun w₂ => by
    rw [← rho_laurent_mapDomain_eq_smul hR n w₂, hx (lift w₂) (lift_adm w₂)]⟩, rfl⟩
end BlockInvariantLaurentImage
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace BlockProductUnitIdentity
open CentralUnitOperatorDefs
theorem posB_inj (m : ℕ) (b : Bool) : Function.Injective (posB m b) := by
  intro x y h
  cases b <;> simp [posB, Fin.ext_iff] at h <;> exact Fin.ext h

theorem compl_firstBlock (m : ℕ) : (firstBlock m)ᶜ = Finset.univ.image (posB m true) := by
  ext x
  rw [Finset.mem_compl, BlockInvariantLaurentImage.mem_firstBlock_iff_lt, Finset.mem_image]
  constructor
  · intro h
    exact ⟨⟨x.val - m, by omega⟩, Finset.mem_univ _, by ext; simp [posB]; omega⟩
  · rintro ⟨a, -, rfl⟩
    simp [posB]

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} (Z : TwistedFamilyData F)
def BlockProduct (n : ℕ) (i : Fin q) (b : Bool) : LaurentRingAtQ (OE E) q (2 * Rank.r) :=
  ∏ a ∈ (if b then firstBlock Rank.r else (firstBlock Rank.r)ᶜ), (1 + algebraMap _ _ F.ϖ * Z.ct n (i, a) 0)

theorem P_eq (n : ℕ) (z : PlaceRankIndex q (2 * Rank.r)) :
    F.𝒬t.P F.I (fun _ : Fin 1 => F.ϖ) Z.ct n z = F.𝒬t.laurentToHecke F.I n (algebraMap _ _ F.ϖ * Z.ct n z 0) := by
  unfold GlobalLevelData.P
  rw [Fin.sum_univ_one, map_mul]
  congr 1
  have h := PackageSwapEquivalence.laurent_single_eq_mul_prod_zpow₂ F.𝒬t F.I (O := OE E) n 0 F.ϖ
  simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, Units.val_one, mul_one] at h
  exact h.symm

variable [IsDiscreteValuationRing (OE E)]
theorem X_eq (hZ : Z.Ok) (n : ℕ) (i : Fin q) :
    ∏ a : Fin Rank.r, (1 + F.𝒬₂.P F.I (fun _ : Fin 1 => F.ϖ) Z.c₂ n (Fin.castAdd q i, a)) =
      Z.ρ n (F.𝒬t.laurentToHecke F.I n (BlockProduct Z n i true)) := by
  rw [BlockProduct, if_pos rfl, firstBlock, Finset.prod_image (fun x _ y _ h => posB_inj _ false h), map_prod, map_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [(hZ.rhoP n i a).1, map_add, map_one, map_add, map_one, P_eq]

theorem Y_eq (hZ : Z.Ok) (n : ℕ) (i : Fin q) :
    (∏ a : Fin Rank.r, (1 + F.𝒬₂.P F.I (fun _ : Fin 1 => F.ϖ) Z.c₂ n (Fin.natAdd q i, a))) *
      Z.ρ n (F.𝒬t.laurentToHecke F.I n (BlockProduct Z n i false)) = 1 := by
  rw [BlockProduct, if_neg (by simp), compl_firstBlock, Finset.prod_image (fun x _ y _ h => posB_inj _ true h), map_prod, map_prod,
    ← Equiv.prod_comp Fin.revPerm (fun a => 1 + F.𝒬₂.P F.I (fun _ : Fin 1 => F.ϖ) Z.c₂ n (Fin.natAdd q i, a)),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun a _ => ?_
  rw [Fin.revPerm_apply, map_add, map_one, map_add, map_one, ← P_eq]
  exact (hZ.rhoP n i a).2

theorem key (hZ : Z.Ok) (β : Fin (q + q) → ℤ) (n : ℕ) (c' : F.𝒬₂.WeylInvariantLevelRing F.I n) (hb : IsInvariantUnitProduct Z β n c') :
    ∃ x y : Fin q → (F.𝒬₂.R F.I n)ˣ, (∀ i, (x i : F.𝒬₂.R F.I n) = Z.ρ n (F.𝒬t.laurentToHecke F.I n (BlockProduct Z n i true))) ∧
      (∀ i, (y i : F.𝒬₂.R F.I n) = Z.ρ n (F.𝒬t.laurentToHecke F.I n (BlockProduct Z n i false))) ∧
      InvariantRing.val _ _ c' = ((∏ i, x i ^ β (Fin.castAdd q i) * (y i)⁻¹ ^ β (Fin.natAdd q i) : (F.𝒬₂.R F.I n)ˣ) : F.𝒬₂.R F.I n) := by
  obtain ⟨v, hv, hc⟩ := hb
  refine ⟨fun i => ∏ a, v (Fin.castAdd q i, a), fun i => (∏ a, v (Fin.natAdd q i, a))⁻¹, fun i => ?_, fun i => ?_, ?_⟩
  · rw [Units.coe_prod]
    simp only [hv]
    exact X_eq Z hZ n i
  · refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [Units.coe_prod]
    simp only [hv]
    exact Y_eq Z hZ n i
  · rw [hc, Fintype.prod_prod_type]
    simp only [Finset.prod_zpow, inv_inv]
    rw [Fin.prod_univ_add, ← Finset.prod_mul_distrib]
end
end BlockProductUnitIdentity
end Classicality
end
end
section

open scoped Classical
noncomputable section
namespace Classicality
namespace BlockInvariantUnits
section
variable {R W : Type} [CommRing R] [Group W] [MulSemiringAction W R]
theorem inv_fix (a : InvariantRing R W) (u : Rˣ) (h : InvariantRing.val _ _ a = u) (w : W) : w • ((u⁻¹ : Rˣ) : R) = ((u⁻¹ : Rˣ) : R) := by
  symm
  refine Units.inv_eq_of_mul_eq_one_right ?_
  have hu : w • (u : R) = u := by rw [← h]; exact a.2 w
  rw [← hu, ← smul_mul', Units.mul_inv, smul_one]

def invariantUnit (a : InvariantRing R W) (u : Rˣ) (h : InvariantRing.val _ _ a = u) : (InvariantRing R W)ˣ where
  val := a
  inv := ⟨((u⁻¹ : Rˣ) : R), fun w => inv_fix a u h w⟩
  val_inv := Subtype.ext (by
    show InvariantRing.val _ _ a * ((u⁻¹ : Rˣ) : R) = 1
    rw [h, Units.mul_inv])
  inv_val := Subtype.ext (by
    show ((u⁻¹ : Rˣ) : R) * InvariantRing.val _ _ a = 1
    rw [h, Units.inv_mul])

theorem val_invariantUnit (a : InvariantRing R W) (u : Rˣ) (h : InvariantRing.val _ _ a = u) : ((invariantUnit a u h : (InvariantRing R W)ˣ) : InvariantRing R W) = a := rfl
end

theorem congr_prod {V : Type} [CommRing V] (I : Ideal V) {ι : Type} [Fintype ι] (c : V) (α γ z : ι → Vˣ) (bc bn : ι → ℤ)
    (hc : c = ((∏ i, α i ^ bc i * (γ i)⁻¹ ^ bn i : Vˣ) : V)) (hα : ∀ i, (α i : V) - z i ∈ I) (hγ : ∀ i, (γ i : V) - 1 ∈ I) :
    c - ((∏ i, z i ^ bc i : Vˣ) : V) ∈ I := by
  rw [← Ideal.Quotient.eq, hc]
  have e : ∀ u : Vˣ, Ideal.Quotient.mk I (u : V) = ((Units.map (Ideal.Quotient.mk I).toMonoidHom u : (V ⧸ I)ˣ) : V ⧸ I) :=
    fun u => rfl
  have ha : ∀ i, Units.map (Ideal.Quotient.mk I).toMonoidHom (α i) = Units.map (Ideal.Quotient.mk I).toMonoidHom (z i) :=
    fun i => Units.ext (Ideal.Quotient.eq.2 (hα i))
  have hg : ∀ i, Units.map (Ideal.Quotient.mk I).toMonoidHom (γ i) = 1 :=
    fun i => Units.ext (by
      show Ideal.Quotient.mk I (γ i : V) = Ideal.Quotient.mk I 1
      exact Ideal.Quotient.eq.2 (hγ i))
  rw [e, e, map_prod, map_prod]
  simp only [map_mul, map_zpow, map_inv, ha, hg, inv_one, one_zpow, mul_one]

theorem esymm_ring {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) (s : Multiset S) (k : ℕ) :
    φ (s.esymm k) = (s.map φ).esymm k := by
  simp only [Multiset.esymm, Multiset.powersetCard_map, map_multiset_sum, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun t _ => ?_
  simp [map_multiset_prod]

def shW {q N : ℕ} (w : NormFunctor.WQ q N) : (PlaceRankIndex q N → ℤ) →+ (PlaceRankIndex q N → ℤ) where
  toFun e := fun y => e (w⁻¹ • y)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem blk_map {q N : ℕ} (B : Finset (Fin N)) (w : NormFunctor.WQ q N) (hw : ∀ i l, (w • ((i, l) : PlaceRankIndex q N)).2 ∈ B ↔ l ∈ B)
    (i : Fin q) (b : Bool) : (if b then B else Bᶜ).val.map (w i) = (if b then B else Bᶜ).val := by
  have h : (if b then B else Bᶜ).map (w i).toEmbedding = (if b then B else Bᶜ) := by
    refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by rw [Finset.card_map])
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hy
    have := hw i a
    cases b <;> simp_all [NormFunctor.WQ]
    all_goals first | exact (hw i a).2 ha | exact fun h => ha ((hw i a).1 h)
  conv_rhs => rw [← h]
  rw [Finset.map_val]
  rfl

theorem blockEsymmSub_blockInvariant {O : Type} [CommRing O] {q N : ℕ} (B : Finset (Fin N)) (τ : PlaceRankIndex q N → Oˣ) (x : Fin q × Bool × Fin (N + 1)) :
    BlkInv B (blockEsymmSub B τ x) := by
  intro w hw
  have hφ : ∀ y : LaurentRingAtQ O q N, AddMonoidAlgebra.mapDomain (fun e y => e (w⁻¹ • y)) y =
      AddMonoidAlgebra.mapDomainRingHom O (shW w) y := fun y => rfl
  have hc : ∀ c : O, AddMonoidAlgebra.mapDomainRingHom O (shW w) (algebraMap O (LaurentRingAtQ O q N) c) = algebraMap O _ c := by
    intro c
    show AddMonoidAlgebra.mapDomain (shW w) (AddMonoidAlgebra.single 0 c) = AddMonoidAlgebra.single 0 c
    rw [AddMonoidAlgebra.mapDomain_single, map_zero]
  have ht : ∀ a, AddMonoidAlgebra.mapDomainRingHom O (shW w) (laurentVar O (x.1, a)) = laurentVar O (x.1, w x.1 a) := by
    intro a
    show AddMonoidAlgebra.mapDomain (shW w) (AddMonoidAlgebra.single _ 1) = AddMonoidAlgebra.single _ 1
    rw [AddMonoidAlgebra.mapDomain_single]
    congr 1
    funext y
    show (Pi.single (x.1, a) (1 : ℤ) : PlaceRankIndex q N → ℤ) (w⁻¹ • y) = (Pi.single (x.1, w x.1 a) (1 : ℤ) : PlaceRankIndex q N → ℤ) y
    simp only [Pi.single_apply]
    have : w⁻¹ • y = (x.1, a) ↔ y = (x.1, w x.1 a) := by
      rw [inv_smul_eq_iff]
      rfl
    simp only [this]
  rw [hφ]
  unfold blockEsymmSub
  rw [map_sub, esymm_ring, Multiset.map_map, hc]
  have e : (⇑(AddMonoidAlgebra.mapDomainRingHom O (shW w)) ∘ fun a => laurentVar O (x.1, a)) = (fun a => laurentVar O (x.1, a)) ∘ w x.1 :=
    funext ht
  rw [e, ← Multiset.map_map, blk_map B w hw]
end BlockInvariantUnits
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LaurentBlockDecomposition
open BlockProductUnitIdentity
abbrev GeneratorIndex₃ (q m : ℕ) : Type := Unit ⊕ (Fin q × Bool × Fin (2 * m + 1))
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  [IsDiscreteValuationRing (OE E)] {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F}

theorem lau_algebraMap_integers (n : ℕ) (c : OE E) : F.𝒬t.laurentToHecke F.I n (algebraMap _ (LaurentRingAtQ (OE E) q (2 * Rank.r)) c) = F.𝒬t.o F.I n c := by
  have h := PackageSwapEquivalence.laurent_single_eq_mul_prod_zpow₂ F.𝒬t F.I (O := OE E) n 0 c
  simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, Units.val_one, mul_one] at h
  exact h

variable (hZ : Z.Ok) (𝒢 : PointGaloisData Z)
include hZ
def gW (n : ℕ) : GeneratorIndex₃ q Rank.r → F.𝒬₂.WeylInvariantLevelRing F.I n
  | .inl _ => algebraMap (OE E) (F.𝒬₂.WeylInvariantLevelRing F.I n) F.ϖ
  | .inr x => (BlockInvariantLaurentImage.fix hZ.rho n (BlockInvariantUnits.blockEsymmSub_blockInvariant (O := OE E) (firstBlock Rank.r) 𝒢.τ x)).choose

theorem val_gW_inr (n : ℕ) (x : Fin q × Bool × Fin (2 * Rank.r + 1)) :
    InvariantRing.val _ _ (gW hZ 𝒢 n (.inr x)) = Z.ρ n (F.𝒬t.laurentToHecke F.I n (blockEsymmSub (firstBlock Rank.r) 𝒢.τ x)) :=
  (BlockInvariantLaurentImage.fix hZ.rho n (BlockInvariantUnits.blockEsymmSub_blockInvariant (O := OE E) (firstBlock Rank.r) 𝒢.τ x)).choose_spec

theorem gens (n : ℕ) (g : LaurentRingAtQ (OE E) q (2 * Rank.r)) (hg : g = algebraMap _ _ F.ϖ ∨ ∃ x', g = blockEsymmSub (firstBlock Rank.r) 𝒢.τ x') :
    ∃ j, InvariantRing.val _ _ (gW hZ 𝒢 n j) = Z.ρ n (F.𝒬t.laurentToHecke F.I n g) := by
  rcases hg with rfl | ⟨x, rfl⟩
  · exact ⟨.inl (), by rw [lau_algebraMap_integers, hZ.rho.o]; rfl⟩
  · exact ⟨.inr x, val_gW_inr hZ 𝒢 n x⟩

theorem prod_gW_mem_span_pow (n K : ℕ) (j : Fin K → GeneratorIndex₃ q Rank.r) :
    ∏ k, gW hZ 𝒢 n (j k) ∈ Ideal.span (Set.range (gW hZ 𝒢 n)) ^ K := by
  have h := Ideal.prod_mem_prod (s := Finset.univ) (I := fun _ => Ideal.span (Set.range (gW hZ 𝒢 n)))
    (x := fun k => gW hZ 𝒢 n (j k)) (fun k _ => Ideal.subset_span ⟨_, rfl⟩)
  rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h

def zB (i : Fin q) (b : Bool) : OE E :=
  if b then ∏ a ∈ firstBlock Rank.r, (1 + F.ϖ * 𝒢.η' i * ((𝒢.τ (i, a))⁻¹ : (OE E)ˣ)) else 1

theorem decomp (K : ℕ) (hG : 𝒢.Ok) : ∀ᶠ n in atTop, ∀ i (b : Bool), ∃ A : F.𝒬₂.WeylInvariantLevelRing F.I n,
    InvariantRing.val _ _ A = Z.ρ n (F.𝒬t.laurentToHecke F.I n (BlockProduct Z n i b)) ∧
    A - algebraMap (OE E) _ (zB 𝒢 i b) ∈ Ideal.span (Set.range (gW hZ 𝒢 n)) ^ K := by
  filter_upwards [hG.fam K] with n hn i b
  obtain ⟨r, x, g, y, hx, hy, hg, he⟩ := hn i b
  choose X hX using fun s => BlockInvariantLaurentImage.fix hZ.rho n (hx s)
  choose j hj using fun s k => gens hZ 𝒢 n (g s k) (hg s k)
  refine ⟨algebraMap (OE E) _ (zB 𝒢 i b) + ∑ s, X s * ∏ k, gW hZ 𝒢 n (j s k), ?_, ?_⟩
  · have hPT : BlockProduct Z n i b = algebraMap _ _ (zB 𝒢 i b) + ∑ s, x s * ∏ k, g s k +
        algebraMap _ _ (F.ϖ ^ F.Λ.κ n) * y := he
    have h0 : F.𝒬t.o F.I n (F.ϖ ^ F.Λ.κ n) = 0 :=
      PackageSwapEquivalence.o_zero F.𝒬t F.I n _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _)
    rw [hPT, map_add (F.𝒬t.laurentToHecke F.I n), map_mul (F.𝒬t.laurentToHecke F.I n), lau_algebraMap_integers, h0, zero_mul, add_zero,
      map_add (F.𝒬t.laurentToHecke F.I n), lau_algebraMap_integers, map_add (Z.ρ n), hZ.rho.o, map_add (InvariantRing.val _ _), map_sum (InvariantRing.val _ _),
      map_sum (F.𝒬t.laurentToHecke F.I n), map_sum (Z.ρ n)]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, map_mul, map_mul, hX s, map_prod, map_prod, map_prod]
    congr 1
    exact Finset.prod_congr rfl fun k _ => hj s k
  · rw [add_sub_cancel_left]
    exact Ideal.sum_mem _ fun s _ => Ideal.mul_mem_left _ _ (prod_gW_mem_span_pow hZ 𝒢 n K (j s))
end
end LaurentBlockDecomposition
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace InvariantValueInjective
open BlockProductUnitIdentity LaurentBlockDecomposition CentralUnitOperatorDefs
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  [IsDiscreteValuationRing (OE E)] {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F}

theorem val_inj (n : ℕ) : Function.Injective (InvariantRing.val (F.𝒬₂.R F.I n) (NormFunctor.WQ (q + q) Rank.r)) :=
  Subtype.val_injective

theorem atN (hZ : Z.Ok) (𝒢 : PointGaloisData Z) (K n : ℕ) (β : Fin (q + q) → ℤ) (c' : F.𝒬₂.WeylInvariantLevelRing F.I n) (hb : IsInvariantUnitProduct Z β n c')
    (hd : ∀ i (b : Bool), ∃ A : F.𝒬₂.WeylInvariantLevelRing F.I n, InvariantRing.val _ _ A = Z.ρ n (F.𝒬t.laurentToHecke F.I n (BlockProduct Z n i b)) ∧
      A - algebraMap (OE E) _ (zB 𝒢 i b) ∈ Ideal.span (Set.range (gW hZ 𝒢 n)) ^ K)
    (u : Fin q → (OE E)ˣ) (hu : ∀ i, (u i : OE E) = zB 𝒢 i true) :
    c' - algebraMap (OE E) _ ((∏ i, u i ^ β (Fin.castAdd q i) : (OE E)ˣ) : OE E) ∈
      Ideal.span (Set.range (gW hZ 𝒢 n)) ^ K := by
  obtain ⟨x, y, hx, hy, hc⟩ := key Z hZ β n c' hb
  choose A hA1 hA2 using hd
  let α : Fin q → (F.𝒬₂.WeylInvariantLevelRing F.I n)ˣ := fun i => BlockInvariantUnits.invariantUnit (A i true) (x i) ((hA1 i true).trans (hx i).symm)
  let γ : Fin q → (F.𝒬₂.WeylInvariantLevelRing F.I n)ˣ := fun i => BlockInvariantUnits.invariantUnit (A i false) (y i) ((hA1 i false).trans (hy i).symm)
  let z : Fin q → (F.𝒬₂.WeylInvariantLevelRing F.I n)ˣ := fun i => Units.map (algebraMap (OE E) (F.𝒬₂.WeylInvariantLevelRing F.I n)).toMonoidHom (u i)
  have hmap : ∀ v : (F.𝒬₂.WeylInvariantLevelRing F.I n)ˣ, InvariantRing.val _ _ (v : F.𝒬₂.WeylInvariantLevelRing F.I n) =
      ((Units.map (InvariantRing.val (F.𝒬₂.R F.I n) (NormFunctor.WQ (q + q) Rank.r)).toMonoidHom v : (F.𝒬₂.R F.I n)ˣ) : F.𝒬₂.R F.I n) :=
    fun v => rfl
  have hαx : ∀ i, Units.map (InvariantRing.val (F.𝒬₂.R F.I n) (NormFunctor.WQ (q + q) Rank.r)).toMonoidHom (α i) = x i :=
    fun i => Units.ext ((hA1 i true).trans (hx i).symm)
  have hγy : ∀ i, Units.map (InvariantRing.val (F.𝒬₂.R F.I n) (NormFunctor.WQ (q + q) Rank.r)).toMonoidHom (γ i) = y i :=
    fun i => Units.ext ((hA1 i false).trans (hy i).symm)
  have hcV : c' = ((∏ i, α i ^ β (Fin.castAdd q i) * (γ i)⁻¹ ^ β (Fin.natAdd q i) : (F.𝒬₂.WeylInvariantLevelRing F.I n)ˣ) :
      F.𝒬₂.WeylInvariantLevelRing F.I n) := by
    apply val_inj n
    rw [hc, hmap, map_prod]
    simp only [map_mul, map_zpow, map_inv, hαx, hγy]
  have hz : ((∏ i, z i ^ β (Fin.castAdd q i) : (F.𝒬₂.WeylInvariantLevelRing F.I n)ˣ) : F.𝒬₂.WeylInvariantLevelRing F.I n) =
      algebraMap (OE E) _ ((∏ i, u i ^ β (Fin.castAdd q i) : (OE E)ˣ) : OE E) := by
    simp only [z, ← map_zpow, ← map_prod]
    rfl
  rw [← hz]
  refine BlockInvariantUnits.congr_prod _ c' α γ z _ _ hcV (fun i => ?_) (fun i => ?_)
  · show A i true - algebraMap (OE E) _ (u i : OE E) ∈ _
    rw [hu]
    exact hA2 i true
  · show A i false - 1 ∈ _
    have h := hA2 i false
    rwa [zB, if_neg (by simp), map_one] at h
end InvariantValueInjective
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField CategoryTheory
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace UniformPowersUnitLimitDefs
open T UnitTorsionStatements CentralUnitDefs CentralUnitOperatorDefs
def Unif : Prop := ∀ (R : ℕ → Type) [∀ n, CommRing (R n)] (ι : Type) [Fintype ι] (g : ι → ∀ n, R n) (K : ℕ) (v : ∀ n, R n),
  (∀ n, v n ∈ Ideal.span (Set.range fun k => g k n) ^ K) → v ∈ Ideal.span (Set.range g) ^ K
def UnitUltralimitExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (U : Ultrafilter ℕ) (ϖ : OE E) (f : ℕ → (OE E)ˣ),
  FiniteDimensional ℚ_[l] E → Irreducible ϖ →
  ∃ ζ : (OE E)ˣ, ∀ K, ∀ᶠ n in (U : Filter ℕ), (f n : OE E) - (ζ : OE E) ∈ Ideal.span {ϖ} ^ K
def ConstantsLiftToInvariants : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o), Φ.Ok → ∀ (a : OE E) n,
  ∃ w : F.𝒬₂.WeylInvariantLevelRing F.I n, InvariantRing.val _ _ w = F.𝒬₂.o F.I n a ∧ weightSpaceMap Φ (MvPowerSeries.C a) n = MvPolynomial.C (TensorExtensionRing.inl _ _ _ w)
end UniformPowersUnitLimitDefs
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LocalRingOneAddUnit
theorem isUnit_one_add_mul_of_not_isUnit {O : Type} [CommRing O] [IsLocalRing O] {p : O} (hp : ¬ IsUnit p) (c : O) : IsUnit (1 + p * c) := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (-(p * c)) with h | h
  · exact absurd (isUnit_of_mul_isUnit_left (by simpa using h.neg)) hp
  · simpa [sub_neg_eq_add] using h
end LocalRingOneAddUnit
open BlockProductUnitIdentity LaurentBlockDecomposition InvariantValueInjective UnitTorsionStatements CentralUnitOperatorDefs LocalRingOneAddUnit
theorem invariantProdCongrScalar_holds (hUn : UniformPowersUnitLimitDefs.Unif) (hLm : UniformPowersUnitLimitDefs.UnitUltralimitExists) (hAl : UniformPowersUnitLimitDefs.ConstantsLiftToInvariants) : InvariantProdCongrScalar := by
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hZb 𝒢 h𝒢 o Φ hΦ b c' hb
  have hp : ¬ IsUnit F.ϖ := hF.coefficientConditions.irr.not_isUnit
  let u : Fin q → (OE E)ˣ := fun i => ∏ a ∈ firstBlock Rank.r, (isUnit_one_add_mul_of_not_isUnit hp (𝒢.η' i * ((𝒢.τ (i, a))⁻¹ : (OE E)ˣ))).unit
  have hu : ∀ i, (u i : OE E) = zB 𝒢 i true := by
    intro i
    simp only [u, zB, if_true, Units.coe_prod, IsUnit.unit_spec, mul_assoc]
  obtain ⟨ζ, hζ⟩ := hLm l E U F.ϖ (fun n => ∏ i, u i ^ b n (Fin.castAdd q i)) hF.fd hF.coefficientConditions.irr
  let ψ : ∀ n, F.𝒬₂.WeylInvariantLevelRing F.I n →+* MvPolynomial (IxU Rank.r) (TensorExtensionRing (OE E) (PS E 2) (F.𝒬₂.WeylInvariantLevelRing F.I n)) :=
    fun n => MvPolynomial.C.comp (TensorExtensionRing.inl _ _ _)
  have hAlg : ∀ (a : OE E) n, weightSpaceMap Φ (MvPowerSeries.C a) n = ψ n (algebraMap (OE E) _ a) := by
    intro a n
    obtain ⟨w, hw1, hw2⟩ := hAl l E L q U F Z hF hZ hZb 𝒢 h𝒢 o Φ hΦ a n
    rw [hw2, show w = algebraMap (OE E) (F.𝒬₂.WeylInvariantLevelRing F.I n) a from val_inj n hw1]
    rfl
  let gS : GeneratorIndex₃ q Rank.r → ConePolynomialRing F := fun j n => ψ n (gW hZ 𝒢 n j)
  have hg0 : gS (.inl ()) = weightSpaceMap Φ (MvPowerSeries.C F.ϖ) := funext fun n => (hAlg F.ϖ n).symm
  let e := Fintype.equivFin (GeneratorIndex₃ q Rank.r)
  refine ⟨ζ, Fintype.card (GeneratorIndex₃ q Rank.r), gS ∘ e.symm, fun i => ?_, ⟨e (.inl ()), ?_⟩, fun K => ?_⟩
  · show gS (e.symm i) ∈ Gen Φ 𝒢
    generalize e.symm i = j
    rcases j with _ | x
    · exact Or.inl hg0
    · exact Or.inr ⟨x, fun n => gW hZ 𝒢 n (.inr x), fun n => val_gW_inr hZ 𝒢 n x, rfl⟩
  · show gS (e.symm (e _)) = _
    rw [Equiv.symm_apply_apply, hg0]
  · let mem : ℕ → Prop := fun n => c' n - algebraMap (OE E) _ (ζ : OE E) ∈ Ideal.span (Set.range (gW hZ 𝒢 n)) ^ K
    refine ⟨fun n => if mem n then ψ n (c' n - algebraMap (OE E) _ (ζ : OE E)) else 0, ?_, ?_⟩
    · have h := hUn (fun n => MvPolynomial (IxU Rank.r) (TensorExtensionRing (OE E) (PS E 2) (F.𝒬₂.WeylInvariantLevelRing F.I n))) (GeneratorIndex₃ q Rank.r) gS K
        (fun n => if mem n then ψ n (c' n - algebraMap (OE E) _ (ζ : OE E)) else 0) (fun n => ?_)
      · rwa [show Set.range (gS ∘ e.symm) = Set.range gS from e.symm.surjective.range_comp gS]
      · by_cases hn : mem n
        · simp only [if_pos hn]
          have h' := Ideal.mem_map_of_mem (ψ n) hn
          rwa [Ideal.map_pow, Ideal.map_span, ← Set.range_comp] at h'
        · simp only [if_neg hn]
          exact zero_mem _
    · have hev := (decomp hZ 𝒢 K h𝒢).filter_mono (hF.cof.trans Nat.cofinite_eq_atTop.le)
      filter_upwards [hev, hζ K] with n hn hz
      have hm : mem n := by
        have h1 := atN hZ 𝒢 K n (b n) (c' n) (hb n) hn u hu
        have h2 : algebraMap (OE E) (F.𝒬₂.WeylInvariantLevelRing F.I n) (((∏ i, u i ^ b n (Fin.castAdd q i) : (OE E)ˣ) : OE E) - ζ) ∈
            Ideal.span (Set.range (gW hZ 𝒢 n)) ^ K := by
          rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hz
          obtain ⟨d, hd⟩ := hz
          rw [hd, map_mul, map_pow]
          exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (show algebraMap (OE E) (F.𝒬₂.WeylInvariantLevelRing F.I n) F.ϖ ∈
            Ideal.span (Set.range (gW hZ 𝒢 n)) from Ideal.subset_span ⟨Sum.inl (), rfl⟩) K)
        have h3 := Ideal.add_mem _ h1 h2
        rw [map_sub] at h3
        show c' n - algebraMap (OE E) _ (ζ : OE E) ∈ _
        convert h3 using 1
        ring
      simp only [if_pos hm]
      rw [hAlg, map_sub]
      show ψ n (c' n) - _ - _ = 0
      ring
end Classicality
end
end
section
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open AutomorphyLiftingStatement (Ql)
namespace Classicality
namespace TorsionAtPointAssembly
open T UnitTorsionStatements
set_option maxHeartbeats 1000000 in
theorem tors_of (h1 : ConeLimitFiniteOverWeightSpace) (h2 : IntegralPointOverWeightSpace) (h3 : KillingUnitExists) (h4 : GeneratorsSmallOnSupport) (hU : UnitTors) : SiegelStratumTorsion := by
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 M s hD o Φ hΦ j x
  obtain ⟨r, k, f, g, t, hg, ht, hf, hc⟩ := h3 l E L q U F Z hF hZ hB 𝒢 h𝒢 M s hD o Φ hΦ j
  have hU' := hU l E 2 (∀ n, MvPolynomial (IxU Rank.r) (TensorExtensionRing (OE E) (PolarisedDeformation.PS E 2) (F.𝒬t.WeylInvariantLevelRing F.I n))) (ConePolynomialRing F) (ModP Φ j) Φ.ρ₀
    (Φ.𝒳t.al (IxU Rank.r)) r k Φ.pointOnThirdRing f g (MvPowerSeries.X 0) t hF.fd
    (h1 l E L q U F Z hF hZ hB 𝒢 h𝒢 M s hD o Φ hΦ j) (h2 l E L q U F Z hF hZ hB 𝒢 h𝒢 M s hD o Φ hΦ) ht hf hc
    (fun z' hz hk i => h4 l E L q U F Z hF hZ hB 𝒢 h𝒢 M s hD o Φ hΦ j z' hz hk _ (hg i)) x
  obtain ⟨b, hb, i, hx⟩ := hU'
  exact ⟨b, fun h => hb (RingHom.mem_ker.mpr h), i, hx⟩
theorem torsOf_of (h1 : ConeLimitFiniteOfInputs) (h2 : IntegralPointOverWeightSpace) (h3 : KillingUnitOfInputs) (h4 : GeneratorsSmallOfInputs) : TorsPOf := by
  intro hCEA hConcreteClassicalityData hCentralElementsAction hUnitEx hPrincipalSplitPrimeExists hRayF hCCQ hResSep hUT hIntPt hFinM hMonoF hSiegelStratumInflation hIwahoriLevelBounds
  exact tors_of (h1 hFinM hMonoF hIwahoriLevelBounds hSiegelStratumInflation) h2 (h3 hCEA hConcreteClassicalityData hCentralElementsAction hUnitEx hPrincipalSplitPrimeExists hRayF)
    (h4 hIntPt hCCQ hResSep hCentralElementsAction hPrincipalSplitPrimeExists hRayF) hUT
end TorsionAtPointAssembly
end Classicality
end
