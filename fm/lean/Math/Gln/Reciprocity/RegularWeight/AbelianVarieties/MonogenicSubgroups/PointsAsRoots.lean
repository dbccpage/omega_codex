import Gln.Reciprocity.RegularWeight.AbelianVarieties.MonogenicSubgroups.EtaleOrMonogenic
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.SpecialFibre
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.UnramifiedAlgebraPoints
section
set_option linter.unusedSectionVars false
open Polynomial IsLocalRing CategoryTheory AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace MonogenicPointsMultiplication
open AdjoinRootEvaluation
variable {T : Type} [CommRing T] [IsLocalRing T] {g : ℕ} {Y : AbS T g} {S : PointSubfunctor Y} {l : ℕ} {P : T[X]}
  {x₀ : Y.P (AdjoinRoot P)}

def ptOf (x₀ : Y.P (AdjoinRoot P)) {A : Type} [CommRing A] [Algebra T A] (a : A) (ha : aeval a P = 0) : Y.P A :=
  AbS.P.map Y (adjoinRootEval P a ha) x₀

theorem pt_congr (x₀ : Y.P (AdjoinRoot P)) {A : Type} [CommRing A] [Algebra T A] {a b : A} (e : a = b)
    (ha : aeval a P = 0) (hb : aeval b P = 0) : ptOf x₀ a ha = ptOf x₀ b hb := by subst e; rfl

theorem adjoinRootEval_apply_root_eq {A : Type} [CommRing A] [Algebra T A] (h : AdjoinRoot P →ₐ[T] A) :
    adjoinRootEval P (h (AdjoinRoot.root P)) (AdjoinRoot.aeval_algHom_eq_zero P h) = h :=
  AdjoinRoot.algHom_ext (by rw [adjoinRootEval_root])

theorem comp_adjoinRootEval {A A' : Type} [CommRing A] [Algebra T A] [CommRing A'] [Algebra T A'] (f : A →ₐ[T] A')
    (a : A) (ha : aeval a P = 0) (h' : aeval (f a) P = 0) : f.comp (adjoinRootEval P a ha) = adjoinRootEval P (f a) h' :=
  AdjoinRoot.algHom_ext (by rw [AlgHom.comp_apply, adjoinRootEval_root, adjoinRootEval_root])

theorem aeval_map {A A' : Type} [CommRing A] [Algebra T A] [CommRing A'] [Algebra T A'] (f : A →ₐ[T] A')
    {a : A} (ha : aeval a P = 0) : aeval (f a) P = 0 := by rw [aeval_algHom_apply, ha, map_zero]

theorem pt_map {A A' : Type} [CommRing A] [Algebra T A] [CommRing A'] [Algebra T A'] (f : A →ₐ[T] A')
    (a : A) (ha : aeval a P = 0) : AbS.P.map Y f (ptOf x₀ a ha) = ptOf x₀ (f a) (aeval_map f ha) := by
  rw [ptOf, ptOf, ← comp_adjoinRootEval f a ha (aeval_map f ha), DerivedPatching.IsogenyCompositionLemmas.pmap_comp]

variable (hP : IsMono Y S l P x₀)
include hP

theorem pt_eq_iff {A : Type} [CommRing A] [Algebra T A] {a b : A} (ha : aeval a P = 0) (hb : aeval b P = 0) :
    ptOf x₀ a ha = ptOf x₀ b hb ↔ a = b := by
  refine ⟨fun h => ?_, fun h => pt_congr x₀ h ha hb⟩
  have := (hP.rep A (ptOf x₀ a ha)).2.1 _ _ h
  have e := congrArg (fun f => f (AdjoinRoot.root P)) this
  simpa only [adjoinRootEval_root] using e

theorem pt_zero_iff {A : Type} [CommRing A] [Algebra T A] {a : A} (ha : aeval a P = 0) :
    ptOf x₀ a ha = 0 ↔ a = 0 := by
  rw [ptOf, (hP.rep A (ptOf x₀ a ha)).2.2, adjoinRootEval_root]

theorem pt_mem {A : Type} [CommRing A] [Algebra T A] {a : A} (ha : aeval a P = 0) : S A (ptOf x₀ a ha) :=
  (hP.rep A (ptOf x₀ a ha)).1.2 ⟨_, rfl⟩

theorem pt_surj {A : Type} [CommRing A] [Algebra T A] {x : Y.P A} (hx : S A x) :
    ∃ (a : A) (ha : aeval a P = 0), ptOf x₀ a ha = x := by
  obtain ⟨h, rfl⟩ := (hP.rep A x).1.1 hx
  exact ⟨_, AdjoinRoot.aeval_algHom_eq_zero P h, by rw [ptOf, adjoinRootEval_apply_root_eq]⟩

theorem zero_root : aeval (0 : T) P = 0 := by
  rw [← coeff_zero_eq_aeval_zero]; exact hP.zero

theorem x0_eq : x₀ = ptOf x₀ (AdjoinRoot.root P) (AdjoinRoot.aeval_eq P |>.trans (AdjoinRoot.mk_self)) := by
  rw [ptOf, show adjoinRootEval P (AdjoinRoot.root P) _ = AlgHom.id T (AdjoinRoot P) from AdjoinRoot.algHom_ext (by
    rw [adjoinRootEval_root]; rfl), DerivedPatching.IsogenyCompositionLemmas.pmap_id]

variable (hG : S.IsGrp)
include hG

theorem add_mem {A : Type} [CommRing A] [Algebra T A] {x y : Y.P A} (hx : S A x) (hy : S A y) : S A (x + y) := by
  have h0 := (hG A).1
  have hn : S A (0 - y) := (hG A).2 _ _ h0 hy
  have := (hG A).2 _ _ hx hn
  rwa [zero_sub, sub_neg_eq_add] at this

theorem nsmul_mem {A : Type} [CommRing A] [Algebra T A] {x : Y.P A} (hx : S A x) (n : ℕ) : S A (n • x) := by
  induction n with
  | zero => rw [zero_smul]; exact (hG A).1
  | succ n ih => rw [succ_nsmul]; exact add_mem hP hG ih hx

def hNmul (n : ℕ) : AdjoinRoot P →ₐ[T] AdjoinRoot P :=
  Classical.choose ((hP.rep _ (n • x₀)).1.1 (nsmul_mem hP hG (by rw [x0_eq hP]; exact pt_mem hP _) n))

theorem map_nsmulHom_eq_nsmul (n : ℕ) : AbS.P.map Y (hNmul hP hG n) x₀ = n • x₀ :=
  Classical.choose_spec ((hP.rep _ (n • x₀)).1.1 (nsmul_mem hP hG (by rw [x0_eq hP]; exact pt_mem hP _) n))

def sNmul (n : ℕ) : AdjoinRoot P := hNmul hP hG n (AdjoinRoot.root P)

theorem mulCoord_root {A : Type} [CommRing A] [Algebra T A] (n : ℕ) {a : A} (ha : aeval a P = 0) :
    aeval (adjoinRootEval P a ha (sNmul hP hG n)) P = 0 :=
  aeval_map _ (AdjoinRoot.aeval_algHom_eq_zero P _)

theorem point_mulCoord_eq_nsmul {A : Type} [CommRing A] [Algebra T A] (n : ℕ) {a : A} (ha : aeval a P = 0) :
    ptOf x₀ (adjoinRootEval P a ha (sNmul hP hG n)) (mulCoord_root hP hG n ha) = n • ptOf x₀ a ha := by
  have e : adjoinRootEval P (adjoinRootEval P a ha (sNmul hP hG n)) (mulCoord_root hP hG n ha) = (adjoinRootEval P a ha).comp (hNmul hP hG n) :=
    AdjoinRoot.algHom_ext (by rw [adjoinRootEval_root, AlgHom.comp_apply]; rfl)
  rw [ptOf, e, DerivedPatching.IsogenyCompositionLemmas.pmap_comp, map_nsmulHom_eq_nsmul, map_nsmul]; rfl

theorem adjoinRootEval_zero_mulCoord (n : ℕ) : adjoinRootEval P (0 : T) (zero_root hP) (sNmul hP hG n) = 0 := by
  rw [← pt_zero_iff hP (mulCoord_root hP hG n (zero_root hP)), point_mulCoord_eq_nsmul, (pt_zero_iff hP _).2 rfl, smul_zero]

theorem div_root (x : AdjoinRoot P) (hx : adjoinRootEval P (0 : T) (zero_root hP) x = 0) :
    ∃ y, x = AdjoinRoot.root P * y := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [adjoinRootEval_mk, ← coeff_zero_eq_aeval_zero] at hx
  obtain ⟨q, rfl⟩ := X_dvd_iff.2 hx
  exact ⟨AdjoinRoot.mk P q, by rw [map_mul, AdjoinRoot.mk_X]⟩

def mulCoordQuotient (n : ℕ) : AdjoinRoot P := Classical.choose (div_root hP hG _ (adjoinRootEval_zero_mulCoord hP hG n))

theorem mulCoord_eq_root_mul_quotient (n : ℕ) : sNmul hP hG n = AdjoinRoot.root P * mulCoordQuotient hP hG n :=
  Classical.choose_spec (div_root hP hG _ (adjoinRootEval_zero_mulCoord hP hG n))

end MonogenicPointsMultiplication
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open Polynomial IsLocalRing CategoryTheory AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace MultiplicationTangentAction
open AdjoinRootEvaluation MonogenicPointsMultiplication TrivSqZeroExt
variable {T : Type} [CommRing T] [IsLocalRing T] {g : ℕ} {Y : AbS T g} {S : PointSubfunctor Y} {l : ℕ} {P : T[X]}
  {x₀ : Y.P (AdjoinRoot P)} (hP : IsMono Y S l P x₀) (hl2 : 2 ≤ l)
include hP hl2

theorem sq_root {A : Type} [CommRing A] [Algebra T A] (e : A) (he : e * e = 0)
    (hc : ∀ i < l, algebraMap T A (P.coeff i) = 0) : aeval e P = 0 := by
  rw [hP.monic.as_sum]
  simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C]
  rw [hP.deg, pow_eq_zero_of_le hl2 (by rw [sq]; exact he), zero_add]
  exact Finset.sum_eq_zero fun i hi => by rw [hc i (Finset.mem_range.1 hi), zero_mul]

variable (hG : S.IsGrp) (κ : Type) [CommRing κ] [Algebra T κ] (hk : ∀ i < l, algebraMap T κ (P.coeff i) = 0)
include hG hk

theorem root_zero : aeval (0 : κ) P = 0 := sq_root hP hl2 (0 : κ) (mul_zero 0) hk

theorem tangent (n : ℕ) : adjoinRootEval P (0 : κ) (root_zero hP hl2 hG κ hk) (mulCoordQuotient hP hG n) = n := by
  have hcD : ∀ i < l, algebraMap T (TrivSqZeroExt κ κ) (P.coeff i) = 0 := fun i hi => by
    rw [IsScalarTower.algebraMap_apply T κ (TrivSqZeroExt κ κ), hk i hi, map_zero]
  have hcD2 : ∀ i < l, algebraMap T (TrivSqZeroExt κ (κ × κ)) (P.coeff i) = 0 := fun i hi => by
    rw [IsScalarTower.algebraMap_apply T κ (TrivSqZeroExt κ (κ × κ)), hk i hi, map_zero]
  have rD : ∀ m : κ, aeval (inr m : TrivSqZeroExt κ κ) P = 0 := fun m => sq_root hP hl2 _ (inr_mul_inr κ m m) hcD
  have rD2 : ∀ m : κ × κ, aeval (inr m : TrivSqZeroExt κ (κ × κ)) P = 0 := fun m =>
    sq_root hP hl2 _ (inr_mul_inr κ m m) hcD2
  obtain ⟨γ, hγ, hγp⟩ := pt_surj hP (add_mem hP hG (pt_mem hP (rD2 (1, 0))) (pt_mem hP (rD2 (0, 1))))
  let psi : κ → κ → (TrivSqZeroExt κ (κ × κ) →ₐ[T] TrivSqZeroExt κ κ) := fun a b =>
    (TrivSqZeroExt.map (a • LinearMap.fst κ κ κ + b • LinearMap.snd κ κ κ)).restrictScalars T
  have hpsi1 : ∀ a b, psi a b (inr (1, 0)) = inr a := fun a b => by ext <;> simp [psi]
  have hpsi2 : ∀ a b, psi a b (inr (0, 1)) = inr b := fun a b => by ext <;> simp [psi]
  have key : ∀ a b, ptOf x₀ (psi a b γ) (aeval_map _ hγ) = ptOf x₀ (inr a) (rD a) + ptOf x₀ (inr b) (rD b) := by
    intro a b
    rw [← pt_map (psi a b) γ hγ, hγp, map_add, pt_map, pt_map]
    exact congrArg₂ (· + ·) (pt_congr _ (hpsi1 a b) _ _) (pt_congr _ (hpsi2 a b) _ _)
  have hz : ptOf x₀ (inr 0 : TrivSqZeroExt κ κ) (rD 0) = 0 := (pt_zero_iff hP _).2 (by simp)
  have g1 : ∀ a, psi a 0 γ = inr a := fun a => (pt_eq_iff hP _ _).1 (by rw [key, hz, add_zero])
  have g2 : ∀ b, psi 0 b γ = inr b := fun b => (pt_eq_iff hP _ _).1 (by rw [key, hz, zero_add])
  have hf : γ.fst = 0 := by have := congrArg TrivSqZeroExt.fst (g1 1); simpa [psi] using this
  have hs1 : γ.snd.1 = 1 := by have := congrArg TrivSqZeroExt.snd (g1 1); simpa [psi] using this
  have hs2 : γ.snd.2 = 1 := by have := congrArg TrivSqZeroExt.snd (g2 1); simpa [psi] using this
  have hadd : ∀ a b, ptOf x₀ (inr a) (rD a) + ptOf x₀ (inr b) (rD b) = ptOf x₀ (inr (a + b)) (rD (a + b)) := by
    intro a b
    rw [← key]
    apply pt_congr
    ext <;> simp [psi, hf, hs1, hs2]
  have hns : ∀ m : ℕ, m • ptOf x₀ (inr 1) (rD 1) = ptOf x₀ (inr (m : κ)) (rD m) := by
    intro m
    induction m with
    | zero => rw [zero_smul]; symm; exact (pt_zero_iff hP _).2 (by simp)
    | succ m ih => rw [succ_nsmul, ih, hadd]; exact pt_congr _ (by push_cast; rfl) _ _
  have hsN : adjoinRootEval P (inr 1 : TrivSqZeroExt κ κ) (rD 1) (sNmul hP hG n) = inr (n : κ) :=
    (pt_eq_iff hP _ _).1 (by rw [point_mulCoord_eq_nsmul, hns])
  rw [mulCoord_eq_root_mul_quotient, map_mul, adjoinRootEval_root] at hsN
  have h2 := congrArg TrivSqZeroExt.snd hsN
  simp only [snd_mul, fst_inr, snd_inr, zero_smul, zero_add] at h2
  have hfst : ((TrivSqZeroExt.fstHom κ κ κ).restrictScalars T).comp (adjoinRootEval P (inr 1 : TrivSqZeroExt κ κ) (rD 1)) =
      adjoinRootEval P (0 : κ) (root_zero hP hl2 hG κ hk) := AdjoinRoot.algHom_ext (by simp)
  rw [← hfst, AlgHom.comp_apply]
  simpa using h2

end MultiplicationTangentAction
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open Polynomial IsLocalRing CategoryTheory AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace IntegralRootsCyclic
open AdjoinRootEvaluation MonogenicPointsMultiplication MultiplicationTangentAction
variable {T : Type} [CommRing T] [IsLocalRing T] {g : ℕ} {Y : AbS T g} {S : PointSubfunctor Y} {l : ℕ} {P : T[X]}
  {x₀ : Y.P (AdjoinRoot P)} {Ω : Type} [Field Ω] {𝒪 : ValuationSubring Ω} [Algebra T 𝒪] [Algebra T Ω]
  [IsScalarTower T 𝒪 Ω]

open Classical in
def rootsO (𝒪 : ValuationSubring Ω) [Algebra T 𝒪] (P : T[X]) : Finset 𝒪 := (P.map (algebraMap T 𝒪)).roots.toFinset

theorem mem_rootsO (hm : P.Monic) (a : 𝒪) : a ∈ rootsO 𝒪 P ↔ aeval a P = 0 := by
  classical
  rw [rootsO, Multiset.mem_toFinset, mem_roots (hm.map _).ne_zero, IsRoot.def, Polynomial.eval_map, ← aeval_def]

theorem card_rootsO [IsAlgClosed Ω] (hm : P.Monic) (hc : Nat.card {a : Ω // aeval a P = 0} = l) :
    (rootsO 𝒪 P).card = l := by
  rw [← hc, ← Nat.card_eq_finsetCard]
  have hinj : Function.Injective (algebraMap 𝒪 Ω) := FaithfulSMul.algebraMap_injective 𝒪 Ω
  refine Nat.card_congr (Equiv.ofBijective (fun a => ⟨algebraMap 𝒪 Ω a.1, by
    rw [aeval_algebraMap_apply, (mem_rootsO hm a.1).1 a.2, map_zero]⟩) ⟨fun a b h => ?_, fun a => ?_⟩)
  · have h' := congrArg Subtype.val h
    exact Subtype.ext (hinj h')
  · have hi : IsIntegral 𝒪 a.1 := ⟨P.map (algebraMap T 𝒪), hm.map _, by
      rw [← aeval_def, aeval_map_algebraMap]; exact a.2⟩
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
    refine ⟨⟨y, (mem_rootsO hm y).2 (hinj ?_)⟩, Subtype.ext hy⟩
    rw [← aeval_algebraMap_apply, hy, a.2, map_zero]

variable (hP : IsMono Y S l P x₀) (hG : S.IsGrp)
include hP hG

theorem card_omega (hc : Nat.card {x : Y.P Ω // S Ω x} = l) : Nat.card {a : Ω // aeval a P = 0} = l := by
  rw [← hc]
  refine Nat.card_congr (Equiv.ofBijective (fun a => ⟨ptOf x₀ a.1 a.2, pt_mem hP a.2⟩) ⟨fun a b h => ?_, fun x => ?_⟩)
  · exact Subtype.ext ((pt_eq_iff hP a.2 b.2).1 (congrArg Subtype.val h))
  · obtain ⟨a, ha, e⟩ := pt_surj hP x.2
    exact ⟨⟨a, ha⟩, Subtype.ext e⟩

def integralPointsSubgroup : AddSubgroup (Y.P 𝒪) where
  carrier := {x | S 𝒪 x}
  zero_mem' := (hG 𝒪).1
  add_mem' := fun hx hy => add_mem hP hG hx hy
  neg_mem' := fun {x} hx => by
    have := (hG 𝒪).2 _ _ (hG 𝒪).1 hx
    rwa [zero_sub] at this

theorem card_integralPointsSubgroup : Nat.card (integralPointsSubgroup (𝒪 := 𝒪) hP hG) = (rootsO 𝒪 P).card := by
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.ofBijective (fun a => ⟨ptOf x₀ a.1 ((mem_rootsO hP.monic a.1).1 a.2),
    pt_mem hP _⟩) ⟨fun a b h => ?_, fun x => ?_⟩).symm
  · exact Subtype.ext ((pt_eq_iff hP _ _).1 (congrArg Subtype.val h))
  · obtain ⟨a, ha, e⟩ := pt_surj hP x.2
    exact ⟨⟨a, (mem_rootsO hP.monic a).2 ha⟩, Subtype.ext e⟩

variable {z₁ : 𝒪} (h₁ : aeval z₁ P = 0)
include h₁

def multipleRoot (k : ℕ) : 𝒪 := adjoinRootEval P z₁ h₁ (sNmul hP hG k)

theorem multipleRoot_root (k : ℕ) : aeval (multipleRoot hP hG h₁ k) P = 0 := mulCoord_root hP hG k h₁

theorem point_multipleRoot_eq_nsmul (k : ℕ) : ptOf x₀ _ (multipleRoot_root hP hG h₁ k) = k • ptOf x₀ z₁ h₁ := point_mulCoord_eq_nsmul hP hG k h₁

theorem eval_multipleRoot_mulCoord (i k : ℕ) : adjoinRootEval P _ (multipleRoot_root hP hG h₁ k) (sNmul hP hG i) = multipleRoot hP hG h₁ (i * k) := by
  rw [← pt_eq_iff hP (mulCoord_root hP hG i _) (multipleRoot_root hP hG h₁ _), point_mulCoord_eq_nsmul, point_multipleRoot_eq_nsmul, point_multipleRoot_eq_nsmul, smul_smul]

theorem multipleRoot_zero : multipleRoot hP hG h₁ 0 = 0 := by
  rw [← pt_zero_iff hP (multipleRoot_root hP hG h₁ _), point_multipleRoot_eq_nsmul, zero_smul]

theorem multipleRoot_one : multipleRoot hP hG h₁ 1 = z₁ := by
  rw [← pt_eq_iff hP (multipleRoot_root hP hG h₁ _) h₁, point_multipleRoot_eq_nsmul, one_smul]

variable (hz : z₁ ≠ 0) (hl : l.Prime) (hcard : (rootsO 𝒪 P).card = l)
include hz hl hcard

theorem order : addOrderOf (ptOf x₀ z₁ h₁) = l := by
  have hd := AddSubgroup.addOrderOf_dvd_natCard (integralPointsSubgroup (𝒪 := 𝒪) hP hG) (pt_mem hP h₁)
  rw [card_integralPointsSubgroup, hcard] at hd
  rcases hl.eq_one_or_self_of_dvd _ hd with h | h
  · exfalso
    have := addOrderOf_nsmul_eq_zero (ptOf x₀ z₁ h₁)
    rw [h, one_smul, pt_zero_iff hP] at this
    exact hz this
  · exact h

theorem multipleRoot_mod (k : ℕ) : multipleRoot hP hG h₁ k = multipleRoot hP hG h₁ (k % l) := by
  rw [← pt_eq_iff hP (multipleRoot_root hP hG h₁ _) (multipleRoot_root hP hG h₁ _), point_multipleRoot_eq_nsmul, point_multipleRoot_eq_nsmul,
    ← order hP hG h₁ hz hl hcard, mod_addOrderOf_nsmul]

theorem exists_multipleRoot_eq {a : 𝒪} (ha : a ∈ rootsO 𝒪 P) : ∃ m < l, multipleRoot hP hG h₁ m = a := by
  classical
  have hsub : (Finset.range l).image (multipleRoot hP hG h₁) ⊆ rootsO 𝒪 P := by
    intro x hx
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hx
    exact (mem_rootsO hP.monic _).2 (multipleRoot_root hP hG h₁ m)
  have hinj : Set.InjOn (multipleRoot hP hG h₁) (Finset.range l : Set ℕ) := by
    intro m hm m' hm' e
    have e' := congrArg (fun a => a) e
    rw [← pt_eq_iff hP (multipleRoot_root hP hG h₁ _) (multipleRoot_root hP hG h₁ _), point_multipleRoot_eq_nsmul, point_multipleRoot_eq_nsmul] at e'
    refine nsmul_injOn_Iio_addOrderOf ?_ ?_ e'
    · rw [Set.mem_Iio, order hP hG h₁ hz hl hcard]; exact Finset.mem_range.1 hm
    · rw [Set.mem_Iio, order hP hG h₁ hz hl hcard]; exact Finset.mem_range.1 hm'
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj, hcard, Finset.card_range])
  rw [← heq] at ha
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 ha
  exact ⟨m, Finset.mem_range.1 hm, rfl⟩

end IntegralRootsCyclic
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open Polynomial IsLocalRing CategoryTheory AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace RootEvaluationCongruence
open AdjoinRootEvaluation MonogenicPointsMultiplication MultiplicationTangentAction IntegralRootsCyclic

theorem adjoinRootEval_congr {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (Q : R[X]) {a b : A} (e : a = b)
    (ha : aeval a Q = 0) (hb : aeval b Q = 0) (x : AdjoinRoot Q) : adjoinRootEval Q a ha x = adjoinRootEval Q b hb x := by
  subst e; rfl

theorem core {T : Type} [CommRing T] [IsLocalRing T] {g : ℕ} {Y : AbS T g} {S : PointSubfunctor Y} {l : ℕ} {P : T[X]}
    {x₀ : Y.P (AdjoinRoot P)} (hP : IsMono Y S l P x₀) (hG : S.IsGrp) {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    [CharZero Ω] {𝒪 : ValuationSubring Ω} [Algebra T 𝒪] [Algebra T Ω] [IsScalarTower T 𝒪 Ω] (hl : l.Prime)
    (hlow : ∀ i < l, algebraMap T 𝒪 (P.coeff i) ∈ maximalIdeal 𝒪) (hlk : (l : ResidueField 𝒪) = 0)
    (hc : Nat.card {x : Y.P Ω // S Ω x} = l) :
    ∃ (t' b : AdjoinRoot (P.map (algebraMap T 𝒪))) (c : 𝒪), AdjoinRoot.root (P.map (algebraMap T 𝒪)) = t' * b ∧
      t' ^ l = algebraMap 𝒪 (AdjoinRoot (P.map (algebraMap T 𝒪))) c * t' ∧
      Associated c (algebraMap T 𝒪 (P.coeff 1)) := by
  classical
  have : Fact l.Prime := ⟨hl⟩
  have : CharP (ResidueField 𝒪) l := (CharP.charP_iff_prime_eq_zero hl).2 hlk
  have hl2 : 2 ≤ l := hl.two_le
  set Q := P.map (algebraMap T 𝒪) with hQdef
  have hQm : Q.Monic := hP.monic.map _
  have hQd : Q.natDegree = l := by rw [hP.monic.natDegree_map, hP.deg]
  have hpos : 0 < Q.natDegree := by rw [hQd]; exact hl.pos
  have hQlow : ∀ i < Q.natDegree, Q.coeff i ∈ maximalIdeal 𝒪 := fun i hi => by
    rw [coeff_map]; exact hlow i (hQd ▸ hi)
  have hk : ∀ i < l, algebraMap T (ResidueField 𝒪) (P.coeff i) = 0 := fun i hi => by
    rw [IsScalarTower.algebraMap_apply T 𝒪 (ResidueField 𝒪), ResidueField.algebraMap_eq, residue_eq_zero_iff]
    exact hlow i hi
  have hcard : (rootsO 𝒪 P).card = l := card_rootsO hP.monic (card_omega hP hG hc)
  obtain ⟨z₁, hz1Z, hz⟩ := Finset.exists_mem_ne (by rw [hcard]; exact hl.one_lt) (0 : 𝒪)
  have h₁ := (mem_rootsO hP.monic z₁).1 hz1Z
  have haQ : ∀ a : 𝒪, aeval a P = 0 → aeval a Q = 0 := fun a ha => by rw [aeval_map_algebraMap]; exact ha
  have hmem : ∀ a : 𝒪, aeval a P = 0 → a ∈ maximalIdeal 𝒪 := fun a ha =>
    root_mem hQm hpos (maximalIdeal 𝒪) (fun i hi => by simpa using hQlow i hi) (haQ a ha)
  have hres : ∀ (a : 𝒪) (ha : aeval a P = 0) x, residue 𝒪 (adjoinRootEval P a ha x) =
      adjoinRootEval P (0 : ResidueField 𝒪) (root_zero hP hl2 hG _ hk) x := by
    intro a ha x
    have e : (IsScalarTower.toAlgHom T 𝒪 (ResidueField 𝒪)).comp (adjoinRootEval P a ha) = adjoinRootEval P 0 (root_zero hP hl2 hG _ hk) :=
      AdjoinRoot.algHom_ext (by
        rw [AlgHom.comp_apply, adjoinRootEval_root, adjoinRootEval_root, IsScalarTower.coe_toAlgHom', ResidueField.algebraMap_eq,
          residue_eq_zero_iff]
        exact hmem a ha)
    rw [← e, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', ResidueField.algebraMap_eq]
  have hunit : ∀ k : ℕ, ¬ l ∣ k → IsUnit (adjoinRootEval P z₁ h₁ (mulCoordQuotient hP hG k)) := fun k hk' => by
    rw [← residue_ne_zero_iff_isUnit, hres, tangent hP hl2 hG _ hk]
    exact fun h => hk' ((CharP.cast_eq_zero_iff (ResidueField 𝒪) l k).1 h)
  have hzk : ∀ k, multipleRoot hP hG h₁ k = z₁ * adjoinRootEval P z₁ h₁ (mulCoordQuotient hP hG k) := fun k => by
    rw [multipleRoot, mulCoord_eq_root_mul_quotient, map_mul, adjoinRootEval_root]
  have hassoc : ∀ a ∈ rootsO 𝒪 P, a ≠ 0 → Associated a z₁ := by
    intro a ha ha0
    obtain ⟨m, hm, rfl⟩ := exists_multipleRoot_eq hP hG h₁ hz hl hcard ha
    have hm0 : ¬ l ∣ m := fun hd => ha0 (by rw [Nat.eq_zero_of_dvd_of_lt hd hm, multipleRoot_zero])
    rw [hzk]
    exact (associated_mul_unit_right z₁ _ (hunit m hm0)).symm
  have hχ := TeichmullerLift.teich_spec 𝒪 (l := l)
  have hrQ : aeval (AdjoinRoot.root Q) P = 0 := by
    rw [← aeval_map_algebraMap 𝒪, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hevι : ∀ (a : 𝒪) (ha : aeval a P = 0) x,
      adjoinRootEval Q a (haQ a ha) (adjoinRootEval P (AdjoinRoot.root Q) hrQ x) = adjoinRootEval P a ha x := by
    intro a ha x
    have e : ((adjoinRootEval Q a (haQ a ha)).restrictScalars T).comp (adjoinRootEval P (AdjoinRoot.root Q) hrQ) = adjoinRootEval P a ha :=
      AdjoinRoot.algHom_ext (by rw [AlgHom.comp_apply, adjoinRootEval_root, AlgHom.restrictScalars_apply, adjoinRootEval_root, adjoinRootEval_root])
    rw [← e]; rfl
  have h0Q : aeval (0 : ResidueField 𝒪) Q = 0 := aeval_zero_res (hQlow 0 hpos)
  have hev0 : ∀ x, adjoinRootEval Q (0 : ResidueField 𝒪) h0Q (adjoinRootEval P (AdjoinRoot.root Q) hrQ x) =
      adjoinRootEval P (0 : ResidueField 𝒪) (root_zero hP hl2 hG _ hk) x := by
    intro x
    have e : ((adjoinRootEval Q (0 : ResidueField 𝒪) h0Q).restrictScalars T).comp (adjoinRootEval P (AdjoinRoot.root Q) hrQ) =
        adjoinRootEval P (0 : ResidueField 𝒪) (root_zero hP hl2 hG _ hk) :=
      AdjoinRoot.algHom_ext (by rw [AlgHom.comp_apply, adjoinRootEval_root, AlgHom.restrictScalars_apply, adjoinRootEval_root, adjoinRootEval_root])
    rw [← e]; rfl
  set ι := adjoinRootEval P (AdjoinRoot.root Q) hrQ with hι
  set χ := TeichmullerLift.teich 𝒪 (l := l) with hχdef
  set t' : AdjoinRoot Q := ∑ i : (ZMod l)ˣ, algebraMap 𝒪 _ (χ i ^ (l - 2)) * ι (sNmul hP hG (i : ZMod l).val) with ht'
  set R : AdjoinRoot Q := ∑ i : (ZMod l)ˣ, algebraMap 𝒪 _ (χ i ^ (l - 2)) * ι (mulCoordQuotient hP hG (i : ZMod l).val) with hR
  have htR : t' = AdjoinRoot.root Q * R := by
    rw [ht', hR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulCoord_eq_root_mul_quotient, map_mul, hι, adjoinRootEval_root]; ring
  have hRu : IsUnit R := by
    refine unit_of_res hQm hpos hQlow R ?_
    have hterm : ∀ i : (ZMod l)ˣ, adjoinRootEval Q (0 : ResidueField 𝒪) h0Q (algebraMap 𝒪 _ (χ i ^ (l - 2)) *
        ι (mulCoordQuotient hP hG (i : ZMod l).val)) = 1 := by
      intro i
      rw [map_mul, AlgHom.commutes, hev0, tangent hP hl2 hG _ hk, map_pow, ResidueField.algebraMap_eq,
        (hχ (i : ZMod l)).1, ZMod.natCast_val, ← ZMod.castHom_apply (h := dvd_refl l), ← pow_succ,
        show l - 2 + 1 = l - 1 by omega]
      exact TeichmullerLift.cast_pow 𝒪 _ i.ne_zero
    have hsum : adjoinRootEval Q (0 : ResidueField 𝒪) h0Q R = ((l - 1 : ℕ) : ResidueField 𝒪) := by
      rw [hR, map_sum, Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_const, Finset.card_univ,
        ZMod.card_units, nsmul_eq_mul, mul_one]
    rw [hsum]; exact TeichmullerLift.sub_one_ne 𝒪
  have hχ0 : χ 0 = 0 := TeichmullerLift.teich_zero 𝒪
  have hχmul : ∀ j k, χ (j * k) = χ j * χ k := TeichmullerLift.teich_mul 𝒪
  have hχ1 : χ 1 = 1 := TeichmullerLift.mu_inj (TeichmullerLift.sub_one_ne 𝒪) ((hχ 1).2 one_ne_zero) (one_pow _)
    (by rw [(hχ 1).1, map_one, map_one])
  set U : 𝒪 := ∑ j : (ZMod l)ˣ, χ j ^ (l - 2) * multipleRoot hP hG h₁ (j : ZMod l).val with hU
  have e1 : ∀ k : ZMod l, adjoinRootEval Q _ (haQ _ (multipleRoot_root hP hG h₁ k.val)) t' =
      ∑ i : (ZMod l)ˣ, χ i ^ (l - 2) * multipleRoot hP hG h₁ ((i : ZMod l) * k).val := by
    intro k
    rw [ht', map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, hevι _ (multipleRoot_root hP hG h₁ k.val), eval_multipleRoot_mulCoord, ZMod.val_mul,
      ← multipleRoot_mod hP hG h₁ hz hl hcard]
  have hval : ∀ k : ZMod l, adjoinRootEval Q _ (haQ _ (multipleRoot_root hP hG h₁ k.val)) t' = χ k * U := by
    intro k
    rw [e1]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [mul_zero, ZMod.val_zero, multipleRoot_zero, Finset.sum_const_zero, hχ0, zero_mul]
    · have hp : χ k ^ (l - 2) * χ k = 1 := by
        rw [← pow_succ, show l - 2 + 1 = l - 1 by omega]; exact (hχ k).2 hk0
      let ku : (ZMod l)ˣ := (Ne.isUnit hk0).unit
      rw [hU, Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulRight ku) _ _ fun i => ?_
      simp only [Equiv.coe_mulRight, Units.val_mul, ku, IsUnit.unit_spec]
      rw [hχmul, mul_pow]
      linear_combination (-(χ i ^ (l - 2) * multipleRoot hP hG h₁ ((i : ZMod l) * k).val)) * hp
  have hone : (1 : ZMod l).val = 1 := by
    have : Fact (1 < l) := ⟨hl.one_lt⟩
    exact ZMod.val_one l
  have hu : adjoinRootEval Q z₁ (haQ z₁ h₁) t' = U := by
    rw [adjoinRootEval_congr Q (show z₁ = multipleRoot hP hG h₁ (1 : ZMod l).val by rw [hone, multipleRoot_one]) (haQ z₁ h₁)
      (haQ _ (multipleRoot_root hP hG h₁ _)), hval, hχ1, one_mul]
  have h0Z : (0 : 𝒪) ∈ rootsO 𝒪 P := (mem_rootsO hP.monic 0).2 (by
    have := multipleRoot_root hP hG h₁ 0; rwa [multipleRoot_zero] at this)
  have hpow : t' ^ l - algebraMap 𝒪 (AdjoinRoot Q) (U ^ (l - 1)) * t' = 0 := by
    refine eq_zero_of_eval hQm hpos (rootsO 𝒪 P) (by rw [hcard, hQd])
      (fun a ha => haQ a ((mem_rootsO hP.monic a).1 ha)) _ (fun a ha => ?_)
    obtain ⟨m, hm, rfl⟩ := exists_multipleRoot_eq hP hG h₁ hz hl hcard ha
    have hv : adjoinRootEval Q _ (haQ _ ((mem_rootsO hP.monic _).1 ha)) t' = χ (m : ZMod l) * U := by
      rw [adjoinRootEval_congr Q (show multipleRoot hP hG h₁ m = multipleRoot hP hG h₁ (m : ZMod l).val by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hm]) _ (haQ _ (multipleRoot_root hP hG h₁ _)), hval]
    rw [map_sub, map_pow, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, hv]
    by_cases hk0 : (m : ZMod l) = 0
    · rw [hk0, hχ0, zero_mul, zero_pow hl.ne_zero, mul_zero, sub_zero]
    · have h1 := (hχ _).2 hk0
      have hsp : ∀ x : 𝒪, x ^ l = x ^ (l - 1) * x := fun x => by
        rw [← pow_succ, show l - 1 + 1 = l by omega]
      rw [mul_pow, hsp (χ _), hsp U, h1]; ring
  refine ⟨t', ↑hRu.unit⁻¹, U ^ (l - 1), ?_, sub_eq_zero.1 hpow, ?_⟩
  · rw [htR, mul_assoc, IsUnit.mul_val_inv, mul_one]
  · have hUa : Associated U z₁ := by
      rw [← hu, htR, map_mul, adjoinRootEval_root]
      exact (associated_mul_unit_right z₁ _ (hRu.map _)).symm
    have hco := coeff_one_assoc hQm (rootsO 𝒪 P) (by rw [hcard, hQd])
      (fun a ha => haQ a ((mem_rootsO hP.monic a).1 ha)) h0Z z₁ hassoc
    rw [hQd, coeff_map] at hco
    exact (hUa.pow_pow).trans hco.symm

end RootEvaluationCongruence
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Polynomial
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace KernelGroupTeichmullerCoord
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {𝒪 : ValuationSubring Ω} {T : Type}
  [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Algebra T 𝒪] [Algebra T Ω] [IsScalarTower T 𝒪 Ω]
  [IsLocalHom (algebraMap T 𝒪)] [FaithfulSMul T Ω]

theorem kernel_at_place_isGroup {R : Type} [CommRing R] (L : SplitPlaceIdempotents O W) (X : AbelianSchemeWithAction O R g) (w : W) {Y : AbS R g} (f : Hom X.X Y) :
    (L.KernelAtPlace w f).IsGrp := fun A _ _ => by
  refine ⟨⟨map_zero _, 0, by simp, by simp [orderActionOnPoints]⟩, fun x y hx hy => ⟨by rw [map_sub, hx.1, hy.1, sub_self], ?_⟩⟩
  obtain ⟨n, h1, h2⟩ := hx.2
  obtain ⟨n', h1', h2'⟩ := hy.2
  refine ⟨n + n', ?_, ?_⟩
  · have ex' : L.l ^ (n + n') • x = 0 := by rw [add_comm, pow_add, mul_smul, h1, smul_zero]
    have ey' : L.l ^ (n + n') • y = 0 := by rw [pow_add, mul_smul, h1', smul_zero]
    rw [smul_sub, ex', ey', sub_self]
  · have ex : orderActionOnPoints X.i ((1 - L.e w) ^ (n + n')) x = orderActionOnPoints X.i ((1 - L.e w) ^ n') (orderActionOnPoints X.i ((1 - L.e w) ^ n) x) := by
      rw [← UnitaryShimuraModels.FiniteSubgroupOrder.orderActionOnPoints_mul_apply, ← pow_add, add_comm]
    have ey : orderActionOnPoints X.i ((1 - L.e w) ^ (n + n')) y = orderActionOnPoints X.i ((1 - L.e w) ^ n) (orderActionOnPoints X.i ((1 - L.e w) ^ n') y) := by
      rw [← UnitaryShimuraModels.FiniteSubgroupOrder.orderActionOnPoints_mul_apply, ← pow_add]
    simp only [orderActionOnPoints] at ex ey h2 h2' ⊢
    rw [map_sub, ex, ey, h2, h2', map_zero, map_zero, sub_self]

theorem exists_teichmuller_coordinate (hGK : KernelsOnGeometricGenericFibre) (w : W) (hl : (L.l : T) ∈ maximalIdeal T) {Y Z : AbelianSchemeWithAction O T g}
    {ρ : Hom Y.X Z.X} (hρ : IsLinearQuasiInvertible ρ) (hd : L.HasKernelDegreeAtPlace w ρ 1) {P : T[X]} {x₀ : Y.X.P (AdjoinRoot P)}
    (hP : IsMono Y.X (L.KernelAtPlace w ρ) L.l P x₀) :
    ∃ (t' b : AdjoinRoot (P.map (algebraMap T 𝒪))) (c : 𝒪), AdjoinRoot.root (P.map (algebraMap T 𝒪)) = t' * b ∧
      t' ^ L.l = algebraMap 𝒪 (AdjoinRoot (P.map (algebraMap T 𝒪))) c * t' ∧
      Associated c (algebraMap T 𝒪 (P.coeff 1)) := by
  have hgrp : (L.KernelAtPlace w ρ).IsGrp := kernel_at_place_isGroup L Y w ρ
  have hc := (hGK O W L g Ω T w Y Z ρ hρ).1 1 hd
  rw [pow_one] at hc
  have hlow : ∀ i < L.l, algebraMap T 𝒪 (P.coeff i) ∈ maximalIdeal 𝒪 := fun i hi => by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact (mem_maximalIdeal _).1 (hP.low i hi) (isUnit_of_map_unit _ _ hu)
  exact RootEvaluationCongruence.core hP hgrp L.prime hlow (EtaleKernelFrobenius.res_l_zero hl) hc

end KernelGroupTeichmullerCoord
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Polynomial
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace TeichmullerCoordinate
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {𝒪 : ValuationSubring Ω} {T : Type}
  [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Algebra T 𝒪] [Algebra T Ω] [IsScalarTower T 𝒪 Ω]
  [IsLocalHom (algebraMap T 𝒪)] [FaithfulSMul T Ω]

theorem teich_odd (K : IwahoriModel.LocalIsogenyCalculus) (hG : KernelsOnGeometricGenericFibre) (hS : IntegralPointsReduction) (w : W) (hl : (L.l : T) ∈ maximalIdeal T) {Y Z : AbelianSchemeWithAction O T g}
    {ρ : Hom Y.X Z.X} (hρ : IsLinearQuasiInvertible ρ) (hd : L.HasKernelDegreeAtPlace w ρ 1) {P : T[X]} {x₀ : Y.X.P (AdjoinRoot P)}
    (hP : IsMono Y.X (L.KernelAtPlace w ρ) L.l P x₀) (h2 : L.l ≠ 2) :
    ∃ (t' b : AdjoinRoot (P.map (algebraMap T 𝒪))) (c : 𝒪), AdjoinRoot.root (P.map (algebraMap T 𝒪)) = t' * b ∧
      t' ^ L.l = algebraMap 𝒪 (AdjoinRoot (P.map (algebraMap T 𝒪))) c * t' ∧
      Associated c (algebraMap T 𝒪 (P.coeff 1)) :=
  KernelGroupTeichmullerCoord.exists_teichmuller_coordinate hG w hl hρ hd hP

theorem teich_coord (K : IwahoriModel.LocalIsogenyCalculus) (hG : KernelsOnGeometricGenericFibre) (hS : IntegralPointsReduction) (w : W) (hl : (L.l : T) ∈ maximalIdeal T) {Y Z : AbelianSchemeWithAction O T g}
    {ρ : Hom Y.X Z.X} (hρ : IsLinearQuasiInvertible ρ) (hd : L.HasKernelDegreeAtPlace w ρ 1) {P : T[X]} {x₀ : Y.X.P (AdjoinRoot P)}
    (hP : IsMono Y.X (L.KernelAtPlace w ρ) L.l P x₀) :
    ∃ (t' b : AdjoinRoot (P.map (algebraMap T 𝒪))) (c : 𝒪), AdjoinRoot.root (P.map (algebraMap T 𝒪)) = t' * b ∧
      t' ^ L.l = algebraMap 𝒪 (AdjoinRoot (P.map (algebraMap T 𝒪))) c * t' ∧
      Associated c (algebraMap T 𝒪 (P.coeff 1)) := by
  by_cases h2 : L.l = 2
  · refine ⟨AdjoinRoot.root _, 1, -algebraMap T 𝒪 (P.coeff 1), (mul_one _).symm, ?_, (Associated.refl _).neg_left⟩
    have hm : (P.map (algebraMap T 𝒪)).Monic := hP.monic.map _
    have hdg : (P.map (algebraMap T 𝒪)).natDegree = 2 := by rw [hP.monic.natDegree_map, hP.deg, h2]
    have key : ∀ (A : Type) [CommRing A] [Algebra 𝒪 A] (r : A), aeval r (P.map (algebraMap T 𝒪)) = 0 →
        r ^ 2 = algebraMap 𝒪 A (-algebraMap T 𝒪 (P.coeff 1)) * r := by
      intro A _ _ r hr
      rw [hm.as_sum, hdg] at hr
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, map_add, map_pow, aeval_X, map_mul, aeval_C,
        coeff_map, hP.zero, map_zero, zero_add, pow_zero, pow_one, mul_one] at hr
      rw [map_neg]
      linear_combination hr
    rw [h2]
    exact key _ _ (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
  · exact teich_odd K hG hS w hl hρ hd hP h2

include 𝒪 in
theorem coeff_all (K : IwahoriModel.LocalIsogenyCalculus) (hG : KernelsOnGeometricGenericFibre) (hS : IntegralPointsReduction) (w : W) (hl : (L.l : T) ∈ maximalIdeal T) {Y Z : AbelianSchemeWithAction O T g}
    {ρ : Hom Y.X Z.X} (hρ : IsLinearQuasiInvertible ρ) (hd : L.HasKernelDegreeAtPlace w ρ 1) {P : T[X]} {x₀ : Y.X.P (AdjoinRoot P)}
    (hP : IsMono Y.X (L.KernelAtPlace w ρ) L.l P x₀) (h1 : (L.l : T) ∣ P.coeff 1) : ∀ i < L.l, (L.l : T) ∣ P.coeff i := by
  obtain ⟨t', b, c, hr, ht, hc⟩ := teich_coord (𝒪 := 𝒪) K hG hS w hl hρ hd hP
  have hlc : (L.l : 𝒪) ∣ c := by
    rw [hc.dvd_iff_dvd_right, ← map_natCast (algebraMap T 𝒪)]
    exact map_dvd _ h1
  obtain ⟨G, hG'⟩ := RootCoefficientDivisibility.root_pow_of_coord t' b c hr ht hlc
  exact RootCoefficientDivisibility.coeff_of_root hP.monic hP.deg G hG'

end TeichmullerCoordinate
open TeichmullerCoordinate EtaleKernelFrobenius MonogenicKernelFrobenius in
theorem stepS (K : IwahoriModel.LocalIsogenyCalculus) (hF : FrCalc) (hG : KernelsOnGeometricGenericFibre) (hS : IntegralPointsReduction) (hM : StepKernelEtaleOrMonogenic) : StepDegreeOneIffFrobeniusKills := by
  intro O _ _ _ _ _ W _ L g Ω _ _ _ 𝒪 T _ _ _ _ _ _ _ _ E w hl Y Z ρ δ hρ hd hδ Y₀ Z₀ Y₀' a b ρ₀ τ ha hb hm
  obtain ⟨-, hc, -⟩ := hM O W L g Ω 𝒪 T E w hl Y Z ρ hρ hd
  rcases hc with ⟨-, hx, hu⟩ | ⟨-, P, x₀, hP, hδP⟩
  · refine iff_of_false ?_ (not_dvd_frobenius_of_etale K w hl hρ hx τ ha hb hm)
    intro hdvd
    exact (mem_maximalIdeal _).1 hl (isUnit_of_dvd_unit hdvd (hu δ hδ))
  · rw [dvd_frobenius_iff_dvd_coeff K w hl hρ hP τ ha hb hm, (hδP δ hδ).dvd_iff_dvd_right]
    refine ⟨fun h => coeff_all (𝒪 := 𝒪) K hG hS w hl hρ hd hP h, fun h => h 1 ?_⟩
    exact L.prime.one_lt
end UnitaryVanishing
end
end
