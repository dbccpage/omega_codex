import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.KernelIntertwining
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace QuotientAnnihilation
open T InvariantMapsStatements
theorem quo_kill {A R Γ : Type} [CommRing A] [CommRing R] [Group Γ] (F G : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (𝔞 : Ideal R)
    (h : F = G ⋙ idealQuotientRepFunctor 𝔞) (x : R) (hx : x ∈ 𝔞) (X : ModuleCat.{0} A) (w : (F.obj X).V) : x • w = 0 := by
  subst h
  induction w using Submodule.Quotient.induction_on with
  | H v =>
    show Submodule.Quotient.mk (x • v) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul hx Submodule.mem_top
theorem ann_holds : ConjugateDeltaEqOne := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc n r' hr X v
  have hle : Ideal.span (Set.range fun z : PlaceRankIndex q m => ((𝒬₂.δ J n (Fin.natAdd q z.1, z.2) : (𝒬₂.R J n)ˣ) : 𝒬₂.R J n) - 1) ≤
      NormFunctor.diamondEliminationIdeal (𝒬₂.δ J n) (𝒬₂.P J η c₂ n) := by
    rw [Ideal.span_le]
    rintro _ ⟨z, rfl⟩
    have hP : 𝒬₂.P J η c₂ n (Fin.natAdd q z.1, z.2) = 0 := by
      exact Finset.sum_eq_zero fun a _ => by rw [(hc n z.1 z.2 a).2, map_zero, mul_zero]
    have := Ideal.subset_span (Set.mem_range_self (f := fun y : PlaceRankIndex (q + q) m =>
      ((𝒬₂.δ J n y : (𝒬₂.R J n)ˣ) : 𝒬₂.R J n) - 1 - 𝒬₂.P J η c₂ n y) ((Fin.natAdd q z.1, z.2) : PlaceRankIndex (q + q) m))
    rw [hP, sub_zero] at this
    exact this
  apply Pk₂.hD.inj n X
  rw [Pk₂.hD.lin, map_zero]
  exact quo_kill _ _ _ (Pk₂.hE.F n) _ (hle hr) X _
end QuotientAnnihilation
end Classicality
end
end
section

namespace Classicality
theorem conjugatePlacesExtension_of (h₁ : InvariantMapsStatements.InvariantMapsConstruction) (h₂ : InvariantMapsStatements.InvariantsGenerated) : T.ConjugatePlacesExtension := InvariantMapsStatements.asm h₁ h₂ QuotientAnnihilation.ann_holds
end Classicality

end
section

open ChangeOfWeight MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ExponentKillingStatements
open T InvariantMapsStatements
section
variable {T : Type} [CommRing T] {q m M : ℕ}
def killExponents (Bd Bt : Set (Fin (q + q))) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex (q + q) m) M →+ NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex (q + q) m) M where
  toFun p := (fun z => if z.1 ∈ Bd then 0 else p.1 z, fun z => if z.1 ∈ Bt then 0 else p.2 z)
  map_zero' := by ext z <;> simp
  map_add' p p' := by ext z <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> split_ifs <;> simp
variable (T q m M) in
def killExponentsRingHom (Bd Bt : Set (Fin (q + q))) : LevelLaurentRing T (q + q) m M →+* LevelLaurentRing T (q + q) m M :=
  AddMonoidAlgebra.mapDomainRingHom T (killExponents (M := M) (m := m) Bd Bt)
variable (q) in
def upperBlocks₂ (k : ℕ) : Set (Fin (q + q)) := {b | q + k ≤ b.val}
def IsInv (y : LevelLaurentRing T (q + q) m M) : Prop := ∀ w : NormFunctor.WQ (q + q) m, w • y = y
variable (T q m M) in
def conjDeltaSubOneIdeal : Ideal (LevelLaurentRing T (q + q) m M) :=
  Ideal.span (Set.range fun z : PlaceRankIndex q m => ((laurentDeltaUnit T (q + q) m M (Fin.natAdd q z.1, z.2) : (LevelLaurentRing T (q + q) m M)ˣ) : LevelLaurentRing T (q + q) m M) - 1)
def TruncatedInvariantsMem (S : Subring (LevelLaurentRing T (q + q) m M)) (k : ℕ) : Prop :=
  ∀ y, IsInv y → killExponentsRingHom T q m M (upperBlocks₂ q 0) ∅ y = y → killExponentsRingHom T q m M ∅ (upperBlocks₂ q k) y = y → y ∈ S
end
def GenDel : Prop := ∀ (T : Type) [CommRing T] (q m M : ℕ) (S : Subring (LevelLaurentRing T (q + q) m M)),
  (∀ y, IsInv y → y ∈ conjDeltaSubOneIdeal T q m M → y ∈ S) → (∀ y, IsInv y → killExponentsRingHom T q m M (upperBlocks₂ q 0) ∅ y = y → y ∈ S) → ∀ y, IsInv y → y ∈ S
def GenStep : Prop := ∀ (T : Type) [CommRing T] (q m M : ℕ) (S : Subring (LevelLaurentRing T (q + q) m M)) (k : ℕ) (hk : k < q),
  (∀ a, 0 < a → a ≤ m → NormFunctor.elementarySymmetricValue (fun b => ((levelLaurentUnit T (q + q) m M (Fin.natAdd q ⟨k, hk⟩, b) : (LevelLaurentRing T (q + q) m M)ˣ) : LevelLaurentRing T (q + q) m M)) a ∈ S) →
  (∀ u, IsInv u → u * NormFunctor.elementarySymmetricValue (fun b => ((levelLaurentUnit T (q + q) m M (Fin.natAdd q ⟨k, hk⟩, b) : (LevelLaurentRing T (q + q) m M)ˣ) : LevelLaurentRing T (q + q) m M)) m = 1 → u ∈ S) →
  TruncatedInvariantsMem S k → TruncatedInvariantsMem S (k + 1)
def GenBase : Prop := ∀ (F : Type) [Field F] [NumberField F] (l q m : ℕ) (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData F l q U) (Λ₂ : AuxiliaryLocalData F l (q + q) U)
  (ℋ ℋ₂ : Type) [Group ℋ] [Group ℋ₂] (A : Type) [CommRing A] (𝒬 : GlobalLevelData Λ m ℋ) (𝒬₂ : GlobalLevelData Λ₂ m ℋ₂) (J : Ideal A) (n : ℕ), 0 < m →
  TruncatedInvariantsMem ((Subring.closure (InvariantGenerators 𝒬 𝒬₂ J n)).map (InvariantRing.val _ _)) 0
end ExponentKillingStatements
end Classicality
end
end
section

open ChangeOfWeight MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace GenerationAssembly
open T InvariantMapsStatements ExponentKillingStatements
theorem kil_empty_empty_eq_id (T : Type) [CommRing T] (q m M : ℕ) : killExponentsRingHom T q m M ∅ ∅ = RingHom.id _ := by
  have e : killExponents (M := M) (m := m) (q := q) ∅ ∅ = AddMonoidHom.id _ := by
    ext p z <;> simp [killExponents]
  unfold killExponentsRingHom
  rw [e, AddMonoidAlgebra.mapDomainRingHom_id]
  rfl
theorem blk_top (q : ℕ) : upperBlocks₂ q q = ∅ := by
  ext b; simp only [upperBlocks₂, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]; omega
theorem esymm_inv₂ (T : Type) [CommRing T] (q m M : ℕ) (i : Fin (q + q)) (a : ℕ) (ha : 0 < a) (ham : a ≤ m) :
    IsInv (NormFunctor.elementarySymmetricValue (fun b => ((levelLaurentUnit T (q + q) m M (i, b) : (LevelLaurentRing T (q + q) m M)ˣ) : LevelLaurentRing T (q + q) m M)) a) := by
  intro w
  have h := NormFunctor.DiamondLaurentRing.alpha_fix (T := T) (M := M) (q + q) m w (X (i, ⟨a - 1, by omega⟩))
  rw [NormFunctor.DiamondLaurentRing.alpha_X] at h
  have e : (a - 1) + 1 = a := by omega
  simp only [e] at h
  exact h
theorem inv_inv (T : Type) [CommRing T] (q m M : ℕ) (e u : LevelLaurentRing T (q + q) m M) (he : IsInv e) (hu : u * e = 1) : IsInv u := by
  intro w
  have h1 : (w • u) * e = 1 := by
    have := congrArg (fun x => w • x) hu
    simp only [smul_mul', smul_one, he w] at this
    exact this
  calc w • u = (w • u) * (e * u) := by rw [mul_comm e u, hu, mul_one]
    _ = u := by rw [← mul_assoc, h1, one_mul]
theorem gen_of (hD : GenDel) (hS : GenStep) (hB : GenBase) : InvariantsGenerated := by
  intro F _ _ l q m U Λ Λ₂ ℋ ℋ₂ _ _ A _ 𝒬 𝒬₂ J n hm r'
  set S := (Subring.closure (InvariantGenerators 𝒬 𝒬₂ J n)).map (InvariantRing.val _ _) with hSdef
  have hH : ∀ k, k ≤ q → TruncatedInvariantsMem S k := by
    intro k
    induction k with
    | zero => intro _; exact hB F l q m U Λ Λ₂ ℋ ℋ₂ A 𝒬 𝒬₂ J n hm
    | succ k ih =>
      intro hk
      refine hS (𝒬₂.T J n) q m (l ^ n) S k (by omega) (fun a ha ham => ?_) (fun u hu hue => ?_) (ih (by omega))
      · refine ⟨⟨_, esymm_inv₂ (𝒬₂.T J n) q m (l ^ n) _ a ha ham⟩, Subring.subset_closure ?_, rfl⟩
        exact Or.inl (Or.inl (Or.inr ⟨⟨k, by omega⟩, a, ha, ham, rfl⟩))
      · have he := esymm_inv₂ (𝒬₂.T J n) q m (l ^ n) (Fin.natAdd q ⟨k, by omega⟩) m hm le_rfl
        refine ⟨⟨u, hu⟩, Subring.subset_closure ?_, rfl⟩
        exact Or.inl (Or.inr ⟨⟨k, by omega⟩, ⟨_, he⟩, rfl, Subtype.ext hue⟩)
  have key : ∀ y : 𝒬₂.R J n, IsInv y → y ∈ S := by
    refine hD (𝒬₂.T J n) q m (l ^ n) S (fun y hy hyI => ?_) (fun y hy hk => ?_)
    · exact ⟨⟨y, hy⟩, Subring.subset_closure (Or.inr hyI), rfl⟩
    · have := hH q le_rfl y hy hk
      rw [blk_top, kil_empty_empty_eq_id] at this
      exact this rfl
  obtain ⟨x, hx, hxe⟩ := key (InvariantRing.val _ _ r') r'.2
  have : x = r' := Subtype.ext hxe
  rw [← this]; exact hx
end GenerationAssembly
end Classicality
end
end
section

open ChangeOfWeight MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace SingleMonomialInvariance
open ExponentKillingStatements
variable {T : Type} [CommRing T] {q m M : ℕ}
variable (T q m M) in
def singleTerm₂ (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex (q + q) m) M) (c : T) : LevelLaurentRing T (q + q) m M := AddMonoidAlgebra.single p c
theorem ind {P : LevelLaurentRing T (q + q) m M → Prop} (y : LevelLaurentRing T (q + q) m M) (h0 : P 0) (ha : ∀ a b, P a → P b → P (a + b))
    (hs : ∀ p c, P (singleTerm₂ T q m M p c)) : P y :=
  AddMonoidAlgebra.induction_linear (motive := P) y h0 ha hs
theorem single_mul_single_laurent (a b : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex (q + q) m) M) (c c' : T) :
    singleTerm₂ T q m M a c * singleTerm₂ T q m M b c' = singleTerm₂ T q m M (a + b) (c * c') := AddMonoidAlgebra.single_mul_single a b c c'
theorem single_add_laurent (a : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex (q + q) m) M) (c c' : T) :
    singleTerm₂ T q m M a (c + c') = singleTerm₂ T q m M a c + singleTerm₂ T q m M a c' := AddMonoidAlgebra.single_add _ _ _
theorem single_zero_laurent (a : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex (q + q) m) M) : singleTerm₂ T q m M a 0 = 0 := AddMonoidAlgebra.single_zero _
theorem weyl_smul_single (w : NormFunctor.WQ (q + q) m) (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex (q + q) m) M) (c : T) :
    w • singleTerm₂ T q m M p c = singleTerm₂ T q m M (NormFunctor.DiamondLaurentRing.exponentPermEquiv _ w p) c := NormFunctor.DiamondLaurentRing.smul_single _ w p c
theorem kil_sgl_eq_sgl_kilE (Bd Bt : Set (Fin (q + q))) (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex (q + q) m) M) (c : T) :
    killExponentsRingHom T q m M Bd Bt (singleTerm₂ T q m M p c) = singleTerm₂ T q m M (killExponents Bd Bt p) c := AddMonoidAlgebra.mapDomain_single
theorem kilE_eqvW_comm (Bd Bt : Set (Fin (q + q))) (w : NormFunctor.WQ (q + q) m) (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex (q + q) m) M) :
    killExponents Bd Bt (NormFunctor.DiamondLaurentRing.exponentPermEquiv _ w p) = NormFunctor.DiamondLaurentRing.exponentPermEquiv _ w (killExponents Bd Bt p) := by
  ext z <;> rfl
theorem kilE_idempotent (Bd Bt : Set (Fin (q + q))) (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex (q + q) m) M) :
    killExponents Bd Bt (killExponents Bd Bt p) = killExponents (M := M) Bd Bt p := by
  ext z <;> simp only [killExponents, AddMonoidHom.coe_mk, ZeroHom.coe_mk] <;> split_ifs <;> rfl
theorem kil_smul_comm (Bd Bt : Set (Fin (q + q))) (w : NormFunctor.WQ (q + q) m) (y : LevelLaurentRing T (q + q) m M) :
    killExponentsRingHom T q m M Bd Bt (w • y) = w • killExponentsRingHom T q m M Bd Bt y := by
  induction y using ind with
  | h0 => simp only [smul_zero, map_zero]
  | ha a b h1 h2 => rw [smul_add, map_add, map_add, h1, h2, smul_add]
  | hs p c => rw [weyl_smul_single, kil_sgl_eq_sgl_kilE, kil_sgl_eq_sgl_kilE, weyl_smul_single, kilE_eqvW_comm]
theorem kil_idempotent (Bd Bt : Set (Fin (q + q))) (y : LevelLaurentRing T (q + q) m M) :
    killExponentsRingHom T q m M Bd Bt (killExponentsRingHom T q m M Bd Bt y) = killExponentsRingHom T q m M Bd Bt y := by
  induction y using ind with
  | h0 => simp only [map_zero]
  | ha a b h1 h2 => rw [map_add, map_add, h1, h2]
  | hs p c => rw [kil_sgl_eq_sgl_kilE, kil_sgl_eq_sgl_kilE, kilE_idempotent]
theorem isInvariant_kill (Bd Bt : Set (Fin (q + q))) {y : LevelLaurentRing T (q + q) m M} (hy : IsInv y) : IsInv (killExponentsRingHom T q m M Bd Bt y) := by
  intro w; rw [← kil_smul_comm, hy w]
theorem inv_sub {y y' : LevelLaurentRing T (q + q) m M} (hy : IsInv y) (hy' : IsInv y') : IsInv (y - y') := by
  intro w; rw [smul_sub, hy w, hy' w]
theorem inv_mul {y y' : LevelLaurentRing T (q + q) m M} (hy : IsInv y) (hy' : IsInv y') : IsInv (y * y') := by
  intro w; rw [smul_mul', hy w, hy' w]
end SingleMonomialInvariance
end Classicality
end
end
section

open ChangeOfWeight MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace DeltaIdealMembership
open ExponentKillingStatements SingleMonomialInvariance
variable {T : Type} [CommRing T] {q m M : ℕ}
variable (T q m M) in
def trivialExponents : AddSubgroup (NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex (q + q) m) M) where
  carrier := {d | Ideal.Quotient.mk (conjDeltaSubOneIdeal T q m M) (singleTerm₂ T q m M d 1) = 1}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [← mul_one (1 : T), ← single_mul_single_laurent, map_mul, ha, hb, mul_one]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    rw [show singleTerm₂ T q m M 0 1 = 1 from AddMonoidAlgebra.one_def.symm, map_one]
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    have e : singleTerm₂ T q m M (-a) 1 * singleTerm₂ T q m M a 1 = 1 := by
      rw [single_mul_single_laurent, neg_add_cancel, mul_one]; exact AddMonoidAlgebra.one_def.symm
    have := congrArg (Ideal.Quotient.mk (conjDeltaSubOneIdeal T q m M)) e
    rwa [map_mul, ha, mul_one, map_one] at this
theorem gen_mem (z : PlaceRankIndex (q + q) m) (hz : z.1 ∈ upperBlocks₂ q 0) : ((Pi.single z 1, 0) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex (q + q) m) M) ∈ trivialExponents T q m M := by
  show Ideal.Quotient.mk _ _ = 1
  rw [← map_one (Ideal.Quotient.mk (conjDeltaSubOneIdeal T q m M)), Ideal.Quotient.eq]
  simp only [upperBlocks₂, Set.mem_ofPred_eq, add_zero] at hz
  refine Ideal.subset_span ⟨(⟨z.1.val - q, by omega⟩, z.2), ?_⟩
  have e : ((Fin.natAdd q ⟨z.1.val - q, by omega⟩, z.2) : PlaceRankIndex (q + q) m) = z := Prod.ext (Fin.ext (by simp; omega)) rfl
  simp only [e]
  unfold singleTerm₂ laurentDeltaUnit NormFunctor.DiamondLaurentRing.diamondLaurentDeltaUnit
  congr 1
  show AddMonoidAlgebra.single _ _ = _
  congr
  exact Subsingleton.elim _ _
theorem dec_eq (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex (q + q) m) M) :
    p = killExponents (upperBlocks₂ q 0) ∅ p + ∑ z, (if z.1 ∈ upperBlocks₂ q 0 then ((p.1 z).cast : ℤ) else 0) • ((Pi.single z 1, 0) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex (q + q) m) M) := by
  ext z
  · simp only [killExponents, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_add, Pi.add_apply, Prod.fst_sum, Finset.sum_apply,
      Prod.smul_fst, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    split_ifs <;> simp
  · simp only [killExponents, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.snd_add, Pi.add_apply, Prod.snd_sum,
      Prod.smul_snd, smul_zero, Finset.sum_const_zero]
    split_ifs <;> simp_all
theorem dec_mem (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex (q + q) m) M) :
    ∑ z, (if z.1 ∈ upperBlocks₂ q 0 then ((p.1 z).cast : ℤ) else 0) • ((Pi.single z 1, 0) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex (q + q) m) M) ∈ trivialExponents T q m M := by
  refine AddSubgroup.sum_mem _ fun z _ => ?_
  split_ifs with h
  · exact AddSubgroup.zsmul_mem _ (gen_mem z h) _
  · rw [zero_smul]; exact AddSubgroup.zero_mem _
theorem sub_mem (y : LevelLaurentRing T (q + q) m M) : y - killExponentsRingHom T q m M (upperBlocks₂ q 0) ∅ y ∈ conjDeltaSubOneIdeal T q m M := by
  induction y using ind with
  | h0 => simp
  | ha a b h1 h2 =>
    rw [map_add, add_sub_add_comm]; exact Ideal.add_mem _ h1 h2
  | hs p c =>
    rw [kil_sgl_eq_sgl_kilE, ← Ideal.Quotient.eq]
    have h := dec_mem (T := T) p
    set d := ∑ z, (if z.1 ∈ upperBlocks₂ q 0 then ((p.1 z).cast : ℤ) else 0) • ((Pi.single z 1, 0) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex (q + q) m) M)
    have e : singleTerm₂ T q m M p c = singleTerm₂ T q m M (killExponents (upperBlocks₂ q 0) ∅ p) c * singleTerm₂ T q m M d 1 := by
      rw [single_mul_single_laurent, mul_one, ← dec_eq]
    rw [e, map_mul, show Ideal.Quotient.mk (conjDeltaSubOneIdeal T q m M) (singleTerm₂ T q m M d 1) = 1 from h, mul_one]
theorem del_holds : GenDel := by
  intro T _ q m M S hI hK y hy
  have h1 := hK _ (isInvariant_kill _ _ hy) (kil_idempotent _ _ y)
  have h2 := hI _ (inv_sub hy (isInvariant_kill (upperBlocks₂ q 0) ∅ hy)) (sub_mem y)
  have e : y = (y - killExponentsRingHom T q m M (upperBlocks₂ q 0) ∅ y) + killExponentsRingHom T q m M (upperBlocks₂ q 0) ∅ y := by ring
  rw [e]; exact S.add_mem h2 h1
end DeltaIdealMembership
end Classicality
end
end
section

open ChangeOfWeight MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace BlockProductMonomial
open ExponentKillingStatements SingleMonomialInvariance
variable {T : Type} [CommRing T] {q m M : ℕ} (K : Fin (q + q))
def nk (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex (q + q) m) M) : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun b => (p.2 (K, b)).toNat
def eK (e : Fin m →₀ ℕ) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex (q + q) m) M := (0, fun z => if z.1 = K then (e z.2 : ℤ) else 0)
variable (T q m M) in
def theta : LevelLaurentRing T (q + q) m M →+ MvPolynomial (Fin m) (LevelLaurentRing T (q + q) m M) :=
  (Finsupp.liftAddHom fun p => (monomial (nk K p)).toAddMonoidHom.comp
    { toFun := fun c => singleTerm₂ T q m M (killExponents {K} {K} p) c, map_zero' := single_zero_laurent _, map_add' := single_add_laurent _ }).comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
variable (T q m M) in
def xi : MvPolynomial (Fin m) (LevelLaurentRing T (q + q) m M) →+* LevelLaurentRing T (q + q) m M :=
  eval₂Hom (RingHom.id _) fun b => ((levelLaurentUnit T (q + q) m M (K, b) : (LevelLaurentRing T (q + q) m M)ˣ) : LevelLaurentRing T (q + q) m M)
theorem theta_single₂ (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex (q + q) m) M) (c : T) :
    theta T q m M K (singleTerm₂ T q m M p c) = monomial (nk K p) (singleTerm₂ T q m M (killExponents {K} {K} p) c) := by
  show Finsupp.liftAddHom _ (Finsupp.single p c) = _
  rw [Finsupp.liftAddHom_apply_single]; rfl
theorem single_eq_of (a : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex (q + q) m) M) :
    singleTerm₂ T q m M a 1 = AddMonoidAlgebra.of T (NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex (q + q) m) M) (Multiplicative.ofAdd a) := rfl
theorem coe_laurentTUnit_eq_single (z : PlaceRankIndex (q + q) m) :
    ((levelLaurentUnit T (q + q) m M z : (LevelLaurentRing T (q + q) m M)ˣ) : LevelLaurentRing T (q + q) m M) = singleTerm₂ T q m M (0, fun z' => if z' = z then 1 else 0) 1 := by
  unfold levelLaurentUnit NormFunctor.DiamondLaurentRing.tUnit singleTerm₂
  show AddMonoidAlgebra.single _ _ = _
  congr
  ext z'
  simp [Pi.single_apply]
theorem diamondLaurent_single_zero_one_eq_one : singleTerm₂ T q m M 0 1 = 1 := AddMonoidAlgebra.one_def.symm
theorem single_one_pow_laurent (a : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex (q + q) m) M) (n : ℕ) : singleTerm₂ T q m M a 1 ^ n = singleTerm₂ T q m M (n • a) 1 := by
  induction n with
  | zero => rw [pow_zero, zero_smul, diamondLaurent_single_zero_one_eq_one]
  | succ n ih => rw [pow_succ, ih, single_mul_single_laurent, mul_one, succ_nsmul]
theorem prod_single_one_laurent {ι : Type} (s : Finset ι) (a : ι → NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex (q + q) m) M) :
    ∏ b ∈ s, singleTerm₂ T q m M (a b) 1 = singleTerm₂ T q m M (∑ b ∈ s, a b) 1 := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, diamondLaurent_single_zero_one_eq_one]
  | insert b s hb ih => rw [Finset.prod_insert hb, Finset.sum_insert hb, ih, single_mul_single_laurent, mul_one]
theorem prod_t (e : Fin m →₀ ℕ) :
    (e.prod fun b n => ((levelLaurentUnit T (q + q) m M (K, b) : (LevelLaurentRing T (q + q) m M)ˣ) : LevelLaurentRing T (q + q) m M) ^ n) = singleTerm₂ T q m M (eK K e) 1 := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [coe_laurentTUnit_eq_single, single_one_pow_laurent]
  rw [prod_single_one_laurent]
  congr 1
  ext z
  · simp [Prod.fst_sum, eK]
  · obtain ⟨i, a⟩ := z
    simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_ite, smul_zero, eK, Prod.mk.injEq]
    by_cases h : i = K
    · subst h; simp
    · simp [h]
theorem xi_mono (e : Fin m →₀ ℕ) (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex (q + q) m) M) (c : T) :
    xi T q m M K (monomial e (singleTerm₂ T q m M p c)) = singleTerm₂ T q m M (p + eK K e) c := by
  rw [xi, eval₂Hom_monomial, prod_t, RingHom.id_apply, single_mul_single_laurent, mul_one]
end BlockProductMonomial
end Classicality
end
end
section

open ChangeOfWeight MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ThetaExponentKilling
open ExponentKillingStatements SingleMonomialInvariance BlockProductMonomial
variable {T : Type} [CommRing T] {q m M : ℕ} (K : Fin (q + q))
theorem smul_pos (w : NormFunctor.WQ (q + q) m) (z : PlaceRankIndex (q + q) m) : w • z = (z.1, w z.1 z.2) := rfl
theorem xi_theta (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex (q + q) m) M) (c : T) (h1 : ∀ a, p.1 (K, a) = 0) (h2 : ∀ a, 0 ≤ p.2 (K, a)) :
    xi T q m M K (theta T q m M K (singleTerm₂ T q m M p c)) = singleTerm₂ T q m M p c := by
  rw [theta_single₂, xi_mono]
  congr 1
  ext ⟨i, a⟩
  · by_cases h : i = K
    · subst h; simp [killExponents, eK, h1]
    · simp [killExponents, eK, h]
  · by_cases h : i = K
    · subst h; simp [killExponents, eK, nk, h2]
    · simp [killExponents, eK, h]
theorem theta_smul (w : NormFunctor.WQ (q + q) m) (y : LevelLaurentRing T (q + q) m M) :
    theta T q m M K (w • y) = rename (w K) (map (MulSemiringAction.toRingHom _ _ w) (theta T q m M K y)) := by
  induction y using ind with
  | h0 => simp
  | ha a b h1 h2 => rw [smul_add, map_add, h1, h2, map_add, map_add, map_add]
  | hs p c =>
    rw [weyl_smul_single, theta_single₂, theta_single₂, map_monomial, rename_monomial, MulSemiringAction.toRingHom_apply, weyl_smul_single, kilE_eqvW_comm]
    have e : nk K (NormFunctor.DiamondLaurentRing.exponentPermEquiv _ w p) = Finsupp.mapDomain (⇑(w K)) (nk K p) := by
      ext b
      rw [Finsupp.mapDomain_equiv_apply]
      simp only [nk, Finsupp.equivFunOnFinite_symm_apply_apply, NormFunctor.DiamondLaurentRing.exponentPermEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk, smul_pos,
        Pi.inv_apply]
      rfl
    rw [e]
theorem theta_fix (σ : Equiv.Perm (Fin m)) (y : LevelLaurentRing T (q + q) m M) :
    map (MulSemiringAction.toRingHom _ _ (Pi.mulSingle K σ : NormFunctor.WQ (q + q) m)) (theta T q m M K y) = theta T q m M K y := by
  induction y using ind with
  | h0 => simp
  | ha a b h1 h2 => rw [map_add, map_add, h1, h2]
  | hs p c =>
    rw [theta_single₂, map_monomial, MulSemiringAction.toRingHom_apply, weyl_smul_single]
    congr 2
    ext ⟨i, a⟩
    · by_cases h : i = K
      · subst h; simp [killExponents, NormFunctor.DiamondLaurentRing.exponentPermEquiv, smul_pos]
      · simp [killExponents, NormFunctor.DiamondLaurentRing.exponentPermEquiv, smul_pos, h, Pi.mulSingle_eq_of_ne h]; try rfl
    · by_cases h : i = K
      · subst h; simp [killExponents, NormFunctor.DiamondLaurentRing.exponentPermEquiv, smul_pos]
      · simp [killExponents, NormFunctor.DiamondLaurentRing.exponentPermEquiv, smul_pos, h, Pi.mulSingle_eq_of_ne h]; try rfl
theorem theta_kil_eq_map_theta (Bd Bt : Set (Fin (q + q))) (hK : K ∉ Bt) (y : LevelLaurentRing T (q + q) m M) :
    theta T q m M K (killExponentsRingHom T q m M Bd Bt y) = map (killExponentsRingHom T q m M Bd Bt) (theta T q m M K y) := by
  induction y using ind with
  | h0 => simp
  | ha a b h1 h2 => rw [map_add, map_add, h1, h2, map_add, map_add]
  | hs p c =>
    rw [kil_sgl_eq_sgl_kilE, theta_single₂, theta_single₂, map_monomial, kil_sgl_eq_sgl_kilE]
    congr 1
    · ext b
      have : K ∉ Bt := hK
      simp [nk, killExponents, this]
    · congr 1
      ext z <;> simp only [killExponents, AddMonoidHom.coe_mk, ZeroHom.coe_mk] <;> split_ifs <;> rfl
theorem map_kill_theta (y : LevelLaurentRing T (q + q) m M) :
    map (killExponentsRingHom T q m M ∅ {K}) (theta T q m M K y) = theta T q m M K y := by
  induction y using ind with
  | h0 => simp
  | ha a b h1 h2 => rw [map_add, map_add, h1, h2]
  | hs p c =>
    rw [theta_single₂, map_monomial, kil_sgl_eq_sgl_kilE]
    congr 2
    ext z <;> simp only [killExponents, AddMonoidHom.coe_mk, ZeroHom.coe_mk] <;> split_ifs <;> simp_all
end ThetaExponentKilling
end Classicality
end
end
