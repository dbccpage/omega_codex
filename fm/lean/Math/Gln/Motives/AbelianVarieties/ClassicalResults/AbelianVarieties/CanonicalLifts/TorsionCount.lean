import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.HopfAlgebras.GroupLikeRankBound
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.HopfAlgebras.TorsionPointTrivial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GroupSchemeHopfAlgebras.JacobianGlobalSectionsHopfAlgebra
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GroupSchemeQuotients.JacobianSmoothQuotientByNormalSubgroup
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianProperOfTrivialAffineSubgroups
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TorsionSubschemes.JacobianTorsionPointCardinality

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLifts₂
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace Count

theorem encard_le {M N β : Type} [AddCommGroup M] [AddCommGroup N] (n : ℕ) (i : N →+ M) (hi : Function.Injective i) (c : M → β)
    (t : Set β) (hc : ∀ x, n • x = 0 → c x ∈ t) (h : ∀ x y, c x = c y → ∃ a, i a = x - y) :
    {x : M | n • x = 0}.encard ≤ t.encard * {a : N | n • a = 0}.encard := by
  have hr (x) (hx : n • x = 0) : ∃ a, i a = x - Function.invFunOn c {x | n • x = 0} (c x) :=
    h _ _ (Function.invFunOn_apply_eq (f := c) (s := {x | n • x = 0}) hx).symm
  choose! a ha using hr
  rw [← Set.encard_prod]
  refine Set.encard_le_encard_of_injOn (f := fun x => (c x, a x)) (fun x hx => ⟨hc x hx, hi ?_⟩) fun x hx y hy e => ?_
  · have z : n • Function.invFunOn c {x | n • x = 0} (c x) = 0 := Function.invFunOn_apply_mem (f := c) (s := {x | n • x = 0}) hx
    have hx' : n • x = 0 := hx
    rw [map_nsmul, ha x hx, smul_sub, z, hx', sub_zero, map_zero]
  · have e₁ : c x = c y := congrArg Prod.fst e
    have e₂ : a x = a y := congrArg Prod.snd e
    have := ha x hx
    rw [e₂, ha y hy, e₁] at this
    exact (sub_left_inj.1 this).symm

section
variable {k H : Type} [Field k] [CommRing H] [HopfAlgebra k H]

def ev (g : GroupLike k H) : WithConv (H →ₐ[k] k) →* k where
  toFun φ := φ g.val
  map_one' := by rw [AlgHom.convOne_apply, g.2.counit_eq_one, map_one]
  map_mul' φ ψ := by rw [AlgHom.convMul_apply, g.2.comul_eq_tmul_self, Algebra.TensorProduct.lift_tmul]

def char (φ : WithConv (H →ₐ[k] k)) : Additive (GroupLike k H) →ₗ[ℤ] Additive kˣ :=
  (MonoidHom.toAdditive ((φ.ofConv : H →* k).comp (GroupLike.valMonoidHom k H)).toHomUnits).toIntLinearMap

theorem hopf [IsAlgClosed k] [Coalgebra.IsCocomm k H] [Module.Free ℤ (Additive (GroupLike k H))]
    [Module.Finite ℤ (Additive (GroupLike k H))] {n : ℕ} (hn : (n : k) ≠ 0) :
    {φ : WithConv (H →ₐ[k] k) | φ ^ n = 1}.encard ≤ n ^ Module.finrank ℤ (Additive (GroupLike k H)) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) fun h => hn (by rw [h, Nat.cast_zero])
  let b := Module.finBasis ℤ (Additive (GroupLike k H))
  let s := Fintype.piFinset fun _ : Fin (Module.finrank ℤ (Additive (GroupLike k H))) => (Polynomial.nthRoots m.succ (1 : k)).toFinset
  refine (Set.encard_le_encard_of_injOn (t := ↑s) (f := fun φ i => ev (b i).toMul φ) (fun φ hφ => ?_) fun φ hφ ψ hψ e => ?_).trans ?_
  · refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => ?_)
    have hφ' : φ ^ m.succ = 1 := hφ
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots m.succ_pos, ← map_pow, hφ', map_one]
  · have hφ' : φ ^ m.succ = 1 := hφ
    have hψ' : ψ ^ m.succ = 1 := hψ
    have e' : char φ = char ψ := b.ext fun i => Units.ext (congrFun e i)
    have one : φ * ψ ^ m = 1 := by
      refine HopfAlgebra.withConv_algHom_eq_one_of_pow_eq_one_of_forall_isGroupLikeElem k H _ m.succ hn ?_ fun g hg => ?_
      · rw [mul_pow, hφ', ← pow_mul, mul_comm m, pow_mul, hψ', one_pow, one_mul]
      · have a : ev ⟨g, hg⟩ φ = ev ⟨g, hg⟩ ψ := congrArg (fun u => (Additive.toMul u).val) (LinearMap.congr_fun e' (.ofMul ⟨g, hg⟩))
        change ev ⟨g, hg⟩ (φ * ψ ^ m) = 1
        rw [map_mul, a, ← map_mul, ← pow_succ', hψ', map_one]
    rw [← mul_one φ, ← hψ', pow_succ, ← mul_assoc, one, one_mul]
  · rw [Set.encard_coe_eq_coe_finsetCard, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have c : (Polynomial.nthRoots m.succ (1 : k)).toFinset.card ≤ m.succ :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
    rw [← Nat.cast_pow, Nat.cast_le]
    exact Nat.pow_le_pow_left c _
end

section
variable {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (.of R)}

def Pts (L : RelativeGroupLaw R f) (_ : L.IsCommutative) {T : Scheme.{0}} (t : T ⟶ Spec (.of R)) : Type := SchemeHomOver t f

instance (L : RelativeGroupLaw R f) (hc : L.IsCommutative) {T : Scheme.{0}} (t : T ⟶ Spec (.of R)) : AddCommGroup (Pts L hc t) where
  add x y := L.mul t x y
  zero := L.one t
  neg x := L.inv t x
  add_assoc := L.mul_assoc t
  zero_add := L.one_mul t
  add_zero := L.mul_one t
  neg_add_cancel := L.inv_mul_cancel t
  add_comm := hc t
  nsmul n x := L.nsmul t n x
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := @zsmulRec _ ⟨L.one t⟩ ⟨L.mul t⟩ ⟨L.inv t⟩ fun n x => L.nsmul t n x
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
end

variable {k : Type} [Field k]

theorem locally_smooth {N : Scheme.{0}} (f : N ⟶ Spec (.of k)) [IsAffine N] (h : ℕ) [SmoothOfRelativeDimension h f] (H : Type) [CommRing H]
    (algN : Algebra k Γ(N, ⊤)) (halg : algebraMap k Γ(N, ⊤) = ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appTop).hom)
    [Algebra k H] (iso : H ≃ₐ[k] Γ(N, ⊤)) : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension h) (algebraMap k H) := by
  have hP : RingHom.RespectsIso (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension h)) :=
    RingHom.locally_respectsIso RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  have H1 : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension h) f.appTop.hom :=
    HasRingHomProperty.appTop (P := @SmoothOfRelativeDimension h) f inferInstance
  let e₁ : k ≃+* Γ(Spec (CommRingCat.of k), ⊤) := (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.symm
  let e₂ : Γ(N, ⊤) ≃+* H := iso.symm.toRingEquiv
  have H3 := hP.1 _ e₂ (hP.2 _ e₁ H1)
  have heq : algebraMap k H = e₂.toRingHom.comp (f.appTop.hom.comp e₁.toRingHom) := by
    ext x
    change algebraMap k H x = iso.symm (f.appTop.hom (e₁ x))
    have h1 : algebraMap k H x = iso.symm (algebraMap k Γ(N, ⊤) x) := (iso.symm.commutes x).symm
    rw [h1, halg]
    rfl
  rw [heq]
  exact H3

variable [IsAlgClosed k] {n : ℕ}

theorem affine (hn : (n : k) ≠ 0) {N : Scheme.{0}} [IsAffine N] [ConnectedSpace N] (f : N ⟶ Spec (.of k)) (L : RelativeGroupLaw k f)
    (hc : L.IsCommutative) (h : ℕ) [SmoothOfRelativeDimension h f] : {x : Pts L hc (𝟙 _) | n • x = 0}.encard ≤ n ^ h := by
  have : Smooth f := SmoothOfRelativeDimension.smooth h f
  let algN : Algebra k Γ(N, ⊤) := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appTop).hom.toAlgebra
  obtain ⟨H, _, _, -, -, _, iso, e, -, hm, -⟩ :=
    RelativeGroupLaw.exists_hopfAlgebra_algEquiv_globalSections_of_isAffineHom L fun t x y => hc t x y
  have : ConnectedSpace (PrimeSpectrum H) := by
    let I : N ≅ Spec (CommRingCat.of H) := N.isoSpec ≪≫ Scheme.Spec.mapIso iso.toRingEquiv.toCommRingCatIso.op
    exact (Scheme.homeoOfIso I).surjective.connectedSpace (Scheme.homeoOfIso I).continuous
  obtain ⟨_, _, rk⟩ := HopfAlgebra.free_and_finite_and_finrank_groupLike_le_of_locally_isStandardSmoothOfRelativeDimension k H h
    (locally_smooth f h H algN rfl iso)
  have ht : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (.of k)) := Spec.map_id _
  rw [← ht]
  let u : Additive (WithConv (H →ₐ[k] k)) ≃+ Pts L hc (Spec.map (CommRingCat.ofHom (algebraMap k k))) :=
    ⟨Additive.toMul.trans (e k), fun a b => hm k a.toMul b.toMul⟩
  refine (Set.encard_le_encard_of_injOn (f := fun x => (u.symm x).toMul) (fun x hx => ?_) fun x _ y _ e => u.symm.injective e).trans
    ((hopf hn).trans ?_)
  · have hx' : n • x = 0 := hx
    change (u.symm x).toMul ^ n = 1
    rw [← toMul_nsmul, ← map_nsmul, hx', map_zero, toMul_zero]
  · exact_mod_cast Nat.pow_le_pow_right (Nat.pos_of_ne_zero fun z => hn (by rw [z, Nat.cast_zero])) rk

theorem count (hn : (n : k) ≠ 0) (g : ℕ) : ∀ (G : Scheme.{0}) (f : G ⟶ Spec (.of k)) [IsSeparated f] [QuasiCompact f] [ConnectedSpace G]
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) [SmoothOfRelativeDimension g f],
    (¬ IsProper f → {x : Pts L hc (𝟙 _) | n • x = 0}.encard * n ≤ n ^ (2 * g)) ∧
      {x : Pts L hc (𝟙 _) | n • x = 0}.encard ≤ n ^ (2 * g) := by
  have pos : 0 < n := Nat.pos_of_ne_zero fun z => hn (by rw [z, Nat.cast_zero])
  induction g using Nat.strong_induction_on with
  | _ g ih =>
  intro G f _ _ _ L hc _
  have main (np : ¬ IsProper f) : {x : Pts L hc (𝟙 _) | n • x = 0}.encard * n ≤ n ^ (2 * g) := by
    by_contra lt
    refine np (RelativeGroupLaw.isProper_of_forall_isAffine_isClosedImmersion_eq_zero k f L hc g fun N i LN h _ _ _ _ hi => ?_)
    by_contra h0
    have inj {T : Scheme.{0}} (t : T ⟶ Spec (.of k)) : Function.Injective fun x : SchemeHomOver t (i ≫ f) =>
        NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) :=
      fun x y e => Subtype.ext ((cancel_mono i).1 (congrArg Subtype.val e))
    have hN : LN.IsCommutative := fun t x y => inj t ((hi t x y).trans ((hc t _ _).trans (hi t y x).symm))
    obtain ⟨Q, fQ, LQ, q, _, _, _, le, -, _, hq, hQ, ker⟩ :=
      RelativeGroupLaw.exists_quotient_smoothOfRelativeDimension_sub_of_isClosedImmersion_of_isAlgClosed k f L g i LN h hi
        fun t x a => ⟨a, by rw [hc t x, L.mul_assoc, L.mul_inv_cancel, L.mul_one]⟩
    have : ConnectedSpace Q := q.1.surjective.connectedSpace q.1.continuous
    let j : Pts LN hN (𝟙 _) →+ Pts L hc (𝟙 _) :=
      AddMonoidHom.mk' (fun x => NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)) fun x y => hi (𝟙 _) x y
    let p : Pts L hc (𝟙 _) →+ Pts LQ (hQ hc) (𝟙 _) :=
      AddMonoidHom.mk' (fun x => NeronModelInfra.schemeHomOverComp x q) fun x y => hq (𝟙 _) x y
    have a := encard_le n j (inj _) p {y | n • y = 0} (fun x hx => show n • p x = 0 by rw [← map_nsmul, hx, map_zero])
      fun x y e => (ker (𝟙 _) (x - y)).1 (show p (x - y) = 0 by rw [map_sub, e, sub_self])
    refine lt ((mul_le_mul_left (a.trans (mul_le_mul' (ih (g - h) (by omega) Q fQ LQ (hQ hc)).2 (affine hn _ LN hN h))) _).trans ?_)
    rw [← pow_add, ← pow_succ]
    exact_mod_cast Nat.pow_le_pow_right pos (by omega)
  refine ⟨main, ?_⟩
  by_cases pr : IsProper f
  · have c := RelativeGroupLaw.natCard_isTorsionPoint_eq_pow_of_natCast_ne_zero k f L hc
      ⟨SmoothOfRelativeDimension.smooth g f, pr, fun s => by
        rw [show f.base ⁻¹' {s} = Set.univ from Set.eq_univ_of_forall fun _ => Subsingleton.elim (α := PrimeSpectrum k) _ _]
        exact isConnected_univ, ⟨L⟩⟩ g n hn
    have c' : {x : Pts L hc (𝟙 _) | n • x = 0}.ncard = n ^ (2 * g) :=
      (Nat.card_congr (Equiv.subtypeEquivRight fun x => (L.isTorsionPoint_def _ _ _).symm)).trans c
    rw [← (Set.finite_of_ncard_ne_zero (c'.trans_ne (pow_pos pos _).ne')).cast_ncard_eq, c', Nat.cast_pow]
  · exact (le_mul_of_one_le_right' (by exact_mod_cast pos)).trans (main pr)

end Count

theorem sCount : SCount := fun _ _ _ G f _ _ _ L g _ _ hc hn np => (Count.count hn g G f L hc).1 np

end AbelianMotives.ClassicalResults₂.CanonicalLifts₂
