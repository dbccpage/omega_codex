import Gln.PCurvature.GrothendieckKatz.Independence.Fields
import Gln.PCurvature.GrothendieckKatz.Cover.Generic
import Gln.PCurvature.GrothendieckKatz.Model.Converse

noncomputable section

open AlgebraicGeometry CategoryTheory Module
open scoped Matrix

namespace GrothendieckKatz

namespace Independence

section Affine

variable {k S L ι : Type} [Field k] [CommRing S] [Algebra k S] [Field L] [Algebra k L] [Algebra S L]
  [IsScalarTower k S L] [IsFractionRing S L] [Fintype ι] [DecidableEq ι]
  {A : Derivation k S S → Matrix ι ι S} {A' : Derivation k L L → Matrix ι ι L}
  (hA' : ∀ D D', Extends D D' → A' D' = (A D).map (algebraMap S L))

include hA'

theorem pCurvatureMem_of_image {B : Set S} {p : ℕ}
    (h : PCurvatureMem A' {0} (algebraMap S L '' B) p) : PCurvatureMem A {0} B p := by
  intro D E hD hE hpow
  have : Algebra.FormallyEtale S L := .of_isLocalization (nonZeroDivisors S)
  obtain ⟨D', hD'⟩ := exists_extension L D
  obtain ⟨E', hE'⟩ := exists_extension L E
  obtain ⟨_, rfl, hN⟩ := h D' E' (Function.Semiconj.mapsTo_image (fun z => (hD' z).symm) hD)
    (Function.Semiconj.mapsTo_image (fun z => (hE' z).symm) hE) (by
      rintro _ ⟨f, hf, rfl⟩
      obtain ⟨b, hb, e⟩ := hpow f hf
      exact ⟨_, ⟨b, hb, rfl⟩, by
        rw [Affine.iterate_of_extends hD', e, hE', map_add, map_mul, map_natCast]⟩)
  refine ⟨0, rfl, fun i j => ?_⟩
  obtain ⟨_, ⟨b, hb, rfl⟩, e⟩ := hN i j
  rw [hA' _ _ hD', hA' _ _ hE', Affine.iterMatrix_of_extends hD'] at e
  exact ⟨b, hb, IsFractionRing.injective S L (by simpa using e)⟩

theorem pCurvatureMem_of_genericFibre [CharZero k] [Algebra.EssFiniteType k L]
    (hconn : IsConnection A') (h : AllPowersIn A' {0}) (𝓜 : Model k S) (hdef : DefinedOver A 𝓜.B) :
    ∃ p₀ : ℕ, ∀ p ≥ p₀, p.Prime → PCurvatureMem A {0} 𝓜.B p := by
  obtain ⟨𝓝, h𝓝⟩ := Affine.exists_model L 𝓜
  have key := AllPowersIn.pCurvatureMem (𝔥 := ⊥) h hconn 𝓝
  rw [h𝓝] at key
  obtain ⟨p₀, hp₀⟩ := key fun D' hD' i j => by
    obtain ⟨D, hD, hDB⟩ := Affine.exists_restriction 𝓜 hD'
    rw [hA' _ _ hD]
    exact ⟨_, hdef D hDB i j, rfl⟩
  exact ⟨p₀, fun p hle hp => pCurvatureMem_of_image hA' (hp₀ p hle hp)⟩

omit [DecidableEq ι] in
theorem isGenericFibre_of_extends [IsDomain S] [Algebra.Smooth k S] (hconn : IsConnection A') :
    Generic.IsGenericFibre A A' := by
  intro δ
  obtain ⟨f, D, hf, hD⟩ := exists_extends_smul S δ
  exact ⟨f, D, by simpa using hf, hD, congrFun₂ ((hA' _ _ hD).symm.trans (hconn.smul _ δ))⟩

end Affine

open Generic

variable {k : Type} [Field k] {X : Scheme.{0}} [X.Over (Spec (.of k))] [IsIntegral X]
  {E : X.Modules} {C : BundleConnection k E} {U₀ U : X.Opens} [Nonempty U₀] [Nonempty U]
  {hU₀ : IsAffineOpen U₀} {hU : IsAffineOpen U} {n : ℕ} {e₀ : Basis (Fin n) Γ(X, U₀) Γ(E, U₀)}
  {e : Basis (Fin n) Γ(X, U) Γ(E, U)}

def transition (he₀ : IsFrame e₀) (e : Basis (Fin n) Γ(X, U) Γ(E, U)) :
    Matrix (Fin n) (Fin n) X.functionField :=
  Matrix.of fun i j => coord he₀ (e j) i

theorem coord_eq_sum (he₀ : IsFrame e₀) (e : Basis (Fin n) Γ(X, U) Γ(E, U)) (m : Γ(E, U))
    (i : Fin n) :
    coord he₀ m i = ∑ l, algebraMap Γ(X, U) X.functionField (e.repr m l) * coord he₀ (e l) i := by
  simp only [← coord_smul]
  conv_lhs => rw [← e.sum_repr m]
  exact map_sum (AddMonoidHom.mk' (fun m : Γ(E, U) => coord he₀ m i)
    fun m m' => coord_add he₀ m m' i) _ _

theorem transition_mul_genericFibre (he₀ : IsFrame e₀)
    {A₀ A : Derivation k X.functionField X.functionField → Matrix (Fin n) (Fin n) X.functionField}
    (hconn : IsConnection A₀) (hA₀ : IsGenericFibre ((C.onAffine U₀ hU₀).matrix e₀) A₀)
    (hA : IsGenericFibre ((C.onAffine U hU).matrix e) A)
    (δ : Derivation k X.functionField X.functionField) :
    transition he₀ e * A δ = (transition he₀ e).map δ + A₀ δ * transition he₀ e := by
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  obtain ⟨f, D, hf, hD, hAD⟩ := hA δ
  obtain ⟨δ', hδ', hcoord⟩ := exists_coord_nabla he₀ hA₀ hU D
  obtain rfl : δ' = algebraMap Γ(X, U) X.functionField f • δ :=
    Derivation.ext (Affine.extends_of_isFractionRing hD hδ')
  refine Matrix.ext fun i j => mul_left_cancel₀ hf ?_
  have h := congrFun (hcoord (e j)) i
  rw [coord_eq_sum he₀ e, hconn.smul, Matrix.smul_mulVec] at h
  rw [Matrix.add_apply, mul_add, Matrix.mul_apply, Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) h
  rw [mul_left_comm, ← hAD, mul_comm]
  rfl

end Independence

open Independence Generic in
theorem independenceOnVarieties : IndependenceOnVarieties := by
  intro k _ _ X _ _ _ E _ _ C U hU hne n e
  have := smooth_sections k hU
  have hconn := (C.onAffine U hU).isConnection_matrix e
  refine ⟨?_, fun 𝓜 hdef => ⟨?_, fun h => ⟨U, hU, n, e, hne, 𝓜, hdef, h⟩⟩⟩
  · obtain ⟨u, hu, h⟩ := ModelConverse.exists_finite_definedOver hconn
    obtain ⟨𝓜, h𝓜⟩ := exists_model_of_smooth k hu
    exact ⟨𝓜, h 𝓜.B.toSubring h𝓜⟩
  rintro ⟨U₀, hU₀, n₀, e₀, _, h₀⟩
  have he₀ := isFrame_of_basis hU₀ e₀
  have he := isFrame_of_basis hU e
  obtain rfl := Generic.rank_eq he₀ he
  have := smooth_sections k hU₀
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have := functionField_isFractionRing_of_isAffineOpen X U₀ hU₀
  have : Algebra.EssFiniteType Γ(X, U) X.functionField :=
    .of_isLocalization X.functionField (nonZeroDivisors Γ(X, U))
  have : Algebra.EssFiniteType k X.functionField := .comp k Γ(X, U) X.functionField
  obtain ⟨A, hA, hext⟩ := hconn.exists_genericFibre X.functionField
  obtain ⟨A₀, hA₀, hext₀⟩ :=
    ((C.onAffine U₀ hU₀).isConnection_matrix e₀).exists_genericFibre X.functionField
  have hall : AllPowersIn A₀ {0} := allPowersIn_of_model hA₀
    (Affine.matrixPCurvaturesIn_genericFibre hext₀ ((Connection.pCurvaturesIn_iff _ e₀ _).1 h₀))
  refine (Connection.modelPCurvaturesIn_iff _ e 𝓜 _).2
    (pCurvatureMem_of_genericFibre hext hA ?_ 𝓜 hdef)
  exact hall.conj ((transition he₀ e).nonsing_inv_mul (isUnit_det_coord he₀ he))
    (transition_mul_genericFibre he₀ hA₀ (isGenericFibre_of_extends hext₀ hA₀)
      (isGenericFibre_of_extends hext hA)) (by simp)

end GrothendieckKatz
