import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.Defs
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.GroupLaws
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianCommutativity
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Homomorphisms.JacobianHomSchemeRepresentable
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.QuasiFinite.OfFormallyUnramified
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveEmbeddings.ClosedImmersionBaseChange

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.ComplexMultiplication
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj NeronModelInfra GoodReductionJacobian
open ShtukaTheory.Abelian (Qbar)
open MainClauses.AbelianCuspForms (AbelianScheme IsBaseChange law homAsPoint)
open VersalFamily (Fibre Univ sp toAbelianScheme)

namespace Descend

theorem sp_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (h : S →+* T) : sp (h.comp f) = sp h ≫ sp f :=
  Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom h)

theorem exists_proj (hM : LModel) {R O k : Type} [CommRing R] [CommRing O] [Field k] {𝒳 : AbelianScheme R} {φ : R →+* O} (M : Model 𝒳 φ)
    (h : O →+* k) {ψ : R →+* k} (F : Fibre 𝒳 ψ) (e : ψ = h.comp φ) : ∃ q, M.IsProj h F q ∧ IsBaseChange h M.A.X F.B.X q := by
  obtain ⟨⟨q, hq, -⟩, h₂⟩ := ((hM R O 𝒳 φ φ).2 M M).1 k h ψ F e
  exact ⟨q, hq, h₂ q hq⟩

section
variable {S S' : Type} [CommRing S] [CommRing S'] {t : S →+* S'} {X X' : Over (Spec (.of S))} [GrpObj X] [GrpObj X']
  {Y Y' : Over (Spec (.of S'))} [GrpObj Y] [GrpObj Y'] {pr : Y.left ⟶ X.left} {pr' : Y'.left ⟶ X'.left}

def IsAdd (t : S →+* S') (X X' : Over (Spec (.of S))) [GrpObj X] [GrpObj X'] (φ : pullback X.hom (sp t) ⟶ X'.left)
    (hφ : φ ≫ X'.hom = pullback.snd X.hom (sp t) ≫ sp t) : Prop :=
  ∀ (T : Scheme.{0}) (t' : T ⟶ Spec (.of S')) (P Q : SchemeHomOver (t' ≫ sp t) X.hom),
    pullback.lift ((law X).mul (t' ≫ sp t) P Q).1 t' ((law X).mul (t' ≫ sp t) P Q).2 ≫ φ =
      ((law X').mul (t' ≫ sp t)
        ⟨pullback.lift P.1 t' P.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩
        ⟨pullback.lift Q.1 t' Q.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩).1

theorem law_mul (h : IsBaseChange t X Y pr) {T : Over (Spec (.of S'))} (x y : T ⟶ Y) (P Q : SchemeHomOver (T.hom ≫ sp t) X.hom)
    (hP : P.1 = x.left ≫ pr) (hQ : Q.1 = y.left ≫ pr) : ((law X).mul (T.hom ≫ sp t) P Q).1 = (x * y).left ≫ pr :=
  h.mul T x y (Over.homMk P.1 P.2) (Over.homMk Q.1 Q.2) hP hQ

theorem isMonHom_iff (h : IsBaseChange t X Y pr) (h' : IsBaseChange t X' Y' pr') (φ : pullback X.hom (sp t) ⟶ X'.left)
    (hφ : φ ≫ X'.hom = pullback.snd X.hom (sp t) ≫ sp t) (Φ : Y ⟶ Y') (e : pullback.lift pr Y.hom h.isPullback.w ≫ φ = Φ.left ≫ pr') :
    IsMonHom Φ ↔ IsAdd t X X' φ hφ := by
  have key : ∀ (T : Over (Spec (.of S'))) (z : T ⟶ Y) (P : SchemeHomOver (T.hom ≫ sp t) X.hom), P.1 = z.left ≫ pr →
      pullback.lift P.1 T.hom P.2 ≫ φ = (z ≫ Φ).left ≫ pr' := fun T z P hP => by
    have : pullback.lift P.1 T.hom P.2 = z.left ≫ pullback.lift pr Y.hom h.isPullback.w :=
      pullback.hom_ext (by rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, hP])
        (by rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, Over.w])
    rw [this, Category.assoc, e]
    exact (Category.assoc _ _ _).symm
  refine ⟨fun hΦ T t' P Q => ?_, fun ha => MainClauses.AbelianCuspForms.isMonHom_of_mul Φ fun T x y => h'.hom_ext ?_⟩
  · obtain ⟨x, hx⟩ := h.exists_up (Over.mk t') P.1 P.2
    obtain ⟨y, hy⟩ := h.exists_up (Over.mk t') Q.1 Q.2
    refine (key (Over.mk t') (x * y) _ (law_mul h x y P Q hx.symm hy.symm)).trans ?_
    rw [MonObj.mul_comp]
    exact (law_mul h' (x ≫ Φ) (y ≫ Φ) _ _ (key (Over.mk t') x P hx.symm) (key (Over.mk t') y Q hy.symm)).symm
  · have := ha T.left T.hom (homAsPoint (h.down x)) (homAsPoint (h.down y))
    exact ((key T (x * y) _ (law_mul h x y (homAsPoint (h.down x)) (homAsPoint (h.down y)) rfl rfl)).symm.trans this).trans
      (law_mul h' (x ≫ Φ) (y ≫ Φ) _ _ (key T x (homAsPoint (h.down x)) rfl) (key T y (homAsPoint (h.down y)) rfl))
end

theorem exists_finite_point {S C : Type} [Field S] [Field C] {H : Scheme.{0}} (π : H ⟶ Spec (.of S)) [LocallyOfFiniteType π]
    [FormallyUnramified π] (s : S →+* C) (x : Spec (.of C) ⟶ H) (hx : x ≫ π = sp s) :
    ∃ (A : Type) (_ : CommRing A) (i : S →+* A) (j : A →+* C) (y : Spec (.of A) ⟶ H), i.Finite ∧ s = j.comp i ∧ y ≫ π = sp i ∧ sp j ≫ y = x := by
  have := LocallyQuasiFinite.of_formallyUnramified_of_locallyOfFiniteType π
  obtain ⟨⟨z, j⟩, rfl⟩ := (Scheme.SpecToEquivOfField C H).symm.surjective x
  obtain ⟨i, hi⟩ := Spec.map_surjective (H.fromSpecResidueField z ≫ π)
  have h₁ : IsFinite (H.fromSpecResidueField z ≫ π) := IsFinite.of_locallyQuasiFinite _
  rw [← hi, IsFinite.SpecMap_iff] at h₁
  refine ⟨H.residueField z, inferInstance, i.hom, j.hom, H.fromSpecResidueField z, h₁, ?_, hi.symm, rfl⟩
  have h₂ : Spec.map (i ≫ j) = sp s := by
    rw [Spec.map_comp, hi, ← hx]
    exact (Category.assoc _ _ _).symm
  exact (congrArg CommRingCat.Hom.hom (Spec.map_injective h₂)).symm

theorem exists_finite_hom (hM : LModel) {S C : Type} [Field S] [Field C] (X X' : AbelianScheme S) (𝓛 : X.X.left.Modules) (𝓛' : X'.X.left.Modules)
    (h₁ : 𝓛.IsInvertible) (h₂ : 𝓛.ClosedImmersionBySections X.X.hom) (h₁' : 𝓛'.IsInvertible) (h₂' : 𝓛'.ClosedImmersionBySections X'.X.hom)
    (s : S →+* C) (F : Fibre X s) (F' : Fibre X' s) (Φ : F.B.X ⟶ F'.B.X) (hΦ : IsMonHom Φ) :
    ∃ (A : Type) (_ : CommRing A) (i : S →+* A) (j : A →+* C) (M : Model X i) (M' : Model X' i) (Ψ : M.A.X ⟶ M'.A.X)
      (q : F.B.X.left ⟶ M.A.X.left) (q' : F'.B.X.left ⟶ M'.A.X.left),
      i.Finite ∧ s = j.comp i ∧ IsMonHom Ψ ∧ M.IsProj j F q ∧ M'.IsProj j F' q' ∧ Φ.left ≫ q' = q ≫ Ψ.left := by
  obtain ⟨H, π, pt, nat, sur, inj, -, _, -, _⟩ := RelativeGroupLaw.exists_homScheme_represents_of_closedImmersionBySections_lfp S X.X.hom X'.X.hom
    (law X.X) (law X'.X) ((MainClauses.AbelianCuspForms.bundle_of X.X).isCommutative _) ((MainClauses.AbelianCuspForms.bundle_of X'.X).isCommutative _)
    (MainClauses.AbelianCuspForms.bundle_of X.X) (MainClauses.AbelianCuspForms.bundle_of X'.X) 𝓛 h₁ h₂ 𝓛' h₁' h₂'
  obtain ⟨φ, hφ, e⟩ : ∃ φ : pullback X.X.hom (sp s) ⟶ X'.X.left, φ ≫ X'.X.hom = pullback.snd X.X.hom (sp s) ≫ sp s ∧
      pullback.lift F.pr F.B.X.hom F.isBase.isPullback.w ≫ φ = Φ.left ≫ F'.pr := by
    refine ⟨F.isBase.isPullback.isoPullback.inv ≫ Φ.left ≫ F'.pr, ?_, ?_⟩
    · rw [Category.assoc, Category.assoc, F'.isBase.isPullback.w, Over.w_assoc, IsPullback.isoPullback_inv_snd_assoc]
    · have : pullback.lift F.pr F.B.X.hom F.isBase.isPullback.w = F.isBase.isPullback.isoPullback.hom :=
        pullback.hom_ext (by rw [pullback.lift_fst, IsPullback.isoPullback_hom_fst]) (by rw [pullback.lift_snd, IsPullback.isoPullback_hom_snd])
      rw [this, Iso.hom_inv_id_assoc]
  obtain ⟨A, _, i, j, y, hi, hs, hy, hj⟩ := exists_finite_point π s (pt C _ φ hφ).1 (pt C _ φ hφ).2
  obtain ⟨φ₁, hφ₁, a₁, p₁⟩ := sur A (sp i) ⟨y, hy⟩
  obtain ⟨M⟩ := (hM S A X i i).1
  obtain ⟨M'⟩ := (hM S A X' i i).1
  obtain ⟨Ψ, hΨ⟩ := M'.isBase.exists_up M.A.X (pullback.lift M.pr M.A.X.hom M.isBase.isPullback.w ≫ φ₁)
    (by rw [Category.assoc, hφ₁, pullback.lift_snd_assoc])
  have m₁ : IsMonHom Ψ := (isMonHom_iff M.isBase M'.isBase φ₁ hφ₁ Ψ hΨ.symm).2 a₁
  obtain ⟨q, hq, bq⟩ := exists_proj hM M j F hs
  obtain ⟨q', hq', bq'⟩ := exists_proj hM M' j F' hs
  obtain ⟨Φ₂, hΦ₂⟩ := bq'.exists_up F.B.X (q ≫ Ψ.left) (by rw [Category.assoc, Over.w, hq.2])
  have m₂ : IsMonHom Φ₂ := bq.isMonHom bq' Ψ Φ₂ hΦ₂
  have hsp : sp j ≫ sp i = sp s := by rw [hs, sp_comp]
  have n := nat A C j (sp i) (sp s) hsp φ₁ hφ₁
  rw [p₁] at n
  generalize_proofs _ _ w₁ w₂ at n
  have e₂ : pullback.lift F.pr F.B.X.hom F.isBase.isPullback.w ≫
      pullback.lift (pullback.fst X.X.hom (sp s)) (pullback.snd X.X.hom (sp s) ≫ sp j) w₁ ≫ φ₁ = Φ₂.left ≫ F'.pr := by
    rw [← hq'.1, reassoc_of% hΦ₂, hΨ, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ φ₁) (pullback.hom_ext ?_ ?_)
    · simp only [Category.assoc, pullback.lift_fst, hq.1]
    · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, hq.2]
  have e₃ := inj C (sp s) _ _ w₂ hφ ((isMonHom_iff F.isBase F'.isBase _ w₂ Φ₂ e₂).1 m₂) ((isMonHom_iff F.isBase F'.isBase φ hφ Φ e).1 hΦ)
    (Subtype.ext (n.trans hj))
  obtain rfl : Φ₂ = Φ := F'.isBase.hom_ext (by rw [← e₂, e₃, e])
  exact ⟨A, _, i, j, M, M', Ψ, q, q', hi, hs, m₁, hq, hq', hΦ₂⟩

theorem exists_field {g d : ℕ} (U : Univ g d) (χ χ' : U.R →+* Qbar) : ∃ K : IntermediateField ℚ Qbar, FiniteDimensional ℚ K ∧
    (∀ r, χ r ∈ K) ∧ ∀ r, χ' r ∈ K := by
  have key : ∀ (K : IntermediateField ℚ Qbar) (φ : U.R →+* Qbar), (∀ i, U.co φ i ∈ K) → ∀ r, φ r ∈ K := by
    intro K φ hφ r
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
    induction p using MvPolynomial.induction_on with
    | C a =>
      have : φ (Ideal.Quotient.mk U.I (MvPolynomial.C a)) = (a : Qbar) :=
        eq_intCast (φ.comp ((Ideal.Quotient.mk U.I).comp MvPolynomial.C)) a
      rw [this]
      exact intCast_mem K a
    | add p q hp hq =>
      rw [map_add, map_add]
      exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, map_mul]
      exact mul_mem hp (hφ i)
  have : Finite (Set.range (U.co χ) ∪ Set.range (U.co χ') : Set Qbar) := ((Set.finite_range _).union (Set.finite_range _)).to_subtype
  exact ⟨.adjoin ℚ (Set.range (U.co χ) ∪ Set.range (U.co χ')), IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x,
    key _ _ fun i => IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩), key _ _ fun i => IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)⟩

theorem exists_factor {A : Type} [CommRing A] (i : ℚ →+* A) (hi : i.Finite) (e : Qbar →+* ℂ) (j : A →+* ℂ) :
    ∃ (K : IntermediateField ℚ Qbar) (a : A →+* K), FiniteDimensional ℚ K ∧ j = (e.comp (algebraMap K Qbar)).comp a := by
  let _ := i.toAlgebra
  have : Module.Finite ℚ A := hi
  have h₁ : ∀ z, j z ∈ e.range := fun z => by
    let _ := e.toAlgebra
    have : IsScalarTower ℚ Qbar ℂ := .of_algebraMap_eq' (Subsingleton.elim _ _)
    have h : IsIntegral Qbar (j z) := ((Algebra.IsIntegral.isIntegral (R := ℚ) z).map j.toRatAlgHom).tower_top
    exact minpoly.mem_range_of_degree_eq_one Qbar (j z) (IsAlgClosed.degree_eq_one_of_irreducible Qbar (minpoly.irreducible h))
  choose c hc using h₁
  let b : A →+* Qbar :=
    { toFun := c
      map_one' := e.injective (by rw [hc, map_one, map_one])
      map_mul' := fun x y => e.injective (by rw [hc, map_mul, map_mul, hc, hc])
      map_zero' := e.injective (by rw [hc, map_zero, map_zero])
      map_add' := fun x y => e.injective (by rw [hc, map_add, map_add, hc, hc]) }
  obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := ℚ) (M := A)
  have : Finite (b '' T : Set Qbar) := (T.finite_toSet.image b).to_subtype
  have h₂ : ∀ z, b z ∈ IntermediateField.adjoin ℚ (b '' T) := fun z => by
    have hz : z ∈ Submodule.span ℚ (T : Set A) := hT ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem x hx => exact IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx => rw [map_rat_smul]; exact IntermediateField.smul_mem _ hx
  exact ⟨.adjoin ℚ (b '' T), b.codRestrict _ h₂, IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x,
    RingHom.ext fun z => (hc z).symm⟩

end Descend

open Descend in
theorem lDescend (hM : LModel) : LDescend := by
  intro g d U χ χ' e F F' Φ hΦ
  obtain ⟨S, hS, hχ, hχ'⟩ := exists_field U χ χ'
  let φ : U.R →+* S := χ.codRestrict S hχ
  let φ' : U.R →+* S := χ'.codRestrict S hχ'
  obtain ⟨X⟩ := (hM _ S (toAbelianScheme U.𝒜) φ φ).1
  obtain ⟨X'⟩ := (hM _ S (toAbelianScheme U.𝒜) φ' φ').1
  obtain ⟨p, hp, bp⟩ := exists_proj hM X (e.comp (algebraMap S Qbar)) F (RingHom.ext fun _ => rfl)
  obtain ⟨p', hp', bp'⟩ := exists_proj hM X' (e.comp (algebraMap S Qbar)) F' (RingHom.ext fun _ => rfl)
  obtain ⟨A, _, i, j, M, M', Ψ, q, q', hi, hs, hΨ, hq, hq', h⟩ := exists_finite_hom hM X.A X'.A _ _ (U.𝒜.pol_isInvertible.pullback X.pr)
    (U.𝒜.pol_veryAmple.pullback_of_isPullback φ X.pr X.isBase.isPullback) (U.𝒜.pol_isInvertible.pullback X'.pr)
    (U.𝒜.pol_veryAmple.pullback_of_isPullback φ' X'.pr X'.isBase.isPullback) _ ⟨F.B, p, bp⟩ ⟨F'.B, p', bp'⟩ Φ hΦ
  obtain ⟨K, a, hK, hj⟩ := exists_factor (i.comp (algebraMap ℚ S)) (hi.comp (RingHom.finite_algebraMap.2 hS)) e j
  let M₁ : Model (toAbelianScheme U.𝒜) (i.comp φ) := ⟨M.A, M.pr ≫ X.pr, MainClauses.AbelianCuspForms.base_change.2 _ _ _ φ i _ _ _ _ _ X.isBase M.isBase⟩
  let M₁' : Model (toAbelianScheme U.𝒜) (i.comp φ') := ⟨M'.A, M'.pr ≫ X'.pr, MainClauses.AbelianCuspForms.base_change.2 _ _ _ φ' i _ _ _ _ _ X'.isBase M'.isBase⟩
  have hl : Lifts (M := M₁) (M' := M₁') Ψ j Φ :=
    ⟨q, q', ⟨((Category.assoc _ _ _).symm.trans (congrArg (· ≫ X.pr) hq.1)).trans hp.1, hq.2⟩,
      ⟨((Category.assoc _ _ _).symm.trans (congrArg (· ≫ X'.pr) hq'.1)).trans hp'.1, hq'.2⟩, h⟩
  obtain ⟨N⟩ := (hM _ K (toAbelianScheme U.𝒜) (a.comp (i.comp φ)) (a.comp (i.comp φ))).1
  obtain ⟨N'⟩ := (hM _ K (toAbelianScheme U.𝒜) (a.comp (i.comp φ')) (a.comp (i.comp φ'))).1
  obtain ⟨Ψ₁, m₁, l₁⟩ := (((hM _ A (toAbelianScheme U.𝒜) _ _).2 M₁ M₁').2 Ψ hΨ).2.2 K a _ _ N N' rfl rfl
  have hz : ∀ z : S, (z : Qbar) = algebraMap K Qbar (a (i z)) := fun z =>
    e.injective ((RingHom.congr_fun hs z).trans (RingHom.congr_fun hj (i z)))
  exact ⟨K, _, _, N, N', Ψ₁, hK, RingHom.ext fun r => hz (φ r), RingHom.ext fun r => hz (φ' r), m₁, l₁ ℂ _ _ _ F F' Φ (hj ▸ hl)⟩

end AbelianMotives.ClassicalResults₂.ComplexMultiplication
