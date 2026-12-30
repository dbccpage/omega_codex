import Gln.Results.Clauses.AbelianVarieties.Statements.SubgroupSteps
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.GroupLaws
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GroupSchemeQuotients.JacobianAbelianSchemeByFiniteFlatSubgroup
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianAffineNeighbourhoodOfFiniteSet
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TorsionSubschemes.JacobianKernelRank
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.FiniteFlatRankComposition

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj NeronModelInfra GoodReductionJacobian

namespace PRank

theorem dvd_finrank_fibre {k : Type} [Field k] {X P Y : Scheme.{0}} (p : X ⟶ P) (q : P ⟶ Y) (e : Spec (.of k) ⟶ Y) [IsFinite p] [Flat p] [Surjective p]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsFinite (p ≫ q)] (r : ℕ) (hr : ∀ y, p.finrank y = r) (z : Spec (.of k)) : r ∣ (pullback.snd (p ≫ q) e).finrank z := by
  have : LocallyQuasiFinite q := by
    refine .of_finite_preimage_singleton q fun y => (((p ≫ q).finite_preimage_singleton y).image p).subset fun x hx => ?_
    obtain ⟨w, rfl⟩ := p.surjective x
    exact ⟨w, by simpa using hx, rfl⟩
  have : IsFinite (pullback.snd q e) := .of_locallyQuasiFinite _
  have h := Scheme.Hom.finrank_comp_of_finrank_eq_const (pullback.snd p (pullback.fst q e)) (pullback.snd q e) r
    (fun y => by rw [Scheme.Hom.finrank_pullback_snd, hr]) z
  rw [← pullbackRightPullbackFstIso_hom_snd, Scheme.Hom.finrank_comp_left_of_isIso] at h
  exact ⟨_, h⟩

section
variable {k : Type} [Field k] {A : AbelianVariety k} {G : Scheme.{0}} {κ : G ⟶ A.X.left}

theorem inv_mem (h : IsSubgroupScheme A κ) {T : Over (Spec (.of k))} (x : T ⟶ A.X) (hx : ∃ t, t ≫ κ = x.left) : ∃ t, t ≫ κ = (x⁻¹).left := by
  have := (h.2 T).2 1 x (h.2 T).1 hx
  rwa [_root_.one_mul] at this

theorem mul_mem (h : IsSubgroupScheme A κ) {T : Over (Spec (.of k))} (x y : T ⟶ A.X) (hx : ∃ t, t ≫ κ = x.left) (hy : ∃ t, t ≫ κ = y.left) :
    ∃ t, t ≫ κ = (x * y).left := by
  have := (h.2 T).2 x y⁻¹ hx (inv_mem h y hy)
  rwa [inv_inv] at this

theorem mul_comp_pow {n : ℕ} (hn : κ ≫ (𝟙 A.X ^ n).left = κ ≫ (1 : A.X ⟶ A.X).left) {T : Over (Spec (.of k))} (a b : T ⟶ A.X) (hab : a * b = b * a)
    (t : T.left ⟶ G) (ht : t ≫ κ = a.left) : (a * b) ≫ (𝟙 A.X ^ n) = b ≫ (𝟙 A.X ^ n) := by
  have h1 : a ≫ (𝟙 A.X ^ n) = a ≫ (1 : A.X ⟶ A.X) := Over.OverMorphism.ext (by rw [Over.comp_left, Over.comp_left, ← ht, Category.assoc, Category.assoc, hn])
  rw [MonObj.comp_pow, Category.comp_id, MonObj.comp_one] at h1
  rw [MonObj.comp_pow, MonObj.comp_pow, Category.comp_id, Category.comp_id, Commute.mul_pow hab, h1, _root_.one_mul]
end

end PRank

theorem rank_dvd : St_rank_dvd := by
  intro k _ _ A g n G κ hg hκ hfin hn hkill
  obtain ⟨hA, hc, -, -⟩ := to_bundle.1 k A
  have := hκ.1
  obtain ⟨P, s, LP, p, hs, w, hP, -, _, _, _, _, -, -, hpb, ⟨hcol⟩⟩ :=
    RelativeGroupLaw.exists_quotient_abelianSchemePropertyBundle_of_finiteFlat_subgroup (law A.X) hA (fun t x y => hc t x y)
      ((law A.X).forall_finset_exists_isAffineOpen_of_isAlgClosed hA) κ (fun t => (hκ.2 (Over.mk t)).1)
      (fun t x y hx hy => by
        obtain ⟨a, rfl⟩ := toPt_surjective (T := Over.mk t) x
        obtain ⟨b, rfl⟩ := toPt_surjective (T := Over.mk t) y
        exact PRank.mul_mem hκ a b hx hy)
      (fun t x hx => by
        obtain ⟨a, rfl⟩ := toPt_surjective (T := Over.mk t) x
        exact PRank.inv_mem hκ a hx)
  obtain ⟨-, hrank, hN, -, -, -⟩ := RelativeGroupLaw.isFinite_schemeKerStr_and_finrank_eq_pow_and_finrank_schemeNsmul_eq_pow k A.X.hom (law A.X) hc hA g n hn
  have hpow : (law A.X).schemeNsmul n = (𝟙 A.X ^ n).left := (congrArg Subtype.val (toPt_pow (𝟙 A.X) n)).symm
  have hco : pullback.snd (κ ≫ A.X.hom) A.X.hom ≫ (law A.X).schemeNsmul n = (law A.X).action κ ≫ (law A.X).schemeNsmul n := by
    obtain ⟨a, ha⟩ := toPt_surjective (T := Over.mk (RelativeGroupLaw.actionSource A.X.hom κ)) ((law A.X).actionFstPoint κ)
    obtain ⟨b, hb⟩ := toPt_surjective (T := Over.mk (RelativeGroupLaw.actionSource A.X.hom κ)) ((law A.X).actionSndPoint κ)
    have h1 : (law A.X).action κ = (a * b).left := by
      rw [RelativeGroupLaw.action_def, ← ha, ← hb]
      rfl
    have h2 : pullback.snd (κ ≫ A.X.hom) A.X.hom = b.left := (congrArg Subtype.val hb).symm
    have h3 : pullback.fst (κ ≫ A.X.hom) A.X.hom ≫ κ = a.left := (congrArg Subtype.val ha).symm
    have h4 := PRank.mul_comp_pow hkill a b (toPt_injective (hc _ (homAsPoint a) (homAsPoint b))) _ h3
    have h5 : (a * b).left ≫ (𝟙 A.X ^ n).left = b.left ≫ (𝟙 A.X ^ n).left := congrArg (fun z => z.left) h4
    exact (congrArg₂ (· ≫ ·) h2 hpow).trans (h5.symm.trans (congrArg₂ (· ≫ ·) h1 hpow).symm)
  obtain ⟨q, hq⟩ : ∃ q : P ⟶ A.X.left, p ≫ q = (law A.X).schemeNsmul n := ⟨(Cofork.IsColimit.desc' hcol _ hco).1, (Cofork.IsColimit.desc' hcol _ hco).2⟩
  have hqs : q ≫ A.X.hom = s := Cofork.IsColimit.hom_ext hcol (show p ≫ q ≫ A.X.hom = p ≫ s by
    rw [← Category.assoc, hq, hs, RelativeGroupLaw.schemeNsmul_over])
  have : IsProper (q ≫ A.X.hom) := by rw [hqs]; exact hP.proper
  have : IsProper q := .of_comp q A.X.hom
  have : IsFinite (p ≫ q) := by rw [hq]; exact hN
  have hr : ∀ y, p.finrank y = schemeRank A κ := fun y => by
    obtain ⟨x, rfl⟩ := p.surjective y
    rw [← Scheme.Hom.finrank_of_isPullback _ _ p p hpb.flip x, Scheme.Hom.finrank_pullback_snd]
    exact congrArg _ (Subsingleton.elim _ _)
  have h := PRank.dvd_finrank_fibre p q ((law A.X).one (𝟙 _)).1 _ hr (IsLocalRing.closedPoint k)
  rw [hq] at h
  exact hrank ▸ h

end MainClauses.AbelianCuspForms
