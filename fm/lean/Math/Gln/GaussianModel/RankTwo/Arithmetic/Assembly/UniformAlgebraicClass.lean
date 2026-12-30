import Gln.GaussianModel.RankTwo.Arithmetic.Assembly.GaloisClasses
import Gln.GaussianModel.RankTwo.Arithmetic.Assembly.Points

namespace RankTwoForms.Arithmetic.ArithmeticSynthesis
open GaussianFoundations GaussianFoundations.Galois Maass Descent

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [Complete K] {S : GenericSurface Ω} {E M A N : Coeff S}

theorem NearAlgebraic.exists_class {ν : E.Hom N} {η ε} (alg : NearAlgebraic ν η ε) (i : E.Hom M) (j : M.Hom A) (closed : IsClosure (⊤ : SubField A.k) ⊤)
    (o : ∀ ⦃ι : Type⦄ [Finite ι] (X : M.k.Sub ι), old i.emb.range X) {ρ : Point M.k N.k} (onto : Onto ρ)
    (comm : ∀ {ι : Type} [Finite ι] (X : E.k.Sub ι), ρ (i.emb X) = ν.emb X) {x₀ : Point A.k K} (same : HaveEqualRanks ρ (x₀.after j.emb)) :
    ∃ (G : Coeff S) (g : E.Hom G) (κ : G.Hom A) (X : _), IsGal g ∧ κ.comp g = j.comp i ∧ ‖X‖ ≤ 1 ∧ ∀ (B) (x : A.Spec B), HaveEqualRanks x₀ x.point →
      ∃ (e : N.Hom B) (k : G.Hom B), (∀ {ι : Type} [Finite ι] (Z : M.k.Sub ι), e.emb (ρ Z) = x.point (j.emb Z)) ∧ x.comp κ.spec = k.spec ∧
        ε ≤ inner ℝ (k.prim X) (e.prim η) := by
  have r := (j.comp i).emb.rich_range
  obtain ⟨P, -, cl⟩ := closed.exists_closure_le r le_top
  obtain ⟨G, κ, rfl⟩ := exists_sub A (cl.1.rich_of_intermediate r cl.1.le le_rfl) fun _ _ X => cl.1.le ⟨_, trivial, emb_f _ X⟩
  obtain ⟨g, eg⟩ := exists_lift κ (j.comp i) fun _ _ X => cl.1.le (SitedFieldEmbedding.range_self _ X)
  have gal := isGal g κ (eg ▸ cl.1)
  obtain ⟨O, u, eu⟩ := exists_sub A (r.hasPackingsAndSwaps_of_le_of_le le_baseConstantPart le_rfl) fun _ _ X => le_baseConstantPart ⟨_, trivial, emb_f _ X⟩
  obtain ⟨j', ej⟩ := exists_lift u j fun _ _ X => eu ▸ i.emb.rich_range.compatible_with_map (j.emb.toPartialFieldEmb ⊤) le_top
    (by rintro _ _ _ ⟨X, -, rfl⟩; exact ⟨X, trivial, rfl⟩) trivial (o X)
  obtain ⟨κ', eκ⟩ := exists_lift u κ fun _ _ X => eu ▸ le_baseConstants_of_swaps (cl.1.swaps le_rfl r.2) (κ.emb.range_self X)
  obtain ⟨e₀, h₀⟩ := onto.exists_emb same
  obtain ⟨V, _, _, _, y, v, dense, eq⟩ := exists_image x₀ u.emb r (eu ▸ le_baseConstantPart) eu.le ((j.comp i).emb.transfer (e₀.comp ν.emb))
    (by rintro _ _ _ ⟨X, -, rfl⟩; exact (SitedFieldEmbedding.transfer_apply ..).trans ((congrArg (e₀ ·) (comm X).symm).trans (h₀ _)))
  have tests : HaveEqualRanks y (x₀.after u.emb) := fun _ _ _ _ f X => by rw [← v.rk_eq, Hom.map_map, eq]; rfl
  subst ej eκ
  obtain ⟨e, h⟩ := onto.exists_emb (y := y.after j'.emb) fun _ _ _ _ f X => (tests f _).symm.trans (same f X)
  have base {ι : Type} [Finite ι] (X : E.k.Sub ι) : y (κ'.emb (g.emb X)) = e (ν.emb X) := by
    rw [← comm, h]; exact congrArg (y ·) (u.emb.eq_iff.1 congr($(eg).emb X))
  obtain ⟨k, ek, c⟩ := gal.exists_hom (σ := (toPush N e).comp ν) ⟨y.after κ'.emb, Point.ext fun _ _ X => by simpa using base (E.f X)⟩ (spec_ext fun _ _ => base)
  obtain ⟨X, one, d⟩ := alg G _ g _ k gal (.of_closed_range rich_top ((u.comp κ').emb.toPartialFieldEmb ⊤) (cl.self r)) c
  refine ⟨G, g, _, X, gal, eg, one, fun B x s => ?_⟩
  obtain ⟨σ, eσ⟩ := dense.exists_emb (y := x.point.after u.emb) fun _ _ _ _ f X => (s f _).trans (tests f X)
  let w : (push N e).Hom B := ⟨σ, SitedFieldEmbedding.ext fun _ _ X => by simpa [eσ] using congrArg (σ ·) (base (E.f X)).symm⟩
  refine ⟨w.comp (toPush N e), w.comp k, fun Z => (congrArg (σ ·) (h Z)).trans (eσ _), ?_, by simpa only [Coeff.Hom.prim_comp, LinearIsometry.inner_map_map]⟩
  rw [w.spec_comp, ek]
  exact spec_ext fun _ _ _ => (eσ _).symm

end RankTwoForms.Arithmetic.ArithmeticSynthesis
