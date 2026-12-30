import Gln.GaussianModel.Ramanujan.Averaging.Edge.ClosureCurve
import Gln.GaussianModel.Ramanujan.Averaging.Edge.LinkExtension
import Gln.GaussianModel.Ramanujan.Averaging.Edge.DepthTwoSaturated
import Gln.GaussianModel.Ramanujan.Sheaf.SaturatedModules

namespace RamanujanBound.Average
open CategoryTheory Variety Polynomial

theorem exists_edge {k : Type} [Field k] {X : Variety k} [X.Projective] {s : ℕ} (L : Fin s → X.System (Fin 2)) (I : Ideal X.A) [X.Homog I]
    (hI : FiniteOver L I) (i : Fin s) (S : Finset X.G) :
    ∃ (n : ℕ) (f : ∀ b, Fin (n + 1) → Frac L I b), (∀ b, UnitOn L I (f b 0).num) ∧
      ∀ {K : Type} [Field K] [Algebra k K] {C : Type} [SmallCategory C] [Abelian C] [Linear K C] {J J' : GrMod X.deg C}
        (hJ : IsJets L I J) (hJ' : IsJets L I J'), Scalar K J → Scalar K J' → ∀ φ : J.obj 0 ⟶ J'.obj 0,
        (∀ j ≠ i, ∀ t t', IsCoord (L j) J t → IsCoord (L j) J' t' → t ≫ φ = φ ≫ t') →
        ∃ (W : GrMod X.deg C) (p : W ⟶ J) (p' : W ⟶ J'), X.SaturatedOn .univ W.el ∧ Scalar K W ∧ (∀ a b, ∀ x ∈ I, W.act a b x = 0) ∧
          (∀ j ≠ i, ∀ q : K[X], OnRoots (L j) q J → OnRoots (L j) q J' → OnRoots (L j) q W) ∧
          ∀ b ∈ S, IsRelation (p.app b) (p'.app b) (fun a => hJ.frac (f b a) ≫ φ) fun a => hJ'.frac (f b a) := by
  obtain ⟨M⟩ := Edge.nonempty_model hI i
  obtain ⟨e, v, n, h⟩ := M.exists_twist S
  choose f unit spans using h
  refine ⟨n, f, unit, fun hJ hJ' h h' φ hφ => ?_⟩
  obtain ⟨W, p, p', mono, sq, scalar, kills, roots, rel⟩ := M.exists_link e v hJ hJ' h h' φ hφ
  exact ⟨W, p, p', Mod.saturated_iff.2 (Edge.bijective_of_pullback M.curve.irr_a M.curve.irr_b M.curve.a.mem (M.curve.deg ▸ M.curve.b.mem) mono sq),
    scalar, kills, roots, fun b hb => rel _ (spans b hb)⟩

end RamanujanBound.Average
