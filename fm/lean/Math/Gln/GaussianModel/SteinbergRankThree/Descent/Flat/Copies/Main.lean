import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Copies.Dense.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Copies.Rigidity.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Copies.HullComparison

namespace SteinbergRankThree.Descent.Base

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass Hodge Hodge.Variety Filter Topology

variable {G : HaarGroup} {A : Base G} {F : A.Over} {𝓕 : Family F.V} {S : Set Site}

theorem Over.exists_flat_class {B : A.Over} {X D} (y : B.V.Finite X) (d : B.IsTrue D) (ne : B.V.cls X ⬝ D ≠ 0)
    (h : ∀ {T α δ}, B.v.tower.Fits T α → 0 < δ → ∃ (N E : A.Over) (l : N.Hom E) (r : B.Hom E) (X' : Sys N.Ω), FlatExt N.base ∧
      X'.Over N.v.const N.v.field ∧ (∀ Λ ≥ 0, (B.v.pad T α * X).hull B.v.const Λ ≤ X'.hull N.v.const Λ + δ * Λ) ∧
        r.Degenerates (B.v.pad T α * X) (l.sys X')) :
    ∃ (N E : A.Over) (l : N.Hom E) (r : B.Hom E) (ξ : N.SurfaceClass), FlatExt N.base ∧ l.cl ξ ⬝ r.cl D ≠ 0 := by
  obtain ⟨prim, c, plus, minus⟩ := d
  have c₀ : 0 ≤ c := by simpa [prim] using B.v.tower.nef_H.dot_nonneg plus
  have pos := half_pos (abs_pos.2 ne)
  obtain ⟨ρ, p, near⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 <|
    (Continuous.tendsto' (f := fun u : B.SurfaceClass => |u ⬝ D|) (by fun_prop) 0 0 (by simp)).eventually_lt_const pos
  obtain ⟨ε, q, small⟩ := exists_pos_mul_lt pos c
  obtain ⟨T, α, f, cls, δ, u, rigid⟩ := Over.exists_rigid y (lt_min p q)
  obtain ⟨N, E, l, r, X', flat, x, lower, upper⟩ := h f u
  have fin := f.finite.mul y
  have fin' := upper.finite fin x
  refine ⟨N, E, l, r, N.V.cls X', flat, fun zero => ?_⟩
  rw [l.cl_cls fin'] at zero
  replace rigid := rigid E r _ (l.finite fin') (fun Λ n => l.hull_sys x n ▸ lower Λ n) (by simpa only [pow_one] using upper 1)
  replace plus := upper.dot_le fin (l.finite fin') plus
  replace minus := upper.dot_le fin (l.finite fin') minus
  replace near := near (mem_closedBall_zero_iff.2 (cls.trans (min_le_left ..)))
  rw [sub_dot, smul_dot, prim, mul_zero, sub_zero, abs_lt] at near
  grw [min_le_right, dot_comm B.H, dot_comm E.H] at rigid
  simp only [map_add, map_sub, map_smul, r.cl_H, dot_add, dot_sub, dot_smul, zero] at plus minus
  have sum := congr($(cls_mul f.finite y) ⬝ D).trans (add_dot ..)
  obtain ⟨a, -⟩ | ⟨a, -⟩ := abs_cases (B.V.cls X ⬝ D) <;> linarith [near.1, near.2, mul_le_mul_of_nonneg_left rigid c₀]

theorem Twist.exists_flat_class (t : Twist F 𝓕) {Y : t.lim.Ω.Sub Unit} {Z : ℕ → F.Ω.Sub Unit} (y : t.lim.V.Finite (sys ⊤ Y))
    (z : ∀ n, F.v.field (Z n)) (e : t.terms Y = ulim 𝓕.𝒰 Z) (s : S.Countable) (o : ∀ n, On S (Z n))
    (h : ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, ∃ d : Spread F.consts S ∅ ε, F.v.const d.Q ∧ F.v.const d.map.graph ∧ d.Dense F.consts ⊤ ∧ d.Dense F.fns (Z n))
    {D} (d : t.lim.IsTrue D) (ne : t.lim.V.cls (sys ⊤ Y) ⬝ D ≠ 0) :
    ∃ (N E : A.Over) (l : N.Hom E) (r : t.lim.Hom E) (ξ : N.SurfaceClass), FlatExt N.base ∧ l.cl ξ ⬝ r.cl D ≠ 0 :=
  have ⟨_, mem, lt⟩ := Sys.over_sys.1 y.over
  Over.exists_flat_class y d ne fun f => t.exists_copy mem z e s o h f (by rwa [exc, top_sup_eq, rk_top, Nat.card_unique, Nat.cast_one, sub_pos] at lt)

end SteinbergRankThree.Descent.Base
