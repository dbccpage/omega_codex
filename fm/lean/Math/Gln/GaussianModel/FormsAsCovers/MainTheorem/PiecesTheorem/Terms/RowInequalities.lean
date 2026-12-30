import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.IrregularitySum

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Term
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Filter Model Model.Over FormsAsCovers.Tuples
open Grand.Limit (Divisors)
open Yoneda hiding stack blocks along

local notation "I" => ℕ × ℕ × ℕ

variable {P ρ κ : Type} [Divisors P] [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {B : Ground} {A : B.Tame tripleUltrafilter} {o h : Deg H}

section
variable {R : Inner Y H A} {deg deg' : ρ → Deg H} {l : ρ → ℕ} {f : κ → ρ}

theorem fold_cast (e : deg = deg') (G : R.Folding deg) {s : blocks Y deg} {t : blocks Y deg'} (k : s.1 = t.1) : (e ▸ G : R.Folding deg').fold t = G.fold s := by subst e; rw [Subtype.ext k]

theorem cut_eq (inj : f.Injective) : (Ends.cut (Y := Y) (l := l) (h := h) f).1 = .diagonal fun r => if ∃ i, f i = r then 1 else 0 := Matrix.ext fun a b => by
  simp only [Ends.cut, Ends.place, AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply, Ends.alone, Matrix.single_apply]
  obtain ⟨i, rfl⟩ | n := em (∃ i, f i = a)
  swap; · push Not at n; simp [n, Matrix.diagonal_apply]
  rw [Fintype.sum_eq_single i fun _ n => by simp [inj.ne n], Fintype.sum_eq_single i fun _ n => by simp [n.symm, Pi.zero_def]]
  simp [Matrix.diagonal_apply, Pi.one_def]

theorem rk_cut (G : R.Folding (l · • h)) (inj : f.Injective) : rk (img (G.fold (Ends.cut f)) ⊤) = ∑ i, Mx.rk (R.act (l (f i) • h) (l (f i) • h) 1) := by
  have z (i j) : R.act (l j • h) (l i • h) 0 = 0 := (G.tile_fold 0 i j).symm.trans (by rw [map_zero, map_zero])
  have e (s) : ‖G.fold s‖ = Mx.rk (R.block (l · • h) s) := by
    refine .trans (b := Mx.rk (.of fun _ _ : Unit => G.fold s)) ((Mx.rk_diagonal fun _ : Unit => G.fold s).trans (by simp [rkOf_field])).symm
      (le_antisymm ((Mx.rk_mul_le_left _ G.V).trans (Mx.rk_mul_le_right G.U (R.block _ s))) ?_)
    refine le_trans (congrArg Mx.rk (Matrix.ext fun p q => ?_)).le ((Mx.rk_mul_le_left _ G.U).trans (Mx.rk_mul_le_right G.V _))
    simpa [Matrix.mul_apply] using! (congrFun₂ (G.tile_fold s p.1 q.1) p.2 q.2).symm
  rw [img_top, Op.rk_range, e, show R.block (l · • h) (Ends.cut f : blocks Y (l · • h)) = .blockDiagonal' fun r => if ∃ i, f i = r then R.act (l r • h) (l r • h) 1 else 0 from
    Matrix.ext fun ⟨i, a⟩ ⟨j, b⟩ => by
      obtain rfl | n := eq_or_ne i j
      exacts [by by_cases k : ∃ t, f t = i <;> simp [Inner.block, cut_eq inj, k, z], by simp [Inner.block, cut_eq inj, n, z, Matrix.blockDiagonal'_apply_ne]], rk_blocks]
  exact (Fintype.sum_of_injective f inj _ _ (fun r (n : ¬∃ i, f i = r) => by simp only [n, ite_false, Mx.rk_zero]) fun _ => by simp).symm

theorem sum_rk (G : R.Folding (l · • h)) : ∑ i, Mx.rk (R.act (l i • h) (l i • h) 1) = 1 :=
  (rk_cut G Function.injective_id).symm.trans (by rw [show Ends.cut id = (1 : blocks Y (l · • h)) from Subtype.ext (by simp [cut_eq Function.injective_id]), G.fold.map_one]; simp)

theorem abs_rk_img (a : Op A.L) (U V : A.L.Sub Unit) : |rk (img a U) - rk (img a V)| ≤ dist U V := (abs_rk_sub_le ..).trans (by simpa using dist_img a a U V)

end

variable {R : Type} [OpField R] [Consts Y.C R] [Serves Y.C R] {Ξ : Exchange Y.C R} {T : NearSectionPair H Ξ} {N : Sites T A} {M : Y.Mod H} {Z : Products.GradedSubmodules M} {ω : Windows} {n : ℕ}

abbrev recast {deg deg' : ρ → Deg H} (σ : Scaled M N o deg) (e : deg = deg') : Scaled M N o deg' :=
  { σ with G := e ▸ σ.G, spans := by subst e; exact σ.spans, one := by subst e; exact σ.one }

def Windows.edge (ω : Windows) (d : ℕ) (b : Bool) (j : Fin (cond b 0 d + 1)) : Finset (Fin (d + 1)) × ω.Idx := ({j.castLE (by cases b <;> simp)}, .inr b)

theorem Windows.edge_injective (b) : (ω.edge d b).Injective := fun _ _ e => by simpa [edge] using e

@[simp] theorem Windows.level_edge (b j) : ω.level d (ω.edge d b j) = cond b ω.q 0 := by simp [level, edge, first, stride]

namespace Piece
variable (V : Piece N Z ω o h n)

abbrev cast : Scaled (Y := Y) (Products.GradedSubmodules.quot Z) N o (ω.level d · • h) := recast V.toScaled (ω.deg_eq h)

theorem range_cast : Set.range V.cast.G.fold = .range V.G.fold := by
  have {deg'} (e : ω.deg d h = deg') : Set.range (e ▸ V.G : V.inner.Folding deg').fold = .range V.G.fold := by subst e; rfl
  exact this _

def row (b : Bool) : Op A.L := V.cast.G.fold (Ends.cut (ω.edge d b))

theorem row_spec (b) : V.row b ∈ Set.range V.G.fold ∧ Lies B.rows (V.row b) ∧ V.row b * V.row b = V.row b :=
  ⟨V.range_cast ▸ ⟨_, rfl⟩, (V.cast.G.lies_fold (S := ∅) (.of_fixed fun γ => Matrix.ext fun i j => by
    rw [cut_eq (ω.edge_injective b), Matrix.smul_apply, Matrix.diagonal_apply]; split_ifs; exacts [smul_one γ, smul_zero γ, smul_zero γ])).mono (by rw [Set.image_empty, Set.union_empty]),
    (map_mul ..).symm.trans (congrArg _ (Subtype.ext (by rw [Subring.coe_mul, cut_eq (ω.edge_injective b), Matrix.diagonal_mul_diagonal]; congr! 2; split <;> simp)))⟩

def excess (l : ℝ) (U : A.L.Sub Unit) : ℝ := rk (img (V.row true) U) - l / (d + 1) * rk (img (V.row false) U)

theorem excess_eq {l U} {r : ℕ → ℝ} (e : ∀ b, rk (img (V.row b) U) = ∑ j, r (ω.level d (ω.edge d b j))) : V.excess l U = r ω.q - l * r 0 := by
  simp only [excess, e, ω.level_edge, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp; field_simp

theorem excess_top (l) : V.excess l ⊤ = Mx.rk (V.inner.act (ω.q • h) (ω.q • h) 1) - l * Mx.rk (V.inner.act (0 • h) (0 • h) 1) :=
  V.excess_eq (r := fun a => Mx.rk (V.inner.act (a • h) (a • h) 1)) fun b => rk_cut V.cast.G (ω.edge_injective b)

end Piece

theorem arithmetic {k K C m ε δ η γ e e' i ζ s r : ℝ} (k0 : 0 ≤ k) (K0 : 0 ≤ K) (one : 1 ≤ C) (m0 : 0 ≤ m) (pos : 0 ≤ ε * m) (low : -(C * ε) ≤ γ) (a : δ ≤ ε) (b : η ≤ ε)
    (growth : (γ - 2 * δ) * m ≤ e') (near : e' ≤ e + 5 * (ε * m)) (irr : i ≤ k * max 0 (K * (C * (e' + (C * ε + 2 * δ) * m) + η * m)) + 3 * (ε * m)) (small : ζ ≤ ε * m)
    (slack : s ∈ Set.Icc 0 (ε * m)) (s1 : s ≤ 1) (r1 : r ≤ 1) : letI D := k * K * C + C + 9; -(D * (ε * m)) ≤ e - ζ ∧ (1 - s) * i + s * r + ζ ≤ D * (e - ζ + D * (ε * m)) := by
  replace a := mul_le_mul_of_nonneg_right a m0; replace b := mul_le_mul_of_nonneg_right b m0; replace low := mul_le_mul_of_nonneg_right low m0
  obtain ⟨x, eq⟩ : ∃ x, x = e + (C + 7) * (ε * m) := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by linarith
  have z : 0 ≤ k * K * C * (ε * m) := by positivity
  have high : max 0 (K * (C * (e' + (C * ε + 2 * δ) * m) + η * m)) ≤ K * (C * x + C * (ε * m)) :=
    max_le (by positivity) (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (b.trans (le_mul_of_one_le_left pos one))) K0)
  grw [high] at irr
  replace irr := (mul_le_mul_of_nonneg_left irr (sub_nonneg.2 s1)).trans (mul_le_of_le_one_left (by positivity) (sub_le_self _ slack.1))
  refine ⟨by linarith, le_trans ?_ (mul_le_mul_of_nonneg_left (show x + ε * m ≤ _ by linarith) (by positivity))⟩
  linarith [mul_le_of_le_one_right slack.1 r1, slack.2, show 0 ≤ C * (x + ε * m) by positivity]

def cost (ω : Windows) (K C : ℝ) : ℝ := (ω.count + 2) * K * C + C + 9

theorem Piece.inequalities {E : Ends.Term Y H} (V : Piece N Z ω o E.h n) (p) {m γ ζ : ℝ} {W : E.Twists V.cast m} {L : Ends.Wide Y H} {K model} {U U' : A.L.Sub Unit}
    (g : W.Good (V := L) K U' γ model) (same : V.axes.x = E.x) (low : -(E.C * E.ε) ≤ γ) (fits : ω.q = E.q ∧ ω.step = E.step ∧ ∀ k, E.margin ≤ ω.start k ∧ ω.start k + E.margin ≤ E.q)
    (nums : 1 ≤ E.C ∧ 0 ≤ E.cost ∧ E.l / (d + 1) ∈ Set.Icc 0 4 ∧ E.δ ≤ E.ε ∧ E.η ≤ E.ε) (m0 : 0 ≤ m) (sub : (V.tuple p).IsSub U) (near : dist U U' ≤ E.ε * m) (small : ζ ≤ E.ε * m)
    (slack : (n + 2 : ℝ)⁻¹ ≤ E.ε * m) : letI C := cost ω E.cost E.C
    (-(C * (E.ε * m)) ≤ V.excess E.l U - ζ) ∧ (V.tuple p).irr U + ζ ≤ C * (V.excess E.l U - ζ + C * (E.ε * m)) := by
  obtain ⟨one, K0, ⟨l0, l4⟩, δε, ηε⟩ := nums
  have irr := g.irregularity_le ⟨V.diff.1, ω.deg_eq (d := d) E.h ▸ V.diff.2⟩ (x := V.x) (Matrix.ext fun ⟨i, a⟩ ⟨j, b⟩ => funext fun _ => by
      by_cases e : a = b <;> simp [blocks.koszul, koszulBlocks, Matrix.blockDiagonal_apply, e, RamanujanBound.Koszul.d_eq_sum, Pi.single_apply])
    (Sum.rec (fun k => ⟨ω.start k, .inr ⟨same, fun _ => fits.2.1 ▸ rfl, fits.2.2 k⟩⟩) fun b => ⟨ω.first (.inr b), .inl ⟨rfl, fun _ => rfl⟩⟩)
  have growth := g.growth
  rw [fold_cast (ω.deg_eq E.h) V.G (s := V.diff) rfl] at irr
  rw [← fits.1, ← V.excess_eq (U := U') (r := g.r) fun b => g.rank (ω.edge_injective b)] at irr growth
  have close := fun a => abs_le.1 ((abs_rk_img a U U').trans near)
  have e : V.excess E.l U' ≤ V.excess E.l U + 5 * (E.ε * m) := by
    unfold excess; linarith only [(close (V.row true)).1, mul_le_mul_of_nonneg_left (close (V.row false)).2 l0, mul_le_mul_of_nonneg_right l4 (dist_nonneg.trans near)]
  have i : (V.plain p).irr U ≤ rk U' - 2 * rk (img (V.G.fold V.diff) U') + 3 * (E.ε * m) := by
    rw [show (V.plain p).irr U = rk U - rk (⊥ : A.L.Sub Unit) - 2 * exc (img (V.G.fold V.diff) U) ⊥ from rfl, rk_bot, excess_bot₂]
    linarith only [(close (V.G.fold V.diff)).1, (abs_le.1 ((abs_rk_sub_le U U').trans near)).2]
  rw [(V.termSharedConstants p).irr_eq ((V.termSharedConstants p).isSub_iff.1 sub), cost]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat] at irr
  exact arithmetic (by positivity) K0 one m0 (dist_nonneg.trans near) low δε ηε growth e (i.trans (add_le_add irr le_rfl)) small ⟨by positivity, slack⟩
    (inv_le_one_of_one_le₀ (by linarith only [n.cast_nonneg (α := ℝ)])) (by simpa using rk_mono (le_top (a := U)))

end FormsAsCovers.Summit.Prime.Term
