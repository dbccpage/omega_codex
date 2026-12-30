import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.Defs
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.Degrees.ConstantFactor
import Gln.GaussianModel.SteinbergRankThree.Surface.Polarisation.FiniteDegree
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.HardSubspaceWidth.CostMonotonicity

namespace SteinbergRankThree.Hodge.Variety
open GaussianFoundations GaussianFoundations.Galois Maass
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {X Y N A N' A' C : Ω.Sub Unit} {ξ : V.Cl} {u v m : ℝ}

private theorem const_rich₂ : V.const.Rich := ⟨V.packings, V.swaps.mono le_rfl V.le⟩
private theorem isOld (c : V.const C) : old V.const C := const_rich₂.swaps_iff_le_exchangeable.1 V.swaps (V.le c)

variable (V) in
def sheaves : Class Ω := V.const.toClass.adjoin fun Y : {Y // V.Finite (sys ⊤ Y)} => Y.1

omit [Complete Ω] in
theorem sheaves_le : V.sheaves ≤ V.field.toClass := Class.adjoin_le.2 ⟨fun _ _ _ c => V.le c, fun Y => (Sys.over_sys.1 Y.2.over).2.1⟩

theorem sheaf_iff : V.Sheaf Y ↔ V.sheaves Y := by
  refine ⟨fun y => ?_, fun y => ⟨sheaves_le y, fun z => .of_adjoin (N := fun _ => ⊤) Subtype.prop (fun _ => le_top) y V.const.top ?_⟩⟩
  · obtain rfl | z := eq_or_ne Y ⊤
    exacts [Class.top _, Class.adjoin_self _ (fun Y : {Y // V.Finite (sys ⊤ Y)} => Y.1) ⟨Y, y.finite z⟩]
  exact (exc_nonneg ..).lt_of_ne' fun e => z (top_unique (excess_eq_zero₂.1 e))

theorem Sheaf.const (c : V.const C) : V.Sheaf C := sheaf_iff.2 (Class.le_adjoin _ _ c)
theorem Sheaf.inf (x : V.Sheaf X) (y : V.Sheaf Y) : V.Sheaf (X ⊓ Y) := sheaf_iff.2 (Class.inf _ (sheaf_iff.1 x) (sheaf_iff.1 y))
theorem Sheaf.sup (x : V.Sheaf X) (y : V.Sheaf Y) : V.Sheaf (X ⊔ Y) := sheaf_iff.2 (Class.sup _ (sheaf_iff.1 x) (sheaf_iff.1 y))

omit [Complete Ω] in
protected theorem Sheaf.perm (x : V.Sheaf X) (g) : V.Sheaf (perm g X) := ⟨V.field.perm_mem g x.field, fun z => by
  have := x.finite (by rintro rfl; simp at z); rwa [← sys_perm g, Lax.map_top] at this⟩

theorem Sheaf.finite_sys (a : V.Sheaf A) (n : V.const N) (p : 0 < exc N A) : V.Finite (sys N A) :=
  .of_adjoin (N := fun _ => ⊤) Subtype.prop (fun _ => le_top) (sheaf_iff.1 a) n p

private theorem covers (n : V.const N) (e : N ⊓ A = N ⊓ A') : Sys.Covers V.const 0 (sys N A) (sys N A') := fun M m Λ l => by
  simp [Sys.hull_mul_congr n m.source l e]

private theorem finite_inf (x : V.Finite (sys N A)) : V.Finite (sys N (N ⊓ A)) :=
  have ⟨n, a, p⟩ := Sys.over_sys.1 x.over
  x.of_covers (Sys.over_sys.2 ⟨n, V.field.inf (V.le n) a, by simpa⟩) (covers n (by simp))

theorem Sheaf.of_finite (x : V.Finite (sys N A)) : V.Sheaf (N ⊓ A) := ⟨(Sys.over_sys.1 (finite_inf x).over).2.1, fun z =>
  .of_adjoin (fun _ : Unit => finite_inf x) (fun _ => inf_le_left) (Class.adjoin_self _ (fun _ : Unit => N ⊓ A) ()) V.const.top <|
    (exc_nonneg ..).lt_of_ne' fun e => z (top_unique (excess_eq_zero₂.1 e))⟩

theorem poles_nonneg (n : Nef ξ) (X) : 0 ≤ ξ ⬝ V.poles X := n.dot_nonneg ((nef_cls _).smul (Sys.rank_nonneg _))

private theorem chern_zero (n : V.const N) (c : V.const C) : V.chern (sys N C) = 0 := by
  obtain e | p := (exc_nonneg N C).eq_or_lt
  · simp [chern, ← e]
  · simp [chern, cls_const (Sys.over_sys.2 ⟨n, c, p⟩)]

theorem poles_const (c : V.const C) : V.poles C = 0 := chern_zero V.const.top c
@[simp] theorem poles_perm (g) (X : Ω.Sub Unit) : V.poles (perm g X) = V.poles X := by rw [poles, poles, ← sys_perm g ⊤ X, Lax.map_top]

theorem Sheaf.chern_submod (a : V.Sheaf A) (a' : V.Sheaf A') (n : V.const N) (n' : V.const N') (l : A ≤ N) (l' : A' ≤ N') :
    V.chern (sys (N ⊓ N') (A ⊓ A')) + V.chern (sys (N ⊔ N') (A ⊔ A')) ≤ V.chern (sys N A) + V.chern (sys N' A') := by
  have i := V.const.inf n n'; have s := V.const.sup n n'
  refine sub_nonneg.1 <| (sum_cls_nonneg (V := V) (c := ![exc N A, exc N' A', -exc (N ⊓ N') (A ⊓ A'), -exc (N ⊔ N') (A ⊔ A')])
    (Y := ![sys N A, sys N' A', sys (N ⊓ N') (A ⊓ A'), sys (N ⊔ N') (A ⊔ A')]) ?_ ?_ fun M m Λ p => ?_).trans_eq
      (by simp [Fin.sum_univ_four, chern]; abel)
  · intro j z; fin_cases j
    exacts [a.finite_sys n ((exc_nonneg ..).lt_of_ne' z), a'.finite_sys n' ((exc_nonneg ..).lt_of_ne' z),
      (a.inf a').finite_sys i ((exc_nonneg ..).lt_of_ne' (neg_ne_zero.1 z)), (a.sup a').finite_sys s ((exc_nonneg ..).lt_of_ne' (neg_ne_zero.1 z))]
  · rw [Fin.sum_univ_four]; dsimp
    linarith [excess_of_ge₂ l, excess_of_ge₂ l', excess_of_ge₂ (inf_le_inf l l'), excess_of_ge₂ (sup_le_sup l l'), rk_sup_add_inf N N', rk_sup_add_inf A A']
  · rw [Fin.sum_univ_four]; dsimp
    simp only [neg_mul, Sys.excess_mul_hull_mul (k := V.const) _ m p, n, n', i, s]
    linear_combination mul_le_mul_of_nonneg_right (RankTwoForms.Change.preHull_mul_submodular (k := V.const) p N A N' A' M) (inv_nonneg.2 m.pos.le)

theorem chern_eq_poles_of_finite (x : V.Finite (sys N A)) : V.chern (sys N A) = V.poles (N ⊓ A) := by
  have ⟨n, _, p⟩ := Sys.over_sys.1 x.over
  have a := Sheaf.of_finite x
  obtain ⟨C, c, h⟩ := const_rich₂.exists_isCompl (isOld n)
  rw [show V.chern (sys N A) = V.chern (sys N (N ⊓ A)) by
    simp [chern, (cls_le_of_covers x (covers (A' := N ⊓ A) n (by simp))).antisymm (cls_le_of_covers (finite_inf x) (covers n (by simp)))]]
  refine le_antisymm ?_ ?_
  · simpa [chern_zero V.const.top n, poles] using chern_add_le (a.finite fun e => p.ne' (by simp [(inf_eq_top_iff.1 e).2])) n le_top
  · simpa [h.inf_eq_bot, h.sup_eq_top, chern_zero, c, poles] using a.chern_submod (.const V.const.bot) n c inf_le_left bot_le

theorem chern_eq_poles (a : V.Sheaf A) (n : V.const N) : V.chern (sys N A) = V.poles (N ⊓ A) := by
  obtain e | p := (exc_nonneg N A).eq_or_lt
  · simp [chern, ← e, inf_eq_left.2 (excess_eq_zero₂.1 e.symm), poles_const n]
  exact chern_eq_poles_of_finite (a.finite_sys n p)

theorem poles_submod (n : Nef ξ) (x : V.Sheaf X) (y : V.Sheaf Y) :
    ξ ⬝ V.poles (X ⊓ Y) + ξ ⬝ V.poles (X ⊔ Y) ≤ ξ ⬝ V.poles X + ξ ⬝ V.poles Y := by
  simpa [poles] using n.dot_le (x.chern_submod y V.const.top V.const.top le_top le_top)

theorem poles_sup (x : V.Sheaf X) (y : V.Sheaf Y) (i : Indep X Y) : V.poles (X ⊔ Y) = (1 - rk Y) • V.poles X + (1 - rk X) • V.poles Y := by
  obtain rfl | a := eq_or_ne X ⊤
  · simp [poles_const]
  obtain rfl | b := eq_or_ne Y ⊤
  · simp [poles_const]
  have ⟨S, o, p⟩ := i
  have e := cls_mul (x.finite a) (y.finite b)
  rw [sys_mul (Class.top _) o (Class.top _) p, top_inf_eq] at e
  simp only [poles, chern, Sys.rank_sys, excess_of_ge₂ le_top, e, i.rk_sup, rk_top, Nat.card_unique, Nat.cast_one]
  module

theorem Nef.cost_inter_poles_height_of_nef (n : Nef ξ) : RankTwoForms.Hybrid.Narrow.IsCorankMultiplicativeCost V.const V.sheaves (ξ ⬝ V.poles ·) where
  rich := const_rich₂
  le := Class.le_adjoin _ _
  nonneg := poles_nonneg n
  const c := by simp [poles_const c]
  submodular x y := (add_comm ..).trans_le (poles_submod n (sheaf_iff.2 x) (sheaf_iff.2 y))
  sup x c i := by simp [poles_sup (sheaf_iff.2 x) (.const c) i, poles_const c]

theorem poles_inf_const (x : V.Sheaf X) (c : V.const C) (i : Indep X C) : V.poles (X ⊓ C) = rk C • V.poles X := ext_dot fun Z => by
  simpa [dot_comm _ (V.cls Z)] using (nef_cls Z).cost_inter_poles_height_of_nef.inf (sheaf_iff.1 x) c i

theorem Tilted.mul_le (h : Tilted ξ u v m Y) (n : Nef ξ) (u0 : 0 ≤ u) (v0 : 0 ≤ v) (_ : V.field Y) (c : V.const C) (i : Indep Y C) (x : V.Sheaf X) :
    rk C * m ≤ ξ ⬝ V.poles X + u * exc X Y + v * exc (Y ⊓ C) X := by
  obtain ⟨S, T, s, -, d, o, p⟩ := i.exists_countable
  obtain ⟨E, e, q, k⟩ := const_rich₂.exists_isCompl_off (isOld c) s (On.compl p d)
  have j := On.indep_compl o q
  simpa using Descent.Heights.spectator_le h x u0 v0 k i j (fun g _ x => ⟨x.perm g, by simp⟩) fun Z z d => by
    have s := z.inf (.const e); have := poles_submod n x s
    rw [poles_inf_const z e d, dot_smul] at this
    simpa using And.intro (x.sup s) ((le_add_of_nonneg_left (poles_nonneg n _)).trans this)

end SteinbergRankThree.Hodge.Variety
