import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Pairs.Relation

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Pairs

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology Maass Matrix Lin.Sub FormsAsCovers.Labels FormsAsCovers.Tuples
open FormsAsCovers.Tuples.Stable (box mem_box)
open Ground.Cell (limit)
open Robustness.Values (grow gc_grow grow_img)
open scoped ENNReal

theorem leak_rank_comap_diagonal_le_add {K ι : Type} [OpField K] [Fintype ι] [DecidableEq ι] (R : Submodule Kᵐᵒᵖ (ι → K)) {u v a : ι → K} (e : a * (v * u) = a) (fix : v * u * u = u) :
    Rk R (R.comap (Mx.lin (.diagonal a))) ≤ Rk R (R.comap (Mx.lin (.diagonal (a * u)))) + Rk R (R.comap (Mx.lin (.diagonal u))) := by
  have val (a x : ι → K) : Mx.lin (.diagonal a) x = a * x := funext (Matrix.mulVec_diagonal a x)
  have mul (x y : ι → K) : (R.map (Mx.lin (.diagonal y))).map (Mx.lin (.diagonal x)) = R.map (Mx.lin (.diagonal (x * y))) := by
    rw [← Submodule.map_comp]; congr 1; exact LinearMap.ext fun x => by simp only [LinearMap.comp_apply, val, mul_assoc]
  have first := Rk.map_le (Mx.lin (.diagonal a)) (R.map (Mx.lin (.diagonal (v * u)))) (R.map (Mx.lin (.diagonal u)))
  have size := Rk.map_le (Mx.lin (.diagonal v)) (R.map (Mx.lin (.diagonal u))) ⊥
  have last := Rk.map_le (Mx.lin (.diagonal (v * u))) (R.map (Mx.lin (.diagonal u))) R
  simp only [mul, e, fix, Submodule.map_bot] at first size last
  simp only [← Rk.map_left]
  refine (Rk.triangle ..).trans ((add_comm ..).trans_le (add_le_add le_rfl (first.trans (le_trans ?_ last))))
  exact (ENNReal.add_le_add_iff_right (Rk.ne_top (R.map (Mx.lin (.diagonal u))) ⊥)).1 (by grw [Rk.swap bot_le bot_le, size])

variable {B : Ground} {A : B.Tame tripleUltrafilter} {ι ι' ν : Type} {η α r : ℝ}

variable (A) in
def IsOver (a u b : Op A.L) : Prop := B.IsLocal (A.ι a) ∧ B.IsLocal (A.ι u) ∧ a * u = b ∧ ∃ v, a * (v * u) = a ∧ v * u * u = u

theorem lim_mul (h : B.SplitsAt tripleUltrafilter) (c : B.Cell tripleUltrafilter) {x y : Op A.L} (p : B.IsLocal (A.ι x)) (q : B.IsLocal (A.ι y)) : c.lim A (x * y) = c.lim A x * c.lim A y := by
  have e m : c.loc m (A.ι (x * y)) = c.loc m (A.ι x) * c.loc m (A.ι y) := by rw [map_mul]; exact map_mul (h.loc c m) ⟨_, p⟩ ⟨_, q⟩
  simp only [Ground.Cell.lim, e]; exact map_mul ultralimitOperator ..

theorem lim_one (h : B.SplitsAt tripleUltrafilter) (c : B.Cell tripleUltrafilter) : c.lim A 1 = 1 := by
  have e m : c.loc m (A.ι 1) = 1 := by rw [_root_.map_one]; exact map_one (h.loc c m)
  simp only [Ground.Cell.lim, e]; exact map_one ultralimitOperator

theorem _root_.FormsAsCovers.Summit.Prime.Decide.fractions (splits : B.SplitsAt tripleUltrafilter) {V : ν → Tuple A} {t k s} {a : ν → ι → Op A.L} {b : ν → ι' → Op A.L} (h : Decide A V t a (2 * η) α k s r) (η0 : 0 ≤ η)
    (each : ∀ i, ∃ j k, ∀ l ∈ s, IsOver A (a l i) (b l j) (b l k)) : Decide A V t b η α k s r := by
  rintro I κ _ _ e 𝒰 c π on X Y Z Z' R T U m few mem ⟨within, big, (le : m ≤ η)⟩ good cT dT above pos size reg cU sub rel
  classical
  have z := mul_nonneg η0 pos.le; have more : η * m ≤ 2 * η * m := by linarith only [z]
  refine h e c π on X Y Z Z' R T U m few mem ⟨within, big, show m ≤ 2 * η by linarith only [le, η0]⟩ good cT dT above pos size (reg.trans (by linarith only [z])) cU sub
    { low := rel.low, high := rel.high, total := rel.total.trans more, onto := rel.onto.trans more, injective := rel.injective.trans more, single := rel.single.trans more, commutes := fun i => ?_ }
  have pre (a : κ ⊕ κ → Op c.L) : ∃ S : c.L.Sub (κ ⊕ κ), ∀ v, v ∈ S ↔ (fun l => a l (v l)) ∈ limit R := by
    refine ⟨(inter fun i => (a i).graph.comap (.prod (.pull fun _ => i) (.pull fun _ => i)) : c.L.Sub ((κ ⊕ κ) ⊕ (κ ⊕ κ))).relPreimage (limit R), fun v => ?_⟩
    have r (X : κ ⊕ κ → c.L.Sub ((κ ⊕ κ) ⊕ (κ ⊕ κ))) v w : (inter X).Rel v w ↔ ∀ i, (X i).Rel v w := mem_inter
    simp [-Sum.forall, r, unit_fun_eq, ← funext_iff]
  choose S spec using pre
  have leak a : Rk (columns (limit R)) ((columns (limit R)).comap (Mx.lin (.diagonal a))) = .ofReal (exc (limit R) (S a)) :=
    by
    rw [← Rk_columns]; refine congrArg (Rk _) (Submodule.ext fun t => ?_)
    change (∀ v, _ ∈ limit R) ↔ ∀ v, _ ∈ S a; simp [spec, mulVec_diagonal]
  have old j : exc (limit R) (S fun l => (c.along (π l) (on l)).lim A (b (e l) j)) ≤ η * m := (rel.commutes j).elim fun _ k => (excess_mono₃ le_rfl fun v n => (spec ..).2 (k.2 v n)).trans k.1
  obtain ⟨j, k, each⟩ := each i
  choose p q eq v n inv using fun l => each _ (mem l)
  have := leak_rank_comap_diagonal_le_add (columns (limit R)) (a := fun l => (c.along (π l) (on l)).lim A (a (e l) i)) (u := fun l => (c.along (π l) (on l)).lim A (b (e l) j))
    (v := fun l => (c.along (π l) (on l)).act A (v l))
    (funext fun l => by simpa only [_root_.map_mul, (p l).act_eq, (q l).act_eq] using! congrArg ((c.along (π l) (on l)).act A) (n l))
    (funext fun l => by simpa only [_root_.map_mul, (q l).act_eq] using! congrArg ((c.along (π l) (on l)).act A) (inv l))
  rw [show (_ * _ : κ ⊕ κ → Op c.L) = fun l => (c.along (π l) (on l)).lim A (b (e l) k) from funext fun l => (lim_mul splits (c.along (π l) (on l)) (p l) (q l)).symm.trans (congrArg _ (eq l))] at this
  grw [leak, leak, leak, old k, old j, ← ENNReal.ofReal_add z z, ENNReal.ofReal_le_ofReal_iff (add_nonneg z z)] at this
  exact ⟨_, this.trans_eq (by ring), fun v => (spec _ v).1⟩

end FormsAsCovers.Summit.Prime.Pairs
