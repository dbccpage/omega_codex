import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.RelationFibres
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.FirmPreimage

noncomputable section

namespace FormsAsCovers.Summit.Products.Steps

open Grand.Limit Filter Topology Products.Lat Products.Lat.Stage Finset Products.Union

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {g e t : Point} {r τ : ℝ}
  {𝒟 : Family W} {I J I' J' A Z A' Z' : W.Part} {N : W.Sub} {u : W.Endo e} {p : Presented W}

section
variable {α β : Type} [Fintype α] [Fintype β] {s : ∀ n, System α β (W.M n)} {a : α → Point} {b : β → Point} {i₀ : α} {I I' : α → W.Part} {J J' : β → W.Part}

theorem exists_tame (h : ∀ i, (I i).IsTame (a i)) : ∃ l : Filter (α → W.Sub), l.NeBot ∧ (∀ i, Tendsto (· i) l (large (I i))) ∧ ∀ᶠ N in l, ∀ i, (N i).IsTame (a i) :=
  have k i := tendsto_inf.1 (tendsto_eval_pi (fun i => large (I i) ⊓ 𝓟 {N : W.Sub | N.IsTame (a i)}) i)
  ⟨_, pi_neBot.2 fun i => frequently_iff_neBot.1 (h i), (k · |>.1), eventually_all.2 fun i => tendsto_principal.1 (k i).2⟩

theorem excess_solve_le_sum₂ (sys : 𝒟.IsSystem s a b i₀) (pos : g.Pos) (h : ∀ i, (I i).IsTame (g + a i)) (h' : ∀ i, (I' i).IsTame (g + a i)) (k : ∀ j, (J j).IsTame (g + b j))
    (k' : ∀ j, (J' j).IsTame (g + b j)) : exc g (solve s I J i₀) (solve s I' J' i₀) ≤ ∑ i, exc (g + a i) (I i) (I' i) + ∑ j, exc (g + b j) (J j) (J' j) := by
  obtain ⟨l₁, _, t₁, e₁⟩ := exists_tame h; obtain ⟨l₂, _, t₂, e₂⟩ := exists_tame h'
  obtain ⟨l₃, _, t₃, e₃⟩ := exists_tame k; obtain ⟨l₄, _, t₄, e₄⟩ := exists_tame k'
  have id := tendsto_id (x := (l₁ ×ˢ l₂) ×ˢ l₃ ×ˢ l₄)
  replace t₁ i := (t₁ i).comp id.fst.fst; replace t₂ i := (t₂ i).comp id.fst.snd; replace t₃ i := (t₃ i).comp id.snd.fst; replace t₄ i := (t₄ i).comp id.snd.snd
  refine le_of_tendsto_of_tendsto (tendsto_excess_large (tendsto_solve s (N := fun x : (_ × _) × _ => x.1.1) (A := (·.2.1)) t₁ t₃ i₀)
    (tendsto_solve s (N := (·.1.2)) (A := (·.2.2)) t₂ t₄ i₀) g)
    ((tendsto_finsetSum _ fun i _ => tendsto_excess_large (t₁ i) (t₂ i) _).add (tendsto_finsetSum _ fun j _ => tendsto_excess_large (t₃ j) (t₄ j) _))
    (((e₁.prod_mk e₂).prod_mk (e₃.prod_mk e₄)).mono fun x m => (scales ..).le (.add (.sum _ fun i => ?_) (.sum _ fun j => ?_)) fun n => (s n).excess_solve_le_sum ..)
  exacts [(m.1.1 i).tendsto (m.1.2 i) (pos.add _) ((F.near_deg g).near_add (sys.left i).2), (m.2.1 j).tendsto (m.2.2 j) (pos.add _) ((F.near_deg g).near_add (sys.right j).2)]

theorem gap_solve (sys : 𝒟.IsSystem s a b i₀) (pos : g.Pos) (h : ∀ i, (I i).IsTame (g + a i) ∧ (I' i).IsTame (g + a i) ∧ gap (g + a i) (I i) (I' i) ≤ r)
    (k : ∀ j, (J j).IsTame (g + b j) ∧ (J' j).IsTame (g + b j) ∧ gap (g + b j) (J j) (J' j) ≤ r) :
    gap g (solve s I J i₀) (solve s I' J' i₀) ≤ (Fintype.card α + Fintype.card β) * r := by
  refine (add_le_add (excess_solve_le_sum₂ sys pos (h · |>.1) (h · |>.2.1) (k · |>.1) (k · |>.2.1)) (excess_solve_le_sum₂ sys pos (h · |>.2.1) (h · |>.1) (k · |>.2.1) (k · |>.1))).trans ?_
  rw [add_add_add_comm, ← sum_add_distrib, ← sum_add_distrib, add_mul, ← nsmul_eq_mul, ← nsmul_eq_mul]
  exact add_le_add (sum_le_card_nsmul _ _ r fun i _ => (h i).2.2) (sum_le_card_nsmul _ _ r fun j _ => (k j).2.2)

end

theorem Matches.congr (h : Matches g u N I J r) (a : W.plain.Def (g + e) I' ∧ gap (g + e) I' I = 0) (b : W.plain.Def (g + e) J' ∧ gap (g + e) J' J = 0) : Matches g u N I' J' r where
  __ := h
  left := a.1
  right := b.1
  ker := by grw [gap_trans _ _ (u.comap I), h.ker, gap_comap_le h.left.tame a.1.tame h.linear.pos, gap_comm, a.2, add_zero]
  onto := by grw [gap_congr gap_self b.2, gap_trans _ _ (u.map ↓⊤ ⊔ I), h.onto, gap_sup, a.2]; simp

theorem Matches.comp (h : Matches g u N I J r) (y : W.Scalar t) (z : t .slow = 0) (a : W.plain.Def (g + e + t) I') (l : y.endo.map I ≤ I')
    (loss : exc (g + e) J I ≤ exc (g + e + t) (y.endo.map J) I' + τ) (p : 0 ≤ τ) : Matches g (u.comp y.endo) N I' (y.endo.map J ⊔ I') (5 * r + τ) := by
  have onto : gap (g + e + t) ((u.comp y.endo).map ↓⊤ ⊔ I') (y.endo.map J ⊔ I') ≤ r := by
    have := gap_sup (g + e + t) (y.endo.map (u.map ↓⊤ ⊔ I)) I' (y.endo.map J) I'
    rw [gap_self, add_zero] at this
    replace := this.trans ((add_le_add (y.excess_scalar_map_le ..) (y.excess_scalar_map_le ..)).trans h.onto)
    rwa [y.endo.gc.l_sup, sup_assoc, sup_of_le_right l, ← u.map_comp] at this
  have b := (h.right.plain_map y.endo z).sup a
  have c := (excess_mono₂ le_rfl l _).trans ((y.excess_scalar_map_le ..).trans h.excess_map_principal_le)
  rw [add_assoc] at a b c onto; rw [add_assoc g] at loss
  refine ⟨by simp [h.slow, z], h.linear, a, b, ?_, by linarith [h.nonneg]⟩
  have x := abs_excess_sub_le_gap_add_gap (g + (e + t)) ((u.comp y.endo).map ↓⊤ ⊔ I') (y.endo.map J ⊔ I') I' I'
  have s := h.size
  rw [excess_sup_self₂, excess_sup_self₂, gap_self, (IsLinear.top h.linear.pos).part.excess_map_eq_comap_of_isTame a.tame h.linear.pos, excess_eq_size_sub_size_of_le (I := ↓⊤) (by simp)] at x
  rw [excess_eq_size_sub_size_of_le (I := ↓⊤) (by simp)] at s; rw [← u.map_comp, h.linear.part.excess_map_eq_comap_of_isTame a.tame h.linear.pos] at c
  rw [gap]; linarith [_root_.abs_le.1 x, _root_.abs_le.1 s, size_sub g ↓N ((u.comp y.endo).comap I')]

theorem formula_push (h : W.plain.Formula g N) (u : W.Endo e) (z : e .slow = 0) : W.plain.Formula (g + e) (u.push N) := by simpa using h.push (u := u) z trivial

theorem formula_base (h : p.Has g) : W.plain.Formula (g + p.e none) p.base :=
  sup_induction (.base (𝒟 := W.plain) (Point.Pos.add h.1 _)) (fun _ a _ b => a.sup b) fun i _ => by
    obtain ⟨c, e⟩ := exists_add_of_le (show p.e (some i) ≤ g + p.e none from (h.2 _ · |>.le))
    rw [e, add_comm]; exact formula_push (.top fun k => pos_of_lt_add_right ((h.2 _ k).trans_eq (congrFun e k))) _ (p.slow _)

theorem formula_ker (h : p.Has g) : W.plain.Formula g p.ker := .pull (p.slow _) trivial h.1 (formula_base h)

theorem formula_fibre (h : p.Has g) (y : W.Scalar t) (z : t .slow = 0) : W.plain.Formula (g + t) (p.ker ⊔ y.endo.push ⊤) :=
  ((formula_ker h).add t).sup (formula_push (.top h.1) _ z)

theorem has_add (h : p.Has g) (t) : p.Has (g + t) := ⟨Point.Pos.add h.1 t, fun j i => (h.2 j i).trans_le (by simp)⟩

structure Near (𝒟 : Family W) (p : Presented W) (g : Point) (A Z : W.Part) (τ : ℝ) : Prop where
  fine : 𝒟.IsFine
  has : p.Has g
  left : 𝒟.Def (g + p.e none) A
  right : 𝒟.Def (g + p.e none) Z
  onto : gap (g + p.e none) (↓((p.u none).push ⊤) ⊔ A) Z ≤ τ
  base : gap (g + p.e none) (↓p.base ⊔ 𝒟.bot) A ≤ τ
  ker : gap g ↓p.ker ((p.u none).comap A) ≤ τ

theorem pull_sup (u : W.Endo e) (N A : W.Sub) : u.pull (u.push N ⊔ A) = N ⊔ u.pull A := funext fun n => GradedSubmodules.ext fun a => by
  simp only [Endo.pull, Endo.push, Pi.sup_apply, Shifted.comap_apply _ rfl, GradedSubmodules.sup_apply]
  rw [(u.u n).map_apply rfl]; ext v; simp only [Submodule.mem_comap, Submodule.mem_sup, Submodule.mem_map]; constructor
  · rintro ⟨_, ⟨x, m, rfl⟩, y, k, e⟩; exact ⟨x, m, v - x, by simpa [← e], by simp⟩
  · rintro ⟨x, m, y, k, rfl⟩; exact ⟨_, ⟨x, m, rfl⟩, _, k, (map_add ..).symm⟩

def floor (𝒟 : Family W) (p : Presented W) (y : W.Scalar t) : W.Sub := (p.u none).push (y.endo.push ⊤) ⊔ (p.base ⊔ 𝒟.base)

namespace Near

variable (h : Near 𝒟 p g A Z τ)
include h

theorem isDef : W.plain.Def (g + p.e none) (↓p.base ⊔ 𝒟.bot) := (formula_base h.has).isDef.sup (h.fine.plain (.bot h.left.has))

theorem definable_and_gap_push_top_le : W.plain.Def (g + p.e none) ↓((p.u none).push ⊤ ⊔ (p.base ⊔ 𝒟.base)) ∧ gap (g + p.e none) ↓((p.u none).push ⊤ ⊔ (p.base ⊔ 𝒟.base)) Z ≤ 2 * τ := by
  rw [principal_sup, principal_sup]; refine ⟨(formula_push (.top h.has.1) _ (p.slow _)).isDef.sup h.isDef, ?_⟩
  grw [gap_trans _ _ (↓((p.u none).push ⊤) ⊔ A), h.onto, gap_sup, ← Family.bot, h.base, gap_self]; linarith

variable (k : Near 𝒟 p (g + t) A' Z' τ) (y : W.Scalar t) (z : t .slow = 0) (l : y.endo.map A ≤ A')
include k z l

theorem lower : W.plain.Def (g + t + p.e none) ↓(floor 𝒟 p y) ∧ 𝒟.Def (g + t + p.e none) (y.endo.map Z ⊔ A') ∧
    gap (g + t + p.e none) ↓(floor 𝒟 p y) (y.endo.map Z ⊔ A') ≤ 2 * τ ∧ gap (g + t) ↓(p.ker ⊔ y.endo.push ⊤) ((p.u none).comap ↓(floor 𝒟 p y)) ≤ 2 * τ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [floor, principal_sup, principal_sup]; exact (formula_push (formula_push (.top h.has.1) _ z) _ (p.slow _)).isDef.sup k.isDef
  · rw [add_right_comm]; exact h.right.map_sup h.fine z (h.fine.scalar y) (add_right_comm g t _ ▸ k.left)
  · have := (gap_sup (g + p.e none + t) _ A' _ A').trans (add_le_add ((add_le_add (y.excess_scalar_map_le ..) (y.excess_scalar_map_le ..)).trans h.onto) gap_self.le)
    rw [y.endo.gc.l_sup, sup_assoc, sup_of_le_right l, y.endo.map_principal, add_right_comm] at this
    grw [gap_trans _ _ (↓(y.endo.push ((p.u none).push ⊤)) ⊔ A'), this, floor, y.push_comm, principal_sup, principal_sup, gap_sup, ← Family.bot, k.base, gap_self]; linarith
  · grw [Endo.comap_principal, floor, pull_sup, sup_comm p.ker, principal_sup, principal_sup, gap_sup, gap_self, gap_trans _ _ ((p.u none).comap A'), k.ker,
      ← Endo.comap_principal, principal_sup, ← Family.bot, gap_comap_le (k.fine.plain k.left).tame k.isDef.tame k.has.1, gap_comm, k.base]
    linarith

theorem step (m : y.endo.map Z ≤ Z') : Matches (g + t) (p.u none) (p.ker ⊔ y.endo.push ⊤) (y.endo.map Z ⊔ A') Z' (4 * τ) := by
  obtain ⟨a, b, c, e⟩ := h.lower k y z l
  refine ⟨p.slow _, isLinear (formula_fibre h.has y z), h.fine.plain b, h.fine.plain k.right, ?_, ?_⟩
  · grw [gap_trans _ _ ((p.u none).comap ↓(floor 𝒟 p y)), e, gap_comap_le a.tame (h.fine.plain b).tame k.has.1, c]; linarith
  · have := (gap_sup _ _ (y.endo.map Z) _ _).trans (add_le_add k.onto gap_self.le)
    rw [sup_of_le_left m, sup_assoc, sup_comm A'] at this
    rw [Endo.map_principal]; linarith [(gap_nonneg ..).trans h.ker]

end Near

theorem push_solve {L : Leg ι} {q c} (fine : 𝒟.IsFine) (s : Query 𝒟 p L q c) (j) (y : W.Scalar t) : letI S n : System _ _ (W.M n) := ⟨s.a n, s.b n, s.small j n⟩
    (p.u none).push (Sub.solve S (fun _ => ⊤) (fun _ => (p.u none).pull (floor 𝒟 p y)) 0) ⊔ floor 𝒟 p y =
      Sub.solve S (fun _ => (p.u none).push ⊤ ⊔ (p.base ⊔ 𝒟.base)) (fun _ => floor 𝒟 p y) 0 ⊔ floor 𝒟 p y := funext fun n => by
  have sys := s.isSystem j
  let π := p.u none
  let S n : System _ _ (W.M n) := ⟨s.a n, s.b n, s.small j n⟩
  refine (congrArg (· ⊔ floor 𝒟 p y n) (System.map_solve (s := S n) (sys.zero.2 n) (s.commutes j n · · none))).trans
    (le_antisymm (sup_le_sup_right (System.solve_le_solve (fun _ => le_sup_left) le_rfl) _) (sup_le ?_ le_sup_right))
  refine (System.solve_sup_le (s := S n) (N := fun _ => π.push ⊤ n) (N' := fun _ => p.base n ⊔ 𝒟.base n) fun k i => le_sup_of_le_right ?_).trans (sup_le_sup_left le_sup_right _)
  rw [(Shifted.gc _).l_sup]; refine sup_le_sup ((Shifted.gc _).l_le ?_) ?_
  · simp only [Presented.base, Finset.sup_apply]
    refine Finset.sup_le fun t m => (Shifted.gc _).le_u (le_sup_of_le m ?_)
    rintro g _ ⟨_, ⟨v, -, rfl⟩, rfl⟩
    exact ⟨(s.small j n k i).app _ _ v, trivial, s.commutes j n k i (some t) (by abel) (by abel) (by abel) v⟩
  obtain z | ⟨e, v, op, same⟩ := sys.op k i
  · rintro g _ ⟨v, -, rfl⟩; exact Set.mem_of_eq_of_mem congr($(z n) _ g v) (zero_mem _)
  · intro g; refine le_of_eq_of_le ?_ (fine.keeps op n g)
    exact congrArg₂ (fun x (f : ∀ a b, (W.M n).obj a →ₗ[(W.Y n).Cᵐᵒᵖ] (W.M n).obj b) => ((𝒟.base n).1 (g - x)).map (f (g - x) g)) (same n).1.symm (same n).2.symm

theorem exists_query {L : Leg ι} {q c} {A Z : ℕ → ℕ → W.Part} (h : ∀ i ≤ 2, ∀ a ≤ q, Near 𝒟 p (g + grid q a 0 0 + L.up i) (A i a) (Z i a) τ) (j)
    (le : ∀ i a, (L.point W j).endo.map (A i a) ≤ A (i + 1) a) (s : Query 𝒟 p L q c) : letI N := L.small p.ker j; letI I := (L.point W j).endo.map (Z 0 0) ⊔ A 1 0
    IsLinear (g + L.up 1) (s.part N j) ∧ ∃ Y, 𝒟.Def (g + L.up 1 + p.e none) Y ∧ gap (g + L.up 1 + p.e none) ((p.u none).map ↓(s.part N j) ⊔ I) Y ≤ (8 * c + 12) * τ := by
  set y := L.point W j with hy; set π := p.u none
  have zero : grid q 0 0 0 = 0 := by simp [grid]
  have row a i : g + grid q a 0 0 + L.up (i + 1) = g + grid q a 0 0 + L.up i + Dir.fast.by L.f := by rw [L.up_add, L.up_one, ← add_assoc]
  have low i (l : i ≤ 1) a m := (h i (by omega) a m).lower (row a i ▸ h (i + 1) (by omega) a m) y rfl (le i a)
  have first := low 0 zero_le_one 0 q.zero_le; have start := h 0 zero_le_two 0 q.zero_le
  simp only [zero, L.up_zero, add_zero] at first start
  rw [show g + Dir.fast.by L.f = g + L.up 1 by rw [L.up_one]] at first
  have pos := Point.Pos.add start.has.1 (L.up 1); have fine := start.fine; have sys := s.isSystem j
  let S n : System _ _ (W.M n) := ⟨s.a n, s.b n, s.small j n⟩
  have eqs i := low 1 le_rfl _ (s.right i).is_le; have vars i := h 1 one_le_two _ (s.left i).is_le
  have r₁ (t : Point) : g + t + L.up 1 + p.e none = g + L.up 1 + p.e none + t := by abel
  have r₂ (t f : Point) : g + t + L.up 1 + f + p.e none = g + L.up 1 + p.e none + (t + f) := by abel
  have r₃ (t f : Point) : g + t + L.up 1 + f = g + L.up 1 + (t + f) := by abel
  have form : W.plain.Formula (g + L.up 1) (p.ker ⊔ y.endo.push ⊤) := by rw [L.up_one]; exact formula_fibre start.has y rfl
  have plain : W.plain.IsSystem S _ _ 0 := ⟨sys.left, sys.right, sys.zero, fun j i => (sys.op j i).imp_right fun ⟨e, v, _, k⟩ => ⟨e, v, trivial, k⟩⟩
  rw [Leg.small, L.fibre_single, ← hy]
  have lin : IsLinear (g + L.up 1) (s.part (p.ker ⊔ y.endo.push ⊤) j) :=
    isLinear (Eq.subst (sup_bot_eq _) (Family.Formula.solve (N := ⊤) plain (fun _ => .top (pos.add _)) fun _ => form.add _))
  have a := gap_solve sys pos (I := fun _ => ↓⊤) (I' := fun _ => ↓⊤) (J := fun _ => ↓(p.ker ⊔ y.endo.push ⊤)) (J' := fun _ => ↓(π.pull (floor 𝒟 p y))) (r := 2 * τ)
    (fun _ => ⟨(plain_top (pos.add _)).tame, (plain_top (pos.add _)).tame, by linarith [(gap_nonneg ..).trans start.ker, gap_self (g := g + L.up 1 + grid q (s.left ‹_›) 0 0) (I := ↓(⊤ : W.Sub))]⟩)
    fun i => ⟨(form.add _).isDef.tame, by rw [← r₃, ← π.comap_principal]; exact ⟨(plain_comap (eqs i).1 ((Point.Pos.add (h 1 one_le_two _ (s.right i).is_le).has.1 _)) π (p.slow _)).tame, (eqs i).2.2.2⟩⟩
  have b := gap_solve sys (pos.add (p.e none)) (I := fun _ => ↓(π.push ⊤ ⊔ (p.base ⊔ 𝒟.base))) (J := fun _ => ↓(floor 𝒟 p y)) (I' := (Z 1 <| s.left ·))
    (J' := fun i => y.endo.map (Z 1 (s.right i)) ⊔ A 2 (s.right i)) (r := 2 * τ) (fun i => by rw [← r₁]; exact ⟨(vars i).definable_and_gap_push_top_le.1.tame, (fine.plain (vars i).right).tame, (vars i).definable_and_gap_push_top_le.2⟩)
    fun i => by rw [← r₂]; exact ⟨(eqs i).1.tame, (fine.plain (eqs i).2.1).tame, (eqs i).2.2.1⟩
  have mid := Family.Def.solve (g := g + L.up 1) (I := fun _ => ↓⊤) (J := fun _ => ↓(π.pull (floor 𝒟 p y))) plain (fun _ => plain_top (pos.add _)) fun _ =>
    (π.comap_principal _ ▸ plain_comap first.1 pos π (p.slow _)).add _
  rw [solve_principal, solve_principal] at a; rw [solve_principal] at b mid; rw [sup_of_le_left (down_mono bot_le)] at mid
  replace a := (gap_map_le lin.part mid.tame pos π).trans a
  have eq : π.push (Sub.solve S (fun _ => ⊤) (fun _ => π.pull (floor 𝒟 p y)) 0) ⊔ floor 𝒟 p y =
      Sub.solve S (fun _ => π.push ⊤ ⊔ (p.base ⊔ 𝒟.base)) (fun _ => floor 𝒟 p y) 0 ⊔ floor 𝒟 p y := push_solve fine s j y
  refine ⟨lin, _, (Family.Def.solve sys (fun i => r₁ _ ▸ (vars i).right) fun i => r₂ .. ▸ (eqs i).2.1).sup first.2.1, ?_⟩
  have x := (gap_sup _ _ _ _ _).trans (add_le_add a ((gap_comm ..).trans_le first.2.2.1))
  have z := (gap_sup _ _ _ _ _).trans (add_le_add b first.2.2.1)
  rw [π.map_principal (Sub.solve S (fun _ => ⊤) (fun _ => π.pull _) 0), ← principal_sup, eq, principal_sup] at x
  rw [sup_assoc _ 𝒟.bot, sup_of_le_right (first.2.1.bot_le fine)]
  exact ((gap_trans ..).trans (add_le_add x z)).trans_eq (by simp; ring)

end FormsAsCovers.Summit.Products.Steps
