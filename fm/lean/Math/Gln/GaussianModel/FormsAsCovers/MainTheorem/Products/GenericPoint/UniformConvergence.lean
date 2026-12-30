import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.CoverFibres

noncomputable section

namespace FormsAsCovers.Summit.Products.Generic

open GaussianFoundations.Laurent QuaternionForms Grand.Limit RamanujanBound Filter Topology Products.Lat Products.Lat.Stage Finset Steps

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Lat.Frame ι X H} {W : Lat.Stage F} {g e : Lat.Point} {m r η : ℝ}
  {u v : ι → ℕ → ℝ} {a : ι → Deg H}

variable (W) in
def Falls (m : ℝ) (u : ι → ℕ → ℝ) : Prop := ∀ η > 0, ∀ᶠ j in atTop, ∀ᶠ n in F.𝒰, ∀ᶠ i in atTop, u n i / m ^ i ≤ u n j / m ^ j + η * W.unit n

namespace Falls

theorem congr (h : Falls W m u) (e : ∀ n i, v n i = u n i) : Falls W m v := funext₂ e ▸ h

theorem of_le (p : 0 < m) (h : ∀ᶠ n in F.𝒰, ∀ i, u n (i + 1) ≤ m * u n i) : Falls W m u := fun η q => .of_forall fun j => h.mono fun n h =>
  (eventually_ge_atTop j).mono fun _ l => le_add_of_le_of_nonneg (antitone_nat_of_succ_le (f := fun i => u n i / m ^ i)
    (fun i => by grw [h, pow_succ', mul_div_mul_left _ _ p.ne']) l) (mul_pos q (W.pos n)).le

theorem zero : Falls W m fun _ _ => 0 := fun _ q => .of_forall fun _ => .of_forall fun n => .of_forall fun _ => by simpa using (mul_pos q (W.pos n)).le

theorem add (h : Falls W m u) (k : Falls W m v) : Falls W m fun n i => u n i + v n i := fun η p => by
  filter_upwards [h _ (half_pos p), k _ (half_pos p)] with j h k
  filter_upwards [h, k] with n h k
  filter_upwards [h, k] with i h k
  rw [add_div, add_div]; linarith

theorem sum {κ : Type} (s : Finset κ) {u : κ → ι → ℕ → ℝ} (h : ∀ k, Falls W m (u k)) : Falls W m fun n i => ∑ k ∈ s, u k n i := by
  induction s using Finset.cons_induction with
  | empty => exact zero
  | cons k s _ ih => exact ((h k).add ih).congr fun _ _ => sum_cons _

theorem le (h : Falls W m u) (p : 0 < m) {s : ℕ → ℝ} (lim : ∀ i, Scales W (u · i) (s i)) (l : ∃ᶠ i in atTop, s i ≤ m ^ i * r) (q : r < η) :
    ∀ᶠ n in F.𝒰, ∀ᶠ i in atTop, u n i ≤ η * (m ^ i * W.unit n) := by
  obtain ⟨t, a, b⟩ := exists_between q
  obtain ⟨j, l, h⟩ := (l.and_eventually (h _ (sub_pos.2 b))).exists
  filter_upwards [h, Tendsto.eventually_le_const (l.trans_lt (mul_lt_mul_of_pos_left a (pow_pos p j))) (lim j)] with n h k
  filter_upwards [h] with i h
  rw [div_le_iff₀ (W.pos n), mul_assoc, ← div_le_iff₀' (pow_pos p j)] at k
  rw [mul_left_comm, ← div_le_iff₀' (pow_pos p i)]; linarith

end Falls

theorem excess_top_le_card_mul_of_map {K V U κ : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [Module.Finite Kᵐᵒᵖ V] [AddCommGroup U] [Module Kᵐᵒᵖ U] [Module.Finite Kᵐᵒᵖ U] [Fintype κ]
    {f : κ → V →ₗ[Kᵐᵒᵖ] U} (onto : ⊤ ≤ ⨆ k, Submodule.map (f k) ⊤) {A B} (h : ∀ k, Submodule.map (f k) A ≤ B) : xs ⊤ B ≤ Fintype.card κ * xs ⊤ A := by
  grw [relLength_mono₂ onto le_rfl, relLength_iSup_le_sum, sum_le_card_nsmul _ _ (xs ⊤ A) fun k _ => (relLength_mono₂ le_rfl (h k)).trans (relLength_map_le₂ ..)]; simp

variable (W) in
structure Ruler (κ : Type) [Fintype κ] where
  e : ℕ → Lat.Point
  succ (i : ℕ) : e i + e i = e (i + 1)
  z (i : ℕ) : κ → W.Scalar (e i)
  onto {n : ι} {a : Deg H} (i : ℕ) : IsConvex a.1 → ((⨆ k, (z i k).endo.push ⊤) n).1 (a + F.deg (e (i + 1)) n) = ⊤
  dim {a : ι → Deg H} : F.Below a → Falls W (Fintype.card κ) fun n i => -Model.dim (W.M n) (a n + F.deg (e i) n)

namespace Ruler

variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β] (R : Ruler W κ) {N A : ℕ → W.Sub}

abbrev row (a : ι → Deg H) (n : ι) (i : ℕ) : Deg H := a n + F.deg (R.e i) n

theorem row_succ (a n i) : R.row a n i + F.deg (R.e i) n = R.row a n (i + 1) := by rw [add_assoc, ← F.deg_add, R.succ]

def Keeps (N : ℕ → W.Sub) : Prop := ∀ i k, (R.z i k).endo.push (N i) ≤ N (i + 1)

def move (a : ι → Deg H) (b : ι → α → Deg H) (n i k) := LinearMap.piMap fun l => ((R.z i k).endo.u n).app (R.row a n i + b n l) (R.row a n (i + 1) + b n l)

variable {R}

namespace Keeps

theorem const (N : W.Sub) : R.Keeps fun _ => N := fun i k => (R.z i k).push_le N

theorem sup (h : R.Keeps N) (k : R.Keeps A) : R.Keeps fun i => N i ⊔ A i := fun i j => (R.z i j).endo.gc_push.l_sup.trans_le (sup_le_sup (h i j) (k i j))

theorem inf (h : R.Keeps N) (k : R.Keeps A) : R.Keeps fun i => N i ⊓ A i := fun i j => ((R.z i j).endo.gc_push.monotone_l.map_inf_le _ _).trans (inf_le_inf (h i j) (k i j))

theorem push (h : R.Keeps N) (u : W.Endo e) : R.Keeps (u.push <| N ·) := fun i j => (Scalar.push_comm ..).ge.trans (u.gc_push.monotone_l (h i j))

theorem pull (h : R.Keeps N) (u : W.Endo e) : R.Keeps (u.pull <| N ·) := fun i j =>
  u.gc_push.le_u ((Scalar.push_comm ..).trans_le (((R.z i j).endo.gc_push.monotone_l (u.gc_push.l_u_le _)).trans (h i j)))

omit [Fintype α] in
theorem pi (h : R.Keeps N) {b : ι → α → Deg H} {n i k v l} (m : v l ∈ (N i n).1 _) : R.move a b n i k v l ∈ (N (i + 1) n).1 _ :=
  h i k n _ (((R.z i k).endo.u n).app_mem ((add_right_comm ..).trans (congrArg (· + _) (R.row_succ a n i))) m)

end Keeps

variable [Nonempty κ]

theorem Keeps.colength (h : R.Keeps N) (b : F.Below a) : Falls W (Fintype.card κ) fun n i => xs ⊤ ((N i n).1 (R.row a n i)) :=
  .of_le (by positivity) <| b.choose_spec.mono fun n c i => excess_top_le_card_mul_of_map (f := fun k => ((R.z i k).endo.u n).app (R.row a n i) _)
    (by rw [← R.onto i c.1, Sub.iSup_apply]; exact iSup_mono fun k => ((R.z i k).push_apply _ (R.row_succ a n i)).le)
    fun k => ((R.z i k).push_apply _ (R.row_succ a n i)).ge.trans (h i k n _)

theorem Keeps.length (h : R.Keeps N) (b : F.Below a) : Falls W (Fintype.card κ) fun n i => -xs ((N i n).1 (R.row a n i)) ⊥ :=
  ((h.colength b).add (R.dim b)).congr fun n i => by rw [relLength_of_le₂ le_top, dim_eq]; ring

theorem length {b : ι → α → Deg H} (below : ∀ l, F.Below fun n => a n + b n l) (V : ∀ n i, Submodule (W.Y n).Cᵐᵒᵖ (∀ l, (W.M n).obj (R.row a n i + b n l)))
    (h : ∀ n i k, ∀ v ∈ V n i, R.move a b n i k v ∈ V n (i + 1)) : Falls W (Fintype.card κ) fun n i => -xs (V n i) ⊥ := by
  classical
  have : Falls W (Fintype.card κ) fun n i => xs ⊤ (V n i) := .of_le (by positivity) <| (eventually_all.2 fun l => (below l).choose_spec).mono fun n c i =>
    excess_top_le_card_mul_of_map (f := R.move a b n i) (fun v _ => by
      have key l : ∃ w : κ → _, ∑ k, ((R.z i k).endo.u n).app (R.row a n i + b n l) _ (w k) = v l := by
        have := R.onto (n := n) i (c l).1
        rw [add_right_comm] at this; replace := this.ge (Submodule.mem_top (x := v l))
        rw [Sub.iSup_apply, Submodule.mem_iSup_iff_exists_finsupp] at this
        obtain ⟨c, m, e⟩ := this
        choose w _ eq using fun k => ((R.z i k).push_apply ⊤ ((add_right_comm ..).trans (congrArg (· + b n l) (R.row_succ a n i)))).le (m k)
        rw [Finsupp.sum_fintype _ _ fun _ => rfl] at e; exact ⟨w, (sum_congr rfl fun k _ => eq k).trans e⟩
      choose w e using key
      refine Set.mem_of_eq_of_mem (y := ∑ k, R.move a b n i k (w · k)) (funext fun l => ?_) (Submodule.sum_mem_iSup fun k => Submodule.mem_map_of_mem Submodule.mem_top)
      simp only [Finset.sum_apply, move, LinearMap.coe_piMap, Pi.map_apply, e]) fun k => Submodule.map_le_iff_le_comap.2 (h n i k)
  refine (this.add (.sum univ fun l => R.dim (below l))).congr fun n i => ?_
  rw [sum_congr rfl fun l _ => by rw [add_right_comm, dim_eq], sum_neg_distrib, ← relLength_pi₂, Submodule.pi_top, Submodule.pi_univ_bot, relLength_of_le₂ (le_top (a := V n i))]; ring

variable (R) in
structure Rational (g : Lat.Point) (N : ℕ → W.Sub) : Prop where
  pos : g.Pos
  keeps : R.Keeps N
  falls ⦃a : ι → Deg H⦄ : F.Near g a → Falls W (Fintype.card κ) fun n i => xs ((N i n).1 (R.row a n i)) ⊥

namespace Rational

theorem top (p : g.Pos) : R.Rational g fun _ => ⊤ := ⟨p, .const _, fun _ h => ((Keeps.const (R := R) ⊥).colength (h.near_below p)).congr (by simp)⟩

omit [Nonempty κ] in
theorem bot (p : g.Pos) : R.Rational g fun _ => ⊥ := ⟨p, .const _, fun _ _ => Falls.zero.congr fun _ _ => relLength_eq_zero_of_le (by simp)⟩

theorem sup (h : R.Rational g N) (k : R.Rational g A) : R.Rational g fun i => N i ⊔ A i := ⟨h.pos, h.keeps.sup k.keeps, fun a m =>
  (((h.falls m).add (k.falls m)).add ((h.keeps.inf k.keeps).length (m.near_below h.pos))).congr fun n i => by
    rw [Pi.sup_apply, GradedSubmodules.sup_apply, Pi.inf_apply, GradedSubmodules.inf_apply]; linarith [excess_eq_sup_bot_sub_bot ((N i n).1 (R.row a n i)) ((A i n).1 _), relLength_eq_sub_inf ((N i n).1 (R.row a n i)) ((A i n).1 _)]⟩

theorem inf (h : R.Rational g N) (k : R.Rational g A) : R.Rational g fun i => N i ⊓ A i := ⟨h.pos, h.keeps.inf k.keeps, fun a m =>
  (((h.falls m).add (k.falls m)).add ((h.keeps.sup k.keeps).length (m.near_below h.pos))).congr fun n i => by
    rw [Pi.sup_apply, GradedSubmodules.sup_apply, Pi.inf_apply, GradedSubmodules.inf_apply]; linarith [excess_eq_sup_bot_sub_bot ((N i n).1 (R.row a n i)) ((A i n).1 _), relLength_eq_sub_inf ((N i n).1 (R.row a n i)) ((A i n).1 _)]⟩

theorem push (h : R.Rational g N) (u : W.Endo e) : R.Rational (g + e) (u.push <| N ·) := ⟨h.pos.add e, h.keeps.push u, fun a m => by
  have k : F.Near g (a - u.shift) := (Frame.Tiny.add m u.near.neg).congr
  refine ((h.falls k).add ((h.keeps.inf (.const (u.pull ⊥))).length (k.near_below h.pos))).congr fun n i => ?_
  have deg : R.row (a - u.shift) n i + u.shift n = R.row a n i := by simp only [row, Pi.sub_apply]; abel
  rw [Endo.push, (u.u n).map_apply deg, relLength_map_left, relLength_eq_sub_inf, Pi.inf_apply, GradedSubmodules.inf_apply, Endo.pull, (u.u n).comap_apply deg]; simp [sub_eq_add_neg]⟩

theorem pull (h : R.Rational (g + e) N) (p : g.Pos) (u : W.Endo e) : R.Rational g (u.pull <| N ·) := ⟨p, h.keeps.pull u, fun a m => by
  have k := m.near_add u.near
  refine ((((top (R := R) p).falls m).add (h.falls k)).add (((Keeps.const (u.push ⊤)).sup h.keeps).length (k.near_below h.pos))).congr fun n i => ?_
  have deg : R.row a n i + u.shift n = R.row (a + u.shift) n i := add_right_comm ..
  have := relLength_map_left ((u.u n).app (R.row a n i) _) ⊤ ((N i n).1 (R.row (a + u.shift) n i))
  rw [excess_eq_sup_bot_sub_bot, relLength_of_le₂ le_top] at this
  rw [Pi.sup_apply, GradedSubmodules.sup_apply, Endo.push, (u.u n).map_apply deg, Endo.pull, (u.u n).comap_apply deg, Pi.top_apply, GradedSubmodules.top_apply]; linarith⟩

set_option maxHeartbeats 600000 in
theorem solve {s : ∀ n, System α β (W.M n)} {x : α → Lat.Point} {y : β → Lat.Point} {i₀} {N : α → ℕ → W.Sub} {A : β → ℕ → W.Sub}
    (left : ∀ l, F.Near (x l) (s · |>.a l)) (right : ∀ l, F.Near (y l) (s · |>.b l)) (zero : ∀ n, (s n).a i₀ = 0) (p : g.Pos)
    (h : ∀ l, R.Rational (g + x l) (N l)) (k : ∀ l, R.Rational (g + y l) (A l)) : R.Rational g fun i => Sub.solve s (N · i) (A · i) i₀ := by
  refine ⟨p, fun i j n => ((System.map_solve (s := s n) (zero n) fun _ _ => ?_).trans_le (System.solve_le_solve (fun l => (h l).keeps i j n) le_rfl)).trans'
    (((R.z i j).endo.u n).gc.monotone_l (System.solve_le_solve le_rfl fun l => ((R.z i j).endo.u n).gc.le_u ((k l).keeps i j n))), fun a m => ?_⟩
  · rintro a b a' b' rfl rfl rfl v; exact ((s n).u ..).comm rfl (by abel) _ v |>.symm
  let G n i : (∀ l, (W.M n).obj (R.row a n i + (s n).a l)) →ₗ[(W.Y n).Cᵐᵒᵖ] ∀ j, (W.M n).obj (R.row a n i + (s n).b j) := .pi fun j => ∑ l, ((s n).u j l).app _ _ ∘ₗ .proj l
  let π n i : (∀ l, (W.M n).obj (R.row a n i + (s n).a l)) →ₗ[(W.Y n).Cᵐᵒᵖ] _ := ((W.M n).act _ (R.row a n i) 1).hom ∘ₗ .proj i₀
  let U n i := Submodule.pi .univ fun l => (N l i n).1 (R.row a n i + (s n).a l)
  let V n i := Submodule.pi .univ fun l => (A l i n).1 (R.row a n i + (s n).b l)
  have comm n i j v : G n (i + 1) (R.move a (s · |>.a) n i j v) = R.move a (s · |>.b) n i j (G n i v) := funext fun l => by
    simp only [G, move, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.coe_piMap, Pi.map_apply, map_sum]
    exact sum_congr rfl fun t _ => ((s n).u l t).comm (by abel) (by abel) _ _
  have first := R.length (b := (s · |>.b)) (fun l => (m.near_add (right l)).near_below (p.add _)) (fun n i => (U n i).map (G n i) ⊔ V n i) fun n i j _ m => by
    obtain ⟨_, ⟨v, a, rfl⟩, w, b, rfl⟩ := Submodule.mem_sup.1 m
    rw [map_add]; exact Submodule.add_mem_sup ⟨_, fun l t => (h l).keeps.pi (b := (s · |>.a)) (l := l) (a l t), comm ..⟩ fun l t => (k l).keeps.pi (b := (s · |>.b)) (l := l) (b l t)
  have second := R.length (b := (s · |>.a)) (fun l => (m.near_add (left l)).near_below (p.add _)) (fun n i => U n i ⊓ (V n i).comap (G n i) ⊓ (π n i).ker) fun n i j v m =>
    ⟨⟨fun l t => (h l).keeps.pi (b := (s · |>.a)) (l := l) (m.1.1 l t), Submodule.mem_comap.2 (comm n i j v ▸ fun l t => (k l).keeps.pi (b := (s · |>.b)) (l := l) (m.1.2 l t))⟩,
      (((R.z i j).endo.u n).comm ((add_right_comm ..).trans (congrArg (· + _) (R.row_succ a n i))) (R.row_succ a n i) 1 (v i₀)).symm.trans ((congrArg _ m.2).trans (map_zero _))⟩
  refine ((((Falls.sum univ fun l => (h l).falls (m.near_add (left l))).add (.sum univ fun l => (k l).falls (m.near_add (right l)))).add first).add second).congr fun n i => ?_
  have e {α : Type} [Fintype α] (N : α → ℕ → W.Sub) (b : ι → α → Deg H) :
      ∑ l, xs ((N l i n).1 (R.row (a + (b · l)) n i)) ⊥ = xs (.pi .univ fun l => (N l i n).1 (R.row a n i + b n l)) ⊥ := by
    rw [← Submodule.pi_univ_bot, relLength_pi₂]; exact sum_congr rfl fun l _ => congrArg (fun c => xs ((N l i n).1 c) ⊥) (add_right_comm ..)
  rw [e N (s · |>.a), e A (s · |>.b), show (Sub.solve s (N · i) (A · i) i₀ n).1 (R.row a n i) = (U n i ⊓ (V n i).comap (G n i)).map (π n i) by
    ext; exact exists_congr fun v => and_congr_left' (and_congr (by simp [U]) (by simp [V, G])), relLength_map_left, Submodule.comap_bot, relLength_eq_sub_inf]
  have := relLength_map_left (G n i) (U n i) (V n i)
  rw [excess_eq_sup_bot_sub_bot, relLength_eq_sub_inf (U n i)] at this; simp only [U, V] at this ⊢; linarith

end Rational

theorem rational {Z} (h : W.plain.Formula g Z) : R.Rational g fun _ => Z := by
  induction h with
  | top p => exact .top p
  | base p => exact .bot p
  | sup _ _ a b => exact a.sup b
  | inf _ _ a b => exact a.inf b
  | push _ _ _ a => exact (a.push _).sup (.bot (a.pos.add _))
  | pull _ _ p _ a => exact a.pull p _
  | solve sys _ _ a b => have p := add_zero (_ : Lat.Point) ▸ sys.zero.1 ▸ (a _).pos; exact (Rational.solve (sys.left · |>.2) (sys.right · |>.2) sys.zero.2 p a b).sup (.bot p)

end Ruler

end FormsAsCovers.Summit.Products.Generic
