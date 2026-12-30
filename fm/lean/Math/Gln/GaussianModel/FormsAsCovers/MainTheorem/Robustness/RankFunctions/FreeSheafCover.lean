import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.GeneratedSpace
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.AlmostRegularity

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Values

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Matrix
open Summit.Near (EvenSiteBaseChange)
open Weak (Degrees Rows ample)
open Products.Rough (ex dm Finite' ex_map ex_eq ex_of_le ex_mono dim_submodule_mono dim_map_eq_sub_dim_inf_ker ex_triangle ex_nonneg ex_map_le ex_comap_le)
open CategoryTheory Finset
open Summit.Model.Over (mem_step)
open Summit.Near (Clears Fits clearing eventually_clears eventually_unit clearing_neBot)
open Free (FreeAmbientModule)

variable {P K L : Type} [Divisors P] [OpField K] [OpField L] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y} {a b c e h : Deg H}

local notation "𝐡" => Tests.Space.polar H

open Weak.Ready in
theorem sends_eq {A : Weak.Ready (ample H) 𝕋} (big : X.IsBig H) {t : A.Seed} {U σ s x w w'} (u : IsConvex U) (cl : Clears H U σ) (p : ample H a) (q : ample H b)
    (m : s ∈ 𝕋.base.flat.all.sec ↑(b - a)) (has : t.Has U a x) (i : t.Sends σ a x w) (j : t.Sends σ b (𝕋.base.flat.fn s • x) w') : w' = (A.action big).act a b s *ᵥ w := by
  have zero a : t.Sends σ a 0 0 := ⟨_, _, 0, .zero, fun _ => zero_mem _, map_zero _, 0, fun _ => zero_mem _, Summit.Near.Shares.zero.dvd (by simp), funext fun _ => map_zero mk₃⟩
  have sec {D s} {a b : Deg H} (m : s ∈ 𝕋.base.flat.all.sec D) (l : a.1 + D ≤ b.1) : s ∈ 𝕋.base.flat.all.sec ↑(b - a) := 𝕋.base.flat.sec_le (le_sub_iff_add_le'.2 l) m
  have main {D s} (c : IsConvex D) (m : s ∈ 𝕋.base.flat.all.sec D) := 𝕋.induction (p := fun D s => ∀ ⦃a b : Deg H⦄ ⦃x w w'⦄, ample H a → ample H b → a.1 + D ≤ b.1 → t.Has U a x →
      t.Sends σ a x w → t.Sends σ b (𝕋.base.flat.fn s • x) w' → w' = (A.action big).act a b s *ᵥ w)
    (fun near m slow e a b x w w' p q l _ i j => by
      obtain ⟨S, k, h⟩ := A.exists_slow big (slow.nonempty_cleared big near).some p q slow near e l
      exact k.unique big (A.acts big p q (sec m l)) (sec m l) ▸ h.eq_mulVec big p q slow near l k.left i (e ▸ j))
    (fun _ m n unit one two a b x w w' p q l old i j => by
      obtain ⟨y, has, rfl⟩ := old.exists_smul n unit u
      obtain ⟨z, k⟩ : ∃ z, t.Sends σ a y z := has.elim (fun e => ⟨0, e ▸ zero a⟩) fun h => t.exists_sends big cl h.1 h.2
      rw [one p p (add_zero _).le has k i, two (w' := w') p q l has k (by rwa [_root_.map_mul, mul_smul]), mulVec_mulVec, Rows.mul _ p (sec n (add_zero _).le) (sec m l)]) c m
  obtain rfl | ⟨D, Q, near, l, m⟩ := m
  · simpa [Rows.act_zero] using main (Summit.Model.Near.zero (X := X)).convex (zero_mem _) q q (add_zero _).le (.inl rfl) (zero b) (w' := w') (by simpa using j)
  exact main near.convex ((Tests.Tower.mem_sec near).2 m) p q (le_sub_iff_add_le'.1 l) has i j

namespace Space
variable [big : Fact (X.IsBig H)] {A : Space H 𝕋} {g u v : Deg H} {r ω D : ℝ}

theorem grow_whole : grow (values 𝕋) (A.whole a) = Mx.img (A.rows.act a a 1) := by rw [rows_one le_rfl, grow_img]

set_option maxHeartbeats 800000 in
theorem coker_le [NeZero d] (gen : Generated A.R) {V} (k : A.rows.Keeps V) (c : IsConvex g.1) (low : ample H (a - (d * (d + 2)) • g)) (n : ℕ) (e : a + n • g = b) :
    ex (Mx.img (A.rows.act b b 1)) (V b) ≤ (d + 1) ^ n * ex (Mx.img (A.rows.act a a 1)) (V a) := by
  induction n generalizing a with
  | zero => obtain rfl : a = b := (by simpa using e); simp
  | succ n ih =>
  refine (ih (a := a + g) (sub_add_eq_add_sub a _ g ▸ (ample H).add low c) (by rw [← e]; module)).trans ?_
  rw [pow_succ, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have up j {b} (e : a - (d * (d + 2)) • g + j • g = b) : ample H b := e ▸ ample_ray low c j
  have p := up _ (sub_add_cancel ..)
  obtain ⟨y, v, my, mv, same, sum⟩ := A.exists_slow c
  obtain ⟨x, chart, -⟩ := Summit.Near.exists_chart_eq Y ⟨_, convex_nsmul c (d + 1)⟩
  have sec i : (v i).1 ∈ 𝕋.base.flat.all.sec ↑(a + g - a) := mem_step (Y := 𝕋.base.flat) (mv i) a
  refine ex_step (d := d) (R := A.rows) (U := V a) (V := V (a + g)) sec ?_ fun i _ m => k.mem (Weak.isConvex_of_ample p) (Weak.isConvex_of_ample ((ample H).add p c)) (sec i) m
  rw [← grow_whole]
  have old := gen (a := a - d • g) (b := a + g) (g := (d + 1) • g) (up (d * (d + 1)) (by module)) (Weak.isConvex_of_ample (up 0 (by module))) (by module) chart
  refine ((gc_grow (values 𝕋)).monotone_l old).trans ((gc_grow (values 𝕋)).l_iSup.trans_le (iSup_le fun j => ?_))
  obtain ⟨t, m, eq⟩ := sum _ (Y.mem_of_isChart chart j)
  replace m i : t i ∈ Y.wide.sec ↑(a - (a - d • g)) := by rw [sub_sub_cancel]; exact m i
  have my i : (y i).1 ∈ Y.wide.sec ↑(a + g - a) := by rw [add_sub_cancel_left]; exact my i
  rw [grow_img, ← A.wide_steady (x j) (by rw [show a + g - (a - d • g) = (d + 1) • g by module]; exact Y.mem_of_isChart chart j), ← eq, A.wide.sum fun i => Y.wide.mul_mem_sub (m i) (my i)]
  rintro _ ⟨w, rfl⟩
  rw [Mx.lin_apply, sum_mulVec]
  exact Submodule.sum_mem_iSup fun i => ⟨A.wide.act _ a (t i) *ᵥ w, by rw [Mx.lin_apply, same, mulVec_mulVec, A.wide.mul p (m i) (my i)]⟩

variable (A) in
structure Roof (pos : 0 < r) where
  row (a : Deg H) : Submodule 𝕋.base.flat.Cᵐᵒᵖ (FreeAmbientModule 𝕋.base pos × (Fin (A.n a) → 𝕋.base.flat.C))
  one {a : Deg H} {x w} : (x, w) ∈ row a → A.rows.act a a 1 *ᵥ w = w
  mem {a b : Deg H} {s x w} : ample H b → s ∈ 𝕋.base.flat.all.sec ↑(b - a) → (x, w) ∈ row a → (𝕋.base.flat.fn s • x, A.rows.act a b s *ᵥ w) ∈ row b

set_option maxHeartbeats 800000 in
theorem exists_nearly_surjective_free_cover (good : ample H h) (gen : Gen A.R h b ω D) (e : h + v = b) (cv : IsConvex v.1) (cu : IsConvex u.1) (fits : Fits u.1 v) (vol : 0 < X.vol u) (pos : 0 < r)
    (S : Finset (Deg H)) : ∃ ρ : A.Roof pos, (∀ c ∈ S, IsConvex (c - b).1 → Free.rows 𝕋.base pos ↑(c + (u - b)) ≤ bwd (ρ.row c) ⊤ ∧ fwd (ρ.row c) ⊥ = ⊥) ∧
      A.R.dim h * (1 - D / (r * X.vol u)) - ω ≤ dm (fwd (ρ.row b) (Free.rows 𝕋.base pos u)) := by
  classical
  let T := {c ∈ insert b S | IsConvex (c - b).1}
  have conv {c} (m : c ∈ T) : IsConvex (c + (u - b)).1 := by rw [show c + (u - b) = c - b + u by abel]; exact Divisors.add_mem (mem_filter.1 m).2 cu
  have am {c} (m : c ∈ T) : ample H c := add_sub_cancel b c ▸ (ample H).add (e ▸ (ample H).add good cv) (mem_filter.1 m).2
  have fit c : Fits (c + (u - b)).1 (c - h) := fits.imp fun _ => .imp_right fun l p => by have := l p; simp [← e] at this ⊢; linarith
  obtain ⟨σ, narrow, cl, unit, all⟩ := ((Weak.frequently_small big.out).and_eventually <|
    (eventually_clears H cu).and ((eventually_unit (Y := Y) H).and ((eventually_all_finset T).2 fun _ m => eventually_clears H (conv m)))).exists
  obtain ⟨t, W, rfl, rfl, large, cols⟩ := A.ready.exists_seed big.out good e (A.spans gen e) cl unit narrow fits vol pos
  let φ {c} := push (α := Fin (A.n c)) (MulSemiringAction.toRingHom 𝔖 𝕋.base.flat.C regroup⁻¹)
  have act a b s w : φ (A.rows.act a b s *ᵥ w) = (A.ready.action big.out).act a b s *ᵥ φ w := (push_mulVec ..).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => inv_smul_smul ..))
  have inj c : Function.Injective (@φ c) := MulAction.injective regroup⁻¹
  have onto c : Function.Surjective (@φ c) := MulAction.surjective regroup⁻¹
  have zero {c} (m : c ∈ T) : t.Sends σ c 0 0 := by simpa using (t.exists_sends big.out (all c m) (fit c) (zero_mem _)).choose_spec.smul 0
  let ρ : A.Roof t.pos := ⟨fun a =>
    { carrier := {p | A.rows.act a a 1 *ᵥ p.2 = p.2 ∧ ∀ c ∈ T, ∀ s ∈ 𝕋.base.flat.all.sec ↑(c - a), t.Sends σ c (𝕋.base.flat.fn s • p.1) (φ (A.rows.act a c s *ᵥ p.2))}
      zero_mem' := ⟨mulVec_zero _, fun _ m _ _ => by simpa using zero m⟩
      add_mem' p q := ⟨(mulVec_add ..).trans (congrArg₂ _ p.1 q.1), fun c m s n => by simpa [mulVec_add] using (p.2 c m s n).add (q.2 c m s n)⟩
      smul_mem' x y p := ⟨((Mx.lin (A.rows.act a a 1)).map_smul x y.2).trans (congrArg (x • ·) p.1), fun c m s n => (congrArg₂ (t.Sends σ c) ((Free.times t.pos _).map_smul x y.1)
        ((congrArg φ ((Mx.lin _).map_smul x y.2)).trans (φ.map_smulₛₗ ..))).mpr ((p.2 c m s n).smul x.unop)⟩ },
    And.left, fun g m p => ⟨by rw [mulVec_mulVec, Rows.one_mul _ m], fun c i s n => by
      simpa only [mulVec_mulVec, A.rows.mul g m n, _root_.map_mul, mul_smul] using p.2 c i _ (𝕋.base.flat.all.mul_mem_sub m n)⟩⟩
  have key {a x w} (m : a ∈ T) (i : x ∈ Free.rows _ t.pos ↑(a + (u - b))) (k : t.Sends σ a x (φ w)) : (x, w) ∈ ρ.row a := by
    refine ⟨inj a (by rw [act, A.ready.action_one big.out le_rfl]; exact k.proj), fun c n s mem => ?_⟩
    obtain ⟨w', l⟩ := t.exists_sends big.out (all c n) (fit c) (x := 𝕋.base.flat.fn s • x) (by convert Free.smul_mem_rows mem i using 2; push_cast; abel)
    rwa [act, ← sends_eq big.out (conv m) (all a m) (am m) (am n) mem (.inr ⟨fit a, i⟩) k l]
  refine ⟨ρ, fun c m k => ?_, ?_⟩
  · replace m : c ∈ T := mem_filter.2 ⟨mem_insert_of_mem m, k⟩
    refine ⟨fun x i => mem_relationPreimage_iff.2 (((onto c).exists.1 (t.exists_sends big.out (all c m) (fit c) i)).imp fun _ k => ⟨trivial, key m i k⟩), bot_unique fun w i => ?_⟩
    obtain ⟨_, rfl, one, k⟩ := mem_fwd.1 i
    have := sends_eq big.out cu cl (am m) (am m) (A.rows.one c) (.inl rfl) (zero m) (k c m 1 (A.rows.one c))
    exact inj c (by simpa [one] using this)
  rw [Rows.dim, ← Weak.Action.rk_map lifted]
  refine large.trans ((Weak.Action.rk_map regroupRingHom W).ge.trans (dim_submodule_mono (Mx.img_le.2 fun j => ?_)))
  obtain ⟨x, m, k⟩ := cols j
  exact mem_fwd.2 ⟨x, m, key (mem_filter.2 ⟨mem_insert_self .., by simpa using convex_nsmul cu 0⟩) (by rwa [add_sub_cancel]) ((congrArg _ (inv_smul_smul regroup (W · j))).mpr k)⟩

variable (A) (c : IsConvex e.1)

omit big in
theorem stable_one {s} (_ : s ∈ Y.all.sec ↑(b - a)) : (1 : Matrix (Fin (A.n b)) (Fin (A.n b)) 𝕋.base.C) * (A.R.act a b s * (1 : Matrix (Fin (A.n a)) (Fin (A.n a)) 𝕋.base.C)) = A.R.act a b s * (1 : Matrix (Fin (A.n a)) (Fin (A.n a)) 𝕋.base.C) :=
  Matrix.one_mul _

abbrev twistRows := part A.R (e := e) (Q := fun _ => 1) ((ample H).add · c) A.stable_one

omit big in
theorem twist_act (p : ample H a) (q : ample H b) (s) : (A.twistRows c).act a b s = A.R.act (a + e) (b + e) s := (part_act (Q := fun _ => 1) (up := ((ample H).add · c)) (st := A.stable_one) p q s).trans (Matrix.mul_one _)

omit big in
theorem odd_one {α : Type} [DecidableEq α] (i j : α) : Lies (.range TestsBoundedBy.odd) ((1 : Matrix α α K) i j) :=
  Matrix.map_one (n := α) (od : K →+* K) (map_zero _) (map_one _) ▸ lies_range_odd_oddEmbedding _

abbrev twist : Space H 𝕋 where
  n a := A.n (a + e)
  R := A.twistRows c
  smul γ m := part_smul (Q := fun _ => 1) (up := ((ample H).add · c)) (st := A.stable_one) (fun _ => odd_one) (A.smul γ (mem_shift m e))
  const _ _ := part_const (Q := fun _ => 1) (up := ((ample H).add · c)) (st := A.stable_one) (A.const ..)
  upper {a _} g p := ((A.upper ((ample H).add g c) p).and self_mem_nhdsWithin).mono fun θ ⟨k, z⟩ =>
    ⟨by rw [Rows.dim, Rows.dim, A.twist_act c g g, A.twist_act c ((ample H).up g z) ((ample H).up g z), add_right_comm a]; exact k.1, kernels_part (Q := fun _ => 1) (up := ((ample H).add · c)) (st := A.stable_one) k.2 g (Divisors.smul_mem (le_of_lt z) H.2)⟩
  lower {a _} g p := ((A.lower ((ample H).add g c) p).and (((ample H).down g).and self_mem_nhdsWithin)).mono fun θ ⟨k, l, z⟩ => by
    rw [show Summit.Model.Over.lower (a + e) θ = Summit.Model.Over.lower a θ + e from add_sub_right_comm ..] at k
    exact ⟨by rw [Rows.dim, Rows.dim, A.twist_act c g g, A.twist_act c l l]; exact k.1, kernels_part (Q := fun _ => 1) (up := ((ample H).add · c)) (st := A.stable_one) k.2 l (Divisors.smul_mem (le_of_lt z) H.2)⟩
  gen {a _} g p := ((A.gen ((ample H).add g c) p).and ((ample H).down g)).mono fun θ ⟨⟨D, k⟩, (l : ample H (a - θ • 𝐡))⟩ => ⟨D, by
    rw [add_sub_right_comm] at k
    simpa only [Gen, add_sub_add_right_eq_sub, Rows.dim, A.twist_act c l l, A.twist_act c l g] using! k⟩

omit big in
variable {A} in
theorem _root_.FormsAsCovers.Summit.Robustness.Values.Generated.twist (gen : Generated A.R) : Generated (A.twist c).R := fun a b g x p low eq chart => by
  by_cases q : ample H b; swap; rintro _ ⟨w, rfl⟩; simp [Rows.off _ _ (q ·.2)]
  simp only [A.twist_act c p q, A.twist_act c q q]
  exact gen ((ample H).add p c) (add_sub_right_comm a e _ ▸ Divisors.add_mem low c) (eq ▸ add_right_comm ..) chart

theorem rows_twist {s} (p : ample H a) (q : ample H b) (m : s ∈ 𝕋.base.flat.all.sec ↑(b - a)) : (A.twist c).rows.act a b s = A.rows.act (a + e) (b + e) s := by
  have one n : (Summit.Model.limitMatrix fun _ => (1 : Matrix (Fin n) _ 𝕋.base.C)) = 1 := Matrix.map_one (steady 𝕋) (map_zero _) (map_one _)
  have := action_map big.out (A.twist c).ready A.ready (ψ := (· + e)) (fun _ => rfl) ((ample H).add · c) (u := fun _ => 1) (fun _ => odd_one) p q
    (fun p q _ => by rw [Matrix.one_mul, Matrix.mul_one]; exact congrArg (Matrix.map · lifted) (A.twist_act c p q _)) m
  rw [one, one, Matrix.one_mul, Matrix.mul_one] at this
  exact congrArg (Matrix.map · regroupRingHom) this

theorem cl_twist {U V} (k : A.R.Keeps U) (k' : (A.twist c).R.Keeps V) (eq : ∀ b, ample H b → V b = U (b + e)) (g : ample H a) : (A.twist c).cl V a = A.cl U (a + e) := by
  refine congrArg (grow _) (Submodule.ext fun v => ?_)
  rw [mem_plus k' (Weak.isConvex_of_ample g), mem_plus k (Weak.isConvex_of_ample ((ample H).add g c)), whole, A.twist_act c g g]
  refine and_congr_right' (forall₂_congr fun θ z => ?_)
  rw [add_right_comm, forall_eq, forall_eq, A.twist_act c g ((ample H).up g z), eq _ ((ample H).up g z)]

end Space

end FormsAsCovers.Summit.Robustness.Values
