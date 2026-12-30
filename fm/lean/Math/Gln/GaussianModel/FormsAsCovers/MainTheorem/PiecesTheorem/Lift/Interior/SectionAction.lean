import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.QuotientKernelBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Splitting.PolytopeRows

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Interior
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Filter Finset Model Model.Over
open Grand.Limit (Divisors)
open Products (GradedSubmodules Shifted)
open Products.Rough (ex dm HasLengths ex_eq dim_map_eq_sub_dim_inf_ker dim_submodule_mono convex_of convex_add convex_smul convex_nsmul)
open Transport (IsAmple)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a b c e o : Deg H} {s t : Y.Ring}

local notation "𝐡" => Tests.Space.polar H
local notation "Cvx" => Grand.Limit.IsConvex

theorem mul_mul (m : s ∈ Y.all.sec ↑(b - a)) (n : t ∈ Y.all.sec ↑(c - b)) (v) : mul M b c t (mul M a b s v) = mul M a c (t * s) v := congr($(FormsAsCovers.Tests.Filtration.act_of M m n) v)

theorem mul_self (v) : mul M a a 1 v = v := by rw [mul, sub_self, Y.all.of_one, M.act_one]; rfl

def Takes (t : Y.Ring) (v : M.obj b) (w : M.obj c) : Prop := ∀ e, ∀ x ∈ Y.all.sec ↑(e - c), x * t ∈ Y.all.sec ↑(e - b) → mul M c e x w = mul M b e (x * t) v

theorem Takes.add {v v' : M.obj b} {w w' : M.obj c} (h : Takes t v w) (k : Takes t v' w') : Takes t (v + v') (w + w') := fun e x m n => by rw [map_add, map_add, h e x m n, k e x m n]

theorem Takes.map {v : M.obj b} {w : M.obj c} (h : Takes t v w) (u : Shifted M e) {b' c'} (p : b + e = b') (q : c + e = c') : Takes t (u.app b b' v) (u.app c c' w) := by
  subst p q; intro f
  obtain ⟨f, rfl⟩ := add_right_surjective e f
  simp only [mul, add_sub_add_right_eq_sub]
  exact fun x m n => (u.comm rfl rfl _ w).symm.trans ((congrArg _ (h f x m n)).trans (u.comm rfl rfl _ v))

def Keeps (t : Y.Ring) (N : GradedSubmodules M) (b c : Deg H) : Prop := ∀ v ∈ N.1 b, ∀ w, Takes t v w → w ∈ N.1 c

theorem Keeps.comap {N} (h : Keeps t N (b + e) (c + e)) (u : Shifted M e) : Keeps t (u.comap N) b c := fun _ m _ k => h _ m _ (k.map u rfl rfl)

theorem Keeps.inf {N : ι → GradedSubmodules M} (h : ∀ i, Keeps t (N i) b c) (s : Finset ι) : Keeps t (s.inf N) b c :=
  inf_induction (p := (Keeps t · b c)) (fun _ _ _ _ => trivial) (fun _ p _ q v m w k => ⟨p v m.1 w k, q v m.2 w k⟩) fun i _ => h i

variable (M) in
structure Passes (t : Y.Ring) (b c : Deg H) : Prop where
  left {a : Deg H} {s : Y.Ring} : s ∈ Y.all.sec ↑(b - a) → t * s ∈ Y.all.sec ↑(c - a) → reach M a c (t * s) ≤ reach M a b s
  right {e : Deg H} {x : Y.Ring} : x ∈ Y.all.sec ↑(e - c) → x * t ∈ Y.all.sec ↑(e - b) → reach M b e (x * t) ≤ reach M c e x

theorem takes_mul (m : s ∈ Y.all.sec ↑(b - a)) (n : t * s ∈ Y.all.sec ↑(c - a)) (v) : Takes t (mul M a b s v) (mul M a c (t * s) v) := fun _ _ p q => by
  rw [mul_mul n p, mul_mul m q, mul_assoc]

section
variable (reg : IsRegular M) (broad : Y.IsBroad ↑(c - b) t)
include reg broad

theorem Takes.unique (cv : Cvx c.1) {v : M.obj b} {w w' : M.obj c} (h : Takes t v w) (k : Takes t v w') : w = w' := by
  obtain ⟨n, far⟩ := (Tests.Space.eventually_convex (c - b)).exists
  refine sub_eq_zero.1 (eq_zero_of_nilpotent (reg.ray cv) fun i => ⟨n, fun g => ?_⟩)
  obtain rfl | ne := eq_or_ne (n • 𝐡 + c) g; swap
  · rw [M.act_of_ne (SetLike.pow_mem_graded n ((Y.all.axes H).mem i)) ne]; rfl
  obtain ⟨x, m, e⟩ := Model.exists_part c (n • 𝐡 + c) ((Y.all.axes H).x i ^ n)
  have mem := broad.mem (D := ↑(n • 𝐡 + c - b)) (convex_of far) (congrArg Subtype.val (sub_add_sub_cancel (n • 𝐡 + c) c b)).le m
  rw [e, map_sub, sub_eq_zero]; exact (h _ x m mem).trans (k _ x m mem).symm

theorem exists_takes (am : IsAmple (Y.all.rich H) a) (p : Cvx (b - a).1) (q : Cvx (c - a).1) (v : M.obj b) : ∃ w : M.obj c, Takes t v w := by
  obtain ⟨δ, pos, above⟩ := am
  obtain ⟨n, far⟩ := (Tests.Space.eventually_convex (-(d • (b - a)))).exists
  obtain ⟨k, big⟩ := exists_nat_gt (n / δ)
  have k0 : (0 : ℝ) < k := big.trans_le' (by positivity)
  obtain ⟨f, cv, eq⟩ : ∃ f : Deg H, Cvx f.1 ∧ a + k • f = b := ⟨_, convex_smul p (inv_pos.2 k0).le, by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ k0.ne', add_sub_cancel]⟩
  have low : Cvx (a - d • f).1 := convex_add (a := a - δ • 𝐡) above (convex_smul (convex_add far (convex_smul (a := 𝐡) H.2 (sub_pos.2 ((div_lt_iff₀ pos).1 big)).le) rfl)
    (inv_pos.2 k0).le) (by rw [← eq]; match_scalars <;> field_simp <;> ring)
  obtain ⟨z, div⟩ := Products.Lat.exists_divides (Y := Y) cv
  have key (j : ℕ) : ∀ e, a + j • f = e → j ≤ k → ∀ s ∈ Y.all.sec ↑(b - e), ∀ v, ∃ w : M.obj c, Takes t (mul M e b s v) w := by
    induction j with
    | zero =>
      rintro e h - s m v
      obtain rfl : a = e := by simpa using h
      exact ⟨_, takes_mul m (one_mul (t * s) ▸ (broad.mul (.of_mem p m)).mem q (by simp) (Y.all.one le_rfl)) v⟩
    | succ j ih =>
      rintro _ rfl l s m v
      refine Submodule.iSup_induction _ (motive := fun v => ∃ w : M.obj c, Takes t (mul M _ b s v) w) ((Products.Lat.Divides.spans (δ := d • f) (a := a + j • f) (b := a + (j + 1) • f) div reg
        (convex_add low (convex_nsmul cv j)) cv (by module)).ge (Submodule.mem_top (x := v))) ?_ ⟨0, by simp [Takes]⟩ fun _ _ ⟨_, x⟩ ⟨_, y⟩ => ⟨_, by rw [map_add]; exact x.add y⟩
      rintro i _ ⟨u, rfl⟩
      have step : a + (j + 1) • f - (a + j • f) = f := by module
      have e := mul_mul (M := M) (step.symm ▸ div.mem i) m u
      rw [Over.mul.eq_def M (a + j • f) (a + _), step] at e
      exact e ▸ ih _ rfl (by omega) _ (Y.sec_le (congrArg Subtype.val (show b - (a + (j + 1) • f) + f = b - (a + j • f) by module)).le (Y.all.mul m (div.mem i))) u
  simpa only [mul_self] using key k b eq le_rfl 1 (Y.all.one (by simp)) v

theorem keeps_images {e : ι → Deg H} (u : ∀ i, Shifted M (e i)) (am : ∀ i, IsAmple (Y.all.rich H) (a - e i)) (p : Cvx (b - a).1) (q : Cvx (c - a).1) (cv : Cvx c.1) (s : Finset ι) :
    Keeps t (s.sup fun i => (u i).map ⊤) b c := fun v m w h => by
  obtain ⟨w', n, k⟩ := sup_induction (s := s) (f := fun i => (u i).map ⊤) (p := fun N : GradedSubmodules M => ∀ v ∈ N.1 b, ∃ w ∈ N.1 c, Takes t v w)
    (by rintro _ rfl; exact ⟨0, rfl, by simp [Takes]⟩) (fun _ p _ q v m => by
      obtain ⟨x, i, y, j, rfl⟩ := Submodule.mem_sup.1 m
      obtain ⟨⟨_, i, x⟩, _, j, y⟩ := And.intro (p x i) (q y j)
      exact ⟨_, Submodule.add_mem_sup i j, x.add y⟩) (by
      rintro i - _ ⟨v, -, rfl⟩
      obtain ⟨w, k⟩ := exists_takes (c := c - e i) reg (t := t) (by simpa using broad) (am i) (convex_of p) (convex_of q) v
      exact ⟨_, ⟨w, trivial, rfl⟩, k.map _ (sub_add_cancel ..) (sub_add_cancel ..)⟩) v m
  rwa [h.unique reg broad cv k]

theorem Keeps.passes [HasLengths M] {N : GradedSubmodules M} (h : Keeps t N b c) (am : IsAmple (Y.all.rich H) a) (p : Cvx (b - a).1) (q : Cvx (c - a).1) : Passes (Y := Y) (GradedSubmodules.quot N) t b c := by
  refine ⟨fun {a s} m n => ?_, fun m n => dim_submodule_mono ?_⟩
  · change dm (LinearMap.range _) ≤ dm (LinearMap.range _)
    rw [Products.Rough.dim_range_eq_sub_dim_ker, Products.Rough.dim_range_eq_sub_dim_ker]
    refine sub_le_sub_left (dim_submodule_mono ?_) _
    rintro ⟨v⟩ e; exact (Submodule.Quotient.mk_eq_zero _).2 (h _ ((Submodule.Quotient.mk_eq_zero _).1 e) _ (takes_mul m n v))
  rintro _ ⟨⟨v⟩, rfl⟩
  obtain ⟨w, k⟩ := exists_takes reg broad am p q v
  exact ⟨Submodule.Quotient.mk w, congrArg Submodule.Quotient.mk (k _ _ m n)⟩

end

theorem Passes.multiple {Q w} (h : Passes M t b c) (m : IsMultiple w M Q) (pos : 0 ≤ w) : Passes Q t b c :=
  ⟨fun p q => by grw [m.reach, m.reach, h.left p q], fun p q => by grw [m.reach, m.reach, h.right p q]⟩

open Products.Lat Products.Generic in
theorem passes_relations {F : Products.Lat.Frame ι X H} {W : Stage F} (r : Presented W) (x y n) {t} (am : ∀ e ∈ Ends.shifts r x y n, IsAmple ((W.Y n).all.rich H) (o + e))
    (p : Cvx (b - o).1) (q : Cvx (c - o).1) (broad : (W.Y n).IsBroad ↑(c - b) t) : Passes (Y := W.Y n) (GradedSubmodules.quot (relations r x y n)) t b c := by
  have step (x : F.Axis) (θ) {N : W.Sub} {b c} (h : Keeps t (N n) (b + F.deg (x.i.by θ) n) (c + F.deg (x.i.by θ) n)) : Keeps t (divide x θ N n) b c := by
    simpa only [divide, Finset.inf_apply] using! Keeps.inf (fun j => h.comap ((W.vertex x θ j).endo.u n)) .univ
  refine Keeps.passes (W.isTame.regular n) broad (step F.second y (step F.first x (N := r.ker) (Keeps.comap (N := r.base n) ?_ ((r.u none).u n)))) (by simpa using am 0 (.inl rfl)) p q
  rw [Presented.base, Finset.sup_apply]
  exact keeps_images (W.isTame.regular n) (by simpa using broad) (fun i => (r.u (some i)).u n) (a := o + (F.deg (Dir.two.by y) n + (F.deg (Dir.one.by x) n + (r.u none).shift n)))
    (fun i => by rw [add_sub_assoc]; exact am _ (.inr (.inr ⟨i, rfl⟩)))
    (Products.Rough.convex_of p (by dsimp only [Frame.first, Frame.second]; module)) (Products.Rough.convex_of q (by dsimp only [Frame.first, Frame.second]; module))
    (convex_add q (am _ (.inr (.inl rfl))).cv (by dsimp only [Frame.first, Frame.second]; module)) _

end FormsAsCovers.Summit.Prime.Interior
