import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.NarrowApproximation
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Koszul.Pencil

noncomputable section

namespace SteinbergRankThree.Picard.Slices
open GaussianFoundations CategoryTheory Limits Pretriangulated Filter Topology Set Triangles

variable {ι S : Type} [Fintype ι] [DecidableEq ι] [CommRing S] {R : Pencils ι S} {D : ι → ℕ} {K β : ℝ} {M : ℝ → ℝ → ℝ}

@[elab_as_elim] theorem step_induction {p : (ι → ℕ) → Prop} (a : ι → ℕ) (zero : p 0) (step : ∀ a k, p a → p (a + Pi.single k 1)) : p a := by
  induction a using WellFoundedLT.induction with | _ a h
  obtain rfl | n := eq_or_ne a 0
  · exact zero
  obtain ⟨k, n⟩ := Function.ne_iff.1 n
  obtain ⟨b, rfl⟩ := exists_add_of_le (show Pi.single k 1 ≤ a from fun i => by simp only [Pi.single_apply, Pi.zero_apply] at n ⊢; grind)
  exact add_comm b _ ▸ step b k (h b (lt_add_of_pos_left _ (by simp)))

abbrev step (k : ι) : ι → ℤ := Pi.single k 1

variable (R D K M) in
structure Twists where
  T : Type
  [category : Category.{0} T]
  [preadditive : Preadditive T]
  [hasZero : HasZeroObject T]
  [hasShift : HasShift T ℤ]
  [additive : ∀ n : ℤ, (shiftFunctor T n).Additive]
  [pretriangulated : Pretriangulated T]
  [triangulated : IsTriangulated T]
  [action : AddAction (ι → ℤ) (Cls T)]
  σ : Angles (Cls T)
  cuts : σ.HasCuts
  τ : Twice σ K M
  t : ι → ℝ
  t_mem (k) : t k ∈ Icc 0 (1 / 90)
  t_sum : ∑ k, D k * t k ≤ 1 / 90
  turn {k s} : s = step k ∨ s = -step k → ∃ N, ∀ θ E, σ.above (θ + t k) (s +ᵥ E) ≤ N * σ.above θ E ∧ σ.below (θ - t k) (s +ᵥ E) ≤ N * σ.below θ E
  affine (k : ι) (E) : σ.Z (-step k +ᵥ E) = 2 * σ.Z E - σ.Z (step k +ᵥ E)
  X : (ι → ℕ) → T
  P : Picture τ.ρ X
  tail (a) : σ.tail (1 / 300) (cls (X a)) ≤ 0
  Z_eq {a b k} : a + Pi.single k 1 = b → b ≤ D + 1 → σ.Z (step k +ᵥ cls (X a)) = σ.Z (cls (X b))
  act (a b) : S → (X a ⟶ X b)
  act_one (a) : act a a 1 = 𝟙 _
  act_add {a d b s t} : a + d = b → b ≤ D + 1 → s ∈ R.sec d → t ∈ R.sec d → act a b (s + t) = act a b s + act a b t
  act_mul {a d b e c s t} : a + d = b → b + e = c → c ≤ D + 1 → s ∈ R.sec e → t ∈ R.sec d → act a c (s * t) = act a b t ≫ act b c s
  exact {a b k} : a + Pi.single k 1 = b → b ≤ D → ∃ c, cone (biprod.lift (act a b (R.x k 0)) (act a b (R.x k 1))) = cls (X c)
  prev {a b k B} (f : B ⟶ X b) : a + Pi.single k 1 = b → b ≤ D + 1 → ∃ (B' : T) (f' : B' ⟶ X a), (∀ c, ∃ g, g ≫ f = f' ≫ act a b (R.x k c)) ∧
    cls B' = -step k +ᵥ cls B ∧ cone f' = -step k +ᵥ cone f
  next {a b k B} (f : B ⟶ X a) : a + Pi.single k 1 = b → b ≤ D + 1 → ∃ (B' : T) (f' : B' ⟶ X b) (g : B ⊞ B ⟶ B'),
    g ≫ f' = biprod.desc (f ≫ act a b (R.x k 1)) (-f ≫ act a b (R.x k 0)) ∧ cone g = shift (-step k +ᵥ cls B) ∧
      cls B' = step k +ᵥ cls B ∧ cone f' = step k +ᵥ cone f

namespace Twists

attribute [instance] category preadditive hasZero hasShift additive pretriangulated triangulated action

variable (W : Twists R D K M) {B : W.T} {U V U₀ : W.P.L.Sub Unit} {C : ℕ → Cls W.T} {a b c : ι → ℕ} {k : ι}

abbrev graded : Graded R.sec D where
  L := W.P.L
  top := W.P.top
  bot _ := ⊥
  bot_le _ := bot_le
  act a b s := W.P.map a b (W.act a b s)
  act_top _ _ _ m := W.P.image_le_top _ le_rfl (Lin.Map.mem_image.2 ⟨_, m, rfl⟩)
  act_bot := by simp +contextual
  act_one _ m := by rw [W.act_one, W.P.map_id m]
  act_add e l s t _ := by rw [W.act_add e (l.trans le_self_add) s t, map_add]; rfl
  act_mul e f l s t _ := by rw [W.act_mul e f (l.trans le_self_add) s t, W.P.map_comp]; rfl

abbrev mul (a b : ι → ℕ) (k : ι) (i : Fin 2) : W.P.L.Map Unit Unit := W.P.map a b (W.act a b (R.x k i))

def gen (a b : ι → ℕ) (k : ι) (U : W.P.L.Sub Unit) : W.P.L.Sub Unit := (W.mul a b k 0).image U ⊔ (W.mul a b k 1).image U

def sat (a b : ι → ℕ) (k : ι) (U : W.P.L.Sub Unit) : W.P.L.Sub Unit := W.P.top a ⊓ ((W.mul a b k 0).preimage U ⊓ (W.mul a b k 1).preimage U)

theorem continuous_gen : Continuous (W.gen a b k) := by unfold gen; fun_prop

theorem continuous_sat : Continuous (W.sat a b k) := by unfold sat; fun_prop

theorem above_le (a) : W.σ.above (1 / 300) (cls (W.X a)) ≤ 0 := (le_add_of_nonneg_right (W.σ.below_nonneg ..)).trans (W.tail a)

theorem below_le (a) (l : 1 / 300 ≤ β := by norm_num) : W.σ.below (-β) (cls (W.X a)) ≤ 0 :=
  (W.σ.below_mono _ (neg_le_neg l)).trans ((le_add_of_nonneg_left (W.σ.above_nonneg ..)).trans (W.tail a))

theorem mul_comm {b' l} (e : a + Pi.single k 1 = b) (f : b + Pi.single l 1 = c) (e' : a + Pi.single l 1 = b') (h : c ≤ D + 1) (i j) :
    (W.mul b c l j).comp (W.mul a b k i) = (W.mul b' c k i).comp (W.mul a b' l j) := by
  change W.mul .. * W.mul .. = W.mul .. * W.mul ..
  rw [← W.P.map_comp, ← W.P.map_comp, ← W.act_mul e f h (R.x_mem ..) (R.x_mem ..),
    ← W.act_mul e' (by rw [← f, ← e, ← e', add_right_comm]) h (R.x_mem ..) (R.x_mem ..), _root_.mul_comm]

variable (e : a + Pi.single k 1 = b)

include e in
theorem sat_bot (l : b ≤ D) : W.sat a b k ⊥ = ⊥ := by
  have h := W.P.induction (U := W.sat a b k ⊥) inf_le_left (fun U _ => rk U ≤ rk ((W.mul a b k 0).image U) + rk ((W.mul a b k 1).image U))
    (isClosed_le (by fun_prop) (by fun_prop)) fun B f _ _ => by
      obtain ⟨c, h⟩ := W.exact e l
      set g := biprod.lift (W.act a b (R.x k 0)) (W.act a b (R.x k 1))
      have x := W.τ.inj g
      have y := W.τ.ρ.le_of_comp (f := f ≫ g) (g := biprod.map (f ≫ W.act a b (R.x k 0)) (f ≫ W.act a b (R.x k 1)))
        (biprod.lift (𝟙 _) (𝟙 _)) (by ext <;> simp [g])
      simp only [← W.P.im_comp, W.P.rk_im, h, Rank.rk_map] at x y ⊢
      have := W.P.unit_pos; have := W.τ.K_nonneg
      linear_combination W.P.unit * (x + y + W.τ.ρ.sylvester f g + K * W.below_le (β := 1 / 2) c)
  grw [(Lin.Map.image_le_iff (X := W.sat a b k ⊥)).2 (inf_le_right.trans inf_le_left),
    (Lin.Map.image_le_iff (X := W.sat a b k ⊥)).2 (inf_le_right.trans inf_le_right)] at h
  exact rk_eq_zero.1 (le_antisymm (by simpa using h) (rk_nonneg _))

include e in
theorem rk_sat_le (f : b + Pi.single k 1 = c) (l : b ≤ D) (h : c ≤ D + 1) (U) : rk (W.sat a b k U) + rk (W.gen b c k U) ≤ 2 * rk U := by
  let φ := (W.mul a b k 0).pair (W.mul a b k 1); let ψ := (W.mul b c k 1).copair (-W.mul b c k 0)
  have x : W.sat a b k U ⊓ φ.ker ≤ W.sat a b k ⊥ := fun x => by simp +contextual [sat, φ, funext_iff]
  have y : φ.image (W.sat a b k U) ≤ U.prod U ⊓ ψ.ker := Lin.Map.image_le_iff.2 fun x => by
    have := congr($(W.mul_comm e f e h 0 1) x)
    simp_all [sat, φ, ψ]
  have z : W.gen b c k U ≤ ψ.image (U.prod U) := sup_le
    (Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨Sum.elim 0 (-x), by simpa, by simp [ψ]; rw [← Pi.neg_def, map_neg, neg_neg]⟩))
    (Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨Sum.elim x 0, by simpa, by simp [ψ]⟩))
  have p := φ.rk_exact (W.sat a b k U); have q := ψ.rk_exact (U.prod U)
  rw [le_bot_iff.1 (x.trans (W.sat_bot e l).le), rk_bot] at p
  linarith [rk_mono y, rk_mono z, show rk (U.prod U) = rk U + rk U by simp]

include e in
theorem exists_next (l : b ≤ D + 1) (f : B ⟶ W.X a) : ∃ (B' : W.T) (f' : B' ⟶ W.X b), cls B' = step k +ᵥ cls B ∧ cone f' = step k +ᵥ cone f ∧
    dist (W.gen a b k (W.P.im a f)) (W.P.im b f') ≤ W.P.unit * (K * W.σ.above 1 (-step k +ᵥ cls B)) := by
  obtain ⟨B', f', g, comm, c, h, h'⟩ := W.next f e l
  refine ⟨B', f', h, h', ?_⟩
  obtain ⟨Q, p, _, m⟩ := distinguished_cocone_triangle g
  rw [show W.gen a b k (W.P.im a f) = W.P.im b (g ≫ f') by simp [comm, gen, W.P.im_desc, W.P.im_comp, sup_comm],
    dist_of_le (W.P.im_le g rfl), W.P.rk_im, W.P.rk_im]
  have x : W.τ.ρ.rk g + W.τ.ρ.rk p = W.τ.ρ.rk (𝟙 B') := W.τ.ρ.exact m
  have y : W.σ.above (-2) (cls Q) ≤ W.σ.above 1 (-step k +ᵥ cls B) := by
    rw [← show cone g = cls Q from cone_eq m, c, W.σ.above_shift]; exact W.σ.above_anti _ (by linarith [Real.pi_gt_three])
  have := W.P.unit_pos; have := W.τ.K_nonneg
  linear_combination W.P.unit * (W.τ.ρ.sylvester g f' - x + W.τ.ρ.le_target p + W.τ.rk_le Q + K * y)

theorem tendsto_loss {s Y Y'} (h : s = step k ∨ s = -step k) {B B' : ℕ → W.T} {f : ∀ n, B n ⟶ Y} {f' : ∀ n, B' n ⟶ Y'}
    (x : ∀ n, cls (B' n) = s +ᵥ cls (B n)) (y : ∀ n, cone (f' n) = s +ᵥ cone (f n)) (z : Tendsto (fun n => W.σ.loss β (f n)) atTop (𝓝 0)) :
    Tendsto (fun n => W.σ.loss (β + W.t k) (f' n)) atTop (𝓝 0) := by
  obtain ⟨N, h⟩ := W.turn h
  refine squeeze_zero (fun _ => W.σ.loss_nonneg ..) (fun n => ?_) (mul_zero N ▸ z.const_mul N)
  simp only [Angles.loss, x, y, neg_add', mul_add]; exact add_le_add (h ..).1 (h ..).2

variable {W}

section

variable (u : β + W.t k ≤ 1 / 3)
include e u

theorem rep_gen (l : b ≤ D + 1) (h : W.P.Rep a β U C) : W.P.Rep b (β + W.t k) (W.gen a b k U) (step k +ᵥ C ·) := by
  obtain ⟨B, f, c, t, z⟩ := h.out
  choose B' f' x y d using fun n => W.exists_next e l (f n)
  obtain ⟨N, turn⟩ := W.turn (k := k) (.inr rfl)
  have := W.P.unit_pos; have := W.τ.K_nonneg
  refine ⟨⟨add_nonneg h.mem.1 (W.t_mem k).1, u⟩, W.below_le _, B', f', by simp [x, c], ((W.continuous_gen.tendsto _).comp t).congr_dist
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (d n).trans ?_) (by simpa using ((z.const_mul |N|).const_mul K).const_mul W.P.unit)),
    W.tendsto_loss (.inl rfl) x y z⟩
  gcongr
  exact (W.σ.above_anti _ (by linarith)).trans <| (turn β _).1.trans <|
    mul_le_mul (le_abs_self _) (le_add_of_nonneg_right (W.σ.below_nonneg ..)) (W.σ.above_nonneg ..) (abs_nonneg _)

theorem rep_sat (l : b ≤ D) (h : W.P.Rep b β U C) : W.P.Rep a (β + W.t k) (W.sat a b k U) (-step k +ᵥ C ·) := by
  obtain ⟨B, f, c, t, z⟩ := h.out
  choose B' f' comm x y using fun n => W.prev (f n) e (l.trans le_self_add)
  replace z := W.tendsto_loss (.inr rfl) x y z
  replace t := ((W.continuous_sat (a := a) (b := b) (k := k)).tendsto _).comp t
  have l' : b + Pi.single k 1 ≤ D + 1 := add_le_add l fun i => by simp only [Pi.single_apply, Pi.one_apply]; grind
  have le (n) : W.P.im a (f' n) ≤ W.sat a b k (W.P.im b (f n)) := by
    simp only [sat, le_inf_iff, ← Lin.Map.image_le_iff, ← W.P.im_comp]
    exact ⟨W.P.im_le_top _, (comm n 0).elim W.P.im_le, (comm n 1).elim W.P.im_le⟩
  have r := (((continuous_rk.tendsto _).comp t).sub ((h.tendsto_rk.const_mul 2).sub (rep_gen rfl u l' h).tendsto_rk)).add
    ((z.const_mul (2 * K)).const_mul W.P.unit)
  refine ⟨⟨add_nonneg h.mem.1 (W.t_mem k).1, u⟩, W.below_le _, B', f', by simp [x, c],
    t.congr_dist (tendsto_order.2 ⟨fun _ p => .of_forall fun _ => p.trans_le dist_nonneg, fun ε p => ?_⟩), z⟩
  filter_upwards [r.eventually_lt_const (u := ε) (by linarith [W.rk_sat_le e rfl l l' U])] with n q
  have := (abs_le.1 (W.P.abs_rk_sub_le (W.below_le _) (u.trans (by norm_num)) (f' n)).1).1
  rw [x, c, W.affine] at this
  simp [dist_comm (W.sat ..), dist_of_le (le n)] at this q ⊢
  linarith

end

include e in
theorem sat_gen (u : β + W.t k + W.t k ≤ 1 / 3) (l : b ≤ D) (h : W.P.Rep a β U C) : W.sat a b k (W.gen a b k U) = U :=
  .symm <| eq_of_le_of_rk_le (by simp [sat, gen, h.le_top, ← Lin.Map.image_le_iff]) <| le_of_eq <| tendsto_nhds_unique
    (rep_sat e u l (rep_gen e (by linarith [(W.t_mem k).1]) (l.trans le_self_add) h)).tendsto_rk (by simpa using h.tendsto_rk)

include e in
theorem gen_sat (u : β + W.t k + W.t k ≤ 1 / 3) (l : b ≤ D) (h : W.P.Rep b β U C) : W.gen a b k (W.sat a b k U) = U :=
  eq_of_le_of_rk_le (by simp only [gen, sup_le_iff, Lin.Map.image_le_iff, ← le_inf_iff]; exact inf_le_right) <| ge_of_eq <| tendsto_nhds_unique
    (rep_gen e u (l.trans le_self_add) (rep_sat e (by linarith [(W.t_mem k).1]) l h)).tendsto_rk (by simpa using h.tendsto_rk)

include e in
theorem affine_gen (f : b + Pi.single k 1 = c) (u : β + W.t k + W.t k ≤ 1 / 3) (l : c ≤ D) (h : W.P.Rep a β U C) :
    rk U + rk (W.gen b c k (W.gen a b k U)) = 2 * rk (W.gen a b k U) ∧
      W.P.ht a U + W.P.ht c (W.gen b c k (W.gen a b k U)) = 2 * W.P.ht b (W.gen a b k U) := by
  replace l : c ≤ D + 1 := l.trans le_self_add
  have h₁ := rep_gen e (by linarith [(W.t_mem k).1]) (le_self_add.trans (f.trans_le l)) h
  have h₂ := rep_gen f u l h₁
  have z (n) := W.affine k (step k +ᵥ C n)
  simp only [neg_vadd_vadd] at z
  exact ⟨tendsto_nhds_unique (h.tendsto_rk.add h₂.tendsto_rk) ((h₁.tendsto_rk.const_mul 2).congr fun n => by simp [z]; ring),
    tendsto_nhds_unique (h.tendsto_ht.add h₂.tendsto_ht) ((h₁.tendsto_ht.const_mul 2).congr fun n => by simp [z]; ring)⟩

variable (W)

theorem rep_top (a) : W.P.Rep a (1 / 300) (W.P.top a) fun _ => cls (W.X a) := by
  refine ⟨by norm_num, W.below_le _, _, fun _ => 𝟙 _, fun _ => rfl, tendsto_const_nhds, tendsto_const_nhds_iff.2 (le_antisymm ?_ (W.σ.loss_nonneg ..))⟩
  grw [Angles.loss, W.above_le, W.σ.below_le_mass, show cone (𝟙 (W.X a)) = Triangles.zero from cone_eq (contractible_distinguished _), W.σ.mass_zero]
  simp

include e in
theorem gen_top (l : b ≤ D + 1) : W.gen a b k (W.P.top a) = W.P.top b :=
  have h := rep_gen e (by linarith [(W.t_mem k).2]) l (W.rep_top a)
  eq_of_le_of_rk_le h.le_top (tendsto_nhds_unique h.tendsto_rk (W.Z_eq e l ▸ (W.rep_top b).tendsto_rk)).ge

theorem regular : W.graded.Regular R.x := fun k a l => by
  rw [two_smul, ← add_assoc] at l
  have l' := le_self_add.trans l
  have x := W.graded.euler_two (R.x_mem k) rfl rfl l
  have y := (affine_gen rfl rfl (by linarith [(W.t_mem k).2]) l (W.rep_top a)).1
  rw [W.gen_top rfl (l'.trans le_self_add), W.gen_top rfl (l.trans le_self_add)] at y
  have p : W.graded.defect₀ (R.x k) a (a + Pi.single k 1) = 0 := excess_eq_zero₂.2 (W.sat_bot rfl l').le
  have q : W.graded.defect₂ (R.x k) (a + Pi.single k 1) (a + Pi.single k 1 + Pi.single k 1) = 0 :=
    excess_eq_zero₂.2 (le_sup_of_le_left (W.gen_top rfl (l.trans le_self_add)).ge)
  simp only [Graded.rank, rk_bot] at x
  linarith [W.graded.defect_two (R.x_mem k) rfl rfl l]

inductive Reach (U₀ : W.P.L.Sub Unit) : (ι → ℕ) → W.P.L.Sub Unit → Prop
  | zero : Reach U₀ 0 U₀
  | step {a : ι → ℕ} {U : W.P.L.Sub Unit} (k : ι) : Reach U₀ a U → Reach U₀ (a + Pi.single k 1) (W.gen a (a + Pi.single k 1) k U)

def total (a : ι → ℕ) : ℝ := ∑ k, a k * W.t k

theorem total_step : W.total (a + Pi.single k 1) = W.total a + W.t k := by simp [total, add_mul, Finset.sum_add_distrib, Pi.single_apply]

theorem total_mem (l : a ≤ D) : W.total a ∈ Icc 0 (1 / 90) :=
  ⟨Finset.sum_nonneg fun k _ => mul_nonneg (by simp) (W.t_mem k).1,
    le_trans (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (Nat.cast_le.2 (l k)) (W.t_mem k).1) W.t_sum⟩

variable {W}

theorem Reach.peel (h : W.Reach U₀ c V) (l : c ≤ D) : ∀ b, b + Pi.single k 1 = c → ∃ U, W.Reach U₀ b U ∧ V = W.gen b c k U := by
  induction h with
  | zero => simp
  | @step a U j h ih =>
    intro b e
    obtain rfl | n := eq_or_ne k j
    · obtain rfl := add_right_cancel e; exact ⟨U, h, rfl⟩
    obtain ⟨a, rfl⟩ := le_iff_exists_add'.1 (show Pi.single k 1 ≤ a from fun i => by
      have := congr_fun e i; simp only [Pi.add_apply, Pi.single_apply] at this ⊢; grind)
    obtain rfl := add_right_cancel (e.trans (add_right_comm ..))
    obtain ⟨U, r, rfl⟩ := ih (le_self_add.trans l) a rfl
    refine ⟨_, r.step j, ?_⟩
    simp only [gen, Lin.Map.image_sup, ← Lin.Map.image_comp, W.mul_comm rfl rfl rfl (l.trans le_self_add)]
    ac_rfl

theorem Reach.unique (h : W.Reach U₀ a U) (l : a ≤ D) : ∀ V, W.Reach U₀ a V → U = V := by
  induction h with
  | zero => generalize e : (0 : ι → ℕ) = a; rintro _ (_ | _) <;> simp_all [eq_comm (a := (0 : ι → ℕ))]
  | step k h ih => intro V r; obtain ⟨U, s, rfl⟩ := r.peel l _ rfl; rw [ih (le_self_add.trans l) U s]

theorem Reach.rep (h : W.Reach U₀ a U) (l : a ≤ D) (r : W.P.Rep 0 β U₀ C) (u : β ≤ 3 / 10) : ∃ C, W.P.Rep a (β + W.total a) U C := by
  induction h with
  | zero => exact ⟨C, by simpa [total]⟩
  | step k h ih =>
    obtain ⟨C, r⟩ := ih (le_self_add.trans l)
    have := (W.total_mem l).2
    rw [W.total_step] at this ⊢; rw [← add_assoc]
    exact ⟨_, rep_gen rfl (by linarith) (l.trans le_self_add) r⟩

theorem exists_reach (l : a ≤ D) (r : W.P.Rep a β U C) (u : β + W.total a ≤ 3 / 10) : ∃ U₀ C, W.P.Rep 0 (β + W.total a) U₀ C ∧ W.Reach U₀ a U := by
  induction a using step_induction generalizing β U C with
  | zero => exact ⟨U, C, by simpa [total], .zero⟩
  | step a k ih =>
    have l' := le_self_add.trans l; have := (W.total_mem l').1; have := (W.t_mem k).2
    rw [W.total_step, add_comm (W.total a), ← add_assoc] at u ⊢
    obtain ⟨U₀, C, r₀, h⟩ := ih l' (rep_sat rfl (by linarith) l r) u
    exact ⟨U₀, C, r₀, gen_sat rfl (by linarith) l r ▸ h.step k⟩

variable (W)

def heights : Heights R W.graded where
  bot_eq _ := rfl
  regular := W.regular
  ht := W.P.ht
  ht_bot _ := W.P.ht_bot
  mono _ := W.P.ht_mono
  lsc _ := W.P.lsc
  fibre _ _ _ := W.P.ht_fibre _
  narrow_bot {a} _ := by
    open ZeroObject in let f : 0 ⟶ W.X a := 0
    have z : W.σ.loss (1 / 300) f = 0 := by
      refine le_antisymm ?_ (W.σ.loss_nonneg ..)
      grw [Angles.loss, show cone f = cls (W.X a) from cone_eq (contractible_distinguished₁ _), W.below_le a le_rfl, W.σ.above_le_mass]
      exact (congrArg (2 * · + 0) W.σ.mass_zero).trans_le (by simp)
    rw [← show W.P.im a f = ⊥ by rw [← rk_eq_zero, W.P.rk_im]; simp [f]]
    exact W.P.narrow_im (β := 1 / 300) (by norm_num) (by norm_num) f (by rw [z]; simp)
  twists {a U r} l m n := by
    obtain ⟨C, h⟩ := W.P.exists_rep W.cuts n m (W.below_le _)
    have := (W.total_mem l).2; have := m.2
    obtain ⟨U₀, C, h, reach⟩ := exists_reach l h (by linarith)
    choose F f using fun b => show ∃ V, W.Reach U₀ b V from step_induction b ⟨_, .zero⟩ fun _ k ⟨_, h⟩ => ⟨_, h.step k⟩
    have next {b k} (l : b + Pi.single k 1 ≤ D) := ((f b).step k).unique l _ (f _)
    have rep {b} (l : b ≤ D) := (f b).rep l h (by linarith)
    refine ⟨F, (f a).unique l _ reach, fun b l => (rep l).elim fun _ h => h.narrow (by linarith [(W.total_mem l).2]), ?_⟩
    rintro b _ k rfl l
    obtain ⟨C, h⟩ := rep (le_self_add.trans l)
    have := (W.total_mem (le_self_add.trans l)).2; have := (W.t_mem k).2
    refine ⟨next l, next l ▸ sat_gen rfl (by linarith) l h, ?_⟩
    rintro _ l' rfl
    rw [← next l', ← next l]; exact (affine_gen rfl rfl (by linarith) l' h).2

end Twists

end SteinbergRankThree.Picard.Slices
