import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.UniformStability
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.GeneratedModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.FibreFormulas

noncomputable section

namespace FormsAsCovers.Summit.Products.Bridges

open QuaternionForms Grand Grand.Limit Filter Topology Products.Lat Products.Lat.Stage Products.Union
open Roofs (Cv)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {g e : Point} {W : Stage F} {𝒟 : Family W} {I J : W.Part}
  {N : W.Sub} {t ε : ℚ≥0} {η : ℝ}

theorem le_of_forall_mul {x y : ℝ} (C : ℝ) (h : ∀ η > 0, x ≤ y + C * η) : x ≤ y :=
  le_of_forall_pos_le_add fun _ p => let ⟨η, q, l⟩ := exists_pos_mul_lt p C; by linarith [h η q]

theorem mul_size_le (h : W.plain.Def g I) (e) (p : 0 < ε) (t) :
    ε * (span (e + Dir.fast.by (ε + t)) I).size (g + (e + Dir.fast.by (ε + t))) ≤ (ε + t) * (span (e + Dir.fast.by ε) I).size (g + (e + Dir.fast.by ε)) := by
  refine le_of_forall_mul ε fun η pos => ?_
  obtain ⟨g, δ, J, N, rfl, δ0, k, spans, le, near, -, τ, ⟨-, τ1⟩, -, gen⟩ := h.exists_module (Family.isFine_plain W) rfl {e + Dir.fast.by (ε + t)} pos
  obtain ⟨q, i, j, small, rfl, rfl⟩ : ∃ (q : ℚ≥0) (i j : ℕ), ((d + 1 : ℝ) ^ 2 + 1) * q ≤ δ .fast ∧ i * q = ε ∧ j * q = t := by
    obtain ⟨m, z, l⟩ := Point.Pos.exists_part δ0 (fun _ => ε / (t / ε).den) ((d + 1) ^ 2 + 1)
    have := (t / ε).den_pos
    exact ⟨_, m * (t / ε).den, m * (t / ε).num, (l .fast).trans (one_mul _).le, by simp; field_simp, by simp [← NNRat.mul_den_eq_num]; field_simp⟩
  have key : i * N.size (g + δ + (e + Dir.fast.by (i * q + j * q))) ≤ (i + j : ℕ) * N.size (g + δ + (e + Dir.fast.by (i * q))) := by
    refine le_of_tendsto_of_tendsto' ((Sub.tendsto_size ..).const_mul _) ((Sub.tendsto_size ..).const_mul _) fun n => ?_
    obtain ⟨z, dv⟩ := divides_pencil F (W.Y n) (i := .fast) rfl q n
    simp only [term_eq, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right (((gen n ▸ flows_gen dv _ : Flows _ _ _ (N n)).mono (b := F.deg (g + δ + e) n) ?_).mul_le dv (W.isTame.regular n)
      (F.convex_deg ..) (F.convex_deg ..) (Nat.le_add_right i j) ?_ ?_) (W.pos n).le
    · exact ((((cv_frame_deg F g n).smul (1 - τ)).add (cv_frame_deg F e n)).add (F.convex_sub (s := (d + 1) ^ 2 + 1) (t := 1) (g := Dir.fast.by q) (e := δ)
        (fun i => by cases i <;> simp [small]) n)).is (by simp only [F.deg_add]; module)
    all_goals simp only [F.deg_add, F.deg_by]; push_cast; module
  have two := ((gap_eq_zero.1 (spans (δ + (e + Dir.fast.by (i * q))))).1.trans ((k.sits_span_span ..).trans (.of_le (span_mono _ le)))).size_le
  have one := (size_sub ..).trans_le ((sub_le_self _ (excess_nonneg₃ ..)).trans (near _ (Finset.mem_singleton_self _)))
  rw [← add_assoc g] at two
  rw [Sub.size_principal] at one two
  grw [← two, sub_le_iff_le_add'.1 one]; push_cast at key ⊢; nlinarith [cast_nonneg q]

def lower (g : Point) (t : ℚ≥0) : Point := g - Dir.fast.by t

theorem tendsto_lower (g) : Tendsto (lower g) (𝓝 0) (𝓝 g) := tendsto_pi_nhds.2 fun i =>
  (continuous_const.sub ((continuous_apply i).comp (continuous_single (A := fun _ => ℚ≥0) Dir.fast))).tendsto' _ _ (by simp)

theorem eventually_lower (p : 𝒟.Has g) : ∀ᶠ t in 𝓝 0, 𝒟.Has (lower g t) ∧ lower g t + Dir.fast.by t = g ∧ ∀ e, lower (g + e) t = lower g t + e :=
  (eventually_all.2 fun i => (tendsto_pi_nhds.1 (tendsto_lower g) i).eventually_const_lt (p i)).mono fun t h =>
    have l i : Dir.fast.by t i ≤ g i := (tsub_pos_iff_lt.1 (h i).pos).le
    ⟨h, funext fun i => tsub_add_cancel_of_le (l i), fun _ => funext fun i => (tsub_add_eq_add_tsub (l i)).symm⟩

variable (𝒟) in
def core (g : Point) (I : W.Part) (t : ℚ≥0) : W.Part := ⨆ J : {J // 𝒟.Def (lower g t) J ∧ Sits g (span (Dir.fast.by t) J) I}, J

theorem le_core (h : 𝒟.Def (lower g t) J) (s : Sits g (span (Dir.fast.by t) J) I) : J ≤ core 𝒟 g I t := le_iSup_of_le ⟨J, h, s⟩ le_rfl

theorem core_mono (l : I ≤ J) : core 𝒟 g I t ≤ core 𝒟 g J t := iSup_le fun A => le_core A.2.1 (A.2.2.mono le_rfl l)

theorem sits_core : Sits g (span (Dir.fast.by t) (core 𝒟 g I t)) I := by rw [core, span_iSup]; exact .iSup_le (·.2.2)

theorem def_core (fine : 𝒟.IsFine) (h : 𝒟.Def g I) (p : 𝒟.Has (lower g t)) : 𝒟.Def (lower g t) (core 𝒟 g I t) :=
  have : Nonempty {J // 𝒟.Def (lower g t) J ∧ Sits g (span (Dir.fast.by t) J) I} := ⟨_, .bot p, .of_le ((span_le ..).trans (h.bot_le fine))⟩
  .iSup (·.2.1)

variable (𝒟) in
def reached (g : Point) (I : W.Part) : W.Part where
  carrier := {N | Tendsto (fun t => exc (lower g t) (.principal N) (core 𝒟 g I t)) (𝓝 0) (𝓝 0)}
  lower' _ _ l := squeeze_zero (fun _ => excess_nonneg₃ ..) fun _ => excess_mono₂ (Order.Ideal.principal_le_iff.2 l) le_rfl _
  nonempty' := ⟨⊥, tendsto_const_nhds.congr fun _ => (excess_eq_zero_of_le (by simp) _).symm⟩
  directed' N h A k := ⟨N ⊔ A, squeeze_zero (fun _ => excess_nonneg₃ ..) (fun _ => principal_sup N A ▸ excess_sup_left_le ..) (add_zero (0 : ℝ) ▸ Tendsto.add h k), le_sup_left, le_sup_right⟩

theorem mem_reached {f : ℚ≥0 → ℝ} (t : Tendsto f (𝓝 0) (𝓝 η)) (h : ∀ᶠ t in 𝓝 0, exc (lower g t) (.principal N) (core 𝒟 g I t) ≤ f t) (z : η = 0 := by simp) :
    N ∈ reached 𝒟 g I := squeeze_zero' (.of_forall fun _ => excess_nonneg₃ ..) h (z ▸ t)

theorem reached_mono (l : I ≤ J) : reached 𝒟 g I ≤ reached 𝒟 g J := fun _ m => mem_reached m (.of_forall fun _ => excess_mono₂ le_rfl (core_mono l) _)

theorem le_reached (p : 𝒟.Has g) (h : ∀ {g}, 𝒟.Has g → 𝒟.Def g I) (l : I ≤ J) : I ≤ reached 𝒟 g J := fun _ m => mem_reached tendsto_const_nhds
  ((eventually_lower p).mono fun _ k => (excess_eq_zero_of_le (Order.Ideal.principal_le_iff.2 (le_core (h k.1) (.of_le ((span_le ..).trans l)) m)) _).le)

theorem exists_tame (h : W.plain.Def g I) (m : N ∈ I) : ∃ A ∈ I, N ≤ A ∧ A.IsTame g ∧ ∀ᶠ t in 𝓝 0, W.plain.Formula (lower g t) A := by
  obtain ⟨A, m, l, f⟩ := Union.frequently_iff.1 h.frequently N m
  refine ⟨A, m, l, f.isTame, (((continuous_cast.tendsto' 0 0 (by simp)).eventually f.eventually).and (eventually_lower h.has)).mono fun t k => k.1 _ (fun i _ => ?_) (k.2.1 _)⟩
  nth_rw 1 [← k.2.2.1]; cases i <;> simp

section
variable {α β : Type} [Fintype α] [Fintype β] {s : ∀ n, System α β (W.M n)} {a : α → Point} {b : β → Point} {i₀ : α} (y : 𝒟.IsSystem s a b i₀)
include y

omit [Fintype β] in
theorem span_solve (e I J) : span e (solve s I J i₀) ≤ solve s (span e <| I ·) (span e <| J ·) i₀ := iSup_le fun z => z.endo.gc.l_le <| iSup₂_le fun N A => z.endo.gc.le_u <| by
  rw [Endo.map_principal]
  refine le_iSup₂_of_le (fun i => ⟨_, map_le_span z _ (mem_image _ (N i).2)⟩) (fun j => ⟨_, map_le_span z _ (mem_image _ (A j).2)⟩) (Order.Ideal.principal_le_iff.2 fun n => ?_)
  exact ((z.endo.u n).gc.monotone_l (System.solve_le_solve le_rfl fun _ => (z.endo.u n).gc.le_u_l _)).trans
    (System.map_solve (y.zero.2 n) fun _ _ => Shifted.commutes_central _ _ _).le

theorem excess_solve_le {I I' : α → W.Part} {J J' : β → W.Part} (p : g.Pos) (h : ∀ i, (I i).IsTame (g + a i) ∧ (I' i).IsTame (g + a i))
    (k : ∀ j, (J j).IsTame (g + b j) ∧ (J' j).IsTame (g + b j)) :
    exc g (solve s I J i₀) (solve s I' J' i₀) ≤ ∑ i, exc (g + a i) (I i) (I' i) + ∑ j, exc (g + b j) (J j) (J' j) := by
  have key {γ : Type} {I I' : γ → W.Part} {c : γ → Point} (h : ∀ i, (I i).IsTame (c i) ∧ (I' i).IsTame (c i)) : ∃ l : Filter (γ → W.Sub × W.Sub), l.NeBot ∧
      ∀ i, Tendsto (· i) l (large (I i) ×ˢ large (I' i)) ∧ ∀ᶠ x in l, (x i).1.IsTame (c i) ∧ (x i).2.IsTame (c i) :=
    ⟨_, pi_neBot.2 fun i => frequently_iff_neBot.1 (frequently_prod_and.2 (h i)), fun i => (Filter.tendsto_inf.1 (tendsto_eval_pi
      (fun i => large (I i) ×ˢ large (I' i) ⊓ 𝓟 {x | x.1.IsTame (c i) ∧ x.2.IsTame (c i)}) i)).imp_right tendsto_principal.1⟩
  obtain ⟨l, _, h⟩ := key h
  obtain ⟨m, _, k⟩ := key k
  have u i := (h i).1.comp (tendsto_fst (g := m))
  have v j := (k j).1.comp (tendsto_snd (f := l))
  refine le_of_tendsto_of_tendsto (tendsto_excess_large (tendsto_solve s (u · |>.fst) (v · |>.fst) i₀) (tendsto_solve s (u · |>.snd) (v · |>.snd) i₀) g)
    ((tendsto_finsetSum _ fun i _ => tendsto_excess_large (u i).fst (u i).snd _).add (tendsto_finsetSum _ fun j _ => tendsto_excess_large (v j).fst (v j).snd _))
    (((eventually_all.2 (h · |>.2)).prod_mk (eventually_all.2 (k · |>.2))).mono fun x c => ?_)
  refine le_of_tendsto_of_tendsto' (tendsto_excess₂ ..) ((tendsto_finsetSum _ fun i _ => (c.1 i).1.tendsto (c.1 i).2 (p.add _) ((F.near_deg g).near_add (y.left i).2)).add
    (tendsto_finsetSum _ fun j _ => (c.2 j).1.tendsto (c.2 j).2 (p.add _) ((F.near_deg g).near_add (y.right j).2))) fun n => ?_
  simp only [term, ← Finset.sum_div, ← add_div]
  rw [← ENNReal.toReal_sum fun _ _ => Rk_finite _ _, ← ENNReal.toReal_sum fun _ _ => Rk_finite _ _]
  exact div_le_div_of_nonneg_right (ENNReal.toReal_le_add (System.gauge_solve Rk) (ENNReal.sum_ne_top.2 fun _ _ => Rk_finite _ _)
    (ENNReal.sum_ne_top.2 fun _ _ => Rk_finite _ _)) (W.pos n).le

end

variable (𝒟) in
def Lowers : Prop := ∀ ⦃g I⦄, 𝒟.Has g → 𝒟.Atom g I → ∃ G, W.plain.Def g G ∧ gap g I G = 0 ∧ ∀ᶠ t in 𝓝 0, ∃ J, 𝒟.Atom (lower g t) J ∧ gap (lower g t) J G = 0

variable (fine : 𝒟.IsFine)
include fine

set_option maxHeartbeats 1000000 in
theorem le_reached_self (low : Lowers 𝒟) (h : 𝒟.Def g I) : I ≤ reached 𝒟 g I := by
  have tame {g I} (h : 𝒟.Def g I) := (fine.plain h).tame
  have up {g I} (h : 𝒟.Def g I) : ∀ᶠ t in 𝓝 0, 𝒟.Def (lower g t) (core 𝒟 g I t) ∧ (span (Dir.fast.by t) (core 𝒟 g I t)).IsTame g :=
    (eventually_lower h.has).mono fun t k => ⟨def_core fine h k.1, k.2.1.subst (motive := Part.IsTame _) ((tame (def_core fine h k.1)).span k.1.pos _)⟩
  induction h with
  | top p => exact le_reached p .top le_rfl
  | bot p => exact le_reached p .bot le_rfl
  | @atom g I p a =>
    refine sup_le (fun N m => ?_) (le_reached p .bot le_sup_right)
    obtain ⟨G, u, e, h⟩ := low p a
    obtain ⟨A, m, l, v, -⟩ := exists_tame (fine.plain (.atom p a)) (le_sup_left (a := I) m)
    refine tendsto_order.2 ⟨fun _ z => .of_forall fun _ => z.trans_le (excess_nonneg₃ ..), fun η pos => ?_⟩
    obtain ⟨B, w, i, near⟩ := (Frequently.and_eventually (u.sup (fine.plain (.bot p))).tame ((eventually_mem _).and (eventually_excess_lt₂ g _ pos))).exists
    have s := ((((gap_eq_zero.1 e).1.sup (.of_le le_rfl)).mono (Order.Ideal.principal_le_iff.2 m) le_rfl).excess_le_excess₂ (.of_le le_rfl)).trans_lt near
    rw [excess_principal] at s
    filter_upwards [(((continuousAt_size (v.sup w p.pos)).sub (continuousAt_size w)).tendsto.comp (tendsto_lower g)).eventually_lt_const s, h, eventually_lower p] with t s ⟨J, a, z⟩ k
    refine (((Sits.of_le (Order.Ideal.principal_le_iff.2 l)).excess_le_excess₂ (((gap_eq_zero.1 z).2.sup (.of_le le_rfl)).mono (Order.Ideal.principal_le_iff.2 i)
      (le_core (.atom k.1 a) ?_))).trans_eq (excess_principal ..)).trans_lt s
    rw [span_sup]
    exact .sup (.trans ((k.2.1.subst (motive := (Sits · _ _)) ((gap_eq_zero.1 z).1.span _)).mono le_rfl (span_le ..)) (gap_eq_zero.1 e).2) (.of_le (span_le ..))
  | sSup _ _ h => exact sSup_le fun I m => (h I m).trans (reached_mono (le_sSup m))
  | inf a b h k =>
    refine fun N m => mem_reached (Tendsto.add (h m.1) (k m.2)) (((up a).and (up b)).mono fun t c => (excess_mono₂ le_rfl (le_core (c.1.1.inf c.2.1) ?_) _).trans (excess_inf_right_le₂ ..))
    exact (sits_core.inf sits_core).mono ((span_mono _).map_inf_le ..) le_rfl
  | @map g e I u z o a h =>
    refine sup_le ((image_le _).2 fun N m => ?_) (le_reached (a.has.add e) .bot le_sup_right)
    obtain ⟨A, m, l, -, f⟩ := exists_tame (fine.plain a) m
    refine mem_reached (h m) ?_
    filter_upwards [f, up a, eventually_lower a.has] with t f c k
    refine le_trans ?_ (f.isDef.tame.excess_endo_map_le_of_isTame (tame c.1) k.1.pos u)
    rw [← k.2.2, ← Endo.map_principal]
    refine excess_mono₂ (u.gc.monotone_l (Order.Ideal.principal_le_iff.2 l)) (le_sup_left.trans (le_core (k.2.2 e ▸ c.1.map z o) ?_)) _
    rw [span_sup, ← u.map_span]; exact .sup ((c.2.excess_endo_map_le_of_isTame (tame a) a.has.pos u).trans sits_core) (.of_le (span_le ..))
  | @comap g e I u z o p a h =>
    refine (image_le _).2 fun N m => ?_
    obtain ⟨A, m, l, -, f⟩ := exists_tame (fine.plain a) m
    have key {g I J K} (p : Point.Pos g) (a : Part.IsTame I g) (b : Part.IsTame K (g + e)) (l : u.map I ≤ J) : exc g I (u.comap K) ≤ exc (g + e) J K :=
      (a.excess_map_eq_comap_of_isTame b p u).ge.trans (excess_mono₂ l le_rfl _)
    refine mem_reached (h m) ?_
    filter_upwards [f, up a, eventually_lower p] with t f c k
    rw [k.2.2] at f c ⊢
    refine (excess_mono₂ (Order.Ideal.principal_le_iff.2 (mem_image _ l)) (le_core (c.1.comap z o k.1) ?_) _).trans
      (key k.1.pos (Family.Def.comap (𝒟 := W.plain) (u := u) z trivial k.1.pos f.isDef).tame (tame c.1) (u.gc.l_u_le _))
    exact (key p.pos (k.2.1.subst (motive := Part.IsTame _) ((tame (c.1.comap z o k.1)).span k.1.pos _)) (tame a) ((u.map_span ..).trans_le (span_mono _ (u.gc.l_u_le _)))).trans sits_core
  | @solve α β _ _ g s I J i₀ a b y p q h k =>
    have has := (Family.Def.solve y p q).has
    refine sup_le (iSup₂_le fun N A => Order.Ideal.principal_le_iff.2 ?_) (le_reached has .bot le_sup_right)
    choose N' m l _ f using fun i => exists_tame (fine.plain (p i)) (N i).2
    choose A' m' l' _ f' using fun j => exists_tame (fine.plain (q j)) (A j).2
    refine mem_reached ((tendsto_finsetSum .univ fun i _ => h i (m i)).add (tendsto_finsetSum .univ fun j _ => k j (m' j))) ?_
    filter_upwards [eventually_all.2 fun i => (f i).and (up (p i)), eventually_all.2 fun j => (f' j).and (up (q j)), eventually_lower has] with t u v k
    simp only [k.2.2] at u v ⊢
    refine le_trans ?_ (excess_solve_le y k.1.pos (fun i => ⟨(u i).1.isDef.tame, tame (u i).2.1⟩) fun j => ⟨(v j).1.isDef.tame, tame (v j).2.1⟩)
    rw [solve_principal]
    refine excess_mono₂ (Order.Ideal.principal_le_iff.2 (Sub.solve_mono s l l' i₀)) (le_sup_left.trans (le_core (.solve y (u · |>.2.1) (v · |>.2.1)) ?_)) _
    rw [span_sup]
    refine .sup (.mono ((excess_solve_le y has.pos (fun i => ⟨(u i).2.2, tame (p i)⟩) fun j => ⟨(v j).2.2, tame (q j)⟩).trans ?_) (span_solve y ..) le_rfl) (.of_le (span_le ..))
    simp [sits_core.eq]

theorem isCalm (h : 𝒟.Def g I) (e) (p : 0 < ε) (near : gap (g + (e + Dir.fast.by ε)) J (span (e + Dir.fast.by ε) I) = 0) (le : 𝒟.bot ≤ J) :
    𝒟.HasSmallDefect (g + (e + Dir.fast.by ε)) J := fun τ pos => by
  have has := h.has.add (e + Dir.fast.by ε)
  obtain ⟨B, i, j, w, -⟩ := exists_tame (fine.plain (.bot has)) (le_refl 𝒟.base)
  cases le_antisymm i j
  have ε0 : (0 : ℝ) < ε := mod_cast p
  refine eventually_iff_le.1 ?_
  filter_upwards [((continuousAt_size w).tendsto.comp (tendsto_raise _)).eventually_const_lt (sub_lt_self _ (half_pos pos)),
    eventually_mul_lt ((span (e + Dir.fast.by ε) I).size (g + (e + Dir.fast.by ε))) (mul_pos ε0 (half_pos pos))] with t base small
  have := ((Sits.sup_le (.of_le le_rfl) (.mono (fine.gen (Dir.fast.by t) has).le le_rfl (span_mono _ le))).trans
    (((gap_eq_zero.1 near).1.span _).mono le_rfl (span_span ..))).size_le
  have key := mul_size_le (fine.plain h) e p t
  rw [Dir.by, Pi.single_add, ← add_assoc e, ← add_assoc g] at key
  rw [excess_eq_size_sub_size_of_le le, Family.span, excess_eq_size_sub_size_of_le le_sup_right]
  simp only [Family.bot, Sub.size_principal, Function.comp_apply] at base this ⊢
  nlinarith [(gap_eq_zero.1 near).2.size_le]

theorem eventually_core (low : Lowers 𝒟) (h : 𝒟.Def g I) (pos : 0 < η) : ∀ᶠ t in 𝓝 0, exc g I (I ⊓ 𝒟.span (Dir.fast.by t) (core 𝒟 g I t)) ≤ η := by
  have q : 0 < η / 4 := by positivity
  obtain ⟨N, m, l⟩ := ((eventually_mem _).and (eventually_excess_lt₂ g I q)).exists
  obtain ⟨A, m, le, tame, -⟩ := exists_tame (fine.plain h) m
  filter_upwards [Tendsto.eventually_lt_const q (le_reached_self fine low h m), eventually_kernels W g q, eventually_lower h.has,
    ((continuousAt_size tame).tendsto.comp (tendsto_lower g)).eventually_const_lt (sub_lt_self _ q)] with t one ker e two
  obtain ⟨x, u⟩ := W.exists_central (F.convex_deg (Dir.fast.by t))
  let z : W.Scalar (Dir.fast.by t) := ⟨x.z, x.mem⟩
  have three := size_le_map z u ((ker (lower g t) fun _ => tsub_le_self).mono fun n ⟨δ, _, k⟩ => k.anti (Rk_finite ⊤ ⊥) (Cv.smul (a := Tests.Space.polar H) H.2 δ).is) (.principal A)
  have four := (excess_mono₂ le_rfl (le_sup_of_le_left (b := 𝒟.bot) (map_le_span z _)) _).trans (z.excess_scalar_map_le (lower g t) (.principal A) (core 𝒟 g I t))
  rw [e.2.1] at three four
  grw [excess_inf_right_le₂, excess_self₂, excess_triangle₃ g _ (.principal A), excess_triangle₃ g (.principal A) (z.endo.map (.principal A)), Family.span, four,
    excess_eq_size_sub_size_of_le (z.map_le _), excess_mono₂ (le_refl I) (Order.Ideal.principal_le_iff.2 le : _ ≤ Order.Ideal.principal A)]
  simp only [Sub.size_principal, Function.comp_apply] at two three ⊢; linarith

theorem trims (low : Lowers 𝒟) : 𝒟.Trims := fun {g Y} mono h k s ζ pos => by
  have near j {η} (pos : 0 < η) := eventually_core fine low (h j) pos
  obtain ⟨t, p, ⟨has, eq, -⟩, small⟩ := ((eventually_lower (h 0).has).and ((Finset.Iic k).eventually_all.2 fun j _ => (near j pos).and (s.eventually_all.2 fun e _ =>
    let ⟨_, p, h⟩ := (Family.eventually_span g e (Y j) pos).exists_gt
    show ∀ᶠ t in 𝓝 0, exc (g + e) (span e (Y j)) (span e (Y j ⊓ 𝒟.span (Dir.fast.by t) (core 𝒟 g (Y j) t))) ≤ ζ from (near j p).mono fun _ => h _))).exists_gt
  refine ⟨fun j => Y j ⊓ 𝒟.span (Dir.fast.by t) (core 𝒟 g (Y j) t), fun _ => inf_le_left,
    fun _ _ l => inf_le_inf (mono l) (sup_le_sup_right (span_mono _ (core_mono (mono l))) _), fun j => ?_,
    fun j l => (small j (by simpa)).imp_right fun h e m => (excess_sup_sup_le₂ ..).trans (by simpa using h e m)⟩
  have c := def_core fine (h j) has
  have sits := sits_core (𝒟 := 𝒟) (g := g) (I := Y j) (t := t)
  beta_reduce; generalize core 𝒟 g (Y j) t = I, lower g t = g₀ at c sits eq; subst eq
  have z := (h j).inf (c.span fine (by simp))
  have gen e : Sits (g₀ + e) 𝒟.bot (span e I) := .mono (fine.gen e c.has).le le_rfl (span_mono _ (c.bot_le fine))
  have calm e : 𝒟.HasSmallDefect (g₀ + Dir.fast.by t + e) (𝒟.span e (Y j ⊓ 𝒟.span (Dir.fast.by t) I)) := by
    have := fun J => isCalm (J := J) fine c e p
    rw [add_comm e, ← add_assoc] at this
    refine this _ (gap_eq_zero.2 ⟨.sup_le (((Sits.sup_le (.of_le le_rfl) (gen _)).span e).mono (span_mono _ inf_le_right) (span_span ..)) (add_assoc g₀ _ e ▸ gen _), ?_⟩) le_sup_right
    exact .trans (add_assoc g₀ _ e ▸ (fine.plain c).sits_span_span ..) ((((sits.inf (.of_le le_sup_left)).mono (le_inf le_rfl le_rfl) le_rfl).span e).mono le_rfl le_sup_left)
  exact ⟨z, by simpa only [add_zero, Family.span.eq_1 𝒟 0, span_zero, sup_of_le_left (z.bot_le fine)] using calm 0, fun e _ => calm e⟩

end FormsAsCovers.Summit.Products.Bridges
