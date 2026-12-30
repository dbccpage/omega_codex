import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.Colength.Estimate
import Gln.GaussianModel.RankTwo.FatPointMass.Volumes.Main

noncomputable section
namespace RankTwoForms.Diagonals
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Lin.Sub Filter Topology SubsystemClass Hulls Colength Mass.Volumes

variable {K : Ground} (O : Origin K) {B : Ball} {u : ℕ → ℕ} {s : ℕ → Multiset Member}

namespace Colength

theorem exists_change : ∃ e : Change O.G.variety K.S.V, ∀ X, e.sys X = O.emb.sysMap X := by
  obtain ⟨e, h⟩ := O.change
  refine ⟨e.comp O.G.toSurf, fun X => ?_⟩
  have k (A : O.Ω.Sub Unit) : e.comp O.G.toSurf A = O.emb A := (e.comp_apply _ trivial).trans congr($h _)
  exact congrArg₂ sys (k _) (k _)

theorem exists_kernel (s) {U : Set Site} (c : U.Countable) : ∃ (A : _) (T : Set Site), T.Countable ∧ Disjoint U T ∧ On T A ∧ sys ⊤ A = O.G.prod s := by
  obtain ⟨N, A, T, t, d, -, a, e⟩ := (O.G.prod s).exists_off c
  obtain rfl := (Height.exactly_sys.1 (e ▸ O.G.exactly_prod s 0)).1
  exact ⟨A, T, t, d, a, e⟩

theorem exists_top (s) : ∃ Y, sys ⊤ Y = O.prod s := by
  obtain ⟨A, -, -, -, -, e⟩ := exists_kernel O s Set.countable_empty
  exact ⟨O.emb A, by simp [Origin.prod, ← e]⟩

theorem isIdeal (h : O.Proper B) (t : Tendsto u (hyperfilter ℕ) atTop) : IsIdeal (ideal O B u fun n => O.prod (s n)) := by
  have k (n) : letI J := ideal O B u (fun n => O.prod (s n)) n; K.S.V.field J.part ∧ (K.centre.freeze J).share ∈ Set.Icc (O.ham K.centre B (u n)).share 1 := by
    obtain ⟨Y, y⟩ := exists_top O (s n)
    have ⟨_, f, pos⟩ := Sys.over_sys.1 (y ▸ (O.fixed_prod _).isOver)
    obtain ⟨U, c, oY, -⟩ := Sys.exists_sites Y Y
    obtain ⟨H, N, A, S, -, d, oH, oN, oA, e⟩ := (O.moving B (u n)).exists_off c
    have m := (O.moving_of_eq B (u n) .one (by simpa using e)).1
    replace oY : On Sᶜ Y := by sites
    rw [ideal_eq y, ← O.freeze_moving, ← e, subsystemClassMk_add oH oN oA oY (Class.top _) oY]
    constructor
    · obtain ⟨g, p, -⟩ := SubsystemClass.exists_perm (H ⊓ ⊤ ⊔ N ⊓ Y) (N ⊓ ⊤) (A ⊔ Y)
      exact p ▸ K.S.V.field.perm_mem g (Class.sup _ (Class.inf _ m.part (Class.top _)) (Class.inf _ (K.S.V.le m.source) f))
    simp only [freeze_eq, share_subsys, inf_top_eq]
    refine ⟨?_, div_le_one_of_le₀ (excess_mono₃ (const_eq m.source ▸ (Fun.const _).mono (sup_le m.le inf_le_left)) le_rfl) (exc_nonneg ..)⟩
    have rank {C} (o : On S C) := excess_inf_sup_of_on_compl₂ o ((Fun.map K.centre.emb).on oA) ((Fun.map K.centre.emb).on (Class.top _)) ((Fun.map K.centre.emb).on oY)
    rw [← mul_div_mul_right _ _ pos.ne', ← (Fun.map K.centre.emb).excess_hom_eq ⊤ Y, ← rank ((Fun.const _).on oH), ← rank ((Fun.map _).on oN)]
    simp only [(Fun.map K.centre.emb).map_top, inf_top_eq, Hom.map_sup]
    exact div_le_div_of_nonneg_right (excess_mono₃ le_sup_left le_rfl) (exc_nonneg ..)
  exact ⟨fun n => (k n).1, fun n => by simpa [ideal] using ((O.fixed_prod _).isOver.pow _).mul (O.fixed_prod _).isOver,
    tendsto_of_tendsto_of_tendsto_of_le_of_le ((h.tendsto_share _).comp t) tendsto_const_nhds (fun n => (k n).2.1) fun n => (k n).2.2⟩

theorem exists_ideal (B u) (s : ℕ → _) (k : ℝ) (n) : ∃ I A, subsystemClassMk (O.emb I) ⊤ (O.emb A) = ideal O B u (fun n => O.prod (s n)) n ∧
    ((∀ A, sys ⊤ A = O.G.prod B.members → Mass.IsCoarse O.G k 1 B.members A) → (∀ A, sys ⊤ A = O.G.prod (s n) → Mass.IsCoarse O.G k (u n) (s n) A) →
      u n ≤ k * ⌈B.radius * u n⌉₊ → Mass.IsIdeal O.G k (u n) (u n • B.members + s n) I A) := by
  obtain ⟨Y, U, c, -, oY, y⟩ := exists_kernel O (s n) Set.countable_empty
  obtain ⟨A, T, t, d, oA, a⟩ := exists_kernel O B.members c
  obtain ⟨g, p, -⟩ := exists_copies ℕ c t t d
  refine ⟨_, _, ?_, fun e e' r => ⟨_, _, A, Y, U, T, g, _, e A a, e' Y y, r, p, oA, oY, rfl, rfl, rfl⟩⟩
  obtain ⟨σ, e, e'⟩ := Sys.exists_perm ⊤ (O.emb A)
  replace oA := O.emb.on oA
  replace oY := O.emb.on oY
  have off (i) : On Uᶜ (perm (g i) (O.emb A)) := On.compl (On.image oA _) (p.shared i)
  rw [ideal_eq (Y := O.emb Y) (by simp [Origin.prod, ← y]), Origin.moving, Origin.prod, ← a, SitedFieldEmbedding.sysMap_sys, O.emb.map_top, e, e', ← Hom.map_inf, subsystemClassMk_perm, top_inf_eq,
    SubsystemClass.hamming_eq p oA (Class.top _) oA]
  simp only [(perm _).map_top, Finset.inf_top, top_inf_eq]
  rw [subsystemClassMk_add (Class.atLeast _ fun i _ => off i) (Class.top _) (Class.finsetSup _ fun i _ => off i) (by sites) (by sites) (by sites)]
  simp [Function.comp_def]

theorem emb_incl : O.emb.comp O.G.const.incl = K.centre.emb.comp O.base := by
  ext : 3
  simp [Origin.emb, Balls.map_const]; rfl

theorem moving_eq (A : O.Ω.Sub Unit) : O.G.moving O.emb A = Fun.map K.centre.emb (O.emb A) := by
  rw [GenericSurface.moving, emb_incl]; simp [Origin.emb, Balls.map_comp]

theorem weight_mul (s : Multiset Member) {c : ℝ} (p : 0 < c) : Member.weight (s.map (· * .of c c)) = Member.weight s * c := by
  simp only [Member.weight, Multiset.map_map, ← Multiset.sum_map_mul_right]
  congr! 2 with m
  simp [Member.size, Member.skew, p, mul_div_mul_right _ _ p.ne']; ring

end Colength

theorem rational_members (t : Tendsto u (hyperfilter ℕ) atTop) (s : Multiset Member) {d : ℝ} (l : ∀ i, Member.degree s i ≤ d) :
    letI Q (n) := O.prod (s.map (· * .of (u n) (u n))); IsBoundedRankRational u Q ∧ (∀ n, (Q n).rank = (1 / 2) ^ s.card) ∧ ∀ i, (K.scaled u).deg Q i ≤ d := by
  obtain ⟨e, E⟩ := Colength.exists_change O
  have := Mass.Volumes.rational_prod e (u := u) (s := fun n => s.map (· * .of (u n) (u n))) ((Member.degree_nonneg s 0).trans (l 0)) fun i =>
    (t.eventually_gt_atTop 0).mono fun n p => by grw [Member.degree_mul, Member.scale_diag (by simpa), l]
  simp only [E] at this
  exact ⟨⟨this.1, 2 ^ s.card, .of_forall fun n => by simp [Origin.prod, O.G.rank_prod]⟩, fun n => by simp [Origin.prod, O.G.rank_prod], this.2⟩

theorem le_mass (h : Mass.HasColength O.G) : ∃ C : ℕ, ∀ B, O.Small B → ∀ j : ℕ, ∀ᶠ k : ℕ in atTop, ∀ u : ℕ → ℕ, Tendsto u (hyperfilter ℕ) atTop →
    ∀ s : Multiset Member, s.card ≤ k → (∀ m ∈ s, Lattices.size m.g ≤ k ∧ ∀ i, m.scale i ∈ Set.Icc (k : ℝ)⁻¹ (k ^ j)) →
    ∀ᶠ T : MovingFatPoint₂ O B u in fatPointFilter O B u, ∀ᶠ n in hyperfilter ℕ, letI p := T.probe n; ∀ Y, On p.sitesᶜ Y → sys ⊤ Y = O.prod (s.map (· * .of (u n) (u n))) →
      T.mass n * (1 - rk Y) / k ^ C ≤ exc p.part (p.value ⊤ Y ⊔ Y) := by
  obtain ⟨C, h⟩ := h
  refine ⟨C + 1, fun B small j => ?_⟩
  have large (x : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  classical
  filter_upwards [h (3 * C + 6 * j + 7), large 2, large (22 * O.weight B + 2), large B.radius⁻¹, large B.members.card, large (Member.weight B.members),
    B.members.toFinset.eventually_all.2 fun m _ => (large (Lattices.size m.g)).and (eventually_all.2 fun i => large (m.scale i)⁻¹)]
    with k h k2 heavy radius card weight members u t s few bound
  have k1 : (1 : ℝ) ≤ k := by linarith
  have k0 : 0 < k := by exact_mod_cast k1
  have w0 := small.weight_pos
  obtain ⟨q, rank, deg⟩ := rational_members O t s (d := k ^ (j + 1)) fun i => by
    grw [Member.degree, Multiset.sum_map_le_sum_map _ (fun _ => (k : ℝ) ^ j) fun m a => ((bound m a).2 i).2, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul,
      few, pow_succ']
  have J := isIdeal O (s := fun n => s.map (· * .of (u n) (u n))) small.proper t
  obtain ⟨e, E⟩ := Colength.exists_change O
  have ⟨fixed, one⟩ := one_le_vol e E
  obtain ⟨M, M0, hM⟩ : ∃ M > 0, M = k ^ (3 * C + 6 * j + 7) := ⟨_, by positivity, rfl⟩
  have eq : O.power pair u ^ M = fun n => O.prod pair ^ (M * u n) := funext fun n => (pow_mul' ..).symm
  have g := (O.line_power t pair).pow M
  have vol := le_hull_pow t fixed one M0 (sq_nonneg (M : ℝ))
  have deg' := (Mass.Volumes.rational_prod e (u := u) (s := fun n => (M * u n) • pair) (d := 3 * M) (by positivity) fun i => .of_forall fun n => by
    simp [degree_pair]; linarith).2
  simp only [E, O.G.prod_nsmul, _root_.map_pow] at deg'
  rw [eq] at g
  replace vol := ((min_self _).ge.trans vol).trans ((g.hull_eq (sq_nonneg _)).trans_le (min_le_left ..))
  have dot := (le_abs_self _).trans (abs_dot_le ((K.scaled u).cls fun n => O.prod pair ^ (M * u n)) ((K.scaled u).cls fun n => O.prod (s.map (· * .of (u n) (u n)))))
  have length {X} {d : ℝ} (x : (K.scaled u).Rational X) (l : ∀ i, (K.scaled u).deg X i ≤ d) : ‖(K.scaled u).cls X‖ ≤ 2 * d := by
    grw [(Varieties.Nef.cls X).length_le, dot_rulings_cls x, l, l, two_mul]
  grw [length g.rational deg', length q.1 deg] at dot
  choose I A same ideal using exists_ideal O B u (fun n => s.map (· * .of (u n) (u n))) k
  have H (Λ) (l : 0 ≤ Λ) := (Jets.changes K.centre.toHom u).hull (g.over.mul (.of_forall J.whole)) l
  have le := fun {Λ} => colength_le (Λ := Λ) J small t g fun n => (exists_top O _).imp fun Y y => ⟨y, (Sys.over_sys.1 (y ▸ (O.fixed_prod _).isOver)).2.2⟩
  have gap : 1 / (k : ℝ) ^ C ≤ colength u (Colength.ideal O B u fun n => O.prod (s.map (· * .of (u n) (u n)))) (fun n => O.prod pair ^ (M * u n)) (k ^ C * M ^ 2) := by
    have pow (s) : (O.G.moving O.emb).sysMap (O.G.prod s) = (Fun.map K.centre.emb).sysMap (O.prod s) := by
      obtain ⟨N, A, e⟩ := (O.G.prod s).exists_rep; simp [Origin.prod, ← e, moving_eq]
    have := h _ (K.upow (hyperfilter ℕ)).S O.emb (emb_incl O ▸ O.change.trans K.centre.change) u (fun n => u n • B.members + s.map (· * .of (u n) (u n))) I A t ?_ ?_
    · rw [show (k ^ C * M ^ 2 : ℝ) = k ^ (2 * (3 * C + 6 * j + 7) + C) by rw [hM]; push_cast; ring]
      simp only [colength, ← same, frozen, whole_subsystemClassMk] at H le ⊢
      simp only [pow, moving_eq, ← hM] at this
      have sub : Jets.seq K.centre.toHom (fun n => O.prod pair ^ (M * u n)) * frozen (Colength.ideal O B u fun n => O.prod (s.map (· * .of (u n) (u n)))) = fun n =>
          (Fun.map K.centre.emb).sysMap (O.prod pair) ^ (M * u n) * sys (Fun.const _ (O.emb (I n))) (Fun.map K.centre.emb (O.emb (A n))) := by
        ext n; simp only [Pi.mul_apply, frozen, ← same, freeze_eq, sub_subsystemClassMk, Jets.seq, _root_.map_pow]
      simp only [Jets.changes_sys] at H
      unfold Jets.seq at H
      simp only [Pi.mul_apply, map_mul, _root_.map_pow, SitedFieldEmbedding.sysMap_sys, (Fun.map K.centre.emb).map_top] at H
      rw [sub] at le ⊢
      rw [← H _ (by positivity)]
      exact le_sub_iff_add_le'.2 (this fun Λ l => (H Λ l).trans_le (sub_le_iff_le_add'.1 ((le l).trans (by linarith))))
    · filter_upwards [t.eventually_gt_atTop 0] with n p
      have p : (0 : ℝ) < u n := by simpa
      refine ⟨ideal n (fun A a => ⟨a, card, fun m a => (members m (by simpa)).1, fun m a i => ?_⟩) (fun A a => ⟨a, by simpa, ?_, ?_⟩) ?_, ?_⟩
      · exact (inv_le_iff_one_le_mul₀ (m.pos i)).1 ((members m (by simpa)).2 i)
      · simpa using fun m a => (bound m a).1
      · refine Multiset.forall_mem_map_iff.2 fun m a i => ?_
        grw [Member.mul_scale, Member.scale_diag p, ← ((bound m a).2 i).1, mul_inv_cancel_left₀ (by positivity)]
      · grw [← Nat.le_ceil, ← mul_assoc, ← (inv_le_iff_one_le_mul₀ B.pos).1 radius, one_mul]
      · have l : (k : ℝ) ≤ k ^ (j + 1) := le_self_pow₀ k1 (by simp)
        grw [Member.weight_add, weight_nsmul, Colength.weight_mul s p, weight, weight_le (k2.trans l) (le_trans (by simpa) l) fun m a =>
          ⟨(bound m a).1.trans l, fun i => ⟨le_trans (by gcongr) ((bound m a).2 i).1, ((bound m a).2 i).2.trans (pow_le_pow_right₀ k1 j.le_succ)⟩⟩]
        linear_combination (u n : ℝ) * (le_self_pow₀ k1 (n := 3 * C + 6 * j + 6) (by simp) + pow_le_pow_right₀ k1 (by omega : (j + 1) * 6 ≤ 3 * C + 6 * j + 6) +
          (k : ℝ) ^ (3 * C + 6 * j + 6) * k2)
    · refine J.share.congr fun n => ?_
      rw [← same, freeze_eq, share_subsys, moving_eq, Emb.excess_hom_eq, excess_of_ge₂ le_top]; simp
  generalize hv : (K.scaled u).vol _ = v at vol
  have v0 : 0 < v := lt_of_lt_of_le (by positivity) vol
  obtain ⟨θ, θ1, hθ⟩ : ∃ θ ≥ 1, θ = (k : ℝ) ^ (2 * C + 1) := ⟨_, one_le_pow₀ k1, rfl⟩
  have τ : k ^ C * M ^ 2 / ((1 + θ) ^ 2 * v) ≤ 1 / k ^ (C + 1) := by
    grw [← vol, ← (by nlinarith : θ ≤ (1 + θ) ^ 2), hθ]; apply le_of_eq; field_simp; ring
  refine (Colength.le_mass (m := 1 / k ^ (C + 1)) (c := 20 / k ^ (C + 1)) (θ := θ) J small t g hv v0 q rank (by positivity) (by positivity) (by positivity)
    (τ.trans (div_le_one_of_le₀ (one_le_pow₀ k1) (by positivity))) ?_ ?_).mono fun T h => h.mono fun n h Y o y => le_trans (by simp [exc, div_eq_inv_mul]) (h Y o y)
  · have : (k : ℝ) ^ (3 * C + j + 3) ≤ M := by rw [hM, Nat.cast_pow]; exact pow_le_pow_right₀ k1 (by omega)
    calc _ ≤ (θ + θ / 2) * (2 * (3 * M) * (2 * k ^ (j + 1))) := by grw [dot]; gcongr
      _ < M * (θ * k ^ (j + 1)) * 20 := by linarith [(by positivity : (0 : ℝ) < M * (θ * k ^ (j + 1)))]
      _ = M * k ^ (3 * C + j + 3) * (20 / k ^ (C + 1)) := by rw [hθ]; field_simp; ring
      _ ≤ _ := by grw [this, ← vol, sq]
  · rw [div_mul_cancel₀ _ (by positivity)]
    grw [τ, ← gap, pow_succ]
    field_simp; linarith

end RankTwoForms.Diagonals
