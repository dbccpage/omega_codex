import Gln.GaussianModel.RankTwo.Multipliers.Jets.GenericPoint
import Gln.GaussianModel.RankTwo.Multipliers.Jets.BaseChange
import Gln.GaussianModel.RankTwo.Multipliers.Jets.ConstantRelations

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Hulls Jets

theorem Jets.exists_incl_off {Ω : Lin} [Tensor Ω] {k : SubField Ω} {X Y : Sys Ω} {ε : ℝ} {S : Set Site} (h : Sys.Incl k ε X Y) (s : S.Countable) :
    ∃ (U : Set Site) (N A Q N' A' : _), (U.Countable ∧ Disjoint S U ∧ On U Q ∧ On Uᶜ N ∧ On Uᶜ A) ∧ (On Sᶜ N ∧ On Sᶜ A ∧ On Sᶜ N' ∧ On Sᶜ A') ∧ k Q ∧ Q ≠ ⊥ ∧
      sys N A = X ∧ sys N' A' = Y ∧ N ⊓ Q ≤ N' ∧ dist (N ⊓ Q ⊓ A) (N ⊓ Q ⊓ A') ≤ ε * Y.rank ∧ exc N' (A' ⊔ N ⊓ Q) ≤ ε * Y.rank := by
  obtain ⟨Q, M, D, N', A', q, z, e, y, l, d, gen⟩ := h
  obtain ⟨Q', Z, U, u, dis, o, oz, e'⟩ := (sys Q ⊥).exists_off s
  obtain ⟨N, A, V, v, dis', n, a, rfl⟩ := X.exists_off (s.union u)
  rw [← e', sys_mul n a (by sites) (by sites)] at e
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 e'.symm
  obtain ⟨f, m, b⟩ := sys_eq_iff.1 e
  obtain ⟨W, w, n', a'⟩ := Sys.exists_sites (perm f N') (perm f A')
  obtain ⟨c, dis⟩ := Site.exists_disjoint ((u.union v).union w) s
  simp only [Set.image_union] at dis
  have o := On.image o c; have n := On.image n c; have a := On.image a c; have n' := On.image n' c; have a' := On.image a' c
  have : Disjoint (c '' U) (c '' V) := (Set.disjoint_image_iff c.injective).2 (by sites)
  rw [(perm g).map_bot, sup_bot_eq] at b
  refine ⟨_, perm c N, perm c A, _, perm c (perm f N'), perm c (perm f A'), ⟨u.image c, by sites, o, by sites, by sites⟩,
    by refine ⟨?_, ?_, ?_, ?_⟩ <;> sites, by simpa, fun e => z (by simpa [rk_bot] using congrArg rk e), sys_perm .., by simpa, ?_⟩
  rw [← (perm c).map_inf, ← m, ← b, sup_comm]
  simpa only [← (perm c).map_inf, ← (perm f).map_inf, ← (perm c).map_sup, ← (perm f).map_sup, Emb.excess_hom_eq, Emb.dist_eq, Emb.le_iff] using ⟨l, d, gen⟩

namespace MovingFatPoint₂
variable {K : Ground} {O : Origin K} {B : Ball} {u : ℕ → ℕ} {T : MovingFatPoint₂ O B u} {X Y : ℕ → Sys (Fun K.k)} {ε : ℝ}

theorem Serves.eventually_jet_part_le (x : T.Serves X) (e : 0 < ε) : ∀ᶠ n in hyperfilter ℕ, letI p := T.probe n; letI Z := sys p.part p.kernel * X n
    Z.raw K.S.V.const p.price ≤ p.price * (ε * Z.rank) := by
  have o (n) := ((T.probe n).map K.centre.toHom).isOver
  have t := O.tendsto_error K.centre B u (.of_forall o)
  rw [show O.error _ _ _ _ = 1 by simpa using T.generates K.centre] at t
  filter_upwards [t.eventually_const_le one_half_lt_one, x.hull.eventually_le_const (half_pos e), x.rational.over] with n s h x
  replace s := s.trans (Spot.share_le _ (o n))
  generalize T.probe n = p at s h ⊢
  have w := p.isOver.whole
  rw [SubsystemClass.whole_subsystemClassMk] at w
  have := p.price_pos; have := x.pos
  rw [div_le_iff₀ p.price_pos, Sys.hull_eq_div, div_le_iff₀ (w.mul x).pos] at h
  replace s : 1 / 2 * exc p.source p.kernel ≤ exc p.part p.kernel := (le_div_iff₀ (by simpa using w.pos)).1 (by simpa using s)
  simp only [Sys.rank_mul, Sys.rank_sys] at h ⊢
  linear_combination Sys.unnormalizedHull_mul_mono (k := K.S.V.const) p.price_pos.le p.part_le (le_refl p.kernel) (X n) + h + ε * p.price * (X n).rank * s

theorem Line.relations (x : T.Line X) (e : 0 < ε) : ∀ᶠ n in hyperfilter ℕ, letI p := T.probe n; letI κ := T.frame.κ n; ∀ N A R, sys N A = X n →
    On p.sitesᶜ N → On p.sitesᶜ A → IsMinimiser K.S.V.const p.price (p.part ⊓ N) (p.kernel ⊔ A) R → letI ρ := exc p.part p.kernel * exc N A
      exc R (p.kernel ⊔ A) ≤ ε * ρ ∧ exc (p.part ⊓ N) R ≤ (T.vol X + ε) * κ * ρ ∧ (T.vol X - ε) * κ * ρ ≤ rawHull K.S.V.const (T.vol X * κ) (p.part ⊓ N) (p.kernel ⊔ A) := by
  have c := pow_one (O.power B.members u) ▸ x.counts 1
  have v : 0 ≤ T.vol X := Varieties.Growth.vol_nonneg (.cls _)
  have t := Varieties.tendsto_hullIn (T.frame.line.mul c.line).over T.frame.isPad.unit_pos v
  rw [c.hull v, min_self] at t
  filter_upwards [x.eventually_jet_part_le e, x.sections.eventually_le_const (lt_add_of_pos_right _ e), t.eventually_const_le (sub_lt_self _ e), x.rational.over]
    with n a hi lo o N A R eq n₀ a₀ m
  have κ := T.frame.isPad.unit_pos n
  rw [Pi.mul_apply, Pi.mul_apply, ← mul_assoc (T.frame.sys n), ← T.eq] at lo
  generalize T.probe n = p at *
  have pos := mul_pos p.pos (Sys.over_sys.1 (eq ▸ o)).2.2
  simp only [← eq, sys_mul p.on_part p.on_kernel n₀ a₀, Sys.hull_sys, Sys.raw_sys_eq_unnormalisedHull, Sys.rank_sys, excess_inf_sup_of_on_compl₂ p.on_part p.on_kernel n₀ a₀, div_le_iff₀, le_div_iff₀,
    κ, pos] at a hi lo
  exact ⟨le_of_mul_le_mul_left (m.mul_share_le.trans a) p.price_pos, m.corank_le_unnormalisedHull.trans hi, lo⟩

theorem Serves.dist_value_sub (x : T.Serves X) (y : T.Serves Y) (e : 0 < ε) (small : ε ≤ 1 / 2) : ∀ᶠ n in hyperfilter ℕ, letI p := T.probe n;
    ∀ (U : Set Site) (N A Q N' A'), Disjoint p.sites U ∧ On U Q ∧ On Uᶜ N ∧ On Uᶜ A → On p.sitesᶜ N ∧ On p.sitesᶜ A ∧ On p.sitesᶜ N' ∧ On p.sitesᶜ A' →
    K.S.V.const Q → sys N A = X n → sys N' A' = Y n → N ⊓ Q ≤ N' → exc (N ⊓ Q ⊓ A) A' ≤ ε * exc N' A' → exc N' (A' ⊔ N ⊓ Q) ≤ ε * exc N' A' →
    exc N A * rk Q ≤ exc (N ⊓ Q) A' + ε * exc N' A' → exc N A * rk Q ≤ 2 * exc N' A' → letI ρ := exc (p.part ⊓ N') (p.value N' A')
      dist (p.part ⊓ N ⊓ Q ⊓ p.value N A) (p.part ⊓ N ⊓ Q ⊓ p.value N' A') ≤ 48 * ε * ρ ∧ ρ - exc (p.part ⊓ N ⊓ Q) (p.value N' A') ≤ 6 * ε * ρ := by
  filter_upwards [x.rational.over, y.rational.over, x.eventually_excess_value e, y.eventually_excess_value e, x.eventually_centreImageRankLeak_value e, y.excess_le_centreImageRankLeak e] with n x y exX exY leak unique
  have m := T.mass_pos n
  have mass := MovingFatPoint₂.mass.eq_1 T n
  generalize T.probe n = p at *
  intro U N A Q N' A' ⟨dis, q, n₁, a₁⟩ ⟨n₀, a₀, n', a'⟩ kq eX eY l d gen ρ two
  have κ := T.frame.isPad.unit_pos n; have := p.pos; have := T.small.weight_pos; have := rk_nonneg Q
  obtain ⟨kn, fa, pX⟩ : K.S.V.const N ∧ K.S.V.field A ∧ _ := Sys.over_sys.1 (eX ▸ x)
  obtain ⟨kn', fa', pY⟩ : K.S.V.const N' ∧ K.S.V.field A' ∧ _ := Sys.over_sys.1 (eY ▸ y)
  have k {Z} (z : K.S.V.const Z) := K.S.V.const.inf p.part_mem z
  have q₀ := Class.inf _ n₀ (On.compl q dis)
  have n₂ := Class.inf _ (On.compl p.on_part dis.symm) n₁
  have o : On Uᶜ (p.value N A) := On.mono (p.on_value n₁ a₁) (Set.union_subset dis.subset_compl_right subset_rfl)
  rw [← compl_compl U] at q
  have x : K.Moving _ _ _ := ⟨p.value_mem kn A, k kn, Class.sup _ p.kernel_mem fa, p.value_le kn A⟩
  have x' : K.Moving _ _ _ := ⟨K.S.V.field.inf x.part (K.S.V.le kq), K.S.V.const.inf (k kn) kq, Class.sup _ p.kernel_mem fa', inf_le_inf_right Q x.le⟩
  have le : p.part ⊓ N ⊓ Q ≤ p.part ⊓ N' := inf_assoc _ N Q ▸ inf_le_inf_left _ l
  have sub := (O.centreImageRankLeak_between B (u n) x' (k kn') le).1.trans (O.centreImageRankLeak_le_add_excess B _ x' x.kernel)
  have mul := O.centreImageRankLeak_mul B (u n) x kq (Class.bot _) o n₂ (Class.sup _ (On.compl p.on_kernel dis.symm) a₁) q (Class.bot _)
  have move := excess_kernel_left p.on_part p.on_kernel q₀ a₀ a'
  have e₁ := (abs_le.1 (exY N' A' _ eY n' a' q₀ (K.S.V.const.inf kn kq) l)).1
  have e₂ := abs_le.1 (exY N' A' _ eY n' a' n' kn' le_rfl)
  rw [← inf_assoc] at e₁ move
  rw [sup_bot_eq, excess_bot₂] at mul
  rw [move, mul] at sub
  have out : exc (p.value N A ⊓ Q) (p.value N' A') ≤ 10 * ε * T.mass n * exc N' A' := by
    have h := unique N' A' _ eY n' a' x'.part (x'.le.trans le)
    rw [mass] at h ⊢
    linear_combination h + 3 * O.weight B * T.frame.κ n * (sub + rk Q * leak N A eX n₀ a₀ + exc p.part p.kernel * (d + ε * two))
  have half : ε * T.mass n * exc N' A' ≤ 2 * ε * exc (p.part ⊓ N') (p.value N' A') := by linear_combination 2 * ε * (e₂.1 + T.mass n * exc N' A' * small)
  rw [exc_sup_eq_sub_of_le l] at gen
  refine ⟨?_, by linear_combination e₁ + e₂.2 + T.mass n * gen + 3 * half⟩
  have a := excess_inf_eq_mul_rk₂ n₂ o q
  rw [excess_eq_rank_sub_rank_inf₂ (p.part ⊓ N ⊓ Q)] at a e₁
  rw [dist_eq_two_mul_excess, excess_inf_right_of_le₂ inf_le_left]
  rw [inf_right_comm _ Q, inf_eq_right.2 x.le] at a ⊢
  linear_combination 2 * out + a + e₁ + rk Q * (abs_le.1 (exX N A N eX n₀ a₀ n₀ kn le_rfl)).2 + T.mass n * (ρ + ε * two) + 24 * half

theorem Line.eventually_trims (x : T.Line X) (y : T.Line Y) (h : (K.scaled u).Incl X Y) (e : 0 < ε) (small : ε ≤ 1 / 2) : ∀ᶠ n in hyperfilter ℕ, ∃ G H,
    letI r := T.frame.κ n * exc (T.probe n).part (T.probe n).kernel
    Trims K.S.V.const G (T.jets X n) ∧ Trims K.S.V.const H (T.jets Y n) ∧ Sys.Incl K.S.V.const (54 * ε) G H ∧
      |G.size / (r * (X n).rank) - T.vol X| ≤ (1 + T.vol X) * ε ∧ |H.size / (r * (Y n).rank) - T.vol Y| ≤ (5 + 4 * T.vol X + T.vol Y) * ε := by
  filter_upwards [h ε e, x.rational.over, y.rational.over, x.relations e, y.relations e, x.dist_value_sub y.toServes e small] with n h x y relX relY value
  have v : 0 ≤ T.vol X := Varieties.Growth.vol_nonneg (.cls _)
  have v' : 0 ≤ T.vol Y := Varieties.Growth.vol_nonneg (.cls _)
  unfold jets
  generalize T.probe n = p, T.vol X = vX, T.vol Y = vY at *
  have κ := T.frame.isPad.unit_pos n; have := p.pos
  obtain ⟨U, N, A, Q, N', A', ⟨cu, on⟩, off, kq, z, eX, eY, l, near, gen⟩ := exists_incl_off h p.countable
  obtain ⟨kn, fa, pX⟩ : K.S.V.const N ∧ K.S.V.field A ∧ _ := Sys.over_sys.1 (eX ▸ x)
  obtain ⟨kn', fa', pY⟩ : K.S.V.const N' ∧ K.S.V.field A' ∧ _ := Sys.over_sys.1 (eY ▸ y)
  rw [← eY, Sys.rank_sys] at near gen
  rw [dist_inf_eq] at near
  specialize value U N A Q N' A' on off kq eX eY l ((le_add_of_nonneg_right (exc_nonneg ..)).trans near) gen
  obtain ⟨⟨dis, q, n₁, a₁⟩, n₀, a₀, n', a'⟩ := And.intro on off
  have q₀ := Class.inf _ n₀ (On.compl q dis)
  have n₂ := Class.inf _ (On.compl p.on_part dis.symm) n₁
  have a₂ := Class.sup _ (On.compl p.on_kernel dis.symm) a₁
  rw [← compl_compl U] at q
  have d' := (le_add_of_nonneg_left (exc_nonneg ..)).trans near
  have ρ := (excess_le_add_inf₂ (N ⊓ Q) A A').trans (add_le_add le_rfl d')
  rw [excess_inf_eq_mul_rk₂ n₁ a₁ q] at ρ
  have two : exc N A * rk Q ≤ 2 * exc N' A' := by linear_combination ρ + excess_mono₃ l (le_refl A') + exc N' A' * small + pY.le / 2
  obtain ⟨dist, share⟩ := value ρ two
  have := rk_nonneg Q
  have R := isMinimiser (K.S.V.const.inf p.part_mem kn) p.price_pos.le (p.kernel ⊔ A)
  have R' := isMinimiser (K.S.V.const.inf p.part_mem kn') p.price_pos.le (p.kernel ⊔ A')
  have r : On Uᶜ (minimiser K.S.V.const p.price (p.part ⊓ N) (p.kernel ⊔ A)) := on_minimiser p.price_pos.le n₂ a₂
  generalize minimiser _ _ (p.part ⊓ N) _ = J at R r
  generalize minimiser _ _ (p.part ⊓ N') _ = J' at R'
  have rel {N A J} (n : K.S.V.const N) (R : IsMinimiser K.S.V.const p.price (p.part ⊓ N) (p.kernel ⊔ A) J) : J ≤ p.value N A :=
    le_inf (R.le.trans inf_le_left) (le_sup_of_le_right (R.le_minimiser.trans
      (minimiser_mono R.source (K.S.V.const.inf p.source_mem n) R.nonneg le_rfl (inf_le_inf_right _ p.part_le) le_rfl)))
  obtain ⟨s, hi, lo⟩ := relX N A J eX n₀ a₀ R
  obtain ⟨s', hi', lo'⟩ := relY N' A' J' eY n' a' R'
  have old {Z : (Fun K.k).Sub Unit} (z : K.S.V.const Z) := K.S.V.rich.swaps_iff_le_exchangeable.1 K.S.V.swaps (K.S.V.le z)
  obtain ⟨C, kc, c, sum, rank⟩ : ∃ C, K.S.V.const C ∧ On Uᶜ C ∧ C ⊔ J = p.part ⊓ N ∧ rk C = exc (p.part ⊓ N) J := by
    obtain ⟨C, kc, c, i⟩ := K.S.V.rich.exists_isCompl_off (old R.mem) cu r
    have e : (p.part ⊓ N) ⊓ C ⊔ J = p.part ⊓ N := by rw [inf_sup_assoc_of_le _ R.le, i.symm.sup_eq_top, inf_top_eq]
    refine ⟨_, K.S.V.const.inf R.source kc, Class.inf _ n₂ c, e, ?_⟩
    conv_rhs => rw [← e, excess_sup_eq_add₅, excess_self₃, sup_idem, excess_eq_rank_sub_rank_inf₂, inf_assoc _ C, i.symm.inf_eq_bot]
    simp [rk_bot]
  have le : C ⊓ Q ≤ p.part ⊓ N ⊓ Q := inf_le_inf_right _ (sum ▸ le_sup_left)
  have le' : p.part ⊓ N ⊓ Q ≤ p.part ⊓ N' := inf_assoc _ N Q ▸ inf_le_inf_left _ l
  have kC := K.S.V.const.inf kc kq
  have kM := K.S.V.const.inf R.source kq
  obtain ⟨D, kd, -, -, sum', rank'⟩ := K.S.V.rich.exists_compl_in (old (Class.sup _ R'.mem kC)) R'.source
  rw [inf_eq_left.2 (sup_le R'.le (le.trans le')), sup_assoc, sup_comm] at sum'
  have tX : Trims K.S.V.const (sys C (p.value N A)) (sys (p.part ⊓ N) (p.value N A)) := ⟨_, _, _, kc, R.mem, rel kn R, rfl, by rw [sum]⟩
  have tY : Trims K.S.V.const (sys (C ⊓ Q ⊔ D) (p.value N' A')) (sys (p.part ⊓ N') (p.value N' A')) := ⟨_, _, _, Class.sup _ kC kd, R'.mem, rel kn' R', rfl, by rw [sum']⟩
  rw [← eX, ← eY, p.jets_sys kn n₀ a₀, p.jets_sys kn' n' a']
  have move := inf_assoc p.part N Q ▸ excess_kernel_left p.on_part p.on_kernel q₀ a' a₀
  refine ⟨_, _, tX, tY, ?_, ?_, ?_⟩
  · have o : On Uᶜ (p.value N A) := On.mono (p.on_value n₁ a₁) (Set.union_subset dis.subset_compl_right subset_rfl)
    have rX := tX.rank_eq; have rY := tY.rank_eq
    rw [Sys.rank_sys, Sys.rank_sys] at rX rY
    refine .of_mul_const ?_ kq z
    rw [sys_mul c o q (Class.bot _), sup_bot_eq]
    rw [dist_inf_eq] at dist
    have a := excess_mono₃ (inf_le_inf_right (p.value N A) le) (le_refl (p.value N' A'))
    have b := excess_mono₃ (inf_le_inf_right (p.value N' A') le) (le_refl (p.value N A))
    refine Sys.incl_sys le_sup_left (by rw [dist_inf_eq, rY]; linarith [mul_nonneg e.le (exc_nonneg (p.part ⊓ N') (p.value N' A'))]) ?_
    have g := excess_le_add_inf₂ (C ⊓ Q) (p.value N A) (p.value N' A')
    have g' := excess_le_add_inf₂ (p.part ⊓ N ⊓ Q) (p.value N' A') (p.value N A)
    rw [excess_inf_eq_mul_rk₂ c o q, rX] at g
    rw [excess_inf_eq_mul_rk₂ n₂ o q] at g'
    rw [rY]
    linear_combination g + g' + b + dist + share
  · have := lo.trans (rawHull_le (by positivity) R.mem)
    rw [Sys.size_sys, Sys.rank_sys, rank, abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor
    · linear_combination this + vX * T.frame.κ n * s
    · linear_combination hi + ε * T.frame.κ n * exc p.part p.kernel * exc N A * v
  have low := lo'.trans (rawHull_le (by positivity) R'.mem)
  rw [Sys.size_sys, Sys.rank_sys, abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor
  · have := sum' ▸ excess_sup_le₂ (C ⊓ Q ⊔ D) J' J'
    linear_combination low + vY * T.frame.κ n * s' + this + excess_self₃ J' + excess_le_rk₂ (C ⊓ Q ⊔ D) J' +
      4 * ε * T.frame.κ n * exc p.part p.kernel * exc N' A' * (v + zero_le_one' ℝ)
  have meet := rawHull_le (N := p.part ⊓ N ⊓ Q) (A := p.kernel ⊔ A) (mul_nonneg v κ.le) (Class.sup _ (K.S.V.const.inf kC R'.mem) (K.S.V.const.inf R.mem kq))
  rw [unnormalisedHull_inf_const (S := Uᶜ) K.S.V.rich (by positivity) R.source kq n₂ a₂ q] at meet
  have a := excess_sup_right_le (C ⊓ Q) (C ⊓ Q ⊓ J') (J ⊓ Q)
  rw [← (On.indep_compl c q).sup_inf (On.indep_compl r q), sum, excess_self_inf₃] at a
  have b := (excess_le_add_inf₂ (C ⊓ Q ⊓ J') (p.kernel ⊔ A) (p.kernel ⊔ A')).trans
    (add_le_add ((excess_mono₃ inf_le_right le_rfl).trans s') ((excess_mono₃ (inf_le_inf_right _ (inf_le_left.trans le)) le_rfl).trans move.le))
  rw [exc_sup_eq_sub_of_le (le.trans le')] at rank'
  linear_combination rk_sup_le (C ⊓ Q) D + rank' + hi' + (On.indep_compl c q).rk_inf + meet + a + rk Q * (rank + hi + lo) +
    vX * T.frame.κ n * (excess_sup_le₂ (C ⊓ Q ⊓ J') (J ⊓ Q) (p.kernel ⊔ A) + b + exc p.part p.kernel * d' +
      excess_inf_eq_mul_rk₂ r a₂ q + rk Q * s) + ε * T.frame.κ n * exc p.part p.kernel * ((2 + vX) * two + exc N' A' * v')

end MovingFatPoint₂
end RankTwoForms
