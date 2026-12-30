import Gln.GaussianModel.RankTwo.Multipliers.Jets.ErrorComparison
import Gln.GaussianModel.RankTwo.Multipliers.Jets.LineBundleJets
import Gln.GaussianModel.RankTwo.Multipliers.Nagata.ConditionCount

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Lin.Sub Filter Topology SubsystemClass Hulls

variable {K L : Ground} {O : Origin K} {B B' B'' : Ball} {u : ℕ → ℕ} {T : MovingFatPoint₂ O B u} {X Y P : ℕ → Sys (Fun K.k)} {ε σ : ℝ} {α : Type} [Fintype α] {m : ℕ}
  {N A M D C : ℕ → (Fun K.k).Sub Unit}

theorem Origin.Copy.exists_moving {z : Centre K L} (b : O.Copy z B m) : ∃ H, K.S.V.field H ∧ On b.sites H ∧ Fun.const _ (z.value H) = b.ham ∧
    subsystemClassMk H b.source b.kernel = O.moving B m := by
  obtain ⟨g, h, v, w⟩ := subsystem_eq_iff.1 ((O.freeze_moving B m z).trans b.subsystem_eq.symm)
  have f := K.S.V.field.perm_mem g (O.moving_mem B m)
  rw [← SitedFieldEmbedding.map_perm] at h v w
  rw [← z.value.map_perm g (O.moving_mem B m)] at h
  refine ⟨_, f, ?_, h, by rw [← (Emb.eq_iff _).1 v, ← (Emb.eq_iff _).1 w, subsystemClassMk_perm, subsystemClassMk_part]⟩
  have := b.on_hamming
  rwa [← h, SitedFieldEmbedding.on_iff, ← SubField.incl_toLin f, ← PartialFieldEmb.toFEmb_apply, SitedFieldEmbedding.on_iff, ← K.S.V.field.incl.on_iff, SubField.incl_toLin f] at this

theorem Jets.exists_copies (O : Origin K) (z : α → Centre K L) (B) (m : α → ℕ) {R : Set Site} (r : R.Countable) : ∃ b : ∀ i, O.Copy (z i) B (m i),
    (∀ i, (b i).sites.Countable ∧ Disjoint R (b i).sites) ∧ Pairwise fun i j => Disjoint (b i).sites (b j).sites := by
  classical
  simp only [← Set.pairwise_univ, ← Finset.coe_univ]
  induction (Finset.univ : Finset α) using Finset.induction with
  | empty => choose b h using fun i => O.exists_copy (z i) B (m i) r; exact ⟨b, h, by simp⟩
  | insert i s new ih =>
    obtain ⟨b, h, p⟩ := ih
    obtain ⟨c, _, d⟩ := O.exists_copy (z i) B (m i) (r.union (Set.countable_iUnion fun i => (h i).1))
    rw [Set.disjoint_union_left, Set.disjoint_iUnion_left] at d
    refine ⟨Function.update b i c, fun j => ?_, fun j x k y ne => ?_⟩
    · obtain rfl | e := eq_or_ne j i <;> simp [*]
    obtain rfl | e := eq_or_ne j i
    · simpa [ne.symm] using (d.2 k).symm
    obtain rfl | e' := eq_or_ne k i
    · simpa [e] using d.2 j
    · simpa [e, e'] using p (by simpa [e] using x) (by simpa [e'] using y) ne

theorem Jets.over_terms (x : (K.scaled u).Rational X) (s : ∀ n, sys (N n) (A n) = X n) :
    ∀ᶠ n in hyperfilter ℕ, K.S.V.const (N n) ∧ K.S.V.field (A n) ∧ 0 < exc (N n) (A n) := x.over.mono fun n o => Sys.over_sys.1 (s n ▸ o)

namespace MovingFatPoint₂

theorem Line.error_hamming (y : T.Line Y) (x : (K.scaled u).Over X) (z : Centre K L) (m0 : 0 < m) (h : O.Small B'') (m' : B'.members = B.members)
    (m'' : B''.members = B.members) (r : B.radius + B''.radius ≤ B'.radius) (s : ∀ n, sys (N n) (A n) = Y n) (on : ∀ n, On (T.probe n).sitesᶜ (N n))
    (oa : ∀ n, On (T.probe n).sitesᶜ (A n)) (c : ∀ n, subsystemClassMk (C n) ((T.probe n).part ⊓ N n) ((T.probe n).kernel ⊔ A n) = O.moving B' (m * u n) * full (X n)) :
    O.error z B'' (m • u) (fun n => z.freeze (subsystemClassMk (C n) ((T.probe n).part ⊓ N n) ((T.probe n).value (N n) (A n)))) ≤ 0 := by
  choose H taylor eq using fun n => O.exists_isTaylor_eq (c n)
  rw [m'] at taylor
  obtain ⟨Λ, l⟩ := exists_gt (T.vol Y)
  have l0 := (Growth.vol_nonneg (.cls _)).trans_lt l
  have w0 := T.small.weight_pos
  have κ0 := T.frame.isPad.unit_pos
  have o := Jets.over_terms y.rational s
  let J : Taylor (O.prod B.members) (m • u) X := ⟨H, _, _, _, fun n => Λ * T.frame.κ n, tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ m0) T.top, x, .of_forall taylor,
    o.mono fun n o => isMinimiser (Class.inf _ (T.probe n).part_mem o.1) (mul_pos l0 (κ0 n)).le _⟩
  have rank (n) := excess_inf_sup_of_on_compl₂ (T.probe n).on_part (T.probe n).on_kernel (on n) (oa n)
  have unit (n) : J.unit n = Λ / O.weight B * (T.mass n * exc (N n) (A n)) := by simp only [Taylor.unit, J, rank, mass]; field_simp
  have j : K.S.V.family.Over fun n => sys (J.source n) ((T.probe n).value (N n) (A n)) := by
    filter_upwards [y.over_jets, o] with n j o; rwa [jets, ← s, Probe.jets_sys _ o.1 (on n) (oa n)] at j
  have mv : ∀ᶠ n in hyperfilter ℕ, K.Moving (C n) (J.source n) ((T.probe n).value (N n) (A n)) ∧ K.Moving (J.ker B'.radius n) (J.source n) ((T.probe n).value (N n) (A n)) := by
    filter_upwards [x, j, J.isMinimiser] with n x j r
    have ⟨a, b, _, c⟩ := (O.moving_of_eq _ _ x (c n)).1
    have f := (Sys.over_sys.1 j).2.1
    exact ⟨⟨a, b, f, c⟩, .sup (by rw [← eq] at a c; exact ⟨a, b, f, c⟩) (.of_const r.mem b f r.le)⟩
  refine (O.error_mono z _ _ ?_ ?_ ?_).trans_eq (J.error_ker (C := Λ / O.weight B * 2) h z m''.ge B.pos.le r j ?_ fun ε e => ?_)
  · filter_upwards [mv, j] with n m j; rw [z.freeze_subsystemClassMk m.1.part]; exact m.1.isOver z (Sys.over_sys.1 j).2.2
  · filter_upwards [mv, j] with n m j; rw [z.freeze_subsystemClassMk m.2.part]; exact m.2.isOver z (Sys.over_sys.1 j).2.2
  · filter_upwards [mv] with n m
    rw [z.freeze_subsystemClassMk m.1.part, z.freeze_subsystemClassMk m.2.part]
    exact subsystemClassMk_le ((Fun.const _).mono (z.value.mono m.1.part m.2.part ((eq n).ge.trans le_sup_left)))
  · filter_upwards [y.corank one_half_pos] with n k
    linear_combination unit n + Λ / O.weight B * 2 * (k _ _ (s n) (on n) (oa n)).1
  have d : 0 < ε * (Λ / O.weight B) / 7 := by positivity
  filter_upwards [x, J.isMinimiser, y.excess_le_centreImageRankLeak d, T.small.eventually_centreImageRankLeak_moving_mul_le T.top x d m0, T.small.mass T.top T.frame y.line (by simpa only [pow_one] using y.counts 1) l d]
    with n x r k lh mass
  have mh := (O.moving_of_eq B _ x (taylor n).subsystem_eq).1
  have mr := Ground.Moving.of_const r.mem mh.source mh.kernel r.le
  obtain ⟨H', eh⟩ := Jets.exists_part (N := J.source n) (A := J.kernel n) (X := O.moving B (u n) * full (T.frame.sys n * Y n)) (by
    rw [← sys_mul (T.probe n).on_part (T.probe n).on_kernel (on n) (oa n), T.eq, s, whole_mul, Origin.whole_moving, whole_full]; ac_rfl)
  have leak := (O.centreImageRankLeak_sup_le B (u n) mh mr).trans (add_le_add (lh _ _ _ (taylor n).subsystem_eq) ((O.centreImageRankLeak_le_excess_of_const B _ mr r.mem).trans (mass _ _ _ _ eh r).1))
  rw [rank] at leak
  refine (k _ _ _ (s n) (on n) (oa n) (mh.sup mr).part (mh.sup mr).le).trans ?_
  have := κ0 n
  rw [unit, MovingFatPoint₂.mass]
  linear_combination 3 * (O.weight B * T.frame.κ n) * leak

set_option maxHeartbeats 600000 in
theorem error_descent (x : T.Serves X) (y : T.Line (O.power B.members u ^ m * X)) (p : (K.scaled u).Rational P) (v : O.variation B u P < ε) {z : Centre K L} (m0 : 0 < m)
    (h : O.Small B'') (m' : B'.members = B.members) (m'' : B''.members = B.members) (r : B.radius + B''.radius ≤ B'.radius) (b : ∀ n, O.Copy z B' (m * u n))
    {S : ℕ → Set Site} {J : ℕ → (Fun L.k).Sub Unit} (s : ∀ n, sys (N n) (A n) = X n) (s' : ∀ n, sys (M n) (D n) = P n)
    (apart : ∀ n, letI U := (T.probe n).sites ∪ S n; Disjoint (T.probe n).sites (S n) ∧ Disjoint U (b n).sites ∧ On (S n) (N n) ∧ On (S n) (A n) ∧
      On (U ∪ (b n).sites)ᶜ (M n) ∧ On (U ∪ (b n).sites)ᶜ (D n) ∧ On (T.probe n).sitesᶜ (J n)) :
    letI σ := Fun.map z.emb
    letI R (n) := subsystemClassMk (J n) (σ (N n ⊓ M n) ⊓ σ (b n).source) (σ (A n ⊔ D n) ⊔ σ (b n).kernel)
    letI Z (n) := subsystemClassMk (σ (T.probe n).part ⊓ (b n).vanishing (σ (N n ⊓ M n)) (J n)) (σ ((T.probe n).part ⊓ (N n ⊓ (b n).trivial) ⊓ M n)) (σ ((T.probe n).value (N n) (A n) ⊔ D n))
    L.OverSub R → Tendsto (fun n => (R n).share) (hyperfilter ℕ) (𝓝 0) → L.OverSub Z ∧ O.error z B'' (m • u) Z ≤ 3 * ε := by
  intro oj sj
  simp only [← Hom.map_inf, ← Hom.map_sup, inf_right_comm (N _) (M _), sup_right_comm (A _) (D _)] at oj sj
  have sy (n) : sys (N n ⊓ (b n).source) (A n ⊔ (b n).kernel) = (O.power B.members u ^ m * X) n := by
    have ⟨_, _, a, a', _⟩ := apart n
    rw [← sys_mul_of_disjoint (by sites) a a' (b n).on_source (b n).on_kernel, s, (b n).sys_eq, m', pow_mul', mul_comm]; rfl
  have off (n) : On (T.probe n).sitesᶜ (N n ⊓ (b n).source) ∧ On (T.probe n).sitesᶜ (A n ⊔ (b n).kernel) ∧ On (T.probe n).sitesᶜ (N n ⊓ (b n).trivial) := by
    have ⟨_, _, _, _, _⟩ := apart n
    exact ⟨by sites [(b n).on_source], by sites [(b n).on_kernel], by sites [(b n).on_trivial]⟩
  have ox := Jets.over_terms x.rational s
  have oy := Jets.over_terms y.rational sy
  have op := Jets.over_terms p s'
  obtain ⟨W, w⟩ : ∃ W : ℕ → _, ∀ n, (T.probe n).part ⊓ (N n ⊓ (b n).source) = W n := ⟨_, fun _ => rfl⟩
  obtain ⟨Φ, φ⟩ : ∃ Φ : ℕ → _, ∀ n, (T.probe n).value (N n ⊓ (b n).source) (A n ⊔ (b n).kernel) = Φ n := ⟨_, fun _ => rfl⟩
  have inn (n) : letI U := (T.probe n).sites ∪ S n ∪ (b n).sites
      On U (W n) ∧ On U (Φ n) ∧ On U ((T.probe n).part ⊓ (N n ⊓ (b n).trivial)) ∧ On U ((T.probe n).value (N n) (A n)) := by
    have ⟨_, _, a, a', _⟩ := apart n
    rw [← w, ← φ]
    exact ⟨by sites [(b n).on_source, (T.probe n).on_part], Set.union_assoc .. ▸ Probe.on_value _ (by sites [(b n).on_source]) (by sites [(b n).on_kernel]),
      by sites [(b n).on_trivial, (T.probe n).on_part], On.inl (Probe.on_value _ a a')⟩
  have j : (K.scaled u).Rational fun n => sys (W n) (Φ n) :=
    y.rational_jets.congr (oy.mono fun n o => by rw [jets, ← sy, Probe.jets_sys _ o.1 (off n).1 (off n).2.1, w, φ])
  have big : (K.scaled u).Rational fun n => sys (W n ⊓ M n) (Φ n ⊔ D n) := (j.mul p).congr <| .of_forall fun n => by
    rw [← sys_mul (inn n).1 (inn n).2.1 (apart n).2.2.2.2.1 (apart n).2.2.2.2.2.1, s']; rfl
  choose H fh oh zh eh using fun n => (b n).exists_moving
  have c (n) : subsystemClassMk (H n ⊓ ((T.probe n).part ⊓ N n)) ((T.probe n).part ⊓ (N n ⊓ (b n).source)) ((T.probe n).kernel ⊔ (A n ⊔ (b n).kernel)) =
      O.moving B' (m * u n) * full ((T.frame.sys * O.power B.members u * X) n) := by
    have ⟨d, _, a, a', _⟩ := apart n
    have := (T.probe n).on_part
    rw [Pi.mul_apply, Pi.mul_apply, ← T.eq, ← s, sys_mul_of_disjoint d this (T.probe n).on_kernel a a', full_sys, ← eh,
      subsystemClassMk_mul (oh n) (b n).on_source (b n).on_kernel (by sites) (by sites) (by sites [(T.probe n).on_kernel])]
    congr 1 <;> ac_rfl
  have rest := (T.frame.line.mul (O.line_power T.top B.members)).over.mul x.rational.over
  have e₁ := y.error_hamming rest z m0 h m' m'' r sy (fun n => (off n).1) (fun n => (off n).2.1) c
  have frozen : ∀ᶠ n in hyperfilter ℕ, letI Z := z.freeze (subsystemClassMk (H n ⊓ ((T.probe n).part ⊓ N n)) (W n) (Φ n)); letI σ := Fun.map z.emb
      Z.Over L.S.V.const L.S.V.field ∧ Z * full (σ.sysMap (P n)) = subsystemClassMk ((b n).ham ⊓ σ ((T.probe n).part ⊓ N n) ⊓ σ (M n)) (σ (W n ⊓ M n)) (σ (Φ n ⊔ D n)) := by
    filter_upwards [rest, j.over, ox] with n o j ox
    have ⟨_, _, _, _, om, od, _⟩ := apart n
    have ⟨f, k, _, l⟩ := w n ▸ (O.moving_of_eq _ _ o (c n)).1
    have kn := Class.inf _ (T.probe n).part_mem ox.1
    rw [z.freeze_subsystemClassMk f]
    refine ⟨Ground.Moving.isOver ⟨f, k, (Sys.over_sys.1 j).2.1, l⟩ z (Sys.over_sys.1 j).2.2, ?_⟩
    rw [← s', SitedFieldEmbedding.sysMap_sys, full_sys, subsystemClassMk_mul (z.on_value f (by sites [oh n, (T.probe n).on_part])) (SitedFieldEmbedding.on _ (inn n).1) (SitedFieldEmbedding.on _ (inn n).2.1) (SitedFieldEmbedding.on _ om)
      (SitedFieldEmbedding.on _ om) (SitedFieldEmbedding.on _ od), z.value.map_inf (fh n) (K.S.V.le kn), Hom.map_inf, z.const_value kn, Hom.map_inf _ (W n), Hom.map_sup, zh]
  simp only [w, φ] at e₁
  rw [← O.error_mul_full z _ _ (P := fun n => (Fun.map z.emb).sysMap (P n)) (frozen.mono fun _ h => h.1) (Nagata.over_up z.toHom p.over), O.error_congr z _ _ (frozen.mono fun _ h => h.2)] at e₁
  have o₁ : L.OverSub _ := (frozen.and p.over).mono fun n h => h.1.2 ▸ h.1.1.mul (over_full.2 (Balls.over_map z.toHom h.2))
  have o₂ : L.OverSub fun n => subsystemClassMk (Fun.map z.emb (T.probe n).part ⊓ J n) (Fun.map z.emb (W n ⊓ M n)) (Fun.map z.emb (Φ n ⊔ D n)) := by
    filter_upwards [o₁, oj] with n o j
    exact o.of_le (Class.inf _ (Jets.const_map _ (T.probe n).part_mem) (over_subsystemClassMk.1 j).1) (by grw [(over_subsystemClassMk.1 j).2.1, ← w, ← Hom.map_inf, inf_assoc _ (_ ⊓ _)])
  have e₂ := le_of_tendsto_of_tendsto (O.tendsto_error z B'' (m • u) o₂) (sj.const_add (3 * ε)) <| by
    filter_upwards [o₂, oj, y.share_map z.toHom p v] with n o j k
    have ⟨_, _, _, _, _, _, oj⟩ := apart n
    have := k (S n ∪ (b n).sites) _ _ _ _ _ (sy n) (s' n) (by sites) (by sites [(b n).on_source]) (by sites [(b n).on_kernel]) (by sites) (by sites) oj
      (over_subsystemClassMk.1 j).1 (over_subsystemClassMk.1 j).2.1
    rw [w, φ] at this
    exact (Spot.share_le _ o).trans (sub_le_iff_le_add.1 (le_of_abs_le this))
  have lim {Q R : ℕ → (Fun K.k).Sub Unit} (q : ∀ n, On ((T.probe n).sites ∪ S n ∪ (b n).sites) (Q n)) (r : ∀ n, On ((T.probe n).sites ∪ S n ∪ (b n).sites) (R n))
      (t : Tendsto (fun n => exc (Q n) (R n) / (T.mass n * exc (N n ⊓ (b n).source) (A n ⊔ (b n).kernel))) (hyperfilter ℕ) (𝓝 1)) :
      Tendsto (fun n => exc (Q n ⊓ M n) (R n ⊔ D n) / (T.mass n * exc (N n ⊓ (b n).source) (A n ⊔ (b n).kernel) * exc (M n) (D n))) (hyperfilter ℕ) (𝓝 1) :=
    t.congr' (op.mono fun n o => by simp only [excess_inf_sup_of_on_compl₂ (q n) (r n) (apart n).2.2.2.2.1 (apart n).2.2.2.2.2.1, mul_div_mul_right _ _ o.2.2.ne'])
  have rank (n) {G} (g : On (b n).sites G) : exc (N n ⊓ G) (A n ⊔ (b n).kernel) = exc (N n) (A n) * exc G (b n).kernel := by
    have ⟨_, _, a, a', _⟩ := apart n
    exact excess_inf_sup_of_on_compl₂ a a' (by sites) (by sites [(b n).on_kernel])
  have t₀ := lim (fun n => (inn n).2.2.1) (fun n => (inn n).2.2.2) <| x.rank.congr' <| ox.mono fun n o => by
    have ⟨d, d', a, a', _⟩ := apart n
    simp only [rank n (b n).on_source]
    rw [jets, ← s, Probe.jets_sys _ o.1 (On.compl a d) (On.compl a' d), Sys.rank_sys, Sys.rank_sys, (b n).exc_source_kernel, ← inf_assoc,
      excess_inf_eq_mul_rk₂ (by sites [(T.probe n).on_part]) (Probe.on_value _ a a') (On.compl (b n).on_trivial d'), ← mul_assoc, mul_div_mul_right _ _ (b n).rk_pos.ne']
  have t₁ := y.tendsto_excess₂ (oy.mono fun n o => ⟨sy n, (off n).1, (off n).2.1, (off n).1, o.1, le_rfl, rfl⟩)
  have t₂ := y.tendsto_excess₂ (ox.mono fun n o => ⟨sy n, (off n).1, (off n).2.1, (off n).2.2, Class.inf _ o.1 (b n).const, inf_le_inf_left _ (b n).le, by
    rw [rank n (b n).on_source, rank n (b n).on_trivial, (b n).exc_source_kernel, (b n).exc_trivial_kernel]⟩)
  simp only [w, φ] at t₁ t₂
  have k : ∀ᶠ n in hyperfilter ℕ, letI Q := (T.probe n).part ⊓ (N n ⊓ (b n).trivial) ⊓ M n
      0 < T.mass n * exc (N n ⊓ (b n).source) (A n ⊔ (b n).kernel) * exc (M n) (D n) ∧ K.S.V.const Q ∧ Q ≤ W n ⊓ M n ∧ Q ⊓ ((T.probe n).value (N n) (A n) ⊔ D n) ≤ Φ n ⊔ D n := by
    filter_upwards [ox, oy, op] with n ox oy op
    have ⟨_, d, a, a', om, od, _⟩ := apart n
    have kg := Class.inf _ ox.1 (b n).const
    refine ⟨mul_pos (mul_pos (T.mass_pos n) oy.2.2) op.2.2, Class.inf _ (Class.inf _ (T.probe n).part_mem kg) op.1, by grw [← w, (b n).le], ?_⟩
    rw [kernel_inf_sup (inn n).2.2.1 (inn n).2.2.2 om od, ← φ]
    exact sup_le_sup ((le_trans (by order) (Probe.value_inf_le _ ox.1 (b n).const a a' (On.compl (b n).on_trivial d) _)).trans
      (Probe.value_mono _ kg oy.1 (inf_le_inf_left _ (b n).le) le_rfl)) (by order)
  refine (and_iff_left_of_imp fun o => ?_).2 ?_
  swap
  · filter_upwards [k, oj, ox, op, t₀.eventually_const_lt one_pos] with n k j ox op t
    have c := Jets.const_map z.toHom (Class.inf _ ox.1 op.1)
    exact over_subsystemClassMk.2 ⟨Class.inf _ (Jets.const_map _ (T.probe n).part_mem) (Class.inf _ (Class.inf _ c (Jets.const_map _ (b n).const))
      (Class.sup _ (Class.inf _ c (zh n ▸ Jets.const_const _)) (over_subsystemClassMk.1 j).1)), by simp only [Origin.Copy.vanishing, Hom.map_inf]; order, Jets.const_map _ k.2.1,
      Jets.field_map _ (Class.sup _ (Probe.value_mem _ ox.1 _) op.2.1), by rwa [Emb.excess_hom_eq, ← div_pos_iff_of_pos_right k.1]⟩
  refine (h.error_le_of_ranks z (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ m0) T.top) (Jets.rational_thick big T.top m0) k o t₀
    (lim (fun n => (inn n).2.2.1) (fun n => (inn n).2.1) t₂) (lim (fun n => (inn n).1) (fun n => (inn n).2.1) t₁)).trans ?_
  have le (n) : letI σ := Fun.map z.emb
      σ (T.probe n).part ⊓ (b n).vanishing (σ (N n ⊓ M n)) (J n) ≤ (b n).ham ⊓ σ ((T.probe n).part ⊓ N n) ⊓ σ (M n) ⊔ σ (T.probe n).part ⊓ J n := by
    have ⟨_, _, _, _, _, _, oj⟩ := apart n
    have op := (Fun.map z.emb).on (T.probe n).on_part
    refine (inf_le_inf_left _ inf_le_right).trans ?_
    rw [Indep.inf_sup (On.indep_compl op (Class.inf _ (SitedFieldEmbedding.on _ (by sites)) (On.compl (b n).on_hamming (by sites)))) (On.indep_compl op oj)]
    exact sup_le_sup_right (by simp only [Hom.map_inf]; order) _
  have o₃ : L.OverSub _ := (o₁.and o₂).mono fun _ h => h.1.sup h.2
  have := O.error_mono z B'' (m • u) ((o.and o₃).mono fun n h => h.2.of_le (over_subsystemClassMk.1 h.1).1 ((le n).trans (over_subsystemClassMk.1 h.2).2.1)) o₃ (.of_forall fun n => subsystemClassMk_le (le n))
  exact this.trans ((O.error_sup_le z _ _ o₁ o₂).trans (by linarith only [e₁, e₂]))

set_option maxHeartbeats 600000 in
theorem exists_descent (T : MovingFatPoint₂ O B u) (x : ∀ m : ℕ, T.Line (O.power B.members u ^ m * X)) (p : (K.scaled u).Rational P) (v : O.variation B u P < ε) {f : K.Hom L}
    {z : α → Centre K L} {l : α → ℕ} (b : ∀ i, (z i).toHom = f) (pos : ∀ i, 0 < l i) (g : O.Generates f z B' u l σ (X * P)) (h : O.Small B'') (m' : B'.members = B.members)
    (m'' : B''.members = B.members) (r : B''.radius + B.radius < B'.radius) : ∃ Z, L.OverSub Z ∧
    (∀ᶠ n in hyperfilter ℕ, (Z n).whole = (Fun.map f.emb).sysMap (T.jets X n * P n) ∧ σ - 3 * ε ≤ (Z n).share) ∧
    ∀ i, O.error (z i) B'' (l i • u) Z ≤ 3 * ε := by
  classical
  have x0 : T.Serves X := by simpa only [pow_zero, one_mul] using (x 0).toServes
  choose N A S cs ds on oa s using fun n => (X n).exists_off (T.probe n).countable
  choose M D U cu du om od s' using fun n => (P n).exists_off ((T.probe n).countable.union (cs n))
  choose c dc pair using fun n => Jets.exists_copies O z B' (l · * u n) (((T.probe n).countable.union (cs n)).union (cu n))
  have onm (n) : On (S n ∪ U n) (Fun.map f.emb (N n ⊓ M n)) := SitedFieldEmbedding.on _ (by sites [on n, om n])
  have oad (n) : On (S n ∪ U n) (Fun.map f.emb (A n ⊔ D n)) := SitedFieldEmbedding.on _ (by sites [oa n, od n])
  obtain ⟨J, oj, rel, share⟩ := g (fun n => Fun.map f.emb (N n ⊓ M n)) (fun n => Fun.map f.emb (A n ⊔ D n)) (fun i n => c n i)
    (fun n => by rw [← SitedFieldEmbedding.sysMap_sys, ← sys_mul_of_disjoint (by sites [du n]) (on n) (oa n) (om n) (od n), s, s']; rfl)
    (fun i n => ⟨On.compl (onm n) (by sites [(dc n i).2]), On.compl (oad n) (by sites [(dc n i).2])⟩) pair
  replace oj (i n) := oj i n _ (onm n) (oad n)
  have one (i) := error_descent x0 (x (l i)) p v (pos i) h m' m'' (by linarith) (c · i) (S := S) (J := J i) s s' (fun n => by
    have := ds n; have := du n; have := (dc n i).2
    exact ⟨ds n, by sites, on n, oa n, by sites [om n], by sites [od n], On.compl (oj i n) (by sites)⟩) (by simpa only [b i] using (rel i).1) (by simpa only [b i] using (rel i).2)
  simp only [b] at one
  let G (s : Finset α) (n) := s.inf fun i => (c n i).trivial
  have kg (s n) : K.S.V.const (G s n) := Class.finsetInf _ fun i _ => (c n i).const
  have og (s n) : On ((T.probe n).sites ∪ S n ∪ U n)ᶜ (G s n) := Class.finsetInf _ fun i _ => On.compl (c n i).on_trivial (dc n i).2
  have og' {s i} (h : i ∉ s) (n) : On (c n i).sitesᶜ (G s n) := Class.finsetInf _ fun j m => On.compl (c n j).on_trivial (pair n fun e => h (e ▸ m))
  have g0 (s n) : 0 < rk (G s n) := by
    induction s using Finset.induction with
    | empty => simp [G]
    | insert i s h ih => simpa only [G, Finset.inf_insert] using (mul_pos (c n i).rk_pos ih).trans_eq (On.indep_compl (c n i).on_trivial (og' h n)).rk_inf.symm
  have triv (s) : (K.scaled u).Over fun n => sys (G s n) ⊥ := .of_forall fun n => Sys.over_const (kg s n) (mt rk_eq_zero.2 (g0 s n).ne')
  have v' : O.variation B u (P * fun n => sys (G .univ n) ⊥) < ε := (O.variation_mul_le B u p.over (triv _)).trans_lt <| add_lt_of_lt_of_nonpos v <|
    O.variation_le_of_centreImageRankLeak B (triv _) <| .of_forall fun n => ⟨_, _, rfl, by
      simpa only [inf_bot_eq, zero_mul, excess_self₃] using O.centreImageRankLeak_le_excess_of_const B (u n) (.of_const (Class.bot _) (kg .univ n) (Class.bot _) bot_le) (Class.bot _)⟩
  let C (n) := Fun.map f.emb (N n ⊓ M n) ⊓ Finset.univ.inf fun i => (c n i).vanishing (Fun.map f.emb (N n ⊓ M n)) (J i n)
  have ci (n i) : C n ≤ (c n i).vanishing (Fun.map f.emb (N n ⊓ M n)) (J i n) := inf_le_of_right_le (Finset.inf_le (Finset.mem_univ i))
  have cg (s n) : C n ≤ Fun.map f.emb (G s n) := (Finset.le_inf fun i _ => (ci n i).trans (b i ▸ inf_le_of_left_le inf_le_right)).trans (Hom.map_finsetInf ..).ge
  let Z (n) := subsystemClassMk (Fun.map f.emb (T.probe n).part ⊓ C n) (Fun.map f.emb ((T.probe n).part ⊓ N n ⊓ (M n ⊓ G .univ n))) (Fun.map f.emb ((T.probe n).value (N n) (A n) ⊔ D n))
  have all : ∀ᶠ n in hyperfilter ℕ, ∃ Y : SubsystemClass _, (Y.Over L.S.V.const L.S.V.field ∧ Y.whole = (Fun.map f.emb).sysMap (T.jets X n * P n) ∧ σ - 3 * ε ≤ Y.share) ∧
      (Z n).Over L.S.V.const L.S.V.field ∧ ∀ ψ : L.S.AnySpot, ψ.spot.share Y = ψ.spot.share (Z n) := by
    filter_upwards [x0.rational.over, p.over, x0.over_jets, share, x0.share_map f (p.mul (Roofs.rational_const (triv _)).1) v', eventually_all.2 fun i => (rel i).1, triv .univ]
      with n ox op j share k rel triv
    have := ds n; have := du n; have := on n; have := oa n; have := om n; have := od n; have := og .univ n
    have ⟨kn, _, n0⟩ := Sys.over_sys.1 (s n ▸ ox)
    have ⟨km, _, m0⟩ := Sys.over_sys.1 (s' n ▸ op)
    have knm := Jets.const_map f (Class.inf _ kn km)
    have kc : L.S.V.const (C n) := Class.inf _ knm <| Class.finsetInf _ fun i _ => Class.inf _ (Class.inf _ knm (Jets.const_map _ (c n i).const))
      (Class.sup _ (Class.inf _ knm (over_subsystemClassMk.1 ((c n i).subsystem_eq ▸ (O.fixed_hamming ..).isOver)).1) (over_subsystemClassMk.1 (rel i)).1)
    have oc : On (T.probe n).sitesᶜ (C n) := by
      have o : On (T.probe n).sitesᶜ _ := On.compl (onm n) (by sites)
      refine Class.inf _ o (Class.finsetInf _ fun i _ => ?_)
      have := (dc n i).2
      exact Class.inf _ (Class.inf _ o (SitedFieldEmbedding.on _ (On.compl (c n i).on_trivial (by sites)))) (Class.sup _ (Class.inf _ o (On.compl (c n i).on_hamming (by sites))) (On.compl (oj i n) (by sites)))
    have le : C n ≤ Fun.map f.emb (N n ⊓ (M n ⊓ G .univ n)) := by rw [← inf_assoc, Hom.map_inf]; exact le_inf inf_le_left (cg _ n)
    have w : (Z n).whole = (Fun.map f.emb).sysMap (T.jets X n * P n * sys (G .univ n) ⊥) := by
      rw [jets, ← s, ← s', Probe.jets_sys _ kn (by sites) (by sites), mul_assoc, sys_mul (om n) (od n) (by sites) (Class.bot _), sup_bot_eq,
        sys_mul (by sites [(T.probe n).on_part]) (Probe.on_value _ (on n) (oa n)) (by sites) (by sites), SitedFieldEmbedding.sysMap_sys, whole_subsystemClassMk]
    have o : (Z n).Over L.S.V.const L.S.V.field := over_subsystemClassMk.2 ⟨Class.inf _ (Jets.const_map f (T.probe n).part_mem) kc, by rw [inf_assoc, Hom.map_inf]; exact inf_le_inf_left _ le,
      Sys.over_sys.1 (((whole_subsystemClassMk ..).symm.trans w).symm ▸ Balls.over_map f ((j.mul op).mul triv))⟩
    obtain ⟨Y, y, whole, sh, same⟩ := Jets.exists_cancel o (Balls.over_map f (j.mul op)) (Jets.const_map f (kg .univ n)) (by rw [w, map_mul, SitedFieldEmbedding.sysMap_sys]; simp)
    refine ⟨Y, ⟨y, whole, sh ▸ ?_⟩, o, same⟩
    replace k := (abs_le.1 (k (S n) _ _ (M n ⊓ G .univ n) (D n) _ (s n) (by rw [Pi.mul_apply, ← s', sys_mul (om n) (od n) (by sites) (Class.bot _), sup_bot_eq]) (ds n) (on n) (oa n)
      (by sites) (by sites) oc kc le)).1
    suffices σ ≤ (subsystemClassMk (C n) (Fun.map f.emb (N n ⊓ (M n ⊓ G .univ n))) (Fun.map f.emb (A n ⊔ D n))).share by linarith only [this, k]
    have rg (s) : ∏ i ∈ s, rk (c n i).trivial = rk (G s n) := by
      induction s using Finset.induction with
      | empty => simp [G]
      | insert i s h ih => rw [Finset.prod_insert h, ih, ← (On.indep_compl (c n i).on_trivial (og' h n)).rk_inf]; simp only [G, Finset.inf_insert]
    rw [Emb.excess_hom_eq, rg] at share
    rwa [share_subsys, Emb.excess_hom_eq, ← inf_assoc, excess_inf_eq_mul_rk₂ (S := S n ∪ U n) (N := N n ⊓ M n) (by sites) (by sites) (by sites), le_div_iff₀]
    exact mul_pos ((mul_pos n0 m0).trans_eq (excess_inf_sup_of_on_compl₂ (on n) (oa n) (by sites) (by sites)).symm) (g0 _ n)
  obtain ⟨Y, y⟩ := all.choice
  have oy : L.OverSub Y := y.mono fun _ h => h.1.1
  refine ⟨Y, oy, y.mono fun _ h => h.1.2, fun i => (le_of_tendsto_of_tendsto (O.tendsto_error _ _ _ oy) (O.tendsto_error _ _ _ (one i).1) ?_).trans (one i).2⟩
  filter_upwards [y, (one i).1, triv {i}ᶜ] with n ⟨_, oz, same⟩ o triv
  replace triv := Balls.over_map f triv
  refine ((same _).trans_le (Spot.share_mono _ oz (o.mul (over_full.2 triv)) ?_)).trans_eq (Spot.share_mul_full _ o triv)
  have off : On ((T.probe n).sites ∪ S n ∪ U n ∪ (c n i).sites)ᶜ (G {i}ᶜ n) := Set.compl_union .. ▸ On.inter (og _ n) (og' (by simp) n)
  have e : G .univ n = (c n i).trivial ⊓ G {i}ᶜ n := by simp only [G, ← Finset.insert_compl_self i, Finset.inf_insert]
  have := (T.probe n).on_part; have := on n; have := om n; have := od n; have := (c n i).on_trivial
  rw [SitedFieldEmbedding.sysMap_sys, full_sys, subsystemClassMk_mul ?_ (SitedFieldEmbedding.on _ (by sites)) (SitedFieldEmbedding.on _ (by sites [(T.probe n).on_value (on n) (oa n)])) (SitedFieldEmbedding.on _ off) (SitedFieldEmbedding.on _ off)
    (SitedFieldEmbedding.on _ (Class.bot _)), ← Hom.map_inf, ← Hom.map_sup, sup_bot_eq]
  · convert subsystemClassMk_le (le_inf (inf_le_inf_left _ (ci n i)) (inf_le_of_right_le (cg {i}ᶜ n))) using 3
    rw [e]; ac_rfl
  · have o : On ((T.probe n).sites ∪ S n ∪ U n ∪ (c n i).sites) _ := On.mono (onm n) (by sites)
    exact Class.inf _ (SitedFieldEmbedding.on _ (by sites)) (Class.inf _ (Class.inf _ o (SitedFieldEmbedding.on _ (by sites))) (Class.sup _ (Class.inf _ o (On.inr (c n i).on_hamming)) (On.mono (oj i n) (by sites))))

end MovingFatPoint₂
end RankTwoForms
