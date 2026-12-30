import Gln.GaussianModel.RankTwo.Square.ModerateSize.Kernels
import Gln.GaussianModel.RankTwo.Square.ModerateSize.Gluing.SeparatedNet
import Gln.GaussianModel.RankTwo.Square.Kernels.TriangleRule
import Gln.GaussianModel.MaassForms.RichFields.Complement

noncomputable section
namespace RankTwoForms.Square.Moderate.Glue
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Maass Lin.Sub Filter Topology Set Real

variable {L : Lin} [World L] {ι : Type} [Finite ι]

theorem exists_cut [HasCopies L] (U : L.Sub ι) {S : Set (L.Sub ι)} (c : IsCompact S) {r η : ℝ} (p : 0 ≤ r) (e : 0 < η) :
    ∃ G, Neutral G ∧ rk (U ⊓ G) ≤ r ∧ ∀ K ∈ S, min r (exc U K) - η ≤ exc (U ⊓ G) K := by
  obtain ⟨s, -, f, net⟩ := c.finite_cover_balls (half_pos e)
  have := f.to_subtype
  have r0 := le_min p (rk_nonneg U)
  obtain ⟨G, n, -, g, k⟩ := (Integers.rich (L := L) le_rfl).exists_general (Y := fun a : Option s => a.elim U (U ⊓ ·.1)) (N := ⊤)
    (t := Nat.card ι - rk U + min r (rk U)) (fun _ => exchangeable_of_constants_le le_rfl _) (Class.top _) (by linarith [rk_le_card U])
    (by rw [rk_top]; linarith [min_le_right r (rk U)])
  simp only [excess_eq_rank_sub_rank_inf₂, top_inf_eq, rk_top, inf_comm G] at k
  have u := k none; dsimp at u
  refine ⟨G, n, by grind, fun K m => ?_⟩
  obtain ⟨K', m, d⟩ := mem_iUnion₂.1 (net m)
  have v := k (some ⟨K', m⟩); dsimp at v
  have a := excess_triangle₄ U K' K; have b := excess_triangle₄ (U ⊓ G) K K'
  rw [Metric.mem_ball, dist_eq_excess_add_excess] at d; rw [excess_eq_rank_sub_rank_inf₂ U K'] at a; rw [excess_eq_rank_sub_rank_inf₂ _ K', inf_right_comm] at b
  have := exc_nonneg K K'; have := exc_nonneg K' K; have := rk_nonneg (U ⊓ K')
  grind

variable [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {F : Q.Factor} {P : SubField L} {U V : L.Sub ι}
  {θ ε η ℓ h : ℝ} {ξ : Posn}

theorem eventually_le_far (f : Fits F ℓ h) (t : 0 < θ) (e : 0 < η) (ξ : Posn) (U : L.Sub ι) :
    ∀ᶠ x in Q.regular, F.jets (strip ξ ℓ h) U ⊥ ≤ F.far x θ (strip (ξ + x.1.frob) ℓ h) U ⊥ + η := by
  have ⟨l, p, _⟩ := f; have := F.width_pos
  have e : 0 < η * (ℓ * h) / F.width / 2 := by positivity
  obtain ⟨δ, small, d, le⟩ := ((((continuous_const_mul (Nat.card ι * (2 * ℓ * exp (-ξ.1) * F.width⁻¹))).tendsto' 0 0 (mul_zero _)).eventually_le_const
    e).filter_mono nhdsWithin_le_nhds |>.and (Ioc_mem_nhdsGT t)).exists
  filter_upwards [Q.eventually_regular, (lim_const Q d U ((F.K (strip ξ ℓ h)).pow ι)).eventually_const_le (sub_lt_self _ e)] with x r i
  grw [excess_triangle₄ (Q.red x δ U) (Q.red x δ ((F.K (strip (ξ + x.1.frob) ℓ h)).pow ι)), ← r.reductionRankModulo_eq d U, Q.reductionRankModulo_mono_depth _ _ le, Lax.map_pow, Lax.map_pow,
    excess_pow, excess_le_dist₂ (Q.red x δ _), dist_red_K F r l.le p.le d, ← mul_assoc _ _ δ, small, sub_le_iff_le_add] at i
  simp only [Factor.jets, Factor.far, mass_strip l.le, bot_sup_eq]
  grw [i]; exact le_of_eq (by field)

variable [Q.Taylor]

theorem taylor_values (f : Fits F ℓ h) (c : Cancel F.sites ⊥ (F.T (ℓ * h))) (n : c.In Neutral) (off : On c.newᶜ U) {A : Posn → L.Sub ι} (a : Q.IsFn P A)
    (b : Q.IsFn P (values c U)) (o : ∀ t, On (F.sites ∪ c.new)ᶜ (A t)) (t : 0 < θ) (z : 0 ≤ ξ.1) (le : U ≤ V ⊔ (F.K (strip ξ ℓ (θ + h))).pow ι)
    (v : ∀ᶠ t in Posn.atTop, F.jets (strip t ℓ h) V (A t) ≤ ε) (few : rk U ≤ ℓ * h / F.width * grk A) (fills : grk A - η ≤ F.jets (strip ξ ℓ h) U ⊥) :
    Q.taylor θ ξ (values c U) A + Q.taylor θ ξ A (values c U) ≤ 2 * ε + 3 * η := by
  have ⟨l, p, _⟩ := f; have w := F.width_pos
  refine le_of_forall_pos_le_add fun δ d => le_of_tendsto ((lim_reductionRankModulo b a t ξ).add (lim_reductionRankModulo a b t ξ)) ?_
  have e : 0 < δ / 8 := by positivity
  filter_upwards [Q.eventually_regular, eventually_le_far f t e ξ U, (lim_leg Q ξ).eventually v, (tendsto_rk_grk a ξ).eventually_le_const (lt_add_of_pos_right _ e),
    ((f.tendsto_loss t ξ).const_mul (F.width / (ℓ * h) * Nat.card ι)).eventually_le_const ((mul_zero _).trans_lt e),
    (((Q.tendsto_loss (P := ⊤) (X := V) (Y := (F.K (strip ξ ℓ (θ + h))).pow ι) (by simp) (by simp) t).mono_left inf_le_left).const_mul
      (F.width / (ℓ * h))).eventually_le_const ((mul_zero _).trans_lt e)] with x r far v rank l1 l2
  have k : Q.reductionRankModulo x θ ((F.K (strip ξ ℓ (θ + h))).pow ι) (A (ξ + x.1.frob) ⊔ (F.K (strip (ξ + x.1.frob) ℓ h)).pow ι) ≤ 0 := by
    grw [← le_sup_right, reductionRankModulo_pow, Q.reductionRankModulo_mono_depth _ _ (le_mul_of_one_le_right t.le (one_le_exp z)), reductionRankModulo_enlargedScale F r.pos p.le t.le, mul_zero]
  have i : F.far x θ (strip (ξ + x.1.frob) ℓ h) U (A (ξ + x.1.frob)) ≤ ε + δ / 8 := by
    grw [← v, ← l2, ← F.far_le_jets (x := x) (θ := θ) (by profile), Factor.far, Factor.far, mass_strip l.le, le, reductionRankModulo_sup_le, k]
    exact le_of_eq (by ring)
  have j : F.jets (strip (ξ + x.1.frob) ℓ h) U ⊥ ≤ grk A := by grw [Factor.jets, mass_strip l.le, excess_le_rk₂, few]; field_simp; rfl
  have s := f.exc_values_eq_jets_strip c off (Class.bot _) (ξ + x.1.frob)
  rw [Q.reductionRankModulo_swap (values c U _) (A _) r.pos t]; rw [excess_bot₂] at s
  linarith [abs_le.1 (f.reductionRankModulo_values c r n t off (o (ξ + x.1.frob)) (ξ + x.1.frob)),
    F.far_le_jets (x := x) (θ := θ) (φ := strip (ξ + x.1.frob) ℓ h) (by profile) U ⊥]

def balls {s : Finset Posn} (t : Finset s) (r θ : ℝ) : Posn → ℝ := (⋃ b ∈ t, Metric.ball b.1 r).indicator fun _ => θ

theorem profile_balls {s : Finset Posn} (t : Finset s) (r) (p : 0 ≤ θ) : Profile (balls t r θ) :=
  (openProfile_indicator (isOpen_biUnion fun _ _ => Metric.isOpen_ball) ((Bornology.isBounded_biUnion_finset _).2 fun _ _ => Metric.isBounded_ball) p).profile

variable {s : Finset Posn} {H : ℝ} {a b : s}

abbrev gap (H θ : ℝ) (a : s) : Posn → ℝ := balls {b | 4 * H⁻¹ ≤ dist a b} (2 * H⁻¹) θ

theorem testSites_subset (d : dist ξ a < H⁻¹) : boxAt ξ (volOf H⁻¹) ⊆ Metric.ball a.1 (2 * H⁻¹) :=
  boxAt_subset_closedBall.trans (Metric.closedBall_subset_ball' (by rw [sideOf_volOf (dist_nonneg.trans d.le)]; linarith))

theorem gap_inf (t : 0 ≤ θ) (p : 0 ≤ h) (d : dist ξ a < H⁻¹) : gap H θ a ⊓ strip ξ (volOf H⁻¹) h = 0 := funext fun σ => by
  by_cases m : σ ∈ boxAt ξ (volOf H⁻¹)
  · rw [Pi.inf_apply, strip_of_mem m, gap, balls, indicator_of_notMem]; simpa
    exact fun k => let ⟨b, far, k⟩ := mem_iUnion₂.1 k
      (Metric.ball_disjoint_ball (x := a.1) (y := b.1) (ε := 2 * H⁻¹) (le_trans (by linarith) (Finset.mem_filter.1 far).2)).notMem_of_mem_left (testSites_subset d m) k
  · simpa only [Pi.inf_apply, strip_of_notMem m, Pi.zero_apply, inf_eq_right] using (profile_balls _ _ t).nonneg σ

theorem le_gap (t : 0 ≤ θ) (d : dist ξ a < H⁻¹) (far : 4 * H⁻¹ ≤ dist b a) : strip ξ (volOf H⁻¹) θ ≤ gap H θ b :=
  indicator_le_indicator_of_subset (subset_iUnion₂_of_subset a (by simpa) (testSites_subset d)) fun _ => t

theorem Net.mass_gap (n : Net H s) (t : 0 ≤ θ) (l : 2 ≤ H) : mass (gap H θ a) ≤ 4 * θ := by
  refine (mass_mono (profile_balls _ _ t) (profile_strip (ξ := (-1, 0)) t) (indicator_le_indicator_of_subset (iUnion₂_subset fun b _ σ m => ?_) fun _ => t)).trans_eq
    (mass_strip zero_le_four)
  have := abs_lt.1 ((Posn.abs_fst_le _).trans_lt (mem_ball_iff_norm.1 m)); rw [Prod.fst_sub] at this
  rw [boxAt_eq (by simp)]; constructor <;> dsimp only <;> linarith [(n.mem b).1, (n.mem b).2, inv_anti₀ two_pos l]

variable (Q) [Q.Kernels]

omit [Q.Taylor] in
theorem exists_ht_balls : ∃ c > 0, ∀ (F : Q.Factor) {θ H : ℝ} {s} (t : Finset (s : Finset Posn)), Net H s → θ ∈ Icc 0 H → 1 ≤ F.width → 8 ≤ H →
    Bdl (F.K (balls t (2 * H⁻¹) θ)) ∧ ht (F.K (balls t (2 * H⁻¹) θ)) ≤ t.card * ((exp 1 * H + c * H ^ 2) * exp 2) := by
  refine (exists_ht_strip Q).imp fun c ⟨p, k⟩ => ⟨p, fun F θ H s t n ⟨z, g⟩ w eight => ?_⟩
  have l : 0 < H⁻¹ := by positivity
  have := inv_anti₀ (by simp) eight
  classical induction t using Finset.induction with
  | empty => rw [show balls (∅ : Finset s) _ θ = 0 by simp [balls, Pi.zero_def], F.K_zero]; exact ⟨Class.top _, by simp⟩
  | insert a t new i =>
    have e : balls (insert a t) (2 * H⁻¹) θ = strip (a.1 - (2 * H⁻¹, 0)) (volOf (2 * (2 * H⁻¹))) θ ⊔ balls t (2 * H⁻¹) θ := by
      rw [strip, boxAt_volOf _ (by positivity) (by linarith), balls, Finset.set_biUnion_insert, balls]; generalize ⋃ b ∈ t, Metric.ball b.1 _ = S
      ext σ; simp only [Pi.sup_apply, indicator, mem_union]; grind only [= max_def]
    obtain ⟨b, h⟩ := k F (a.1 - (2 * H⁻¹, 0)) (volOf (2 * (2 * H⁻¹))) θ (volOf_nonneg (by positivity))
      ((volOf_le (by positivity)).trans (by linarith)) z
    grw [inv_le_one_of_one_le₀ w, mul_one, show (a.1 - (2 * H⁻¹, 0) : Posn).1 ≤ 2 by rw [Prod.fst_sub]; linarith [(n.mem a).2]] at h
    rw [e, F.K_sup (by profile) (profile_balls _ _ z), Finset.card_insert_of_notMem new, Nat.cast_succ, add_one_mul, add_comm (t.card * _ : ℝ)]
    exact ⟨Class.inf _ b i.1, (ht_inf_le b i.1).trans (add_le_add (h.trans (by gcongr)) i.2)⟩

variable [Q.FarImages] [Q.Interpolation] [HasCopies L]

theorem exists_patch : ∃ C : ℕ, ∀ {ι : Type} [Finite ι] {P} {s : Finset Posn} {A : s → Posn → L.Sub ι} {r ε θ H : ℝ}, Θ.field ≤ P → Net H s →
    (∀ a, Q.Sized P ε H (A a)) → (∀ a, grk (A a) = r) → (∀ a b, dist b a < 4 * H⁻¹ → ∀ᶠ t in Posn.atTop, dist (A b t) (A a t) ≤ ε) →
    Nat.card ι + 2 ≤ H → H⁻¹ ≤ ε → 0 < θ → 6 * θ + 8 ≤ H → ∃ B, (∀ t, P (B t)) ∧ Q.Sized P ε (H ^ C) B ∧
      ∀ (ξ : Posn) (a : s), 0 ≤ ξ.1 → dist ξ a < H⁻¹ → Q.taylor θ ξ B (A a) + Q.taylor θ ξ (A a) B ≤ (8 * overlap + 6) * ε := by
  obtain ⟨C, sections⟩ := Interpolation.out (Q := Q)
  obtain ⟨D, sized⟩ := Sized.values Q
  obtain ⟨b, pb, hb⟩ := exists_ht_balls Q
  let m (H : ℝ) := H ^ (C + 1) + H * ((2 * (2 * (2 * H) + 1)) ^ boxDim * ((exp 1 * H + b * H ^ 2) * exp 2))
  let M (H : ℝ) := (2 * (2 * (2 * H) + 1)) ^ boxDim * m H
  refine (exists_pow (fun H => (M H + (H ^ (C + 1) + 1) + H ^ boxDim + H) ^ D) (by dsimp only [M, m]; poly)).imp
    fun E hE ι _ P s A r ε θ H le net a rank near card small t deep => ?_
  have two : 2 ≤ H := by linarith
  have pH : 0 < H := by linarith
  have l := inv_pos.2 pH; have l1 : H⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have pv := volOf_pos l; have v1 := (volOf_le l.le).trans l1
  choose S cS on using fun i => (a i).isFn.sites
  obtain ⟨F, w, d⟩ := exists_width Q (countable_iUnion cS) (pow_pos pH (C + 1))
  have o (i t) := On.mono (on i t) (disjoint_iUnion_left.1 d i).subset_compl_right
  have wide : H ≤ H⁻¹ ^ C * F.width := by rw [inv_pow, le_inv_mul_iff₀ (by positivity)]; exact w.1
  have w1 : 1 ≤ F.width := (one_le_pow₀ (by linarith)).trans w.1
  have f : Fits F (volOf H⁻¹) H⁻¹ := ⟨pv, l, by grw [v1, l1, ← w1, one_mul]⟩
  choose U mem bdl low _ uniform follows using fun i => sections ι P (A i) H H H⁻¹ F le (a i).isFn (a i).costs pH l (inv_mul_le_one_of_le₀ card pH.le) wide (o i)
  have pθ : 0 ≤ θ + H⁻¹ := by positivity
  have prof (i : s) : Profile (gap H (θ + H⁻¹) i) := profile_balls _ _ pθ
  let V (i) := U i ⊓ (F.K (gap H (θ + H⁻¹) i)).pow ι
  have k (t) := hb F t net ⟨pθ, by linarith⟩ w1 (by linarith)
  have bV (i) : Bdl (V i) := Class.inf _ (bdl i) (Class.pow _ (k _).1)
  obtain ⟨W, hW⟩ : ∃ W, W = Finset.univ.sup V := ⟨_, rfl⟩
  have bW : Bdl W := hW ▸ Class.finsetSup _ fun i _ => bV i
  have height : ht W ≤ M H := by
    have : 0 < m H := by dsimp only [m]; positivity
    grw [hW, ht_finsetSup_le fun i _ => bV i, Finset.sum_le_card_nsmul _ _ (m H) fun i _ => ?_]
    · grw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, net.card_le]
    have := low i; rw [inv_pow, inv_mul_le_iff₀ (by positivity)] at this
    grw [ht_inf_le (bdl i) (Class.pow _ (k _).1), ht_pow (k _).1, (k _).2, this, ← pow_succ, show Nat.card ι ≤ H by linarith, Finset.card_le_univ,
      Fintype.card_coe, net.card_le]
  obtain ⟨i₀, -⟩ := net.covers (ξ := 0) (by simp)
  have r0 : 0 ≤ r := rank i₀ ▸ ge_of_tendsto' (a i₀).isFn.tendsto_rk fun _ => rk_nonneg _
  have cK : Continuous fun t => F.K (strip t (volOf H⁻¹) H⁻¹) := by simpa using F.continuous_K_shift (φ := strip 0 (volOf H⁻¹) H⁻¹) (by profile)
  obtain ⟨G, n, few, general⟩ := exists_cut W ((isCompact_iUnion fun i : s => isCompact_closedBall i.1 H⁻¹).image
    (f := fun t => (F.K (strip t (volOf H⁻¹) H⁻¹)).pow ι) (by fun_prop))
    (r := volOf H⁻¹ * H⁻¹ / F.width * r) (η := volOf H⁻¹ * H⁻¹ / F.width * H⁻¹) (by positivity) (by positivity)
  obtain ⟨c, neutral, new, off⟩ := f.exists_cancel (countable_iUnion cS) (W ⊓ G)
  have mP : P (W ⊓ G) := Class.inf _ (hW ▸ Class.finsetSup _ fun i _ => Class.inf _ (mem i) (Class.pow _ (le (F.K_mem _)))) (le (Θ.neutral_mem n))
  have big : H ≤ M H + (H ^ (C + 1) + 1) + H ^ boxDim + H := le_add_of_nonneg_left (by dsimp only [M, m]; positivity)
  have B := (sized c le neutral mP (Class.inf _ bW n.1) off f v1 (card.trans big) (by
    grw [← pow_le_volOf (by positivity) l1, inv_pow, inv_inv, inv_inv]; linarith only [ht_inf_le bW n.1, n.2, w.2, height])).mono ((inv_anti₀ pH big).trans small) (hE H two)
  refine ⟨_, fun t => (neutral.mono fun _ _ _ x => le (Θ.neutral_mem x)).down (Class.bot _) (Class.sup _ mP (Class.pow _ (le (F.K_mem _)))), B, fun ξ i z close => ?_⟩
  refine (taylor_values (V := Finset.sup {j | dist j i < 4 * H⁻¹} U) (ε := overlap * (4 * ε)) (η := 2 * ε) f c neutral off (a i).isFn B.isFn
    (fun t => compl_union .. ▸ On.inter (o i t) (On.mono (on i t) (disjoint_iUnion_left.1 new i).subset_compl_right)) t z ?_ ?_ (rank i ▸ few) ?_).trans_eq (by ring)
  · refine inf_le_left.trans (hW ▸ Finset.sup_le fun j _ => ?_)
    obtain e | e := lt_or_ge (dist j i) (4 * H⁻¹)
    · exact inf_le_left.trans (le_sup_of_le_left (Finset.le_sup (Finset.mem_filter_univ _|>.2 e)))
    · exact inf_le_right.trans (le_sup_of_le_right (pow_mono (F.K_anti (profile_strip pθ) (prof j) (le_gap pθ close e))))
  · filter_upwards [eventually_all.2 fun j => eventually_all.2 (near i j), (tendsto_exp_atTop.comp Posn.tendsto_fst_atTop).eventually_ge_atTop H] with t d late
    have j (i) := (a i).jets_le (o i) (follows i) late ⟨pv, le_rfl⟩ ⟨l, le_rfl⟩ two
    have sum (T : Finset s) : F.jets (strip t (volOf H⁻¹) H⁻¹) (T.sup U) (A i t) ≤ ∑ j ∈ T, F.jets (strip t (volOf H⁻¹) H⁻¹) (U j) (A i t) := by
      induction T using Finset.cons_induction with
      | empty => simp [Factor.jets, excess_eq_zero₂.2 bot_le]
      | cons _ _ _ h => grw [Finset.sup_cons, Finset.sum_cons, F.jets_sup_le (profile_strip l.le), h]
    have := l.trans_le small
    grw [sum, Finset.sum_le_card_nsmul _ _ (4 * ε) fun b m => ?_, nsmul_eq_mul, net.cardNeighboursLe]
    grw [F.jets_le_add_excess (profile_strip l.le) _ (o b t) (o i t), j, excess_le_dist₂, d _ (Finset.mem_filter.1 m).2]; linarith only [small]
  have u := (abs_le.1 (uniform i _ (strip ξ (volOf H⁻¹) H⁻¹) (prof i) (profile_strip l.le) (le_trans (by
    grw [net.mass_gap pθ two, mass_strip pv.le, v1]; linarith only [deep, l1, t]) wide))).1
  rw [F.K_add (prof i) (profile_strip l.le) (gap_inf pθ l.le close), mass_strip pv.le, excess_eq_rank_sub_rank_inf₂, Lin.Sub.pow_inf, ← inf_assoc, inf_right_idem, ← excess_eq_rank_sub_rank_inf₂] at u
  replace u : volOf H⁻¹ * H⁻¹ / F.width * (r - H⁻¹) ≤ exc W ((F.K (strip ξ (volOf H⁻¹) H⁻¹)).pow ι) := by
    grw [rank, show U i ⊓ _ ≤ W from hW ▸ Finset.le_sup (f := V) (Finset.mem_univ i)] at u
    rw [div_mul_eq_mul_div, div_le_iff₀ F.width_pos]; linarith only [u]
  have v := general _ ⟨ξ, mem_iUnion_of_mem i close.le, rfl⟩
  grw [Factor.jets, mass_strip pv.le, bot_sup_eq, ← v, ← le_min (by gcongr; linarith only [l]) u, rank, ← small]
  exact le_of_eq (by field)

end RankTwoForms.Square.Moderate.Glue
