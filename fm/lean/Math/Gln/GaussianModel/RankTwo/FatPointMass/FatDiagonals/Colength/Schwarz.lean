import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.Colength.SmallDegreeFrames
import Gln.GaussianModel.RankTwo.Multipliers.Jets.TrivialTwist

namespace RankTwoForms.Diagonals.Colength
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Lin.Sub Filter Topology SubsystemClass Nagata Hulls

section
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {ξ ζ V e : 𝓕.Cl} {w : ℝ}

theorem vol_le_add (a : Nef ξ) (b : Nef V) : 𝓕.vol V ≤ 𝓕.vol (ξ + V) := by
  simp only [vol_eq_dot, map_add, LinearMap.add_apply]
  linarith [a.dot_nonneg a, a.dot_nonneg b, b.dot_nonneg a]

theorem vol_le_sub (a : Nef ξ) (b : Nef V) (p : 0 < 𝓕.vol ξ) (d0 : 0 ≤ ξ - ζ) (d1 : ξ - ζ ≤ e) (o : 𝓕.dot ξ e = 0) (o' : 𝓕.dot V e = 0)
    (s : 𝓕.dot e e = -(2 * w)) (err : 2 * w ≤ 𝓕.dot (V - e) (ξ - ζ)) : 𝓕.vol ζ ≤ 𝓕.vol ξ - w := by
  rw [← sub_sub_cancel ξ ζ]
  generalize ξ - ζ = D at err d0 d1
  rw [vol_eq_dot] at p
  have hodge := dot_hodge (ξ := ξ) (by linarith) (e - D)
  rw [map_sub (𝓕.dot ξ), o, ((a.dot_mono d1).trans o.le).antisymm (by simpa using a.dot_mono d0), sub_self, zero_pow two_ne_zero] at hodge
  replace hodge := nonpos_of_mul_nonpos_right hodge (by linarith)
  simp only [vol_eq_dot, map_sub, LinearMap.sub_apply, Varieties.dot_comm D] at hodge err ⊢
  linarith [b.dot_mono d1, (map_zero _).ge.trans (a.dot_mono d0)]

end

variable {K L : Ground} {O : Origin K} {B : Ball} {u : ℕ → ℕ} {P : ℕ → Sys (Fun K.k)} {c ε : ℝ} (h : O.Small B) (t : Tendsto u (hyperfilter ℕ) atTop)
include h t

theorem le_corank (z : Centre K L) {Z : ℕ → SubsystemClass (Fun L.k)} {κ a} (x : (K.scaled u).Rational P) (p : (L.scaled u).IsPad (up z.toHom P) κ a) (o : L.OverSub Z)
    (l : ∀ᶠ n in hyperfilter ℕ, O.ham z B (u n) * full (up z.toHom P n) ≤ Z n) (zero : O.error z B u Z ≤ 0)
    (k : ∀ᶠ n in hyperfilter ℕ, (Z n).whole.size - (Z n).sub.size ≤ c * κ n * (Z n).whole.rank) :
    O.weight B + (K.scaled u).vol ((K.scaled u).cls (O.power B.members u)) ≤ c + (K.scaled u).vol ((K.scaled u).cls (P * O.power B.members u)) := by
  have v := O.line_power t B.members
  have v' : (L.scaled u).Line (up z.toHom (O.power B.members u)) := v.map (Jets.changes _ u)
  have t' := p.box.line
  have i := h.rational_hammingBallSystem z t
  have w : ∀ᶠ n in hyperfilter ℕ, (up z.toHom P * up z.toHom (O.power B.members u)) n = (Z n).whole := l.mono fun n l => by
    simp only [← whole_eq_of_le l, whole_mul, Origin.whole_hamming₃, whole_full, Pi.mul_apply, up_apply, _root_.map_pow]; ac_rfl
  have rw' := (t'.mul v').rational.congr w
  have ⟨s, lo⟩ := Jets.incl_of_le (u := u) o l <| ((h.proper.tendsto_share z).comp t).congr' <| t'.over.mono fun n o => by
    simp only [share_mul, Function.comp_apply]; rw [share.eq_1 (full _), sub_full, whole_full, div_self o.pos.ne', mul_one]
  have hi : (L.scaled u).Incl (fun n => (Z n).sub) fun n => (Z n).whole := incl_sys (o.mono fun _ h => h.le) rw'.over (by simp)
    (s.congr fun n => by rw [share, SubsystemClass.sub, whole, Sys.rank_sys, Sys.rank_sys])
  have sub : ∀ᶠ n in hyperfilter ℕ, (Z n).sub.IsSub L.S.V.const (Z n).whole := o.mono fun _ h => Sys.isSub_sys h.part h.le _
  have os : (L.scaled u).Over fun n => (Z n).sub := by
    filter_upwards [o, sub, s.eventually_const_lt one_pos] with n o k s using k.over o.whole ((div_pos_iff_of_pos_right o.whole.pos).1 s)
  have rs := hi.rational os rw'
  have ti := t'.rational.mul i
  replace lo : (L.scaled u).Incl (up z.toHom P * O.hammingBallSystem z B u) fun n => (Z n).sub := by
    convert lo using 2; simp only [SubsystemClass.sub_mul, sub_full, Pi.mul_apply]; exact mul_comm ..
  have cw := (cls_congr (𝓕 := L.scaled u) w).symm
  rw [← map_mul] at cw
  have w0 := h.weight_pos
  have big := h.weight_le_vol z t x
  have vi := h.vol_hammingBallSystem z t x
  have pos := (by positivity : (0 : ℝ) ≤ _).trans big
  have r5 := p.hull_le_sub (K := fun n => (Z n).sub) (c := c) v'.over pos (by filter_upwards [w, sub, k] with n w a b; rw [← w] at a b; exact ⟨a, b⟩)
    (s.congr' (w.mono fun n w => by simp only [share, ← w, Pi.mul_apply]))
  have orth := h.dot_drop z t (x.mul v.rational)
  rw [v'.hull_eq pos, min_eq_left (by rw [map_mul, cls_mul t'.rational v'.rational]; exact vol_le_add (.cls _) (.cls _))] at r5
  rw [← Jets.vol_up z.toHom v.rational, ← Jets.vol_up z.toHom (x.mul v.rational)]
  rw [← cw] at big vi r5 orth ⊢
  have full := (h.min_le_hull z t t' (Λ := (L.scaled u).vol ((L.scaled u).cls fun n => (Z n).whole) - O.weight B) (by linarith only [big, w0])).trans
    ((lo.covers ti.over os).hull_le os ti.over (by linarith only [big, w0]))
  rw [vi, min_self] at full
  have bog := rs.hull_sub_le_root (by linarith only [big, w0]) (sub_le_self _ w0.le) (by linarith only [big, w0]) full
  have := vol_le_sub (.cls _) (.cls _) (by linarith only [big, w0]) (sub_nonneg.2 (hi.cls_le os rw')) ?_ orth (h.dot_drop z t v.rational) (h.dot_drop_self z t) ?_
  · linarith only [this, bog, r5]
  · grw [← lo.cls_le ti.over rs, cw, map_mul, cls_mul t'.rational v'.rational, cls_mul t'.rational i, add_sub_add_left_eq_sub]; rfl
  · rw [Origin.drop, sub_sub_cancel]
    exact (le_mul_of_one_le_left (by positivity) (by linarith only [zero])).trans (h.le_dot_div z t o rw' s)

theorem thins_span (e : 0 < ε) : ∀ᶠ p in thins O B u, ∀ᶠ n in hyperfilter ℕ, letI q := p.fat.probe n; ∀ H C G, Jets.Trivial K.S.V.const K.S.V.field G →
    subsystemClassMk H C q.kernel = O.moving B (u n) * full (G * p.pad n) → C ≤ q.part → exc C q.kernel = exc q.part q.kernel →
      (1 - ε) * p.fat.mass n ≤ exc C (q.value ⊤ ⊥) := by
  have v := (O.line_power t B.members).rational
  filter_upwards [tendsto_fat_fatPointFilter.eventually (fatPointFilter_line .one), (tendsto_vol v).eventually_lt_const (lt_add_of_pos_right _ (mul_pos e h.weight_pos))] with p one small
  by_sequences
  intro H C G g s le eq
  have b := Jets.box_trivial (𝓕 := K.scaled u) g
  have x := (b.line.mul p.line).rational
  have m := (x.over.and s).mono fun n h => O.moving_of_eq B (u n) h.1 h.2
  have val (n) := (p.fat.probe n).moving_value K.S.V.const.top (Class.bot _)
  have r : ∀ᶠ n in hyperfilter ℕ, K.Moving (C n ⊓ (p.fat.probe n).value ⊤ ⊥) (C n) (p.fat.probe n).kernel :=
    m.mono fun n m => .inf (.of_const m.1.source m.1.source m.1.kernel le_rfl) (val n).part
  let Z (n) := K.centre.freeze (subsystemClassMk (H n ⊔ C n ⊓ (p.fat.probe n).value ⊤ ⊥) (C n) (p.fat.probe n).kernel)
  have oz : Ground.OverSub _ Z := by filter_upwards [m, r] with n m r; simpa only [Z, Centre.freeze_subsystemClassMk _ (m.1.sup r).part] using (m.1.sup r).isOver K.centre m.2.2
  by_contra bad
  have pad := Jets.isPad_trivial (G := Jets.seq K.centre.toHom G) (g.mono fun n g => ⟨Balls.over_map _ g.1, by simp only [Jets.seq, SitedFieldEmbedding.rank_sysMap, SitedFieldEmbedding.size_sysMap, g.eq]⟩) (p.isPad_seq K.centre.toHom)
  rw [← Jets.seq_mul] at pad
  refine (le_corank h t K.centre (c := (1 - ε) * O.weight B) x pad oz ?_ (le_of_forall_pos_le_add fun δ d => ?_) ?_).not_gt ?_
  · filter_upwards [m, r, s, x.over] with n m r s o
    rw [← Origin.freeze_moving, up_apply, ← Centre.freeze_mul_full _ (O.moving_mem ..) o.source, Pi.mul_apply, ← s]
    simp only [Z, Centre.freeze_subsystemClassMk _ (m.1.sup r).part, Centre.freeze_subsystemClassMk _ m.1.part]
    exact subsystemClassMk_le ((Fun.const _).mono (K.centre.value.mono m.1.part (m.1.sup r).part le_sup_left))
  · replace d : 0 < δ / 3 := by positivity
    refine le_of_tendsto (O.tendsto_error K.centre B u oz) ?_
    filter_upwards [m, r, s, le, eq, h.eventually_centreImageRankLeak_moving_le t x.over d, one.eventually_centreImageRankLeak_value d, h.eventually_sub_le_centreImageRankLeak t (p.fat.frame.line.rational.mul v) d] with n ⟨m, _, pos⟩ r s le eq lh lv gen
    refine le_of_mul_le_mul_left ((O.centreImageRankLeak_def ..).ge.trans ?_) pos
    specialize lv ⊤ ⊥ rfl (Class.top _) (Class.bot _)
    specialize val n
    simp only [inf_top_eq, sup_bot_eq, excess_bot₂, rk_top, Nat.card_unique, Nat.cast_one, mul_one] at lv val
    replace gen := gen _ _ _ (p.fat.eq n) m.source le
    rw [← eq] at lv gen
    linarith [O.centreImageRankLeak_sup_le B (u n) m r, lh _ _ _ s, (O.centreImageRankLeak_between B (u n) r val.source le).2, O.centreImageRankLeak_mono B (u n) r.part val inf_le_right]
  · filter_upwards [m, r, eq, Ultrafilter.eventually_not.2 bad] with n ⟨m, _⟩ r eq bad
    simp only [Z, Centre.freeze_subsystemClassMk _ (m.sup r).part, whole_subsystemClassMk, sub_subsystemClassMk, Sys.size_sys, Sys.rank_sys, Emb.excess_hom_eq, Emb.rk_eq, K.centre.value.rk_eq (m.sup r).part]
    grw [← excess_of_ge₂ (m.sup r).le, ← le_sup_right, excess_self_inf₃, not_le.1 bad, eq, MovingFatPoint₂.mass]
    linarith
  · rw [mul_assoc, Jets.cls_trivial g (p.line.rational.mul v)]; linarith

end RankTwoForms.Diagonals.Colength
