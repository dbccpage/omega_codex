import Gln.GaussianModel.RankTwo.Multipliers.Jets.IdealSections
import Gln.GaussianModel.MaassForms.Variety.Roof.Gluing

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Lin.Sub Filter Topology SubsystemClass Nagata Hulls

variable {K L : Ground} {u : ℕ → ℕ} {X : ℕ → Sys (Fun K.k)} {c ε Λ : ℝ}

namespace Jets

theorem exists_part {X : SubsystemClass (Fun K.k)} {N A} (e : sys N A = X.whole) : ∃ C, subsystemClassMk C N A = X := by
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 e.symm
  exact ⟨_, (subsystemClassMk_perm ..).trans X.subsystemClassMk_part⟩

theorem exists_section {C A : (Fun K.k).Sub Unit} {S : Set Site} (c : K.S.V.const C) (a : K.S.V.field A) (s : S.Countable) (o : On Sᶜ C) (o' : On Sᶜ A) :
    ∃ U, K.S.V.const U ∧ U ≤ C ∧ On Sᶜ U ∧ U ⊓ A = ⊥ ∧ rk U = exc C A := by
  obtain ⟨U, k, l, d, -, r⟩ := K.S.V.rich.exists_compl_in (le_baseConstants_of_swaps K.S.V.swaps a) c
  obtain ⟨g, f, o⟩ := exists_perm_off_family s (X := fun b : Bool => bif b then C else A) (Bool.rec o' o) fun _ : Unit => U
  have p : perm g C = C := f true
  have q : perm g A = A := f false
  exact ⟨perm g U, K.S.V.const.perm_mem g k, p ▸ (perm g).mono l, o (), by simpa [q, inf_comm] using congr(perm g $d), by simpa⟩

theorem vol_up (f : K.Hom L) (x : (K.scaled u).Rational X) : (L.scaled u).vol ((L.scaled u).cls (up f X)) = (K.scaled u).vol ((K.scaled u).cls X) := by
  obtain ⟨e, h⟩ := exists_changes f u
  rw [vol_eq_dot, vol_eq_dot, dot_apply, dot_apply, ← h, e.inter_cls x x]

theorem incl_of_le {Y Z : ℕ → SubsystemClass (Fun K.k)} (o : K.OverSub Z) (l : ∀ᶠ n in hyperfilter ℕ, Y n ≤ Z n) (s : Tendsto (fun n => (Y n).share) (hyperfilter ℕ) (𝓝 1)) :
    Tendsto (fun n => (Z n).share) (hyperfilter ℕ) (𝓝 1) ∧ (K.scaled u).Incl (fun n => (Y n).sub) fun n => (Z n).sub := by
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' s tendsto_const_nhds (l.mono fun _ => share_mono) (o.mono fun _ h => h.share_le_one), fun ε e => ?_⟩
  filter_upwards [o, l, s.eventually_const_le (sub_lt_self 1 e)] with n o ⟨C, D, N, A, l, y, z⟩ s
  have ⟨_, d, _, _, p⟩ := over_subsystemClassMk.1 (z ▸ o)
  rw [← y, share_subsys] at s
  rw [← y, ← z, sub_subsystemClassMk, sub_subsystemClassMk]
  have := mul_le_mul s (excess_mono₃ d le_rfl) (exc_nonneg D A) (div_nonneg (exc_nonneg ..) p.le)
  rw [div_mul_cancel₀ _ p.ne'] at this
  exact Sys.incl_sys l (by simpa using mul_nonneg e.le (exc_nonneg D A)) (by linarith)

end Jets

namespace Origin.Small
variable {O : Origin K} {B : Ball} (h : O.Small B) (t : Tendsto u (hyperfilter ℕ) atTop) (T : (K.scaled u).Frame)
include h t

theorem le_corank (z : Centre K L) {Z : ℕ → SubsystemClass (Fun L.k)} (x : (K.scaled u).Rational X) (x0 : (K.scaled u).cls X = 0) (o : L.OverSub Z)
    (l : ∀ᶠ n in hyperfilter ℕ, O.ham z B (u n) * full (up z.toHom (T.sys * X) n) ≤ Z n)
    (k : ∀ᶠ n in hyperfilter ℕ, (Z n).whole.size - (Z n).sub.size ≤ c * T.κ n * (Z n).whole.rank) : O.weight B * (1 - 3 * O.error z B u Z) ≤ c := by
  obtain ⟨e, es⟩ := exists_changes z.toHom u
  have v := O.line_power t B.members
  have v' : (L.scaled u).Line (up z.toHom (O.power B.members u)) := es ▸ v.map e
  have t' : (L.scaled u).Line (up z.toHom T.sys) := es ▸ T.line.map e
  have x' := rational_up z.toHom x
  have i := h.rational_hammingBallSystem z t
  replace x0 : (L.scaled u).cls (up z.toHom X) = 0 := cls_eq_zero fun i => by rw [deg_up _ x.over, ← degree_cls x, x0, map_zero]
  have w : ∀ᶠ n in hyperfilter ℕ, (up z.toHom T.sys * up z.toHom (O.power B.members u) * up z.toHom X) n = (Z n).whole := l.mono fun n l => by
    simp only [← whole_eq_of_le l, whole_mul, whole_hamming₃, whole_full, Pi.mul_apply, up_apply, map_mul, _root_.map_pow]; ac_rfl
  have rw' := ((t'.mul v').rational.mul x').congr w
  have ⟨s, lo⟩ := Jets.incl_of_le (u := u) o l <| ((h.proper.tendsto_share z).comp t).congr' <| (over_up z.toHom (T.line.over.mul x.over)).mono fun n o => by
    simp only [share_mul, Function.comp_apply]; rw [share.eq_1 (full _), sub_full, whole_full, div_self o.pos.ne', mul_one]
  have hi : (L.scaled u).Incl (fun n => (Z n).sub) fun n => (Z n).whole := Jets.incl_whole o s
  have sub : ∀ᶠ n in hyperfilter ℕ, (Z n).sub.IsSub L.S.V.const (Z n).whole := o.mono fun _ h => Sys.isSub_sys h.part h.le _
  have os : (L.scaled u).Over fun n => (Z n).sub := by
    filter_upwards [o, sub, s.eventually_const_lt one_pos] with n o k s using k.over o.whole ((div_pos_iff_of_pos_right o.whole.pos).1 s)
  have rs := hi.rational os rw'
  have ti := t'.rational.mul i
  replace lo : (L.scaled u).Incl (up z.toHom T.sys * O.hammingBallSystem z B u) fun n => (Z n).sub := (incl_mul ti.over x'.over).comp <| by
    convert lo using 2; simp only [SubsystemClass.sub_mul, sub_full, Pi.mul_apply, map_mul, hammingBallSystem]; ac_rfl
  have cw := (cls_congr (𝓕 := L.scaled u) w).symm
  rw [cls_mul (t'.mul v').rational x', x0, add_zero, ← map_mul] at cw
  have w0 := h.weight_pos
  have big := h.weight_le_vol z t T.line.rational
  have vi := h.vol_hammingBallSystem z t T.line.rational
  have r5 := (T.map e).min_le_hull_add (Z := fun n => (Z n).sub) (c := c) v' x'.over ((by positivity : (0 : ℝ) ≤ _).trans big)
    (by filter_upwards [w, sub, k] with n w a b; rw [← w] at a b; rw [Frame.map_sys, es]; exact ⟨a, b⟩)
    (s.congr' (w.mono fun n w => by simp only [share, ← w, Frame.map_sys, es, Pi.mul_apply]))
  rw [show (T.map e).sys = e.sys T.sys from rfl, es, ← map_mul, min_self] at r5
  have orth := h.dot_drop z t (T.line.mul v).rational
  rw [← cw] at big vi r5 orth
  have full := (h.min_le_hull z t t' (Λ := (L.scaled u).vol ((L.scaled u).cls fun n => (Z n).whole) - O.weight B) (by linarith)).trans
    ((lo.covers ti.over os).hull_le os ti.over (by linarith))
  rw [vi, min_self] at full
  have bog := rs.hull_sub_le_root (by linarith) (sub_le_self _ w0.le) (by linarith) full
  suffices (L.scaled u).vol ((L.scaled u).cls fun n => (Z n).sub) ≤ (L.scaled u).vol ((L.scaled u).cls fun n => (Z n).whole) - O.weight B * (1 - 2 * O.error z B u Z) by linarith
  have err := h.le_dot_div z t o rw' s
  have d0 := sub_nonneg.2 (hi.cls_le os rw')
  have d1 : (L.scaled u).cls (fun n => (Z n).whole) - (L.scaled u).cls (fun n => (Z n).sub) ≤ O.drop z B u := by
    grw [← lo.cls_le ti.over rs, cw, map_mul, cls_mul t'.rational v'.rational, cls_mul t'.rational i, add_sub_add_left_eq_sub]; rfl
  rw [← sub_sub_cancel ((L.scaled u).cls fun n => (Z n).whole) ((L.scaled u).cls fun n => (Z n).sub)]
  rw [show (L.scaled u).cls (O.hammingBallSystem z B u) = (L.scaled u).cls (up z.toHom (O.power B.members u)) - O.drop z B u from (sub_sub_cancel ..).symm] at err
  generalize (L.scaled u).cls (fun n => (Z n).whole) - (L.scaled u).cls (fun n => (Z n).sub) = D at err d0 d1
  have a₁ := (Varieties.Nef.cls (𝓕 := L.scaled u) fun n => (Z n).whole).dot_mono d0
  have a₂ := (Varieties.Nef.cls (𝓕 := L.scaled u) fun n => (Z n).whole).dot_mono d1
  have a₃ := (Varieties.Nef.cls (𝓕 := L.scaled u) (up z.toHom (O.power B.members u))).dot_mono d1
  rw [h.dot_drop z t v.rational] at a₃
  rw [map_zero] at a₁
  rw [vol_eq_dot] at big
  have hodge := dot_hodge (ξ := (L.scaled u).cls fun n => (Z n).whole) (by linarith) (O.drop z B u - D)
  rw [map_sub ((L.scaled u).dot ((L.scaled u).cls _)), orth, ← a₁.antisymm (a₂.trans orth.le), sub_self, zero_pow two_ne_zero] at hodge
  replace hodge := nonpos_of_mul_nonpos_right hodge (by linarith)
  simp only [vol_eq_dot, map_sub, LinearMap.sub_apply, h.dot_drop_self z t, Varieties.dot_comm D] at hodge err ⊢
  linarith

theorem schwarz_trivial (e : 0 < ε) : ∀ᶠ n in hyperfilter ℕ, ∀ U H R N A, K.S.V.const U → 0 < rk U → subsystemClassMk H N A = O.moving B (u n) * full (T.sys n * sys U ⊥) →
    K.Moving R N A → O.weight B * T.κ n * ((1 - ε) * exc N A - 3 * O.centreImageRankLeak B (u n) R N A) ≤ exc N R := by
  by_sequences
  intro U H R N A k p s r
  have x : (K.scaled u).Over fun n => sys (U n) ⊥ := by filter_upwards [k, p] with n k p using Sys.over_sys.2 ⟨k, Class.bot _, by rwa [excess_bot₂]⟩
  have o := T.line.over.mul x
  have m := (o.and s).mono fun n h => O.moving_of_eq B (u n) h.1 h.2
  let Z (n) := K.centre.freeze (subsystemClassMk (H n ⊔ R n) (N n) (A n))
  have oz : Ground.OverSub _ Z := by filter_upwards [m, r] with n m r; simpa only [Z, Centre.freeze_subsystemClassMk _ (m.1.sup r).part] using (m.1.sup r).isOver K.centre m.2.2
  have w0 := h.weight_pos
  by_contra bad
  refine (h.le_corank t T K.centre (c := O.weight B * (1 - 3 * O.error K.centre B u Z - ε / 7)) (Roofs.rational_const x).1 (Roofs.rational_const x).2 oz ?_ ?_).not_gt (by nlinarith)
  · filter_upwards [m, r, s, o] with n m r s o
    rw [← freeze_moving, up_apply, ← Centre.freeze_mul_full _ (O.moving_mem ..) o.source, Pi.mul_apply, ← s]
    simp only [Z, Centre.freeze_subsystemClassMk _ (m.1.sup r).part, Centre.freeze_subsystemClassMk _ m.1.part]
    exact subsystemClassMk_le ((Fun.const _).mono (K.centre.value.mono m.1.part (m.1.sup r).part le_sup_left))
  · filter_upwards [m, r, s, Ultrafilter.eventually_not.2 bad, h.eventually_centreImageRankLeak_moving_le t o (ε := ε / 7) (by positivity),
      (O.tendsto_error K.centre B u oz).eventually_const_le (sub_lt_self _ (by positivity : 0 < ε / 7))] with n ⟨m, _, p⟩ r s bad lh err
    replace err := (mul_le_mul_of_nonneg_left err p.le).trans_eq (O.centreImageRankLeak_def ..).symm
    generalize O.error K.centre B u Z = θ at err
    simp only [Z, Centre.freeze_subsystemClassMk _ (m.sup r).part, whole_subsystemClassMk, sub_subsystemClassMk, Sys.size_sys, Sys.rank_sys, Emb.excess_hom_eq, Emb.rk_eq, K.centre.value.rk_eq (m.sup r).part]
    grw [← excess_of_ge₂ (m.sup r).le, ← le_sup_right, not_le.1 bad]
    have := mul_pos w0 (T.isPad.unit_pos n)
    linear_combination 3 * (O.weight B * T.κ n) * (err + O.centreImageRankLeak_sup_le B (u n) m r + lh _ _ _ s)

theorem schwarz_piece (x : (K.scaled u).Rational X) (e : 0 < ε) : ∀ᶠ n in hyperfilter ℕ, ∀ (S : Set Site) (P Q N A C D R),
    sys P Q = T.sys n * O.prod B.members ^ u n → sys N A = X n → On S P → On S Q → On Sᶜ N → On Sᶜ A → On Sᶜ C → On Sᶜ D →
    K.S.V.const C → K.S.V.const D → K.S.V.field R → C ≤ N → R ≤ P ⊓ N →
      O.weight B * T.κ n * (exc P Q * (exc C (A ⊓ N ⊔ D) - ε * exc N A) - 3 * O.centreImageRankLeak B (u n) R (P ⊓ N) (Q ⊔ A)) ≤ exc (P ⊓ C) (R ⊔ D) := by
  have v := (T.line.mul (O.line_power t B.members)).rational
  have e' : 0 < ε / 7 := by positivity
  filter_upwards [v.over, x.over, h.schwarz_trivial t T e', h.eventually_sub_le_centreImageRankLeak t (v.mul x) e'] with n ov ox core gen S P Q N A C D R ep en p q n' a c d kc kd fr cn le
  have ⟨kp, fq, p0⟩ := Sys.over_sys.1 (ep.symm ▸ ov : (sys P Q).Over K.S.V.const K.S.V.field)
  have ⟨kn, fa, n0⟩ := Sys.over_sys.1 (en ▸ ox : (sys N A).Over K.S.V.const K.S.V.field)
  have w0 := mul_pos h.weight_pos (T.isPad.unit_pos n)
  obtain ⟨S', ss, cs, o⟩ := On.exists_countable_family (X := fun b : Bool => bif b then P else Q) (Bool.rec q p)
  have p' : On S' P := o true
  have q' : On S' Q := o false
  clear o
  obtain ⟨U, ku, uc, ou, dis, ru⟩ := Jets.exists_section (A := A ⊓ N ⊔ D) kc (Class.sup _ (Class.inf _ fa (K.S.V.le kn)) (K.S.V.le kd)) cs (by sites) (by sites)
  rw [← ru]
  obtain u0 | u0 := (rk_nonneg U).eq_or_lt
  · refine (mul_nonpos_of_nonneg_of_nonpos w0.le ?_).trans (exc_nonneg ..)
    rw [← u0]; linarith [O.centreImageRankLeak_nonneg B (u n) R (P ⊓ N) (Q ⊔ A), mul_pos p0 (mul_pos e n0)]
  have un := uc.trans cn
  have dis' : U ⊓ (A ⊔ D ⊓ N) = ⊥ := le_bot_iff.1 <| dis ▸ le_inf inf_le_left (by
    grw [un, inf_comm N, sup_comm, sup_inf_assoc_of_le _ inf_le_right, inf_le_left (a := D), sup_comm])
  have ua : U ⊓ A = ⊥ := le_bot_iff.1 (dis' ▸ inf_le_inf_left _ le_sup_left)
  have eu : exc U A = rk U := by simp [excess_eq_rank_sub_rank_inf₂, ua]
  have fk := Class.sup _ fq fa
  have mv {Y} (k : K.S.V.const Y) (l : Y ≤ N) : K.Moving (P ⊓ Y) (P ⊓ N) (Q ⊔ A) := .of_const (Class.inf _ kp k) (Class.inf _ kp kn) fk (inf_le_inf_left _ l)
  have both {Y} (k : K.S.V.const Y) (l : Y ≤ N) (o : On S'ᶜ Y) :
      O.centreImageRankLeak B (u n) (P ⊓ Y) (P ⊓ N) (Q ⊔ A) ∈ Set.Icc (exc P Q * exc Y A - ε / 7 * (exc P Q * exc N A)) (exc P Q * exc Y A) := by
    rw [← excess_inf_sup_of_on_compl₂ p' q' o (by sites), ← excess_inf_sup_of_on_compl₂ p q n' a]
    exact ⟨gen _ _ _ (by rw [← sys_mul p q n' a, ep, en]; rfl) (Class.inf _ kp k) (mv k l).le, O.centreImageRankLeak_le_excess_of_const B _ (mv k l) (Class.inf _ kp k)⟩
  have kd' := Class.inf _ kd kn
  have od : On S'ᶜ (D ⊓ N) := On.mono (Class.inf _ d n') (Set.compl_subset_compl.2 ss)
  have mr : K.Moving R (P ⊓ N) (Q ⊔ A) := ⟨fr, Class.inf _ kp kn, fk, le⟩
  have md := mr.sup (mv kd' inf_le_right)
  have m₁ : K.Moving (P ⊓ U ⊓ (R ⊔ P ⊓ (D ⊓ N))) (P ⊓ U) (Q ⊔ A) := ⟨((mv ku un).inf md.part).part, Class.inf _ kp ku, fk, inf_le_left⟩
  have m₂ : K.Moving _ _ (Q ⊔ ⊥) := ⟨m₁.part, m₁.source, Class.sup _ fq (Class.bot _), m₁.le⟩
  obtain ⟨H, eh⟩ := Jets.exists_part (N := P ⊓ U) (A := Q ⊔ ⊥) (X := O.moving B (u n) * full (T.sys n * sys U ⊥)) (by
    rw [← sys_mul p' q' ou (Class.bot _), ep, whole_mul, whole_moving, whole_full]; ac_rfl)
  have h₁ := core U H _ _ _ ku u0 eh m₂
  have h₂ := O.centreImageRankLeak_anti B (u n) m₂ fk (by rw [kernel_inf_sup p' q' ou (by sites), ua, inf_bot_eq]; gcongr; exact inf_le_left.trans inf_le_right)
  have h₃ := (O.centreImageRankLeak_between B (u n) m₁ mr.source (mv ku un).le).2
  have h₄ := O.centreImageRankLeak_submodular B (u n) (mv ku un) md
  have h₅ := O.centreImageRankLeak_sup_le B (u n) mr (mv kd' inf_le_right)
  have h₆ := (both (Class.sup _ ku kd') (sup_le un inf_le_right) (Class.sup _ ou od)).1.trans <| O.centreImageRankLeak_mono B (u n) (mv (Class.sup _ ku kd') (sup_le un inf_le_right)).part
    ((mv ku un).sup md) (by rw [(On.indep_compl p' ou).inf_sup (On.indep_compl p' od)]; exact sup_le_sup_left le_sup_right _)
  rw [excess_sup_eq_add₅, excess_eq_rank_sub_rank_inf₂ U, dis', rk_bot] at h₆
  rw [excess_inf_sup_of_on_compl₂ p' q' ou (by sites), eu] at h₃
  rw [excess_inf_sup_of_on_compl₂ p' q' ou (Class.bot _), excess_bot₂, excess_self_inf₃] at h₁
  have ⟨h₇, h₈⟩ := eu ▸ both ku un ou
  have h₉ := (both kd' inf_le_right od).2
  have ur := mul_le_mul_of_nonneg_left (eu ▸ excess_mono₃ un le_rfl : rk U ≤ exc N A) (mul_pos e' p0).le
  rw [← excess_inf_right_of_le₂ (inf_le_inf_left P cn), inf_comm (P ⊓ N), sup_inf_assoc_of_le _ le, inf_left_comm D]
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, ur]) w0.le) <|
    h₁.trans (excess_mono₃ (inf_le_inf_left _ uc) le_rfl)

theorem schwarz_whole (x : (K.scaled u).Rational X) (e : 0 < ε) : ∀ᶠ n in hyperfilter ℕ, ∀ R N A, sys N A = T.sys n * O.prod B.members ^ u n * X n →
    K.S.V.field R → R ≤ N → O.weight B * T.κ n * ((1 - ε) * exc N A - 3 * O.centreImageRankLeak B (u n) R N A) ≤ exc N R := by
  filter_upwards [x.over, h.schwarz_piece t T x e] with n o k R N A e r l
  obtain ⟨P, Q, M, D, S, -, p, q, m, d, a, b⟩ := (T.sys n * O.prod B.members ^ u n).exists_pair (X n)
  rw [← a, ← b, sys_mul p q m d] at e
  obtain ⟨g, e, e'⟩ := sys_eq_iff.1 e
  have := k S P Q M D M ⊥ (perm g R) a b p q m d m (Class.bot _) (Sys.over_sys.1 (b ▸ o)).1 (Class.bot _) (K.S.V.field.perm_mem g r) le_rfl (e ▸ (perm g).mono l)
  rwa [sup_bot_eq, sup_bot_eq, excess_inf_self₂, ← one_sub_mul, mul_left_comm (exc P Q), ← excess_inf_sup_of_on_compl₂ p q m d, ← e, ← e', centreImageRankLeak_perm, Emb.excess_hom_eq, Emb.excess_hom_eq] at this

theorem le_excess_moving_ideal (x : (K.scaled u).Line X) (l : (K.scaled u).vol ((K.scaled u).cls (T.sys * (O.power B.members u * X))) ≤ Λ)
    (lt : c < (K.scaled u).vol ((K.scaled u).cls (T.sys * (O.power B.members u * X))) - O.weight B) : ∀ᶠ n in hyperfilter ℕ, ∀ H N A R,
      subsystemClassMk H N A = O.moving B (u n) * full (T.sys n * X n) → K.S.V.const R → c * T.κ n * exc N A ≤ exc H R + Λ * T.κ n * exc R A := by
  obtain ⟨L, ⟨z⟩⟩ : ∃ L, Nonempty (Centre K L) := ⟨_, ⟨K.centre⟩⟩
  obtain ⟨e, es⟩ := exists_changes z.toHom u
  have l0 := (Growth.vol_nonneg (.cls _)).trans l
  have x' : (L.scaled u).Line (up z.toHom X) := es ▸ x.map e
  have i := h.rational_hammingBallSystem z t
  have tx := (T.line.mul x).rational
  have k := (T.map e).min_le_hullIn (x'.rational.mul i) l0 fun F f => by rw [← mul_assoc]; exact h.min_le_hull z t (f.mul x') l0
  rw [show (T.map e).sys = e.sys T.sys from rfl, es, ← mul_assoc, ← map_mul, h.vol_hammingBallSystem z t tx, mul_right_comm T.sys, mul_assoc T.sys,
    Jets.vol_up _ (T.line.mul ((O.line_power t _).mul x)).rational, min_eq_left (by linarith [h.weight_pos])] at k
  have o := (over_up z.toHom tx.over).mul i.over
  filter_upwards [tx.over, o, ((tendsto_hullIn o T.isPad.unit_pos l0).mul ((h.proper.tendsto_share z).comp t)).eventually_const_le
    ((lt.trans_le k).trans_eq (mul_one _).symm)] with n ox o k H N A R s r
  have ⟨m, _, p⟩ := O.moving_of_eq B _ ox s
  have κ0 := T.isPad.unit_pos n
  replace s := congr(z.freeze $s)
  rw [z.freeze_subsystemClassMk m.part, z.freeze_mul_full (P := T.sys n * X n) (O.moving_mem ..) ox.source, freeze_moving] at s
  have sub : sys (Fun.const _ (z.value H)) (Fun.map z.emb A) = (up z.toHom (T.sys * X) * O.hammingBallSystem z B u) n := by
    simpa only [sub_subsystemClassMk, SubsystemClass.sub_mul, sub_full, Pi.mul_apply, up_apply, mul_comm (O.ham ..).sub] using congr(SubsystemClass.sub $s)
  have sh := congr(share $s)
  rw [share_mul, share.eq_1 (full _), sub_full, whole_full, div_self (Balls.over_map (X := T.sys n * X n) z.toHom ox).pos.ne', mul_one, share_subsys, Emb.excess_hom_eq] at sh
  have q := (Sys.over_sys.1 (sub ▸ o)).2.2
  rw [Function.comp_apply, ← sub, ← sh, Sys.hull_sys, div_right_comm, div_mul_div_cancel₀ q.ne', le_div_iff₀ p, le_div_iff₀ κ0, mul_right_comm] at k
  refine k.trans ((rawHull_le (by positivity) (Jets.const_map z.toHom r)).trans_eq ?_)
  rw [Emb.excess_hom_eq, ← z.const_value r, Emb.excess_hom_eq, z.value.exc_apply_apply m.part (K.S.V.le r)]

theorem mass (y : (K.scaled u).Line X) (x : T.Counts (O.power B.members u * X)) (l : (K.scaled u).vol ((K.scaled u).cls (T.sys * (O.power B.members u * X))) < Λ) (e : 0 < ε) :
    ∀ᶠ n in hyperfilter ℕ, ∀ H N A R, subsystemClassMk H N A = O.moving B (u n) * full (T.sys n * X n) → IsMinimiser K.S.V.const (Λ * T.κ n) N A R →
      exc R A ≤ ε * exc N A ∧ O.centreImageRankLeak B (u n) (H ⊔ R) N A ≤ ε * exc N A ∧ |exc N (H ⊔ R) - O.weight B * T.κ n * exc N A| ≤ ε * (O.weight B * T.κ n * exc N A) := by
  have w0 := h.weight_pos
  have o := (T.line.mul x.line).over
  have many := fun {c} => h.le_excess_moving_ideal t T (c := c) y l.le
  have v0 := Growth.vol_nonneg (Varieties.Nef.cls (𝓕 := K.scaled u) (T.sys * (O.power B.members u * X)))
  have hull := @x.hull
  generalize (K.scaled u).vol _ = v at l many v0 hull
  have l0 := v0.trans_lt l
  obtain ⟨η, η0, small⟩ := Degree.exists_small (fun η => max (7 * η) ((1 + 2 * Λ) * η / O.weight B)) (b := ε) (by simpa)
  rw [max_lt_iff, div_lt_iff₀ w0] at small
  have δ0 : 0 < (Λ - v) * η / 2 := half_pos (mul_pos (sub_pos.2 l) η0)
  filter_upwards [(T.line.mul y).over, h.schwarz_whole t T y.rational η0, h.eventually_centreImageRankLeak_moving_le t (T.line.mul y).over η0, many (sub_lt_self _ η0),
    Stable.eventually_hull_le o T.isPad.unit_pos l0.le (((hull l0.le).trans_le (min_le_left ..)).trans_lt (lt_add_of_pos_right _ δ0)),
    Stable.eventually_le_hull o T.isPad.unit_pos v0 ((sub_lt_self v δ0).trans_eq ((hull v0).trans (min_self v)).symm)] with n ox sch lh many hi lo H N A R s r
  have ⟨m, w, p⟩ := O.moving_of_eq B _ ox s
  have κ0 := T.isPad.unit_pos n
  have mr := Ground.Moving.of_const r.mem m.source m.kernel r.le
  rw [show (T.sys * (O.power B.members u * X)) n = sys N A from (w.trans (mul_left_comm ..)).symm, Sys.hull_sys] at hi lo
  replace hi := r.eq.ge.trans ((div_le_iff₀ p).1 hi)
  replace lo := ((le_div_iff₀ p).1 lo).trans (rawHull_le (by positivity) r.mem)
  have share : exc R A ≤ η * exc N A := le_of_mul_le_mul_left (by linarith only [hi, lo]) (mul_pos (sub_pos.2 l) κ0)
  have leak := (O.centreImageRankLeak_sup_le B (u n) m mr).trans (add_le_add (lh _ _ _ s) ((O.centreImageRankLeak_le_excess_of_const B _ mr r.mem).trans share))
  have k := mul_le_mul_of_nonneg_right small.1.le p.le
  have k0 := mul_pos η0 p
  refine ⟨by linarith only [share, k, k0], by linarith only [leak, k, k0], abs_le.2 ⟨?_, ?_⟩⟩
  · linear_combination sch _ N A (w.trans (by simp only [Pi.mul_apply]; ac_rfl)) (m.sup mr).part (m.sup mr).le + O.weight B * T.κ n * (3 * leak + k)
  · rw [sup_comm, exc_sup_eq_sub_of_le m.le]
    linear_combination hi + many H N A R s r.mem + T.κ n * exc N A * small.2 + (by positivity : 0 ≤ (3 * Λ + v) / 2 * η * T.κ n * exc N A)

end Origin.Small
end RankTwoForms
