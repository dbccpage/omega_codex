import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Main
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Flags.NormsToMeans

noncomputable section
namespace SteinbergForms.Cover.Levels
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub Filling
open SteinbergRankThree (Bop)
open Filling.Divisor (volume)
open Flags (share)

variable {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {ε θ s t α β : ℝ}

theorem exists_lat (g : K.Map ι κ) (Λ : K.Mod ι) (e : 0 < ε) : ∃ M X, M ≲ Λ ∧ g.act M = lat X ∧ rk (g.image (span Λ)) - ε ≤ rk X := by
  obtain ⟨t, l⟩ := ((tendsto_lead_atTop (g.act Λ)).eventually_const_le (sub_lt_self _ e)).exists
  obtain ⟨X, le, r⟩ := exists_lat_le (twist (-t) (g.act Λ))
  exact ⟨twist (-t) Λ ⊓ g.submodulePreimage (lat X), X, by within, by rwa [act_inf_preact, act_twist, inf_eq_right], by simpa [lead, ← r] using l⟩

theorem gens_le_len {M Z : K.Mod ι} (w : M ≲ Z) (p : 0 ≤ θ) : θ * gens M Z ≤ len (M ⊓ Z) (twist θ Z) := by
  simpa using (le_len_sup_twist M (twist θ Z) p).trans_eq (len_sup_twist_eq_ker M _ p)

theorem gens_act_le (f : K.Map ι κ) (M : K.Mod ι) {Z Z'} (l : f.act Z ≤ Z') : gens (f.act M) Z' ≤ gens M Z := gens_le_of_len fun t _ => by
  rw [FilledFibreForms.len_act_eq _ _ _ ⟨t, le_sup_right⟩]
  exact len_mono le_rfl (act_le_iff.1 (by rw [act_sup, act_twist]; gcongr)) ⟨t, le_sup_right⟩

variable [SteinbergRankThree.Datum] {Y : Fibre n K} (v w : Y.Vertex) {A B D E : Filling.Divisor n} {a y : Y.Pt → Bop K}

abbrev level (D : Filling.Divisor n) (t : ℝ) := twist (t + v.height D) (v.lattice D)

theorem twist_level (s t) : twist s (level v D t) = level v D (s + t) := by simp [level, add_assoc]

theorem gens_le_share {M} (b : M ≲ v.lattice D) (l : s < t) (h : len (M ⊓ level v D s) (level v D t) ≤ rk (Y.frame D) * v.length s t a) :
    gens M (level v D s) ≤ rk (Y.frame D) * share v t a := by
  refine le_of_mul_le_mul_left ((gens_le_len (by within) (sub_pos.2 l).le).trans ?_) (sub_pos.2 l)
  rw [twist_level, sub_add_cancel, mul_left_comm]
  exact h.trans (mul_le_mul_of_nonneg_left (Flags.length_le v a l.le) (rk_nonneg _))

theorem share_le (m : a ∈ Y.forms D) (h : level v E 0 ≤ level w E (-α)) (k : level w (D + E) 0 ≤ level v (D + E) (-β)) (l : s + α + β < t) :
    volume E * share v s a ≤ volume (D + E) * share w t a := by
  wlog o : Off Y.sites a
  · obtain ⟨g, o⟩ := Y.exists_off Y.countable m
    simpa [share] using this v w (Y.perm_mem g m) h k l o
  have acts : Y.Acts E (D + E) a := .of_mem m o
  obtain ⟨u, p, q⟩ := exists_between (show s < t - α - β by linarith)
  have b (r) : (Y.act E (D + E) a).act (level w E r) ≲ w.lattice (D + E) := by rw [act_twist]; within [w.act_within acts]
  suffices rk (Y.frame E) * share v s a ≤ rk (Y.frame (D + E)) * share w t a by simpa [Y.rk_frame, mul_assoc, Y.unit_pos] using this
  calc _ ≤ gens ((v.onJets E a).act (lat (v.jets E))) (ball u) := by
        refine le_of_mul_le_mul_left (le_trans ?_ (len_sup_twist_le _ _ (sub_pos.2 p).le)) (sub_pos.2 p)
        rw [len_sup_twist_eq_ker _ _ (sub_pos.2 p).le (FilledFibreForms.diag_within _), twist_ball, show -(u - s) + u = s by ring, v.len_jets _ _ _ m o, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (Flags.le_length v a p.le) (rk_nonneg _)
    _ ≤ gens ((Y.act E (D + E) a).act (level v E 0)) (level v (D + E) u) := by
        convert gens_act_le (v.jet (D + E) E) _ (Z' := ball u) _ using 2
        · rw [v.act_jet acts, act_twist, v.onto le_rfl]; simp
        · grw [act_twist, v.jet_le, lat_le_ball]; simp [-map_add]
    _ ≤ gens ((Y.act E (D + E) a).act (level w E (-α))) (level w (D + E) (u + β)) :=
        gens_mono (act_mono _ h) (by simpa only [twist_level, add_zero, add_neg_cancel_right] using (twist_le_twist_iff (t := u + β)).2 k)
          (((b _).trans (w.bounded _)).trans (by within))
    _ = gens ((Y.act E (D + E) a).act (level w E 0)) (level w (D + E) (α + (u + β))) := by
        rw [← gens_twist α, ← act_twist, twist_level, twist_level, add_neg_cancel]
    _ ≤ _ := by
        refine gens_le_share w (b 0) (by linarith) ?_
        rw [w.len_eq_jet _ (inf_le_left.trans_within (b 0)), add_sub_cancel_right, ← w.len_jets _ _ _ m o]
        refine len_mono (le_inf ((act_mono _ inf_le_left).trans ?_) ((act_mono _ inf_le_right).trans ?_)) le_rfl (by within)
        · rw [w.act_jet acts]; refine act_mono _ ?_; grw [act_twist, w.jet_le]; simp
        · grw [act_twist, w.jet_le, lat_le_ball]; simp [-map_add]

theorem share_eq_zero (h : ∀ᶠ y in v.mean.ae, (a y).lattice ≤ ball t) (l : s < t) : share v s a = 0 :=
  (v.mean.congr_ae (g := fun _ => 0) (h.mono fun _ h => (((Bop.deep_iff.2 h).small le_rfl).count_le l).antisymm (Bop.count_nonneg ..))).trans (by simp)

theorem share_le_of_length (l : s < t) (e : v.length s t a = w.length s t y) : share v s a ≤ share w t y :=
  le_of_mul_le_mul_left ((Flags.le_length v a l.le).trans (e.trans_le (Flags.length_le w y l.le))) (sub_pos.2 l)

variable [v.Good]

theorem exists_row {J : Type} [Fintype J] {D : J → Filling.Divisor n} {r c : J → Y.Pt → Bop K} (hr : ∀ j, Y.Acts (D j) B (r j)) (hc : ∀ j, Y.Acts (D j) A (c j))
    {Z} (l : Z ≤ v.lattice B)
    (h : ∀ z ∈ Z, ∃ x : ∀ j, _, (∀ j, x j ∈ v.lattice (D j)) ∧ ∑ j, Y.app (D j) A (c j) (x j) = 0 ∧ ∑ j, Y.app (D j) B (r j) (x j) = z) :
    ∃ u : J → Y.Pt → Bop K, (∀ j, v.Integral (D j) (u j)) ∧ ∑ j, c j * u j =ᶠ[Y.large] 0 ∧
      ∀ θ, len Z (twist θ (v.lattice B)) ≤ rk (Y.frame B) * v.depth B θ (∑ j, r j * u j) := by
  let π (j) : K.Map (Σ j, Fin (Y.dim (D j))) (Fin (Y.dim (D j))) := .ofMat (.pull fun i => ⟨j, i⟩)
  obtain ⟨X, e⟩ := FilledFibreForms.exists_act_ball (M := (inter fun j => (π j).submodulePreimage (v.lattice (D j))) ⊓
      ((∑ j, (Y.act (D j) A (c j)).comp (π j)).submodulePreimage ⊥ ⊓ (∑ j, (Y.act (D j) B (r j)).comp (π j)).submodulePreimage Z)) <| inf_le_left.trans_within <| by
    rw [← sigma_ball]; exact Within.inter fun j => by simpa [π, Lin.Map.submodulePreimage] using (v.bounded (D j)).comap _
  have k := e.le
  simp only [le_inf_iff, le_inter_iff, ← act_le_iff] at k
  have sum (F) (c : J → _) : (∑ j, (Y.act (D j) F (c j)).comp ((π j).comp X)).act (ball 0) = (∑ j, (Y.act (D j) F (c j)).comp (π j)).act (X.act (ball 0)) := by
    rw [← act_comp]; congr 1; ext1; simp
  obtain ⟨u, m, H⟩ := v.exists_forms (A := Bool) (F := (cond · A B)) (c := (cond · c r)) (fun j => (π j).comp X) (fun j => (act_comp ..).trans_le (k.1 j)) (Bool.rec hr hc)
  have eq := (sum B r).trans <| k.2.2.antisymm fun z m => by
    obtain ⟨x, a, b, rfl⟩ := h z m
    exact mem_act _ |>.2 ⟨fun j => x j.1 j.2, e.ge (by simpa [π, mem_preact] using ⟨a, b, m⟩), by simp [π]⟩
  exact ⟨u, (m · |>.1), Frames.List.Vanishes.eq_zero fun t => (H true).1 t (((sum A c).trans_le k.2.1).trans bot_le), fun θ => eq ▸ (H false).2.2 θ (eq.trans_le l)⟩

theorem exists_source (ha : Y.Acts E A a) (hy : Y.Acts E B y) {S : Finset _} (le : ∀ C ∈ S, C ≤ A) {M} (b : M ≲ v.lattice E)
    (l : (Y.act E A a).act M ≤ S.sup fun C => (Y.act C A 1).act (v.lattice C)) (s t) : ∃ c ∈ Y.forms E, ∃ z : S → _, (∀ C, v.Integral C.1 (z C)) ∧
      a * c =ᶠ[Y.large] ∑ C, z C ∧ len ((Y.act E B y).act M ⊓ level v B s) (level v B t) ≤ rk (Y.frame B) * v.length s t (y * c) := by
  obtain ⟨N, b⟩ := b
  have scale {F a} (h : Y.Acts E F a) (r) : (Y.act E F (pw r * a)).act (twist N M) = twist (r + N) ((Y.act E F a).act M) := by
    rw [h.act_power_mul, act_comp, act_scalarMap, act_twist, twist_twist]
  obtain ⟨u, m, z, r⟩ := exists_row v (J := Option S) (A := A) (B := B) (D := (·.elim E (·.1))) (r := (·.elim (pw (-(s + v.height B) - N) * y) 0))
    (c := (·.elim (pw (-N) * a) fun _ => 1)) (Option.rec (hy.acts_power_mul _) fun _ => .zero) (Option.rec (ha.acts_power_mul _) fun C => .one (le _ C.2))
    (inf_le_right (a := (Y.act E B (pw (-(s + v.height B) - N) * y)).act (twist N M))) fun _ ⟨h, _⟩ => by
      obtain ⟨x, m, rfl⟩ := (mem_act _).1 h
      have : Y.app E A (pw (-N) * a) x ∈ (Y.act E A (pw (-N) * a)).act (twist N M) := (mem_act _).2 ⟨x, ‹_›, rfl⟩
      rw [scale ha, neg_add_cancel, twist_zero] at this
      obtain ⟨z, k, e⟩ := FilledFibreForms.exists_sum_eq (neg_mem ((l.trans (Finset.sup_attach ..).ge) this))
      choose z k q using fun C => (mem_act _).1 (k C)
      refine ⟨Option.rec x z, Option.rec (b ‹_›) k, ?_, ?_⟩ <;> rw [Fintype.sum_option]
      · exact add_eq_zero_iff_eq_neg'.2 ((Finset.sum_congr rfl fun C _ => q C).trans e)
      · exact add_eq_left.2 (Finset.sum_eq_zero fun C _ => show Y.app C B 0 (z C) = 0 by simp [Frames.app])
  have comm (r) (a b : Y.Pt → Bop K) : a * (pw r * b) = pw r * a * b := by rw [← mul_assoc, power_comm₂]
  refine ⟨pw (-N) * u none, Y.mul_mem' (Y.const_mem _) (m none).mem (zero_add _), fun C => -u C, fun C => (m C).neg,
    z.mono fun _ e => by rw [comm]; simpa [eq_neg_iff_add_eq_zero] using e, ?_⟩
  convert r (t - s) using 1
  · rw [scale hy, ← len_twist (s + v.height B) (_ ⊓ v.lattice B) (twist (t - s) (v.lattice B)) (by within)]
    simp only [level, Hom.map_inf, twist_twist]; ring_nf; rw [twist_zero]
  · simp only [Frames.List.depth, Fintype.sum_option, Option.elim, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    rw [comm, mul_assoc, mul_assoc, v.length_power_mul, v.length_power_mul]; congr 2 <;> ring

theorem exists_normal (m : a ∈ Y.forms A) (E) (e : 0 < ε) (p : 0 < θ) : ∃ c ∈ Y.forms E, (∀ᶠ y in v.mean.ae, ((a * c) y).lattice ≤ ball 0) ∧
    volume E * v.rank a - ε ≤ volume (A + E) * share v θ (a * c) := by
  wlog o : Off Y.sites a
  · obtain ⟨g, o⟩ := Y.exists_off Y.countable m
    obtain ⟨c, k, h⟩ := this v (Y.perm_mem g m) E e p o
    rw [← smul_inv_smul g c, ← smul_mul'] at h
    exact ⟨_, Y.perm_mem g⁻¹ k, by simpa only [share, Pi.smul_apply g, Bop.count_perm, Bop.lattice_perm, move_le_ball, v.rank_perm] using h⟩
  have h : Y.Acts E (A + E) a := .of_mem m o
  obtain ⟨M, X, b, eq, r⟩ := exists_lat ((v.jet _ (A + E)).comp (Y.act E (A + E) a)) (v.lattice E) (mul_pos Y.unit_pos e)
  rw [act_comp] at eq
  rw [Lin.Map.image_comp, v.rk_jet (h.image_le _), v.span_lattice, h.image_frame] at r
  have l : (Y.act E (A + E) a).act (twist (-v.height (A + E)) M) ≤ twist 0 (v.lattice (A + E)) :=
    (v.le_twist_iff (h.act_le_sub _)).2 (by grw [act_twist, act_twist, eq, lat_le_ball]; simp)
  obtain ⟨c, mc, z, i, q, len⟩ := exists_source v h h (S := {A + E}) (M := twist (-v.height (A + E)) M) (by simp) (by within)
    (by simpa [Y.act_self (v.lattice_le_sub _)] using l) (-v.height (A + E)) (θ - v.height (A + E))
  rw [level, neg_add_cancel, inf_eq_left.2 l, v.len_eq_jet _ (l.trans_within (by within)), act_twist, act_twist, eq, add_sub_cancel_right, sub_eq_neg_add θ, ← twist_ball,
    len_twist _ (lat X) (ball θ), len_lat_ball _ p.le] at len
  refine ⟨pw (v.height (A + E)) * c, Y.mul_mem' (Y.const_mem _) mc, ?_⟩
  rw [← mul_assoc, ← power_comm₂, mul_assoc]
  constructor
  · filter_upwards [v.ae_le q, (i default).vanishes.ae] with y (q : _ = _) i
    rw [Pi.mul_apply, FilledFibreForms.lattice_power_mul, q, Fintype.sum_unique, twist_le_iff]; simpa using i
  · have a := Flags.length_le v (pw (v.height (A + E)) * (a * c)) p.le
    have b := v.le_rk_act h
    rw [v.length_power_mul, zero_sub, sub_eq_neg_add θ, sub_zero] at a
    have := rk_nonneg (Y.frame (A + E))
    grw [a, mul_left_comm, mul_le_mul_iff_right₀ p] at len
    simp only [Y.rk_frame] at b len
    exact le_of_mul_le_mul_left (by linarith) Y.unit_pos

theorem exists_normal_wide (m : a ∈ Y.ring) (e : 0 < ε) (p : 0 < θ) :
    ∃ c : Y.ring, (∀ᶠ y in v.mean.ae, ((a * c.1) y).lattice ≤ ball 0) ∧ Y.gauss.rank a - ε ≤ share v θ (a * c.1) := by
  have := v.neZero
  obtain ⟨A, m⟩ := m
  have h := Divisor.ample_std (n := n)
  obtain ⟨t, l, pos⟩ := (((h.tendsto_volume A).eventually_lt_const (lt_add_of_pos_right _ (half_pos e))).and (eventually_gt_atTop 0)).exists
  have big := (h.smul pos).volume_pos
  obtain ⟨c, mc, i, r⟩ := exists_normal v m (t • .std n 1) (mul_pos big (half_pos e)) p
  obtain ⟨s₀, s₁⟩ := Flags.share_mem v θ (a * c)
  rw [div_lt_iff₀ big] at l; rw [v.rank_eq Y.gauss m] at r
  exact ⟨⟨c, _, mc⟩, i, le_of_mul_le_mul_left (by dsimp only; nlinarith [mul_le_mul_of_nonneg_left s₁ (mul_pos big e).le]) big⟩

end SteinbergForms.Cover.Levels
