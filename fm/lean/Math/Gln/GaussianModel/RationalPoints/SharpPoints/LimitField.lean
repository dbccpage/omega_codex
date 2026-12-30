import Gln.GaussianModel.RationalPoints.SharpPoints.TermwiseAction
import Gln.GaussianModel.RationalPoints.ProfileCalculus.Defs

noncomputable section
namespace GaussianFoundations
open Lin.Sub Filter Topology Rules Limit
variable {L L' : Lin} [World L] [World L'] {Z : Flow} {ι : Type} [Finite ι]

theorem Limit.To.eventually_h0_lt {Λ : Power L L'} {X : ℕ → L.Sub ι} {Y} (t : Λ.To X Y) {w a : ℝ} (l : h0 ⊥ Y w < a) :
    ∀ᶠ n in hyperfilter ℕ, h0 ⊥ (X n) w < a := by
  obtain ⟨B, s, b, -⟩ := Λ.exists_lim_of_ht (X := fun n => peak (X n) w) (C := |w| * Nat.card ι) (.of_forall fun n => ⟨subbundle_peak .., by
    linarith [h0_eq_peak (X n) w, h0_bot_nonneg (X n) w, mul_le_mul (le_abs_self w) (rk_le_card (peak (X n) w)) (rk_nonneg _) (abs_nonneg w)]⟩)
  have h := le_h0_bot b (s.le t fun _ => peak_le ..) w
  have e := half_pos (sub_pos.2 l)
  filter_upwards [s.eventually_lt (fun _ => subbundle_peak ..) (sub_lt_self _ e), (s.tendsto_rk.const_mul w).eventually_lt_const (lt_add_of_pos_right _ e)]
    with n p q
  rw [div_one] at p; linarith [h0_eq_peak (X n) w]

variable [Sheaves L] [Places L]

theorem Curve.approximates (c : Curve L Z) : c.Alg.Approximates := fun ι _ A Y b a y pos => by
  obtain _ | _ := isEmpty_or_nonempty ι
  · obtain rfl : Y = A := by ext x; simp [Subsingleton.elim x 0]
    exact ⟨_, a, y, le_rfl⟩
  obtain ⟨S, cS, oA, oY⟩ := Site.exists_large ((eventually_on A).and (eventually_on Y))
  obtain ⟨Φ, p, const, oΦ⟩ := c.C.ample.exists_packing ι cS
  have n := c.C.neutral const; have aΦ := c.alg_of_const const; have iA := On.indep_compl oA oΦ; have iY := On.indep_compl oY oΦ
  obtain ⟨T, aT, t, h⟩ : ∃ T, c.Alg T ∧ Bdl T ∧ ht T + b * dist T (pack Φ A) ≤ ht (pack Φ Y) + b * dist (pack Φ Y) (pack Φ A) := by
    refine ⟨_, c.alg_smoothing (c.Alg.pack aΦ a) (2 * b) b, subbundle_smoothing .., ?_⟩
    have := le_hp (Bdl.pack n.1 y) (2 * b) (pack Φ A) b
    rw [hp_eq, abs_of_nonneg (by positivity)] at this
    simp only [dist_eq_two_mul_excess]; linarith
  have q := p.along ι
  have u : Bdl ((unpack Φ T).left ι) := Bdl.left (Bdl.unpack n.1 t)
  have le (T) : (unpack Φ T).left ι ≤ (packBase Φ).pow _ := fun x m => mem_pow.2 fun i => mem_pow.1 (p.packs.unpack_le T (mem_left.1 m i.2)) i.1
  have e : A = pack (packAlong ι Φ) ((unpack Φ (pack Φ A)).left ι) := by
    conv_lhs => rw [← p.pack_left iA, ← q.pack_inf_base]
    congr 1; ext; simp [p.packs.unpack_pack, forall_and]; exact fun _ => forall_comm
  refine ⟨_, c.Alg.pack (c.Alg.packAlong aΦ) (c.Alg.left (κ := ι) (c.Alg.unpack aΦ aT)), Bdl.pack (Bdl.packAlong n.1) u, ?_⟩
  conv_lhs => rw [e, ← q.dist_unpack, q.unpack_pack, q.unpack_pack, inf_eq_left.2 (le _), inf_eq_left.2 (le _)]
  rw [q.ht_pack_of_le (Neutral.packAlong n) u (le _), ht_left (Bdl.unpack n.1 t), p.packs.ht_unpack n t, dist_left, p.packs.dist_unpack]
  rw [p.ht_pack n y iY, p.dist_pack iY iA, ← mul_div_assoc, ← add_div, le_div_iff₀ (Nat.cast_pos.2 Nat.card_pos)] at h
  linarith

namespace Points

structure Flat (c : Curve L Z) (L' : Lin) [World L'] extends Power L L'

namespace Flat
variable {c : Curve L Z} (Λ : Flat c L') {X X' : ℕ → L.Sub ι} {A : L.Sub ι} {Y Y' : L'.Sub ι} {S T : Set Site} {z u : Z.Seq}

def K : Class L' := Λ.cls fun _ => c.Alg

def C : Class L' := Λ.cls fun _ => c.C.toClass

theorem C_le_K : Λ.C ≤ Λ.K := fun _ _ _ ⟨_, t, h⟩ => ⟨_, t, fun n => c.alg_of_const (h n)⟩
theorem C_le_strict : Λ.C ≤ Λ.Strict := fun _ _ _ ⟨_, t, h⟩ => ⟨_, t, fun n => c.C.neutral (h n)⟩
theorem C_le_neutral : Λ.C ≤ Neutral := Λ.C_le_strict.trans Λ.strict_le
theorem K_emb (h : c.Alg A) : Λ.K (Λ.emb A) := ⟨_, Λ.to_emb A, fun _ => h⟩
theorem C_emb (h : c.C A) : Λ.C (Λ.emb A) := ⟨_, Λ.to_emb A, fun _ => h⟩
theorem K_perm (g) : Λ.K Y → Λ.K (perm g Y) := fun ⟨_, t, h⟩ => ⟨_, Λ.to_perm g t, fun n => c.alg_perm.2 (h n)⟩
theorem C_perm (g) : Λ.C Y → Λ.C (perm g Y) := fun ⟨_, t, h⟩ => ⟨_, Λ.to_perm g t, fun n => c.const_perm.2 (h n)⟩

theorem ample_C : Λ.C.Ample :=
  ⟨⟨Λ.closed_cls _, fun g _ => Λ.C_perm g⟩, fun ι _ _ => let ⟨_, p, h⟩ := c.C.ample.packing ι; ⟨_, p.hom Λ.emb.toHom, Λ.C_emb h⟩⟩

theorem ample_K : Λ.K.Ample := ⟨⟨Λ.closed_cls _, fun g _ => Λ.K_perm g⟩, fun ι _ _ => (Λ.ample_C.packing ι).imp fun _ h => ⟨h.1, Λ.C_le_K h.2⟩⟩

structure Optimal (X : ℕ → L.Sub ι) (Y : L'.Sub ι) : Prop extends Λ.Best X Y where
  alg (n) : c.Alg (X n)

namespace Optimal
variable {Λ} (h : Λ.Optimal X Y)
include h

theorem mem : Λ.K Y := ⟨_, h.lim, h.alg⟩
theorem tendsto : Tendsto (fun n => ht (X n)) (hyperfilter ℕ) (𝓝 (ht Y)) := by simpa using h.tendsto_ht

theorem tendsto_h0 (w : ℝ) : Tendsto (fun n => h0 ⊥ (X n) w) (hyperfilter ℕ) (𝓝 (h0 ⊥ Y w)) := by
  simpa using Λ.tendsto_h0 Λ.best_bot h.toBest (fun _ => bot_le) (tendsto_const_nhds (x := w))

protected theorem perm (g) : Λ.Optimal (fun n => perm g (X n)) (perm g Y) :=
  ⟨⟨Λ.to_perm g h.lim, by simp [h.bdl], by simpa [ht_perm, h.bdl, h.finiteHeight_of_best] using h.tendsto⟩, by simp [h.alg]⟩

theorem sup (h' : Λ.Optimal X' Y') (l : Y' ≤ Y) : Λ.Optimal (fun n => X n ⊔ X' n) Y :=
  ⟨h.toBest.sup h'.toBest l, fun n => c.Alg.sup (h.alg n) (h'.alg n)⟩

theorem inf (h' : Λ.Optimal X' Y') (l : Y ≤ Y') : Λ.Optimal (fun n => X n ⊓ X' n) Y :=
  ⟨h.toBest.inf h'.toBest l, fun n => c.Alg.inf (h.alg n) (h'.alg n)⟩

end Optimal

theorem optimal_emb (a : c.Alg A) (b : Bdl A) : Λ.Optimal (fun _ => A) (Λ.emb A) :=
  ⟨⟨Λ.to_emb A, fun _ => b, by simpa [Λ.emb.ht_eq b] using tendsto_const_nhds⟩, fun _ => a⟩

theorem optimal_const (t : Λ.To X Y) (h : ∀ n, c.C (X n)) : Λ.Optimal X Y :=
  ⟨t.best_of_neutral fun n => c.C.neutral (h n), fun n => c.alg_of_const (h n)⟩

theorem exists_optimal (m : Λ.K Y) (b : Bdl Y) : ∃ X, Λ.Optimal X Y := by
  obtain ⟨A, t, a⟩ := m
  obtain ⟨V, v⟩ := Λ.exists_best b
  obtain ⟨X, e, q, s, h⟩ := Λ.diagonal (q := fun _ (X : L.Sub ι) => c.Alg X ∧ Bdl X) (p := fun ε n X => dist X (A n) ≤ ε ∧ ht X ≤ ht Y + ε)
    (fun _ => ⟨⊥, by simp⟩) fun ε pos => by
      have := ht_nonneg b
      obtain ⟨r, p, e⟩ : ∃ r > 0, r * ε = ht Y + ε := ⟨(ht Y + ε) / ε, by positivity, by field_simp⟩
      filter_upwards [(v.tendsto_ht.add ((v.lim.dist_zero t).const_mul r)).eventually_lt_const (u := ht Y + ε) (by simpa)] with n l
      obtain ⟨X, m, x, k⟩ := c.approximates (a n) (v.bdl n) p.le
      rw [div_one] at l
      exact ⟨X, ⟨m, x⟩, by nlinarith [ht_nonneg x], by nlinarith [@dist_nonneg _ _ X (A n)]⟩
  exact ⟨X, (t.congr_dist (squeeze_zero' (by simp) (h.mono fun _ h => h.1) s)).best (fun n => (q n).2) (s.const_add (ht Y)) (by simp)
    (h.mono fun _ h => by simpa using h.2), fun n => (q n).1⟩

theorem exists_optimal_on (m : Λ.K Y) (b : Bdl Y) (o : On S Y) (l : S ⊆ T) (i : (T \ S).Infinite) : ∃ X, Λ.Optimal X Y ∧ ∀ n, On T (X n) :=
  let ⟨_, h⟩ := Λ.exists_optimal m b; let ⟨_, t, o⟩ := Λ.exists_move h.lim o l i
  ⟨_, ⟨⟨t, by simp [h.bdl], by simpa [ht_perm, h.bdl] using h.tendsto⟩, by simp [h.alg]⟩, o⟩

theorem infinite_compl_diff (s : S.Countable) (t : T.Countable) : (Sᶜ \ T).Infinite := fun f =>
  Set.not_countable_univ (((s.union t).union f.countable).mono fun x _ => by simp; tauto)

theorem exists_optimal_off (m : Λ.K Y) (b : Bdl Y) (s : S.Countable) (o : On Sᶜ Y) : ∃ X, Λ.Optimal X Y ∧ ∀ n, On Sᶜ (X n) :=
  let ⟨_, l, t, o⟩ := On.exists_countable o; Λ.exists_optimal_on m b o l (infinite_compl_diff s t)

theorem exists_alg_on (m : Λ.K Y) (o : On S Y) (l : S ⊆ T) (i : (T \ S).Infinite) : ∃ X, Λ.To X Y ∧ ∀ n, c.Alg (X n) ∧ On T (X n) :=
  let ⟨_, t, h⟩ := m; let ⟨_, t, o⟩ := Λ.exists_move t o l i; ⟨_, t, fun n => ⟨c.alg_perm.2 (h n), o n⟩⟩

theorem exists_const_on (m : Λ.C Y) (o : On S Y) (l : S ⊆ T) (i : (T \ S).Infinite) : ∃ X, Λ.To X Y ∧ ∀ n, c.C (X n) ∧ On T (X n) :=
  let ⟨_, t, h⟩ := m; let ⟨_, t, o⟩ := Λ.exists_move t o l i; ⟨_, t, fun n => ⟨c.const_perm.2 (h n), o n⟩⟩

theorem exists_const_off (m : Λ.C Y) (s : S.Countable) (o : On Sᶜ Y) : ∃ X, Λ.To X Y ∧ ∀ n, c.C (X n) ∧ On Sᶜ (X n) :=
  let ⟨_, l, t, o⟩ := On.exists_countable o; Λ.exists_const_on m o l (infinite_compl_diff s t)

theorem acts (z : Z.Seq) : Λ.Acts fun n => c.tr (z n) :=
  Λ.acts_of_ht (fun _ => c.approximates) ((z.tendsto_exp.eventually_lt_const (lt_add_one _)).mono fun _ l _ _ _ a b =>
    (c.bundle_translate_and_height a b _).imp_right fun e => e.trans_le (mul_le_mul_of_nonneg_right l.le (ht_nonneg b)))

@[irreducible] def tr (z : Z.Seq) : PartialRankEmbedding Λ.K L' := (Λ.acts z).emb

theorem to_tr (z : Z.Seq) (t : Λ.To X Y) (a : ∀ n, c.Alg (X n)) : Λ.To (fun n => c.tr (z n) (X n)) (Λ.tr z Y) := by
  unfold tr; exact (Λ.acts z).to_emb t a

theorem K_tr (z) : Λ.K Y → Λ.K (Λ.tr z Y) := fun ⟨_, t, a⟩ => ⟨_, Λ.to_tr z t a, by simp [a]⟩

theorem tr_one : Λ.K Y → Λ.tr 1 Y = Y := fun ⟨_, t, a⟩ => (Λ.to_tr 1 t a).unique (by simpa using t)

theorem tr_tr (z u) : Λ.K Y → Λ.tr u (Λ.tr z Y) = Λ.tr (z * u) Y := fun ⟨_, t, a⟩ =>
  (Λ.to_tr u (Λ.to_tr z t a) (by simp [a])).unique (by simpa using Λ.to_tr (z * u) t a)

theorem tr_const (z) : Λ.C Y → Λ.tr z Y = Y := fun ⟨_, t, a⟩ => (Λ.to_tr z t fun n => c.alg_of_const (a n)).unique (t.congr (.of_forall fun n => (c.tr_const (a n)).symm))

theorem tr_perm (z g) : Λ.K Y → Λ.tr z (perm g Y) = perm g (Λ.tr z Y) := fun ⟨_, t, a⟩ =>
  (Λ.to_tr z (Λ.to_perm g t) (by simp [a])).unique (by simpa using Λ.to_perm g (Λ.to_tr z t a))

theorem on_tr (z) (m : Λ.K Y) : On S Y → On S (Λ.tr z Y) := fun ⟨T, l, t, h⟩ => ⟨T, l, t, fun g e => by rw [← Λ.tr_perm z g m, h g e]⟩

theorem tr_emb (z) (a : c.Alg A) : Λ.tr z (Λ.emb A) = Λ.emb (c.tr z.lim A) :=
  (Λ.to_tr z (Λ.to_emb A) fun _ => a).unique ((Λ.to_emb _).congr_dist (tendsto_iff_dist_tendsto_zero.1 (((c.continuous_tr A).tendsto _).comp z.tendsto)))

theorem ht_tr_le (z) (m : Λ.K Y) (b : Bdl Y) : Bdl (Λ.tr z Y) ∧ ht (Λ.tr z Y) ≤ Z.exp z.lim * ht Y :=
  let ⟨_, h⟩ := Λ.exists_optimal m b
  (Λ.to_tr z h.lim h.alg).ht_le_of_tendsto (.of_forall fun n => by simp [c.bundle_translate_and_height (h.alg n) (h.bdl n)]) (z.tendsto_exp.mul h.tendsto)

theorem bundle_translate₂ (z) (m : Λ.K Y) (b : Bdl Y) : Bdl (Λ.tr z Y) := (Λ.ht_tr_le z m b).1

theorem ht_tr (z) (m : Λ.K Y) (b : Bdl Y) : ht (Λ.tr z Y) = Z.exp z.lim * ht Y := (Λ.ht_tr_le z m b).2.antisymm <| by
  simpa [Λ.tr_tr _ _ m, Λ.tr_one m, le_inv_mul_iff₀ (Z.exp_pos _)] using (Λ.ht_tr_le z⁻¹ (Λ.K_tr z m) (Λ.bundle_translate₂ z m b)).2

variable {Λ} in
theorem Optimal.tr (h : Λ.Optimal X Y) (z : Z.Seq) : Λ.Optimal (fun n => c.tr (z n) (X n)) (Λ.tr z Y) :=
  have e n := c.bundle_translate_and_height (h.alg n) (h.bdl n)
  ⟨⟨Λ.to_tr z h.lim h.alg, by simp [e], by simpa [e, Λ.ht_tr z h.mem h.finiteHeight_of_best] using z.tendsto_exp.mul h.tendsto⟩, by simp [h.alg]⟩

end Flat
end Points
end GaussianFoundations
