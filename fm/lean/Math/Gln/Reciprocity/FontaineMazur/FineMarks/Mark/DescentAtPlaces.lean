import Gln.Reciprocity.FontaineMazur.FineMarks.Mark.VectorLength
import Gln.Reciprocity.FontaineMazur.FineMarks.Mark.MarkovInequality
import Gln.Reciprocity.FontaineMazur.Boxes.Excess.Main
import Gln.Reciprocity.FontaineMazur.Boxes.Tight.Main

noncomputable section

open Real Finset Filter NumberField FontaineMazurTheory.Traces FontaineMazurTheory.Boxes FontaineMazurTheory.Fine.Descent
open scoped BigOperators

namespace FontaineMazurTheory.Fine

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} {g k L : ℕ}

theorem tiny_eq : ∃ e ≥ 2, ∀ T : ℕ, tiny T = ((T : ℝ) ^ e)⁻¹ := ⟨1000, by norm_num, fun _ => rfl⟩

theorem tiny_le_tiny {T T' : ℕ} (pos : 0 < T) (le : T ≤ T') : tiny T' ≤ tiny T := by
  obtain ⟨e, -, eq⟩ := tiny_eq
  rw [eq, eq]; gcongr

def sizes (g k : ℕ) : ℕ := g ^ 100 ^ k

@[simp] theorem sizes_zero : sizes g 0 = g := by simp [sizes]

theorem sizes_succ : sizes g (k + 1) = sizes g k ^ 100 := by rw [sizes, pow_succ, pow_mul, sizes]

theorem sizes_mono (h : 2 ≤ g) : Monotone (sizes g) := fun _ _ le =>
  Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) le)

theorem mul_le_sizes (h : 2 ≤ g) : 2 ^ k * g ≤ sizes g k :=
  (Nat.mul_le_mul_right g (Nat.pow_le_pow_left h k)).trans
    (Nat.pow_le_pow_right (i := k + 1) (by omega) (Nat.lt_pow_self (by omega)))

theorem le_sizes (h : 2 ≤ g) : g ≤ sizes g k := sizes_zero.ge.trans (sizes_mono h k.zero_le)

theorem sum_inv_sizes_le (h : 2 ≤ g) (K : ℕ) : ∑ k ∈ range K, (sizes g k : ℝ)⁻¹ ≤ 2 * (g : ℝ)⁻¹ := by
  grw [← sum_geometric_two_le K, sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [one_div, inv_pow, ← mul_inv]
  exact inv_anti₀ (by positivity) (mod_cast mul_le_sizes h)

attribute [irreducible] sizes

namespace Member

variable (T : Member B W)

variable (L) in
def multiples (x : T.M) (b : ℕ) : Set (T.Reg (2 * L)) := {f | ∃ a, ‖B.emb a / B.radix ^ b‖ ≤ B.radius ∧ T.multiple L a x = f}

variable (L) in
abbrev timesGen : T.Reg (2 * L) →+ T.Reg (2 * L) := DistribSMul.toAddMonoidHom _ B.gen

theorem iterate_timesGen (a x) (k : ℕ) : (T.timesGen L)^[k] (T.multiple L a x) = T.multiple L (B.ϖ ^ k * a) x := by
  change (B.gen • ·)^[k] _ = _
  simp [multiple_apply, mul_smul]

theorem balls (x : T.M) : Balls (T.timesGen L) (T.multiples L x) where
  zero b := ⟨0, by simpa [div_eq_mul_inv] using B.norm_seed_le (n := 0) 0, by simp [multiple_apply]⟩
  add := by
    rintro b _ _ ⟨a, h, rfl⟩ ⟨a', h', rfl⟩
    refine ⟨a + a', ?_, by simp [multiple_apply, add_smul]⟩
    grw [pow_add, ← div_div, B.norm_div_radix_pow_le, map_add, div_eq_mul_inv (_ + _), add_mul, norm_add_le,
      ← div_eq_mul_inv, ← div_eq_mul_inv, h, h']
    linarith
  map := by
    rintro b _ ⟨a, h, rfl⟩
    refine ⟨B.ϖ ^ 1 * a, h.trans_eq' (congrArg _ ?_), (T.iterate_timesGen a x 1).symm⟩
    ext w; simp [pow_succ', mul_div_mul_left]

structure Roomy (C : ℕ) (S : W.Stage) (q L : ℕ) (δ X : ℝ) : Prop where
  prime : q.Prime
  good : q ∉ W.bad
  level : S.level ≤ T.kernel (2 * L)
  deep : q ^ 2 * (((2 * L : ℕ) : ℝ) + 2) ^ C ≤ δ
  le : δ ≤ X

namespace Roomy

variable {T} {C C' q : ℕ} {S : W.Stage} {δ X : ℝ} (h : T.Roomy C S q L δ X)
include h

theorem one_le : (1 : ℝ) ≤ q := mod_cast h.prime.one_le

theorem pos : 0 < δ := h.deep.trans_lt' (by have := h.one_le; positivity)

theorem pos' : 0 < X := h.pos.trans_le h.le

theorem mono (le : C' ≤ C) : T.Roomy C' S q L δ X :=
  { h with deep := h.deep.trans' (by gcongr; norm_cast; omega) }

theorem up (j : ℕ) : T.Roomy C S q L δ (q ^ j * X) :=
  { h with le := h.le.trans (le_mul_of_one_le_left h.pos'.le (one_le_pow₀ h.one_le)) }

theorem mul_pow_le : q * (((2 * L : ℕ) : ℝ) + 2) ^ C ≤ X :=
  (h.deep.trans h.le).trans' (by gcongr; exact le_self_pow₀ h.one_le two_ne_zero)

theorem pow_le {a : ℕ} (le : a ≤ 2 * L + 2) : (a : ℝ) ^ C ≤ X := by
  grw [← h.mul_pow_le, ← h.one_le, one_mul]; gcongr; exact mod_cast le

end Roomy

theorem eventually_short {c : ℝ} (pos : 0 < c) (m : ℕ) : ∀ᶠ g : ℕ in atTop, ∀ {S : W.Stage} {L G t : ℕ} {X γ x} {β : S.Pairing}
    {Y : ℕ → Box S.toPoints (T.Reg (2 * L))}, 0 < X → (Y t).IsBoxAtFrequencyAndSheet T.reader t X γ → t ≤ g → 2 * g ≤ L → g ≤ G → G ≤ g ^ m →
    T.HasLength β Y x c (tiny (G ^ 3)) → (Y t).Short β (T.multiples L x (L - 2 * g)) (tiny G) := by
  obtain ⟨C, bounds⟩ := T.reader.box_bounds W
  obtain ⟨e, he, eq⟩ := tiny_eq
  filter_upwards [eventually_error_le_tiny B (mul_pos pos T.slopeBound_pos) (m * 3), eventually_ge_atTop (C + 8)]
    with g small large S L G t X γ x β Y hX h ht hL le le' length 𝒮 _ _ d mem
  choose a ha hd using mem
  have moved := length t (by omega) a (B.radius / 2 ^ g) fun z => by
    have : B.radix ^ t * (B.emb (a z) / B.radix ^ L) = B.emb (a z) / B.radix ^ (L - 2 * g) * B.radix ^ t / B.radix ^ (2 * g) := by
      rw [div_mul_eq_mul_div, div_div, ← pow_add, Nat.sub_add_cancel hL, mul_comm, div_mul_eq_mul_div]
    grw [this, B.norm_mul_div_le _ (by omega), ← ha z]
    gcongr; exacts [one_le_two, by omega]
  have G8 : (8 : ℝ) ≤ G := mod_cast (by omega : 8 ≤ G)
  grw [← mul_assoc, ← Base.error, small (G ^ 3) (pow_pos (by omega) _) (by rw [pow_mul]; gcongr), funext hd] at moved
  have norm : ‖(Y t).pt id‖ ≤ G := le_of_sq_le_sq (by
    grw [h.pt_id hX (by omega), (bounds S (by omega) one_pos hX γ).1, sq]; gcongr <;> omega) G.cast_nonneg
  have := (Y t).disagreement_sq_le_of_moved_le β d 0 norm (moved.trans_eq' (by rw [sub_zero]))
  rw [Box.pt_displace_zero'] at this
  refine le_of_sq_le_sq (this.trans ?_) (by rw [eq]; positivity)
  have : (G : ℝ) ^ 2 ≤ G ^ e := pow_le_pow_right₀ (by linarith) he
  rw [eq, eq, Nat.cast_pow, pow_right_comm]
  field_simp; nlinarith

theorem mostly_high : ∀ᶠ C in atTop, ∀ᶠ G : ℕ in atTop, ∀ {S q L δ X t}, T.Roomy C S q L δ X → t ≤ G → G ≤ L → ∀ γ : S.Place q → Γ,
    Mostly (G : ℝ)⁻¹ fun v => (S.atDepth v δ).pair (T.high S.toPoints (2 * G) (2 * L)) (T.reader.box S t (2 * L) 1 X (γ v)) ≤ tiny G := by
  obtain ⟨e, -, eq⟩ := tiny_eq
  obtain ⟨C, high⟩ := T.isIntegral.high_pair_le (e + 1)
  have top : Tendsto (fun G : ℕ => 2 * (G : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  filter_upwards [eventually_ge_atTop C] with C' le
  filter_upwards [top.eventually ((isLittleO_log_id_atTop.const_mul_left (C : ℝ)).bound (c := 1 / 4) (by norm_num)),
    eventually_ge_atTop 1] with G small one S q L δ X t h ht hG γ
  have h := h.mono le
  refine mostly_le (by rw [eq]; positivity) (fun v => (T.reader.inner_info_box_nonneg S (by omega) one_pos h.pos' _ _).trans
    (Points.Pairing.inner_le_pair ..)) ((high S h.level ?_ (by omega) h.prime h.good one_pos h.mul_pow_le
      (by rw [one_mul]; exact h.deep) γ).trans ?_)
  · rw [id, norm_of_nonneg (r := _ + _) (by positivity)] at small
    have := (le_norm_self _).trans small
    rify at ht one ⊢; linarith
  · rw [eq, ← mul_inv, ← pow_succ']; gcongr; omega

theorem mostly_stage {c : ℝ} (pos : 0 < c) (m : ℕ) : ∀ᶠ C in atTop, ∀ᶠ g : ℕ in atTop, ∀ {S q L δ X t G} {γ : S.Place q → Γ}
    {Y : S.Place q → ℕ → Box S.toPoints (T.Reg (2 * L))}, T.Roomy C S q L δ X → (∀ v t, (Y v t).IsBoxAtFrequencyAndSheet T.reader t X (γ v)) →
    t ≤ g → 2 * g ≤ G → G ≤ g ^ m → G ≤ L → Mostly (g : ℝ)⁻¹ fun v => ∀ β x, T.HasLength β (Y v) x c (tiny (L ^ 3)) →
      Stage (S.atDepth v δ) β (Y v t) (Y v G) (B.levelChange₃ T.M (2 * G) (2 * L)).toAddMonoidHom (T.timesGen L)
        (T.multiples L x (L - 2 * g)) g G := by
  filter_upwards [T.mostly_high] with C high
  filter_upwards [eventually_forall_ge_atTop.2 high, T.eventually_short pos m, eventually_stage W T.reader m,
    eventually_gt_atTop 0] with g high short stage g0 S q L δ X t G γ Y h hY ht le le' hL
  have gG : g ≤ G := by omega
  refine (((high G gG h (ht.trans gG) hL γ).and (high G gG h le_rfl hL γ)).mono ?_).imp fun v k β x length => ?_
  · grw [← le]; push_cast; apply le_of_eq; ring
  · rw [← (hY v t).pt_id h.pos' (by omega), ← (hY v G).pt_id h.pos' (by omega)] at k
    exact stage ht gG le' (by omega) (by omega) h.pos' (fun _ => rfl) (hY v t) (hY v G) k.1 k.2
      (short h.pos' (hY v t) ht (by omega) gG le' (length.mono le_rfl (tiny_le_tiny (pow_pos (by omega) _) (by gcongr))))

theorem mostly_flat : ∀ᶠ C in atTop, ∀ᶠ g : ℕ in atTop, ∀ {S q L δ X} {G G' : ℕ}, T.Roomy C S q L δ X → G = g ^ 100 → G' = G ^ 100 →
    G' ≤ L → ∀ j (γ : S.Place q → Γ), Mostly (g : ℝ)⁻¹ fun v => (S.atDepth v δ).dis (T.reader.box S G (2 * G') 1 X (γ v))
      (T.reader.box S G (2 * G') 1 (q ^ j * X) (S.frob v ^ j * γ v)) ^ 2 ≤ G / g ^ 3 := by
  obtain ⟨C, flat⟩ := T.isBalanced.box_congruent T.isIntegral 100
  filter_upwards [eventually_ge_atTop C] with C' le
  filter_upwards [eventually_gt_atTop C, eventually_gt_atTop 0] with g large g0 S q L δ X G G' h eq eq' hL j γ
  have h := h.mono le
  have G0 : 0 < G := eq ▸ pow_pos g0 _
  have GG : G ≤ G' := eq' ▸ Nat.le_self_pow (by omega) _
  have := flat S (t := G) (n := 2 * G') (h.level.trans (T.kernel_anti (by gcongr))) G0 (by clear eq eq'; omega)
    (by rw [eq', mul_pow]; gcongr; norm_num) one_pos (X := X) (by simpa using h.pow_le (a := 2 * G) (by clear eq eq'; omega)) h.pos
    (by rw [one_mul]; exact h.le.trans (le_mul_of_one_le_left h.pos'.le (one_le_pow₀ (by clear eq eq'; norm_cast; omega))))
    h.prime h.good j γ
  refine mostly_le (by positivity) (fun _ => sq_nonneg _)
    (((expect_le_expect fun _ _ => le_add_of_nonneg_right (sq_nonneg _)).trans this).trans ?_)
  rw [eq, Nat.cast_pow, ← rpow_natCast_mul g.cast_nonneg]
  norm_num; field_simp; exact mod_cast large.le

theorem mostly_congruent : ∀ᶠ C in atTop, ∀ G : ℕ, ∃ θ > (0 : ℝ), ∀ {S q L δ X} {t g : ℕ}, T.Roomy C S q L δ X → δ ≤ θ * X → t ≤ G →
    0 < g → g ^ 2 ≤ G → G ≤ L → ∀ j (γ : S.Place q → Γ), Mostly (g : ℝ)⁻¹ fun v => (S.atDepth v δ).dis (T.reader.box S t (2 * G) 1 X (γ v))
      (T.reader.box S t (2 * G) 1 (q ^ j * X) (S.frob v ^ j * γ v)) ≤ (g : ℝ)⁻¹ := by
  obtain ⟨C, congruent⟩ := T.reader.box_congruent W
  filter_upwards [eventually_ge_atTop C] with C' le G
  have pos : 0 < (((2 * G : ℕ) : ℝ) + 2 + log (2 * G + 2 : ℕ)) ^ C := by positivity
  refine ⟨_, inv_pos.2 pos, fun {S q L δ X t g} h low ht g0 hg hL j γ => mostly_le (by positivity)
    (fun _ => Points.Pairing.inducedDist_nonneg ..) ((congruent S (Λ := (2 * G + 2 : ℕ)) (by omega) (h.level.trans (T.kernel_anti (by omega)))
    (by simp) one_pos ((h.mono le).pow_le (by omega)) h.pos (by rwa [one_mul, ← le_inv_mul_iff₀' pos]) h.prime h.good j γ).trans ?_)⟩
  rw [← mul_inv, ← sq]
  exact inv_anti₀ (by positivity) (by norm_cast; omega)

variable (L) in
def seedShift (t : ℕ) (x : T.M) (z : B.Digits t) : T.Reg (2 * L) := T.multiple L (B.ϖ ^ (L - t) * -B.integer z) x

theorem _root_.FontaineMazurTheory.Fine.emb_seed_div {t : ℕ} (le : t ≤ L) (z : B.Digits t) :
    B.emb (B.ϖ ^ (L - t) * -B.integer z) / B.radix ^ L = -B.seed z := by
  rw [map_mul, map_neg, B.emb_integer, map_pow, B.emb_ϖ, ← mul_neg, ← mul_assoc, ← pow_add, Nat.sub_add_cancel le]
  ext w; exact mul_div_cancel_left₀ _ (pow_ne_zero _ (B.radix_ne_zero w))

theorem eventually_card (t : ℕ) : ∀ᶠ g : ℕ in atTop,
    log (Nat.card (T.Reg (2 * g))) ≤ (g : ℝ) ^ 2 ∧ log (Nat.card (B.Digits t)) ≤ (g : ℝ) ^ 2 := by
  have top : Tendsto (fun t : ℕ => (t : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [top.eventually_ge_atTop (2 * (Module.finrank B.Adic T.M * B.unit)),
    ((tendsto_pow_atTop two_ne_zero).comp top).eventually_ge_atTop (log (Nat.card (B.Digits t)))] with g a b
  exact ⟨by rw [B.log_card_level]; push_cast; nlinarith [g.cast_nonneg (α := ℝ)], b⟩

theorem mostly_descent (t : ℕ) {c : ℝ} (pos : 0 < c) : ∀ᶠ C in atTop, ∀ᶠ g : ℕ in atTop, ∃ θ > (0 : ℝ), ∀ {S q K δ X} (j : ℕ)
    {γ : S.Place q → Γ} {Y Y' : S.Place q → ℕ → Box S.toPoints (T.Reg (2 * sizes g (K + 1)))},
    T.Roomy C S q (sizes g (K + 1)) δ X → δ ≤ θ * X → 0 < K → (∀ v t, (Y v t).IsBoxAtFrequencyAndSheet T.reader t X (γ v)) →
    (∀ v t, (Y' v t).IsBoxAtFrequencyAndSheet T.reader t (q ^ j * X) (S.frob v ^ j * γ v)) → Mostly (7 * (g : ℝ)⁻¹) fun v => ∀ x,
      T.HasLength S.innerPairing (Y v) x c (tiny (sizes g (K + 1) ^ 3)) →
      T.HasLength (S.atDepth v δ) (Y' v) x c (tiny (sizes g (K + 1) ^ 3)) →
      (Y' v t).Tame (S.atDepth v δ) (B.levelChange₃ T.M (2 * sizes g 1) _).toAddMonoidHom (sizes g 1) ∧
      (S.atDepth v δ).dis ((Y v t).pt (displace (B.levelChange₃ T.M (2 * sizes g 1) _).toAddMonoidHom (T.seedShift _ t x)))
        ((Y' v t).pt (displace (B.levelChange₃ T.M (2 * sizes g 1) _).toAddMonoidHom (T.seedShift _ t x))) ^ 2 ≤ 2 * (g : ℝ)⁻¹ := by
  filter_upwards [T.mostly_stage pos 100, T.mostly_flat, T.mostly_congruent] with C stage flat congruent
  filter_upwards [eventually_forall_ge_atTop.2 stage, eventually_forall_ge_atTop.2 flat,
    eventually_forall_ge_atTop.2 (T.eventually_card t), eventually_ge_atTop t, eventually_ge_atTop 100] with g stage flat card ht large
  obtain ⟨θ, hθ, congruent⟩ := congruent (sizes g 1)
  refine ⟨θ, hθ, fun {S q K δ X} j γ Y Y' h low K0 hY hY' => ?_⟩
  have two : 2 ≤ g := by omega
  have ge (k) : g ≤ sizes g k := le_sizes two
  have mono {a b} (le : a ≤ b) := sizes_mono two le
  have pow (k) {e} (le : e ≤ 100) : sizes g k ^ e ≤ sizes g (k + 1) := (Nat.pow_le_pow_right (by have := ge k; omega) le).trans sizes_succ.ge
  have twice (k) : 2 * sizes g k ≤ sizes g (k + 1) := (pow k (e := 2) (by omega)).trans' (by nlinarith [ge k])
  let s : ℕ → ℕ := fun | 0 => t | k + 1 => sizes g (k + 1)
  have hs (k) : s k ≤ sizes g k := by cases k <;> simp [s, ht]
  have all := mostly_forall (s := range K) fun k mem =>
    have lt := mem_range.1 mem
    ((stage _ (ge k) h hY (hs k) (twice k) sizes_succ.le (mono (by omega))).and
      (stage _ (ge k) (h.up j) hY' (hs k) (twice k) sizes_succ.le (mono (by omega)))).and
      (flat _ (ge k) h (G := sizes g (k + 1)) (G' := sizes g (k + 1 + 1)) sizes_succ sizes_succ (mono (by omega)) j γ)
  refine ((all.and (congruent (g := g) h low (ht.trans (ge 1)) (by omega) (by simpa using pow 0 (e := 2) (by omega))
    (mono (by omega)) j γ)).mono (by simp only [sum_add_distrib]; linarith [sum_inv_sizes_le two K])).imp
    fun v ⟨all, bottom⟩ x length length' => ?_
  simp only [mem_range] at all
  have level {k} (le : k ≤ K) : 2 * sizes g (k + 1) ≤ 2 * sizes g (K + 1) := Nat.mul_le_mul_left 2 (mono (by omega))
  refine ⟨((all 0 K0).1.2 _ x length').small, (descent (β := S.atDepth v δ) (K := K) (L := sizes g (K + 1)) (fun k => Y v (s k)) (fun k => Y' v (s k))
    (fun k => (B.levelChange₃ T.M (2 * sizes g (k + 1)) _).toAddMonoidHom) (T.balls x) (sizes g) (by simpa) (fun k _ => pow k (by omega))
    (fun k _ => mono (by omega)) (B.levelChange₃_surjective le_rfl) (fun k lt f mem => ?_) (fun k _ => ?_) (fun k _ => (card _ (ge _)).1)
    (fun k lt => (all k lt).1.1 _ x length) (fun k lt => (all k lt).1.2 _ x length') (fun k lt => ?_) (card _ (ge _)).2
    (T.seedShift _ t x) fun z => ?_).trans ?_⟩
  · refine (B.pow_smul_eq_zero_iff (level lt)).1 ?_
    rw [← Nat.sub_add_cancel (Nat.mul_le_mul_left 2 (mono (k + 1).le_succ)), pow_add, mul_smul,
      (B.pow_smul_eq_zero_iff (level lt.le)).2 mem, smul_zero]
  · rintro _ ⟨f, rfl⟩; exact ⟨B.gen • f, map_smul (B.levelChange₃ ..) ..⟩
  · have le : s (k + 1) ≤ 2 * sizes g (k + 1 + 1) := by linarith [hs (k + 1), twice (k + 1)]
    rw [(hY v _).pt_relevel h.pos' le (level lt), (hY' v _).pt_relevel (h.up j).pos' le (level lt)]
    exact (all k lt).2
  · rw [sizes_zero]
    refine ⟨_, ⟨B.ϖ ^ (g - t) * -B.integer z, ?_, rfl⟩, ?_⟩
    · grw [two_mul, pow_add, ← div_div, emb_seed_div ht, B.norm_div_radix_pow_le, norm_neg, ← B.norm_seed_le z]
      exact div_le_self (norm_nonneg _) (one_le_pow₀ one_le_two)
    · rw [iterate_timesGen, ← mul_assoc, ← pow_add, Nat.sub_add_sub_cancel (ge _) ht, seedShift]
  · have le : t ≤ 2 * sizes g 1 := by linarith [ge 1]
    rw [(hY v t).pt_relevel h.pos' le (level K0.le), (hY' v t).pt_relevel (h.up j).pos' le (level K0.le), sizes_zero, one_div, two_mul (g : ℝ)⁻¹]
    gcongr
    exact (pow_le_of_le_one (Points.Pairing.inducedDist_nonneg ..) (bottom.trans g.cast_inv_le_one) two_ne_zero).trans bottom

end Member

end FontaineMazurTheory.Fine
