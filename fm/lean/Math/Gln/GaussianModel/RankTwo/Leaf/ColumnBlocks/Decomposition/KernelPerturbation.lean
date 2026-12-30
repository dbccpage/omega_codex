import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Decomposition.NearlyIsotypicLattices
import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Defs
import Gln.GaussianModel.RankTwo.Foundations.Cuts.Basic

noncomputable section
namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {X X' Z Z' C : Samp K P} {q θ Θ c ε ε' δ x y H : ℝ} {Y W : K.Mod Unit} {N N' : K.Sub Unit}
  {A B : P → K.Sub Unit} {e : P → ℝ} {w v : Weight P} {U : Set P}

theorem len_sup_ball_of_excess_le {a : K.Sub Unit} (y : Y ≤ lat N) (w : W ≤ lat N) (l : exc N a ≤ exc (red N) (red a)) (p : 0 ≤ θ) :
    len Y (W ⊔ ball θ ⊔ sub a) = len Y (W ⊔ twist θ (lat N) ⊔ sub a) := by
  obtain rfl | t := p.eq_or_lt
  · have := lat_le_ball N; rw [twist_zero, len_of_le (by order), len_of_le (by order)]
  have i : twist θ (lat N) ⊔ sub a ≤ ball θ ⊔ sub a := by grw [lat_le_ball]; simp
  have e := len_eq_of_le_right (lat N) i
  replace l := l.trans (red_le_excMod _ _ t)
  rw [excMod, le_div_iff₀ t, sup_comm] at l; rw [Tube.len_twist_values _ _ p, span_lat] at e
  have k : lat N ⊓ (ball θ ⊔ sub a) ≤ twist θ (lat N) ⊔ sub a := le_of_len (by within) (by linarith)
  simp only [← len_inf_of_le (Z := _ ⊔ _) y, sup_assoc]
  rw [sup_inf_assoc_of_le _ w, sup_inf_assoc_of_le _ w]; congr 2; order

theorem len_sup_ball {a : K.Sub Unit} (y : Y ≤ lat N) (w : W ≤ lat N) (l : a ≤ N) (p : 0 ≤ θ) :
    len Y (W ⊔ ball θ ⊔ sub a) = len Y (W ⊔ twist θ (lat N) ⊔ sub a) := len_sup_ball_of_excess_le y w (by simp [exc, l, red.mono l]) p

theorem len_ball_sup {a : K.Sub Unit} (y : Y ≤ lat N) (l : a ≤ N) (p : 0 ≤ θ) : len Y (ball θ ⊔ sub a) = len Y (twist θ (lat N) ⊔ sub a) := by
  simpa using len_sup_ball y bot_le l p

theorem len_sup_ball_mul {a b : K.Sub Unit} (S : Set Site) (y : Y ≤ lat (N ⊓ N')) (w : W ≤ lat (N ⊓ N')) (l : a ≤ N) (l' : b ≤ N') (p : 0 ≤ θ)
    (n : On S N) (n' : On Sᶜ N') (o : On S a) (o' : On Sᶜ b) :
    len Y (W ⊔ ball θ ⊔ sub (a ⊔ b)) = len Y (W ⊔ twist θ (lat (N ⊓ N')) ⊔ sub (a ⊔ b)) := by
  refine len_sup_ball_of_excess_le y w ?_ p
  rw [red.map_sup_of_indep (by sites), red.map_inf_of_indep (by sites), excess_inf_sup_of_on_compl₂ n o n' o', excess_inf_sup_of_on_compl₂ (red.on n) (red.on o) (red.on n') (red.on o')]
  simp [exc, l, red.mono l, l', red.mono l']

theorem Covers.covers_of_sample_eq [HasLim A] [HasLim B] (h : Covers X Θ q (lat N) A e) (k : sampledSystem₂ N A = sampledSystem₂ N' B) : Covers X Θ q (lat N') B e := by
  obtain ⟨g, rfl, k⟩ := sample_eq_iff.1 k
  simpa using (h.move g).congr (A := B) fun z => by simp [← Hom.map_inf, k]

theorem Covers.error_nonneg {M} (h : Covers X Θ q M A e) (t : 0 < Θ) (z) : 0 ≤ e z :=
  let ⟨_, _, _, _, _, k⟩ := h; nonneg_of_mul_nonneg_right ((len_nonneg ..).trans (k z)) t

theorem Covers.covers_mul_of_sample_eq [HasLim A] (h : Covers X Θ q (lat X'.source) X'.kernel e) (k : sampledSystem₂ N A = X' * Z) :
    Covers (X * Z) Θ q (lat N) A fun z => e z * Z.rank z := by
  obtain ⟨U, u, n, a⟩ := exists_common_sites X'.source X'.kernel
  obtain ⟨S, s, h, i⟩ := Site.exists_large (h.mul.and (Site.eventually_subset u))
  obtain ⟨M, B, T, t, d, m, b, -, rfl⟩ := Z.exists_off s
  have := HasLim.of_on t b
  refine Covers.covers_of_sample_eq (N := X'.source ⊓ M) (A := fun z => X'.kernel z ⊔ B z) ?_ (by rw [← sampledSystem_mul n a (by sites) (by sites), k, X'.sampled_source_kernel])
  simpa [lat_inf_sub] using h T M ⊤ B (by sites) (by sites) (Class.top _)

variable (w) in
def Like (Θ ε : ℝ) (X X' : Samp K P) : Prop := 0 < Θ ∧ 0 ≤ ε ∧ ∃ q e, Covers X Θ q (lat X'.source) X'.kernel e ∧ Bdd e ∧ w e ≤ ε * w X'.rank ∧
  q * w X.rank ≤ (1 + ε) * w X'.rank

theorem like_of_excMod [HasLim A] [HasLim B] (a : ∀ z, A z ≤ N) (b : ∀ z, B z ≤ N) (r : w.share A N ≤ (1 + ε) * w.share B N)
    (h : (w fun z => excMod Θ (A z) (B z)) ≤ ε * w.share B N) (t : 0 < Θ := by positivity) (p : 0 ≤ ε := by positivity) : Like w Θ ε (sampledSystem₂ N A) (sampledSystem₂ N B) := by
  refine ⟨t, p, _, fun z => excMod Θ (A z) (B z), .covers_of_sample_eq (N := N) (A := B) ⟨_, _, ⊥, .copy (S := .univ) (E := ⊤) rfl (by simp) (by simp) (Class.top _), by simp,
    fun z => ?_⟩ (by simp), bdd_excMod .., by simpa, by simpa⟩
  dsimp only [excMod]
  rw [mul_div_cancel₀ _ t.ne', sup_comm (sub _), len_ball_sup (lat_mono (a z)) (b z) t.le]; simp [lat_inf_sub, a]

variable (w) in
structure Even (X : Samp K P) : Prop where
  hasRank : X.HasRank w (w X.rank)
  pos : 0 < w X.rank

section
omit [ValuedField K]

theorem _root_.RankTwoForms.Samp.HasRank.even [w.IsMean] (h : X.HasRank w x) (p : 0 < x := by positivity) : Even w X := by constructor <;> simpa [h.mean_eq]

theorem Even.mul (h : Even w X) (k : Even w Z) : Even w (X * Z) := by
  constructor <;> rw [k.hasRank.mean_mul]; exacts [h.hasRank.mul k.hasRank, mul_pos h.pos k.pos]

theorem Even.pow [w.IsMean] (h : Even w X) (n : ℕ) : Even w (X ^ n) := (h.hasRank.pow n).even (pow_pos h.pos n)

end

variable (w) in
structure SameHulls (Θ ε : ℝ) (X X' : Samp K P) : Prop where
  left : Even w X
  right : Even w X'
  le {Z : Samp K P} {v : Weight P} {θ c : ℝ} : Even w Z → v ≤ w → θ ∈ Set.Ioc 0 Θ → 0 ≤ c →
    |(X' * Z).hullAt v θ c / w (X' * Z).rank - (X * Z).hullAt v θ c / w (X * Z).rank| ≤ c * ε

namespace SameHulls

theorem refl (h : Even w X) : SameHulls w Θ 0 X X := ⟨h, h, by simp⟩

theorem mul (h : SameHulls w Θ ε X X') (k : SameHulls w Θ ε' Z Z') : SameHulls w Θ (ε + ε') (X * Z) (X' * Z') := by
  refine ⟨h.left.mul k.left, h.right.mul k.right, fun {C} _ _ _ z l t p => ?_⟩
  have a := h.le (k.right.mul z) l t p
  have b := k.le (h.left.mul z) l t p
  simp only [mul_assoc, mul_left_comm _ X] at a b ⊢
  rw [abs_le] at *; constructor <;> linarith

variable [w.IsMean]

theorem pow (h : SameHulls w Θ ε X X') (n : ℕ) : SameHulls w Θ (n * ε) (X ^ n) (X' ^ n) := by
  induction n with
  | zero => simpa using refl (h.left.pow 0)
  | succ n ih => simpa [pow_succ, add_mul] using ih.mul h

theorem abs_le (h : SameHulls w Θ ε X X') (l : v ≤ w) (t : θ ∈ Set.Ioc 0 Θ) (c : ℝ) (p : 0 ≤ c := by positivity) :
    |X'.hullAt v θ c / w X'.rank - X.hullAt v θ c / w X.rank| ≤ c * ε := by simpa only [pow_zero, mul_one] using h.le (h.left.pow 0) l t p

end SameHulls

namespace Like
variable (h : Like w Θ ε X X')
include h

theorem mono (l : ε ≤ ε') : Like w Θ ε' X X' := by
  obtain ⟨t, p, q, e, h, b, k, r⟩ := h
  have := X'.mean_rank_nonneg w
  exact ⟨t, p.trans l, q, e, h, b, by grw [k, l], by grw [r, l]⟩

protected theorem mul (z : Z.HasRank w y) (n : 0 ≤ y := by positivity) : Like w Θ ε (X * Z) (X' * Z) := by
  obtain ⟨t, p, q, e, h, b, k, r⟩ := h
  refine ⟨t, p, q, _, h.covers_mul_of_sample_eq (Samp.sampled_source_kernel _), by fun_prop, ?_, ?_⟩ <;> simp only [z.mean_mul, ← mul_assoc]
  exacts [by grw [z.le.mean_mul_le (h.error_nonneg t), k], by grw [r]]

theorem abs_le (a : Even w X) (a' : Even w X') (l : v ≤ w) (t : θ ∈ Set.Ioc 0 Θ) (p : 0 ≤ c) :
    |X'.hullAt v θ c / w X'.rank - X.hullAt v θ c / w X.rank| ≤ c * ((1 + w.mass) * ε) := by
  obtain ⟨T, n, q, e, h, b, k, r⟩ := h
  replace k := (l e b (h.error_nonneg T)).trans k
  replace h := h.shallow (by within) t.1.le t.2 T
  have u := h.hullAt_le (by within) v b t.1 p
  have d := h.le_hullAt (by within) v b t.1 p
  have m {X : Samp K P} (a : Even w X) : v X.rank = v.mass * w X.rank :=
    Samp.HasRank.mean_eq ⟨a.hasRank.le.of_le (fun _ => le_rfl) le_rfl (Weight.ae_le l), a.hasRank.ge.of_le (fun _ => le_rfl) le_rfl (Weight.ae_le l)⟩
  have i : v.mass ≤ w.mass := l _ (by fun_prop) (by simp)
  have lo := (Samp.hull_nonneg ..).trans (X.hull_fibre_le_hullAt v θ c t.1)
  have hi := (X.hullAt_le_hull v θ c t.1).trans (X.hull_le_mul v c)
  rw [span_lat, ← Samp.mean_rank, m a', m a] at d; rw [m a] at hi; rw [← Samp.hullAt] at u d
  have x := a.pos; have x' := a'.pos
  obtain ⟨H, s⟩ : ∃ H, X.hullAt v θ c = H * w X.rank := ⟨_, (div_mul_cancel₀ _ x.ne').symm⟩
  rw [s] at u d lo hi ⊢
  replace lo := nonneg_of_mul_nonneg_left lo x
  replace hi : H ≤ c * v.mass := le_of_mul_le_mul_right (by linarith) x
  have k := mul_le_mul_of_nonneg_left k p
  have i := mul_le_mul_of_nonneg_left i p
  have z := mul_nonneg n x'.le
  rw [mul_div_cancel_right₀ _ x.ne', abs_sub_le_iff, sub_le_iff_le_add, sub_le_comm, div_le_iff₀ x', le_div_iff₀ x']
  constructor
  · linarith [mul_le_mul_of_nonneg_left r lo, mul_le_mul_of_nonneg_left (hi.trans i) z]
  · linarith [mul_le_mul_of_nonneg_left r (sub_nonneg.2 hi), mul_le_mul_of_nonneg_left i z, mul_nonneg z lo]

theorem sameHulls [w.IsMean] (a : Even w X) (a' : Even w X') : SameHulls w Θ (2 * ε) X X' :=
  ⟨a, a', fun z l t p => ((h.mul z.hasRank z.pos.le).abs_le (a.mul z) (a'.mul z) l t p).trans_eq (by norm_num)⟩

theorem hasSection (s : HasSection w X U H δ) (l : H ∈ Set.Icc 0 Θ) (d : 0 ≤ δ := by positivity) : HasSection w X' U H (δ + (1 + δ + Θ) * ε) := by
  obtain ⟨⟨t, p, q, e, h, b, k, r⟩, Y, y, s, s'⟩ := And.intro h s
  obtain ⟨Y', Z, y', u, c⟩ := h.lift (by within) t X.sampled_source_kernel y
  replace c := (c H l).2
  have n := h.nonneg
  have i : Y' ≤ lat X'.source := le_sup_left.trans y'
  have z := mul_nonneg p (X'.mean_rank_nonneg w)
  refine ⟨Y', i, by linarith [mul_le_mul_of_nonneg_left s n, mul_le_mul_of_nonneg_left r d, mul_nonneg t.le z], ?_⟩
  simp only [len_sup_ball le_rfl y (X.kernel_le _) l.1, len_ball_sup y (X.kernel_le _) l.1] at s'
  simp only [len_sup_ball le_rfl i (X'.kernel_le _) l.1, len_ball_sup i (X'.kernel_le _) l.1]
  have a := (w.restrict U).mono (fun z => (c z).2) (bdd_len _ _) (.add (.mul (.const _) (bdd_len _ _)) (by fun_prop))
  have a' := (w.restrict Uᶜ).mono (fun z => (len_mono_left le_sup_left _ (by within)).trans (c z).1) (bdd_len _ _) (.add (.mul (.const _) (bdd_len _ _)) (by fun_prop))
  simp only [Weight.map_add, Weight.const_mul] at a a'
  replace k : w.restrict U e + w.restrict Uᶜ e ≤ _ := (congrArg (· e) (w.restrict_add_compl U)).trans_le k
  linarith [mul_le_mul_of_nonneg_left s' n, mul_le_mul_of_nonneg_left r d, mul_le_mul_of_nonneg_left k l.1, mul_le_mul_of_nonneg_left l.2 z]

theorem spans (s : Spans w X C θ δ) (c : C.HasRank w y) (l : θ ∈ Set.Icc 0 Θ) (o : 1 ≤ Θ) (d : 0 ≤ δ := by positivity) (y0 : 0 < y := by positivity) :
    Spans w X' C θ (δ + (1 + δ + 1 / y) * ε) := by
  obtain ⟨⟨t, p, q, e, h, b, k, r⟩, S, N, M, A, B, _, _, n, m, a, rfl, x, J, j, s, s'⟩ := And.intro h s
  obtain ⟨T, u, n', a'⟩ := exists_common_sites X'.source X'.kernel
  obtain ⟨M', B', T', u', i, m', b', l', x'⟩ := C.exists_off u
  have := HasLim.of_on u' b'
  let two (B : P → K.Sub Unit) (z : P × Bool) := B z.1 ⊓ cond z.2 ⊤ ⊥
  have _ (A : P → K.Sub Unit) [HasLim A] : HasLim fun z : P × Bool => A z.1 := .comp A _
  have _ : HasLim fun z : P × Bool => cond z.2 (⊤ : K.Sub Unit) ⊥ := .comp (fun b : Bool => cond b (⊤ : K.Sub Unit) ⊥) Prod.snd
  have same : sampledSystem₂ M (two B) = sampledSystem₂ M' (two B') := sample_eq_iff.2 <| (sample_eq_iff.1 (x.trans x'.symm)).imp fun g k => ⟨k.1, by simpa [two] using k.2⟩
  have f : Covers ((sampledSystem₂ N A).comp Prod.fst * sampledSystem₂ M (two B)) Θ q (lat (X'.source ⊓ M')) (fun z => X'.kernel z.1 ⊔ two B' z) _ :=
    Covers.covers_mul_of_sample_eq (X' := X'.comp Prod.fst) ((h.comp Prod.fst).covers_of_sample_eq (by rw [Samp.sampled_source_kernel]; rfl))
      (by rw [same, Samp.comp, sampledSystem_mul n' (fun _ => a' _) (by sites) (by rintro ⟨z, _ | _⟩ <;> dsimp [two] <;> sites)])
  obtain ⟨Y, Z, y', -, g⟩ := f.lift (A := fun z => A z.1 ⊔ two B z) (by within) t
    (by rw [Samp.comp_sampled, sampledSystem_mul n (fun _ => (a _).1) m (by rintro ⟨z, _ | _⟩ <;> simp [two, a])]) j
  replace m' := On.compl m' i; replace b' z := On.compl (b' z) i
  have j' := le_sup_left.trans y'
  have g₁ (z) : len Y (ball 1 ⊔ sub (X'.kernel z ⊔ B' z)) ≤ q * len J (ball 1 ⊔ sub (A z ⊔ B z)) + e z := by
    rw [← bot_sup_eq (ball 1), len_sup_ball_mul T j' bot_le (X'.kernel_le z) (l' z) zero_le_one n' m' (a' z) (b' z),
      len_sup_ball_mul S j bot_le (a z).2.2.1 (a z).2.2.2 zero_le_one n m (a z).1 (a z).2.1]
    have := (len_mono_left le_sup_left _ (by within)).trans ((g 1 ⟨zero_le_one, o⟩).2 (z, true)).1
    grw [mul_le_of_le_one_right (h.error_nonneg t z) (Samp.rank_le_one ..)] at this
    simpa only [two, cond, inf_top_eq, one_mul, bot_sup_eq] using this
  have g₂ (z) : len (lat (X'.source ⊓ M')) (Y ⊔ ball θ ⊔ sub (X'.kernel z)) ≤ q * len (lat (N ⊓ M)) (J ⊔ ball θ ⊔ sub (A z)) + θ * e z := by
    rw [← sup_bot_eq (A z), ← sup_bot_eq (X'.kernel z), len_sup_ball_mul T le_rfl j' (X'.kernel_le z) bot_le l.1 n' m' (a' z) (Class.bot _),
      len_sup_ball_mul S le_rfl j (a z).2.2.1 bot_le l.1 n m (a z).1 (Class.bot _)]
    simpa only [two, cond, inf_bot_eq] using ((g θ l).2 (z, false)).2.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (h.error_nonneg t z) (Samp.rank_le_one ..)) l.1))
  replace g₁ := w.mono g₁ (bdd_len _ _) (.add (.mul (.const _) (bdd_len _ _)) b)
  replace g₂ := w.mono g₂ (bdd_len _ _) (.add (.mul (.const _) (bdd_len _ _)) (by fun_prop))
  simp only [w.map_add, w.const_mul, c.mean_mul] at g₁ g₂ s s'
  replace k : w e ≤ 1 / y * ε * (w X'.rank * y) := k.trans_eq (by field_simp)
  have z := mul_nonneg (mul_nonneg p (X'.mean_rank_nonneg w)) y0.le
  replace r := mul_le_mul_of_nonneg_left r y0.le
  have r' := mul_le_mul_of_nonneg_left r d
  refine ⟨T, _, M', _, B', inferInstance, ‹_›, n', m', fun z => ⟨a' z, b' z, X'.kernel_le z, l' z⟩, by simp, x', Y, j', ?_, ?_⟩ <;> rw [c.mean_mul]
  · linarith [mul_le_mul_of_nonneg_left s h.nonneg]
  · linarith [mul_le_mul_of_nonneg_left s' h.nonneg, mul_le_mul_of_nonneg_left (add_le_add (add_le_add r r') k) l.1]

end Like
end RankTwoForms.Leaf.Near
