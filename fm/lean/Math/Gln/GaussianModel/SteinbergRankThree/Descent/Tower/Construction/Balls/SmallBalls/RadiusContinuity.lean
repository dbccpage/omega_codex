import Gln.GaussianModel.RankTwo.Multipliers.Balls.SmallBall.Weight
import Gln.GaussianModel.RankTwo.Multipliers.Balls.SmallBall.FixedTerms
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Local.SchwarzOrthogonalIdeals
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Divisor.ExactPoints
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Balls.Divisor.ExactPoints
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Balls.SmallBalls.FixedTerms
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Balls.SmallBalls.Mass

namespace RankTwoForms.Origin₃
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf SubsystemClass
open Balls

variable {K L : Ground} {O : Origin₃ K} {B B' : Ball} {u v : ℕ → ℕ} {X Y : ℕ → SubsystemClass (Fun L.k)} {σ θ ε : ℝ}

theorem cls_whole (O : Origin₃ K) (z : Centre K L) (s) (n : ℕ) : L.S.cls ((Fun.map z.emb).sysMap (O.prod s) ^ n) = (n : ℝ) • z.cl (K.S.cls (O.prod s)) := by
  rw [cls_pow (fixed_map _ (O.fixed_prod s)), cls_map _ (O.fixed_prod s)]

theorem tied_hamming (O : Origin₃ K) (z : Centre K L) (B u) : Tied u (fun n => O.ham z B (u n)) z.toHom :=
  ⟨‖z.cl (K.S.cls (O.prod B.members))‖, .of_forall fun n => ⟨O.fixed_hamming .., by simp [cls_whole, norm_smul, mul_comm], _, by rw [whole_hamming₄, cls_whole, ← map_smul]⟩⟩

theorem Proper.tends {J : Type*} {l : Filter J} {u : J → ℕ} (h : O.Proper B) (z : Centre K L) (t : Tendsto u l atTop) (m : ℕ) :
    Tends l (u ·) (fun j => O.ideal z B (m * u j)) ((m : ℝ) • z.cl (K.S.cls (O.prod B.members))) ((m : ℝ) • O.divisor z B) := by
  have r := (tendsto_natCast_atTop_atTop (R := ℝ)).comp t
  have p := r.eventually_gt_atTop 0
  refine ⟨p, fun _ => O.isIdeal .., tendsto_const_nhds.congr' (p.mono fun j (p : (0 : ℝ) < u j) => ?_), ?_⟩
  · simp only [whole_ideal, cls_whole, smul_smul]; push_cast; field_simp
  obtain rfl | q := m.eq_zero_or_pos
  · simpa using r.inv_tendsto_atTop.smul_const (L.S.div (O.ham z B 0))
  refine (((h.tendsto_div z).comp (tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left _ q) t)).const_smul (m : ℝ)).congr fun j => ?_
  simp only [Function.comp, div_ideal, smul_smul]; push_cast; field_simp

theorem Proper.tends_one {J : Type*} {l : Filter J} {u : J → ℕ} (h : O.Proper B) (z : Centre K L) (t : Tendsto u l atTop) :
    Tends l (u ·) (fun j => O.ideal z B (u j)) (z.cl (K.S.cls (O.prod B.members))) (O.divisor z B) := by simpa using h.tends z t 1

namespace Small
variable (h : O.Small B) (z : Centre K L) (t : Tendsto u (hyperfilter ℕ) atTop)
include h t

theorem tendsto_dot_div : Tendsto (fun n => dot (O.rest z B) ((u n : ℝ)⁻¹ • L.S.div (O.ideal z B (u n)))) (hyperfilter ℕ) (𝓝 (2 * O.weight B)) :=
  h.dot_rest z ▸ tendsto_const_nhds.dot (h.proper.tends_one z t).div

theorem tendsto_dot (x : ∀ᶠ n in hyperfilter ℕ, L.S.FixedSub (X n)) :
    Tendsto (fun n => dot (O.rest z B) ((u n : ℝ)⁻¹ • L.S.localShare (O.ideal z B (u n)) (X n))) (hyperfilter ℕ) (𝓝 (O.error z B u X * (2 * O.weight B))) :=
  ((O.tendsto_error z B u (x.mono fun _ x => x.1)).mul (h.tendsto_dot_div z t)).congr' (x.mono fun n x => by
    simp only [dot_smul_right, h.proper.isExact z _ x]; ring)

theorem schwarz (x : Tied u X z.toHom) (m : ℕ) (e : 0 < ε) : letI c := m * √(O.error z B (m • u) X * O.weight B) + ε
    ∀ᶠ n in hyperfilter ℕ, ‖L.S.localShare (O.ideal z B (m * u n)) (X n)‖ ≤ c * u n ∧ L.S.localShare (O.ideal z B (m * u n)) (X n) ≼ (c * u n) • (1, 0) := by
  have T := h.proper.tends z t m
  rw [← Real.sqrt_sq m.cast_nonneg, ← Real.sqrt_mul (sq_nonneg _)]
  refine T.schwarz (by simp [h.divisor_fst]) x.fixed ?_ ?_ e
  · obtain ⟨C, x⟩ := x
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using ((tendsto_iff_norm_sub_tendsto_zero.1 T.div).const_mul C).const_mul 4)
    filter_upwards [x, T.pos] with n ⟨_, c, α, a⟩ p
    refine le_trans ?_ ((abs_dot_le ((u n : ℝ)⁻¹ • L.S.cls (X n).whole) _).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) zero_le_four))
    · simp only [dot_sub_right, dot_smul_left, dot_smul_right, a, (h.isGeneric z).orthogonal, mul_zero, sub_zero, Real.norm_eq_abs, le_rfl]
    · simpa [norm_smul, inv_mul_le_iff₀' p]
  obtain rfl | q := m.eq_zero_or_pos
  · simp
  convert (h.tendsto_dot (u := m • u) z (tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left _ q) t) x.fixed).const_mul ((m : ℝ) ^ 2) using 2
  · simp only [← smul_sub, dot_smul_left, dot_smul_right, rest, Pi.smul_apply, smul_eq_mul]; push_cast; field_simp
  · ring

theorem error_le_add (l : ∀ᶠ n in hyperfilter ℕ, L.S.FixedSub (X n) ∧ X n ≤ Y n ∧ L.S.Ideal (Y n) ∧ L.S.div (Y n) = L.S.div (X n))
    (s : Tendsto (fun n => (X n).share) (hyperfilter ℕ) (𝓝 σ)) : O.error z B u Y ≤ O.error z B u X + (1 - σ) := by
  refine le_of_mul_le_mul_right ?_ (mul_pos two_pos h.weight_pos)
  rw [add_mul]
  refine le_of_tendsto_of_tendsto (h.tendsto_dot z t (l.mono fun _ l => l.2.2.1.1))
    ((h.tendsto_dot z t (l.mono fun _ l => l.1)).add ((s.const_sub 1).mul (h.tendsto_dot_div z t))) (l.mono fun n ⟨x, l, y, d⟩ => ?_)
  refine (((localShare_le_of_le (O.isIdeal z B (u n)) x y.1 l).smul (by positivity)).dot (h.proper.nef_rest z)).trans_eq ?_
  simp [d, y.2]; ring

theorem tendsto_share {X : ℕ → SubsystemClass (Fun K.k)} (x : K.OverSub X) (r : (K.S.V.family.scale u).Rational fun n => (X n).whole) :
    Tendsto (fun n => (X n).share) (hyperfilter ℕ) (𝓝 (O.error z B u fun n => z.subsystemClassMap (X n))) := by
  have i (Y : (Fun K.k).Sub Unit) : Fun.map (.id _) Y = Y := by obtain ⟨Y, _, rfl⟩ := exists_ultralimit_eq Y; simp
  obtain ⟨Y, m, C, y⟩ := exists_tied (f := K.id) t ⟨x, _, r, .of_forall fun n => by simp [SubsystemClass.whole, i]⟩
  obtain ⟨σ, s⟩ := exists_share m.2
  have s' : Tendsto (fun n => (z.subsystemClassMap (Y n)).share) (hyperfilter ℕ) (𝓝 σ) := by simpa
  have a := h.error_le_add z t (Y := fun n => z.subsystemClassMap (K.S.complete (Y n))) (y.mono fun n ⟨y, _⟩ => ⟨z.change.fixedSub y, SitedFieldEmbedding.subsystemMap_mono _ y.le_complete,
    z.change.ideal y.ideal, by rw [← z.change.cl_div y, ← z.change.cl_div y.ideal.1, y.div_complete]⟩) s'
  have b : Tendsto (fun n => (u n : ℝ)⁻¹ • L.S.div (O.ideal z B (u n) + z.subsystemClassMap (K.S.complete (Y n)))) (hyperfilter ℕ) (𝓝 0) := by
    refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => ?_
    filter_upwards [y, t.eventually ((h.isGeneric z).coprime C ε e), (h.proper.tends_one z t).pos] with n ⟨y, c, _⟩ h p
    simpa [norm_smul, inv_mul_le_iff₀' p] using h _ y.ideal (whole_eq_of_le y.le_complete ▸ c)
  have c := tendsto_nhds_unique (h.tendsto_dot z t (y.mono fun n y => z.change.fixedSub y.1.ideal.1))
    (((h.tendsto_dot_div z t).sub ((tendsto_const_nhds (x := O.rest z B)).dot b)).congr fun n => by simp only [localShare, smul_sub, dot_sub_right])
  rw [dot_zero_right, sub_zero, mul_eq_right₀ (mul_pos two_pos h.weight_pos).ne'] at c
  rw [(m.map _).error_eq₃, le_antisymm (O.error_le z B u (m.map _).2 s') (by linarith)]
  exact m.tendsto_share s

theorem error_hamming_of_lt (m : B'.members ≤ B.members) (l : B.radius < B'.radius) : O.error z B u (fun n => O.ham z B' (u n)) = 0 := by
  refine le_antisymm (nonpos_of_mul_nonpos_left ?_ (mul_pos two_pos h.weight_pos)) (O.error_nonneg z B u (.of_forall fun _ => (O.fixed_hamming ..).1))
  refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun ε : ℝ => dot (O.rest z B) (ε • (1, 0))) (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp)))
    (eventually_mem_nhdsWithin.mono fun ε e => le_of_tendsto (h.tendsto_dot z t (.of_forall fun _ => O.fixed_hamming ..)) ?_)
  filter_upwards [t.eventually (h.proper.localShare_ideal_ham z m l e), (h.proper.tends_one z t).pos] with n s p
  exact ((s.smul (by positivity)).dot (h.proper.nef_rest z)).trans_eq (by rw [smul_smul]; field_simp)

theorem error_ideal_le (p : O.Proper B') : O.error z B u (fun n => O.ideal z B' (u n)) ≤ O.error z B u fun n => O.ham z B' (u n) := by
  simpa using! h.error_le_add z t (.of_forall fun n => ⟨O.fixed_hamming z B' (u n), (O.fixed_hamming ..).complete_spec⟩) ((p.tendsto_share z).comp t)

theorem abs_error_sub_le' (m : B'.members = B.members) (l : B'.radius ≤ B.radius) (x : Tied u X z.toHom) :
    |O.error z B u X - O.error z B' u X| ≤ 4 * √(1 - O.weight B' / O.weight B) := by
  obtain e | lt := l.eq_or_lt
  · simp [Ball.ext m e]
  have h' := h.mono ⟨m.ge, l⟩
  have w := h.weight_pos; have w' := h'.weight_pos
  have o : L.OverSub X := x.fixed.mono fun _ x => x.1
  have d := (h.weight_sub_mem z m l).1
  obtain ⟨r, r0, r1, e⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ O.weight B' = (1 - r ^ 2) * O.weight B := ⟨√(1 - O.weight B' / O.weight B), by positivity, by simp; positivity, by
    rw [Real.sq_sqrt (sub_nonneg.2 ((div_le_one w).2 (sub_nonneg.1 ((sq_nonneg _).trans d))))]; field_simp; ring⟩
  have s := Real.sq_sqrt w.le
  replace d : ‖(O.divisor z B - O.divisor z B').2‖ ≤ r * √(O.weight B) := (norm_snd_le _).trans (le_of_sq_le_sq (by rw [mul_pow, s]; linarith) (by positivity))
  have key {α : L.S.SystemClass₂} (a : ‖α‖ ≤ 3 / 2 * √(O.weight B)) : |dot (O.rest z B') α - dot (O.rest z B) α| ≤ 3 * r * O.weight B := by
    have := (abs_real_inner_le_norm _ _).trans (mul_le_mul d ((norm_snd_le α).trans a) (norm_nonneg _) (by positivity))
    rw [← dot_sub_left, rest, rest, m, sub_sub_sub_cancel_left, dot]
    simp only [Prod.fst_sub, h.divisor_fst, h'.divisor_fst, sub_self, Pi.zero_apply, zero_mul, zero_add, zero_sub, abs_neg, abs_mul, abs_two]
    nlinarith
  have T := h.proper.tends_one z t
  have k := key (α := O.divisor z B) (by simp [Prod.norm_def, h.divisor_fst, h.proper.weight_eq z]; linarith [norm_nonneg (O.divisor z B).2])
  have i := (h'.error_ideal_le z t h.proper).trans (h'.error_hamming_of_lt z t m.ge lt).le
  have := le_of_tendsto_of_tendsto ((h.tendsto_dot z t x.fixed).sub (h'.tendsto_dot z t x.fixed)).abs
    (((h'.tendsto_dot z t (.of_forall fun n => (O.isIdeal z B (u n)).1)).add
      (((tendsto_const_nhds (x := O.rest z B')).dot T.div).sub (h'.tendsto_dot_div z t)).abs).add_const (3 * r * O.weight B)) (by
    filter_upwards [x.fixed, T.pos, h.schwarz z t x 1 (half_pos (Real.sqrt_pos.2 w))] with n x p ⟨c, _⟩
    have q {α β} (l : α ≼ β) := (l.smul (inv_pos.2 p).le).dot (h'.proper.nef_rest z)
    have a := q (localShare_triangle (O.isIdeal z B (u n)) (O.isIdeal z B' (u n)) x)
    have b := q (localShare_triangle (O.isIdeal z B' (u n)) (O.isIdeal z B (u n)) x)
    rw [localShare_swap _ (O.ideal z B' _)] at a
    simp only [smul_add, smul_sub, dot_add_right, dot_sub_right, one_mul, one_smul, Nat.cast_one] at a b c
    replace c := key (α := (u n : ℝ)⁻¹ • L.S.localShare (O.ideal z B (u n)) (X n)) (by
      rw [norm_smul, norm_inv, Real.norm_natCast]
      linarith [(inv_mul_le_iff₀' p).2 c, Real.sqrt_le_sqrt (mul_le_of_le_one_left w.le (O.error_le_one z B u o))])
    grind)
  have j := ((h.proper.divisor_le_smul z m l).add ((h.proper.divisor_nonneg z).smul (sub_nonneg.2 ((div_le_one B.pos).2 l))))
  have j₁ := j.dot (h.proper.nef_rest z); have j₂ := j.dot (h'.proper.nef_rest z)
  have j₃ : dot (O.rest z B) (O.divisor z B') = dot (O.rest z B') (O.divisor z B) := by
    simp [rest, (h.isGeneric z).orthogonal, (h'.isGeneric z).orthogonal, dot_comm (O.divisor z B)]
  simp only [dot_add_right, dot_smul_right, dot_zero_right, h.dot_rest, h'.dot_rest] at j₁ j₂
  rw [abs_of_nonneg (a := dot _ _ - _) (by linarith), abs_sub_le_iff, e] at this
  rw [e, mul_div_cancel_right₀ _ w.ne', sub_sub_cancel, Real.sqrt_sq r0]
  have c : 0 ≤ r ^ 2 * O.weight B := by positivity
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩ <;> refine le_of_mul_le_mul_right ?_ w <;> linarith [mul_nonpos_of_nonpos_of_nonneg i (e ▸ w'.le),
    mul_nonneg c (O.error_nonneg z B' u o), mul_le_of_le_one_right c (O.error_le_one z B' u o), mul_le_of_le_one_right (mul_nonneg r0 w.le) r1]

theorem error_hamming_one (l : B' ≤ B) : O.error z B u (fun n => O.ham z B' (u n)) = 0 := by
  have w := h.weight_pos
  refine abs_nonpos_iff.1 (ge_of_tendsto (x := 𝓝[<] B.radius)
    (f := fun r => 4 * √((1 - r / B.radius) * dot (K.S.cls (O.prod B.members)) (K.S.cls (O.prod B.members)) / O.weight B))
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp [B.pos.ne']))) ?_)
  filter_upwards [Ioo_mem_nhdsLT B.pos] with r ⟨p, q⟩
  let D : Ball := ⟨B.members, r, p⟩
  have := h.abs_error_sub_le' (B' := D) z t rfl q.le (O.tied_hamming z B' u)
  rw [(h.mono (B' := D) ⟨le_rfl, q.le⟩).error_hamming_of_lt z t l.1 (q.trans_le l.2), sub_zero, one_sub_div w.ne'] at this
  grw [this, (h.weight_sub_mem (B' := D) z rfl q.le).2]

end Small
end RankTwoForms.Origin₃
