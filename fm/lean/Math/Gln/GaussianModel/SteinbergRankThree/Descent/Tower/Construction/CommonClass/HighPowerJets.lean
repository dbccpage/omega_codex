import Gln.GaussianModel.RankTwo.Multipliers.Jets.LineBundleJets
import Gln.GaussianModel.RankTwo.Multipliers.Jets.JetComparison
import Gln.GaussianModel.RankTwo.Multipliers.SharedClass.FarJetClass
import Gln.GaussianModel.RankTwo.Multipliers.Tails.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Jets.Comparison
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Jets.NearlyConstantSubsystem
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.JetTails.Main

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology Roofs

namespace Origin₃
variable {K : Ground} (O : Origin₃ K) (B : Ball) (u : ℕ → ℕ)

def lineBundleFatPointFilter : Filter (MovingFatPoint O B u) where
  sets := {P | ∃ s : Set _, s.Countable ∧ (∀ X ∈ s, (K.scaled u).Line X) ∧ ∀ T : MovingFatPoint O B u, (∀ X ∈ s, T.Line X) → T ∈ P}
  univ_sets := ⟨∅, by simp⟩
  sets_of_superset := fun ⟨s, c, l, h⟩ sub => ⟨s, c, l, fun T t => sub (h T t)⟩
  inter_sets := fun ⟨s, c, l, h⟩ ⟨s', c', l', h'⟩ => ⟨s ∪ s', c.union c', fun X m => m.elim (l X) (l' X), fun T t => ⟨h T (t · <| .inl ·), h' T (t · <| .inr ·)⟩⟩

structure Stage (A : ℕ) (η : ℝ) (k : ℕ) (θ : ℝ) : Prop where
  small : O.Small B
  deg (i) : 1 + (K.S.cls (O.prod B.members)).1 i ≤ k
  large : 1 ≤ A ∧ 6 * trimConst ^ 2 ≤ k ∧ 4 ≤ η * k
  pos : 0 < θ
  thin : θ * (2 * (k + k * k ^ 22) + θ) < ((1 / k ^ 2) ^ 2 / trimConst) ^ 2 / 3 * O.weight B
  short : ∃ M : ℕ, A ≤ M ∧ M ≤ k ∧ A ^ 2 ≤ M * η ∧ ∃ C ≤ (k : ℝ), O.HasTails B (η / M) C

variable {O B u} {X R P : ℕ → Sys (Fun K.k)} {A k : ℕ} {η θ ε : ℝ}

theorem eventually_line (x : (K.scaled u).Line X) : ∀ᶠ T in O.lineBundleFatPointFilter B u, T.Line X := ⟨{X}, by simpa⟩

theorem HasTails.eventually {C} {f : Fin 2 → _} {m : Fin 2 → ℕ} {x : ℕ} (h : O.HasTails B ε C) (box : ∀ i, (K.scaled u).Box (f i) (Pi.single i 1)) (p : 0 < x)
    (l : ∀ i, m i ≤ x) (i) : ∀ᶠ T in O.lineBundleFatPointFilter B u, (K.scaled u).upper (T.jets (f 0 ^ m 0 * f 1 ^ m 1)) i (m i + ε * x) ≤ C * √x :=
  have ⟨s, c, line, h⟩ := h u f 1 0 box .one (by simp)
  ⟨s, c, line, fun T t => by simpa using h T t m x i (mod_cast p) (mod_cast l)⟩

theorem variation_mul_const_le {Q : ℕ → (Fun K.k).Sub Unit} (p : K.S.V.family.Over P) (q : ∀ᶠ n in hyperfilter ℕ, K.S.V.const (Q n) ∧ Q n ≠ ⊥) :
    O.variation B u (P * fun n => sys (Q n) ⊥) ≤ O.variation B u P := by
  have o := (box_of_const (𝓕 := K.S.V.family) q).even.over
  refine (O.variation_mul_le B u p o).trans (add_le_of_nonpos_right (O.error_le _ B u (K.centre.overSub_vanishing o) (tendsto_const_nhds.congr' (q.mono fun n q => ?_))))
  simp [K.centre.vanishing_sys (K.S.V.le q.1) (Class.bot _), exc]

theorem keeps (p : (K.scaled u).Rational P) (e : 0 < ε) (v : O.variation B u P ≤ ε) : (K.scaled u).Keeps (O.lineBundleFatPointFilter B u) MovingFatPoint.jets ε (100 * ε) P := by
  intro X L U Q x l sub q h
  filter_upwards [eventually_line x, eventually_line l] with T x l
  refine x.toServes.inside l.toServes (p.mul (box_of_const q).even.rational) e ((variation_mul_const_le p.over q).trans v) ?_
  filter_upwards [sub, q, h] with n ⟨sub, rank, size⟩ q h
  have ⟨_, r⟩ := And.intro (rk_nonneg (Q n)) (U n).rank_nonneg
  refine ⟨sub.mul_right (Sys.source_mem_sys.2 q.1), ?_, ?_, h⟩ <;> simp only [Pi.mul_apply, Sys.size_mul, Sys.rank_mul, Sys.size_sys, Sys.rank_sys, excess_bot₂] <;> nlinarith

namespace Stage
variable (h : O.Stage B A η k θ)
include h

theorem le : (6 : ℝ) ≤ k := by nlinarith [h.large.2.1, two_le_trimConst]
theorem eta_pos : 0 < η := pos_of_mul_pos_left (four_pos.trans_le h.large.2.2) k.cast_nonneg

theorem close (t : (K.scaled u).Tight θ X R) (d : ∀ i, (K.scaled u).deg X i ≤ k * k ^ 22) : ∀ᶠ T in O.lineBundleFatPointFilter B u, ∃ G H, T.Trim X G ∧ T.Trim R H ∧
    (K.scaled u).Close (((1 / k ^ 2) ^ 2 / trimConst) ^ 2 / 3) G H := by
  filter_upwards [eventually_line t.left, eventually_line t.right] with T x r
  obtain ⟨G, H, a, b, i⟩ := x.exists_trims r t.incl
  have w := h.small.weight_pos
  refine ⟨G, H, a, b, a.over, b.rational r.rational_jets, i, _, _, ?_, a.size, b.size⟩
  rw [div_add' _ _ _ w.ne', div_lt_div_iff_of_pos_right w]
  have f := T.frame.isPad.box.even
  have e := O.fixed_prod B.members
  have v : (K.scaled u).Even (O.power B.members u) _ := (Rational.converges_pow e T.top (t := 1) (tendsto_const_nhds.congr'
    ((T.top.eventually_gt_atTop 0).mono fun n p => (div_self (by positivity)).symm))).1
  have le := Nef.vol_mono (.cls (𝓕 := K.scaled u) (T.frame.sys * O.power B.members u * R))
    ((Nef.cls (T.frame.sys * O.power B.members u * X)).add ((nef_rulings _).smul h.pos.le)) (by
      rw [cls_mul (f.mul v).rational t.right.rational, cls_mul (f.mul v).rational t.left.rational, add_assoc]; exact add_le_add le_rfl t.le)
  have y := (f.mul v).mul t.left.even
  have total := y.deg_eq ▸ dot_rulings_cls y.rational
  simp only [Pi.add_apply, Pi.one_apply, one_smul, ← e.cls_fst] at total
  simp only [MovingFatPoint.vol, ← mul_assoc, vol_eq_dot, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, dot_rulings_self,
    dot_comm ((K.scaled u).cls _) (K.scaled u).rulings, total] at le ⊢
  have := h.pos
  linear_combination le + h.thin + θ * (d 0 + d 1 + h.deg 0 + h.deg 1)

theorem upper_le (t : (K.scaled u).Tight θ X R) (d : ∀ i, (K.scaled u).deg X i ≤ k * k ^ 22) :
    ∀ᶠ T in O.lineBundleFatPointFilter B u, ∀ i (σ : ℝ), k ≤ σ → (K.scaled u).upper (T.jets R) i σ ≤ (K.scaled u).upper (T.jets X) i σ + 1 := by
  filter_upwards [eventually_line t.left, eventually_line t.right, h.close t d] with T x r ⟨G, H, a, b, c⟩ i σ l
  have ⟨k0, lt⟩ := And.intro (k.cast_nonneg (α := ℝ)) ((lt_one_add _).trans_le (h.deg i))
  rw [← a.upper i (k0.trans l), ← b.upper i (k0.trans l)]
  refine (c.upper_le i k0 l ((a.lower i k0).trans_le (x.lower_jets lt)) ((b.lower i k0).trans_le (r.lower_jets lt))).trans (add_le_add le_rfl ?_)
  have k1 : (1 : ℝ) ≤ k := by linarith [h.le]
  have c1 := one_le_two.trans two_le_trimConst
  field_simp
  nlinarith [one_le_pow₀ k1 (n := 7), one_le_pow₀ c1 (n := 2)]

theorem upper_fixed {X} {b : ℝ} (x : K.S.V.family.Rational X) (d : ∀ j, K.S.V.family.deg X j ≤ A) (i) (l : K.S.V.family.deg X i ≤ b) (top : b + η ≤ A) :
    ∀ᶠ u in often (hyperfilter ℕ : Filter ℕ), ∀ᶠ T in O.lineBundleFatPointFilter B u,
      (K.scaled u).upper (T.jets (bundle u X ^ k ^ 22)) i ((b + 2 * η) * k ^ 22 + 1) ≤ k ^ 13 + 1 := by
  obtain ⟨M, am, mk, wide, C, ck, short⟩ := h.short
  have ⟨e0, b0⟩ := And.intro h.eta_pos ((deg_nonneg X i).trans l)
  have k1 : (1 : ℝ) ≤ k := by linarith [h.le]
  have m0 : 0 < M := h.large.1.trans am
  have k0 : 0 < k := m0.trans_le mk
  choose f box using fun i => K.S.V.family.exists_axis i zero_le_one
  have ceil : ⌈(b + η) * k ^ 22⌉₊ ≤ A * k ^ 22 := Nat.ceil_le.2 (by push_cast; gcongr)
  obtain ⟨m, own, other⟩ : ∃ m : Fin 2 → ℕ, m i = ⌈(b + η) * k ^ 22⌉₊ ∧ m (i + 1) = M * k ^ 22 :=
    ⟨fun j => if j = i then ⌈(b + η) * k ^ 22⌉₊ else M * k ^ 22, by simp⟩
  have both (j : Fin 2) : j = i ∨ j = i + 1 := by omega
  have bound (j) : m j ≤ M * k ^ 22 := by obtain rfl | rfl := both j; exacts [own.trans_le (ceil.trans (by gcongr)), other.le]
  have r (j) := (box j).even.rational
  have y := ((r 0).pow (m 0)).mul ((r 1).pow (m 1))
  have prec : K.S.V.family.Precedes (X ^ k ^ 22) (f 0 ^ m 0 * f 1 ^ m 1) := by
    have key : letI d := K.S.V.family.deg X; k ^ 22 * (d i + d (i + 1)) ≤ m i + m (i + 1) ∧ k ^ 22 * (m i * d (i + 1) + m (i + 1) * d i) ≤ m i * m (i + 1) := by
      have lo := own ▸ Nat.le_ceil ((b + η) * k ^ 22)
      rw [← own] at ceil
      rify at ceil am m0
      rw [other]; push_cast
      exact ⟨by linear_combination k ^ 22 * (l + d (i + 1) + am + e0.le) + lo,
        by linear_combination k ^ 22 * ((m i : ℝ) * d (i + 1) + (A : ℝ) * ceil + k ^ 22 * wide + (M : ℝ) * (k ^ 22 * l + lo))⟩
    have sq := (Nef.cls (𝓕 := K.S.V.family) X).dot_nonneg (.cls X)
    refine precedes_of_dot (x.pow _) y rfl ?_ ?_ <;>
    · rw [cls_mul ((r 0).pow _) ((r 1).pow _), cls_pow x, cls_pow (r 0), cls_pow (r 1), (box 0).even.cls_axis, (box 1).even.cls_axis]
      simp [dot_rulings, dot_comm (K.S.V.family.cls X) (K.S.V.family.ruling _), dot_ruling, degree_ruling, degree_cls x, -Variety.family_𝒰]
      fin_cases i <;> simp at key <;> linarith [mul_nonneg (pow_nonneg k.cast_nonneg 44) sq]
  filter_upwards [prec.often (x.pow _) y h.pos, often_of_slow (x.slow_line.and (eventually_all.2 fun j => (box j).slow))] with u ⟨R, incl, t⟩ ⟨line, box⟩
  simp only [map_mul, map_pow] at incl t
  replace line : (K.scaled u).Line (bundle u X ^ k ^ 22) := line.pow _
  have low : (k : ℝ) ≤ η * k ^ 22 := by linear_combination k ^ 21 * h.large.2.2 + 4 * le_self_pow₀ k1 (n := 21) (by simp) + 3 * k1
  have deg (j) : (K.scaled u).deg (bundle u (f 0) ^ m 0 * bundle u (f 1) ^ m 1) j ≤ k * k ^ 22 := by
    have le (j) : (m j : ℝ) ≤ k * k ^ 22 := mod_cast (bound j).trans (Nat.mul_le_mul_right _ mk)
    refine (congrFun (((box 0).even.pow (m 0)).mul ((box 1).even.pow (m 1))).deg_eq j).trans_le ?_
    fin_cases j <;> simp [le]
  filter_upwards [eventually_line line, eventually_line t.right, short.eventually (f := fun j => bundle u (f j)) box (by positivity) bound i, h.upper_le t deg] with T x r short up
  rw [show η / M * (M * k ^ 22 : ℕ) = η * k ^ 22 by push_cast; field_simp] at short
  refine (x.rational_jets.upper_anti i (u := m i + η * k ^ 22) (by positivity) (by
    rw [own]; linarith [Nat.ceil_lt_add_one (a := (b + η) * k ^ 22) (by positivity)])).trans ?_
  have root : √(M * k ^ 22 : ℕ) ≤ k ^ 12 := Real.sqrt_le_iff.2 ⟨by positivity, by rify at mk; push_cast; linear_combination k ^ 22 * mk + k ^ 23 * k1⟩
  linear_combination (x.toServes.incl r.toServes incl).upper_le x.rational_jets.over r.rational_jets i (u := m i + η * k ^ 22) (by positivity) +
    up i _ (le_add_of_nonneg_of_le (m i).cast_nonneg low) + short + mul_le_mul_of_nonneg_left root k.cast_nonneg + √(M * k ^ 22 : ℕ) * ck

theorem mild {X} {b : Fin 2 → ℝ} (x : K.S.V.family.Rational X) (d : ∀ i, K.S.V.family.deg X i + 3 * η ≤ b i) (top : ∀ i, b i ≤ A) :
    ∀ᶠ u in often (hyperfilter ℕ : Filter ℕ), ∀ ⦃R⦄, (K.scaled u).Tight θ (bundle u X ^ k ^ 22) R → ∀ᶠ T in O.lineBundleFatPointFilter B u,
      (∃ H, T.Trim R H ∧ (K.scaled u).Mild H (A * k ^ 22) (1 / k ^ 2)) ∧ (K.scaled u).Rational (T.jets R) ∧ (∀ i, (K.scaled u).deg (T.jets R) i ≤ b i * k ^ 22) ∧
        ‖(K.scaled u).cls (T.jets R) - (K.scaled u).cls (T.jets (bundle u X ^ k ^ 22))‖ ≤ 2 * (1 / k ^ 2) * (A * k ^ 22) := by
  have ⟨e0, c0⟩ := And.intro h.eta_pos two_le_trimConst
  have k1 : (1 : ℝ) ≤ k := by linarith [h.le]
  have a1 : (1 : ℝ) ≤ A := mod_cast h.large.1
  have ak : (A : ℝ) ≤ k := have ⟨_, a, b, _⟩ := h.short; mod_cast a.trans b
  have one := one_le_pow₀ k1 (n := 13)
  have low : 4 * (k : ℝ) ^ 13 ≤ η * k ^ 22 := by linear_combination k ^ 21 * h.large.2.2 + 4 * pow_le_pow_right₀ k1 (show 13 ≤ 21 by simp)
  have da (i) : K.S.V.family.deg X i ≤ A := by linarith [d i, top i]
  filter_upwards [eventually_all.2 fun i => h.upper_fixed x da i le_rfl (by linarith [d i, top i]), often_of_slow (lifts x)] with u tails lift R t
  have deg (i) : (K.scaled u).deg (bundle u X ^ k ^ 22) i ≤ k * k ^ 22 := by rw [deg_pow lift.rational, lift.deg]; push_cast; linear_combination k ^ 22 * (da i + ak)
  filter_upwards [eventually_all.2 tails, h.close t deg, h.upper_le t deg, eventually_line t.left, eventually_line t.right] with T tails ⟨G, H, g, e, close⟩ up l r
  have key (i) : (K.scaled u).deg (T.jets R) i ≤ b i * k ^ 22 ∧ (K.scaled u).deg (T.jets R) i - (K.scaled u).tilt (T.jets R) i (A * k ^ 22) ≤ k ^ 13 + 2 := by
    have d0 := deg_nonneg (𝓕 := K.S.V.family) X i
    have up := (up i _ (by linear_combination k ^ 22 * d0 + 2 * low + le_self_pow₀ k1 (n := 13) (by simp) + 7 * one)).trans (add_le_add (tails i) le_rfl)
    have p : (0 : ℝ) ≤ A * k ^ 22 := by positivity
    exact ⟨((r.rational_jets.deg_le_upper i (by positivity)).trans (add_le_add le_rfl up)).trans (by linear_combination k ^ 22 * d i + low + 3 * one),
      (r.rational_jets.sub_le_upper_add_lower i p).trans ((add_le_add ((r.rational_jets.upper_anti i (by positivity)
        (by linear_combination k ^ 22 * (d i + top i) + low + 4 * one)).trans up)
        (r.lower_jets (by linear_combination h.deg i + le_self_pow₀ k1 (n := 22) (by simp) + k ^ 22 * a1))).trans_eq (by ring))⟩
  have mild : (K.scaled u).Mild H (A * k ^ 22) (1 / k ^ 2) := by
    refine ⟨close.rational, ⟨_, ((e.size.eventually_le_const (lt_add_one _)).and e.over).mono fun n h => (div_le_iff₀ h.2.pos).1 h.1⟩, by positivity,
      ⟨by positivity, div_le_one_of_le₀ (one_le_pow₀ k1) (by positivity)⟩, fun i => (congrFun e.deg i).trans_le ((key i).1.trans (by grw [top i])), ?_⟩
    rw [e.tail (by positivity), tail, Fin.sum_univ_two]
    refine (add_le_add (key 0).2 (key 1).2).trans ?_
    field_simp
    linear_combination k ^ 13 * h.large.2.1 + 4 * trimConst ^ 2 * one + k ^ 14 * a1
  refine ⟨⟨H, e, mild⟩, r.rational_jets, fun i => (key i).1, ?_⟩
  rw [← e.cls r.rational_jets, ← g.cls l.rational_jets]
  exact close.length_le mild (by positivity) (by linarith)

end Stage
end Origin₃
end RankTwoForms
