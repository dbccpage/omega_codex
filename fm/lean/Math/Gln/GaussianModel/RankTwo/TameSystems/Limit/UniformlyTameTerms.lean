import Gln.GaussianModel.RankTwo.TameSystems.Perturbation.ClassSemicontinuity
import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.HeightConvergence
import Gln.GaussianModel.RankTwo.TameSystems.Limit.ClassConvergence
import Gln.GaussianModel.MaassForms.Variety.Limit.VolumeSemicontinuity
import Mathlib.Analysis.SumIntegralComparisons

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {X : ∀ n, Sys (Ω n)} {N A B : ∀ n, (Ω n).Sub Unit} {a : Fin 2 → ℝ} {b c v Λ : ℝ}

theorem Limit.family_tilt {Ω : Lin} [Tensor Ω] (V : Variety Ω (Fin 2)) (X i Λ) : V.family.tilt (fun _ => X) i Λ = (V.height i).tilt X Λ :=
  (V.family.lim_const ((V.height i).tilt X (Λ * 1) / 1)).trans (by simp)

theorem Over.tendsto_term_tilt (x : 𝓕.Over X) (i) (l : 0 ≤ Λ) :
    Tendsto (fun n => (𝓕.term n).family.tilt (fun _ => X n) i (Λ * 𝓕.unit n) / 𝓕.unit n) 𝓕.𝒰 (𝓝 (𝓕.tilt X i Λ)) :=
  (x.tendsto_tilt i l).congr fun n => by rw [Limit.family_tilt]

theorem Over.eventually_lt_term_deg (x : 𝓕.Over X) (t : ∀ᶠ n in 𝓕.𝒰, (𝓕.term n).family.Rational fun _ => X n) {i} (h : c < 𝓕.deg X i) :
    ∀ᶠ n in 𝓕.𝒰, c < (𝓕.term n).family.deg (fun _ => X n) i / 𝓕.unit n := by
  obtain ⟨Λ, l⟩ := exists_lt_of_lt_ciSup h
  filter_upwards [t, (x.tendsto_term_tilt i Λ.cast_nonneg).eventually_const_lt l] with n r h
  exact h.trans_le (div_le_div_of_nonneg_right (r.over.tilt_le_of_nat (r.tilt_le i) (𝓕.mul_unit_nonneg_for_price Λ.cast_nonneg n)) (𝓕.unit_pos n).le)

theorem Over.rational_of_terms (x : 𝓕.Over X) (t : ∀ᶠ n in 𝓕.𝒰, (𝓕.term n).family.Rational fun _ => X n)
    (h : ∀ i, ∀ c > a i, ∀ᶠ n in 𝓕.𝒰, (𝓕.term n).family.deg (fun _ => X n) i ≤ c * 𝓕.unit n) : 𝓕.Rational X ∧ (∀ i, 𝓕.deg X i ≤ a i) ∧
      ∀ v, (∀ᶠ n in 𝓕.𝒰, (𝓕.term n).family.vol ((𝓕.term n).family.cls fun _ => X n) ≤ v * 𝓕.unit n ^ 2) → 𝓕.vol (𝓕.cls X) ≤ v := by
  have ⟨r, d⟩ := x.rational (a := a) fun i Λ => le_of_forall_gt_imp_ge_of_dense fun c l => le_of_tendsto (x.tendsto_term_tilt i Λ.cast_nonneg) (by
    filter_upwards [t, h i c l] with n r h
    exact (div_le_iff₀ (𝓕.unit_pos n)).2 ((r.over.tilt_le_of_nat (r.tilt_le i) (𝓕.mul_unit_nonneg_for_price Λ.cast_nonneg n)).trans h))
  obtain ⟨C, c⟩ := (eventually_all.2 fun i => eventually_gt_atTop (a i)).exists
  exact ⟨r, d, fun v l => vol_le_of_terms r (t.and ((eventually_all.2 fun i => h i C (c i)).and l))⟩

theorem Rational.converges_of_le {f : I → ℝ} (x : 𝓕.Rational X) (l : Tendsto f 𝓕.𝒰 (𝓝 (∑ i, 𝓕.deg X i)))
    (h : ∀ᶠ n in 𝓕.𝒰, (𝓕.term n).family.Rational (fun _ => X n) ∧ ∑ i, (𝓕.term n).family.deg (fun _ => X n) i / 𝓕.unit n ≤ f n) : 𝓕.Converges X := by
  have t := h.mono fun _ h => h.1
  refine ⟨x, t, fun i => tendsto_order.2 ⟨fun _ => x.over.eventually_lt_term_deg t, fun c lt => ?_⟩⟩
  have e (g : Fin 2 → ℝ) : ∑ j, g j = g i + g (i + 1) := by fin_cases i <;> simp [add_comm]
  have p := half_pos (sub_pos.2 lt)
  filter_upwards [h, l.eventually_lt_const (lt_add_of_pos_right _ p), x.over.eventually_lt_term_deg t (sub_lt_self (𝓕.deg X (i + 1)) p)] with n ⟨_, h⟩ k m
  rw [e] at h k
  linarith

theorem Rational.converges_pow {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω (Fin 2)} {X : Sys Ω} {u k : ℕ → ℕ} {t : ℝ} (x : V.family.Rational fun _ => X)
    (top : Tendsto u (hyperfilter ℕ) atTop) (h : Tendsto (fun n => (k n / u n : ℝ)) (hyperfilter ℕ) (𝓝 t)) :
    (V.family.scale u).Even (fun n => X ^ k n) (t • V.family.deg fun _ => X) ∧ (V.family.scale u).Converges fun n => X ^ k n := by
  have unit : ∀ᶠ n in hyperfilter ℕ, (V.family.scale u).unit n = u n := (top.eventually_ge_atTop 1).mono fun n h => by simpa
  replace h : Tendsto (fun n => k n / (V.family.scale u).unit n) (hyperfilter ℕ) (𝓝 t) := h.congr' (unit.mono fun _ e => by simp only [e])
  have e : (V.family.scale u).Even (fun n => X ^ k n) (t • V.family.deg fun _ => X) :=
    Over.even_of_tendsto (𝓕 := V.family.scale u) (x.over.pows k) (fun i => h.mul_const (V.family.deg (fun _ => X) i)) fun i ε e => by
      filter_upwards [unit, top.eventually (x.eventually_even i (C := |t| + 1) (by positivity) e),
        h.eventually_le_const (u := |t| + 1) (by linarith [le_abs_self t])] with n unit even l
      have p := (V.family.scale u).unit_pos n
      have := even.exists.choose_spec (k n) (unit ▸ (div_le_iff₀ p).1 l)
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ p.ne', unit]
      simpa only [Variety.family_unit, mul_one, one_mul] using! this
  refine ⟨e, e.rational, .of_forall fun n => x.pow (k n), fun i => ?_⟩
  rw [e.deg_eq]
  exact (h.mul_const _).congr fun n => by rw [div_mul_eq_mul_div, ← deg_pow x]; rfl

namespace Limit

theorem sum_tail_le (x : 𝓕.NormLe X b) (p : 0 < b) (m : ℕ) : ∑ j ∈ .range (m + 1), 𝓕.tail X (j * b) ≤ 3 * b := by
  have h := AntitoneOn.sum_le_integral (x₀ := 0) (a := m) (f := fun s => 𝓕.tail X (s * b)) fun s h _ _ l =>
    x.rational.over.tail_anti (mul_nonneg h.1 p.le) (by gcongr)
  have z : 𝓕.tail X 0 ≤ b + b := by simpa [tail] using add_le_add (x.upperLe.deg_le 0) (x.upperLe.deg_le 1)
  simp only [zero_add, intervalIntegral.integral_comp_mul_right _ p.ne', zero_mul, smul_eq_mul, le_inv_mul_iff₀ p] at h
  rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul]
  exact le_of_mul_le_mul_left (by nlinarith [x.squaresLe_tail (m * b) (by positivity)]) p

theorem squares_le_sum (y : 𝓕.Subsheaf A) (p : 0 ≤ b) (m : ℕ) :
    Move.squares 𝓕 A (2 * (m * b)) ≤ 4 * b * 𝓕.corank A * ∑ j ∈ .range m, 𝓕.tail (quot A) (j * b) := by
  refine (le_add_of_nonneg_right (mul_nonneg (a := 4 * (m * b)) (by positivity) (Move.slack_nonneg (τ := 2 * (m * b)) y (by positivity)))).trans ?_
  induction m with
  | zero => simp [Move.squares]
  | succ m h =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith [Move.squares_le (𝓕 := 𝓕) (Y := A) (σ := 2 * (m * b)) (τ := 2 * ((m + 1) * b)) (by positivity) (by linarith),
      mul_le_mul_of_nonneg_left (y.slack_le_tail (τ := m * b) (by positivity)) p]

section
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω (Fin 2)} {N A Z : Ω.Sub Unit}

theorem fill (n : V.const N) (z : V.const Z) (c : IsCompl N Z) (a : V.field A) (l : A ≤ N) :
    V.family.corank (fun _ => A ⊔ Z) = exc N A ∧ ∀ i, ∀ Λ ≥ 0, V.family.tilt (quot fun _ => A ⊔ Z) i Λ = V.family.tilt (fun _ => sys N A) i Λ := by
  have e := Cut.excess_top_inf_sup_of_isCompl (A := A) c
  have f := Cut.inf_fill (A := A) c
  rw [inf_of_le_right l] at e f
  refine ⟨by rw [← e]; simp [corank, exc], fun i Λ p => ?_⟩
  have y := Class.sup _ a (V.le z)
  unfold quot
  rw [family_tilt, family_tilt, Height.tilt_sys _ (Class.top _) y, Height.tilt_sys _ (V.le n) a, e, ← PHom.map_inf _ (V.le n) a, ← PHom.map_inf _ (Class.top _) y,
    inf_of_le_right l, top_inf_eq]
  congr 1
  refine le_antisymm (by rw [PHom.map_sup _ a (V.le z)]; exact tiltHt_sup_neutral p ((V.height i).neutral z) _) ?_
  conv_lhs => rw [← f, inf_comm, PHom.map_inf _ y (V.le n)]
  exact tiltHt_inf_neutral p ((V.height i).neutral n) _

theorem exists_fixed {m : ℕ} (x : V.family.Rational fun _ => sys N A) (l : A ≤ N) (p : 0 < b) (big : 4 ≤ m)
    (h : ∑ j ∈ .range m, V.family.tail (fun _ => sys N A) (j * b) ≤ 4 * b) : ∃ B ≤ N, m * dist B A ≤ 2 * exc N A ∧
      V.family.NormLe (fun _ => sys N B) (√(32 * heightsConst) * b) ∧
      exc N B * ∑ i, V.family.deg (fun _ => sys N B) i ≤ exc N A * ∑ i, V.family.deg (fun _ => sys N A) i := by
  have ⟨n, a, r⟩ : V.const N ∧ V.field A ∧ _ := Sys.over_sys.1 (Eventually.exists x.over).choose_spec
  obtain ⟨Z, z, c⟩ := V.rich.exists_isCompl (le_baseConstantPart n)
  have ⟨cor, tilt⟩ := fill n z c a l
  have ⟨y, deg⟩ := subsheaf_of_tilt (𝓕 := V.family) (Y := fun _ => A ⊔ Z) (a := fun i => exc N A * V.family.deg (fun _ => sys N A) i)
    (.of_forall fun _ => Class.sup _ a (V.le z)) fun i τ => by rw [cor, tilt i τ τ.cast_nonneg]; exact mul_le_mul_of_nonneg_left (x.tilt_le i τ) r.le
  have t0 : 0 ≤ 2 * (m * b) := by positivity
  obtain ⟨Y, s, least⟩ := exists_fixed_trunc_eq V t0 (A ⊔ Z)
  have ⟨sn, cn⟩ := subsheaf_const (𝓕 := V.family) fun _ => n
  have ⟨sz, cz⟩ := subsheaf_const (𝓕 := V.family) fun _ => z
  have gap (X Y : Ω.Sub Unit) : V.family.gap (fun _ => X) (fun _ => Y) = dist X Y := lim_const ..
  have inf (X Y : Ω.Sub Unit) : dist (X ⊓ N) (Y ⊓ N) ≤ dist X Y := add_le_add (excess_inf_right_le ..) (excess_inf_right_le ..)
  have sup (X Y : Ω.Sub Unit) : dist (X ⊔ Z) (Y ⊔ Z) ≤ dist X Y := add_le_add (excess_sup_right_le ..) (excess_sup_right_le ..)
  have w : V.family.Subsheaf fun _ => Y ⊓ N ⊔ Z := (s.inf sn).sup sz
  have tames : V.family.Tames (2 * (m * b)) (fun _ => Y ⊓ N ⊔ Z) fun _ => A ⊔ Z := by
    refine ⟨t0, w, le_antisymm (least ▸ add_le_add (V.family.nef_rulings.dot_mono ?_) (mul_le_mul_of_nonneg_left ?_ t0)) (w.trunc_le V.family.nef_rulings t0 _)⟩
    · exact ((s.inf sn).chern_sup_le sz).trans (by simpa [cz, cn] using s.chern_inf_le sn)
    · have := (sup _ _).trans (inf Y (A ⊔ Z))
      rwa [sup_inf_assoc_of_le _ l, c.symm.inf_eq_bot, sup_bot_eq, ← gap] at this
  have f : V.field (Y ⊓ N) := Class.inf _ s.field.exists.choose_spec (V.le n)
  have ⟨cor', tilt'⟩ := fill n z c f inf_le_right
  have d := inf (Y ⊓ N ⊔ Z) (A ⊔ Z)
  simp only [sup_inf_assoc_of_le _ l, sup_inf_assoc_of_le _ inf_le_right, c.symm.inf_eq_bot, sup_bot_eq] at d
  have ht := (tames.ht_le y).trans ((dot_rulings _).trans_le (add_le_add (deg 0) (deg 1)))
  rw [gap, ← mul_add, ← Fin.sum_univ_two] at ht
  have first : ∑ i, V.family.deg (fun _ => sys N A) i ≤ 4 * b := by
    simpa [tail] using (Finset.single_le_sum (fun (j : ℕ) _ => x.tail_nonneg (u := j * b) (by positivity)) (Finset.mem_range.2 (by omega : 0 < m))).trans h
  have near : m * dist (Y ⊓ N) A ≤ 2 * exc N A := le_of_mul_le_mul_left (by
    linarith [mul_le_mul_of_nonneg_left d t0, mul_le_mul_of_nonneg_left first r.le, (nef_chern (𝓕 := V.family) fun _ => Y ⊓ N ⊔ Z).total_nonneg]) p
  have half : exc N A / 2 ≤ exc N (Y ⊓ N) := by
    nlinarith [excess_triangle₄ N (Y ⊓ N) A, excess_le_dist₂ (Y ⊓ N) A, dist_nonneg (x := Y ⊓ N) (y := A), show (4 : ℝ) ≤ m from mod_cast big]
  have tail {A} (t : ∀ i, ∀ Λ ≥ 0, V.family.tilt (quot fun _ => A ⊔ Z) i Λ = V.family.tilt (fun _ => sys N A) i Λ) {u} (p : 0 ≤ u) :
      V.family.tail (quot fun _ => A ⊔ Z) u = V.family.tail (fun _ => sys N A) u := by simp [Varieties.tail, Varieties.deg, t, p]
  have pos : 0 < exc N (Y ⊓ N) := by linarith
  have x' : V.family.Rational fun _ => sys N (Y ⊓ N) :=
    ⟨.of_forall fun _ => Sys.over_sys.2 ⟨n, f, pos⟩, by simpa [tilt'] using (w.rational (cor' ▸ pos)).bdd⟩
  have := heightsConst_pos
  refine ⟨_, inf_le_right, near, x'.normLe (by positivity) fun R r0 => le_of_mul_le_mul_left ?_ pos, ?_⟩
  · have k := (w.squaresLe_tail tames.squares R r0).trans (mul_le_mul_of_nonneg_left (squares_le_sum y p.le m) this.le)
    rw [intervalIntegral.integral_const_mul, cor, cor', intervalIntegral.integral_congr fun u m => tail tilt' (Set.uIcc_of_le r0 ▸ m).1,
      Finset.sum_congr rfl fun j _ => tail tilt (by positivity), mul_left_comm] at k
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc _ ≤ heightsConst * (4 * b * exc N A * (4 * b)) := k.trans (by gcongr)
      _ = exc N A / 2 * (32 * heightsConst * b ^ 2) := by ring
      _ ≤ _ := by gcongr
  · refine le_trans (le_of_eq ?_) ((le_add_of_nonneg_right (mul_nonneg t0 dist_nonneg)).trans ht)
    simp [dot_rulings, w.degree_chern, cor', Varieties.deg, tilt', mul_add]

end

theorem tendsto_share (o : 𝓕.Over fun n => sys (N n) (A n)) (l : ∀ᶠ n in 𝓕.𝒰, B n ≤ N n)
    (t : Tendsto (fun n => dist (B n) (N n ⊓ A n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 0)) : Tendsto (fun n => exc (N n) (B n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 1) ∧
      (𝓕.Incl (fun n => sys (N n) (A n)) fun n => sys (N n) (B n)) ∧ 𝓕.Incl (fun n => sys (N n) (B n)) fun n => sys (N n) (A n) := by
  have pos := Eventually.mono o fun _ h => (Sys.over_sys.1 h).2.2
  have s : Tendsto (fun n => exc (N n) (B n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 1) := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) (by
    filter_upwards [pos, l] with n p l
    rw [Real.dist_eq, div_sub_one p.ne', abs_div, abs_of_pos p]
    gcongr
    rw [excess_of_ge₂ l, excess_eq_rank_sub_rank_inf₂, abs_le, dist_eq_excess_add_excess]
    constructor <;> linarith [excess_swap₂ (B n) (N n ⊓ A n), exc_nonneg (B n) (N n ⊓ A n), exc_nonneg (N n ⊓ A n) (B n)]) t)
  refine ⟨s, fun ε e => ?_, fun ε e => ?_⟩
  · filter_upwards [pos, l, t.eventually_lt (s.const_mul ε) (by simpa)] with n p l h
    rw [← mul_div_assoc, div_lt_div_iff_of_pos_right p] at h
    exact Sys.incl_sys le_rfl (by rw [inf_of_le_right l, dist_comm]; exact h.le) (by simp [e])
  · filter_upwards [pos, l, t.eventually_le_const e] with n p l h
    exact Sys.incl_sys le_rfl (by rwa [inf_of_le_right l, ← div_le_iff₀ p]) (by simp [e])

end Limit

theorem NormLe.exists_tame_terms (x : 𝓕.NormLe (fun n => sys (N n) (A n)) b) (p : 0 < b) :
    ∃ B ≤ N, Tendsto (fun n => dist (B n) (N n ⊓ A n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 0) ∧ (𝓕.Incl (fun n => sys (N n) (A n)) fun n => sys (N n) (B n)) ∧
      (𝓕.Incl (fun n => sys (N n) (B n)) fun n => sys (N n) (A n)) ∧ (𝓕.Converges fun n => sys (N n) (B n)) ∧
      ∀ᶠ n in 𝓕.𝒰, (𝓕.term n).family.NormLe (fun _ => sys (N n) (B n)) (√(32 * heightsConst) * b * 𝓕.unit n) := by
  have o := x.rational.over
  obtain ⟨C, l, t, c⟩ := x.rational.exists_converges
  have y := c.rational
  have ⟨s, lo, hi⟩ := Limit.tendsto_share o (.of_forall l) t
  have sums (m : ℕ) : ∀ᶠ n in 𝓕.𝒰, ∑ j ∈ .range (m + 1), (𝓕.term n).family.tail (fun _ => sys (N n) (C n)) (j * (b * 𝓕.unit n)) ≤ 4 * (b * 𝓕.unit n) := by
    filter_upwards [(tendsto_finsetSum (.range (m + 1)) fun j _ => tendsto_finsetSum .univ fun i _ =>
      (c.tendsto i).sub (y.over.tendsto_term_tilt (Λ := j * b) i (by positivity))).eventually_le_const (u := 4 * b)
        (lt_of_le_of_lt (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => sub_le_sub (hi.deg_le y.over x.rational i) (lo.tilt_le o y.over i (by positivity)))
          ((Limit.sum_tail_le x p m).trans_lt (by linarith)))] with n h
    simpa only [← sub_div, ← Finset.sum_div, div_le_iff₀ (𝓕.unit_pos n), mul_assoc, tail] using h
  obtain ⟨m, top, sums⟩ := (slow_tendsto.and (slow_of_eventually (.of_forall sums))).exists
  have := (c.term.and ((top.eventually_ge_atTop 3).and sums)).mono fun n h => Limit.exists_fixed h.1 (l n) (mul_pos p (𝓕.unit_pos n)) (Nat.succ_le_succ h.2.1) h.2.2
  obtain ⟨B', h⟩ := skolem.1 this
  obtain ⟨B, l', e⟩ : ∃ B ≤ N, ∀ᶠ n in 𝓕.𝒰, B' n = B n := ⟨N ⊓ B', inf_le_left, h.mono fun _ h => (inf_of_le_right h.1).symm⟩
  replace h := (h.and e).mono fun n h => h.2 ▸ h.1.2
  have pos := Eventually.mono y.over fun _ h => (Sys.over_sys.1 h).2.2
  have t' : Tendsto (fun n => dist (B n) (N n ⊓ C n) / exc (N n) (C n)) 𝓕.𝒰 (𝓝 0) := by
    refine squeeze_zero' (pos.mono fun _ _ => by positivity) ?_ ((tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp top)).const_div_atTop (2 : ℝ))
    filter_upwards [h, pos] with n h p
    rw [inf_of_le_right (l n), div_le_div_iff₀ p (by dsimp; positivity), mul_comm]; exact h.1
  have ⟨s', lo', hi'⟩ := Limit.tendsto_share y.over (.of_forall l') t'
  have o' : 𝓕.Over fun n => sys (N n) (B n) := h.mono fun _ h => (Eventually.exists h.2.1.rational.over).choose_spec
  have z := hi'.rational o' y
  refine ⟨B, l', squeeze_zero' (.of_forall fun _ => div_nonneg dist_nonneg (exc_nonneg ..)) (pos.mono fun n p => ?_) (by simpa using (t'.mul s).add t), lo.comp lo', hi'.comp hi,
    z.converges_of_le (Tendsto.mono_right ((tendsto_finsetSum .univ fun i _ => c.tendsto i).div s' one_ne_zero) ?_) ?_, h.mono fun _ h => by rw [mul_assoc]; exact h.2.1⟩
  · rw [div_mul_div_cancel₀ p.ne', ← add_div, inf_of_le_right (l n)]; exact div_le_div_of_nonneg_right (dist_triangle ..) (exc_nonneg ..)
  · simp only [div_one, fun i => (hi'.deg_le o' y i).antisymm (lo'.deg_le y.over z i), le_rfl]
  · filter_upwards [h, pos, o'] with n h p o
    have := 𝓕.unit_pos n
    have := (Sys.over_sys.1 o).2.2
    refine ⟨h.2.1.rational, ?_⟩
    simp only [Pi.div_apply, ← Finset.sum_div]
    field_simp
    linarith [h.2.2]

end
end Maass.Varieties
