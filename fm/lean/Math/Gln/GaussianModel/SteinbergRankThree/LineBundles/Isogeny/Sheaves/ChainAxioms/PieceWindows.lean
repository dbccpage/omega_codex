import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.OptimalSubsheaf
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.ChainAxioms.Energy
noncomputable section
namespace SteinbergRankThree.Isogeny.Sheaf.Windows
open GaussianFoundations Lin.Sub MeasureTheory Filter Topology Finset
open ENNReal hiding sum_div
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] {ν ι : Type} [Fintype ν] [Fintype ι] {τ : Bool → ℍ}
  {V : ι → Twist τ ν} {A B S T : Subsheaf K ν ι} {Z Z' : Cls ν} {u v c : ℝ}

variable (V A B Z) in
structure Step (v : ℝ) (S : Subsheaf K ν ι) : Prop where
  mem : S ∈ between V A B
  le : ∀ T ∈ between V A B, (cls V T).deg Z - v * rk T ≤ (cls V S).deg Z - v * rk S

variable (V Z) in
def ratio (A B : Subsheaf K ν ι) : ℝ := (cls V B - cls V A).deg Z / (rk B - rk A)

variable (V A B Z) in
structure Cuts (m : ℕ) (S : ℕ → Subsheaf K ν ι) : Prop where
  mono : Monotone S
  mem (k : ℕ) : S k ∈ between V A B
  zero : S 0 = A
  last : S m = B
  energy (v : ℝ) : ∑ k ∈ Finset.range m, energy V (S k) (S (k + 1)) Z v ≤ energy V A B Z v
  anti {j k : ℕ} : j < k → S j < S (j + 1) → S k < S (k + 1) → ratio V Z (S k) (S (k + 1)) ≤ ratio V Z (S j) (S (j + 1))

variable (V A B Z) in
def tails (c : ℝ) : ℝ≥0∞ := 2 * ∫⁻ u, {u | c ≤ |u|}.indicator (fun u => .ofReal (netGain V A B Z 0 u)) u

variable [Complete K]

theorem exists_steps (a : Algebraic V A) (l : A ≤ B) (z : Z.Pos) : ∃ μ : ℝ → Subsheaf K ν ι, Antitone μ ∧ ∀ v, Step V A B Z v (μ v) := by
  choose μ h using fun v : ℝ => exists_isBest (φ := fun S => -v * rk S) a l z ((lipschitzWith_smul (-v)).comp lipschitz_rk) fun S T => by
    linear_combination v * rk_sup_add_inf S T
  refine ⟨μ, fun u v k => (h v).mono (h u) z.nonneg ?_, fun v => ⟨(h v).mem, fun T t => by linarith [(h v).le T t]⟩⟩
  linear_combination u * rk_sup_add_inf (μ v) (μ u) + mul_nonneg (sub_nonneg.2 k) (sub_nonneg.2 (rk_mono (inf_le_left : μ v ⊓ μ u ≤ _)))

theorem exists_ladder (a : Algebraic V A) (b : Algebraic V B) (l : A ≤ B) (z : Z.Pos) (n : ℕ) {t : ℕ → ℝ} (d : Antitone t) :
    ∃ S : ℕ → Subsheaf K ν ι, Monotone S ∧ (∀ k, S k ∈ between V A B) ∧ S 0 = A ∧ (∀ k ≤ n, Step V A B Z (t k) (S (k + 1))) ∧ ∀ k > n, S (k + 1) = B := by
  obtain ⟨μ, o, h⟩ := exists_steps a l z
  obtain ⟨S, e, f⟩ : ∃ S : ℕ → Subsheaf K ν ι, S 0 = A ∧ ∀ k, S (k + 1) = if k ≤ n then μ (t k) else B :=
    ⟨fun | 0 => A | k + 1 => if k ≤ n then μ (t k) else B, rfl, fun _ => rfl⟩
  have m (k) : S k ∈ between V A B := by
    cases k; · rw [e]; exact ⟨a, le_rfl, l⟩
    rw [f]; split; exacts [(h _).mem, ⟨b, l, le_rfl⟩]
  refine ⟨S, monotone_nat_of_le_succ ?_, m, e, fun k i => by simpa [f, i] using h _, fun k i => by simp [f, i.not_ge]⟩
  rintro (_ | k); · exact e.trans_le (m 1).2.1
  rw [f (k + 1)]; split
  · rw [f, ite_eq_left (by omega)]; exact o (d k.le_succ)
  · exact (m _).2.2

theorem Step.energy_add (h : Step V A B Z c S) (a : Algebraic V A) (t : T ∈ between V S B) (z : Z.Nonneg) (v) :
    energy V A S Z v + energy V S T Z v ≤ energy V A T Z v := by
  obtain ⟨s, l, m⟩ := h.mem
  simp only [energy_def, ← mul_add, ← lintegral_add_left (measurable_netGain a l z v),
    ← ofReal_add (netGain_nonneg a s l z v _) (netGain_nonneg s t.1 t.2.1 z v _)]
  gcongr with u
  suffices gain V A S Z u ≤ gain V A T Z u - gain V S T Z u by simp only [netGain, deg_of_sub]; split <;> linarith
  refine gain_le a l fun X x => le_sub_comm.1 <| gain_le s t.2.1 fun Y y => ?_
  have p := le_gain z ⟨x.1, x.2.1, x.2.2.trans t.2.1⟩ u; have q := le_gain z ⟨y.1, l.trans y.2.1, y.2.2⟩ u
  simp only [deg_of_sub] at p q ⊢
  cases le_total u c
  · nlinarith [h.le X ⟨x.1, x.2.1, x.2.2.trans m⟩, rk_mono x.2.2]
  · nlinarith [h.le Y ⟨y.1, l.trans y.2.1, y.2.2.trans t.2.2⟩, rk_mono y.2.1]

theorem Step.spread_below (h : Step V A B Z c S) (a : Algebraic V A) (z : Z.Nonneg) (p : 0 ≤ c) : spread V A S Z ≤ tails V A B Z c := by
  obtain ⟨s, l, m⟩ := h.mem
  grw [spread_le_energy a s l z c, energy_def, tails]; gcongr with u
  rcases le_or_gt u c with k | k
  · rw [netGain, ite_eq_left k, ofReal_of_nonpos]; · exact bot_le
    exact sub_nonpos.2 <| gain_le a l fun X x => by simp only [deg_of_sub]; nlinarith [h.le X ⟨x.1, x.2.1, x.2.2.trans m⟩, rk_mono x.2.2]
  · rw [Set.indicator_of_mem (by exact k.le.trans (le_abs_self u)), netGain, netGain, ite_eq_right k.not_ge, ite_eq_right (by linarith)]
    gcongr; exact gain_le a l fun X x => le_gain z ⟨x.1, x.2.1, x.2.2.trans m⟩ u

theorem Step.spread_above (h : Step V A B Z (-c) S) (b : Algebraic V B) (z : Z.Nonneg) (p : 0 ≤ c) : spread V S B Z ≤ tails V A B Z c := by
  obtain ⟨s, l, m⟩ := h.mem
  grw [spread_le_energy s b m z (-c), energy_def, tails]; gcongr with u
  rcases le_or_gt u (-c) with k | k
  · rw [Set.indicator_of_mem (by exact (le_neg.1 k).trans (neg_le_abs u)), netGain, netGain, ite_eq_left k, ite_eq_left (by linarith)]
    refine ofReal_le_ofReal <| sub_le_iff_le_add.2 <| gain_le s m fun X x => ?_
    have := le_gain z ⟨x.1, l.trans x.2.1, x.2.2⟩ u; simp only [deg_of_sub] at this ⊢; linarith
  · rw [netGain, ite_eq_right k.not_ge, ofReal_of_nonpos]; · exact bot_le
    exact sub_nonpos.2 <| gain_le s m fun X x => by simp only [deg_of_sub]; nlinarith [h.le X ⟨x.1, l.trans x.2.1, x.2.2⟩, rk_mono x.2.1]

theorem Step.spread_window (h : Step V A B Z v S) (k : Step V A B Z u T) (l : S ≤ T) (z : Z.Nonneg) (p : 0 ≤ c) (e : u = v - c) :
    spread V S T Z ≤ .ofReal (c ^ 2 * (rk T - rk S)) :=
  (spread_le_energy h.mem.1 k.mem.1 l z v).trans <| energy_le_sq h.mem.1 k.mem.1 l z p fun X x => by
    have m : X ∈ between V A B := ⟨x.1, h.mem.2.1.trans x.2.1, x.2.2.trans k.mem.2.2⟩
    subst e; simp only [deg_of_sub]; exact ⟨by nlinarith [h.le X m, rk_mono x.2.1], by linarith [k.le X m]⟩

theorem tendsto_tails (a : Algebraic V A) (b : Algebraic V B) (l : A ≤ B) (z : Z.Nonneg) (n : spread V A B Z ≠ ⊤) : Tendsto (tails V A B Z) atTop (𝓝 0) := by
  have f : energy V A B Z 0 ≠ ⊤ := by simpa [energy_eq a b l z]
  have := tendsto_lintegral_filter_of_dominated_convergence (μ := volume) (l := atTop) (f := 0) _
    (.of_forall fun c : ℝ => (measurable_netGain a l z 0).indicator (s := {u | c ≤ |u|}) (measurableSet_le measurable_const continuous_abs.measurable))
    (.of_forall fun c => ae_of_all _ (Set.indicator_le_self _ _)) (fun h => f (by simp [energy_def, h]))
    (ae_of_all _ fun u => tendsto_const_nhds.congr' ((eventually_gt_atTop |u|).mono fun c h => by simp [h.not_ge]))
  simpa using! ENNReal.Tendsto.const_mul (a := 2) this (by simp)

theorem eventually_cuts (a : Algebraic V A) (b : Algebraic V B) (l : A ≤ B) (z : Z.Pos) (n : spread V A B Z ≠ ⊤) {ε : ℝ≥0∞} (p : 0 < ε) :
    ∀ᶠ N in atTop, ∃ S, Cuts V A B Z (2 * N ^ 2 + 2) S ∧ ∑ k ∈ Finset.range (2 * N ^ 2 + 2), spread V (S k) (S (k + 1)) Z ≤ ε := by
  have t := tendsto_tails a b l z.nonneg n
  filter_upwards [eventually_gt_atTop 0, ((((tendsto_ofReal ((tendsto_inv_atTop_zero.pow 2).mul_const (rk B - rk A))).add t).add t).comp
    tendsto_natCast_atTop_atTop).eventually_le_const (u := ε) (by simpa)] with N q e
  obtain ⟨S, mo, m, o, s, f⟩ := exists_ladder a b l z (2 * N ^ 2) (t := fun k => N - k / N) fun _ _ _ => by dsimp only; gcongr
  refine ⟨S, ⟨mo, m, o, f _ (by simp), fun v => ?_, ?_⟩, le_trans ?_ e⟩
  · suffices ∀ j ≤ 2 * N ^ 2 + 1, ∑ k ∈ Finset.range (j + 1), energy V (S k) (S (k + 1)) Z v ≤ energy V A (S (j + 1)) Z v from
      (this _ le_rfl).trans (by rw [f _ (by simp)])
    intro j i; induction j with
    | zero => simp [o]
    | succ j ih => grw [sum_range_succ, ih (by omega)]; exact (s j (by omega)).energy_add a ⟨(m _).1, mo (j + 1).le_succ, (m _).2.2⟩ z.nonneg v
  · rintro j (_ | k) i x y; · omega
    have w : k ≤ 2 * N ^ 2 := not_lt.1 fun w => y.not_ge ((m _).2.2.trans (f k w).ge)
    calc _ ≤ (N - k / N : ℝ) := (div_le_iff₀ (sub_pos.2 (rk_strictMono y))).2 (by rw [deg_of_sub]; linarith [(s k w).le _ (m (k + 1 + 1))])
      _ ≤ (N - j / N : ℝ) := by gcongr; omega
      _ ≤ _ := (le_div_iff₀ (sub_pos.2 (rk_strictMono x))).2 (by rw [deg_of_sub]; linarith [(s j (by omega)).le _ (m j)])
  rw [sum_range_succ, sum_range_succ', o]
  refine add_le_add_three ?_ (Step.spread_below (by simpa using s 0 (Nat.zero_le _)) a z.nonneg N.cast_nonneg) ?_
  · refine (sum_le_sum fun k i => (s k (Finset.mem_range.1 i).le).spread_window (c := (N : ℝ)⁻¹) (s (k + 1) (Finset.mem_range.1 i)) (mo (by simp)) z.nonneg
      (by simp) (by push_cast; ring)).trans ?_
    rw [← ofReal_sum_of_nonneg fun k _ => mul_nonneg (sq_nonneg _) (sub_nonneg.2 (rk_mono (mo (by simp)))), ← mul_sum, sum_range_sub fun k => rk (S (k + 1))]
    gcongr; exacts [(m _).2.2, (m _).2.1]
  · rw [f (2 * N ^ 2 + 1) (by simp)]
    exact Step.spread_above (by convert s _ le_rfl using 1; push_cast; field_simp; ring) b z.nonneg N.cast_nonneg

theorem Cuts.cross {m S} (h : Cuts (K := K) V A B Z m S) (z : Z.Nonneg) (z' : Z'.Nonneg) (n : spread V A B Z ≠ ⊤) (n' : spread V A B Z' ≠ ⊤) (p : 0 < c) :
    2 * c * (∑ k ∈ Finset.range m, (cls V (S (k + 1)) - cls V (S k)).deg Z * (cls V (S (k + 1)) - cls V (S k)).deg Z' / (rk (S (k + 1)) - rk (S k)) -
      (cls V B - cls V A).deg Z * (cls V B - cls V A).deg Z' / (rk B - rk A)) ≤ (spread V A B Z').toReal + c ^ 2 * (spread V A B Z).toReal := by
  have l := (h.mem 0).2.1.trans (h.mem 0).2.2; have s (k : ℕ) : S k ≤ S (k + 1) := h.mono k.le_succ
  have d (Z) : ∑ k ∈ Finset.range m, (cls V (S (k + 1)) - cls V (S k)).deg Z = (cls V B - cls V A).deg Z := by
    rw [← deg_of_sum, sum_range_sub fun k => cls V (S k), h.zero, h.last]
  have r : ∑ k ∈ Finset.range m, (rk (S (k + 1)) - rk (S k)) = rk B - rk A := by rw [sum_range_sub fun k => rk (S k), h.zero, h.last]
  refine le_trans (le_of_eq ?_) ((pair_le_spread l n' _ (fun k => ratio V Z (S k) (S (k + 1)) - ratio V Z A B) _ _ (d Z') r (fun w u => ?_) p).trans ?_)
  · have e (k) (g g' x : ℝ) : (ratio V Z (S k) (S (k + 1)) - g) * (x - g' * (rk (S (k + 1)) - rk (S k))) = (cls V (S (k + 1)) - cls V (S k)).deg Z * x /
        (rk (S (k + 1)) - rk (S k)) + -g * x + -g' * (cls V (S (k + 1)) - cls V (S k)).deg Z + g * g' * (rk (S (k + 1)) - rk (S k)) := by
      unfold ratio; linear_combination -g' * deg_div_mul (V := V) (s k) Z
    simp only [e, sum_add_distrib, ← mul_sum, d, r]; congr 1; unfold ratio
    linear_combination -((cls V B - cls V A).deg Z' / (rk B - rk A)) * deg_div_mul (V := V) l Z
  · suffices ∀ j, ∑ k ∈ Finset.range j with w ≤ ratio V Z (S k) (S (k + 1)) - ratio V Z A B,
      ((cls V (S (k + 1)) - cls V (S k)).deg Z' - u * (rk (S (k + 1)) - rk (S k))) ≤ gain V A B Z' u from this m
    intro j; rw [sum_filter]; induction j with
    | zero => exact gain_nonneg (h.zero ▸ (h.mem 0).1) l z' u
    | succ j ih =>
      have o {k} (e : S k = S (k + 1)) : (cls V (S (k + 1)) - cls V (S k)).deg Z' - u * (rk (S (k + 1)) - rk (S k)) = 0 := by rw [e, deg_of_sub]; ring
      rcases (s j).eq_or_lt with e | e; · rwa [sum_range_succ, o e, ite_self, add_zero]
      by_cases q : w ≤ ratio V Z (S j) (S (j + 1)) - ratio V Z A B; swap; · rwa [sum_range_succ, ite_eq_right q, add_zero]
      rw [sum_congr rfl fun k i => ite_eq_left_iff.2 fun f => (o ((s k).eq_of_not_lt fun x => f ?_)).symm, sum_sub_distrib, ← mul_sum, ← deg_of_sum,
        sum_range_sub fun k => cls V (S k), sum_range_sub fun k => rk (S k), h.zero]
      · exact le_gain z' (h.mem _) u
      · rcases (mem_range_succ_iff.1 i).eq_or_lt with rfl | i; exacts [q, by linarith [h.anti i x e]]
  gcongr
  rw [← ofReal_le_iff_le_toReal n, spread_eq_energy l, ofReal_sum_of_nonneg fun k _ => mul_nonneg (sub_nonneg.2 (rk_mono (s k))) (sq_nonneg _)]
  refine (sum_le_sum fun k _ => ?_).trans (h.energy _)
  rw [energy_eq (h.mem _).1 (h.mem _).1 (s k) z, ← ratio, ratio]; refine le_add_left (le_of_eq ?_)
  rcases eq_or_ne (rk (S (k + 1)) - rk (S k)) 0 with e | e; · simp [e]
  congr 1; field_simp
