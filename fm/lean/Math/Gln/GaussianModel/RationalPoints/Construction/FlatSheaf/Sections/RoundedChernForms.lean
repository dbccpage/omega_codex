import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Defs
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.EulerCharacteristic
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Piece

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Filter Topology Finset
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U I : Type} [AddCommGroup U] [Module ℝ U]
  [FiniteDimensional ℝ U]

namespace Round

theorem exists_real {m : ℝ} (l : 1 ≤ m) : ∃ r : ℝ → ℝ, (Set.range r).Finite ∧ ∀ t, m ^ 2 * (r t - t) ^ 2 ≤ 1 + t ^ 4 ∧ |r t| ≤ 1 + |t| := by
  have p := one_pos.trans_le l
  refine ⟨fun t => if |t| ≤ m then ⌊m * t⌋ / m else 0, (((Set.finite_Icc ⌊m * -m⌋ ⌊m * m⌋).image fun n : ℤ => n / m).insert 0).subset ?_, fun t => ?_⟩
  · rintro _ ⟨t, rfl⟩
    dsimp only; split_ifs with h
    exacts [.inr ⟨_, ⟨by gcongr; exact (abs_le.1 h).1, by gcongr; exact (abs_le.1 h).2⟩, rfl⟩, .inl rfl]
  dsimp only; split_ifs with h
  · have a := Int.floor_le (m * t); have b := Int.lt_floor_add_one (m * t)
    rw [← mul_pow, mul_sub, mul_div_cancel₀ _ p.ne', abs_le, le_div_iff₀ p, div_le_iff₀ p]
    exact ⟨by nlinarith [sq_nonneg (t ^ 2)], by nlinarith [neg_abs_le t], by nlinarith [le_abs_self t]⟩
  · have : m ^ 2 ≤ t ^ 2 := sq_le_sq.2 (by grind)
    exact ⟨by nlinarith [sq_nonneg t], by grind⟩

end Round

variable [ShiftRightModule c.spectrum U] {W : Stages c U I} {𝒰 : Ultrafilter I} {B : ENNReal}

theorem Round.good_mono {W : Stage c U} {E : W.Cover} {S} {q q' : Form U} (h : E.Good S q) (p : ∀ x, 0 ≤ q x) (l : ∀ x, q x ≤ q' x) : E.Good S q' :=
  have s (x) : q x ^ 2 ≤ q' x ^ 2 := pow_le_pow_left₀ (p x) (l x) 2
  { h with var y := (h.var y).trans (s y), centre x := (h.centre x).trans (s x)
           disc y u := (h.disc y u).trans (mul_le_mul (l y) (l u) (p u) ((p y).trans (l y))) }

namespace Round

structure Fourth (W : Stage c U) (f : W.J → Form U) (g : Form U) : Prop where
  size : W.size ≤ 2
  le (x) : W.sum (fun j => (W j).size * f j x ^ 4) ≤ g x ^ 4

variable (g : Form U)

theorem coord_moment (ℓ : Module.Dual ℝ (Form U)) : ∃ C, ∀ {W : Stage c U} {f}, Fourth W f g → W.sum (fun j => (W j).size * ℓ (f j) ^ 4) ≤ C := by
  induction mem_span_eval ℓ using Submodule.span_induction with
  | mem _ m => obtain ⟨x, rfl⟩ := m; exact ⟨_, fun h => h.le x⟩
  | zero => exact ⟨0, by simp [Stage.sum]⟩
  | add u v _ _ a b =>
    obtain ⟨A, a⟩ := a; obtain ⟨B, b⟩ := b
    refine ⟨8 * (A + B), fun {W f} h => ?_⟩
    grw [← a h, ← b h, ← Stage.sum_add, ← Stage.sum_const_mul]
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (W.nonneg j)
    have := mul_le_mul_of_nonneg_left (Even.add_pow_le (n := 4) (a := u (f j)) (b := v (f j)) (by decide)) (W j).size_nonneg
    norm_num at this ⊢; linarith
  | smul t u _ a =>
    obtain ⟨A, a⟩ := a
    refine ⟨t ^ 4 * A, fun h => ?_⟩
    grw [← a h, ← Stage.sum_const_mul]; simp [mul_pow, mul_left_comm]

theorem exists_finite {q : Form U} (p : q.PosDef) : ∃ R : Form U → Form U, (Set.range R).Finite ∧
    (∀ g i, |(Module.finBasis ℝ _).coord i (R g)| ≤ 1 + |(Module.finBasis ℝ _).coord i g|) ∧
    ∀ {W : Stage c U} {f}, Fourth W f g → ∀ x, W.sum (fun j => (W j).size * (R (f j) x - f j x) ^ 2) ≤ q x ^ 2 := by
  let b := Module.finBasis ℝ (Form U)
  choose A _ a using fun i => exists_abs_le p (b i)
  choose C k using fun i => coord_moment g (b.coord i)
  obtain ⟨m, pos, big⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((tendsto_pow_atTop two_ne_zero).eventually_ge_atTop ((∑ i, (2 + C i)) * ∑ i, A i ^ 2))).exists
  obtain ⟨r, f, near⟩ := exists_real pos
  refine ⟨fun g => ∑ i, r (b.coord i g) • b i, ((Set.Finite.pi' fun _ => f).image fun t => ∑ i, t i • b i).subset
    (Set.range_subset_iff.2 fun g => ⟨_, fun i => ⟨_, rfl⟩, rfl⟩), fun g i => ?_, fun {W f} h x => ?_⟩
  · rw [Module.Basis.coord_apply, b.repr_sum_self]; exact (near _).2
  have one (g : Form U) : m ^ 2 * ((∑ i, r (b.coord i g) • b i) x - g x) ^ 2 ≤ (∑ i, (1 + b.coord i g ^ 4)) * ((∑ i, A i ^ 2) * q x ^ 2) := by
    have e : m * ((∑ i, r (b.coord i g) • b i) x - g x) = ∑ i, m * (r (b.coord i g) - b.coord i g) * b i x := by
      rw [← congrArg (· x) (b.sum_repr g)]; simp only [Form.sum_apply, ← sum_sub_distrib, mul_sum]; simp [sub_mul, mul_assoc]
    grw [← mul_pow, e, sum_mul_sq_le_sq_mul_sq, sum_mul _ _ (q x ^ 2)]
    refine mul_le_mul (sum_le_sum fun i _ => ?_) (sum_le_sum fun i _ => ?_) (by positivity) (by positivity)
    · rw [mul_pow]; exact (near _).1
    · grw [← mul_pow, ← sq_abs, a]
  refine le_of_mul_le_mul_left ?_ (pow_pos (one_pos.trans_le pos) 2)
  calc _ ≤ W.sum fun j => (W j).size * ((∑ i, (1 + b.coord i (f j) ^ 4)) * ((∑ i, A i ^ 2) * q x ^ 2)) := by
        rw [← Stage.sum_const_mul]
        exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ((mul_left_comm ..).trans_le (mul_le_mul_of_nonneg_left (one _) (W j).size_nonneg)) (W.nonneg j)
    _ = (∑ i, (W.size + W.sum fun j => (W j).size * b.coord i (f j) ^ 4)) * (∑ i, A i ^ 2) * q x ^ 2 := by
        simp only [Stage.size, ← Stage.sum_add, ← Stage.sum_sum, ← Stage.sum_mul_const, ← mul_one_add, ← mul_sum, mul_assoc]
    _ ≤ _ := by grw [← big]; gcongr with i; exacts [h.size, k i h]

theorem exists_fourth : ∃ q : Form U, ∀ {W : Stage c U} {f f'}, Fourth W f g →
    (∀ j i, |(Module.finBasis ℝ _).coord i (f' j)| ≤ 1 + |(Module.finBasis ℝ _).coord i (f j)|) → Fourth W f' q := by
  set b := Module.finBasis ℝ (Form U)
  obtain ⟨q, p⟩ := Form.exists_posDef U
  choose A _ a using fun i => exists_abs_le p (b i)
  choose C k using fun i => coord_moment g (b.coord i)
  let K (i) : ℝ := Module.finrank ℝ (Form U) ^ 3 * 8 * A i ^ 4
  obtain ⟨m, big⟩ := ((tendsto_pow_atTop four_ne_zero).eventually_ge_atTop (∑ i, (2 + C i) * K i)).exists
  refine ⟨m • q, fun {W f f'} h l => ⟨h.size, fun x => ?_⟩⟩
  have one (j) : f' j x ^ 4 ≤ (∑ i, (1 + b.coord i (f j) ^ 4) * K i) * q x ^ 4 := by
    have e : f' j x = ∑ i, b.coord i (f' j) * b i x := (congrArg (· x) (b.sum_repr (f' j))).symm.trans (Form.sum_apply ..)
    grw [← Even.pow_abs (by decide), e, abs_sum_le_sum_abs, pow_sum_le_card_mul_sum_pow (fun _ _ => abs_nonneg _) 3, mul_sum, sum_mul]
    refine sum_le_sum fun i _ => ?_
    grw [abs_mul, l, a, mul_pow, Even.add_pow_le (by decide), Even.pow_abs (by decide)]
    · simp [K]; linarith
    · exact Even.pow_nonneg (by decide) _
  calc _ ≤ W.sum fun j => (W j).size * ((∑ i, (1 + b.coord i (f j) ^ 4) * K i) * q x ^ 4) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (one j) (W j).size_nonneg) (W.nonneg j)
    _ = (∑ i, (W.size + W.sum fun j => (W j).size * b.coord i (f j) ^ 4) * K i) * q x ^ 4 := by
        simp only [Stage.size, ← Stage.sum_add, ← Stage.sum_sum, ← Stage.sum_mul_const, ← mul_one_add, ← mul_sum, mul_assoc]
    _ ≤ _ := by grw [Form.smul_apply, mul_pow, ← big]; gcongr with i; exacts [h.size, k i h]

end Round

namespace Stages.IsFlat
variable [Unbounded (𝒰 : Filter I)] (h : W.IsFlat 𝒰 B)
include h

theorem exists_rounds_moments : ∃ g, W.Rounds 𝒰 g ∧ ∃ g' : Form U, ∀ q : Form U, q.PosDef → ∀ᶠ n in 𝒰, ∃ E : (W n).Cover, E.Good W.sites q ∧ .ofReal E.size ≤ B ∧
    ∃ centre : E.M → Form U, Round.Fourth (W n) (fun j => g n j - centre (E.index j).1) g' := by
  obtain ⟨q, p⟩ := Form.exists_posDef U
  obtain ⟨g₀, cover⟩ := h.moments
  obtain ⟨g₁, fourth⟩ := Round.exists_fourth g₀
  have smul {q : Form U} (p : q.PosDef) (m : ℕ) : ((m + 1 : ℝ)⁻¹ • q).PosDef := fun x n => mul_pos (by positivity) (p x n)
  let P (q : Form U) (n) (g : (W n).J → Form U) := (∀ x, (W n).sum (fun j => (W n j).size * (g j x - (W n j).form x) ^ 2) ≤ q x ^ 2) ∧
    ∃ (E : (W n).Cover) (centre : E.M → Form U) (T : Finset (Form U)), (∀ j, g j - centre (E.index j).1 ∈ T) ∧ .ofReal E.size ≤ B ∧
      Round.Fourth (W n) (fun j => g j - centre (E.index j).1) g₁ ∧ ∀ N ≤ T.card, E.Good W.sites ((N + 1 : ℝ)⁻¹ • q)
  obtain ⟨g, e⟩ := exists_diagonal_pos (l := 𝒰) (p := fun ε n g => ∀ q' : Form U, (∀ x, ε * q x ≤ q' x) → P q' n g) (fun ε pos => by
    have p : (ε • q).PosDef := fun x n => mul_pos pos (p x n)
    obtain ⟨R, f, le, near⟩ := Round.exists_finite g₀ p
    filter_upwards [cover _ (smul p f.toFinset.card), h.size.eventually_le_const one_lt_two] with n ⟨E, good, b, centre, m⟩ s
    have m : Round.Fourth (W n) (fun j => (W n j).form - centre (E.index j).1) g₀ := ⟨s, m⟩
    refine ⟨fun j => R ((W n j).form - centre (E.index j).1) + centre (E.index j).1, fun q' l => ⟨fun x => ?_, E, centre, f.toFinset, by simp, b,
      fourth m fun j => by rw [add_sub_cancel_right]; exact le _, fun N k => ?_⟩⟩
    · simpa only [Form.sub_apply, Form.add_apply, sub_sub_eq_add_sub] using (near m x).trans (pow_le_pow_left₀ (p.nonneg x) (l x) 2)
    · exact Round.good_mono good (smul p _).nonneg fun x => mul_le_mul (by gcongr) (l x) (p.nonneg x) (by positivity))
    fun _ l h q' k => h q' fun x => (mul_le_mul_of_nonneg_right l (p.nonneg x)).trans (k x)
  have all {q' : Form U} (p' : q'.PosDef) : ∀ᶠ n in 𝒰, P q' n (g n) := by
    obtain ⟨C, pos, l⟩ := Round.exists_abs_le p' q
    exact (e _ (inv_pos.2 pos)).mono fun _ h => h q' fun x => (inv_mul_le_iff₀ pos).2 ((le_abs_self _).trans (l x))
  refine ⟨g, ⟨fun _ p => (all p).mono fun _ => And.left, fun _ p => ?_⟩, g₁, fun _ p => ?_⟩ <;> filter_upwards [all p] with n ⟨_, E, centre, T, t, b, m, k⟩
  exacts [⟨E, by simpa using k 0 (Nat.zero_le _), centre, T, t, (k _ le_rfl).1⟩, ⟨E, by simpa using k 0 (Nat.zero_le _), b, centre, m⟩]

theorem exists_rounds : ∃ g, W.Rounds 𝒰 g := h.exists_rounds_moments.imp fun _ => And.left

end Stages.IsFlat
end GaussianFoundations.Points.Construction.Flat
