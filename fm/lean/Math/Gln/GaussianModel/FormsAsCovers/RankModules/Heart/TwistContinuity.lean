import Gln.GaussianModel.FormsAsCovers.RankModules.Heart.Koszul
import Gln.GaussianModel.FormsAsCovers.ShearedStability.KoszulTwist
import Gln.GaussianModel.Ramanujan.Stability.Rigidity

noncomputable section
namespace FormsAsCovers.Labels
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing FormsAsCovers.Shear

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D]

theorem abs_step_le {N : ℕ} (p : 0 < N) (d : ℕ) {u : ℕ → ℝ} {m : ℝ} (z : (fwdDiff 1)^[d] u = 0) (b : ∀ k ≤ d * N, |u k| ≤ m) :
    |N * (u 1 - u 0)| ≤ 2 * (2 ^ d - 1) * m := by
  induction d generalizing u m with
  | zero => simp [show u = 0 from z]
  | succ d ih =>
    let A (u : ℕ → ℝ) (k : ℕ) : ℝ := u k - (∑ i ∈ .range N, u (k + i)) / N
    have c : Function.Commute (fwdDiff 1) A := fun u => by
      ext k; simp only [A, fwdDiff, Finset.sum_sub_distrib, add_right_comm k 1]; ring
    rw [Function.iterate_succ_apply'] at z
    have const k : (fwdDiff 1)^[d] u k = (fwdDiff 1)^[d] u 0 := by
      induction k with
      | zero => rfl
      | succ k h => exact (sub_eq_zero.1 (congrFun z k)).trans h
    have h := ih (u := A u) (m := m + m) (by rw [c.iterate_left d u]; ext k; simp only [A]; rw [funext const]; simp [p.ne']) fun k l => by
      refine (abs_sub _ _).trans (add_le_add (b k (by nlinarith)) ?_)
      grw [abs_div, Finset.abs_sum_le_sum_abs, Finset.sum_le_sum fun i h => b (k + i) (by nlinarith [Finset.mem_range.1 h])]
      simp [p.ne']
    have e : N * (A u 1 - A u 0) = N * (u 1 - u 0) - (u N - u 0) := by
      rw [← Finset.sum_range_sub u N]; simp only [A, Finset.sum_sub_distrib, zero_add, add_comm 1]; field_simp; ring
    have x := b N (by nlinarith); have y := b 0 (by simp)
    rw [e] at h; rw [abs_le] at *; rw [pow_succ]; constructor <;> linarith [h.1, h.2, x.1, x.2, y.1, y.2]

namespace Perfect
set_option linter.unusedSectionVars false
variable {r : ℕ} (P : Perfect D r) {σ : Stability D} {η K : ℝ}

theorem vanishesAfterFibres_twist (p : 0 ≤ η) (E : D) (c : ℝ) : VanishesAfterFibres (P.T η) (r + 1) ((P.T c).obj E) := by
  obtain ⟨s, Z, -, zero, cone⟩ := P.sections p
  obtain ⟨F, e, z⟩ : ∃ F : Finset (Fin (r + 1)), F.card = r + 1 ∧ ∀ i ∉ F, Z i E := ⟨.univ, by simp⟩
  suffices VanishesAfterFibres (P.T η) F.card ((P.T c).obj E) from e ▸ this
  clear e
  induction F using Finset.induction generalizing E c with
  | empty => exact (P.T c).map_isZero (zero E (by simpa using z))
  | insert i F n ih =>
    obtain ⟨N, p, t⟩ : ∃ (N : D) (p : E ⟶ N), IsTri ((s i).app E) ((P.T η).map p) := by
      obtain ⟨C, c, t⟩ := IsTri.cone ((s i).app E)
      exact ⟨_, (P.T η).preimage (c ≫ ((P.T η).objObjPreimageIso C).inv), by simpa using t.comp_iso _⟩
    have := cone i E N (.inl ⟨p, t⟩)
    rw [Finset.card_insert_of_notMem n]
    exact ⟨_, (t.isExt.map (P.T c)).of_iso (P.add E (zero_add c)) (P.add E rfl ≪≫ (P.add E (add_comm ..)).symm) (P.add N rfl), ih N _ (by grind)⟩

theorem abs_twist_sub_le {ζ : D → ℝ} (test : IsTest σ ζ 1) (mass : ∀ a ∈ Icc 0 1, ∀ E, σ.mass ((P.T a).obj E) ≤ K * σ.mass E) {N : ℕ} (p : 0 < N)
    (E : D) : |ζ E - ζ ((P.T (((r + 1) * N : ℕ) : ℝ)⁻¹).obj E)| ≤ 2 * (2 ^ (r + 1) - 1) * K / N * σ.mass E := by
  set η : ℝ := (((r + 1) * N : ℕ) : ℝ)⁻¹
  have iso (k : ℕ) : (P.T η).obj^[k] ((P.T 0).obj E) ≅ (P.T (k * η)).obj E := by
    induction k with
    | zero => exact eqToIso (by simp)
    | succ k e => rw [Function.iterate_succ_apply']; exact (P.T η).mapIso e ≪≫ P.add E (by push_cast; ring)
  have z := (P.vanishesAfterFibres_twist (η := η) (by positivity) E 0).fwdDiff_eq test.additive
  simp only [test.additive.iso (iso _)] at z
  have h := abs_step_le p _ z (m := K * σ.mass E) fun k l => (test.bound _).trans <| (one_mul _).trans_le <|
    mass _ ⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.2 l) (by positivity)⟩ E
  rw [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, show ζ ((P.T 0).obj E) = ζ E from test.additive.iso (P.unit.app E), abs_mul, Nat.abs_cast,
    abs_sub_comm, ← le_div_iff₀' (by positivity)] at h
  exact h.trans_eq (by ring)

end Perfect

theorem exists_steps.{v, u} (r : ℕ) (K : ℝ) {w : ℝ} (p : 0 < w) : ∃ N : ℕ, 0 < N ∧ ∀ {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D] {σ : Stability D} (P : Perfect D r), P.Positive σ →
    σ.Raises σ.toSlicing (P.T (-1)).obj 1 → (∀ a ∈ Icc 0 1, ∀ E, σ.mass ((P.T a).obj E) ≤ K * σ.mass E) →
      σ.Raises σ.toSlicing (P.T (-(N : ℝ)⁻¹)).obj w := by
  have := two_le_pi; have := min_le_left w 1; have := min_le_right w 1
  have p := lt_min p one_pos
  have q : 0 < sin (min w 1) * cos (1 / 2) / 2 :=
    half_pos (mul_pos (sin_pos_of_pos_of_lt_pi p (by linarith)) (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩))
  obtain ⟨N, n, l⟩ := ((Filter.eventually_gt_atTop 0).and
    ((tendsto_const_div_atTop_nhds_zero_nat (2 * (2 ^ (r + 1) - 1) * K : ℝ)).eventually (gt_mem_nhds q))).exists
  refine ⟨(r + 1) * N, by positivity, fun {D} _ _ _ _ _ _ _ σ P pos mild mass θ E b => ?_⟩
  have re := P.abs_twist_sub_le (isTest_proj σ 0) mass n
  have im := P.abs_twist_sub_le (isTest_proj σ (π / 2)) mass n
  obtain ⟨x, y⟩ : (((r + 1) * N : ℕ) : ℝ)⁻¹ ∈ Icc 0 1 := ⟨by positivity, Nat.cast_inv_le_one _⟩
  generalize (((r + 1) * N : ℕ) : ℝ)⁻¹ = η at *
  generalize 2 * (2 ^ (r + 1) - 1) * K / N = δ at *
  have t : σ.Turns (σ.comap (P.T η)).toSlicing id (min w 1) := Stability.turns_of_close (β := 1) (δ := 2 * δ)
    ⟨fun _ _ k => (pos x k).mono, fun _ _ k => pos.above (Perfect.lowers_of_raises mild (neg_add_cancel 1) k) y⟩
    (fun E => by
      have re := re E; have im := im E
      simp only [Stability.proj, cos_zero, sin_zero, cos_pi_div_two, sin_pi_div_two, one_mul, zero_mul, add_zero, zero_add] at re im
      exact (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add re im).trans_eq (by ring))) p (by linarith) (by linarith)
  exact (t.symm.below (θ := θ) (E := (P.T (-η)).obj E) (b.of_iso (P.add E (neg_add_cancel η) ≪≫ P.unit.app E).symm)).mono

end FormsAsCovers.Labels
