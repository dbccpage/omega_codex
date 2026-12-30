import Gln.Reciprocity.FontaineMazur.FineMarks.Reading.TightMarkVector
import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.BarycentreGroups
import Gln.Reciprocity.FontaineMazur.Boxes.Tight.Main

noncomputable section

open Function Real Filter CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Boxes
open scoped BigOperators

namespace FontaineMazurTheory.Fine.HalfLevelBoxReading

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} (T : Member B W)

instance {V : Type} [AddCommGroup V] [Module B.Adic V] [Module.Free B.Adic V] [Module.Finite B.Adic V] :
    (Case.scale T).Moderate fun c => B.Level V c.k := (Case.scale T).bounded_size.moderate_level B V

instance : (Case.scale T).Moderate fun c => T.Reg (2 * c.k) :=
  Scale.Bounded.moderate_level B ((bounded_mul 2).mono (by simp)) T.M

theorem noise_fibrePoint_shift (P : Points) (k : ℕ) : P.noise (B.shift (M := T.M) (2 * k) k) = T.low P k (2 * k) := by
  rw [← P.subgroupPointNoise_ker, ← subgroupPointNoise_shift P (by omega)]
  exact congrArg _ (AddSubgroup.ext fun x => B.shift_eq_zero_iff (M := T.M) (two_mul k).symm)

theorem eventually_size_le (m : ℕ) : ∀ᶠ c in Case.filter T,
    c.q ^ 2 * (4 * c.k : ℝ) ^ m ≤ c.δ ∧ c.q * (4 * c.k : ℝ) ^ m ≤ c.X ∧ (4 * c.k : ℝ) ^ m ≤ c.X ∧
      c.S.level ≤ T.kernel (2 * c.k) := by
  refine Case.eventually_iff.2 fun q _ _ θ pos => ?_
  filter_upwards [FibrePointBoxesNoise.eventually_mul_log_pow_le (q ^ 2 / θ) 4 m, FibrePointBoxesNoise.eventually_mul_log_pow_le q 4 m,
    FibrePointBoxesNoise.eventually_log_pow_le 4 m, FibrePointBoxesNoise.eventually_log_pow_le 2 1]
  rintro _ h₁ h₂ h₃ h₄ c rfl rfl deep
  rw [← mul_div_right_comm, div_le_iff₀' pos] at h₁
  refine ⟨le_trans ?_ (h₁.trans deep), le_trans ?_ h₂, le_trans ?_ h₃, c.sees.kernel _ (by push_cast; linarith [c.k_le])⟩ <;>
    grw [c.k_le]

theorem isSection_box : (Case.places T).IsSection (fun j => j.1.S.atDepth j.2 j.1.δ)
    (fun j => B.shift (M := T.M) (2 * j.1.k) j.1.k)
    fun j => T.reader.box j.1.S j.1.k (2 * j.1.k) 1 j.1.X 1 ∔ j.1.S.neg _ := by
  have le (c : Case T) : c.k ≤ 2 * c.k := by omega
  have upper := isUpper_box (Case.scale T) (fun c => c) (fun _ => le_rfl) Case.k _ (fun _ => 1) le
  simp only [map_one, Points.relabel_one] at upper
  have tight : (Case.scale T).IsTightFor (fun c => B.shift (M := T.M) (2 * c.k) c.k)
      fun c => T.reader.box c.S c.k (2 * c.k) 1 c.X 1 ∔ c.S.neg _ := by
    obtain ⟨C, h⟩ := T.isBalanced.box_tight T.isIntegral
    refine ⟨fun c => B.shift_surjective (le c), upper.self,
      Case.small_of_eventually (small_rpow C (a := 3 / 4) (by norm_num)) ?_⟩
    filter_upwards [eventually_size_le T C] with c ⟨_, _, large, level⟩
    rw [coneAdd_comm, ← c.S.coneAdd_neg_assoc, coneAdd_comm (c.S.info _), c.S.coneAdd_neg_assoc, ← Points.noise, noise_fibrePoint_shift]
    exact (h c.S level c.k_pos (le c) one_pos (le_trans (le_of_eq (by push_cast; ring_nf)) large) 1).1
  obtain ⟨C, h⟩ := T.isIntegral.low_pair_le
  refine tight.isSection (β := fun c (v : c.S.Place c.q) => c.S.atDepth v c.δ)
    (Case.small_of_eventually (small_rpow C (a := 3 / 4) (by norm_num)) ?_)
  filter_upwards [eventually_size_le T C] with c ⟨deep, large, _, level⟩
  have size : ((2 * c.k : ℕ) : ℝ) + 2 ≤ 4 * c.k := by push_cast; linarith [c.one_le_k]
  have key := h c.S level c.k_pos (le c) c.prime c.good (X := c.X) (δ := c.δ) one_pos (by grw [size, large])
    (by grw [size, one_mul, deep]) fun _ => 1
  simp only [noise_fibrePoint_shift, Points.Pairing.pair_coneAdd_neg, Finset.expect_sub_distrib, Fintype.expect_const,
    T.mass_low _ (le c), T.isBalanced.total_eq] at key ⊢
  linarith

theorem relabel_spec {I : Type*} {S : Scale I} {P : I → Points} {β : ∀ i, (P i).Pairing} (E : Elements S β) {A : I → Type}
    [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)] {Z : ∀ i, (P i).Point (A i)} (h : S.IsCrudeSubgroup₂ Z) (e : ∀ i, A i ≃ A i)
    (f : ∀ i, A i →+ A i) (inv : ∀ i a, (e i).symm a = f i a) : (S.IsCrudeSubgroup₂ fun i => (P i).relabel (e i) (Z i)) ∧
      ∀ x, x ∈ (E.group fun i => (P i).relabel (e i) (Z i)) ↔ E.map f x ∈ E.group Z := by
  let ε (i) : A i ≃+ A i := (AddEquiv.mk' (e i).symm (by simp [inv])).symm
  refine ⟨h.relabel ε, fun x => ⟨fun mem => (h.self.relabel_left e).map_mem f mem inv, fun mem => ?_⟩⟩
  have := (h.self.relabel_right e fun i => (ε i).map_add).map_mem (fun i => (ε i : A i →+ A i)) mem
  rwa [E.map_map_eq_self fun i a => by rw [← inv]; exact (e i).apply_symm_apply a] at this

end FontaineMazurTheory.Fine.HalfLevelBoxReading
