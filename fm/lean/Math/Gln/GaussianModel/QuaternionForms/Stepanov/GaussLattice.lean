import Gln.GaussianModel.QuaternionForms.ValuedField.Main

noncomputable section
namespace QuaternionForms.Stepanov
open GaussianFoundations.Laurent Set Filter Topology

variable {F E : Type} [VField F] [VField E]

structure Gauss (q : ℝ → 𝒪 F) (w r δ : ℝ) (l : 𝒪 F) : Prop where
  within : Within 0 (w * r + δ) (l : F)
  left : q w * l = q w
  right : l * q w = q w
  len : len (l : F) ≤ .ofReal (r * w ^ 2 / 2 + δ)
  le_v {E : Type} [VField E] {y : 𝒪 F →ᵣ 𝒪 E} {t s : ℝ} {a : E} : y.depth = .ofReal t → 0 ≤ t →
    (∀ k ∈ Icc 0 w, (s - t * ((w - k) * r) : ℝ) ≤ v (a * y (q k))) → s ≤ v (a * y l)

theorem exists_gauss {q : ℝ → 𝒪 F} {w r δ : ℝ} (pw : 0 < w) (pr : 0 ≤ r) (pδ : 0 < δ) (rank : ∀ k ∈ Icc 0 w, ‖1 - (q k : F)‖ = k)
    (nest : ∀ j k, 0 ≤ j → j ≤ k → k ≤ w → q j * q k = q k) : ∃ l, Gauss q w r δ l := by
  obtain ⟨n, ⟨a, b⟩, pn⟩ := (((tendsto_const_div_atTop_nhds_zero_nat w).eventually
    ((ContinuousAt.eventually_lt (f := fun η => w * (r + η)) (g := fun _ => w * r + δ) (by fun_prop) (by fun_prop) (by simpa)).and
    (ContinuousAt.eventually_lt (f := fun η => w * (w + η) * (r + η) / 2) (g := fun _ => r * w ^ 2 / 2 + δ) (by fun_prop) (by fun_prop)
      (by simp; linarith)))).and (eventually_gt_atTop 0)).exists
  have pη : 0 < w / n := by positivity
  have e : n * (w / n) = w := by field_simp
  generalize w / n = η at a b pη e
  obtain ⟨τ, i, p⟩ := exists_within_apart F (show η * r < η * (r + η) by nlinarith) fun k : ℕ => q (k * η)
  lift τ to 𝒪 F using le_v_of_le i.le (r := 0) (by positivity)
  have p (k : ℕ) : q (k * η) ⫫ τ := (𝒪.coe_apart_iff.1 p).symm.apply k
  have (k : ℕ) (u : k * η ≤ w) : ∃ l : 𝒪 F, Commute l τ ∧ Within 0 (k * η * (r + η)) (l : F) ∧ l * q w = q w ∧
      len (l : F) ≤ .ofReal (k * η * (k * η + η) * (r + η) / 2) ∧ ∀ {E : Type} [VField E] {y : 𝒪 F →ᵣ 𝒪 E} {t s : ℝ} {a : E}, y.depth = .ofReal t → 0 ≤ t →
        (∀ k ∈ Icc 0 w, (s - t * ((w - k) * r) : ℝ) ≤ v (a * y (q k))) → (s - t * ((w - k * η) * r) : ℝ) ≤ v (a * y l) := by
    induction k with
    | zero =>
      have : q 0 = 1 := 𝒪.ext (sub_eq_zero.1 (norm_eq_zero.1 (rank 0 ⟨le_rfl, pw.le⟩))).symm
      exact ⟨1, by simp, by simpa using within_one, by simp, by simp, fun _ _ h => by simpa [this] using h 0 ⟨le_rfl, pw.le⟩⟩
    | succ k ih =>
      obtain ⟨l, c, j, f, g, h⟩ := ih (le_trans (by gcongr; simp) u)
      have m : (k + 1 : ℕ) * η ∈ Icc 0 w := ⟨by positivity, u⟩
      have p := p (k + 1)
      have x := nest _ _ m.1 u le_rfl
      have o := nest _ _ m.1 le_rfl u
      have z := rank _ m
      set Q := q ((k + 1 : ℕ) * η)
      have o : (1 - (Q : F)) * (1 - Q) = 1 - Q := IsIdempotentElem.one_sub (congrArg 𝒪.val o)
      have d := NRing.commute p
      refine ⟨((1 - Q) * τ + Q) * l, ((((Commute.one_left _).sub_left d).mul_left rfl).add_left d).mul_left c, ?_, ?_, ?_, fun {E _ y t s a} e pt b => ?_⟩
      · have := (within_mix o (1 - Q).2 (by apart) (by apart) (i.mono (r := 0) (by positivity) le_rfl) (within_one.mono le_rfl (by positivity))).mul j
        convert this using 1 <;> simp; ring
      · rw [mul_assoc, f, ((Commute.one_left _).sub_left d).eq]; simp [add_mul, mul_assoc, sub_mul, x]
      · have := len_mix (E := F) (a := τ) (b := 1) o (1 - Q).2 (by apart) (by apart)
        simp only [sub_sub_cancel, mul_one, len_one, mul_zero, add_zero, z] at this
        rw [𝒪.coe_mul, len_mul (𝒪.v_nonneg _) l.v_nonneg]
        grw [show len (((1 - Q) * τ + Q : 𝒪 F) : F) = _ from this, i.len_le, g]
        rw [← ENNReal.ofReal_mul m.1, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by push_cast; linarith)
      · rw [show ((1 - Q) * τ + Q) * l = l * τ + Q * ((1 - τ) * l) by rw [c.eq]; noncomm_ring, map_add, map_mul, map_mul y Q]
        simp only [𝒪.coe_add, 𝒪.coe_mul, mul_add, ← mul_assoc a]
        exact le_v_add (le_v_mul_of_le (h e pt b) (y.le_v_depth e.ge pt i.le) (by push_cast; linarith)) ((b _ m).trans (v_le_mul_right (𝒪.v_nonneg _) _))
  obtain ⟨l, -, j, f, g, h⟩ := this n e.le
  rw [e] at j g h
  have o := nest w w pw.le le_rfl le_rfl
  have o' (x) : q w * (q w * x) = q w * x := by rw [← mul_assoc, o]
  have f' (x) : l * (q w * x) = q w * x := by rw [← mul_assoc, f]
  have u : IsUnit (1 + q w * (1 - l)) := .of_mul_eq_one (1 - q w * (1 - l)) (by simp [mul_sub, add_mul, sub_mul, mul_assoc, o, f, o', f'])
  refine ⟨l * (1 + q w * (1 - l)), (j.mul (𝒪.isUnit_iff_within.1 u)).mono (by simp) (by linarith), by simp [mul_add, mul_sub, f, f', o, o'],
    by simp [mul_assoc, add_mul, sub_mul, f], ?_, fun {E _ y t s a} e pt b => ?_⟩
  · rw [𝒪.coe_mul, len_mul l.v_nonneg (𝒪.v_nonneg _), 𝒪.len_eq_zero.2 u, add_zero]; exact g.trans (ENNReal.ofReal_le_ofReal b.le)
  · rw [mul_add, mul_one, f', map_add, map_mul, 𝒪.coe_add, 𝒪.coe_mul, mul_add, ← mul_assoc]
    exact le_v_add (by simpa using h e pt b) (le_trans (by simpa using b w ⟨pw.le, le_rfl⟩) (v_le_mul_right (𝒪.v_nonneg _) _))

end QuaternionForms.Stepanov
