import Gln.Reciprocity.FontaineMazur.Traces.Torus.GenericMultipliers

noncomputable section

open Real Filter Topology NumberField

namespace FontaineMazurTheory.Traces.Growth

variable {E : Type} [Field E] {x y : 𝓞 E} {h h' t : ℝ}

def HouseLE (x : 𝓞 E) (h : ℝ) : Prop := ∀ σ : E →+* ℂ, ‖σ x‖ ≤ exp h

theorem houseLE_zero : HouseLE (0 : 𝓞 E) h := fun _ => by simpa using exp_nonneg h

theorem houseLE_one (nonneg : 0 ≤ h) : HouseLE (1 : 𝓞 E) h := fun _ => by simpa

theorem HouseLE.mono (hx : HouseLE x h) (le : h ≤ h') : HouseLE x h' := fun σ =>
  (hx σ).trans (exp_le_exp.2 le)

theorem HouseLE.mul (hx : HouseLE x h) (hy : HouseLE y h') : HouseLE (x * y) (h + h') := fun σ => by
  simpa [exp_add] using mul_le_mul (hx σ) (hy σ) (norm_nonneg _) (exp_nonneg _)

theorem HouseLE.neg (hx : HouseLE x h) : HouseLE (-x) h := fun σ => by simpa using hx σ

theorem HouseLE.add (hx : HouseLE x h) (hy : HouseLE y h) : HouseLE (x + y) (h + 1) := fun σ => by
  have : exp h + exp h ≤ exp (h + 1) := by rw [exp_add]; nlinarith [add_one_le_exp 1, exp_pos h]
  simpa using (norm_add_le_of_le (hx σ) (hy σ)).trans this

theorem HouseLE.sub (hx : HouseLE x h) (hy : HouseLE y h) : HouseLE (x - y) (h + 1) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

variable [NumberField E]

variable (E) in
def degree : ℝ := Module.finrank ℚ E

variable (E) in
theorem one_le_degree : 1 ≤ degree E := Nat.one_le_cast.2 Module.finrank_pos

variable (E) in
theorem degree_pos : 0 < degree E := one_pos.trans_le (one_le_degree E)

theorem houseLE_iff : HouseLE x h ↔ house (x : E) ≤ exp h :=
  (canonicalEmbedding.norm_le_iff _ _).symm

theorem HouseLE.exists_dvd (hx : HouseLE x h) (ne : x ≠ 0) :
    ∃ d : ℕ, 0 < d ∧ x ∣ d ∧ ∀ σ : E →+* ℂ, d ≤ ‖σ x‖ * exp ((degree E - 1) * h) := by
  refine ⟨Ideal.absNorm (.span {x}), Nat.pos_of_ne_zero (by simpa using ne),
    Ideal.mem_span_singleton.1 (Ideal.absNorm_mem _), fun σ => ?_⟩
  refine le_trans ?_ ((norm_norm_le_norm_mul_house_pow (x : E) σ).trans ?_)
  · rw [← Algebra.coe_norm_int]
    simp [Int.norm_eq_abs]
  · have := house_nonneg (x : E)
    grw [houseLE_iff.1 hx, ← exp_nat_mul, Nat.cast_pred Module.finrank_pos, degree]

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : 𝓞 E →+* ℤ_[ℓ]}

theorem norm_mul_le_right (a b : ℤ_[ℓ]) : ‖a * b‖ ≤ ‖b‖ :=
  (norm_mul a b).trans_le (mul_le_of_le_one_left (norm_nonneg _) a.2)

theorem HouseLE.exp_le (hx : HouseLE x h) (ne : x ≠ 0) (small : ‖ι x‖ ≤ exp (-(degree E * t)))
    (σ : E →+* ℂ) : exp (h - degree E * (h - t)) ≤ ‖σ x‖ := by
  obtain ⟨d, pos, ⟨y, hy⟩, le⟩ := hx.exists_dvd ne
  have : (d : ℝ)⁻¹ ≤ (exp (degree E * t))⁻¹ := by
    grw [Torus.inv_le_norm_natCast (ℓ := ℓ), ← map_natCast ι, hy, mul_comm x, map_mul,
      norm_mul_le_right, small, exp_neg]
  replace this := ((inv_le_inv₀ (mod_cast pos) (exp_pos _)).1 this).trans (le σ)
  rw [← div_le_iff₀ (exp_pos _), ← exp_sub] at this
  exact le_trans (le_of_eq (by ring_nf)) this

theorem HouseLE.eq_zero (hx : HouseLE x h) (small : ‖ι x‖ ≤ exp (-(degree E * t))) (lt : h < t) :
    x = 0 := by
  by_contra ne
  obtain ⟨σ⟩ : Nonempty (E →+* ℂ) := inferInstance
  nlinarith [exp_le_exp.1 ((hx.exp_le ne small σ).trans (hx σ)), degree_pos E]

theorem HouseLE.norm_le_of_mul (hx : HouseLE x h) (ne : x ≠ 0) (small : ‖ι x‖ ≤ exp (-(degree E * t)))
    (hy : HouseLE y h') {a : E} (eq : a * x = y) (σ : E →+* ℂ) :
    ‖σ a‖ ≤ exp (h' - (h - degree E * (h - t))) := by
  grw [exp_sub, le_div_iff₀ (exp_pos _), hx.exp_le ne small σ, ← norm_mul, ← map_mul, eq, hy σ]

variable (ι) in
include ι in
theorem HouseLE.norm_div_le (hx : HouseLE x h) (ne : x ≠ 0) (hy : HouseLE y h') {a : E}
    (eq : a * x = y) (σ : E →+* ℂ) : ‖σ a‖ ≤ exp (h' + degree E * h) := by
  have small : ‖ι x‖ ≤ exp (-(degree E * 0)) := by simpa using PadicInt.norm_le_one _
  have : 0 ≤ h := not_lt.1 fun lt => ne (hx.eq_zero small lt)
  exact (hx.norm_le_of_mul ne small hy eq σ).trans (exp_le_exp.2 (by linarith))

theorem cross_eq {b : ℤ_[ℓ]} {z z' w w' : 𝓞 E} (hz : ‖b * ι z - ι z'‖ ≤ exp (-(degree E * t)))
    (hw : ‖b * ι w - ι w'‖ ≤ exp (-(degree E * t))) (h₁ : HouseLE (z' * w) h) (h₂ : HouseLE (z * w') h)
    (lt : h + 1 < t) : z' * w = z * w' := by
  refine sub_eq_zero.1 ((h₁.sub h₂).eq_zero (ι := ι) ?_ lt)
  rw [show ι (z' * w - z * w') = ι z * (b * ι w - ι w') + -ι w * (b * ι z - ι z') by simp; ring]
  exact (PadicInt.nonarchimedean ..).trans
    (max_le ((norm_mul_le_right ..).trans hw) ((norm_mul_le_right ..).trans hz))

variable (ι) in
def NearFraction (b : ℤ_[ℓ]) (L u D : ℝ) : Prop :=
  ∃ z z' : 𝓞 E, z ≠ 0 ∧ ‖b * ι z - ι z'‖ ≤ exp (-(degree E * (10 * L))) ∧ HouseLE z u ∧ HouseLE z' D

variable {b : ℤ_[ℓ]} {L u u' D D' : ℝ}

theorem NearFraction.mono (h : NearFraction ι b L u D) (hu : u ≤ u') (hD : D ≤ D') :
    NearFraction ι b L u' D' := by
  obtain ⟨z, z', ne, near, hz, hz'⟩ := h
  exact ⟨z, z', ne, near, hz.mono hu, hz'.mono hD⟩

theorem NearFraction.houseLE (h : NearFraction ι (ι x) L u D) (hx : HouseLE x (3 * L)) (hL : 1 ≤ L)
    (hu : u ≤ 3 * L) (hD : D ≤ 6 * L) : HouseLE x (D + degree E * u) := by
  obtain ⟨z, z', ne, near, hz, hz'⟩ := h
  have := sub_eq_zero.1 (((hx.mul (hz.mono hu)).sub (hz'.mono (by linarith))).eq_zero (ι := ι)
    (t := 10 * L) (by simpa using near) (by linarith))
  exact hz.norm_div_le ι ne hz' (by simp [← this])

theorem NearFraction.exists_eq (h : NearFraction ι b L u D) (hL : 2 ≤ L) (hu : u ≤ 3 * L)
    (hD : D ≤ 3 * L) (all : ∀ L' ≥ L, NearFraction ι b L' (3 * L') (3 * L')) :
    ∃ z z' : 𝓞 E, z ≠ 0 ∧ b * ι z = ι z' ∧ HouseLE z u ∧ HouseLE z' D := by
  obtain ⟨z, z', ne, near, hz, hz'⟩ := h
  have pos := degree_pos E
  choose w w' w_ne w_near hw hw' using fun i : ℕ => all (L + i) (by simp)
  have same (i) : z' * w i = z * w' i := by
    induction i with
    | zero =>
      exact cross_eq near (by simpa using w_near 0) ((hz'.mono hD).mul (hw 0))
        ((hz.mono hu).mul (hw' 0)) (by push_cast; linarith)
    | succ i ih =>
      have := cross_eq (w_near i) ((w_near (i + 1)).trans (by gcongr; simp)) ((hw' i).mul (hw _))
        ((hw i).mul (hw' _)) (by push_cast; linarith [i.cast_nonneg (α := ℝ)])
      exact mul_left_cancel₀ (w_ne i) (by linear_combination w (i + 1) * ih + z * this)
  refine ⟨z, z', ne, sub_eq_zero.1 (norm_le_zero_iff.1 ?_), hz, hz'⟩
  refine ge_of_tendsto' (tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop) fun i => ?_
  have nonneg := i.cast_nonneg (α := ℝ)
  have low : exp (-(degree E * (4 * (L + i)))) ≤ ‖ι (w i)‖ :=
    le_of_not_ge fun le => w_ne i ((hw i).eq_zero le (by linarith))
  have eq : (b * ι z - ι z') * ι (w i) = ι z * (b * ι (w i) - ι (w' i)) := by
    have := congrArg ι (same i)
    rw [map_mul, map_mul] at this
    linear_combination -this
  have := (norm_mul_le_right (ι z) _).trans (w_near i)
  grw [← eq, norm_mul, ← low, ← le_div_iff₀ (exp_pos _), ← exp_sub] at this
  exact this.trans (exp_le_exp.2 (by nlinarith [one_le_degree E]))

end FontaineMazurTheory.Traces.Growth
