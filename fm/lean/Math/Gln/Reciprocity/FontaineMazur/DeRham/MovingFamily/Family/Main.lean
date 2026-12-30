import Gln.Reciprocity.FontaineMazur.DeRham.DivisionFields.Main
import Gln.Reciprocity.FontaineMazur.DeRham.MovingFamily.Family.TruncatedNoises
import Gln.Reciprocity.FontaineMazur.DeRham.MovingFamily.Family.Level
import Gln.Reciprocity.FontaineMazur.CurvesAndFibres
import Gln.Reciprocity.FontaineMazur.JetTransfer.Ground

noncomputable section

open Function Real Filter PadicInt FontaineMazurTheory.Traces FontaineMazurTheory.Traces.Galois FontaineMazurTheory.Registers
open scoped Matrix

namespace FontaineMazurTheory.DeRham.Moving

open Integral

section Entries

variable {R : Rep} {ι : Type} [Fintype ι] [DecidableEq ι] {τ : R.Γ →* Matrix ι ι ℤ_[R.ℓ]}

theorem isEntry_self (R : Rep) (i j) : IsEntry R (R.ρ · i j) :=
  ⟨0, .single j i 1, fun g => by simp [Matrix.trace_single_mul]⟩

variable (entry : ∀ i j, IsEntry R (τ · i j))
include entry

theorem eventually_level_le : ∀ᶠ b in atTop, ∀ n, R.level (n + b) ≤ (matrixMod τ n).ker := by
  choose k A eq using entry
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => eventually_ge_atTop (k i j)] with b le n g hg
  obtain ⟨X, hX⟩ := (mem_ker_matrixMod _ _).1 hg
  refine (mem_ker_matrixMod _ _).2 ⟨.of fun i j => R.ℓ ^ (b - k i j) * (A i j * X).trace, Matrix.ext fun i j => ?_⟩
  refine mul_left_cancel₀ (pow_ne_zero (k i j) (Nat.cast_ne_zero.2 R.prime.out.ne_zero)) ?_
  rw [← τ.map_one, Matrix.sub_apply, mul_sub, eq, eq, ← Matrix.trace_sub, ← Matrix.mul_sub, map_one, hX, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.smul_apply]
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (le i j)
  simp only [nsmul_eq_mul, Matrix.of_apply, Nat.add_sub_cancel_left, Nat.cast_pow]
  ring

theorem continuous_of_isEntry [TopologicalSpace R.Γ] (h : Continuous R.ρ) : Continuous τ := by
  refine continuous_matrix fun i j => ?_
  obtain ⟨k, A, eq⟩ := entry i j
  refine ((continuous_const_mul ((R.ℓ : ℤ_[R.ℓ]) ^ k)).isClosedEmbedding (mul_right_injective₀
    (pow_ne_zero k (Nat.cast_ne_zero.2 R.prime.out.ne_zero)))).continuous_iff.2 ?_
  simp only [comp_def, eq]
  exact (continuous_const.mul h).matrix_trace

end Entries

section Matrices

variable {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι] {ℓ : ℕ} [Fact ℓ.Prime]

def columns (τ : Γ →* Matrix ι ι ℤ_[ℓ]) : Γ →* Matrix (ι × ι) (ι × ι) ℤ_[ℓ] :=
  (Matrix.blockDiagonalRingHom ι ι ℤ_[ℓ]).toMonoidHom.comp (.pi fun _ => τ)

theorem columns_apply (τ : Γ →* Matrix ι ι ℤ_[ℓ]) (g i j) : columns τ g i j = if i.2 = j.2 then τ g i.1 j.1 else 0 := rfl

variable (ι ℓ) in
def toMatrix (n : ℕ) : (ι × ι → ℤ_[ℓ]) →+ Matrix ι ι (ZMod (ℓ ^ n)) × Unit :=
  .mk' (fun v => (.of fun i j => toZModPow n (v (i, j)), ())) fun _ _ => by ext; simp

def timesRight {A : Type} [Ring A] (u : Aˣ) : A × Unit ≃+ A × Unit :=
  (AddEquiv.mk' u.mulRight fun _ _ => add_mul ..).prodCongr (.refl _)

end Matrices

theorem eventually_level_le_exp (A B : ℝ) : ∀ᶠ x : ℝ in atTop, A * ⌈exp (3 * x)⌉₊ + B ≤ exp (5 * x) := by
  filter_upwards [eventually_ge_atTop (|A| + |B|)] with x le
  have hx : 0 ≤ x := le_trans (by positivity) le
  have one : 1 ≤ exp (3 * x) := one_le_exp (by positivity)
  grw [le_abs_self A, le_abs_self B, Nat.ceil_lt_add_one (exp_pos _).le, show 5 * x = 2 * x + 3 * x by ring, exp_add,
    ← add_one_le_exp (2 * x)]
  nlinarith [abs_nonneg A, abs_nonneg B]

theorem eventually_moves : ∀ᶠ C : ℕ in atTop, ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω]
    {ℓ r w first : ℕ} [Fact ℓ.Prime] {ρ : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) ℤ_[ℓ]} (h : UPlus) (hρ : Continuous ρ)
    (unramified : UnramifiedFrom first ρ.ker) (rank : ¬ℓ ∣ r), 0 < w → Kummer.WeightsIn w ρ →
    Moves (largeRep C h hρ unramified rank) w := by
  obtain ⟨C₀, fibres⟩ := exists_hasFibres_of_galois
  obtain ⟨C₁, ofMarks⟩ := exists_hasFibres C₀
  obtain ⟨c, hc, moving⟩ := exists_moving
  filter_upwards [eventually_ge_atTop C₁] with C hC
  intro Ω _ _ _ _ ℓ r w first _ ρ h hρ unramified rank hw weights ι _ _ _ τ entry m _
  refine ⟨c, hc, fun a ha ε hε => ?_⟩
  have entry' (i j) : IsEntry (largeRep C h hρ unramified rank) (columns τ · i j) := by
    simp only [columns_apply]
    split_ifs
    exacts [entry _ _, ⟨0, 0, by simp⟩]
  obtain ⟨k, settings⟩ := exists_setting (first := first + h.choose + ℓ + 1) hρ (unramified.mono (by omega) le_rfl)
    (by omega) (continuous_of_isEntry entry' hρ) hw (weights.of_entries entry') (Fin m)
  obtain ⟨b, le₁, le₂⟩ := ((eventually_level_le (isEntry_self (largeRep C h hρ unramified rank))).and
    (eventually_level_le entry)).exists
  obtain ⟨C', five, moving⟩ := moving ℓ (Fin m) k.k_pos k.tate k.compares k.discr a ha ε hε
  refine ⟨C', ?_⟩
  filter_upwards [moving, eventually_ge_atTop 1, tendsto_exp_atTop.eventually_ge_atTop ((first + h.choose + ℓ + 1 : ℕ) : ℝ),
    eventually_level_le_exp k.discr (k.discr * (b + 1)), eventually_level_le_exp 1 (b + k.a),
    eventually_level_le_exp (Nat.card ι ^ 2 * log ℓ) 0] with x moving one large h₁ h₂ h₃ n hn ξ
  rw [← hn] at h₁ h₂ h₃
  obtain ⟨s⟩ := settings (n + b)
  obtain ⟨u, hu⟩ : ∃ u : Gal(s.F/ℚ) →* (Matrix ι ι (ZMod (ℓ ^ n)))ˣ, ∀ g, (u (restrict Ω s.F g)).val = matrixMod τ n g :=
    ⟨(restrict Ω s.F).liftOfSurjective (restrict_surjective Ω s.F) ⟨(matrixMod τ n).toHomUnits, by
      rw [MonoidHom.ker_toHomUnits]; exact s.ker_le.trans (le₂ n)⟩, fun g => by simp⟩
  obtain ⟨act, hact⟩ : ∃ act : Gal(s.F/ℚ) →* Equiv.Perm (Matrix ι ι (ZMod (ℓ ^ n)) × Unit),
    ∀ g ω, act g ω = ((u g).val * ω.1, ω.2) :=
      ⟨(MulAction.toPermHom (Matrix ι ι (ZMod (ℓ ^ n)))ˣ _).comp u, fun _ _ => rfl⟩
  have right (v : (Matrix ι ι (ZMod (ℓ ^ n)))ˣ) (ω) : timesRight v ω = (ω.1 * v.val, ω.2) := rfl
  have compares := s.compares act (toMatrix ι ℓ n)
    (fun v => ⟨fun i => (v.1 i.1 i.2).val, by
      ext; simp only [toMatrix, AddMonoidHom.mk'_apply, Matrix.of_apply, map_natCast, ZMod.natCast_zmod_val]⟩)
    (fun v => by rw [pow_add, mul_smul]; exact ZModModule.char_nsmul_eq_zero (ℓ ^ n) _)
    (fun g v => by
      ext
      simp [hact, hu, toMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct, columns_apply, Fintype.sum_prod_type])
  obtain ⟨S, isCurve, hl, apart⟩ := s.curves 4 (by simp)
  have first_le := large.trans (exp_le_exp.2 (show x ≤ 5 * x by linarith))
  have small := s.ramified_lt
  have curve : IsGaloisCurve s.V s.Q (exp (5 * x)) s.G.tensor S := ⟨s.hasCurve, isCurve, by linarith [add_one_le_exp (5 * x)],
    fun p hp => (Nat.cast_le.2 (small p hp).le).trans first_le, s.discr_le_level.trans (by push_cast; linarith), apart,
    Transfer.exists_perm_right s.G⟩
  obtain ⟨T, d, Θ, hT, isMoving, fibre⟩ := moving curve (fun p hp => (Nat.cast_lt.2 (small p hp)).trans_le large) hl
    s.discr_le_different s.hasTate (i := n * Nat.card ι * Nat.card ι) (fun g => timesRight (u g⁻¹)) (fun i => (ξ i • 1, ()))
    compares (Nat.add_pos_right _ k.a_pos) (by push_cast; linarith)
    (by simp only [Nat.card_prod, Matrix, Nat.card_fun, Nat.card_zmod, Nat.card_unique, mul_one, pow_mul])
    (by push_cast; linarith) (fun _ _ _ => by simp [hact, mul_add]) (fun _ _ _ => by simp only [hact, right, mul_assoc])
    (fun _ _ => by simp only [hact, right, mul_smul_one, smul_one_mul])
  refine ⟨exp (5 * x), groundLevel s.V s.G (s.ker_le.trans (le₁ n)) curve.two_le first_le small fun act y mark =>
    hasFibres_of_le (ofMarks (fibres s.hasCurve curve.two_le curve.ramified_le curve.discr_le) small curve.two_le first_le
      act y (exists_eq_point_of_isMark mark)) curve.two_le (le_add_left hC), Unit, inferInstance, inferInstance, fun _ => (),
    fun _ v => act v.1, fun q v => T q v.1, d, Θ, exp_le_exp.2 (by nlinarith), fun q v ω => ?_, fun q hq v ω => ?_,
    isMoving, fibre⟩
  · simp only [hact, ← hu, (exists_lift Ω q v).choose_spec.1]
  · simp only [hT q hq, right, ← hu, map_inv, (exists_lift Ω q v).choose_spec.1, Prod.smul_fst]

end FontaineMazurTheory.DeRham.Moving
