import Gln.Reciprocity.FontaineMazur.Traces.Growth.IntegerBoxes
import Gln.Reciprocity.FontaineMazur.Traces.Growth.PowerSums

noncomputable section

open Real Filter NumberField

namespace FontaineMazurTheory.Traces.Growth

variable {R : Rep} {E : Type} [Field E] [NumberField E] {ι : 𝓞 E →+* ℤ_[R.ℓ]} {ex : Set ℕ}

theorem eventually_rpow_le {c ε : ℝ} (hc : c < 1) (C : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, C * L ^ c ≤ ε * L := by
  filter_upwards [((tendsto_rpow_atTop (sub_pos.2 hc)).const_mul_atTop hε).eventually_ge_atTop C,
    eventually_gt_atTop 0] with L le pos
  grw [le, mul_assoc, ← rpow_add pos, sub_add_cancel, rpow_one]

theorem half_le_log {q : ℕ} (good : R.Good q) : 1 / 2 ≤ log q :=
  le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos (mod_cast good.1.two_le))

theorem tendsto_mul_log {q : ℕ} (good : R.Good q) : Tendsto (fun j : ℕ => j * log q) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const (by linarith [half_le_log good])

theorem System.nearFraction_of_bounded {L s : ℝ} (S : System ι ex 0 L s) (small : 352 * s ≤ L) {q j : ℕ}
    (good : R.Good q) (bounded : Bounded ι ex (j * log q / 2) (L / 2)) :
    NearFraction ι (R.trace q j) L (177 * s) (L + 177 * s) := by
  have := S.s_nonneg
  have hL : 0 ≤ L := by linarith
  have hx : 0 ≤ j * log q := by positivity
  have le : S.θ ≤ 2 * S.θ + 2 * S.θ := by linarith [S.nonneg]
  have := Points.rel_le_of_below ((S.isBox le_rfl ⟨le_rfl, hL⟩).mono le) ((S.isBox hx ⟨hL, le_rfl⟩).mono le)
    ((S.below (x' := j * log q / 2) (D' := L / 2) le_rfl (by linarith) le_rfl (by linarith) (by linarith)
      (by simpa)).trans (S.below (by linarith) (by linarith) (by linarith) (by linarith) le_rfl
        (bounded.mono (by linarith) (by linarith))))
  exact (S.nearFraction (u := 88 * s) j good ⟨le_rfl, hL⟩ ⟨hL, le_rfl⟩ ⟨by linarith, by linarith⟩
    (by linarith [S.small])).mono (by linarith) (by linarith)

namespace IsModerate

variable (h : IsModerate ι ex)
include h

theorem eventually_bounded (n : ℝ) : ∀ᶠ β in atTop, Bounded ι ex n β := by
  filter_upwards [h.bounded 1 one_pos, tendsto_log_atTop.eventually_ge_atTop n] with β bounded le
  exact bounded.mono (by linarith) le_rfl

theorem exists_eq_fraction : ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ L : ℝ in atTop, ∀ {q j : ℕ}, R.Good q →
    Bounded ι ex (j * log q / 2) (L / 2) → ∃ z z', z ≠ 0 ∧ R.trace q j * ι z = ι z' ∧
      HouseLE z (177 * L ^ c) ∧ HouseLE z' (L + 177 * L ^ c) := by
  obtain ⟨c, hc, system⟩ := h.exists_system 0
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_forall_ge_atTop.2 system, eventually_ge_atTop 2,
    eventually_forall_ge_atTop.2 (eventually_rpow_le hc.2 352 one_pos)]
    with L system two small q j good bounded
  have near (L') (le : L ≤ L') := (system L' le).some.nearFraction_of_bounded
    (by linarith [small L' le]) good (bounded.mono le_rfl (by linarith))
  exact (near L le_rfl).exists_eq two (by linarith [small L le_rfl]) (by linarith [small L le_rfl])
    fun L' le => (near L' le).mono (by linarith [small L' le]) (by linarith [small L' le])

omit h in
private theorem houseLE_of_eq {a z z' : 𝓞 E} {u D : ℝ} (ne : z ≠ 0) (eq : ι a * ι z = ι z')
    (hz : HouseLE z u) (hz' : HouseLE z' D) : HouseLE a (D + degree E * u) :=
  hz.norm_div_le ι ne hz' (by rw [← Eigenvalues.injective_of_charZero ι ((map_mul ..).trans eq)]; rfl)

theorem exists_bounded : ∃ A > 0, ∀ n ≥ 1, Bounded ι ex n (A * n) := by
  obtain ⟨c, ⟨c_pos, c_lt⟩, fraction⟩ := h.exists_eq_fraction
  have k_pos := degree_pos E
  obtain ⟨D, D_nonneg, hD⟩ : ∃ D : ℝ, 0 ≤ D ∧ 177 * (1 + degree E) * 2 ^ c ≤ D * (2 - 2 ^ c) :=
    ((eventually_ge_atTop 0).and ((tendsto_id.atTop_mul_const
      (sub_pos.2 (rpow_lt_self_of_one_lt one_lt_two c_lt))).eventually_ge_atTop _)).exists
  have grows : Tendsto (fun β : ℝ => β - D * β ^ c) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_id.atTop_div_const two_pos)
    filter_upwards [eventually_rpow_le c_lt D one_half_pos] with β le
    dsimp
    linarith
  have double : ∀ᶠ β : ℝ in atTop, ∀ n, Bounded ι ex n (β - D * β ^ c) →
      Bounded ι ex (2 * n) (2 * β - D * (2 * β) ^ c) := by
    filter_upwards [(grows.const_mul_atTop two_pos).eventually fraction, grows.eventually_ge_atTop 0,
      eventually_ge_atTop 0] with β fraction nonneg hβ n bounded p good out le
    obtain ⟨_, some⟩ := (h.eventually_bounded (2 * n)).exists
    obtain ⟨a, eq, -⟩ := some p good out le
    obtain ⟨z, z', ne, eq', hz, hz'⟩ := fraction (j := 1) good
      (bounded.mono (by push_cast; linarith) (by linarith))
    refine ⟨a, eq, (houseLE_of_eq ne (eq ▸ eq') hz hz').mono ?_⟩
    have : (2 * (β - D * β ^ c)) ^ c ≤ (2 * β) ^ c := by gcongr; exact sub_le_self _ (by positivity)
    grw [this, mul_rpow zero_le_two hβ]
    linarith [mul_le_mul_of_nonneg_right hD (rpow_nonneg hβ c)]
  obtain ⟨β, pos, start, double⟩ := ((eventually_gt_atTop 0).and
    ((grows.eventually (h.eventually_bounded 1)).and (eventually_forall_ge_atTop.2 double))).exists
  have all (i : ℕ) : Bounded ι ex (2 ^ i) (2 ^ i * β - D * (2 ^ i * β) ^ c) := by
    induction i with
    | zero => simpa using start
    | succ i ih =>
      simpa only [pow_succ', mul_assoc] using
        double _ (le_mul_of_one_le_left pos.le (one_le_pow₀ one_le_two)) _ ih
  refine ⟨2 * β, by positivity, fun n one => ?_⟩
  obtain ⟨i, ge, lt⟩ := exists_nat_pow_near one one_lt_two
  exact (all (i + 1)).mono lt.le ((sub_le_self _ (by positivity)).trans (by rw [pow_succ]; nlinarith))

theorem exists_matrix : ∃ A ≥ 0, ∀ q, R.Good q → ∃ M : Matrix (Fin R.r) (Fin R.r) (𝓞 E),
    (∀ j, (M ^ j).charpoly.map ι = (R.ρ (R.frob q ^ j)).charpoly ∧ ι (M ^ j).trace = R.trace q j) ∧
      RootsLE M.charpoly (exp (A * log q)) := by
  obtain ⟨c, hc, fraction⟩ := h.exists_eq_fraction
  obtain ⟨A, pos, bounded⟩ := h.exists_bounded
  refine ⟨A + 1 + degree E, by linarith [degree_pos E], fun q good => ?_⟩
  have log_pos : 0 < log q := by linarith [half_le_log good]
  have small (ε) (hε : 0 < ε) : ∀ᶠ j : ℕ in atTop, ∃ z z', z ≠ 0 ∧ R.trace q j * ι z = ι z' ∧
      HouseLE z (ε * j) ∧ HouseLE z' (A * (j * log q) + ε * j) := by
    filter_upwards [((tendsto_mul_log good).const_mul_atTop pos).eventually
      (fraction.and (eventually_rpow_le (ε := ε / (A * log q)) hc.2 177 (by positivity))),
      (tendsto_mul_log good).eventually_ge_atTop 2] with j ⟨fraction, le⟩ two
    replace le := le.trans_eq (c := ε * j) (by field_simp)
    obtain ⟨z, z', ne, eq, hz, hz'⟩ := fraction (j := j) good
      ((bounded _ (by linarith)).mono le_rfl (by linarith))
    exact ⟨z, z', ne, eq, hz.mono le, hz'.mono (by linarith)⟩
  obtain ⟨P, hP⟩ := exists_map_eq_charpoly (ι := ι) (N := R.ρ (R.frob q))
    (fun j => by
      obtain ⟨L, fraction, bounded⟩ := (fraction.and
        ((tendsto_id.atTop_div_const two_pos).eventually (h.eventually_bounded (j * log q / 2)))).exists
      obtain ⟨z, z', ne, eq, -⟩ := fraction good bounded
      exact ⟨z, z', ne, by rwa [← map_pow]⟩)
    fun ε hε => (small ε hε).mono fun j ⟨z, z', ne, eq, hz, _⟩ => ⟨z, z', ne, by rwa [← map_pow], hz⟩
  obtain ⟨M, -, -, hM⟩ := Eigenvalues.exists_companion (Eigenvalues.injective_of_charZero ι) hP
  simp only [← map_pow R.ρ] at hM
  refine ⟨M, hM, rootsLE_of_traces ((small _ log_pos).mono fun j ⟨z, z', ne, eq, hz, hz'⟩ => ?_)⟩
  exact (houseLE_of_eq (ι := ι) ne (by rwa [(hM j).2]) hz hz').mono (by linarith)

end IsModerate

variable (ι) in
structure FrobeniusIntegralMatrices where
  M : ℕ → Matrix (Fin R.r) (Fin R.r) (𝓞 E)
  charpoly : ∀ {p}, R.Good p → ∀ j, (M p ^ j).charpoly.map ι = (R.ρ (R.frob p ^ j)).charpoly
  trace : ∀ {p}, R.Good p → ∀ j, ι (M p ^ j).trace = R.trace p j
  κ : ℝ
  least : IsLeast {κ | 0 ≤ κ ∧ ∀ p, R.Good p → RootsLE (M p).charpoly (exp (κ * log p))} κ

theorem IsModerate.nonempty_companions (h : IsModerate ι ex) : Nonempty (FrobeniusIntegralMatrices ι) := by
  obtain ⟨A, nonneg, hA⟩ := h.exists_matrix
  choose! M hM roots using hA
  refine ⟨M, fun good j => (hM _ good j).1, fun good j => (hM _ good j).2, _,
    IsClosed.isLeast_csInf (isClosed_Ici.and ?_) ⟨A, nonneg, roots⟩ ⟨0, fun _ h => h.1⟩⟩
  simp only [RootsLE, Set.setOf_forall]
  repeat refine isClosed_iInter fun _ => ?_
  exact isClosed_le continuous_const (by fun_prop)

namespace FrobeniusIntegralMatrices

variable (G : FrobeniusIntegralMatrices ι)

theorem κ_nonneg : 0 ≤ G.κ := G.least.1.1

theorem houseLE {p : ℕ} (good : R.Good p) (j : ℕ) : HouseLE (G.M p ^ j).trace (G.κ * (j * log p) + R.r) := by
  have : NeZero R.r := ⟨R.r_pos.ne'⟩
  simpa [mul_left_comm] using houseLE_trace (rootsLE_pow (G.least.1.2 p good) j)

theorem bounded (ex : Set ℕ) (n : ℝ) : Bounded ι ex n (G.κ * n + R.r) := fun p good _ le =>
  ⟨_, G.trace good 1, (G.houseLE good 1).mono (by simpa using mul_le_mul_of_nonneg_left le G.κ_nonneg)⟩

theorem frequently_large {κ : ℝ} (nonneg : 0 ≤ κ) (lt : κ < G.κ) :
    ∃ᶠ n : ℝ in atTop, ∃ q j : ℕ, R.Good q ∧ j * log q = n ∧ ¬HouseLE (G.M q ^ j).trace (κ * n) := by
  refine fun never => lt.not_ge (G.least.2 ⟨nonneg, fun q good => rootsLE_of_traces ?_⟩)
  filter_upwards [(tendsto_mul_log good).eventually never] with j hj
  rw [mul_left_comm]
  exact not_not.1 fun large => hj ⟨q, j, good, rfl, large⟩

end FrobeniusIntegralMatrices

end FontaineMazurTheory.Traces.Growth
