import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.PrimePowers
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.LFunctionHypotheses

noncomputable section
namespace AutomorphicGLn.Statement.Forms
open AutomorphicGLn.Converse ComplexConjugate Real
open Complex (I)

variable {k : Type} [Field k] [NumberField k] (F : Forms k) (σ : F.Form)

theorem _root_.AutomorphicGLn.Converse.four_le_factor (a b : ℂ) : 4 ≤ (2 + ‖a‖ / 2) * (2 + ‖b‖ / 2) := by
  nlinarith [norm_nonneg a, norm_nonneg b]

theorem one_le_archConductor : 1 ≤ F.archConductor σ :=
  Multiset.one_le_prod (Multiset.forall_mem_map_iff.2 fun _ _ => le_trans (by norm_num) (four_le_factor _ _))

theorem factor_le_archConductor {x} (h : x ∈ F.arch σ) : (2 + ‖x.2 + x.1‖ / 2) * (2 + ‖x.2 - x.1‖ / 2) ≤ F.archConductor σ := by
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem h
  rw [archConductor, hs, Multiset.map_cons, Multiset.prod_cons]
  exact le_mul_of_one_le_right (by positivity)
    (Multiset.one_le_prod (Multiset.forall_mem_map_iff.2 fun _ _ => le_trans (by norm_num) (four_le_factor _ _)))

theorem norm_le_archConductor {x} (h : x ∈ F.arch σ) : ‖x.2‖ ≤ F.archConductor σ := by
  have := norm_add_le (x.2 + x.1) (x.2 - x.1)
  rw [show x.2 + x.1 + (x.2 - x.1) = 2 * x.2 by ring, norm_mul, Complex.norm_two] at this
  nlinarith [F.factor_le_archConductor σ h, norm_nonneg (x.2 + x.1), norm_nonneg (x.2 - x.1)]

theorem small_mono {K K' : ℕ} {Y Y' : ℝ} (hK : K ≤ K') (hY : Y ≤ Y') : F.small K Y ⊆ F.small K' Y' :=
  fun _ h => ⟨h.1, h.2.1.trans hK, h.2.2.trans hY⟩

variable {F σ}

theorem seq_of_conj {σ' : F.Form} {v w : Place k} (h : F.α σ' w = (F.α σ v).map conj) (j : ℕ+) :
    F.seq σ' (w, j) = conj (F.seq σ (v, j)) := by
  simp [seq, powerSums, h, map_multiset_sum]

theorem seq_of_twist {σ' : F.Form} {s : ℂ} (h : ∀ v, F.α σ' v = (F.α σ v).map (· * (ResidueFieldSize v : ℂ) ^ (-s))) :
    F.seq σ' = shift (F.seq σ) s := by
  ext n
  simp only [shift, ← size_cpow, seq, powerSums, h, Multiset.map_map, Function.comp_def, mul_pow, Multiset.sum_map_mul_right,
    size, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

theorem IsRegular.isNormalised (h : F.IsRegular σ) : F.IsNormalised σ := by
  obtain ⟨m, _, e⟩ := h.arch
  simp [IsNormalised, e]

theorem IsRegular.seq_conjPower (h : F.IsRegular σ) (n : Power k) : F.seq σ (conjPower n) = conj (F.seq σ n) :=
  seq_of_conj (h.selfDual n.1) n.2

namespace ImaginaryQuadraticCuspFormHypotheses
variable (P : F.ImaginaryQuadraticCuspFormHypotheses) (σ)

theorem norm_seq_le (n : Power k) : ‖F.seq σ n‖ ≤ F.rank σ * exp (P.θ σ * deg n) := by
  refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ (exp (P.θ σ * deg n)) ?_).trans (by simp [P.card_α]))
  simp only [Multiset.forall_mem_map_iff, norm_pow]
  intro z hz
  grw [P.bound σ n.1 z hz, ← size_rpow, size, Nat.cast_pow, rpow_pow_comm (placeNorm_pos₈ _).le]

variable {σ} in
theorem θ_le_of_rank {K : ℕ} (h : F.rank σ ≤ K) : P.θ σ ≤ 1 / 2 - 1 / (K ^ 2 + 1) := (P.θ_le σ).trans (by gcongr)

include P

variable {σ} in
theorem norm_seq_le_of_rank {K : ℕ} (h : F.rank σ ≤ K) (n : Power k) :
    ‖F.seq σ n‖ ≤ K * exp ((1 / 2 - 1 / (K ^ 2 + 1)) * deg n) := by
  have := deg_pos n
  have := P.θ_le_of_rank h
  exact (P.norm_seq_le σ n).trans (by gcongr)

variable {σ} in
theorem norm_seq_le_of_regular (h : F.IsRegular σ) (n : Power k) : ‖F.seq σ n‖ ≤ F.rank σ := by
  simpa [P.tempered σ h] using P.norm_seq_le σ n

theorem one_le_cond : 1 ≤ Ideal.absNorm (F.cond σ) := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 (P.cond_ne σ))

theorem archConductor_le : F.archConductor σ ≤ F.conductor σ :=
  le_mul_of_one_le_left (zero_le_one.trans (F.one_le_archConductor σ)) (mod_cast P.one_le_cond σ)

omit P in
theorem _root_.AutomorphicGLn.Statement.Forms.cond_le : Ideal.absNorm (F.cond σ) ≤ F.conductor σ :=
  le_mul_of_one_le_right (by positivity) (F.one_le_archConductor σ)

theorem four_le_conductor : 4 ≤ F.conductor σ := by
  obtain ⟨x, h⟩ := Multiset.card_pos_iff_exists_mem.1 (P.card_arch σ ▸ P.rank_pos σ)
  exact ((four_le_factor _ _).trans (F.factor_le_archConductor σ h)).trans (P.archConductor_le σ)

theorem exists_twist (t : ℝ) : ∃ σ', F.rank σ' = F.rank σ ∧ F.seq σ' = shift (F.seq σ) (t * I) := by
  obtain ⟨σ', _, a, b⟩ := P.twist σ t
  exact ⟨σ', by simp [← P.card_arch, b], seq_of_twist a⟩

theorem exists_normalised : ∃ (τ : F.Form) (t : ℝ), F.IsNormalised τ ∧ F.rank τ = F.rank σ ∧
    F.seq σ = shift (F.seq τ) (t * I) ∧ |t| ≤ F.conductor σ ∧ F.conductor τ ≤ F.conductor σ ^ (2 * F.rank σ + 1) := by
  have m : (0 : ℝ) < F.rank σ := mod_cast P.rank_pos σ
  have four := P.four_le_conductor σ
  obtain ⟨t, ht⟩ : ∃ t : ℝ, ((F.arch σ).map Prod.snd).sum = F.rank σ * (2 * t * I) :=
    ⟨((F.arch σ).map Prod.snd).sum.im / (2 * F.rank σ), Complex.ext (by simp [P.unitary, -Complex.ofReal_div])
      (by simp [-Complex.ofReal_div]; field_simp)⟩
  have le : |t| ≤ F.conductor σ := by
    have := (norm_multiset_sum_le ((F.arch σ).map Prod.snd)).trans (Multiset.sum_le_card_nsmul _ (F.conductor σ) (by
      simpa only [Multiset.forall_mem_map_iff] using fun x h => (F.norm_le_archConductor σ h).trans (P.archConductor_le σ)))
    simp only [ht, norm_mul, Complex.norm_natCast, Complex.norm_two, Complex.norm_real, Complex.norm_I, Multiset.card_map,
      P.card_arch, nsmul_eq_mul, norm_eq_abs] at this
    linarith [le_of_mul_le_mul_left this m]
  obtain ⟨τ, c, a, b⟩ := P.twist σ (-t)
  refine ⟨τ, t, ?_, by simp [← P.card_arch, b], by simp [seq_of_twist a, shift_shift], le, ?_⟩
  · simp only [IsNormalised, b, Multiset.map_map, Function.comp_def, Multiset.sum_map_add, ht]; simp [P.card_arch]
  have one {z z' : ℂ} (e : z' = z + 2 * (-t : ℝ) * I) : 2 + ‖z'‖ / 2 ≤ F.conductor σ * (2 + ‖z‖ / 2) := by
    have : ‖z'‖ ≤ ‖z‖ + 2 * |t| := e ▸ (norm_add_le _ _).trans (by simp)
    nlinarith [norm_nonneg z]
  have : F.archConductor τ ≤ (F.conductor σ ^ 2) ^ F.rank σ * F.archConductor σ := by
    rw [archConductor, archConductor, b, Multiset.map_map, ← P.card_arch, ← Multiset.prod_replicate, ← Multiset.map_const',
      ← Multiset.prod_map_mul]
    refine Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => by dsimp only [Function.comp]; positivity) fun x _ => ?_
    exact (mul_le_mul (one (z := x.2 + x.1) (by ring)) (one (z := x.2 - x.1) (by ring)) (by positivity) (by positivity)).trans_eq (by ring)
  calc F.conductor τ ≤ Ideal.absNorm (F.cond σ) * ((F.conductor σ ^ 2) ^ F.rank σ * F.archConductor σ) := by
        rw [conductor, c]; gcongr
    _ = _ := by rw [mul_left_comm, ← conductor]; ring

variable {σ} in
theorem exists_dual (h : F.IsRegular σ) : ∃ σ', F.IsRegular σ' ∧ F.rank σ' = F.rank σ ∧ F.cond σ' = F.cond σ ∧
    F.archConductor σ' = F.archConductor σ ∧ (∀ v, F.α σ' v = (F.α σ v).map conj) ∧ ∀ n, F.seq σ' n = conj (F.seq σ n) := by
  obtain ⟨σ', c, a, b⟩ := P.dual σ
  obtain ⟨m, hm, e⟩ := h.arch
  have r : F.rank σ' = F.rank σ := by simp [← P.card_arch, b]
  refine ⟨σ', ⟨r ▸ h.odd, r ▸ h.three_le, by simp [a, h.selfDual], m.map (-·), hm.map neg_injective, by simp [b, e]⟩,
    r, c, ?_, a, fun n => seq_of_conj (a n.1) n.2⟩
  simp [archConductor, b, e]

end ImaginaryQuadraticCuspFormHypotheses
end AutomorphicGLn.Statement.Forms
