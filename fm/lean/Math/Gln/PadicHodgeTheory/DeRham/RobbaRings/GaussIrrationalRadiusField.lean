import Gln.PadicHodgeTheory.DeRham.Tilt.Basic
import Gln.PadicHodgeTheory.DeRham.RobbaRings.GaussNorm
import Gln.PadicHodgeTheory.DeRham.RobbaRings.CompletedFractionField

noncomputable section

namespace DeRhamLocal

open WittVector

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

variable (p) in
structure RobbaField where
  r : ℝ
  irrational : Irrational r
  lt : (p : ℝ)⁻¹ < r
  lt_one : r < 1
  B : Type
  [field : NontriviallyNormedField B]
  [complete : CompleteSpace B]
  [ultra : IsUltrametricDist B]
  [algebra : NormedAlgebra ℚ_[p] B]
  j : Ainf p →+* B
  map_padicInt : ∀ c : ℤ_[p], j (zW p c) = algebraMap ℚ_[p] B c
  norm_le_iff : ∀ (a : Ainf p) (c : ℝ), ‖j a‖ ≤ c ↔ ∀ n, (p : ℝ)⁻¹ ^ n * nrm (rt n (a.coeff n)) ^ r ≤ c
  dense : ∀ (b : B) (η : ℝ), 0 < η → ∃ (a : Ainf p) (k : ℕ), ‖b - j a / j (p * teichmuller p (pF p)) ^ k‖ ≤ η

variable (p) in
theorem nonempty_robbaField : Nonempty (RobbaField p) := by
  obtain ⟨r, hi, h1, h2⟩ := exists_irrational_btwn (GaussAux.q_lt_one (p := p))
  have hr : 0 < r := GaussAux.q_pos.trans h1
  obtain ⟨B, nf, _, _, j, hj, hd⟩ := GaussAux.exists_completion (GaussAux.gn (p := p) r)
    (GaussAux.gaussNorm_nonneg₄ hr) (GaussAux.gaussNorm_zero₃ hr) (GaussAux.gaussNorm_one₂ hr) (fun _ => GaussAux.gaussNorm_pos hr)
    (GaussAux.gaussNorm_mul₃ hr hi) (GaussAux.gaussNorm_add_le_max₄ hr)
  have hp : ‖(p : B)‖ = 𝐪 := by rw [← map_natCast j, hj, GaussAux.gaussNorm_natCast_p hr]
  obtain ⟨alg, halg⟩ := GaussAux.exists_normedAlgebra (j.comp (zW p))
    (fun c => (hj _).trans_le (GaussAux.gaussNorm_le_one hr _)) hp
  have hπ : j (p * teichmuller p (pF p)) ≠ 0 := by
    have e := GaussAux.gaussNorm_p_pow_mul_teichmuller hr 1 (pF p)
    rw [pow_one] at e
    rw [← norm_pos_iff, hj, e]
    exact GaussAux.sz_pos _ fun z => (GaussAux.q_pos (p := p)).ne' (tiltNorm_pFlat.symm.trans (nrm_eq_zero.2 z))
  have dense := GaussAux.dense_away j _ hπ hd fun y hy => by
    obtain ⟨n, x, hx⟩ := GaussAux.exists_dom hr hi hy
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [GaussAux.gaussNorm_p_pow_mul_teichmuller hr, GaussAux.sz_zero hr] at hx
      exact hx.not_ge (GaussAux.gaussNorm_nonneg₄ hr _)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
      ((nrm_nonneg x).lt_of_ne' fun e => hx0 (nrm_eq_zero.1 e)) (GaussAux.q_lt_one (p := p))
    have hdv : x ∣ pF p ^ k := flat_dvd_iff.2 (by rw [nrm_pow, tiltNorm_pFlat]; exact hk.le)
    refine ⟨_, n + k, ?_, by rw [hj, hj]; exact hx⟩
    rw [mul_pow]
    refine mul_dvd_mul (pow_dvd_pow _ (Nat.le_add_right n k)) ?_
    rw [← map_pow]
    exact map_dvd _ (hdv.trans (pow_dvd_pow _ (Nat.le_add_left k n)))
  let _ : NontriviallyNormedField B :=
    { nf with
      non_trivial := ⟨(p : B)⁻¹, by rw [norm_inv, hp, inv_inv]; exact GaussAux.one_lt_p⟩ }
  exact ⟨{
    r := r, irrational := hi, lt := h1, lt_one := h2, B := B, algebra := alg, j := j, map_padicInt := halg
    norm_le_iff := fun a c => by rw [hj]; exact GaussAux.gaussNorm_le_iff_term_le hr
    dense := dense }⟩

end DeRhamLocal
