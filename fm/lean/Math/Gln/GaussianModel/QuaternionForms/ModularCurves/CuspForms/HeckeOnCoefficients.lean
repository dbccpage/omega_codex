import Gln.GaussianModel.QuaternionForms.ModularCurves.CuspForms.Periods

noncomputable section
namespace QuaternionForms.Modular.Forms
open CongruenceSubgroup Filter Function Complex
open UpperHalfPlane hiding I
open scoped Real

variable {N p q : ℕ} {f : ℍ → ℂ} {c : ℕ → ℂ}

def nome (τ : ℍ) : ℂ := Periodic.qParam 1 τ

def HasCoef (f : ℍ → ℂ) (c : ℕ → ℂ) : Prop := ∀ τ, HasSum (fun n => c n * nome τ ^ n) (f τ)

def coef (f : ℍ → ℂ) (n : ℕ) : ℂ := (qExpansion 1 f).coeff n

theorem hasCoef (hf : f ∈ cusp N) : HasCoef f (coef f) := hasSum_qExpansion one_pos (periodic_one hf) hf.1.1 (tame_zero hf.1).isBoundedAtImInfty

theorem HasCoef.eq [NeZero N] (h : HasCoef f c) (hf : f ∈ cusp N) : c = coef f :=
  funext (ModularFormClass.qExpansion_coeff_unique (f := toCuspForm hf) one_pos (by simp) h)

theorem coe_up (hp : 0 < p) (τ : ℍ) : ((gl (heckeMatrix p none) • τ : ℍ) : ℂ) = p * τ := by
  rw [coe_act (by simpa)]; simp [heckeMatrix, den]

theorem nome_heckeMatrix_smul (hp : 0 < p) (τ : ℍ) : nome (gl (heckeMatrix p none) • τ) = nome τ ^ p := by
  simp only [nome, Periodic.qParam, coe_up hp, ← exp_nat_mul]
  congr 1; ring

theorem up_apply (τ : ℍ) : up p f τ = p * f (gl (heckeMatrix p none) • τ) := by simp [sl_apply, den, heckeMatrix, mul_comm]

theorem HasCoef.up (h : HasCoef f c) (hp : 0 < p) : HasCoef (up p f) fun n => if p ∣ n then p * c (n / p) else 0 := fun τ => by
  refine ((mul_right_injective₀ hp.ne').hasSum_iff fun n hn => ?_).1 ?_
  · simp [show ¬ p ∣ n from fun ⟨k, e⟩ => hn ⟨k, e.symm⟩]
  · simpa [comp_def, hp.ne', nome_heckeMatrix_smul hp, up_apply, pow_mul, mul_assoc] using (h (gl (heckeMatrix p none) • τ)).mul_left (p : ℂ)

theorem HasCoef.down (h : HasCoef f c) (hp : 0 < p) : HasCoef (∑ b, sl (heckeMatrix p (some b)) f) fun n => c (p * n) := fun τ => by
  have h0 : (p : ℂ) ≠ 0 := mod_cast hp.ne'
  have hζ := isPrimitiveRoot_exp p hp.ne'
  have e (b : Fin p) : nome (gl (heckeMatrix p (some b)) • τ) = exp (2 * π * I * τ / p) * exp (2 * π * I / p) ^ b.1 := by
    rw [nome, coe_act (by simpa), Periodic.qParam, ← exp_nat_mul, ← exp_add]
    congr 1; simp [heckeMatrix, den]; ring
  have hw : exp (2 * π * I * τ / p) ^ p = nome τ := by simp [← exp_nat_mul, nome, Periodic.qParam, mul_div_cancel₀ _ h0]
  generalize exp (2 * π * I / p) = ζ, exp (2 * π * I * τ / p) = w at *
  have k : HasSum (fun n => c n * w ^ n * (∑ b : Fin p, (ζ ^ n) ^ b.1) / p) ((∑ b, sl (heckeMatrix p (some b)) f) τ) := by
    convert hasSum_sum (s := .univ) fun b _ => (h (gl (heckeMatrix p (some b)) • τ)).div_const p using 1
    · ext n; simp only [e, Finset.mul_sum, Finset.sum_div]; congr! 1; ring
    · simp [sl_apply, den, heckeMatrix, sq, div_eq_mul_inv, h0]
  rw [← (mul_right_injective₀ hp.ne').hasSum_iff] at k
  · simpa [comp_def, pow_mul, hw, hζ.pow_eq_one, h0] using k
  · intro n hn
    rw [Fin.sum_univ_eq_sum_range, geom_sum_eq fun h => hn (((hζ.pow_eq_one_iff_dvd n).1 h).imp fun _ => .symm), pow_right_comm, hζ.pow_eq_one]
    simp

def heckeSeq (N q : ℕ) (c : ℕ → ℂ) (n : ℕ) : ℂ := c (q * n) + if q ∣ n then (if q ∣ N then 0 else q : ℂ) * c (n / q) else 0

theorem HasCoef.hecke (h : HasCoef f c) (hq : 0 < q) : HasCoef (hecke N q f) (heckeSeq N q c) := fun τ => by
  by_cases hN : q ∣ N
  · simpa [heckeSeq, hN, hecke_apply, cosets, Finset.sum_filter] using h.down hq τ
  · simpa [heckeSeq, hN, hecke_apply, cosets, add_mul, add_comm] using (h.down hq τ).add (h.up hq τ)

theorem hecke_comm (hp : p.Prime) (hq : q.Prime) (hf : f ∈ cusp N) : hecke N p (hecke N q f) = hecke N q (hecke N p f) := by
  rcases eq_or_ne p q with rfl | h
  · rfl
  have c := (Nat.coprime_primes hp hq).2 h
  suffices heckeSeq N p (heckeSeq N q (coef f)) = heckeSeq N q (heckeSeq N p (coef f)) from
    funext fun τ => ((((hasCoef hf).hecke hq.pos).hecke hp.pos) τ).unique (this ▸ (((hasCoef hf).hecke hp.pos).hecke hq.pos) τ)
  ext n
  unfold heckeSeq
  generalize (if p ∣ N then 0 else p : ℂ) = x, (if q ∣ N then 0 else q : ℂ) = y
  by_cases h1 : p ∣ n <;> by_cases h2 : q ∣ n <;>
    simp [h1, h2, c.dvd_mul_left, c.symm.dvd_mul_left, Nat.mul_div_assoc, Nat.dvd_div_iff_mul_dvd, Nat.div_div_eq_div_mul, mul_comm q p, mul_left_comm q p,
      show p * q ∣ n ↔ p ∣ n ∧ q ∣ n by rw [← c.lcm_eq_mul, Nat.lcm_dvd_iff]]
  ring

theorem exists_eigenform [NeZero N] (V : Submodule ℂ (ℍ → ℂ)) (hV : V ≤ cusp N) (h0 : V ≠ ⊥) (hT : ∀ q, q.Prime → ∀ f ∈ V, hecke N q f ∈ V) :
    ∃ f ∈ V, f ≠ 0 ∧ ∃ a : ℕ → ℂ, ∀ q, q.Prime → hecke N q f = a q • f := by
  induction hn : Module.finrank ℂ V using Nat.strong_induction_on generalizing V with | _ n ih =>
  have := Submodule.finiteDimensional_of_le hV
  have := Submodule.nontrivial_iff_ne_bot.2 h0
  by_cases! h : ∀ q, q.Prime → ∃ a, V ≤ (hecke N q).eigenspace a
  · choose! a h using h
    obtain ⟨f, hf, h0⟩ := V.ne_bot_iff.1 h0
    exact ⟨f, hf, h0, a, fun q hq => Module.End.mem_eigenspace_iff.1 (h q hq hf)⟩
  obtain ⟨p, hp, h⟩ := h
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue ((hecke N p).restrict (hT p hp))
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  refine (ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 (h a))) _ (inf_le_left.trans hV) ?_ ?_ rfl).imp fun f h => ⟨h.1.1, h.2⟩
  · exact (Submodule.ne_bot_iff _).2 ⟨v, ⟨v.2, Module.End.mem_eigenspace_iff.2 (congrArg Subtype.val hv.apply_eq_smul)⟩, by simpa using hv.2⟩
  · simp only [Submodule.mem_inf, Module.End.mem_eigenspace_iff]
    exact fun q hq f hf => ⟨hT q hq f hf.1, by rw [hecke_comm hp hq (hV hf.1), hf.2, map_smul]⟩

end QuaternionForms.Modular.Forms
