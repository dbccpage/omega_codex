import Gln.GaussianModel.RankTwo.Automorphic.HeckeCharacters.RayCharacters

noncomputable section
namespace Automorphic.Abelian
open NumberField Finset ComplexConjugate GaussianFoundations.HeckeCharacters₂ GaussianFoundations.Statement.Hecke Conductor Classical
open Real (log exp)
open scoped Real
variable {F : Type} [Field F] [NumberField F] {𝔪 𝔮 𝔞 𝔟 𝔡 : Ideal (𝓞 F)} {c : Place F → Circle} {Φ : Logs F → ℂ} {x σ : ℝ}

def entry (c : Place F → Circle) (Φ : Logs F → ℂ) (x : ℝ) (𝔮 : Ideal (𝓞 F)) (i : Ideal (𝓞 F) × Ideal (𝓞 F)) : ℂ :=
  conj (weight c x i.1) * weight c x i.2 * ∑' z, if Ratio 𝔮 i.1 i.2 z then Φ ((0, log i.1.absNorm - x) + z) else 0

def pairs (c : Place F → Circle) (Φ : Logs F → ℂ) (x : ℝ) (𝔮 : Ideal (𝓞 F)) : ℂ := ∑ i ∈ ideals F (exp (x + 1)) ×ˢ ideals F (exp (x + 1)), entry c Φ x 𝔮 i

def coprimes (x : ℝ) (𝔪 : Ideal (𝓞 F)) := {𝔞 ∈ ideals F (exp (x + 1)) | IsCoprime 𝔞 𝔪}

theorem norm_pos (h : 𝔞 ≠ ⊥) : (0 : ℝ) < 𝔞.absNorm := mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 h)

theorem Cancels.coprime_le (h : Cancels c) (l : 1 / 2 < σ) : ∃ A, ∃ C ≥ 0, ∀ {Φ D}, Expansion (unitLogs F : Set (Logs F)) Φ A D → ∀ x, ∀ 𝔪 ≠ ⊥,
    ‖∑ i ∈ coprimes x 𝔪 ×ˢ coprimes x 𝔪, entry c Φ x 𝔪 i‖ ≤ D * (C * exp (x / 2 + σ * log 𝔪.absNorm)) := by
  obtain ⟨A, C, h⟩ := h (σ / 2) (by linarith)
  refine ⟨2 * A, (C * 24 ^ A) ^ 2, sq_nonneg _, fun {Φ D} e x 𝔪 n => ?_⟩
  have mem {𝔞} (m : 𝔞 ∈ coprimes x 𝔪) : 𝔞 ≠ ⊥ ∧ IsCoprime 𝔞 𝔪 := (mem_filter.1 m).imp_left (mem_ideals.1 · |>.1)
  refine le_of_eq_of_le (congrArg _ (sum_congr rfl fun i m => ?_)) (e (related 𝔪) (coprimes x 𝔪 ×ˢ coprimes x 𝔪) (fun i => unitOf i.2 / unitOf i.1)
    (fun i => (0, log i.1.absNorm - x)) (fun i => conj (weight c x i.1) * weight c x i.2) fun k ξ e => ?_)
  · obtain ⟨a, b⟩ := (mem_product.1 m).imp mem mem
    simp only [entry, ratio_iff a.1 b.1 a.2]
  obtain ⟨ψ, rfl, w, eq⟩ := exists_character n k ξ e
  have p := norm_nonneg ξ
  have le : |-(2 * π * ξ (0, 1))| ≤ 2 * 4 * ‖ξ‖ := by
    grw [abs_neg, abs_mul, abs_of_pos Real.two_pi_pos, Real.pi_le_four, ← Real.norm_eq_abs, ξ.unit_le_opNorm _ (by simp)]
  have a := h (ψ * power (-(2 * π * ξ (0, 1))) ⊤ top_ne_bot) (R := 24 * (1 + ‖ξ‖)) x (by linarith) fun v => ⟨by
    grw [mul_t, Pi.add_apply, power_t, abs_add_le, abs_mul, le, (w v).1, show |(v.mult : ℝ)| ≤ 2 by unfold InfinitePlace.mult; split_ifs <;> simp]; linarith,
    by simp; linarith [w v]⟩
  convert norm_mul_le_of_le (norm_mul_le_of_le ((Complex.norm_conj _).trans_le a) (h ψ (R := 24 * (1 + ‖ξ‖)) x (by linarith) (w.mono (by linarith))))
    (norm_additiveCharacter₂ (-(x * ξ (0, 1)))).le using 1
  · have s (φ : Hecke F) : ∑ 𝔫 ∈ coprimes x φ.𝔪, weight c x 𝔫 * φ.χ 𝔫 = ∑ 𝔫 ∈ ideals F (exp (x + 1)), weight c x 𝔫 * φ.χ 𝔫 :=
      sum_filter_of_ne fun _ _ n => (φ.ne_zero_iff.1 (right_ne_zero_of_mul n)).2
    simp only [← s, mul_𝔪, power_𝔪, inf_top_eq, map_sum, sum_mul_sum, sum_product]; simp only [sum_mul]
    refine congrArg _ (sum_congr rfl fun 𝔞 a => sum_congr rfl fun 𝔟 b => ?_)
    rw [show ((0, log 𝔞.absNorm - x) : Logs F) = (log 𝔞.absNorm - x) • (0, 1) by simp, map_smul, mul_χ, power_χ, ite_eq_left ⟨(mem a).1, coprime_top _⟩,
      ← Complex.ofReal_natCast, ofReal_cpow_eq (norm_pos (mem a).1), (mem a).elim (eq _), (mem b).elim (eq _)]
    generalize log 𝔞.absNorm = y
    simp [← Complex.exp_conj, ec, ← Circle.coe_inv_eq_conj, map_ofNat, sub_eq_add_neg, mul_add, add_mul, Complex.exp_add]; ring_nf
  rw [mul_𝔪, power_𝔪, inf_top_eq, mul_pow 24, show x / 2 + σ * log ψ.𝔪.absNorm = (2 : ℕ) * (x / 4 + σ / 2 * log ψ.𝔪.absNorm) by ring, Real.exp_nat_mul]
  generalize 1 + ‖ξ‖ = y; ring

theorem sup_eq_iff (d : 𝔡 ≠ ⊥) : 𝔞 ∈ ideals F (exp (x + 1)) ∧ 𝔞 ⊔ 𝔡 * 𝔪 = 𝔡 ↔ ∃ 𝔟 ∈ coprimes (x - log 𝔡.absNorm) 𝔪, 𝔡 * 𝔟 = 𝔞 := by
  have k {𝔟} : 𝔡 * 𝔟 ∈ ideals F (exp (x + 1)) ∧ 𝔡 * 𝔟 ⊔ 𝔡 * 𝔪 = 𝔡 ↔ 𝔟 ∈ coprimes (x - log 𝔡.absNorm) 𝔪 := by
    simp [coprimes, mem_ideals, d, ← Ideal.mul_sup, Ideal.isCoprime_iff_sup_eq, sub_add_eq_add_sub, Real.exp_sub, Real.exp_log (norm_pos d), le_div_iff₀' (norm_pos d)]
  refine ⟨fun h => ?_, fun ⟨_, m, e⟩ => e ▸ k.2 m⟩
  obtain ⟨𝔟, rfl⟩ := Ideal.dvd_iff_le.2 (le_sup_left.trans h.2.le)
  exact ⟨𝔟, k.1 h, rfl⟩

theorem sum_common (d : 𝔡 ≠ ⊥) :
    ∑ i ∈ coprimes (x - log 𝔡.absNorm) 𝔪 ×ˢ coprimes (x - log 𝔡.absNorm) 𝔪, entry c Φ (x - log 𝔡.absNorm) 𝔪 i =
      ∑ i ∈ ideals F (exp (x + 1)) ×ˢ ideals F (exp (x + 1)) with i.1 ⊔ 𝔡 * 𝔪 = 𝔡, entry c Φ x (𝔡 * 𝔪) i := by
  refine sum_of_injOn (fun i => (𝔡 * i.1, 𝔡 * i.2)) (fun _ _ _ _ => by simp [d, Prod.ext_iff]) (fun i m => ?_) (fun i m => not_imp_comm.1 fun n => ?_) fun i m => ?_
  · obtain ⟨a, b⟩ := (mem_product.1 m).imp ((sup_eq_iff d).2 ⟨_, ·, rfl⟩) ((sup_eq_iff d).2 ⟨_, ·, rfl⟩)
    exact mem_filter.2 ⟨mem_product.2 ⟨a.1, b.1⟩, a.2⟩
  · obtain ⟨z, r⟩ : ∃ z, Ratio (𝔡 * 𝔪) i.1 i.2 z := by contrapose! n; simp [entry, n]
    rw [mem_filter, mem_product] at m
    obtain ⟨𝔞, a, e⟩ := (sup_eq_iff d).1 ⟨m.1.1, m.2⟩
    obtain ⟨𝔟, b, f⟩ := (sup_eq_iff d).1 ⟨m.1.2, r.sup_eq.trans m.2⟩
    exact ⟨(𝔞, 𝔟), mem_product.2 ⟨a, b⟩, Prod.ext e f⟩
  obtain ⟨a, b⟩ : i.1 ≠ ⊥ ∧ i.2 ≠ ⊥ := by simp_all [coprimes, mem_ideals]
  simp only [entry, ratio_mul d, weight, onIdeals_mul c d a, onIdeals_mul c d b, map_mul, Nat.cast_mul, Real.log_mul (norm_pos d).ne' (norm_pos a).ne',
    Real.log_mul (norm_pos d).ne' (norm_pos b).ne', Circle.coe_mul, sub_sub, sub_sub_eq_add_sub, add_comm (log i.1.absNorm), ← Circle.coe_inv_eq_conj, Circle.coe_inv]
  field_simp [Circle.coe_ne_zero]

theorem Cancels.pairs_le (h : Cancels c) (l : 1 / 2 < σ) : ∃ A C, ∀ {Φ D}, Expansion (unitLogs F : Set (Logs F)) Φ A D → ∀ x, ∀ 𝔮 ≠ ⊥,
    ‖pairs c Φ x 𝔮‖ ≤ C * D * exp (x / 2 + σ * log 𝔮.absNorm) := by
  obtain ⟨ρ, l, u⟩ := exists_between l
  obtain ⟨A, C, _, h⟩ := h.coprime_le l
  obtain ⟨B, -, few⟩ := card_divisors_le F (sub_pos.2 u)
  refine ⟨A, B * C, fun {Φ D} e x 𝔮 n => ?_⟩
  have : 0 ≤ D := by simpa using e (related ⊤) (∅ : Finset ℕ) 1 0 0 (M := 1) fun _ _ _ => by simp; positivity
  rw [pairs, ← sum_fiberwise_of_maps_to (g := (·.1 ⊔ 𝔮)) fun _ _ => (mem_divisors n).2 (Ideal.dvd_iff_le.2 le_sup_right)]
  refine (norm_sum_le_of_le (n := fun _ => D * (C * exp (x / 2 + ρ * log 𝔮.absNorm))) _ fun 𝔡 m => ?_).trans ?_
  · obtain ⟨𝔪, rfl⟩ := (mem_divisors n).1 m
    obtain ⟨d, m⟩ := mul_ne_zero_iff.1 n
    grw [← sum_common d, h e _ _ m, map_mul, Nat.cast_mul, Real.log_mul (norm_pos d).ne' (norm_pos m).ne']
    gcongr <;> simp [Real.log_natCast_nonneg]
  grw [sum_const, nsmul_eq_mul, few, Real.rpow_def_of_pos (norm_pos n),
    show x / 2 + σ * log 𝔮.absNorm = log 𝔮.absNorm * (σ - ρ) + (x / 2 + ρ * log 𝔮.absNorm) by ring, Real.exp_add (_ * _)]
  linarith

end Automorphic.Abelian
