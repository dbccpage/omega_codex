import Gln.GaussianModel.QuaternionForms.Disc.Kernel.IdealLevels
import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.SubstitutionCalculus02
import Gln.GaussianModel.QuaternionForms.Specialisation.Subfield.Main

noncomputable section
namespace QuaternionForms.DiscKernel
open GaussianFoundations.Laurent Set Function Filter Topology
open PowerSeries (X C coeff)
open scoped ENNReal PowerSeries Matrix

variable {F κ : Type} [VField F] [VComplete F] [Fintype κ] {K : RIdeal (𝒪 F)⟦X⟧} {p : κ → 𝒪 F} {b : κ → (Const F)⟦X⟧} {ε : ℝ}

theorem exists_trunc {A : Type} [Ring A] (f : A⟦X⟧) (N : ℕ) : ∃ q, f = X ^ N * q + ∑ i : Fin N, X ^ i.1 * C (coeff i f) := by
  simp only [← sub_eq_iff_eq_add]
  refine PowerSeries.X_pow_dvd_iff.2 fun m l => ?_
  rw [Fin.sum_univ_eq_sum_range fun i => X ^ i * C (coeff i f)]; simp [PowerSeries.coeff_X_pow, l]

theorem solve_descend {k L ι : Type} [OpField k] [Ring L] [Fintype ι] (j : k →+* L) (A : Matrix ι κ k) {u} {w : ι → k} (h : A.map j *ᵥ u = j ∘ w) :
    ∃ u, A.map j *ᵥ (j ∘ u) = j ∘ w := by
  obtain ⟨A', r, -⟩ := Mx.regular A
  refine ⟨A' *ᵥ w, ?_⟩
  rw [show j ∘ (A' *ᵥ w) = A'.map j *ᵥ (j ∘ w) from funext (j.map_mulVec _ _), ← h, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul,
    ← Matrix.map_mul, r]

theorem exists_const_rem (h : ConstReduction K) (B : IsBasisMod C K p fun m => (𝒪.ofConst F).series (b m)) (φ m) (o : 0 < ε) (c : Const F)
    (e : p m = 𝒪.ofConst F c) : ∃ d, ‖red (B.rem ((𝒪.ofConst F).series φ) m - 𝒪.ofConst F d)‖ < ε := by
  obtain ⟨f, rfl, h⟩ := h
  obtain ⟨N, hN⟩ := (B.eventually_rem 0 o).exists
  let j := (red (E := F)).comp (𝒪.ofConst F)
  choose f₀ k h using h
  obtain ⟨f₀, h⟩ : ∃ f₀ : (Const F)⟦X⟧, red.series f = j.series f₀ :=
    ⟨.mk fun n => .mk _ (k n), PowerSeries.ext fun n => by simpa [j, red_eq_red] using h n⟩
  let g : Fin N ⊕ κ → (𝒪 F)⟦X⟧ := Sum.elim (fun i => f * X ^ i.1) fun m => (𝒪.ofConst F).series (b m)
  let A : Matrix (Fin N) (Fin N ⊕ κ) (Const F) := .of fun n i => coeff n (Sum.elim (fun i : Fin N => f₀ * X ^ i.1) b i)
  have hA (u : _ → 𝒪 F) (n : Fin N) : red (coeff n (∑ i, g i * C (u i))) = (A.map j *ᵥ (red ∘ u)) n := by
    simp only [map_sum, PowerSeries.coeff_mul_C, map_mul]
    refine Finset.sum_congr rfl fun i _ => congrArg (· * _) ?_
    change _ = j (coeff n _)
    rw [← NHom.coeff_series₁, ← NHom.coeff_series₁]; congr 1; cases i <;> simp [g, h, j]
  obtain ⟨u, hu⟩ : ∃ u, A.map j *ᵥ u = j ∘ fun n : Fin N => coeff n φ := by
    obtain ⟨q, hq⟩ := mem_img.1 (B.sub_rem ((𝒪.ofConst F).series φ))
    obtain ⟨q', e⟩ := exists_trunc q N
    refine ⟨_, funext fun n => (hA (Sum.elim (fun i => coeff i q) (B.rem ((𝒪.ofConst F).series φ))) n).symm.trans (congrArg red ?_)⟩
    rw [e, mul_add, (PowerSeries.commute_X_pow f N).left_comm, sub_eq_iff_eq_add] at hq
    simpa [g, PowerSeries.coeff_X_pow_mul' (f * q'), n.2.not_ge, Finset.mul_sum, ← mul_assoc f] using (congrArg (coeff n) hq).symm
  obtain ⟨u, hu⟩ := solve_descend j.toRingHom A hu
  obtain ⟨q, hq⟩ := exists_trunc ((𝒪.ofConst F).series φ - ∑ i, g i * C (𝒪.ofConst F (u i))) N
  have z (n : Fin N) : red (coeff n ((𝒪.ofConst F).series φ - ∑ i, g i * C (𝒪.ofConst F (u i)))) = 0 := by
    rw [map_sub, map_sub, hA, NHom.coeff_series₁]; exact sub_eq_zero.2 (congrFun hu n).symm
  have r := B.rem_eq (f := ∑ i, g i * C (𝒪.ofConst F (u i))) (r := fun m => 𝒪.ofConst F (u (.inr m)))
    (by simp [g, mul_assoc, ← Finset.mul_sum]) m
  refine ⟨c * u (.inr m), ?_⟩
  rw [map_mul, ← e, ← r, ← Pi.sub_apply, ← map_sub, hq]
  simpa only [map_add, map_sum B.rem, map_sum red, Pi.add_apply, Finset.sum_apply, B.rem_mul, map_mul, z, mul_zero, Finset.sum_const_zero, add_zero, rank_red]
    using hN q m

theorem exists_near_const {k L : Type} [OpField k] [OpField L] (j : k →ᵣ L) {e c : k} {a : L} (n : 0 < ‖e‖) (o : e ⫫ a) (h : ‖j e * a - j c‖ ≤ ε * ‖e‖) :
    ∃ d, ‖a - j d‖ ≤ 2 * ε := by
  obtain ⟨u, w, s⟩ := exists_compression (x := e) ((div_le_iff₀ n).1 (Nat.le_ceil _))
  obtain ⟨g, x, o⟩ := o.exists_copy w
  have s : ∑ i, j (g • u i) * j e * j (g • w i) = 1 := by
    simpa only [Finset.smul_sum, smul_mul', x, smul_one, map_sum, map_mul, map_one] using congrArg (fun x => j (g • x)) s
  refine ⟨∑ i, g • u i * c * g • w i, ?_⟩
  have : a - j (∑ i, g • u i * c * g • w i) = ∑ i, j (g • u i) * (j e * a - j c) * j (g • w i) := by
    have c (i) : a * j (g • w i) = j (g • w i) * a := (j.apart (o.apply i)).comm.symm
    nth_rw 1 [← one_mul a, ← s]
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, map_sum, map_mul, Finset.sum_mul, mul_assoc, c]
  have p : 0 ≤ ε := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) n
  grw [this, norm_sum_le_of_le _ fun i _ => (rank_mul_le_left ..).trans ((rank_mul_le_right ..).trans h)]
  grw [Fin.sum_const, nsmul_eq_mul, Nat.ceil_lt_add_one (by positivity)]
  field_simp; nlinarith [rank_le_one e]

omit [VComplete F] in
theorem exists_int_near {L : ConstSubfield F} (a : 𝒪 F) {b} (m : b ∈ L) : ∃ c : 𝒪 F, (c : F) ∈ L ∧ ‖red (a - c)‖ ≤ 2 * rks 0 ((a : F) - b) := by
  have s {b} (m : b ∈ L) : ∃ q : 𝒪 F, (q : F) ∈ L ∧ Splits 0 b q := by
    obtain ⟨b, rfl⟩ := L.exists_incl m
    obtain ⟨q, h, -⟩ := ValuedSub.exists_splits L.incl (fun c m => v_const_nonneg (by simpa)) 0 b
    exact ⟨.mk _ (by simpa using h.inv), L.incl_mem q, h⟩
  obtain ⟨q, n, h⟩ := s m
  obtain ⟨r, o, k⟩ := s n
  let e := 𝒪.mk _ h.left
  refine ⟨e * r * .mk _ h.right, mul_mem (mul_mem (mul_mem m n) o) (mul_mem n m), ?_⟩
  have : ((a - e * r * .mk _ h.right : 𝒪 F) : F) =
      (a - b) * (1 - q * a + q * r * q * a : 𝒪 F) + (e * r * q - e : 𝒪 F) * (a - b) + (b - b * q * b) + a * (q - q * r * q) * a := by
    simp [e]; noncomm_ring
  grw [rank_red, this, rks_add_le, rks_add_le, rks_add_le, h.null, rks_mul_int_le (𝒪.v_nonneg _), rks_mul_int_le a.v_nonneg, rks_int_mul_le (𝒪.v_nonneg _),
    rks_int_mul_le a.v_nonneg, k.null]
  linarith

end QuaternionForms.DiscKernel
