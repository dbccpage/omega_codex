import Gln.GaussianModel.MaassForms.Variety.IntersectionForm.Ruling

namespace Maass.Cycles
open GaussianFoundations GaussianFoundations.Galois Filter Topology Varieties
open scoped Nat
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  [Nonempty ι] {ξ η ρ : 𝓕.Cl} {c : 𝓕.Chow} {i : ι} {m : ℕ} {t : ℝ}

theorem first_derivative (h : Nef ξ) (h' : Nef η) (d : Fintype.card ι = m + 1) :
    𝓕.inter ((ξ : 𝓕.Chow) ^ (m + 1)) ^ m * 𝓕.inter ((η : 𝓕.Chow) ^ (m + 1)) ≤ 𝓕.inter ((ξ : 𝓕.Chow) ^ m * η) ^ (m + 1) := by
  let r (ξ) := 𝓕.volume ξ ^ (Fintype.card ι : ℝ)⁻¹
  have p {ξ} (h : Nef ξ) : 0 ≤ r ξ := Real.rpow_nonneg (volume_nonneg h) _
  have e {ξ : 𝓕.Cl} (h : Nef ξ) : 𝓕.inter ((ξ : 𝓕.Chow) ^ (m + 1)) = (m + 1)! * r ξ ^ (m + 1) := by
    rw [← d, Real.rpow_inv_natCast_pow (volume_nonneg h) (by omega), volume_eq_vol h, Varieties.vol]; field_simp
  have a := p h
  have b := p h'
  have := le_of_tendsto_of_tendsto ((((hasDerivAt_mul_const (x := 0) (r η)).const_add (r ξ)).fun_pow (m + 1)).const_mul ((m + 1)! : ℝ)).tendsto_slope_zero_right
    (hasDerivAt_line 𝓕.inter ξ η 1 (m + 1) 0).tendsto_slope_zero_right <| eventually_nhdsWithin_of_forall fun t (q : 0 < t) => by
      have l := minkowski h (h'.smul q.le)
      rw [volume_smul h' q.le, Real.mul_rpow (by positivity) (volume_nonneg h'), Real.pow_rpow_inv_natCast q.le (by omega)] at l
      simp only [zero_add, zero_mul, zero_smul, add_zero, mul_one, ← Cl.coe_smul, ← Cl.coe_add, e h, e (h.add (h'.smul q.le))]
      gcongr
  have l : (m + 1)! * (r ξ ^ m * r η) ≤ 𝓕.inter ((ξ : 𝓕.Chow) ^ m * η) :=
    le_of_mul_le_mul_left (by simp at this; linarith) m.cast_add_one_pos
  grw [← l, e h, e h']
  exact le_of_eq (by ring)

theorem second_derivative (r : Nef ρ) (d : Fintype.card ι = m + 2) (p : 0 < 𝓕.inter ((ρ : 𝓕.Chow) ^ (m + 2)))
    (n : ∀ᶠ t : ℝ in 𝓝[>] 0, Nef (t • ξ + ρ)) (z : 𝓕.inter (ξ * (ρ : 𝓕.Chow) ^ (m + 1)) = 0) : 𝓕.inter (ξ * ξ * (ρ : 𝓕.Chow) ^ m) ≤ 0 := by
  let g (t : ℝ) := ∑ j ∈ .range (m + 1), t ^ j * ((m + 2).choose (j + 2) * 𝓕.inter ((ξ : 𝓕.Chow) ^ (j + 2) * ρ ^ (m - j)))
  have : g 0 ≤ 0 := le_of_tendsto (x := 𝓝[>] 0) ((Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds) <| by
    filter_upwards [n, self_mem_nhdsWithin] with t n (q : 0 < t)
    have l := first_derivative r n d
    rw [show 𝓕.inter ((ρ : 𝓕.Chow) ^ (m + 1) * (t • ξ + ρ : 𝓕.Cl)) = 𝓕.inter ((ρ : 𝓕.Chow) ^ (m + 2)) by simp [mul_add, mul_comm _ (ξ : 𝓕.Chow), z, ← pow_succ],
      pow_succ (𝓕.inter _) (m + 1), mul_le_mul_iff_right₀ (by positivity), Cl.coe_add, add_pow] at l
    simp only [map_sum, ← nsmul_eq_mul', map_nsmul, Cl.coe_smul, smul_pow, smul_mul_assoc, map_smul] at l
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at l
    refine nonpos_of_mul_nonpos_right ?_ (sq_pos_of_pos q)
    simp [z] at l
    exact l.trans_eq' ((Finset.sum_congr rfl fun j _ => by ring).trans (Finset.mul_sum ..).symm)
  exact nonpos_of_mul_nonpos_right (a := ((m + 2).choose 2 : ℝ)) (by simpa [g, sq, Finset.sum_range_succ'] using this) (mod_cast Nat.choose_pos (by omega))

theorem ample_pos [DecidableEq ι] (r : Nef ρ) (p : 0 < t) (l : t • 𝓕.rulings ≤ ρ) (s : Finset ι) :
    0 < 𝓕.inter ((ρ : 𝓕.Chow) ^ s.card * ∏ j ∈ sᶜ, (𝓕.ruling j : 𝓕.Chow)) := by
  rw [← Finset.prod_const]
  refine (inter_prod_mul_mono (x := fun j => t • 𝓕.ruling j) (fun j _ => .smul p.le (by simp)) (fun _ _ => r) (fun j _ => l.trans' <| smul_le_smul_of_nonneg_left
    (Finset.single_le_sum (fun j _ => (𝓕.nef_ruling j).nonneg) (Finset.mem_univ j)) p.le) (.prod fun _ _ => .of (by simp))).trans_lt' ?_
  simp [← Finset.smul_prod, Finset.prod_mul_prod_compl, inter_prod_ruling, p]

def Reversed (ξ η : 𝓕.Cl) (c : 𝓕.Chow) : Prop := 0 < 𝓕.inter (ξ * ξ * c) → 𝓕.inter (ξ * ξ * c) * 𝓕.inter (η * η * c) ≤ 𝓕.inter (ξ * η * c) ^ 2

omit [∀ n, Complete (Ω n)] [Nonempty ι] in
theorem reversed_of_tendsto {C : ℝ → 𝓕.Chow} (t : ∀ b, Tendsto (fun t => 𝓕.inter (C t * b)) (𝓝[>] 0) (𝓝 (𝓕.inter (c * b))))
    (h : ∀ t > 0, Reversed ξ η (C t)) : Reversed ξ η c := fun p => by
  simp only [mul_comm (C _), mul_comm c] at t
  refine le_of_tendsto_of_tendsto ((t _).mul (t _)) ((t _).pow 2) ?_
  filter_upwards [self_mem_nhdsWithin, (t _).eventually_const_lt p] using h

theorem reversed_pow (r : Nef ρ) (ξ η : 𝓕.Cl) (m : ℕ) : Reversed ξ η (ρ ^ m) := by
  classical
  obtain d | d := ne_or_eq (m + 2) (Fintype.card ι)
  · exact fun p => (p.ne' (by simpa [mul_assoc] using inter_other (ξ ::ₘ ξ ::ₘ .replicate m ρ) (by simpa))).elim
  obtain ⟨α, β, a, b, e⟩ := ξ.exists_sub
  obtain ⟨α', β', a', b', e'⟩ := η.exists_sub
  refine reversed_of_tendsto (fun c => tendsto_line _ (ρ : 𝓕.Chow) (𝓕.rulings + (α + β + α' + β') : 𝓕.Cl) c m) fun t p => ?_
  rw [← Cl.coe_smul, ← Cl.coe_add]
  generalize o : ρ + t • (𝓕.rulings + (α + β + α' + β')) = γ
  have n := ((a.add b).add a').add b'
  have g : Nef γ := o ▸ r.add ((𝓕.nef_rulings.add n).smul p.le)
  have key (u v : ℝ) := second_derivative (ξ := u • ξ + v • η) g d.symm
    (by simpa [d] using ample_pos g p (by grw [← o, ← r.nonneg, ← n.nonneg]; simp) .univ) <| by
      have (u : ℝ) : ∀ᶠ s in 𝓝[>] 0, 0 ≤ t + s * u := nhdsWithin_le_nhds ((Continuous.tendsto (by fun_prop) 0).eventually_const_le (by simpa))
      filter_upwards [this u, this (-u), this v, this (-v)] with s h i j k
      convert (r.add (𝓕.nef_rulings.smul p.le)).add ((((a.smul h).add (b.smul i)).add (a'.smul j)).add (b'.smul k)) using 1
      rw [← o, e, e']; module
  simp only [Cl.coe_add, Cl.coe_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul, smul_eq_mul, mul_comm (η : 𝓕.Chow) ξ] at key
  generalize 𝓕.inter (ξ * (γ : 𝓕.Chow) ^ (m + 1)) = x, 𝓕.inter (η * (γ : 𝓕.Chow) ^ (m + 1)) = y at key
  intro q
  have z : x ≠ 0 := fun z => q.not_ge (by simpa [z] using key 1 0)
  refine le_of_mul_le_mul_left ?_ (sq_pos_iff.2 z)
  linarith [mul_le_mul_of_nonneg_left (key y (-x) (by ring)) q.le, sq_nonneg (y * 𝓕.inter (ξ * ξ * (γ : 𝓕.Chow) ^ m) - x * 𝓕.inter (ξ * η * (γ : 𝓕.Chow) ^ m))]

theorem reversed (r : Nef ρ) (ξ η : 𝓕.Cl) (m : ℕ) (s : Finset ι) : Reversed ξ η (ρ ^ m * ∏ i ∈ s, (𝓕.ruling i : 𝓕.Chow)) := by
  induction s using Finset.cons_induction generalizing ρ m with
  | empty => simpa using reversed_pow r ξ η m
  | cons i s _ ih =>
    rw [Finset.prod_cons]
    generalize ∏ i ∈ s, (𝓕.ruling i : 𝓕.Chow) = c at *
    refine reversed_of_tendsto (C := fun t => ρ ^ m * (𝓕.ruling i * c) + t • (ρ ^ (m + 1) * c))
      (fun b => by simpa only [pow_one] using tendsto_line 𝓕.inter _ _ b 1) fun t p => ?_
    have e (b) : 𝓕.inter (b * (ρ ^ m * (𝓕.ruling i * c) + t • (ρ ^ (m + 1) * c))) =
        t * 𝓕.inter (b * ((ρ + (t * (m + 1))⁻¹ • 𝓕.ruling i : 𝓕.Cl) ^ (m + 1) * c)) := by
      obtain ⟨x, e⟩ := sq_dvd_add_pow_sub_sub ((t * (m + 1))⁻¹ • (𝓕.ruling i : 𝓕.Chow)) ρ (m + 1)
      rw [sub_sub, sub_eq_iff_eq_add, ← nsmul_eq_mul'] at e
      rw [Cl.coe_add, Cl.coe_smul, e]
      simp only [add_mul, mul_add b, smul_pow, smul_mul_assoc, mul_smul_comm, map_add, map_smul, map_nsmul, mul_assoc, mul_left_comm b (_ ^ 2), inter_ruling_sq]
      simp; field_simp
    simp only [Reversed, e, mul_pos_iff_of_pos_left p]
    exact fun q => by linarith [mul_le_mul_of_nonneg_left (ih (r.add (.smul (by positivity) (by simp))) _ q) (sq_nonneg t)]

theorem primitive (r : Nef ρ) (p : 0 < 𝓕.inter ((ρ : 𝓕.Chow) ^ (m + 2))) (z : 𝓕.inter (ξ * ξ * (ρ : 𝓕.Chow) ^ m) = 0)
    (o : 𝓕.inter ((ρ : 𝓕.Chow) ^ (m + 1) * ξ) = 0) (η : 𝓕.Cl) : 𝓕.inter ((ρ : 𝓕.Chow) ^ m * (η * ξ)) = 0 := by
  rw [pow_add, sq, mul_comm] at p
  rw [pow_succ', mul_right_comm] at o
  have l (t : ℝ) := reversed_pow r ρ (η + t • ξ) m p
  simp only [Cl.coe_add, Cl.coe_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul, smul_eq_mul, mul_comm (ξ : 𝓕.Chow) η, z, o] at l
  rw [mul_comm]
  by_contra h
  obtain ⟨t, e⟩ := mul_left_surjective₀ (mul_ne_zero (mul_ne_zero two_ne_zero p.ne') h)
    (𝓕.inter (ρ * η * (ρ : 𝓕.Chow) ^ m) ^ 2 + 1 - 𝓕.inter (ρ * ρ * (ρ : 𝓕.Chow) ^ m) * 𝓕.inter (η * η * (ρ : 𝓕.Chow) ^ m))
  linarith [l t]

theorem exists_ratio (z : ∀ (u : ℝ) c, 𝓕.inter ((ξ - u • 𝓕.ruling i : 𝓕.Cl) * (ξ - u • 𝓕.ruling i : 𝓕.Cl) * c) = 0) :
    ∃ u, ∀ c : 𝓕.Chow, 𝓕.inter (c * ξ) = u * 𝓕.inter (c * 𝓕.ruling i) := by
  classical
  refine ⟨𝓕.inter (𝓕.rulings ^ (Fintype.card ι - 1) * ξ) / 𝓕.inter (𝓕.rulings ^ (Fintype.card ι - 1) * 𝓕.ruling i), fun c => ?_⟩
  induction c using pow_induction with
  | add _ _ a b => simp [add_mul, mul_add, a, b]
  | smul _ _ a => simp [a, mul_left_comm]
  | pow η y m =>
    obtain d | d := ne_or_eq (m + 1) (Fintype.card ι)
    · have (ξ : 𝓕.Cl) : 𝓕.inter (η ^ m * ξ) = 0 := by simpa [mul_comm] using inter_other (ξ ::ₘ .replicate m η) (by simpa)
      simp [this]
    let ρ (t : ℝ) := 𝓕.rulings + t • (η - 𝓕.rulings)
    have D (ξ : 𝓕.Cl) (t) : HasDerivAt (fun t => 𝓕.inter (ρ t ^ m * ξ)) (m * 𝓕.inter (ρ t ^ (m - 1) * ((η - 𝓕.rulings : 𝓕.Cl) * ξ))) t := by
      simpa only [ρ, Cl.coe_add, Cl.coe_smul] using hasDerivAt_line ..
    have A (t) (o : t ∈ Set.Ico (0 : ℝ) 1) : Nef (ρ t) ∧ 0 < 𝓕.inter (ρ t ^ (m + 1)) ∧ 0 < 𝓕.inter (ρ t ^ m * 𝓕.ruling i) := by
      have e : (1 - t) • 𝓕.rulings + t • η = ρ t := by unfold ρ; module
      have n := e ▸ (𝓕.nef_rulings.smul (sub_pos.2 o.2).le).add (y.smul o.1)
      have p := ample_pos n (sub_pos.2 o.2) (e ▸ le_add_of_nonneg_right (y.smul o.1).nonneg)
      exact ⟨n, by simpa [d] using p .univ, by simpa [Finset.card_compl, ← d] using p {i}ᶜ⟩
    have Z (t) (o : t ∈ Set.Ico (0 : ℝ) 1) : HasDerivAt (fun t => 𝓕.inter (ρ t ^ m * ξ) / 𝓕.inter (ρ t ^ m * 𝓕.ruling i)) 0 t := by
      obtain ⟨n, p, q⟩ := A t o
      refine ((D ξ t).div (D _ t) q.ne').congr_deriv ?_
      obtain _ | m := m
      · simp
      obtain ⟨u, e⟩ := mul_right_surjective₀ q.ne' (𝓕.inter (ρ t ^ (m + 1) * ξ))
      have := primitive n p (z u _) (by simp [mul_sub, ← e]) (η - 𝓕.rulings)
      simp only [Cl.coe_sub ξ, mul_sub, map_sub, Cl.coe_smul, mul_smul_comm, map_smul, sub_eq_zero] at this
      rw [Nat.add_sub_cancel, this, ← e, smul_eq_mul]; ring
    rw [show η = ρ 1 by simp [ρ], ← d, Nat.add_sub_cancel]
    refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[<] 1) (D ξ 1).continuousAt.continuousWithinAt ((D _ 1).const_mul _).continuousAt.continuousWithinAt ?_
    filter_upwards [Ico_mem_nhdsLT one_pos] with t o
    rw [← div_eq_iff (A t o).2.2.ne']
    exact (constant_of_has_deriv_right_zero (fun s h => (Z s ⟨h.1, h.2.trans_lt o.2⟩).continuousAt.continuousWithinAt)
      (fun s h => (Z s ⟨h.1, h.2.trans o.2⟩).hasDerivWithinAt) t ⟨o.1, le_rfl⟩).trans (by simp [ρ])

end
end Maass.Cycles
