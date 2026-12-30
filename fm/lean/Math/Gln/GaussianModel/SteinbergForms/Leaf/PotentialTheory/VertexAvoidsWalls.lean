import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.GenericBasePoint
import Gln.GaussianModel.SteinbergForms.Leaf.Weight.InadmissibleCodimension

noncomputable section
namespace SteinbergForms.Leaf.Potential
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Filter Set Matrix
open scoped NNReal MatrixGroups Topology Pointwise
variable [SteinbergRankThree.Datum] {m : ℕ} {M : Axes m} {B U : Set (Pt (m + 1))} {δ : ℝ≥0}

theorem exists_net (h : Steady U) (p : 0 < δ) : ∃ s : Finset (Fin (m + 1) → ℚ_[ℓ]), (∀ l ∈ s, ‖l‖ = 1) ∧ ∃ B ⊆ U, Bounded B ∧
    ∀ z ∈ U, ∀ k, (∀ l ∈ s, δ ≤ z.wall k l) → ∃ γ : SL(m + 1, ℚ_[ℓ]), γ • z ∈ B := by
  obtain ⟨⟨a, pos, _, size⟩, R, one, c, o, out⟩ := And.intro h.size h.out
  obtain ⟨r, ⟨u, v, w⟩, (q : 0 < r)⟩ := ((((eventually_lt_nhds p).and ((eventually_le_nhds one_pos).and
    (((NNReal.continuous_rpow_const pos.le).tendsto' 0 0 (NNReal.zero_rpow pos.ne')).eventually_lt_const p))).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi 0))).exists
  obtain ⟨s, sub, f, cover⟩ := (isCompact_sphere (0 : Fin (m + 1) → ℚ_[ℓ]) 1).finite_cover_balls (NNReal.coe_pos.2 q)
  obtain ⟨d, d₀, lo⟩ := Roots.exists_le_norm ℂ_[ℓ] (C := ⟨c, o.le⟩) o
  obtain ⟨S, l, bound⟩ := Shtuka.exists_bounded Cl (m + 1) d₀ one (lt_min p one_pos)
  refine ⟨f.toFinset, by simpa [subset_def] using sub, {z ∈ U | ‖z.entry‖ ≤ S}, sep_subset .., ⟨S, l, c, o, fun z m => ⟨m.2, (out z m.1).2⟩⟩, fun z mem k far => ?_⟩
  have off := h.log_ne mem
  refine (bound z off ⟨lo _ ((out z mem).2.trans z.base.nnnorm_log_le), (out z mem).1⟩ fun A => ?_).imp fun γ l => ⟨h.inv γ z mem, l⟩
  have all {l : Fin (m + 1) → ℚ_[ℓ]} (o : l ≠ 0) : ∃ c : ℚ_[ℓ], ‖c • l‖ ≤ 1 ∧ min δ 1 ≤ z.wall k (c • l) := by
    obtain ⟨j, (e : ‖l j‖ = _)⟩ := (IsGreatest.pi_norm l).1
    have one : ‖(l j)⁻¹ • l‖ = 1 := by simp [norm_smul, e, o]
    obtain ⟨x, m, near⟩ := mem_iUnion₂.1 (cover (mem_sphere_zero_iff_norm.2 one))
    replace near : ‖x - (l j)⁻¹ • l‖₊ ≤ r := (mem_ball_iff_norm'.1 near).le
    refine ⟨_, one.le, min_le_of_left_le (le_of_not_gt fun o => (far x (by simpa)).not_gt ?_)⟩
    rw [← sub_add_cancel x ((l j)⁻¹ • l)]; unfold Shtuka.wall at *; split_ifs at o ⊢
    · exact (z.first_add_le ..).trans_lt (max_lt (((z.first_le _).trans near).trans_lt u) o)
    · exact (Shtuka.second_add_le ..).trans_lt (max_lt (w.trans_le' <| (Shtuka.second_le off _).trans <|
        (NNReal.rpow_le_rpow near (pos.le.trans (size z mem).1)).trans (NNReal.rpow_le_rpow_of_exponent_ge q v (size z mem).1)) o)
  unfold Shtuka.wall at all; split_ifs at all
  · obtain rfl | o := eq_top_or_lt_top A
    · obtain ⟨j, -, e⟩ := (Finset.le_sup_iff one_pos).1 (Shtuka.sup_second off).ge
      exact .inr ⟨_, trivial, by simp [Pi.norm_single], min_le_of_right_le e⟩
    obtain ⟨f, o, k⟩ := A.exists_le_ker_of_lt_top o
    obtain ⟨l, rfl⟩ := (dotProductEquiv ℚ_[ℓ] (Fin (m + 1))).surjective f
    obtain ⟨c, a, b⟩ := all (l := l) (by simpa using o)
    exact .inl ⟨_, a, fun u m => by simp [dotProduct_comm u, show l ⬝ᵥ u = 0 from k m], b⟩
  · obtain rfl | o := eq_or_ne A ⊥
    · obtain ⟨j, e⟩ := z.period_spec.2.1
      exact .inl ⟨Pi.single j 1, by simp [Pi.norm_single], by simp, by simp [Shtuka.first, Pi.single_apply, e]⟩
    obtain ⟨u, m, o⟩ := A.ne_bot_iff.1 o
    exact .inr ((all o).elim fun c h => ⟨_, A.smul_mem c m, h⟩)

variable (M) in
theorem eventually_clear (b : Bounded B) (C k) (d : ℚ) : ∃ δ > 0, ∀ l : Fin (m + 1) → ℚ_[ℓ], ‖l‖ = 1 → ∀ᶠ η in 𝓝 0,
    ∀ x ∈ B, ∀ (a : Centres m C) 𝓕 (u : Cl), ‖u‖₊ ∈ Icc (pw d) 1 → Free 𝓕 (fun j z => u * drop (gap M j (a.1 j) z / toC (scalar d))) →
      ∀ᶠ z in 𝓕, Roots.log z.base ≠ 0 → z.form k (M k 0) ≠ 0 → ‖z.base - x.base‖₊ ≤ η → δ ≤ ‖z.form k (algebraMap ℚ_[ℓ] _ ∘ l) / z.form k (M k 0)‖₊ := by
  have H (j) : ∀ i, (fun a : Centres m C => rows M k a i j) ∈ circleBoundedFamilies ⊤ := Fin.cases (const_mem_boundedFamilies (M k 0 j)) fun i =>
    sub_mem (const_mem_boundedFamilies (M k i.succ j)) (mul_mem (centres_mem_boundedFamilies (k, i)) (const_mem_boundedFamilies (M k 0 j)))
  obtain ⟨R, pos, bound⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun j => eventually_all.2 fun i => leg_bdd b (H j i) k)).exists
  have δ := div_pos (negPower_pos d) pos
  refine ⟨_, δ, fun l unit => ?_⟩
  filter_upwards [eventually_all.2 fun i => leg_lead b (coeffs_mem_boundedFamilies (M := M) (f := fun _ => algebraMap ℚ_[ℓ] _ ∘ l) (centres_mem_boundedFamilies (C := C)) (fun _ => const_mem_boundedFamilies _) k i) k
    (mul_pos (negPower_pos 1) δ)] with η lead x hx a 𝓕 u hu free
  set c := coeffs M k a (algebraMap ℚ_[ℓ] _ ∘ l)
  let w : Fin (m + 1) → ℂ_[ℓ] := vecCons 1 fun _ => toC (scalar d) / toC u
  have hw : ∀ i, ‖w i‖₊ ∈ Icc (pw d) 1 := Fin.cases (by simpa [w] using hu.1.trans hu.2) fun _ => by
    simp only [w, cons_val_succ, nnnorm_div, nnnorm_toC, nnnorm_scalar]; exact ⟨le_div_self zero_le ((negPower_pos d).trans_le hu.1) hu.2, div_le_one_of_le₀ hu.1 zero_le⟩
  have w₀ (i) := (negPower_pos d).trans_le (hw i).1
  let β (i) := untilt ((x.side k).lead (c i)) * w i
  have nn (i) : ‖β i‖₊ = (x.side k).leg (c i) * ‖w i‖₊ := by simp [β]
  obtain ⟨i₀, top⟩ := Finite.exists_max (‖β ·‖₊)
  have low : pw d / R ≤ ‖β i₀‖₊ := by
    obtain ⟨j, (e : ‖l j‖ = _)⟩ := (IsGreatest.pi_norm l).1
    have := (x.side k).leg.map_sum_le (s := .univ) (f := fun i => c i * rows M k a i ⬝ᵥ Pi.single j 1) (g := ‖β i₀‖₊ / pw d * R) fun i _ => by
      grw [dotProduct_single_one, map_mul, bound j i a x hx, ← top i, nn, ← (hw i).1]; simp
    rw [sum_coeffs, dotProduct_single_one, Function.comp, Roots.leg_algebraMap (Shtuka.side_ne (b.log_ne hx) k), show ‖l j‖₊ = 1 from NNReal.eq (e.trans unit)] at this
    rwa [NNReal.one_rpow, div_mul_eq_mul_div, one_le_div (negPower_pos d), ← div_le_iff₀ pos] at this
  let e : Fin (m + 1) → Fin 2 × Fin m →₀ ℕ := Fin.cons 0 fun i => .single (k, i) 1
  have inj : e.Injective := Fin.cons_injective_iff.2 ⟨by simp, (Finsupp.single_left_injective one_ne_zero).comp (Prod.mk_right_injective k)⟩
  filter_upwards [free_sum free inj (fun i => drop (β i)) (Finset.mem_univ i₀), eventually_all.2 free.eventually_norm] with z big units hz o near
  obtain ⟨q, one, bx, bz⟩ : ∃ q < 1, x.base.blur ≤ q ∧ z.base.blur ≤ q :=
    ⟨_, max_lt (Roots.blur_lt_one (Roots.ne_of_log (b.log_ne hx))) (Roots.blur_lt_one (Roots.ne_of_log hz)), by simp⟩
  have q₁ := (Roots.le_blur _).trans bz
  have q₂ := (z.blur_side k).trans bz
  let τ (i) := z.form k (rows M k a i) / z.form k (M k 0) / w i
  have hτ : ∀ i, ‖τ i‖₊ = 1 ∧ ‖τ i - toC ((e i).prod fun j e => (u * drop (gap M j (a.1 j) z / toC (scalar d))) ^ e)‖₊ ≤ pw 1 * ‖τ i‖₊ :=
    Fin.cases (by simp [τ, rows, w, e, o]) fun i => by
      rw [show τ i.succ = toC u * (gap M (k, i) (a.1 (k, i)) z / toC (scalar d)) by simp only [τ, w, rows, cons_val_succ, gap, div_div_eq_mul_div]; ring]
      refine ⟨by simpa only [nnnorm_mul, nnnorm_toC, nn_drop] using units (k, i), ?_⟩
      simp only [e, Fin.cons_succ, Finsupp.prod_single_index, pow_zero, pow_one, map_mul]
      rw [← mul_sub, nnnorm_mul, nnnorm_mul, mul_left_comm]; exact mul_le_mul_right (drop_near _) _
  have leg (i) : (z.side k).leg (rows M k a i ⬝ᵥ z.vector k) = ‖w i‖₊ * ‖z.form k (M k 0)‖₊ := by
    rw [← nn_form, mul_comm]; exact eq_of_div_eq_one (by simpa [τ, div_div] using (hτ i).1)
  have hi (i) : (x.side k).leg (c i) ≤ ‖β i₀‖₊ / ‖w i‖₊ := (le_div_iff₀ (w₀ i)).2 (nn i ▸ top i)
  replace lead (i) : (z.side k).leg (c i - teich ((x.side k).lead (c i))) ≤ q * (‖β i₀‖₊ / ‖w i‖₊) :=
    (lead i a x hx z near).trans (max_le (mul_le_mul' q₁ (low.trans (le_div_self zero_le (w₀ i) (hw i).2))) (mul_le_mul' bx (hi i)))
  rw [nn_drop, ← nnnorm_toC] at big
  refine low.trans ((Akin.of_lt ((mul_lt_of_lt_one_left (δ.trans_le low) one).trans_le' ?_)).ge_iff.2 big)
  refine Curve.val_trans NormedField.valuation ((∑ i, (z.side k).sharp (c i * rows M k a i ⬝ᵥ z.vector k)) / z.form k (M k 0)) ?_ ?_
  · grw [← sub_div, NormedField.valuation_apply, nnnorm_div, div_le_iff₀ (nnnorm_pos.2 o), mul_assoc, ← q₂, Shtuka.form, ← sum_coeffs M k a]
    refine Roots.sharp_sum fun i _ => ?_
    grw [map_mul, leg, Curve.val_le _ _ ((lead i).trans (mul_le_of_le_one_left' one.le)) (by simpa using hi i), ← mul_assoc, div_mul_cancel₀ _ (w₀ i).ne']
  rw [Finset.sum_div, map_sum, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_le _ fun i _ => Curve.val_trans _ (β i * τ i) ?_ ?_
  · have := sharp_near (Shtuka.side_ne hz k) (f := c i * rows M k a i ⬝ᵥ z.vector k) (g := rows M k a i ⬝ᵥ z.vector k) (b := (x.side k).lead (c i))
      (R := q * (‖β i₀‖₊ / ‖w i‖₊)) (by grw [← sub_mul, map_mul, lead]) (mul_le_mul' q₂ (by simpa using hi i))
    rw [leg, ← mul_assoc, mul_assoc q, div_mul_cancel₀ _ (w₀ i).ne', ← div_le_iff₀ (nnnorm_pos.2 o), ← nnnorm_div, ← Shtuka.form] at this
    have w := nnnorm_pos.1 (w₀ i)
    rw [NormedField.valuation_apply]; convert this using 2; simp only [β, τ]; field_simp
  · rw [map_mul]
    exact (nn_mul_sub_le (v := ‖β i‖₊) (q₁.trans one.le) le_rfl le_rfl (drop_near _) (hτ i).2).trans (mul_le_mul' q₁ (by simpa [(hτ i).1] using top i))

end SteinbergForms.Leaf.Potential
