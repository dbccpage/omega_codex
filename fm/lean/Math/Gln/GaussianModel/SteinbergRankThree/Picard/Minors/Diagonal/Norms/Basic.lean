import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Diagonal.TropicalFunctions
import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.LogarithmicGap

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Vertex Function
open scoped NNReal

variable [Datum] {ι : Type} [Fintype ι] (y z : Hs) (ξ η : Fin 3 → Cl)

def len : ℝ≥0 := ⨆ a : Fin 3 → ℚ_[ℓ], ‖∑ i, a i • ξ i‖₊ / ‖z.form a‖₊

private theorem sum_le (a : Fin 3 → ℚ_[ℓ]) : ‖∑ i, a i • ξ i‖₊ ≤ height z * ‖ξ‖₊ * ‖z.form a‖₊ :=
  IsUltrametricDist.nnnorm_sum_le_of_forall_le fun i _ => by
    grw [nnnorm_smul, nnnorm_le_pi_nnnorm a, nnnorm_le_pi_nnnorm ξ, z.le_height_mul_form a, mul_right_comm]

variable {z ξ} in
theorem len_le_iff {K} : len z ξ ≤ K ↔ ∀ a, ‖∑ i, a i • ξ i‖₊ ≤ K * ‖z.form a‖₊ := by
  rw [len, ciSup_le_iff' ⟨_, Set.forall_mem_range.2 fun a => NNReal.div_le_of_le_mul (sum_le z ξ a)⟩]
  refine forall_congr' fun a => ?_
  obtain rfl | n := eq_or_ne a 0
  · simp
  exact div_le_iff₀ (by simpa)

theorem sum_le_len (a : Fin 3 → ℚ_[ℓ]) : ‖∑ i, a i • ξ i‖₊ ≤ len z ξ * ‖z.form a‖₊ := len_le_iff.1 le_rfl a

theorem apply_le_len (i) : ‖ξ i‖₊ ≤ len z ξ * ‖z.vec i‖₊ := by simpa [Pi.single_apply] using sum_le_len z ξ (Pi.single i 1)

theorem len_add_le : len z (ξ + η) ≤ len z ξ ⊔ len z η := len_le_iff.2 fun a => by
  simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  exact (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le (len_le_iff.1 le_sup_left a) (len_le_iff.1 le_sup_right a))

theorem len_smul (c : Cl) : len z (c • ξ) = ‖c‖₊ * len z ξ := by
  simp only [len, NNReal.mul_iSup, ← mul_div_assoc, ← nnnorm_mul, Finset.mul_sum, mul_smul_comm, Pi.smul_apply, smul_eq_mul]

theorem len_sub_le : len z (ξ - η) ≤ len z ξ ⊔ len z η := by
  have := len_add_le z ξ ((-1 : Cl) • η)
  rw [len_smul] at this; simpa [sub_eq_add_neg] using this

variable {z ξ η} in
theorem len_sub_eq (h : len z η < len z ξ) : len z (ξ - η) = len z ξ := by
  have a := len_sub_le z ξ η
  have b := len_add_le z (ξ - η) η
  rw [sub_add_cancel] at b; order

theorem len_le : len z ξ ≤ height z * ‖ξ‖₊ := len_le_iff.2 (sum_le z ξ)

theorem le_len : ‖ξ‖₊ ≤ height z * len z ξ := pi_nnnorm_le_iff.2 fun i => by grw [apply_le_len z ξ, z.vec_le_height, mul_comm]

variable {ξ} in
theorem len_pos (h : ξ ≠ 0) : 0 < len z ξ := pos_of_ne_zero fun e => by simpa [e, h] using le_len z ξ

theorem len_self_le : len z z.vec ≤ 1 := len_le_iff.2 (by simp [Hs.form_apply])

theorem one_le_len : 1 ≤ len z y.vec := by simpa using apply_le_len z y.vec 2

theorem len_vec : len z y.vec = 1 ⊔ len z (y.vec - z.vec) := by
  have a := len_sub_le z y.vec z.vec
  have b := len_add_le z (y.vec - z.vec) z.vec
  have := len_self_le z; have := one_le_len y z
  rw [sub_add_cancel] at b; order

theorem logGap_eq : Bundles.logGap y z = 1 ⊓ len z (y.vec - z.vec) := by
  rw [Bundles.logGap_comm, Bundles.logGap, len]; congr! 4 with a
  rw [← nnnorm_neg]; simp [Hs.form_apply, smul_sub]

def column (γ : GL (Fin 3) ℚ_[ℓ]) (ξ : Fin 3 → Cl) (i : Fin 3) : Cl := ∑ j, γ i j • ξ j

theorem len_column (γ : GL (Fin 3) ℚ_[ℓ]) : len (γ • z) (column γ ξ) = ‖z.factor γ‖₊ * len z ξ := by
  rw [len, len, NNReal.mul_iSup, ← (Matrix.vecMul_surjective_iff_isUnit.2 γ.isUnit).iSup_comp (fun a => _ * _)]
  refine iSup_congr fun a => ?_
  rw [Hs.nnnorm_form_smul, div_div_eq_mul_div, mul_comm, mul_div_assoc]; congr 3
  simp only [column, Matrix.vecMul, dotProduct, Finset.smul_sum, Finset.sum_smul, mul_smul]
  exact Finset.sum_comm

theorem len_smul_vec (γ : GL (Fin 3) ℚ_[ℓ]) : len (γ • z) (γ • y).vec = ‖z.factor γ‖₊ * len z y.vec / ‖y.factor γ‖₊ := by
  rw [← len_column, div_eq_inv_mul, ← nnnorm_inv, ← len_smul]; congr with i; exact Hs.vec_smul ..

variable {z ξ} in
theorem len_le_of_orth {γ : GL (Fin 3) ℚ_[ℓ]} (h : (γ • z).Orth) {K} (k : ∀ i, ‖column γ ξ i‖₊ ≤ K * ‖z.form (γ i)‖₊) : len z ξ ≤ K := by
  rw [← mul_le_mul_iff_right₀ (z.factor_pos γ), ← len_column, len_le_iff]
  refine fun a => IsUltrametricDist.nnnorm_sum_le_of_forall_le fun i _ => ?_
  grw [nnnorm_smul, k, ← h a i, Hs.nnnorm_vec_smul]
  have := z.factor_pos γ
  exact le_of_eq (by field_simp)

theorem exists_forms (R) : ∃ S : Finset (Fin 3 → ℚ_[ℓ]), 0 ∉ S ∧ ∀ z ∈ region Hs R, ∀ ξ, len z ξ = S.sup fun a => ‖∑ i, a i • ξ i‖₊ / ‖z.form a‖₊ := by
  classical
  obtain ⟨S, h⟩ := (hasSubexponentialMultiplicity_logForm R).exists_le
  refine ⟨Finset.image₂ (fun γ i => γ.1 i) S .univ, by simp, fun z m ξ =>
    le_antisymm ?_ (Finset.sup_le fun a _ => NNReal.div_le_of_le_mul (sum_le_len ..))⟩
  obtain ⟨δ, e⟩ := exists_logForm_eq z
  obtain ⟨γ, s, l⟩ := h δ z m
  exact len_le_of_orth ((Hs.orth_smul γ).2 ((logForm_le ..).antisymm (e ▸ l))) fun i => (div_le_iff₀ (z.row_pos γ i)).1
    (Finset.le_sup_of_le (Finset.mem_image₂_of_mem s (Finset.mem_univ i)) le_rfl)

theorem det_mul_canon_le (m : Matrix (Fin 3) (Fin 3) Cl) : ‖m.det‖₊ * canon z ≤ ∏ i, len z (m i) := by
  obtain ⟨γ, e⟩ := exists_logForm_eq z
  rw [← e, nnnorm_logForm, ← mul_div_assoc]
  refine NNReal.div_le_of_le_mul ?_
  set n := (algebraMap ℚ_[ℓ] Cl).mapMatrix γ.1 * m.transpose with d
  obtain ⟨σ, -, l⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty Finset.univ_nonempty fun σ : Equiv.Perm (Fin 3) => σ.sign • ∏ i, n (σ i) i
  rw [← Matrix.det_apply, norm_units_zsmul] at l
  refine le_trans (b := ‖n.det‖₊) (by rw [d, Matrix.det_mul, ← RingHom.map_det, nnnorm_mul, nnnorm_algebraMap', Matrix.det_transpose, mul_comm]) ?_
  grw [show ‖n.det‖₊ ≤ ‖∏ i, n (σ i) i‖₊ from l, nnnorm_prod, ← Equiv.prod_comp σ fun i => ‖z.form (γ i)‖₊, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod fun i _ => by simpa [d, Matrix.mul_apply, Algebra.smul_def] using sum_le_len z (m i) (γ (σ i))

theorem mul_canon_le (h : ξ 2 = 0) : ‖ξ 1‖₊ * canon z ≤ len z ![1, 0, 0] * len z ξ := by
  refine le_trans ?_ (mul_le_of_le_one_right' (len_self_le z))
  convert det_mul_canon_le z (.of ![![1, 0, 0], ξ, z.vec]) using 1
  · simp [Matrix.det_fin_three, h]
  · rw [Fin.prod_univ_three]; rfl

theorem exists_slopes (R) : ∃ S : Finset ℚ_[ℓ], ∀ z ∈ region Hs R, ∃ d ∈ S, len z ![1, 0, 0] * len z ![algebraMap _ _ d, 1, 0] = canon z := by
  classical
  obtain ⟨S, -, h⟩ := exists_forms R
  refine ⟨S.image fun a => -a 1 / a 0, fun z m => ?_⟩
  have p := len_pos z (ξ := ![1, 0, 0]) (by simp)
  obtain ⟨a, s, e⟩ := (Finset.le_sup_iff p).1 (h z m _).le
  replace e : len z ![1, 0, 0] ≤ ‖a 0‖₊ / ‖z.form a‖₊ := by simpa [Fin.sum_univ_three, nnnorm_smul] using e
  obtain ⟨n, o⟩ := div_ne_zero_iff.1 (p.trans_le e).ne'
  refine ⟨_, Finset.mem_image_of_mem _ s, le_antisymm ?_ (le_trans (by simp) (mul_canon_le z _ rfl))⟩
  rw [← le_div_iff₀' p, len_le_iff]
  intro b
  have k : ‖a 0 • ∑ i, b i • ![algebraMap _ Cl (-a 1 / a 0), 1, 0] i‖₊ ≤ canon z * (‖z.form a‖₊ * ‖z.form b‖₊ * ‖z.form (Pi.single 2 1)‖₊) := by
    convert det_le_canon (.of ![a, b, Pi.single 2 1]) z using 1
    · refine (congrArg (‖·‖₊) ?_).trans (nnnorm_algebraMap' Cl _)
      have : algebraMap _ Cl (a 0) ≠ 0 := by simpa using n
      simp [Matrix.det_fin_three, Fin.sum_univ_three, Algebra.smul_def]; field_simp; ring
    · rw [Fin.prod_univ_three]; rfl
  rw [div_mul_eq_mul_div, le_div_iff₀' p]
  grw [e, div_mul_eq_mul_div, ← nnnorm_smul, k]
  exact NNReal.div_le_of_le_mul (le_of_eq (by simp; ring))

theorem trop_affine {m : Vertex → ℝ} (h : ∀ u, ∃ q : ℚ, m u = q) (j : ι) : Trop fun z => affine m (z j) := fun R => by
  choose q e using h
  refine ⟨fun x => ∑ u ∈ (finite_hat R).toFinset, q u * x j u, ?_, fun z r => ?_⟩
  · induction (finite_hat R).toFinset using Finset.induction with
    | empty => simpa using IsPiecewiseLinear.smul (ι := ι) 0 .one
    | insert u S n k => simpa [n] using ((IsPiecewiseLinear.coord j u).smul (q u)).add k
  · simp only [← e]
    exact (pos (z j)).finsum_eq (fun u n => (finite_hat R).mem_toFinset.2 ⟨_, mem_region_pi.1 r j, n⟩) m

theorem trop_form (a) (j : ι) : Trop fun z => Real.logb ℓ ‖(z j).form a‖ := by
  simpa only [affine_form] using trop_affine (fun u => exists_rat_logb (u.pt.form a)) j

theorem trop_canon (j : ι) : Trop fun z => Real.logb ℓ (canon (z j)) := by
  obtain ⟨m, e⟩ := exists_canon_eq
  simpa [e, Real.logb_rpow real_pos one_lt_real.ne'] using (trop_affine (m := (m ·)) (fun u => ⟨m u, by simp⟩) j).neg

theorem trop_len_of {ξ : (ι → Hs) → Fin 3 → Cl} (n : ∀ z, ξ z ≠ 0) (o : ∀ (a : Fin 3 → ℚ_[ℓ]) y z, ∑ i, a i • ξ y i = 0 → ∑ i, a i • ξ z i = 0)
    (h : ∀ a : Fin 3 → ℚ_[ℓ], Trop fun z => Real.logb ℓ ‖∑ i, a i • ξ z i‖) (j) : Trop fun z => Real.logb ℓ (len (z j) (ξ z)) := fun R => by
  classical
  obtain ⟨S, -, e⟩ := exists_forms R
  obtain ⟨i, p⟩ := ne_iff.1 (n (Classical.arbitrary _))
  set T := {a ∈ insert (Pi.single i 1) S | ∀ z, ∑ i, a i • ξ z i ≠ 0}
  have t : T.Nonempty := ⟨_, Finset.mem_filter.2 ⟨Finset.mem_insert_self .., fun z e => p (by simpa [Pi.single_apply] using o _ _ _ e)⟩⟩
  set f := fun (a : Fin 3 → ℚ_[ℓ]) z => Real.logb ℓ ‖∑ i, a i • ξ z i‖ - Real.logb ℓ ‖(z j).form a‖
  obtain ⟨F, p, k⟩ := T.sup'_induction t f (p := Trop) (fun _ a _ b => a.sup b) (fun a _ => (h a).sub (trop_form a j)) R
  refine ⟨F, p, fun z r => ?_⟩
  have d {a} (m : a ∈ T) : 0 < ‖∑ i, a i • ξ z i‖₊ / ‖(z j).form a‖₊ ∧ f a z = Real.logb ℓ (‖∑ i, a i • ξ z i‖₊ / ‖(z j).form a‖₊ : ℝ≥0) := by
    have b := (Finset.mem_filter.1 m).2 z
    have c : a ≠ 0 := by rintro rfl; simp at b
    exact ⟨by simp [b, c], (Real.logb_div (by simpa) (by simpa)).symm⟩
  have q := len_pos (z j) (n z)
  obtain ⟨a, s, l⟩ := (Finset.le_sup_iff q).1 (e _ (mem_region_pi.1 r j) _).le
  have m : a ∈ T := Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem s, fun y e => by simp [o a y z e, q.ne'] at l⟩
  rw [← k z r, Finset.sup'_apply]
  exact le_antisymm (Finset.le_sup'_of_le _ m ((Real.logb_le_logb_of_le one_lt_real q l).trans (d m).2.ge))
    (Finset.sup'_le _ _ fun a m => (d m).2.trans_le (Real.logb_le_logb_of_le one_lt_real (d m).1 (NNReal.div_le_of_le_mul (sum_le_len ..))))

theorem trop_len (h : ξ ≠ 0) (j : ι) : Trop fun z => Real.logb ℓ (len (z j) ξ) :=
  trop_len_of (fun _ => h) (fun _ _ _ => id) (fun a => let ⟨q, e⟩ := exists_rat_logb (∑ i, a i • ξ i); e ▸ .const q) j

theorem trop_len_vec (i j : ι) : Trop fun z => Real.logb ℓ (len (z j) (z i).vec) :=
  trop_len_of (fun z e => (z i).vec_ne_zero 0 (congrFun e 0)) (by simp [← Hs.form_apply]) (trop_form · i) j

end SteinbergRankThree.Picard.Minors
