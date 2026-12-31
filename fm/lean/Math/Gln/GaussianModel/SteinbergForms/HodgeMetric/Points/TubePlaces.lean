import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.BumpFunctions

noncomputable section

namespace SteinbergForms.Cover.Points

open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Leaf Filter Topology Matrix
open Leaf.Roots (log unity fn)
open scoped NNReal MatrixGroups

variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {J : Finset ℕ} {j : ℕ} {z : Pt n} {k : SL(n, ℚ_[ℓ])} {v : Fin n → ℚ_[ℓ]}

theorem exists_proper {r c : ℝ} (l : r < 1) (p : 0 < c) :
    ∃ C : Set SL(n, ℚ_[ℓ]), IsCompact C ∧ ∀ γ (z : Pt n), c ≤ ‖z.base‖ → ‖z.entry‖ ≤ r → ‖(γ • z).entry‖ ≤ r → γ ∈ C := by
  obtain ⟨ε, e, h⟩ := Shtuka.exists_le_site Cl n l p
  obtain ⟨b, _, u⟩ := exists_leg_le one_pos 1 l
  obtain ⟨a, s, o⟩ := (((((b • unity : Roots ℂ_[ℓ]).continuous_smul.norm.tendsto' 0 0 (by simp)).eventually_lt_const e).filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  refine ⟨_, SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage (isCompact_closedBall (0 : ℚ_[ℓ]) (1 / ‖a‖)).matrix, fun γ z c x y i j => ?_⟩
  rw [mem_closedBall_zero_iff, le_div_iff₀' (norm_pos_iff.2 o), ← norm_mul]
  refine (norm_le_pi_norm (a • γ.1 i) j).trans (le_of_not_ge fun k => s.not_ge ((h z x c _ k).trans ((pi_norm_le_iff_of_nonempty _).2 fun t => ?_)))
  rw [← Roots.norm_up, map_smul, Pi.smul_apply, map_smul]
  exact smul_mono (u _ unity (by simp) ((Roots.norm_up _).trans_le (((norm_le_pi_norm _ t).trans (norm_le_pi_norm (γ • z).entry i)).trans y))).1 a

variable (z j) in
def sites : AddSubmonoid (Fin n → ℚ_[ℓ]) where
  carrier := {v | ∀ l, ‖z.site v l‖₊ ^ 2 ≤ edge j z.base}
  zero_mem' := by simp
  add_mem' a b l := by grw [map_add, Pi.add_apply, IsUltrametricDist.nnnorm_add_le_max, (pow_left_mono 2).map_max]; exact max_le (a l) (b l)

theorem mem_sites : v ∈ z.lattice j ↔ v ∈ sites j z := site_pow_le two_ne_zero v

theorem smul_sites {c : ℚ_[ℓ]} (l : ‖c‖ ≤ 1) (h : v ∈ sites j z) : c • v ∈ sites j z := fun t => le_trans (pow_le_pow_left' (by
  obtain rfl | o := eq_or_ne c 0; · simp
  rw [map_smul, ← NNReal.coe_le_coe]
  exact (Roots.norm_smul o _).trans_le (Real.rpow_le_self_of_le_one (norm_nonneg _) (Roots.norm_lt_one _).le ((one_le_inv₀ (by simpa)).2 l))) 2) (h t)

theorem placed_iff : Placed J (k • z) ↔ ∀ j ∈ J, z ∈ Shtuka.tube Cl n j ∧ ∀ i, step j i • k.1 i ∈ sites j z := by
  simp only [Placed, Shtuka.sl_smul_mem_tube, base_sl_smul]; simp [sites, Shtuka.sl_smul, Shtuka.entry_smul]

variable (n J) in
def keeps : Submonoid SL(n, ℚ_[ℓ]) where
  carrier := {k | ∀ j ∈ J, ∀ i l, ‖step j i * k.1 i l‖ ≤ ‖step j l‖}
  one_mem' j _ i l := by by_cases h : i = l <;> simp [h]
  mul_mem' {a b} u v j m i l := by
    rw [show (a * b).1 i l = ∑ t, a.1 i t * b.1 t l from rfl, Finset.mul_sum]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun t _ => by grw [← mul_assoc, norm_mul, u j m, ← norm_mul, v j m]

variable (n J) in
def level : Subgroup SL(n, ℚ_[ℓ]) where
  carrier := {k | k ∈ keeps n J ∧ k⁻¹ ∈ keeps n J}
  one_mem' := by simp
  mul_mem' a b := ⟨mul_mem a.1 b.1, by simpa using mul_mem b.2 a.2⟩
  inv_mem' a := by simpa using a.symm

@[simp] theorem step_ne (i : Fin n) : step j i ≠ 0 := by unfold step; split <;> simp

theorem isOpen_level : IsOpen (level n J : Set SL(n, ℚ_[ℓ])) := by
  have : ∀ᶠ k in 𝓝 1, k ∈ keeps n J := (eventually_all_finset J).2 fun j m => eventually_all.2 fun i => eventually_all.2 fun l => by
    simpa only [mem_closedBall_zero_iff] using! ((continuous_subtype_val.matrix_elem i l).const_mul (step j i)).continuousAt.eventually_mem
      ((IsUltrametricDist.isOpen_closedBall 0 (norm_ne_zero_iff.2 (step_ne l))).mem_nhds (mem_closedBall_zero_iff.2 ((keeps n J).one_mem j m i l)))
  exact Subgroup.isOpen_of_mem_nhds _ (this.and (inv_mem_nhds_one _ this))

theorem Placed.single (h : Placed J z) (m : j ∈ J) (i) : Pi.single i (step j i) ∈ sites j z := fun l => by simpa only [site_single] using (h j m).2 i l

theorem Placed.smul (h : Placed J z) (m : k ∈ level n J) : Placed J (k • z) := placed_iff.2 fun j a => ⟨(h j a).1, fun i => by
  convert sum_mem (t := .univ) fun l _ => smul_sites (c := step j i * k.1 i l / step j l) (by grw [norm_div, m.1 j a, div_self_le_one]) (h.single a l)
  ext; simp [Pi.single_apply]⟩

theorem Placed.entry_le (h : Placed J z) (ne : J.Nonempty) : ‖z.entry‖ ≤ radius := ne.elim fun j m =>
  entry_le_radius (mem_tube_iff.1 (h j m).1).1 fun i l => (pow_le_pow_right_of_le_one' (a := ‖_‖₊) (Roots.norm_lt_one _).le (by simp)).trans ((h j m).2 i l)

variable (big : (10 * n) ^ 6 ≤ ℓ)
include big

theorem det_le (m : z ∈ Shtuka.tube Cl n j) {b : Matrix (Fin n) (Fin n) ℚ_[ℓ]} (h : ∀ i, b i ∈ sites j z) : ‖b.det‖ ≤ ℓ ^ j := by
  obtain ⟨a, d, e⟩ := Shtuka.exists_lattice big m
  obtain ⟨u, rfl⟩ : ∃ u, u * a = b := ⟨_, nonsing_inv_mul_cancel_right a b (.mk0 _ (norm_ne_zero_iff.1 (by simp [d])))⟩
  rw [det_mul, norm_mul, d, det_apply]
  refine mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_)
  rw [norm_units_zsmul, ← coe_nnnorm, nnnorm_prod]
  exact NNReal.coe_le_one.2 (Finset.prod_le_one fun i _ => (norm_le_pi_norm _ i).trans ((e (u (σ i))).1 (mem_sites.2 (h _))))

theorem Placed.mem_level (h : Placed J z) (a : Placed J (k • z)) : k ∈ level n J := by
  have {z : Pt n} {k} (h : Placed J z) (a : Placed J (k • z)) : k ∈ keeps n J := fun j m i l => by
    have := det_le big (h j m).1 (b := (diagonal (step j)).updateRow l (∑ t, (step j i * k.1 i t / step j t) • diagonal (step j) t)) fun t => by
      obtain rfl | o := eq_or_ne t l
      · convert (placed_iff.1 a j m).2 i; ext; simp [diagonal_apply]
      convert h.single m t; ext; simp [o, diagonal_apply, Pi.single_apply, eq_comm]
    rwa [det_updateRow_sum, norm_smul, show ‖(diagonal (step (n := n) j)).det‖ = ℓ ^ j by simp [step], mul_le_iff_le_one_left (pow_pos ell_gt_zero _),
      norm_div, div_le_one (by simp)] at this
  exact ⟨this h a, this a (by simpa)⟩

theorem exists_placed (h : ∀ j ∈ J, z ∈ Shtuka.tube Cl n j) : ∃ k : SL(n, ℚ_[ℓ]), Placed J (k • z) := by
  obtain rfl | ne := J.eq_empty_or_nonempty; · simp [Placed]
  obtain ⟨j, m, least⟩ := J.exists_min_image id ne
  have L := ell_gt_zero
  have two (i) (k : i ∈ J) : i = j ∨ i = j + 1 := by
    have : (i : ℝ) < j + 2 := by linarith [abs_le.1 (h i k).2.1, abs_le.1 (h j m).2.1]
    have u : j ≤ i := least i k
    norm_cast at this; omega
  obtain ⟨a, d, r, i, top⟩ : ∃ a : Matrix (Fin n) (Fin n) ℚ_[ℓ], ‖a.det‖ = ℓ ^ j ∧ (∀ i, a i ∈ sites j z) ∧
      ∃ i, j + 1 ∈ J → ∀ c : ℚ_[ℓ], ‖c‖ ≤ ℓ → c • a i ∈ sites (j + 1) z := by
    obtain ⟨a, d, e⟩ := Shtuka.exists_lattice big (h j m)
    have row {a : Matrix (Fin n) (Fin n) ℚ_[ℓ]} {j} (e : ∀ s, s ᵥ* a ∈ z.lattice j ↔ ‖s‖ ≤ 1) (i) : a i ∈ sites j z := by
      simpa [Pi.norm_single, mem_sites] using! e (Pi.single i 1)
    by_cases m' : j + 1 ∈ J; swap; · exact ⟨a, d, row e, 0, (absurd · m')⟩
    obtain ⟨b, d', e'⟩ := Shtuka.exists_lattice big (h _ m')
    obtain ⟨t, out⟩ := not_forall.1 (mt (det_le big (h j m)) (d' ▸ pow_lt_pow_right₀ ell_gt j.lt_succ_self).not_ge)
    obtain ⟨s, q⟩ := vecMul_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det a).2 (.mk0 _ (norm_ne_zero_iff.1 (by simp [d])))) (b t)
    obtain ⟨i, M⟩ := Finite.exists_max (‖s ·‖)
    beta_reduce at q M
    have l : ℓ ≤ ‖s i‖ := not_lt.1 fun l => out (mem_sites.1 <| q ▸ (e s).2 ((pi_norm_le_iff_of_nonempty _).2 fun _ => (M _).trans (by
      simpa using (Padic.norm_le_pow_iff_norm_lt_pow_add_one (s i) 0).2 (by simpa))))
    refine ⟨a.updateRow i (∑ t, (s t / s i) • a t), by rwa [det_updateRow_sum, div_self (norm_pos_iff.1 (L.trans_le l)), one_smul], fun t => ?_, i, fun _ c u => ?_⟩
    · obtain rfl | o := eq_or_ne t i
      exacts [by rw [updateRow_self]; exact sum_mem fun k _ => smul_sites (by grw [norm_div, M k, div_self_le_one]) (row e k), by simpa [o] using row e t]
    convert smul_sites (c := c / s i) (by grw [norm_div, u, l, div_self_le_one]) (row e' t) using 1
    simp only [← q, updateRow_self, vecMul_eq_sum, Finset.smul_sum, smul_smul, mul_comm_div]
  have d' : ‖(a.submatrix (Equiv.swap 0 i) id).det‖ = ℓ ^ j := by rwa [det_permute, ← zsmul_eq_mul, ← Units.smul_def, norm_units_zsmul]
  refine ⟨⟨diagonal (fun t => if t = 0 then (a.submatrix (Equiv.swap 0 i) id).det⁻¹ else 1) * a.submatrix (Equiv.swap 0 i) id,
    by simpa using inv_mul_cancel₀ (norm_ne_zero_iff.1 (d'.trans_ne (by simp)))⟩, placed_iff.2 fun j' m' => ⟨h j' m', fun t => ?_⟩⟩
  rw [show Subtype.val (⟨diagonal _ * _, _⟩ : SL(n, ℚ_[ℓ])) t = (if t = 0 then (a.submatrix (Equiv.swap 0 i) id).det⁻¹ else 1) • a (Equiv.swap 0 i t) from
    funext fun _ => diagonal_mul .., step]
  split_ifs with o; swap; · simpa using mem_sites.1 (z.lattice_mono (least _ m') (mem_sites.2 (r _)))
  rw [o, Equiv.swap_apply_left, smul_smul]
  obtain rfl | rfl := two j' m'
  exacts [smul_sites (by simp [d']) (r i), top m' _ (by simp [d', pow_succ'])]

end SteinbergForms.Cover.Points
