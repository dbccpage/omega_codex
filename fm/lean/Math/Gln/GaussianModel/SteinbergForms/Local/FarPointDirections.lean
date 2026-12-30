import Gln.GaussianModel.SteinbergForms.Local.RationalLines.LevelTubes

noncomputable section
namespace SteinbergForms.Local
open SteinbergRankThree SteinbergRankThree.Half Filter Topology Set Matrix Function
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf SteinbergForms.Leaf.Roots
variable [SteinbergRankThree.Datum] {S : Type} {n : ℕ} {o : Fin n} {r t C : ℝ} {B : GL (Fin n) ℚ_[ℓ]} {x : Pt (Fin n)}

variable (n) in
def integral : Subgroup (GL (Fin n) ℚ_[ℓ]) := Submonoid.units
  { carrier := {b | ∀ i j, ‖b i j‖ ≤ 1}
    one_mem' i j := by rw [one_apply]; split <;> simp
    mul_mem' a b i j := by rw [Matrix.mul_apply]; exact sum_le zero_le_one fun k _ => by grw [norm_mul, a i k, b k j, mul_one] }

theorem mem_integral : B ∈ integral n ↔ (∀ i j, ‖B.1 i j‖ ≤ 1) ∧ ∀ i j, ‖B⁻¹.1 i j‖ ≤ 1 := .rfl

theorem isOpen_integral : IsOpen (integral n : Set (GL (Fin n) ℚ_[ℓ])) := Submonoid.isOpen_units <| by
  convert isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (IsUltrametricDist.isOpen_closedBall (0 : ℚ_[ℓ]) one_ne_zero).preimage (continuous_id.matrix_elem (m := Fin n) (n := Fin n) i j)
  ext; simp

theorem mulVec_le {b : Matrix (Fin n) (Fin n) ℚ_[ℓ]} (h : ∀ i j, ‖b i j‖ ≤ 1) (v) : ‖b *ᵥ v‖ ≤ ‖v‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
  rw [mulVec, dotProduct]; exact sum_le (norm_nonneg _) fun j _ => by grw [norm_mul, h, one_mul, norm_le_pi_norm]

theorem norm_det_integral (h : B ∈ integral n) : ‖B.1.det‖ = 1 := by
  have k {b : Matrix (Fin n) (Fin n) ℚ_[ℓ]} (h : ∀ i j, ‖b i j‖ ≤ 1) : ‖b.det‖ ≤ 1 :=
    (congrArg norm (PadicInt.Coe.ringHom.map_det (.of fun i j => ⟨_, h i j⟩))).ge.trans (PadicInt.norm_le_one _)
  have : ‖B.1.det‖ * ‖B⁻¹.1.det‖ = 1 := by rw [← norm_mul, ← det_mul, B.mul_inv]; simp
  exact (k h.1).antisymm (this.ge.trans (mul_le_of_le_one_right (norm_nonneg _) (k h.2)))

variable (o) in
theorem exists_integral (B : GL (Fin n) ℚ_[ℓ]) {α : Fin n → ℚ_[ℓ]} (z : α ≠ 0) : ∃ k ∈ integral n, ∃ c ≠ 0, ∀ i, α i = c * (B * k).1 i o := by
  have : Nonempty (Fin n) := ⟨o⟩
  obtain ⟨v, rfl⟩ := mulVec_surjective_iff_isUnit.2 B.isUnit α
  obtain ⟨j, l⟩ := Finite.exists_max (‖v ·‖)
  have p : v j ≠ 0 := fun e => z (by simp [show v = 0 from funext (by simpa [e] using l)])
  let w (i) : ℤ_[ℓ] := ⟨v i / v j, by simpa using div_le_one_of_le₀ (l i) (norm_nonneg _)⟩
  obtain ⟨k, e⟩ : IsUnit ((updateCol 1 j w).submatrix id (Equiv.swap o j)) := by
    rw [isUnit_iff_isUnit_det, det_permute', ← cramer_apply, cramer_one, Module.End.one_apply, show w j = 1 from Subtype.ext (div_self p), mul_one]
    exact (Units.isUnit _).map (Int.castRingHom _)
  refine ⟨.map PadicInt.Coe.ringHom k, ⟨fun _ _ => PadicInt.norm_le_one _, fun _ _ => PadicInt.norm_le_one _⟩, _, p, fun i => ?_⟩
  rw [Units.val_mul, Matrix.mul_apply, Finset.mul_sum, mulVec, dotProduct]
  refine Fintype.sum_congr _ _ fun a => ?_
  change _ = _ * (_ * (k.1 a o : ℚ_[ℓ])); rw [e, submatrix_apply, Equiv.swap_apply_left, updateCol_self]
  change _ = _ * (_ * (v a / v j)); field_simp

def dirTube (B : GL (Fin n) ℚ_[ℓ]) (α : Fin n → ℂ_[ℓ]) (r s : ℝ) : Set (Pt (Fin n)) :=
  {x | (∀ i, ‖act B⁻¹.1 x i 1 - 1‖ ≤ (ℓ : ℝ) ^ (-(s / r))) ∧ ∀ i j, ‖α i * log (x j) - α j * log (x i)‖ ≤ (ℓ : ℝ) ^ (-s)}

theorem dirTube_mul {k} (h : k ∈ integral n) : dirTube (B * k) = dirTube B := by
  have H {b : Matrix (Fin n) (Fin n) ℚ_[ℓ]} (h : ∀ i j, ‖b i j‖ ≤ 1) {x : Pt (Fin n)} {t} (l : ∀ i, ‖x i 1 - 1‖ ≤ t) (i) : ‖act b x i 1 - 1‖ ≤ t := by
    simpa [act_apply] using prod_sub_le .univ (f := fun j => x j (b i j)) (g := 1) ((norm_nonneg _).trans (l i)) (by simp) (by simp)
      fun j => (apply_le _ (by simpa using h i j)).trans (l j)
  ext α r s x
  refine and_congr_left' ?_
  rw [_root_.mul_inv_rev, Units.val_mul, act_mul]
  exact ⟨fun l => by simpa only [act_act_inv] using H (mem_integral.1 h).1 l, H h.2⟩

theorem eventually_log_act (b : Matrix (Fin n) (Fin n) ℚ_[ℓ]) (p : 0 < r) : ∀ᶠ C in atTop, ∀ s (x : Pt (Fin n)),
    (∀ i, ‖log (x i)‖ ≤ (ℓ : ℝ) ^ (-((s + C) / r))) → ∀ i, ‖log (act b x i)‖ ≤ (ℓ : ℝ) ^ (-(s / r)) := by
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => eventually_shift p ‖b i j‖] with C L s x l i
  rw [act_apply, map_sum]; exact sum_le (p_rpow_pos _).le fun j _ => by grw [map_smul, _root_.norm_smul, l, L]

theorem log_le_of_apply {x : Roots ℂ_[ℓ]} (h : ‖x 1 - 1‖ ≤ t) (l : t ≤ (ℓ : ℝ)⁻¹ / 2) : ‖log x‖ ≤ t := (norm_log (by linarith [inv_p_pos])).trans_le h

theorem dirTube_finer {α : Fin n → ℚ_[ℓ]} {c} (z : c ≠ 0) (e : ∀ i, α i = c * B.1 i o) (l : 1 ≤ r) : ∀ᶠ C in atTop, ∀ s ≥ 0,
    dirTube B (algebraMap _ _ <| α ·) r (s + C) ⊆ farTube B.1 o r s ∧ farTube B.1 o r (s + C) ⊆ dirTube B (algebraMap _ _ <| α ·) r s := by
  have p := one_pos.trans_le l
  filter_upwards [eventually_ge_atTop 0, eventually_tiny p (half_pos inv_p_pos),
    eventually_all.2 fun i : Fin n × Fin n × Fin n => exists_le_rpow ‖c⁻¹ * B⁻¹.1 o i.2.1 * B⁻¹.1 i.1 i.2.2‖,
    eventually_all.2 fun i : Fin n × Fin n × Fin n => exists_le_rpow ‖α i.1 * B.1 i.2.1 i.2.2 - α i.2.1 * B.1 i.1 i.2.2‖] with C q T L M s m
  have a : (ℓ : ℝ) ^ (-((s + C) / r)) ≤ (ℓ : ℝ) ^ (-(s / r)) := by simpa [div_le_div_iff_of_pos_right p]
  refine ⟨fun x i => ⟨act B⁻¹.1 x, ⟨(i.1 o).trans a, fun k ne => ?_⟩, act_act_inv ..⟩, ?_⟩
  · have E (k) : ∑ i, B⁻¹.1 k i * α i = c * (1 : Matrix _ _ ℚ_[ℓ]) k o := by simp only [← B.inv_mul, Matrix.mul_apply, e, Finset.mul_sum, mul_left_comm]
    have : ∑ i, ∑ j, (c⁻¹ * B⁻¹.1 o i * B⁻¹.1 k j) • (algebraMap _ _ (α i) * log (x j) - algebraMap _ _ (α j) * log (x i)) =
        c⁻¹ • ((∑ i, B⁻¹.1 o i * α i) • log (act B⁻¹.1 x k) - (∑ i, B⁻¹.1 k i * α i) • log (act B⁻¹.1 x o)) := by
      simp only [act_apply, map_sum, map_smul, Finset.sum_smul_sum, ← Algebra.smul_def]
      rw [Finset.sum_comm (f := fun i j => (B⁻¹.1 k i * α i) • _)]; simp only [← Finset.sum_sub_distrib, Finset.smul_sum]
      exact Fintype.sum_congr _ _ fun _ => Fintype.sum_congr _ _ fun _ => by module
    rw [E, E, one_apply_eq, one_apply_ne ne, mul_zero, zero_smul, sub_zero, mul_one, inv_smul_smul₀ z] at this
    rw [← norm_log (by linarith [inv_p_pos, T s m, i.1 k]), ← this]
    exact sum_le (p_rpow_pos _).le fun a _ => sum_le (p_rpow_pos _).le fun b _ => by grw [_root_.norm_smul, i.2]; exact L (k, a, b) s
  rintro _ ⟨x, ⟨i, j⟩, rfl⟩
  have b : (ℓ : ℝ) ^ (-(s + C)) ≤ (ℓ : ℝ) ^ (-((s + C) / r)) := p_rpow_le.2 (neg_le_neg (div_le_self (by positivity) l))
  refine ⟨fun k => le_trans ?_ a, fun u v => ?_⟩
  · rw [act_inv_act]; obtain rfl | e := eq_or_ne k o; exacts [i, (j k e).trans b]
  simp only [act_apply, map_sum, map_smul, ← Algebra.smul_def, Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib, ← sub_smul]
  refine sum_le (p_rpow_pos _).le fun k _ => ?_
  obtain rfl | ne := eq_or_ne k o
  · simp [e, mul_right_comm c, (p_rpow_pos _).le]
  · grw [_root_.norm_smul, log_le_of_apply (j k ne) (b.trans (T s m))]; exact M (u, v, k) s

theorem steady_dir (Y : Set S) (B : GL (Fin n) ℚ_[ℓ]) (α : S → Fin n → ℂ_[ℓ]) (p : 0 < r) (l : r ≤ C) : Steady Y C fun y => dirTube B (α y) r where
  anti _ _ s t l x m := ⟨fun i => (m.1 i).trans (by simpa [div_le_div_iff_of_pos_right p]), fun i j => (m.2 i j).trans (by simpa)⟩
  bdd _ _ := (exists_act_bdd B.1 inv_p_lt).imp fun _ => .imp_right fun h x m =>
    act_act_inv B x ▸ h _ ((pi_norm_le_iff_of_nonneg inv_p_pos.le).2 fun i => le_of_apply_le ((one_le_div p).2 l) (m.1 i))
  periodic _ := by
    filter_upwards [eventually_level 1, eventually_all.2 fun i => eventually_all.2 fun j => eventually_level (B⁻¹.1 i j)] with k a b _ _ s _ x m y e
    have this (i) : log (y i) = log (x i) := sub_eq_zero.1 ((map_sub ..).symm.trans (log_of_eq_one (by simp [apply_eq_of_coordAt e a])))
    simpa only [dirTube, mem_ofPred, this, act_apply, Roots.sum_apply, Roots.smul_apply, mul_one, apply_eq_of_coordAt e (b ..)] using m

theorem saturated_of_onto {α : Type} {Y : Set S} {u : α → S → Cl} (l : ∀ a, ∀ y ∈ Y, ‖u a y‖ ≤ 1) (h : ∀ w : α → Cl, (∀ a, ‖w a‖ ≤ 1) → ∃ y ∈ Y, ∀ a, u a y = w a) :
    Saturated Y u := ⟨l, fun _ _ p => ⟨∅, by simp, fun w l _ => (h w l).imp fun _ => .imp_right fun e => by simp [e, p.le]⟩⟩

variable (n) in
theorem saturated_cube : Saturated {w : Fin n → Cl | ∀ i, ‖w i‖ ≤ 1} fun i w => w i := saturated_of_onto (fun i _ m => m i) fun w l => ⟨w, l, fun _ => rfl⟩

theorem isCut_dir (B : GL (Fin n) ℚ_[ℓ]) (o) (c : ℂ_[ℓ]) (l : 1 ≤ r) :
    ∀ᶠ C in atTop, IsCut {w : Fin n → Cl | ∀ i, ‖w i‖ ≤ 1} (fun i w => w i) (fun w => dirTube B (update (fun i => c * toC (w i)) o 1) r) C := by
  have p := one_pos.trans_le l
  have ip := inv_p_pos
  have sq : (ℓ : ℝ)⁻¹ ^ 2 < (ℓ : ℝ)⁻¹ := pow_lt_self_of_lt_one₀ ip inv_p_lt one_lt_two
  obtain ⟨R, R1, bd⟩ := exists_act_bdd B.1 inv_p_lt
  obtain ⟨D, D0, d1, d2, d3, d4⟩ := ((eventually_ge_atTop 0).and ((eventually_shift p (max ‖c‖ 1)).and ((eventually_log_act B⁻¹.1 p).and
    ((exists_le_rpow (max ‖c‖ 1)).and (eventually_tiny p (half_pos (pow_pos ip 2))))))).exists
  filter_upwards [eventually_ge_atTop (3 * D), eventually_log_act B.1 p] with C big L
  refine ⟨fun i z => ‖if i = o then log (z.2 o) else log (z.2 i) - c * toC (z.1 i) * log (z.2 o)‖, fun i => if i = o then r⁻¹ else 1, Fin n, inferInstance,
    fun i z => ‖(act B⁻¹.1 z.2 i 1 - 1) * ((ℓ : ℂ_[ℓ]) ^ 2)⁻¹‖, fun i => ⟨fun T l => isAbs_norm ?_, by positivity⟩, fun i T l => isAbs_norm ?_, R, R1, fun w m s k x => ?_⟩
  · by_cases e : i = o <;> simp only [e, ite_true, ite_false]
    · exact limits.log (family_snd l o)
    · exact limits.sub (limits.log (family_snd l i)) (limits.mul (limits.mul (limits.const c) ((saturated_cube n).gen_mem i)) (limits.log (family_snd l o)))
  · simp only [act_apply]; exact limits.mul (limits.sub (limits.apply (family_sum fun j => (family_snd l j).smul _) 1) (limits.const 1)) (limits.const _)
  have φ (a : ℂ_[ℓ]) : ‖a * ((ℓ : ℂ_[ℓ]) ^ 2)⁻¹‖ = ‖a‖ / (ℓ : ℝ)⁻¹ ^ 2 := by rw [norm_mul, norm_inv, norm_pow, norm_p]; rfl
  have tiny {t} (h : D ≤ t) : (ℓ : ℝ) ^ (-(t / r)) < (ℓ : ℝ)⁻¹ ^ 2 := sub_add_cancel t D ▸ (d4 _ (sub_nonneg.2 h)).trans_lt (half_lt_self (by positivity))
  simp only [φ, div_le_one (pow_pos ip 2), div_lt_one (pow_pos ip 2)]
  refine ⟨fun I => ?_, fun F E => ?_⟩
  · have a (i) := (I.1 i).trans_lt (tiny (by linarith))
    refine ⟨fun i => (a i).le, fun i => ?_⟩
    split_ifs with e
    · simpa only [act_act_inv, inv_mul_eq_div] using L s _ (fun i => (norm_log ((a i).trans sq)).trans_le (I.1 i)) o
    · simpa [e] using (I.2 o i).trans (p_rpow_le.2 (show _ ≤ -s by linarith))
  have N (i) : ‖update (fun i => c * toC (w i)) o 1 i‖ ≤ max ‖c‖ 1 := by rw [update_apply]; split; exacts [by simp, by grw [norm_mul, norm_toC, m i]; simp]
  have Z (i) : ‖log (x i) - update (fun i => c * toC (w i)) o 1 i * log (x o)‖ ≤ (ℓ : ℝ) ^ (-s) := by by_cases e : i = o; exacts [by simp [e, (p_rpow_pos _).le], by simpa [e] using E i]
  have O : ‖log (x o)‖ ≤ (ℓ : ℝ) ^ (-(s / r)) := by simpa [inv_mul_eq_div] using E o
  generalize update (fun i => c * toC (w i)) o 1 = α at N Z ⊢
  have X (i) := (norm_log ((F i).trans_lt sq)).ge.trans (d2 (s - D - D) x (fun i => by
    grw [← d1, sub_add_cancel, sub_add_cancel, ← sub_add_cancel (log (x i)) (α i * log (x o))]
    exact add_le (by grw [Z, ← le_max_right, one_mul, p_rpow_le, div_le_self (by linarith) l]) (norm_mul_le_of_le (N i) O)) i)
  refine ⟨⟨fun i => (X i).trans (p_rpow_le.2 (neg_le_neg (div_le_div_of_nonneg_right (by linarith) p.le))), fun i j => ?_⟩,
    act_act_inv B x ▸ bd _ ((pi_norm_le_iff_of_nonneg ip.le).2 fun i => by simpa only [one_smul] using (apply_le_iff le_rfl).1 ((F i).trans sq.le)),
    fun i => (X i).trans_lt (tiny (by linarith))⟩
  grw [show α i * log (x j) - α j * log (x i) = α i * (log (x j) - α j * log (x o)) - α j * (log (x i) - α i * log (x o)) by ring,
    sub_le (norm_mul_le_of_le (N i) (Z j)) (norm_mul_le_of_le (N j) (Z i)), ← sub_add_cancel s D, d3, p_rpow_le]; linarith

end SteinbergForms.Local
