import Gln.GaussianModel.SteinbergForms.Local.RationalLines.RationalPeriodTubes
import Gln.GaussianModel.SteinbergForms.Local.AbsoluteValueTubes

noncomputable section
namespace SteinbergForms.Local
open SteinbergRankThree SteinbergRankThree.Half Filter Topology Set Matrix Function
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf SteinbergForms.Leaf.Roots
variable [SteinbergRankThree.Datum] {S : Type} {n : ℕ} {o : Fin n} {r δ : ℝ} {h : Matrix (Fin n) (Fin n) ℚ_[ℓ]}

def Keeps (o : Fin n) (h : Matrix (Fin n) (Fin n) ℚ_[ℓ]) : Prop := ∀ i ≠ o, h i o = 0

theorem Keeps.mul_apply (k : Keeps o h) (g : Matrix (Fin n) (Fin n) ℚ_[ℓ]) (i) : (g * h) i o = g i o * h o o := Fintype.sum_eq_single o fun j e => by simp [k j e]

theorem Keeps.mul {g} (a : Keeps o g) (k : Keeps o h) : Keeps o (g * h) := fun i e => by rw [k.mul_apply, a i e, zero_mul]

theorem Keeps.ne {b : GL (Fin n) ℚ_[ℓ]} (k : Keeps o b.1) : b.1 o o ≠ 0 := fun e => by simpa [e] using k.mul_apply b⁻¹.1 o

theorem Keeps.inv {b : GL (Fin n) ℚ_[ℓ]} (k : Keeps o b.1) : Keeps o b⁻¹.1 := fun i e => by simpa [e, k.ne] using k.mul_apply b⁻¹.1 i

variable (o r) in
def farSets (i : Fin n) : ℝ → Set (Roots ℂ_[ℓ]) := logSet (if i = o then r else 1)

theorem Keeps.normal (k : Keeps o h) (l : 1 ≤ r) (p : 0 < δ) : ∃ ε > 0, ∀ᶠ C in atTop, ∀ g, ∀ s ≥ 0,
    MapsTo (act h) (normal g (fun _ => unity) (farSets o r) ε (s + C)) (normal (h * g) (fun _ => unity) (farSets o r) δ s) := by
  obtain ⟨ε, e, H⟩ := exists_act_le h p
  have P (i) : 0 < if i = o then r else 1 := by positivity
  refine ⟨ε, e, ?_⟩
  filter_upwards [eventually_ge_atTop 0, eventually_all.2 fun i => eventually_all.2 fun j => eventually_shift (P i) ‖h i j‖] with C c L g s q x ⟨⟨v, a, b⟩, I⟩
  refine ⟨⟨v, a, fun i => ?_⟩, fun i => ?_⟩
  · refine le_of_eq_of_le (congrArg _ ?_) ((norm_le_pi_norm _ i).trans (H _ ((pi_norm_le_iff_of_nonneg e.le).2 b)))
    rw [← mulVec_mulVec, mulVec, dotProduct]; simp [act_apply, smul_sub, Finset.sum_smul, mul_smul]
  rw [farSets, mem_logSet, act_apply, map_sum]
  refine sum_le (p_rpow_pos _).le fun j _ => ?_
  by_cases z : h i j = 0
  · simp [z, (p_rpow_pos _).le]
  grw [map_smul, _root_.norm_smul, ← L i j s, show ‖log (x j)‖ ≤ _ from I j]
  refine mul_le_mul_of_nonneg_left (p_rpow_le.2 (neg_le_neg (div_le_div_of_nonneg_left (by positivity) (P j) ?_))) (norm_nonneg _)
  have := k i; clear * - this z l; grind

theorem isNormal_far (Y : Set S) {b : GL (Fin n) ℚ_[ℓ]} (k : Keeps o b.1) (l : 1 ≤ r) :
    IsNormal Y b.1 (fun _ _ => unity) (fun _ => farSets o r) fun _ => farTube b.1 o r := by
  let M : Mesh o 1 := { q := 1, q_ne := by simp, single := by simp [Pi.norm_single], W := Unit, v := 0, v_le := by simp, sep := by simp,
                        cover u l := ⟨(), fun i => by simpa using (norm_le_pi_norm u i).trans l⟩ }
  have N := M.isNormal (Y := Y) (d := fun _ _ => unity) (W := fun _ i => rootSet 1 (if i = o then r else 1)) (G := fun _ => farSets o r)
    fun i => axis_root one_ne_zero (by positivity)
  have E (s) : farTube b.1 o r s = act b.1 '' M.tube (fun _ => unity) (fun i => rootSet 1 (if i = o then r else 1)) s := by
    refine congrArg _ (Set.ext fun x => ?_)
    simp only [Mesh.tube, M, mem_ofPred, Pi.zero_apply, mulVec_zero, zero_smul, sub_zero, exists_const, rootSet, inv_one]
    rw [← and_forall_ne o (p := fun i => ‖x i 1 - 1‖ ≤ _)]; simp +contextual
  refine ⟨fun δ p => ?_, ?_⟩
  · obtain ⟨ε, e, H⟩ := k.normal l p
    refine Finer.trans (V := fun _ s => act b.1 '' normal 1 (fun _ => unity) (farSets o r) ε s) ?_ (H.mono fun C H _ _ s q => by simpa using (H 1 s q).image_subset)
    filter_upwards [N.le ε e] with C H y m s q using E _ ▸ image_mono (H y m s q)
  obtain ⟨δ, p, F⟩ := N.ge
  obtain ⟨ε, e, H⟩ := k.inv.normal l p
  refine ⟨ε, e, Finer.trans (V := fun _ s => act b⁻¹.1 ⁻¹' normal 1 (fun _ => unity) (farSets o r) δ s) (H.mono fun C H _ _ s q => b.inv_mul ▸ H b.1 s q) ?_⟩
  filter_upwards [F] with C H y m s q
  rw [E, image_act]; exact preimage_mono (H y m s q)

variable [NeZero n]

theorem Tame.transpose {Y : Set (Shtuka Cl n)} (t : Tame Y) : Tame (Shtuka.transpose '' Y) :=
  ⟨t.bdd.imp fun R => .imp_right fun b => forall_mem_image.2 fun z m => by simpa [pi_norm_le_iff_of_nonempty] using fun j i => (entry_le z i j).trans (b z m),
    by simpa using t.off⟩

theorem Tame.translate {Y : Set (Shtuka Cl n)} (t : Tame Y) (z : h.det ≠ 0) : Tame ((·.translate h) '' Y) := by
  have := (t.transpose.smul (b := hᵀ) (by simpa)).transpose
  rwa [image_image, image_image] at this

variable {Y : Set (Roots Cl)}

variable (o) in
theorem Off.tame (t : Off Y up) (z : h.det ≠ 0) : Tame ((fun y => (Shtuka.diag o y).translate h) '' Y) := by
  rw [← image_image (Shtuka.translate · h)]
  obtain ⟨R, l, b⟩ := t.bdd
  refine Tame.translate ⟨⟨_, max_lt l (unity : Roots Cl).norm_lt_one, forall_mem_image.2 fun y m => ?_⟩, by simpa only [forall_mem_image, Shtuka.base_diag] using t.off⟩ z
  have : ‖y‖ ≤ R := by simpa using b y m
  simp only [pi_norm_le_iff_of_nonempty, Shtuka.diag]; intros; split_ifs <;> simp [*]

variable (o) in
def diagRoots (y : Roots Cl) (i : Fin n) : Roots ℂ_[ℓ] := if i = o then up y else unity

variable (o r) in
def legSets (y : Roots ℂ_[ℓ]) (i : Fin n) : ℝ → Set (Roots ℂ_[ℓ]) := if i = o then legSet y r else logSet 1

omit [NeZero n] in
theorem up_entry (y : Roots Cl) (i j) : up (((Shtuka.diag o y).translate h).entry i j) = h i j • diagRoots o y i := by
  simp only [Shtuka.entry_translate, Shtuka.diag, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, diagRoots]; split <;> simp

theorem touch_diag {y : Roots Cl} (z : h.det • up y ≠ 0) (x) {ε δ} (p : 0 ≤ ε) : Touch ((Shtuka.diag o y).translate h) x ε δ ↔
    (∀ i ≠ o, ∀ j, ‖h o j‖ * ‖log (up y)‖ * ‖log (x i)‖ ≤ ε) ∧
      ∀ j, ‖h.adjugate j o‖ ^ (h.det • up y).size * (h.det • up y).leg (fn (unity : Roots ℂ_[ℓ])) ^ (n - 1) * (h.det • up y).leg (fn (x o)) ≤ δ := by
  refine and_congr ?_ (forall_congr' fun j => iff_of_eq (congrArg (· ≤ δ) ?_))
  · simp only [wedge, Shtuka.log, ← log_up, up_entry, diagRoots]
    refine ⟨fun H i e j => by simpa [e, _root_.norm_smul, mul_assoc] using H o i j, fun H i i' j => ?_⟩
    by_cases a : i = o <;> by_cases b : i' = o
    exacts [by simp [a, b, p], by simpa [a, b, _root_.norm_smul, mul_assoc] using H i' b j, by simpa [a, b, _root_.norm_smul, mul_assoc] using H i a j, by simp [a, b, p]]
  have M : ((Shtuka.diag o y).translate h).mat = Matrix.diagonal (fun i => fn (diagRoots o y i)) * (algebraMap ℚ_[ℓ] Curve).mapMatrix h := by
    ext i j; rw [Shtuka.mat, of_apply, ← fn_up, up_entry]; simp [Algebra.smul_def, mul_comm]
  have Z : (h.det • up y).leg (fn (up y)) = 0 := (leg_eq_zero z).2 ⟨_, (inv_smul_smul₀ (left_ne_zero_of_smul z) _).symm⟩
  rw [cofactorNumerator, M, adjugate_mul_distrib, ← mulVec_mulVec, ← RingHom.map_adjugate, adjugate_diagonal, Shtuka.base_translate, Shtuka.base_diag, mulVec, dotProduct,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ o), Valuation.map_add_supp]
  · rw [mulVec_diagonal, Finset.prod_eq_pow_card (b := fn (unity : Roots ℂ_[ℓ])) fun i m => by simp [diagRoots, Finset.ne_of_mem_erase m]]
    simp [leg_algebraMap z, mul_assoc]
  refine sum_mem fun i m => Ideal.mul_mem_left _ _ ?_
  rw [mulVec_diagonal]
  exact Ideal.mul_mem_right _ _ (Ideal.prod_mem _ (i := o) (by simpa using (Finset.ne_of_mem_erase m).symm) (by simpa [diagRoots] using Z))

theorem Off.isNormal (t : Off Y up) (z : h.det ≠ 0) {q : ℚ_[ℓ]} (zq : q ≠ 0) (p : 0 < r) :
    IsNormal Y h (diagRoots o) (fun y => legSets o (r * ‖q / h.det‖) (q • up y)) fun y => tube ((Shtuka.diag o y).translate h) r := by
  have T := t.tame o z
  have cl (y x δ) : Close ((Shtuka.diag o y).translate h) x δ ↔ ∃ v, ‖v‖ ≤ 1 ∧ ∀ i, ‖x i - (h *ᵥ v) i • diagRoots o y i‖ ≤ δ := by
    simp only [Close, pi_norm_le_iff_of_nonempty (x - _), Pi.sub_apply, columnCombination_apply, up_entry, mulVec, dotProduct, Finset.sum_smul, smul_smul, mul_comm]
  have d := t.smul z
  obtain ⟨e, e0, E, U⟩ := d.leg_unity
  refine ⟨fun δ o' => ?_, ?_⟩
  · obtain ⟨R, l, b⟩ := t.bdd
    obtain ⟨B, _, L⟩ := exists_log_le ℂ_[ℓ] l
    obtain ⟨c, c0, lg⟩ := t.off
    obtain ⟨j, -, J⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ j, h o j * h.adjugate j o ≠ 0 by simpa [← Matrix.mul_apply, mul_adjugate])
    obtain ⟨J1, J2⟩ : h o j ≠ 0 ∧ h.adjugate j o ≠ 0 := mul_ne_zero_iff.1 J
    obtain ⟨A, a0, a⟩ := d.scalar_le (h.adjugate j o)⁻¹
    obtain ⟨D, F, D0⟩ := (Eventually.and (d.finer (div_ne_zero zq z) p) (eventually_ge_atTop 0)).exists
    filter_upwards [T.close p o', exists_le_rpow (‖h o j‖ * c)⁻¹, (tendsto_atTop_add_const_right _ (-D) tendsto_id).eventually (eventually_shift p (A⁻¹ * e ^ (n - 1))⁻¹)]
      with C k k1 k2 y m s s0 x I
    obtain ⟨X1, X2⟩ := (touch_diag (d.ne m) x (p_rpow_pos _).le).1 I.2
    refine ⟨(cl ..).1 (k _ ⟨y, m, rfl⟩ x (antitone_tube _ p (by linarith) I)), fun i => ?_⟩
    unfold legSets; split_ifs with io
    · rw [← div_mul_cancel₀ q z, mul_smul, div_mul_cancel₀ q z, io]
      refine F y m s s0 (le_trans ?_ (k2 _))
      rw [le_inv_mul_iff₀ (by positivity), show s + D + (id C + -D) = s + C by simp [add_assoc]]
      have := a y m
      rw [norm_inv, Real.inv_rpow (norm_nonneg _), inv_le_comm₀ (by positivity) a0] at this
      grw [← X2 j, this, (U y m).1]
    · grw [mem_logSet, div_one, ← k1, le_inv_mul_iff₀ (by positivity), ← X1 i io j, lg y m]
  obtain ⟨δ, N, o'⟩ := (T.near.and self_mem_nhdsWithin).exists
  obtain ⟨R, l, b⟩ := t.bdd
  obtain ⟨B, _, L⟩ := exists_log_le ℂ_[ℓ] l
  choose A A0 a using fun j => d.scalar_le (h.adjugate j o)
  obtain ⟨D, k2, D0⟩ := ((eventually_all.2 fun j => eventually_shift p (A j * E ^ (n - 1))).and (eventually_ge_atTop 0)).exists
  refine ⟨δ, o', ?_⟩
  filter_upwards [eventually_all.2 fun j => exists_le_rpow (‖h o j‖ * B),
    (tendsto_atTop_add_const_right _ (-D) tendsto_id).eventually ((t.smul zq).finer (r := r * ‖q / h.det‖) (div_ne_zero z zq) (mul_pos p (norm_pos_iff.2 (div_ne_zero zq z))))] with C k1 F y m s s0 x I
  refine ⟨N _ ⟨y, m, rfl⟩ x ((cl ..).2 I.1), (touch_diag (d.ne m) x (p_rpow_pos _).le).2 ⟨fun i io j => ?_, fun j => ?_⟩⟩
  · have : ‖log (x i)‖ ≤ (ℓ : ℝ) ^ (-(s + C)) := by simpa [legSets, io, logSet] using I.2 i
    grw [← k1 j, L _ (b y m), this]
  have := @F y m (s + D) (by positivity) (x o) (by simpa [legSets, add_assoc] using I.2 o)
  simp only [smul_smul, div_mul_cancel₀ _ zq, mul_assoc, ← norm_mul, div_mul_div_cancel₀ z, div_self zq, norm_one, mul_one, legSet, mem_ofPred] at this
  have _ := A0 j
  have _ := e0.trans_le ((U y m).1.trans (U y m).2)
  grw [← k2 j, a j y m, (U y m).2, this]

end SteinbergForms.Local
