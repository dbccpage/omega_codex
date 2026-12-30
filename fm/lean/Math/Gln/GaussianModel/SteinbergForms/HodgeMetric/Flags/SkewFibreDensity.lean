import Gln.GaussianModel.SteinbergForms.HodgeMetric.Flags.RemezNorms

noncomputable section

namespace SteinbergForms.Cover.Flags
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Divisor (deg)
open scoped MatrixGroups
open scoped Matrix NNReal

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {G : Type} [Group G] (T : Y.Toric G)
  {b : SL(n, ℚ_[ℓ])} {r : Fin 2 → Fin n → ℝ} {D : Divisor n} {L : ℕ} {δ : ℝ}

theorem inv_mem_near (h : b ∈ near n L) : b⁻¹ ∈ near n L := fun k i j => by
  have := h (1 - k) j i
  fin_cases k <;> simpa [Wall.mat, Matrix.one_apply, eq_comm (a := i), -Matrix.SpecialLinearGroup.coe_inv] using this

theorem gauss_le (h : b ∈ near n L) (p : 0 ≤ r) : ToricMetricLe T 1 0 b r :=
  le_of_entries T b⁻¹ (by simp) fun k i j _ => ⟨0, norm_entry (inv_mem_near h) k j i, by simpa using p k j⟩

variable [n.AtLeastTwo]

variable (n) in
def poleFixingMatrices : Submonoid SL(n, ℚ_[ℓ]) := near n 0 ⊓ ⨅ k, MulAction.stabilizerSubmonoid _ (Wall.pole n k)

theorem mem_fixers : b ∈ poleFixingMatrices n ↔ b ∈ near n 0 ∧ ∀ k, b • Wall.pole n k = .pole n k := by
  simp only [poleFixingMatrices, Submonoid.mem_inf, Submonoid.mem_iInf, MulAction.mem_stabilizerSubmonoid_iff]

theorem isCompact_poleFixingMatrices : IsCompact (poleFixingMatrices n : Set SL(n, ℚ_[ℓ])) := by
  convert (isCompact_near (n := n) 0).inter_right (isClosed_iInter fun k =>
    isClosed_eq ((continuous_mat k).matrix_mulVec (continuous_const (y := (Wall.pole n k).form))) (continuous_const (y := (Wall.pole n k).form)))
  ext b; simp [mem_fixers, Wall.ext_iff, Wall.form_smul]

theorem shear_mem_poleFixingMatrices {k i} (h : pole n k ≠ i) (j) : shear k h (ℓ ^ j) ∈ poleFixingMatrices n := by
  refine mem_fixers.2 ⟨near_anti j.zero_le (shear_mem k h j), fun k' => Wall.ext rfl ?_⟩
  have z : (0 : Fin n) ≠ ⊤ := by have := Nat.AtLeastTwo.prop (n := n); simp; omega
  have : k' ≠ k → pole n k ≠ pole n k' := by fin_cases k <;> fin_cases k' <;> simp [pole, z, z.symm]
  ext u
  by_cases e : k' = k <;> simp [Wall.form_smul, Wall.pole, Wall.coord, mat_shear, e, h, h.symm, this, Matrix.one_apply, Pi.single_apply]

theorem inf_atFlag_le {Z} (p : 0 ≤ δ) (h : ∀ k, ∀ i ≠ pole n k, (T.vertex b r).lattice D ⊓ sub (Y.part D (.single (b • .coord k i) δ)) ≤ Z) :
    (T.vertex b r).lattice D ⊓ sub (Y.atFlag D (fun _ => δ) b) ≤ Z := by
  classical
  lift δ to ℝ≥0 using p
  let f (x : Fin 2 × Fin n) (k i) := if i = x.2 then if k = x.1 then δ else 0 else 0
  have e (k i) : Divisor.mono (fun k i => b • .coord k i) (f (k, i)) = .single (b • .coord k i) δ := by
    simp only [Divisor.mono, f, apply_ite NNReal.toReal, apply_ite (Finsupp.single _), NNReal.coe_zero, Finsupp.single_zero, Fintype.sum_ite_eq']
  refine le_trans (inf_le_inf_left _ (sub_le_sub_iff_le.2 ?_)) (((T.graded b r).saturated D (.image f {x | x.2 ≠ pole n x.1})).trans_le ?_) <;> rw [Finset.sup_image]
  · exact Finset.sup_le fun k _ => Finset.sup_le fun i m => Finset.le_sup_of_le (b := (k, i)) (by simpa using m) (by simp [e])
  · exact Finset.sup_le fun (k, i) m => by simpa [e] using h k i (by simpa using m)

def _root_.SteinbergForms.Filling.Frames.DenseFlags (Y : Frames n K) (δ : ℝ) : Prop :=
  ∃ S : Finset SL(n, ℚ_[ℓ]), (∀ b ∈ S, b ∈ poleFixingMatrices n) ∧ ∀ B : ℕ, Y.Clear S (fun _ => B) fun _ => B * δ

theorem exists_clear (h : T.size 0 < δ * T.size 1) :
    ∃ S : Finset SL(n, ℚ_[ℓ]), S.Nonempty ∧ (∀ b ∈ S, b ∈ poleFixingMatrices n) ∧ ∀ B : ℝ, 0 ≤ B → Y.Clear S (fun _ => B) fun _ => B * δ := by
  have z₀ := T.size_pos 0
  have z₁ := T.size_pos 1
  have δ0 : 0 < δ := pos_of_mul_pos_left (z₀.trans h) z₁.le
  obtain ⟨L, big⟩ := exists_lt_nsmul (sub_pos.2 h) ((n - 1) * 2 * (T.size 0 + T.size 1))
  obtain ⟨m, deep⟩ := exists_lt_nsmul z₀ (L * T.size 1)
  rw [nsmul_eq_mul] at big deep
  let u : Fin 2 → ℝ := Pi.single 1 (L * T.size 1) + Pi.single 0 (L * T.size 0)
  let r := level (pole n) (u + Pi.single 0 (m * T.size 0))
  have far (k) : L * T.size 1 ≤ (u + Pi.single 0 (m * T.size 0) : Fin 2 → ℝ) k := by
    fin_cases k <;> simp [u]; exact deep.le.trans (le_add_of_nonneg_left (by positivity))
  obtain ⟨S, s, cover⟩ := exists_finset T isCompact_poleFixingMatrices fun _ => r
  obtain ⟨b₀, m₀, -⟩ := cover 1 (poleFixingMatrices n).one_mem
  refine ⟨S, ⟨_, m₀⟩, s, fun B B0 => by_contra fun z => ?_⟩
  have E (l : Wall n) : 0 ≤ Finsupp.single l (B * δ) := Finsupp.single_nonneg.2 (by positivity)
  unfold Frames.Clear at z
  set D := Divisor.poles n fun _ => B with hD
  have le : S.inf (Y.atFlag D fun _ => B * δ) ≤ Y.frame D := (Finset.inf_le m₀).trans (Finset.sup_le fun _ _ => Finset.sup_le fun _ _ => Y.part_le _ (E _))
  replace B0 : 0 < B := by_contra fun x => z (le_bot_iff.1 (le.trans_eq (Y.frame_eq_bot (by simpa [Divisor.Ample, hD] using x))))
  obtain ⟨φ, V⟩ := exists_isVal T (N := lat (S.inf (Y.atFlag D fun _ => B * δ))) (fun e => z (by simpa using congr(span $e))) (Y.gauss_lattice D ▸ (lat_mono le).within)
  obtain ⟨b₁, m₁, l₁⟩ := V.side (k := 1) (L := 0) (pole n) L 1 (fun _ h j _ => shear_mem_poleFixingMatrices h j) le_rfl (by simp) (by simp)
  have l₂ := V.lipschitz b₁ _ (by positivity) (level_add (pole n) (Pi.single 1 (L * T.size 1)) 0 (L * T.size 0))
  obtain ⟨b₂, m₂, l₃⟩ := V.side (k := 0) (L := L) (u := u) (pole n) m b₁ (fun _ h j _ => shear_mem_poleFixingMatrices h j)
    (add_nonneg (Pi.single_nonneg.2 (by positivity)) (Pi.single_nonneg.2 (by positivity))) (by simp [u]) (by
      simp [level, u]; split; exacts [by positivity, le_rfl])
  obtain ⟨b, mb, l₄⟩ := cover _ ((poleFixingMatrices n).mul_mem m₁ m₂)
  have : φ 1 0 + B * δ * (L * T.size 1) ≤ φ b r := by
    rw [← V, ← twist_twist]
    refine le_trans ?_ (twist_le_twist le_rfl (inf_atFlag_le T (b := b) (r := 0) (δ := B * δ) (by positivity) fun k i x => ?_))
    · rw [Hom.map_inf, twist_sub]
      exact le_inf ((V ..).2 (V.mono (gauss_le T (s b mb).1 le_rfl))) (lat_le_sub_iff.2 (Finset.inf_le mb))
    refine ((le_of_le T b (r' := r) fun k _ => ite_nonneg le_rfl (le_trans (by positivity) (far k))).schwarz (E _)).trans (twist_le_twist ?_ le_rfl)
    grw [far k]
    simp only [height_single]
    simp [r, level, x]
  simp only [hD, Divisor.deg_poles, one_mul, zero_add, level_zero] at l₁ l₂ l₃
  change φ b₁ (level _ u) ≤ _ at l₂
  linarith [V.mono l₄, mul_lt_mul_of_pos_left big B0]

end SteinbergForms.Cover.Flags
