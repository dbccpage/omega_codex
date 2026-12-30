import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.Casimir.Trace
import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.Casimir.MonomialSizes

noncomputable section
namespace SteinbergForms.Lam.Casimir
variable {𝔪 : ℕ}
open scoped NNReal MatrixGroups Matrix
open SteinbergRankThree.Half Finset IsUltrametricDist

variable [SteinbergRankThree.Datum] {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {z : Hs 𝔪} {K : ℝ≥0} {P : Mono 𝔪 d → Cl}

theorem pow_sum_le {α : Type} {s : Finset α} {f : α → Cl} {c : ℝ≥0} (h : ∀ i, ‖f i‖₊ ^ (𝔪 + 1) * c ≤ K) : ‖∑ i ∈ s, f i‖₊ ^ (𝔪 + 1) * c ≤ K :=
  sum_induction f (‖·‖₊ ^ (𝔪 + 1) * c ≤ K) (fun x y p q => by obtain k | k := le_max_iff.1 (nnnorm_add_le_max x y) <;> grw [k] <;> assumption)
    (by simp) fun i _ => h i

theorem sum_mono (γ : GL (Fin (𝔪 + 1)) ℚ_[ℓ]) (P : Mono 𝔪 d → Cl) (y) : ∑ e, P e * mono e y = ∑ f, (∑ e, rep d γ⁻¹.1 f e • P e) * monoIn γ f y := by
  simp only [sum_mul]; rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  have k (j a) : ∑ b, γ⁻¹.1 a b • (y j).form (γ b) = (y j).vec a := by
    rw [← Hs.form_vecMul, ← Hs.form_one, ← γ.inv_mul]; rfl
  simp only [smul_mul_assoc]
  simp only [← mul_smul_comm, ← mul_sum, monoIn, sum_rep, k, mono]

theorem rep_le {g : Matrix (Fin (𝔪 + 1)) (Fin (𝔪 + 1)) ℚ_[ℓ]} (h : ∀ a b, ‖g a b‖₊ ≤ 1) (e f) : ‖rep d g e f‖₊ ≤ 1 := rep_mem (S := PadicInt.subring ℓ) h e f

theorem dot_le {u v : Mono 𝔪 d → ℚ_[ℓ]} (p : ∀ e, ‖u e‖₊ ≤ 1) (q : ∀ e, ‖v e‖₊ ≤ 1) : ‖u ⬝ᵥ v‖₊ ≤ 1 :=
  (PadicInt.subring ℓ).sum_mem fun e _ => Subring.mul_mem _ (p e) (q e)

omit [DecidableEq ι] in
theorem Balanced.sum_le {B : Mono 𝔪 d → ℚ_[ℓ]} {h m n : ℝ} (k : Balanced B (h / (2 * (𝔪 + 1) ^ 2) * m * n)) (e) (z : B e ≠ 0) :
    2 * (𝔪 + 1) * ∑ a, |total e a - mean 𝔪 d| ≤ h * m * n := by
  grw [sum_le_sum fun a _ => k e z a]; apply le_of_eq; simp; field_simp

omit [SteinbergRankThree.Datum] in
theorem exists_big (𝔪 : ℕ) {h : ℝ} (p : 0 < h) : ∃ M : ℕ, ∀ m ≥ M, (𝔪 + 1) * (2 * 𝔪 + 3) ≤ h ^ 3 * m :=
  ((tendsto_natCast_atTop_atTop.const_mul_atTop (pow_pos p 3)).eventually_ge_atTop _).exists_forall_of_atTop

theorem hasRows (𝔪) : HasRows 𝔪 := fun h pos => by
  have pos : 0 < h / (2 * (𝔪 + 1) ^ 2) := by positivity
  refine (exists_big 𝔪 pos).imp fun M big ι _ _ m n d le => (exists_rows pos (big _ m) le).imp fun A ⟨few, k⟩ => ⟨few.trans (by gcongr; exact div_le_self (le_of_lt ‹_›) (by nlinarith [𝔪.cast_nonneg (α := ℝ)])), fun i z y => ?_⟩
  obtain ⟨γ, -, -, q, r⟩ := exists_basis z
  have e : ∑ e, A.row i e • mono e y = ∑ f, (rep d γ⁻¹.1 *ᵥ A.row i) f • monoIn γ f y := by
    simpa only [smul_smul, ← sum_smul, smul_one_mul, Matrix.mulVec, dotProduct] using sum_mono γ (fun e => A.row i e • 1) y
  rw [e]; refine pow_sum_le fun f => ?_
  by_cases zero : (rep d γ⁻¹.1 *ᵥ A.row i) f = 0
  · rw [zero]; simp
  have one : ‖(rep d γ⁻¹.1 *ᵥ A.row i) f‖₊ ≤ 1 := dot_le (rep_le q f) (A.integral i)
  grw [nnnorm_smul, one, one_mul, size_monoIn, ← (r _ _ _ ((k _ i).sum_le f zero)).1]
  trans ∏ j, ∏ a, (rowSize z (γ a) * spread z (y j) ^ (𝔪 + 1)) ^ (f j).1 a
  · gcongr; exact rowSize_le ..
  simp only [mul_pow, prod_mul_distrib]; rw [prod_comm]
  simp only [prod_pow_eq_pow_sum, fun j => (f j).2, total, pow_mul, le_rfl]

theorem SmallAt.exists_le (s : SmallAt P z K) : ∃ g, ∀ (B : Mono 𝔪 d → ℚ_[ℓ]) (μ t : ℝ), (∀ e, ‖B e‖₊ ≤ 1) →
    (∀ e, (B ᵥ* rep d g) e ≠ 0 → 2 * (𝔪 + 1) * ∑ a, |total e a - μ| ≤ t) → ‖∑ e, B e • P e‖₊ ^ (𝔪 + 1) ≤ K * height z ^ t := by
  obtain ⟨γ, o, p, -, r⟩ := exists_basis z
  refine ⟨γ, fun B μ t int k => ?_⟩
  let Q (f) := ∑ e, rep d γ⁻¹.1 f e • P e
  have e : ∑ e, B e • P e = ∑ f, (B ᵥ* rep d γ.1) f • Q f := by
    conv_lhs => rw [← Matrix.vecMul_one B, ← rep_mul_rep γ.inv_mul, ← Matrix.vecMul_vecMul]
    simp only [Q, smul_sum, smul_smul]; rw [sum_comm]; simp only [← sum_smul]; rfl
  rw [e, ← mul_one (_ ^ (𝔪 + 1))]; refine pow_sum_le fun f => ?_
  by_cases zero : (B ᵥ* rep d γ.1) f = 0
  · simp [zero]
  obtain ⟨y, near, l⟩ := exists_points o Q f
  have one : ‖(B ᵥ* rep d γ.1) f‖₊ ≤ 1 := dot_le int (rep_le p · f)
  have same (j a) : rowSize (y j) a = rowSize z a := by rw [rowSize, rowSize, canon_congr (near j), spread_eq_one.1 (near j)]
  have m := s y near
  grw [sum_mono γ, ← l, mul_pow, mul_assoc, size_monoIn, prod_comm] at m
  simp only [same, prod_pow_eq_pow_sum] at m
  grw [nnnorm_smul, one, one_mul, ← m, mul_assoc]
  gcongr; exact (r _ _ _ (k f zero)).2

theorem SmallAt.coeff_le (s : SmallAt P z K) (e) : ‖P e‖₊ ^ (𝔪 + 1) ≤ K * height z ^ (2 * (𝔪 + 1) * ∑ j, d j) := by
  obtain ⟨g, k⟩ := s.exists_le
  have k := k (Pi.single e 1) 0 (2 * (𝔪 + 1) * ∑ j, d j : ℕ) (fun f => by rw [Pi.single_apply]; split_ifs <;> simp) fun f _ => by simp [← sum_total f]
  rw [NNReal.rpow_natCast] at k; simpa [Pi.single_apply] using k

theorem hasDuals (𝔪) : HasDuals 𝔪 := fun h pos => by
  have pos : 0 < h / (2 * (𝔪 + 1) ^ 2) := by positivity
  refine (exists_big 𝔪 pos).imp fun M big ι _ _ m n d le => (exists_duals pos (big _ m) le).imp fun A ⟨few, k⟩ => ⟨few.trans (by gcongr; exact div_le_self (le_of_lt ‹_›) (by nlinarith [𝔪.cast_nonneg (α := ℝ)])), fun P z K s i => ?_⟩
  obtain ⟨g, l⟩ := s.exists_le
  exact l _ _ _ (A.integral i) (k g i).sum_le

end SteinbergForms.Lam.Casimir
