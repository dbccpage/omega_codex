import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Lemmas
import Gln.Motives.AbelianVarieties.Shtukas.Noise.Basic
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Positive.Setting
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology TensorProduct Matrix
variable {W : HeightedPlaceSystem} {I : Index} {m : Motive} (S : Setting W I m)

theorem abs_le_one_of_orthogonal {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (h : Aᵀ * A = 1) (l l') : |A l l'| ≤ 1 := by
  have e : ∑ j, A j l' * A j l' = 1 := by simpa [Matrix.mul_apply] using congrFun₂ h l' l'
  exact abs_le_one_iff_mul_self_le_one.2 (e ▸ Finset.single_le_sum (f := fun j => A j l' * A j l')
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ l))

theorem π_one : S.F.π 1 = 1 := by
  have := congrArg ((S.F.π 1)ᵀ * ·) (S.F.map_mul 1 (one_mem _) 1 (one_mem _))
  simpa [← Matrix.mul_assoc, S.F.orthogonal] using this.symm

theorem π_inv {γ} (h : γ ∈ S.F.H) : S.F.π γ⁻¹ = (S.F.π γ)ᵀ := by
  have := congrArg ((S.F.π γ)ᵀ * ·) (S.F.map_mul γ h γ⁻¹ (inv_mem h))
  simpa [← Matrix.mul_assoc, S.F.orthogonal, π_one] using this.symm

def twoSidedMulMatrix₂ (A B : Matrix (Fin S.F.d) (Fin S.F.d) ℝ) : Matrix (Fin S.k) (Fin S.k) ℝ :=
  (kroneckerMap (· * ·) A Bᵀ).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

theorem twoSidedMul_mul (A B A' B') : S.twoSidedMulMatrix₂ A B * S.twoSidedMulMatrix₂ A' B' = S.twoSidedMulMatrix₂ (A * A') (B' * B) := by
  refine (submatrix_mul_equiv _ _ _ finProdFinEquiv.symm _).trans ?_
  rw [← mul_kronecker_mul, twoSidedMulMatrix₂, transpose_mul]

theorem twoSidedMul_one : S.twoSidedMulMatrix₂ 1 1 = 1 := by
  rw [twoSidedMulMatrix₂, transpose_one, one_kronecker_one]
  exact submatrix_one_equiv finProdFinEquiv.symm

theorem twoSidedMul_transpose (A B) : (S.twoSidedMulMatrix₂ A B)ᵀ = S.twoSidedMulMatrix₂ Aᵀ Bᵀ := rfl

theorem twoSidedMul_mulVec_flat (A B Y) : (S.twoSidedMulMatrix₂ A B).mulVec (S.flat Y) = S.flat (A * Y * B) := by
  funext l
  refine (finProdFinEquiv.symm.sum_comp fun j => A (finProdFinEquiv.symm l).1 j.1 * B j.2 (finProdFinEquiv.symm l).2 *
    Y j.1 j.2).trans ?_
  simp only [flat, Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type_right, mul_right_comm]

theorem twoSidedMul_orthogonal (α β) : (S.twoSidedMulMatrix₂ (S.F.π α) (S.F.π β))ᵀ * S.twoSidedMulMatrix₂ (S.F.π α) (S.F.π β) = 1 := by
  rw [twoSidedMul_transpose, twoSidedMul_mul, S.F.orthogonal, mul_eq_one_comm.1 (S.F.orthogonal β), twoSidedMul_one]

def rounded (i : I) (α β : S.X.Γ) : Matrix (Fin S.k) (Fin S.k) ℤ :=
  .of fun l l' => round ((S.M i : ℝ) ^ 2 * S.twoSidedMulMatrix₂ (S.F.π α.1) (S.F.π β.1) l l')

def step (i : I) (α β : S.X.Γ) : S.A →ₗ[ℤ_[2]] S.A :=
  S.turn ((S.M i : ℤ) ^ 2 • LinearMap.mulLeftRight ℤ_[2] (m.V.ρ α.2, m.V.ρ β.2)) (S.rounded i α β)

def Keeps (a : I → S.X.Γ) : Prop := ∀ᶠ i in I.𝒰, (a i).1 ∈ S.F.H ∧ (a i).2 ∈ m.V.ker (m.V.expo + 1)

variable {S} {a b a' b' α β : I → S.X.Γ} {x' s : I → ℝ}

theorem Over.one : S.Over 1 := .of_forall fun _ => ⟨one_mem _, one_mem _⟩
theorem Over.mul (h : S.Over a) (k : S.Over b) : S.Over (a * b) :=
  (h.and k).mono fun _ h => ⟨mul_mem h.1.1 h.2.1, mul_mem h.1.2 h.2.2⟩
theorem Over.inv (h : S.Over a) : S.Over a⁻¹ := h.mono fun _ h => ⟨inv_mem h.1, inv_mem h.2⟩
theorem Over.pow (h : S.Over a) (j : I → ℕ) : S.Over fun i => a i ^ j i := h.mono fun _ h => ⟨pow_mem h.1 _, pow_mem h.2 _⟩
theorem Keeps.one : S.Keeps 1 := .of_forall fun _ => ⟨one_mem _, one_mem _⟩
theorem Keeps.mul (h : S.Keeps a) (k : S.Keeps b) : S.Keeps (a * b) :=
  (h.and k).mono fun _ h => ⟨mul_mem h.1.1 h.2.1, mul_mem h.1.2 h.2.2⟩
theorem Keeps.inv (h : S.Keeps a) : S.Keeps a⁻¹ := h.mono fun _ h => ⟨inv_mem h.1, inv_mem h.2⟩
theorem Keeps.over (h : S.Keeps a) : S.Over a := h.mono fun _ h => ⟨h.1, m.V.ker_le _ h.2⟩

theorem Keeps.of_tendsto (h : Tendsto a I.𝒰 (𝓝 1)) : S.Keeps a :=
  h.eventually ((S.F.sees.1.prod (m.V.isOpen_ker _)).mem_nhds ⟨one_mem S.F.H, one_mem (m.V.ker _)⟩)

theorem Fit.of_over (hs : ∀ i, 0 < s i) (ha : S.Over a) (hb : S.Over b) : S.Fit (fun i => S.x i) s a b :=
  ⟨⟨S.a, by have := S.twelve_le; positivity, S.size_x⟩, hs, ha, hb⟩

theorem frame_iff {g α β : GalQ} (hα : α ∈ m.V.ker (m.V.expo + 1)) (hβ : β ∈ m.V.ker (m.V.expo + 1)) :
    α * g * β ∈ m.V.frame ↔ g ∈ m.V.frame :=
  have h : m.V.Stable _ m.V.frame := m.V.stable_iUnion _ _
  (h.mul_mem_iff hβ).trans (h.left_iff hα)

theorem size_sq : I.IntSize (fun i => (S.M i : ℤ) ^ 2) 6 := by
  simpa [Index.IntSize, ← sq, show (3 + 3 : ℝ) = 6 by norm_num] using S.size_M.mul S.size_M

theorem sizeLE_of_intSize {c : I → ℤ} {σ : ℝ} (h : I.IntSize c σ) : I.SizeLE (fun i => c i) σ := fun b hb => by
  simpa using h.sizeLE b hb

theorem Averages.step {B Out : Type} [AddCommGroup B] [Module ℤ_[2] B] [AddCommGroup Out] [Module ℤ_[2] Out]
    {e : S.A ⊗[ℤ_[2]] B ≃ₗ[ℤ_[2]] Out} {y y'} (h : S.Averages e y) (hy : (W.generic I).State y')
    (z : ∀ z : I → ℤ, I.SizeLE (fun i => z i) 6 → (W.generic I).Mor y y' fun i => z i • .id _)
    (f : S.Fit x' s a b) (hα : S.Keeps α) (hβ : S.Keeps β) (ha : a' = α * a) (hb : b' = b * β) :
    (W.generic I).Mor (S.avg e y x' s a b) (S.avg e y' x' s a' b')
      fun i => Res.map (S.n i) (e.conj ((S.step i (α i) (β i)).rTensor B)) := by
  subst ha hb
  have assoc {G : Type} [Group G] (α a g b β : G) : α * a * g * (b * β) = α * (a * g * b) * β := by group
  refine h.frame (C := 1) (Θ := fun i => S.twoSidedMulMatrix₂ (S.F.π (α i).1) (S.F.π (β i).1)) f
    ⟨f.size, f.pos, hα.over.mul f.left, f.right.mul hβ.over⟩ hy (by norm_num) z (sizeLE_of_intSize S.size_sq)
    (.of_forall fun i l l' => ⟨abs_le_one_of_orthogonal (S.twoSidedMul_orthogonal _ _) _ _, ?_⟩) ?_ ?_
  · have : (1 : ℝ) ≤ S.M i := by exact_mod_cast S.M_pos i
    have := abs_sub_round ((S.M i : ℝ) ^ 2 * S.twoSidedMulMatrix₂ (S.F.π (α i).1) (S.F.π (β i).1) l l')
    simp only [rounded, of_apply, Int.cast_pow, Int.cast_natCast, abs_pow, Nat.abs_cast]
    rw [abs_sub_comm]
    nlinarith
  · filter_upwards [hα, hβ, f.left, f.right] with i hα hβ ha hb g hg
    simp only [Pi.mul_apply, Prod.snd_mul, assoc]
    exact ⟨(frame_iff hα.2 hβ.2).symm,
      (m.V.map_mul₃ (m.V.ker_le _ hα.2) (mul_mem (mul_mem ha.2 hg) hb.2) (m.V.ker_le _ hβ.2)).symm⟩
  · filter_upwards [hα, hβ, f.left, f.right] with i hα hβ ha hb g hg
    have k := mul_mem (mul_mem ha.1 hg) hb.1
    simp only [Pi.mul_apply, Prod.fst_mul, assoc]
    rw [twoSidedMul_mulVec_flat, S.F.map_mul _ (mul_mem hα.1 k) _ hβ.1, S.F.map_mul _ hα.1 _ k]

@[simp] theorem conj_rid (f : S.A →ₗ[ℤ_[2]] S.A) : S.rid.conj (f.rTensor ℤ_[2]) = f := LinearMap.ext fun y => by simp

theorem turn_comp (Θ Θ' N N') : S.turn Θ N ∘ₗ S.turn Θ' N' = S.turn (Θ ∘ₗ Θ') (N * N') := by
  rw [turn, turn, turn, LinearMap.prodMap_comp, ← mulVecLin_mul]
  congr 2
  exact (Matrix.map_mul (f := Int.castRingHom ℤ_[2])).symm

theorem rounded_mul (i : I) (α β α' β' : S.X.Γ) (l l') : |((S.rounded i α β * S.rounded i α' β') l l' : ℝ) -
    (S.M i : ℝ) ^ 4 * S.twoSidedMulMatrix₂ (S.F.π α.1 * S.F.π α'.1) (S.F.π β'.1 * S.F.π β.1) l l'| ≤ 2 * S.k * (S.M i : ℝ) ^ 2 := by
  have key {c u v : ℝ} (hc : 1 ≤ c) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
      |(round (c * u) : ℝ) * round (c * v) - c ^ 2 * (u * v)| ≤ 2 * c := by
    have p := abs_sub_round (c * u)
    have q := abs_sub_round (c * v)
    rw [show (round (c * u) : ℝ) * round (c * v) - c ^ 2 * (u * v) = (c * u - round (c * u)) * (c * v - round (c * v)) +
      -(c * u * (c * v - round (c * v))) + -(c * v * (c * u - round (c * u))) by ring]
    refine (abs_add_three _ _ _).trans ?_
    simp only [abs_neg, abs_mul, abs_of_nonneg (zero_le_one.trans hc)]
    calc _ ≤ 1 / 2 * (1 / 2) + c * 1 * (1 / 2) + c * 1 * (1 / 2) := by gcongr
      _ ≤ _ := by linarith
  rw [← twoSidedMul_mul, Matrix.mul_apply, Matrix.mul_apply, Int.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (2 * (S.M i : ℝ) ^ 2) fun j _ => ?_).trans (le_of_eq (by simp; ring)))
  simpa [rounded, ← pow_mul] using key (one_le_pow₀ (n := 2) (Nat.one_le_cast.2 (S.M_pos i)))
    (abs_le_one_of_orthogonal (S.twoSidedMul_orthogonal α.1 β.1) l j) (abs_le_one_of_orthogonal (S.twoSidedMul_orthogonal α'.1 β'.1) j l')

end ShtukaTheory.Positive.Setting
