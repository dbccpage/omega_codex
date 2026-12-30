import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.BellInequality.Mixture.TensorProduct
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.Determinant
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit.Bell
open Module Function Matrix
open scoped UpperHalfPlane
variable {α : Type} {τ : ℍ} {M : Matrix Bool Bool ℤ} {c : Bool → ℂ} {y : α → ℂ}

def pair (i : Bool) (z t : α) (k : Bool) : α := if k = i then t else z

theorem pair_bijective (i : Bool) : Bijective (uncurry (pair (α := α) i)) :=
  bijective_iff_has_inverse.2 ⟨fun p => (p !i, p i), fun _ => by simp [uncurry, pair], fun p => by ext k; cases i <;> cases k <;> rfl⟩

def planar (τ : ℍ) (M : Matrix Bool Bool ℤ) (c : Bool → ℂ) (y : α → ℂ) (i : Bool) : Submodule ℂ ((Bool → α) → ℂ) :=
  rows (pair i) fun z => (Sec τ (M i i) (M i (!i) * y z + c i)).map (.funLeft ℂ ℂ y)

theorem pair_mem {g} (h : g ∈ ThetaFunctionSpace τ M c) (i z) : (fun t => g (pair i z t)) ∈ Sec τ (M i i) (M i (!i) * z + c i) := by
  have e (t : ℂ) : pair i z t = pair i z 0 + fun k => (pair i 0 1 k : ℤ) * t := by ext k; by_cases h : k = i <;> simp [pair, h]
  rw [funext e]
  refine Sec.cast (ThetaFunctionSpace.line h _ _) ?_ ?_ <;> cases i <;> simp [pair, dotProduct, mulVec, lineTwist]

variable [Fintype α]

theorem finrank_planar (ap : Apart τ y) {i} (p : 0 < M i i) (l : M i i < Fintype.card α) :
    (finrank ℂ (planar τ M c y i) : ℝ) = Fintype.card α * M i i := by
  have k (b) : (finrank ℂ ((Sec τ (M i i) b).map (.funLeft ℂ ℂ y)) : ℝ) = M i i := by
    rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj]
    · exact mod_cast finrank_sec p
    exact (injective_iff_map_eq_zero _).2 fun f z => Subtype.ext (Sec.eq_zero_of_lt_card f.2 ap l (congrFun z))
  rw [planar, finrank_rows (pair_bijective i)]
  simp [k]

theorem det_le_planar (ap : Apart τ y) (s : M false true = M true false) (p : 0 < M true true) (l : ∀ i, M i i < Fintype.card α) (i k) :
    ((M true true * M false false - M true false ^ 2 : ℤ) : ℝ) ≤ finrank ℂ ↥(planar τ M c y i ⊓ planar τ M c y k) := by
  norm_cast
  obtain d | d := le_or_gt (M true true * M false false - M true false ^ 2) 0
  · omega
  have pos : M.PosDef := by
    refine .of_dotProduct_mulVec_pos (by ext i k; cases i <;> cases k <;> simp [s]) fun v n => pos_of_mul_pos_right ?_ p.le
    have : 0 < (M true true * v true + M true false * v false) ^ 2 + (M true true * M false false - M true false ^ 2) * v false ^ 2 := by
      by_cases z : v false = 0
      · have : v true ≠ 0 := fun h => n (funext (Bool.rec z h))
        simp only [z, mul_zero, add_zero]; positivity
      · positivity
    simp [dotProduct, mulVec, s]; linarith
  have e : M.det = M true true * M false false - M true false ^ 2 := by
    rw [← det_submatrix_equiv_self finTwoEquiv, det_fin_two]; simp [finTwoEquiv, s]; ring
  have q (i z t) : y ∘ pair i z t = pair i (y z) (y t) := funext fun _ => apply_ite ..
  have m (g : ThetaFunctionSpace τ M c) (i) : (fun p => g.1 (y ∘ p)) ∈ planar τ M c y i := mem_rows.2 fun z => ⟨_, pair_mem g.2 i (y z), by simp only [q]; rfl⟩
  let L : ThetaFunctionSpace τ M c →ₗ[ℂ] ↥(planar τ M c y i ⊓ planar τ M c y k) := ⟨⟨fun g => ⟨_, m g i, m g k⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  rw [← e, ← finrank_thetaSections_eq_det (τ := τ) (c := c) pos, Nat.cast_le]
  refine L.finrank_le_finrank_of_injective ((injective_iff_map_eq_zero _).2 fun g z => Subtype.ext (funext fun x => ?_))
  have a (j) := Sec.eq_zero_of_lt_card (pair_mem g.2 true (y j)) ap (l _) fun t => by rw [← q]; exact congr(($z).1 (pair true j t))
  have b := Sec.eq_zero_of_lt_card (pair_mem g.2 false (x true)) ap (l _) fun j =>
    (congrArg g.1 (funext (Bool.rec rfl rfl))).trans (congrFun (a j) (x true))
  exact (congrArg g.1 (funext (Bool.rec rfl rfl))).trans (congrFun b (x false))
