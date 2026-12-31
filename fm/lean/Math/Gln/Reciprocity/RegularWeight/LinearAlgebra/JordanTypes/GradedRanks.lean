import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.ClebschGordan
import Gln.Reciprocity.RegularWeight.LinearAlgebra.JordanTypes.ShapeCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.FontaineLaffailleStatements
section

open scoped Matrix Classical

noncomputable section
namespace DeRhamReciprocity.N
open DeRhamReciprocity.N.PureGradingSl2Type
namespace LefschetzRanks

def rkW (x : Multiset ℤ) (j : ℕ) : ℕ :=
  (x.filter fun y => y ≤ -(j : ℤ)).card + (x.filter fun y => (j : ℤ) < y).card

def GradingRaisingIsNilpotent : Prop := ∀ (F : Type) [Field F] [CharZero F] (m : ℕ) (N H : Matrix (Fin m) (Fin m) F) (x : Multiset ℤ),
  IsDiagonalizableWithIntEigenvalues H x → H * N - N * H = (2 : F) • N → IsNilpotent N
def LefschetzRankFormula : Prop := ∀ (F : Type) [Field F] [CharZero F] (m : ℕ) (N H : Matrix (Fin m) (Fin m) F) (x : Multiset ℤ),
  IsDiagonalizableWithIntEigenvalues H x → H * N - N * H = (2 : F) • N → GrL N H x →
    x.map (fun y => -y) = x ∧ ∀ j : ℕ, (N ^ j).rank = rkW x j
def LefschetzOfRankBound : Prop := ∀ (F : Type) [Field F] [CharZero F] (m : ℕ) (N H : Matrix (Fin m) (Fin m) F) (x : Multiset ℤ),
  IsDiagonalizableWithIntEigenvalues H x → H * N - N * H = (2 : F) • N → x.map (fun y => -y) = x → (∀ j : ℕ, rkW x j ≤ (N ^ j).rank) →
    GrL N H x
def TypeCharacterSymmetricRank : Prop := ∀ β : Multiset ℕ,
  (blockWeights₃ β).map (fun y => -y) = blockWeights₃ β ∧ ∀ j : ℕ, (β.map fun b => b - j).sum = rkW (blockWeights₃ β) j
def SymmetricCharacterDeterminedByRanks : Prop := ∀ x y : Multiset ℤ, x.map (fun t => -t) = x → y.map (fun t => -t) = y →
  (∀ j : ℕ, rkW x j = rkW y j) → x = y
def JmT : Prop := ∀ (F : Type) [Field F] [CharZero F] (m : ℕ) (X : Matrix (Fin m) (Fin m) F),
  IsNilpotent X → ∃ (γ : Multiset ℕ) (Fm H : Matrix (Fin m) (Fin m) F), TyR X γ ∧ Tri X Fm H ∧ IsDiagonalizableWithIntEigenvalues H (blockWeights₃ γ)

end LefschetzRanks
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Classical

noncomputable section
namespace DeRhamReciprocity.N
open DeRhamReciprocity.N.PureGradingSl2Type DeRhamReciprocity.N.LefschetzRanks
namespace GradedRankSl2Type

theorem grRk_of (nil : GradingRaisingIsNilpotent) (lef : LefschetzRankFormula) (rkl : LefschetzOfRankBound) (wr : TypeCharacterSymmetricRank) (rs : SymmetricCharacterDeterminedByRanks) (jm : JmT) : GrRk := by
  intro F _ _ m N H x hD hc
  constructor
  · intro hL
    obtain ⟨hs, hr⟩ := lef F m N H x hD hc hL
    obtain ⟨γ, Fm, H', hT, -, -⟩ := jm F m N (nil F m N H x hD hc)
    refine ⟨γ, hT, rs _ _ (wr γ).1 hs fun j => ?_⟩
    rw [← (wr γ).2 j, ← hT.2.2.2 j, hr j]
  · rintro ⟨γ, hT, rfl⟩
    exact rkl F m N H _ hD hc (wr γ).1 fun j => by rw [hT.2.2.2 j, (wr γ).2 j]

theorem jacobsonMorozovForType_of (wr : TypeCharacterSymmetricRank) (rs : SymmetricCharacterDeterminedByRanks) (jm : JmT) : JacobsonMorozovForType := by
  intro F _ _ m X β hT
  obtain ⟨γ, Fm, H, hT', htri, hD⟩ := jm F m X hT.1
  have e : blockWeights₃ γ = blockWeights₃ β := rs _ _ (wr γ).1 (wr β).1 fun j => by
    rw [← (wr γ).2 j, ← (wr β).2 j, ← hT.2.2.2 j, ← hT'.2.2.2 j]
  exact ⟨Fm, H, htri, e ▸ hD⟩

end GradedRankSl2Type
end DeRhamReciprocity.N
end
end
section

open Matrix

noncomputable section
namespace DeRhamReciprocity.N
namespace MatrixConjugationMul
open TameTaylorWilesSystems.TameRingJordanTypes DeRhamReciprocity.N.JordanShapeGrading

theorem conjugation_law {F : Type} [Field F] {m : ℕ} {g : Matrix (Fin m) (Fin m) F} (h1 : g⁻¹ * g = 1)
    (A B : Matrix (Fin m) (Fin m) F) : g * A * g⁻¹ * (g * B * g⁻¹) = g * (A * B) * g⁻¹ := by
  rw [show g * A * g⁻¹ * (g * B * g⁻¹) = g * A * (g⁻¹ * g) * B * g⁻¹ by simp only [mul_assoc], h1, mul_one,
    mul_assoc g A B]

end MatrixConjugationMul

namespace LefschetzRanks
open TameTaylorWilesSystems.TameRingJordanTypes DeRhamReciprocity.N.JordanShapeGrading DeRhamReciprocity.N.MatrixConjugationMul DeRhamReciprocity.N.PureGradingSl2Type

theorem jmT_holds : JmT := by
  intro F _ _ m X hX
  obtain ⟨e, he⟩ := hX
  obtain ⟨μ, g, hg, hXg⟩ := TameTaylorWilesSystems.TameRingJordanTypes.jordan X he
  have hd : IsUnit g.det := (isUnit_iff_isUnit_det _).1 hg
  have h1 : g⁻¹ * g = 1 := nonsing_inv_mul g hd
  have h2 : g * g⁻¹ = 1 := mul_nonsing_inv g hd
  have hX' : X = g * μ.J F 1 * g⁻¹ := by rw [← hXg, mul_assoc, h2, mul_one]
  refine ⟨Finset.univ.val.map μ.ν, g * fM μ F * g⁻¹, g * hM μ F * g⁻¹, ⟨⟨e, he⟩, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Multiset.mem_map]
    rintro ⟨i, -, hi⟩
    exact (μ.pos i).ne' hi
  · exact JordanShapeCharacter.sum_eq μ
  · intro i
    rw [TameTaylorWilesSystems.TameRingJordanTypes.IsConjugateToJordanModel.rank ⟨g, hg, hXg⟩ i, JordanShapeCharacter.r_eq]
  · rw [hX', conjugation_law h1, conjugation_law h1, ← Matrix.sub_mul, ← Matrix.mul_sub, hJ, Matrix.mul_smul, Matrix.smul_mul]
  · rw [conjugation_law h1, conjugation_law h1, ← Matrix.sub_mul, ← Matrix.mul_sub, hF, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  · rw [hX', conjugation_law h1, conjugation_law h1, ← Matrix.sub_mul, ← Matrix.mul_sub, jFH]
  · exact ⟨g, hv μ, hg, by rw [mul_assoc, h1, mul_one]; rfl, JordanShapeCharacter.map_shapeWeight_eq_blockWeights μ⟩

end LefschetzRanks
end DeRhamReciprocity.N
end
end
section

noncomputable section
namespace DeRhamReciprocity.N
namespace JordanBlockWeights
open DeRhamReciprocity.N.LefschetzRanks

def blk (b : ℕ) : Multiset ℤ := (Multiset.range b).map fun i : ℕ => (b : ℤ) - 1 - 2 * i

theorem range_succ' (n : ℕ) : Multiset.range (n + 1) = 0 ::ₘ (Multiset.range n).map Nat.succ := by
  simp only [Multiset.range, List.range_succ_eq_map, Multiset.map_coe, Multiset.cons_coe]

theorem blk_two (b : ℕ) : blk (b + 2) = ((b : ℤ) + 1) ::ₘ (-((b : ℤ) + 1)) ::ₘ blk b := by
  rw [blk, range_succ', Multiset.map_cons, Multiset.map_map, Multiset.range_succ, Multiset.map_cons, blk]
  congr 1
  · push_cast; ring
  · congr 1
    · simp only [Function.comp_apply]; push_cast; ring
    · refine Multiset.map_congr rfl fun i _ => ?_
      simp only [Function.comp_apply]; push_cast; ring

theorem blockWeights_cons (b : ℕ) (β : Multiset ℕ) : blockWeights₃ (b ::ₘ β) = blk b + blockWeights₃ β := by
  simp [blockWeights₃, blk, Multiset.cons_bind]

theorem weightRank_add (x y : Multiset ℤ) (j : ℕ) : rkW (x + y) j = rkW x j + rkW y j := by
  simp only [rkW, Multiset.filter_add, Multiset.card_add]; omega

theorem weightRank_cons (a : ℤ) (x : Multiset ℤ) (j : ℕ) :
    rkW (a ::ₘ x) j = rkW x j + (if a ≤ -(j : ℤ) then 1 else 0) + (if (j : ℤ) < a then 1 else 0) := by
  simp only [rkW, Multiset.filter_cons]
  split_ifs <;> simp <;> omega

theorem blk_sym (b : ℕ) : (blk b).map (fun y => -y) = blk b := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    match b, ih with
    | 0, _ => simp [blk]
    | 1, _ => simp [blk]
    | b + 2, ih =>
      rw [blk_two, Multiset.map_cons, Multiset.map_cons, ih b (by omega), neg_neg, Multiset.cons_swap]

theorem blk_rk (b j : ℕ) : rkW (blk b) j = b - j := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    match b, ih with
    | 0, _ => simp [blk, rkW]
    | 1, _ =>
      rw [show blk 1 = (0 : ℤ) ::ₘ 0 by simp [blk], weightRank_cons]
      simp only [rkW, Multiset.filter_zero, Multiset.card_zero]
      split_ifs <;> omega
    | b + 2, ih =>
      rw [blk_two, weightRank_cons, weightRank_cons, ih b (by omega)]
      split_ifs <;> omega

theorem weights_symm_and_rank_eq (β : Multiset ℕ) :
    (blockWeights₃ β).map (fun y => -y) = blockWeights₃ β ∧ ∀ j : ℕ, (β.map fun b => b - j).sum = rkW (blockWeights₃ β) j := by
  induction β using Multiset.induction_on with
  | empty => simp [blockWeights₃, rkW]
  | cons b β ih =>
    rw [blockWeights_cons, Multiset.map_add, blk_sym, ih.1]
    refine ⟨rfl, fun j => ?_⟩
    rw [Multiset.map_cons, Multiset.sum_cons, ih.2 j, weightRank_add, blk_rk]

end JordanBlockWeights

theorem LefschetzRanks.typeCharacterSymmetricRank_holds : LefschetzRanks.TypeCharacterSymmetricRank := JordanBlockWeights.weights_symm_and_rank_eq

end DeRhamReciprocity.N
end
end
section

noncomputable section
namespace DeRhamReciprocity.N
namespace RankSymmetry
open DeRhamReciprocity.N.LefschetzRanks

theorem le_split (x : Multiset ℤ) (j : ℕ) : (x.filter fun y => y ≤ -(j : ℤ)).card =
    (x.filter fun y => y ≤ -((j + 1 : ℕ) : ℤ)).card + x.count (-(j : ℤ)) := by
  induction x using Multiset.induction_on with
  | empty => simp
  | cons a x ih =>
    simp only [Multiset.filter_cons, Multiset.count_cons, Multiset.card_add]
    split_ifs <;> simp only [Multiset.card_singleton, Multiset.card_zero] <;> omega

theorem gt_split (x : Multiset ℤ) (j : ℕ) : (x.filter fun y => (j : ℤ) < y).card =
    (x.filter fun y => ((j + 1 : ℕ) : ℤ) < y).card + x.count ((j + 1 : ℕ) : ℤ) := by
  induction x using Multiset.induction_on with
  | empty => simp
  | cons a x ih =>
    simp only [Multiset.filter_cons, Multiset.count_cons, Multiset.card_add]
    split_ifs <;> simp only [Multiset.card_singleton, Multiset.card_zero] <;> omega

theorem rk_step (x : Multiset ℤ) (j : ℕ) :
    rkW x j = rkW x (j + 1) + x.count (-(j : ℤ)) + x.count ((j + 1 : ℕ) : ℤ) := by
  rw [rkW, rkW, le_split x j, gt_split x j]; omega

theorem cnt_neg {x : Multiset ℤ} (hx : x.map (fun t => -t) = x) (a : ℤ) : x.count (-a) = x.count a := by
  conv_lhs => rw [← hx]
  exact Multiset.count_map_eq_count' (fun t : ℤ => -t) x neg_injective a

theorem cnt_big (w : Multiset ℤ) (j : ℕ) (h : (w.map Int.natAbs).sum < j) : w.count (j : ℤ) = 0 := by
  refine Multiset.count_eq_zero.2 fun hm => ?_
  have := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Int.natAbs hm)
  simp only [Int.natAbs_natCast] at this
  omega

theorem rSym_aux : SymmetricCharacterDeterminedByRanks := by
  intro x y hx hy hr
  have step : ∀ j : ℕ, x.count (j : ℤ) + x.count ((j + 1 : ℕ) : ℤ) = y.count (j : ℤ) + y.count ((j + 1 : ℕ) : ℤ) := by
    intro j
    have h1 := rk_step x j
    have h2 := rk_step y j
    rw [cnt_neg hx] at h1
    rw [cnt_neg hy] at h2
    have := hr j
    have := hr (j + 1)
    omega
  have key : ∀ k j : ℕ, (x.map Int.natAbs).sum + (y.map Int.natAbs).sum + 1 ≤ j + k →
      x.count (j : ℤ) = y.count (j : ℤ) := by
    intro k
    induction k with
    | zero => intro j hj; rw [cnt_big x j (by omega), cnt_big y j (by omega)]
    | succ k ih =>
      intro j hj
      have := ih (j + 1) (by omega)
      have := step j
      omega
  ext w
  rcases le_or_gt 0 w with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact key ((x.map Int.natAbs).sum + (y.map Int.natAbs).sum + 1) n (by omega)
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, w = -(n : ℤ) := ⟨(-w).toNat, by omega⟩
    subst hn
    rw [cnt_neg hx, cnt_neg hy]
    exact key ((x.map Int.natAbs).sum + (y.map Int.natAbs).sum + 1) n (by omega)

end RankSymmetry

theorem LefschetzRanks.rSym_holds : LefschetzRanks.SymmetricCharacterDeterminedByRanks := RankSymmetry.rSym_aux

end DeRhamReciprocity.N
end
end
section

open Matrix

noncomputable section
namespace DeRhamReciprocity.N
namespace GradedNilpotent
open DeRhamReciprocity.N.LefschetzRanks DeRhamReciprocity.N.PureGradingSl2Type

theorem pow_ent {F : Type} [Field F] {m : ℕ} (M : Matrix (Fin m) (Fin m) F) (h : Fin m → ℤ)
    (hent : ∀ i j, M i j ≠ 0 → h i = h j + 2) :
    ∀ k : ℕ, ∀ i j, (M ^ k) i j ≠ 0 → h i = h j + 2 * k := by
  intro k
  induction k with
  | zero =>
    intro i j hij
    rw [pow_zero, one_apply] at hij
    split_ifs at hij with e
    · subst e; simp
    · exact absurd rfl hij
  | succ k ih =>
    intro i j hij
    rw [pow_succ, mul_apply] at hij
    obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
    have a1 := ih i l (left_ne_zero_of_mul hl)
    have a2 := hent l j (right_ne_zero_of_mul hl)
    push_cast
    omega

theorem gradingRaisingIsNilpotent_aux : GradingRaisingIsNilpotent := by
  rintro F _ _ m N H x ⟨P, h, hP, hHP, -⟩ hc
  have hd := (isUnit_iff_isUnit_det _).1 hP
  have h1 : P⁻¹ * P = 1 := nonsing_inv_mul P hd
  have h2 : P * P⁻¹ = 1 := mul_nonsing_inv P hd
  have k : ∀ X : Matrix (Fin m) (Fin m) F, P * (P⁻¹ * X) = X := fun X => by rw [← mul_assoc, h2, one_mul]
  have hD : P⁻¹ * H * P = diagonal fun i => (h i : F) := by rw [mul_assoc, hHP, ← mul_assoc, h1, one_mul]
  have hM : (diagonal fun i => (h i : F)) * (P⁻¹ * N * P) - (P⁻¹ * N * P) * (diagonal fun i => (h i : F))
      = (2 : F) • (P⁻¹ * N * P) := by
    rw [← hD, show P⁻¹ * H * P * (P⁻¹ * N * P) - P⁻¹ * N * P * (P⁻¹ * H * P) = P⁻¹ * (H * N - N * H) * P by
      simp only [mul_assoc, k, Matrix.mul_sub, Matrix.sub_mul], hc, Matrix.mul_smul, Matrix.smul_mul]
  have hent : ∀ i j, (P⁻¹ * N * P) i j ≠ 0 → h i = h j + 2 := by
    intro i j hij
    have := congrFun (congrFun hM i) j
    simp only [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul] at this
    have e : ((h i - h j - 2 : ℤ) : F) * (P⁻¹ * N * P) i j = 0 := by push_cast; linear_combination this
    have := (mul_eq_zero.1 e).resolve_right hij
    have := Int.cast_eq_zero.1 this
    omega
  set B := ∑ i, (h i).natAbs
  have hb : ∀ i, (h i).natAbs ≤ B := fun i => Finset.single_le_sum (f := fun i => (h i).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h0 : (P⁻¹ * N * P) ^ (B + 1) = 0 := by
    ext i j
    by_contra hne
    have := pow_ent _ h hent (B + 1) i j hne
    have := hb i
    have := hb j
    push_cast at *
    omega
  have conj : ∀ n : ℕ, P * (P⁻¹ * N * P) ^ n * P⁻¹ = N ^ n := by
    intro n
    induction n with
    | zero => simp [h2]
    | succ n ih =>
      rw [pow_succ, pow_succ, ← ih]
      simp only [mul_assoc, k, h2, mul_one]
  exact ⟨B + 1, by rw [← conj, h0, Matrix.mul_zero, Matrix.zero_mul]⟩

end GradedNilpotent

theorem LefschetzRanks.gradingRaisingIsNilpotent_holds : LefschetzRanks.GradingRaisingIsNilpotent := GradedNilpotent.gradingRaisingIsNilpotent_aux

end DeRhamReciprocity.N
end
end
section

noncomputable section
namespace DeRhamReciprocity.N
namespace PureGradingSl2Type

theorem jacobsonMorozovForType_holds : JacobsonMorozovForType :=
  GradedRankSl2Type.jacobsonMorozovForType_of LefschetzRanks.typeCharacterSymmetricRank_holds LefschetzRanks.rSym_holds LefschetzRanks.jmT_holds

theorem gradedRank_of_lefschetz (h1 : LefschetzRanks.LefschetzRankFormula) (h2 : LefschetzRanks.LefschetzOfRankBound) : GrRk :=
  GradedRankSl2Type.grRk_of LefschetzRanks.gradingRaisingIsNilpotent_holds h1 h2 LefschetzRanks.typeCharacterSymmetricRank_holds LefschetzRanks.rSym_holds LefschetzRanks.jmT_holds

end PureGradingSl2Type
end DeRhamReciprocity.N

end
end
section

open scoped Matrix Classical

noncomputable section
namespace DeRhamReciprocity.N
namespace GradingEigenspace
variable {F : Type} [Field F] [CharZero F] {m : ℕ}

def eig (H : Matrix (Fin m) (Fin m) F) (k : ℤ) : Submodule F (Fin m → F) :=
  Module.End.eigenspace (Matrix.toLin' H) (k : F)

theorem mem_eig (H : Matrix (Fin m) (Fin m) F) (k : ℤ) (v : Fin m → F) :
    v ∈ eig H k ↔ H *ᵥ v = (k : F) • v := by
  simp [eig, Matrix.toLin'_apply]

theorem eig_indep (H : Matrix (Fin m) (Fin m) F) : iSupIndep (eig H) :=
  (Module.End.eigenspaces_iSupIndep (Matrix.toLin' H)).comp (Int.cast_injective (α := F))

theorem comm_pow (N H : Matrix (Fin m) (Fin m) F) (hc : H * N - N * H = (2 : F) • N) (j : ℕ) :
    H * N ^ j = N ^ j * H + (2 * (j : F)) • N ^ j := by
  have hN : H * N = N * H + (2 : F) • N := by rw [← hc]; abel
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, ih, add_mul, mul_assoc, hN, mul_add, ← mul_assoc, smul_mul_assoc,
      mul_smul_comm]
    push_cast
    rw [mul_add, mul_one, add_smul]
    abel

theorem map_eig (N H : Matrix (Fin m) (Fin m) F) (hc : H * N - N * H = (2 : F) • N) (j : ℕ) (k : ℤ) :
    (eig H k).map (Matrix.toLin' (N ^ j)) ≤ eig H (k + 2 * j) := by
  rintro _ ⟨v, hv, rfl⟩
  rw [SetLike.mem_coe, mem_eig] at hv
  rw [mem_eig, Matrix.toLin'_apply, Matrix.mulVec_mulVec, comm_pow N H hc j, Matrix.add_mulVec,
    ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, Matrix.smul_mulVec, ← add_smul]
  push_cast
  rfl

theorem finrank_biSup (H : Matrix (Fin m) (Fin m) F) (W : ℤ → Submodule F (Fin m → F)) (g : ℤ → ℤ)
    (hg : Function.Injective g) (hW : ∀ k, W k ≤ eig H (g k)) (T : Finset ℤ) :
    Module.finrank F (⨆ k ∈ T, W k : Submodule F (Fin m → F)) = ∑ k ∈ T, Module.finrank F (W k) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.iSup_insert, Finset.sum_insert ha, ← ih]
    have hd : Disjoint (W a) (⨆ k ∈ s, W k) := by
      have h1 : (⨆ k ∈ s, W k) ≤ ⨆ μ ∈ g '' (s : Set ℤ), eig H μ := by
        refine iSup₂_le fun k hk => (hW k).trans ?_
        exact le_biSup (eig H) (Set.mem_image_of_mem g hk)
      refine Disjoint.mono (hW a) h1 ((eig_indep H).disjoint_biSup ?_)
      rintro ⟨b, hb, hab⟩
      exact ha (hg hab ▸ hb)
    have := Submodule.finrank_sup_add_finrank_inf_eq (W a) (⨆ k ∈ s, W k)
    rw [disjoint_iff.mp hd, finrank_bot, add_zero] at this
    exact this

end GradingEigenspace
end DeRhamReciprocity.N
end
end
