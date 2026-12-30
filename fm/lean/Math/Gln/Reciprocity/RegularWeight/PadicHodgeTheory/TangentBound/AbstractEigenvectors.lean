import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.LinearCombination
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TateTheorem
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.InvariantTransfer
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.DualNumberPeriods
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.AlignedDiagonalPoints
section

open scoped Matrix
open Matrix Module

namespace PeriodModule
namespace EigenperiodDiagonalMatrix
noncomputable section

variable {S K G : Type} [CommRing S] [Field K]

structure Eigs (ι : K →+* S) (σ : G → S →+* S) (χ : G → Sˣ) (t : S) (V : Set G) : Prop where
  fix : ∀ g ∈ V, ∀ b, σ g (ι b) = ι b
  tt : ∀ g ∈ V, σ g t = χ g * t
  tne : t ≠ 0
  eig : ∀ (q : S) (s : ℤ), (∀ g ∈ V, σ g q = ((χ g ^ s : Sˣ) : S) * q) →
    q = 0 ∨ ∃ n : ℕ, s = n ∧ ∃ b, q = ι b * t ^ n

variable {ι : K →+* S} {σ : G → S →+* S} {χ : G → Sˣ} {t : S} {V : Set G}

def charPowDiagonal (χ : G → Sˣ) (g : G) {κ : Type} [DecidableEq κ] (w : κ → ℤ) : Matrix κ κ S :=
  diagonal fun l => ((χ g ^ w l : Sˣ) : S)

theorem char_zpow_mul_zpow (g : G) (a b : ℤ) : ((χ g ^ a : Sˣ) : S) * ((χ g ^ b : Sˣ) : S) = ((χ g ^ (a + b) : Sˣ) : S) := by
  rw [← Units.val_mul, ← _root_.zpow_add]

theorem charPowDiagonal_mul_neg (g : G) {κ : Type} [Fintype κ] [DecidableEq κ] (w : κ → ℤ) : charPowDiagonal χ g w * charPowDiagonal χ g (-w) = 1 := by
  rw [charPowDiagonal, charPowDiagonal, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext l; rw [Pi.neg_apply, char_zpow_mul_zpow, add_neg_cancel, zpow_zero, _root_.Units.val_one]

theorem charPowDiagonal_neg_mul (g : G) {κ : Type} [Fintype κ] [DecidableEq κ] (w : κ → ℤ) : charPowDiagonal χ g (-w) * charPowDiagonal χ g w = 1 := by
  simpa using charPowDiagonal_mul_neg (S := S) (G := G) (χ := χ) g (-w)

theorem vanish (hE : Eigs ι σ χ t V) {q : S} {s : ℤ} (hs : s < 0)
    (h : ∀ g ∈ V, σ g q = ((χ g ^ s : Sˣ) : S) * q) : q = 0 := by
  rcases hE.eig q s h with h | ⟨n, hn, -⟩
  · exact h
  · omega

theorem coef (hE : Eigs ι σ χ t V) {q : S} (n : ℕ)
    (h : ∀ g ∈ V, σ g q = ((χ g ^ (n : ℤ) : Sˣ) : S) * q) : ∃ b, q = ι b * t ^ n := by
  rcases hE.eig q n h with h | ⟨n', hn, b, hb⟩
  · exact ⟨0, by rw [h, map_zero, zero_mul]⟩
  · obtain rfl : n = n' := by exact_mod_cast hn
    exact ⟨b, hb⟩

theorem pow_t (hE : Eigs ι σ χ t V) {g : G} (hg : g ∈ V) (n : ℕ) :
    σ g (t ^ n) = ((χ g ^ (n : ℤ) : Sˣ) : S) * t ^ n := by
  rw [map_pow, hE.tt g hg, mul_pow, zpow_natCast, Units.val_pow_eq_pow_val]

theorem mul_period_pow_cancel [IsDomain S] (hE : Eigs ι σ χ t V) {n : ℕ} {a b : S} (h : a * t ^ n = b * t ^ n) : a = b :=
  mul_right_cancel₀ (pow_ne_zero n hE.tne) h

theorem surj_of {I I' J : Type} [Fintype I] [Fintype I'] [Fintype J] (L : (J → K) →ₗ[K] (I → K))
    (Lb : (I' → K) →ₗ[K] (J → K)) (hk : _root_.LinearMap.ker L ≤ _root_.LinearMap.range Lb)
    (hc : _root_.Fintype.card J = _root_.Fintype.card I + _root_.Fintype.card I') : _root_.LinearMap.range L = ⊤ := by
  have h1 := LinearMap.finrank_range_add_finrank_ker L
  have h2 := Submodule.finrank_mono hk
  have h3 := LinearMap.finrank_range_le Lb
  rw [Module.finrank_fintype_fun_eq_card] at h1 h3
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fintype_fun_eq_card]
  have h4 := Submodule.finrank_le (_root_.LinearMap.range L)
  rw [Module.finrank_fintype_fun_eq_card] at h4
  omega

theorem card_split {ι1 ι2 κ : Type} [Fintype ι1] [Fintype ι2] [Fintype κ] (v : ι1 → ℤ) (v' : ι2 → ℤ)
    (w : κ → ℤ) (hw : _root_.Finset.univ.val.map w = _root_.Finset.univ.val.map v + _root_.Finset.univ.val.map v') (k : ℤ) :
    _root_.Fintype.card {j // k ≤ w j} = _root_.Fintype.card {i // k ≤ v' i} + _root_.Fintype.card {i // k ≤ v i} := by
  classical
  have := congrArg (fun M : Multiset ℤ => _root_.Multiset.card (M.filter (k ≤ ·))) hw
  simp only [Multiset.filter_add, Multiset.filter_map, Multiset.card_add, _root_.Multiset.card_map, Function.comp_def] at this
  simp only [Fintype.card_subtype, _root_.Finset.card, Finset.filter_val]
  rw [this]; exact Nat.add_comm _ _

end
end EigenperiodDiagonalMatrix
end PeriodModule
end
section

open scoped Matrix
open Matrix Module

namespace PeriodModule
namespace BlockTriangularEigenvector
noncomputable section
open EigenperiodDiagonalMatrix

variable {S K G : Type} [CommRing S] [Field K] {ι : K →+* S} {σ : G → S →+* S} {χ : G → Sˣ}
  {t : S} {V : Set G}
variable {ι1 ι2 κ : Type} [Fintype ι1] [Fintype ι2] [Fintype κ] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq κ]

def BlockTriangularCharMatrix (χ : G → Sˣ) (g : G) (v : ι1 → ℤ) (v' : ι2 → ℤ) (e : Matrix ι1 ι2 S) : Matrix (ι1 ⊕ ι2) (ι1 ⊕ ι2) S :=
  fromBlocks (charPowDiagonal χ g (-v)) e 0 (charPowDiagonal χ g (-v'))

omit [Fintype ι1] [Fintype ι2] [DecidableEq κ] in
theorem sum_dite_eq_sum_subtype₂ {R : Type} [AddCommMonoid R] (P : κ → Prop) [DecidablePred P] (f : {j // P j} → R) :
    ∑ j, (if h : P j then f ⟨j, h⟩ else 0) = ∑ j : {j // P j}, f j := by
  have h0 : ∑ j : {j // ¬ P j}, (if h : P j.1 then f ⟨j.1, h⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => dif_neg j.2
  rw [← Fintype.sum_subtype_add_sum_subtype P, h0, add_zero]
  exact Finset.sum_congr _root_.rfl fun j _ => by rw [dif_pos j.2]

theorem unit_move (g : G) {a b : S} (x y : ℤ) (h : ((χ g ^ (-x) : Sˣ) : S) * a = b * ((χ g ^ (-y) : Sˣ) : S)) :
    a = ((χ g ^ (x - y) : Sˣ) : S) * b := by
  have e1 : ((χ g ^ x : Sˣ) : S) * (((χ g ^ (-x) : Sˣ) : S) * a) = a := by
    rw [← mul_assoc, char_zpow_mul_zpow, add_neg_cancel, zpow_zero, _root_.Units.val_one, one_mul]
  rw [← e1, h, sub_eq_add_neg, ← char_zpow_mul_zpow]; ring

theorem Q_bot {v : ι1 → ℤ} {v' : ι2 → ℤ} {w : κ → ℤ} {e : G → Matrix ι1 ι2 S} {Q : Matrix (ι1 ⊕ ι2) κ S}
    (hT : ∀ g ∈ V, BlockTriangularCharMatrix χ g v v' (e g) * Q.map (σ g) = Q * charPowDiagonal χ g (-w)) {g : G} (hg : g ∈ V) (i : ι2) (j : κ) :
    σ g (Q (Sum.inr i) j) = ((χ g ^ (v' i - w j) : Sˣ) : S) * Q (Sum.inr i) j := by
  have := congrFun (congrFun (hT g hg) (Sum.inr i)) j
  simp only [BlockTriangularCharMatrix, charPowDiagonal, _root_.Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks_apply₂₁, fromBlocks_apply₂₂, _root_.Matrix.zero_apply,
    zero_mul, Finset.sum_const_zero, zero_add, diagonal_apply, ite_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, map_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Pi.neg_apply] at this
  exact unit_move g _ _ this

variable {v : ι1 → ℤ} {v' : ι2 → ℤ} {w : κ → ℤ} {e : G → Matrix ι1 ι2 S} {Q : Matrix (ι1 ⊕ ι2) κ S}
  {P : Matrix κ (ι1 ⊕ ι2) S}

theorem P_rel (hQP : Q * P = 1) (hPQ : P * Q = 1)
    (hT : ∀ g ∈ V, BlockTriangularCharMatrix χ g v v' (e g) * Q.map (σ g) = Q * charPowDiagonal χ g (-w)) {g : G} (hg : g ∈ V) :
    P.map (σ g) = charPowDiagonal χ g w * P * BlockTriangularCharMatrix χ g v v' (e g) := by
  have h1 : Q.map (σ g) * P.map (σ g) = 1 := by
    rw [← Matrix.map_mul, hQP, Matrix.map_one _ (map_zero _) (map_one _)]
  have h3 : charPowDiagonal χ g w * P * BlockTriangularCharMatrix χ g v v' (e g) * Q.map (σ g) = 1 := by
    rw [Matrix.mul_assoc, hT g hg, ← Matrix.mul_assoc, Matrix.mul_assoc (charPowDiagonal χ g w), hPQ, Matrix.mul_one, charPowDiagonal_mul_neg]
  calc P.map (σ g) = (charPowDiagonal χ g w * P * BlockTriangularCharMatrix χ g v v' (e g) * Q.map (σ g)) * P.map (σ g) := by
        rw [h3, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc _ (Q.map _), h1, Matrix.mul_one]

theorem P_top (hQP : Q * P = 1) (hPQ : P * Q = 1)
    (hT : ∀ g ∈ V, BlockTriangularCharMatrix χ g v v' (e g) * Q.map (σ g) = Q * charPowDiagonal χ g (-w)) {g : G} (hg : g ∈ V) (j : κ) (i : ι1) :
    σ g (P j (Sum.inl i)) = ((χ g ^ (w j - v i) : Sˣ) : S) * P j (Sum.inl i) := by
  have := congrFun (congrFun (_root_.PeriodModule.BlockTriangularEigenvector.P_rel hQP hPQ hT hg) j) (Sum.inl i)
  simp only [BlockTriangularCharMatrix, charPowDiagonal, _root_.Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₁, _root_.Matrix.zero_apply,
    mul_zero, Finset.sum_const_zero, add_zero, diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, map_apply, mul_ite, Pi.neg_apply] at this
  rw [this, sub_eq_add_neg, ← char_zpow_mul_zpow]; ring

omit [DecidableEq κ] in
theorem top_eig {x : ι1 ⊕ ι2 → S} {k : ℤ} {g : G}
    (hx : BlockTriangularCharMatrix χ g v v' (e g) *ᵥ (fun l => σ g (x l)) = fun l => ((χ g ^ (-k) : Sˣ) : S) * x l)
    (h0 : ∀ i, x (Sum.inr i) = 0) (i : ι1) :
    σ g (x (Sum.inl i)) = ((χ g ^ (v i - k) : Sˣ) : S) * x (Sum.inl i) := by
  have := congrFun hx (Sum.inl i)
  simp only [BlockTriangularCharMatrix, charPowDiagonal, _root_.Matrix.mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, h0,
    map_zero, mul_zero, Finset.sum_const_zero, add_zero, diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Pi.neg_apply] at this
  exact unit_move g _ _ (this.trans (mul_comm _ _))

theorem eig_x (hT : ∀ g ∈ V, BlockTriangularCharMatrix χ g v v' (e g) * Q.map (σ g) = Q * charPowDiagonal χ g (-w)) {c : κ → S} {k : ℤ} {g : G}
    (hg : g ∈ V) (hc : ∀ j, σ g (c j) = ((χ g ^ (w j - k) : Sˣ) : S) * c j) :
    BlockTriangularCharMatrix χ g v v' (e g) *ᵥ (fun l => σ g ((Q *ᵥ c) l)) = fun l => ((χ g ^ (-k) : Sˣ) : S) * (Q *ᵥ c) l := by
  have h1 : (fun l => σ g ((Q *ᵥ c) l)) = Q.map (σ g) *ᵥ (fun j => σ g (c j)) :=
    funext fun l => RingHom.map_mulVec (σ g) Q c l
  have h2 : charPowDiagonal χ g (-w) *ᵥ (fun j => σ g (c j)) = ((χ g ^ (-k) : Sˣ) : S) • c := by
    funext j
    rw [charPowDiagonal, mulVec_diagonal, hc, Pi.smul_apply, smul_eq_mul, ← mul_assoc, char_zpow_mul_zpow, Pi.neg_apply]
    congr 3; ring
  rw [h1, mulVec_mulVec, hT g hg, ← mulVec_mulVec, h2, mulVec_smul]
  rfl

end
end BlockTriangularEigenvector
end PeriodModule
end
section

open scoped Matrix
open Matrix Module

namespace PeriodModule
namespace EigenColumnLift
noncomputable section
open EigenperiodDiagonalMatrix BlockTriangularEigenvector

variable {S K G : Type} [CommRing S] [IsDomain S] [Field K] {ι : K →+* S} {σ : G → S →+* S} {χ : G → Sˣ}
  {t : S} {V : Set G}
variable {ι1 ι2 κ : Type} [Fintype ι1] [Fintype ι2] [Fintype κ] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq κ]
variable {v : ι1 → ℤ} {v' : ι2 → ℤ} {w : κ → ℤ} {e : G → Matrix ι1 ι2 S} {Q : Matrix (ι1 ⊕ ι2) κ S}
  {P : Matrix κ (ι1 ⊕ ι2) S}

def weightedCoordinateVector (ι : K →+* S) (t : S) (w : κ → ℤ) (k : ℤ) (a : {j // k ≤ w j} → K) : κ → S :=
  fun j => if h : k ≤ w j then ι (a ⟨j, h⟩) * t ^ (w j - k).toNat else 0

omit [IsDomain S] [Fintype κ] [DecidableEq κ] in
theorem cvec_eigenvector (hE : Eigs ι σ χ t V) {k : ℤ} (a : {j // k ≤ w j} → K) {g : G} (hg : g ∈ V) (j : κ) :
    σ g (weightedCoordinateVector ι t w k a j) = ((χ g ^ (w j - k) : Sˣ) : S) * weightedCoordinateVector ι t w k a j := by
  unfold weightedCoordinateVector; split_ifs with h
  · rw [map_mul, hE.fix g hg, pow_t hE hg, Int.toNat_of_nonneg (by omega)]; ring
  · rw [map_zero, mul_zero]

omit [IsDomain S] in
theorem eigen_mul_t_pow (hE : Eigs ι σ χ t V) {q : S} {a : ℤ} {g : G} (hg : g ∈ V) (hq : σ g q = ((χ g ^ a : Sˣ) : S) * q)
    (n : ℕ) : σ g (q * t ^ n) = ((χ g ^ (a + n) : Sˣ) : S) * (q * t ^ n) := by
  rw [map_mul, hq, pow_t hE hg, ← char_zpow_mul_zpow]; ring

omit [IsDomain S] [DecidableEq κ] [Fintype ι1] [Fintype ι2] [DecidableEq ι1] [DecidableEq ι2] in
theorem bot_formula {k : ℤ} (bq : ∀ i : ι2, k ≤ v' i → ∀ j : κ, k ≤ w j → K)
    (hbq : ∀ i hi j hj, Q (Sum.inr i) j * t ^ (w j - k).toNat = ι (bq i hi j hj) * t ^ (v' i - k).toNat)
    (hz : ∀ i, ¬ k ≤ v' i → ∀ j, k ≤ w j → Q (Sum.inr i) j * t ^ (w j - k).toNat = 0)
    (a : {j // k ≤ w j} → K) (i : ι2) :
    (Q *ᵥ weightedCoordinateVector ι t w k a) (Sum.inr i) = if h : k ≤ v' i then
      ι (∑ j : {j // k ≤ w j}, bq i h j.1 j.2 * a j) * t ^ (v' i - k).toNat else 0 := by
  simp only [_root_.Matrix.mulVec, dotProduct, weightedCoordinateVector, mul_dite, mul_zero]
  rw [sum_dite_eq_sum_subtype₂ (fun j => k ≤ w j) (fun j => Q (Sum.inr i) j.1 * (ι (a j) * t ^ (w j.1 - k).toNat))]
  split_ifs with h
  · rw [_root_.map_sum, Finset.sum_mul]
    refine Finset.sum_congr _root_.rfl fun j _ => ?_
    rw [mul_left_comm, hbq i h j.1 j.2, map_mul]; ring
  · exact Finset.sum_eq_zero fun j _ => by rw [mul_left_comm, hz i h j.1 j.2, mul_zero]

theorem ker_sub (hE : Eigs ι σ χ t V) (hPQ : P * Q = 1)
    (hT : ∀ g ∈ V, BlockTriangularCharMatrix χ g v v' (e g) * Q.map (σ g) = Q * charPowDiagonal χ g (-w)) {k : ℤ}
    (bq : ∀ i : ι2, k ≤ v' i → ∀ j : κ, k ≤ w j → K)
    (hbq : ∀ i hi j hj, Q (Sum.inr i) j * t ^ (w j - k).toNat = ι (bq i hi j hj) * t ^ (v' i - k).toNat)
    (hz : ∀ i, ¬ k ≤ v' i → ∀ j, k ≤ w j → Q (Sum.inr i) j * t ^ (w j - k).toNat = 0)
    (βp : ∀ j : κ, k ≤ w j → ∀ i : ι1, k ≤ v i → K)
    (hβ : ∀ j hj i hi, P j (Sum.inl i) * t ^ (v i - k).toNat = ι (βp j hj i hi) * t ^ (w j - k).toNat)
    (a : {j // k ≤ w j} → K) (ha : ∀ i (h : k ≤ v' i), ∑ j : {j // k ≤ w j}, bq i h j.1 j.2 * a j = 0) :
    ∃ γ : {i // k ≤ v i} → K, ∀ j : {j // k ≤ w j}, ∑ i : {i // k ≤ v i}, βp j.1 j.2 i.1 i.2 * γ i = a j := by
  obtain ⟨x, hxd⟩ : ∃ x, x = Q *ᵥ weightedCoordinateVector ι t w k a := ⟨_, _root_.rfl⟩
  have h0 : ∀ i, x (Sum.inr i) = 0 := fun i => by
    rw [hxd, bot_formula bq hbq hz]; split_ifs with h
    · rw [ha i h, map_zero, zero_mul]
    · rfl
  have hx : ∀ g ∈ V, BlockTriangularCharMatrix χ g v v' (e g) *ᵥ (fun l => σ g (x l)) = fun l => ((χ g ^ (-k) : Sˣ) : S) * x l :=
    fun g hg => hxd ▸ eig_x hT hg (cvec_eigenvector hE a hg)
  have htop : ∀ i (h : k ≤ v i), ∃ γ, x (Sum.inl i) = ι γ * t ^ (v i - k).toNat := fun i h =>
    _root_.PeriodModule.EigenperiodDiagonalMatrix.coef hE _ fun g hg => by rw [Int.toNat_of_nonneg (by omega)]; exact top_eig (hx g hg) h0 i
  have hzt : ∀ i, ¬ k ≤ v i → x (Sum.inl i) = 0 := fun i h =>
    _root_.PeriodModule.EigenperiodDiagonalMatrix.vanish hE (by omega) fun g hg => top_eig (hx g hg) h0 i
  choose γ hγ using htop
  refine ⟨fun i => γ i.1 i.2, fun j => ?_⟩
  have hc : weightedCoordinateVector ι t w k a = P *ᵥ x := by rw [hxd, mulVec_mulVec, hPQ, one_mulVec]
  have h1 := congrFun hc j.1
  rw [weightedCoordinateVector, dif_pos j.2] at h1
  have h2 : ∀ i, P j.1 (Sum.inl i) * x (Sum.inl i) = if h : k ≤ v i then
      ι (βp j.1 j.2 i h * γ i h) * t ^ (w j.1 - k).toNat else 0 := fun i => by
    split_ifs with h
    · rw [hγ i h, ← mul_assoc, mul_right_comm, hβ j.1 j.2 i h, map_mul]; ring
    · rw [hzt i h, mul_zero]
  simp only [_root_.Matrix.mulVec, dotProduct, Fintype.sum_sum_type, h0, mul_zero, Finset.sum_const_zero, add_zero, h2] at h1
  rw [sum_dite_eq_sum_subtype₂ (fun i => k ≤ v i) (fun i => ι (βp j.1 j.2 i.1 i.2 * γ i.1 i.2) * t ^ (w j.1 - k).toNat),
    ← Finset.sum_mul, ← _root_.map_sum] at h1
  exact (ι.injective (mul_period_pow_cancel hE h1)).symm

theorem exist_col (hE : Eigs ι σ χ t V) (hQP : Q * P = 1) (hPQ : P * Q = 1)
    (hT : ∀ g ∈ V, BlockTriangularCharMatrix χ g v v' (e g) * Q.map (σ g) = Q * charPowDiagonal χ g (-w))
    (hw : _root_.Finset.univ.val.map w = _root_.Finset.univ.val.map v + _root_.Finset.univ.val.map v') (i0 : ι2) :
    ∃ x : ι1 ⊕ ι2 → S, (∀ g ∈ V, BlockTriangularCharMatrix χ g v v' (e g) *ᵥ (fun l => σ g (x l)) =
      fun l => ((χ g ^ (-v' i0) : Sˣ) : S) * x l) ∧ ∀ i, x (Sum.inr i) = if i = i0 then 1 else 0 := by
  obtain ⟨k, hk⟩ : ∃ k, v' i0 = k := ⟨_, _root_.rfl⟩
  have hb : ∀ i (hi : k ≤ v' i) j (hj : k ≤ w j), ∃ b,
      Q (Sum.inr i) j * t ^ (w j - k).toNat = ι b * t ^ (v' i - k).toNat :=
    fun i hi j hj => _root_.PeriodModule.EigenperiodDiagonalMatrix.coef hE _ fun g hg => by
      rw [eigen_mul_t_pow hE hg (Q_bot hT hg i j), Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
      congr 3; ring
  choose bq hbq using hb
  have hz : ∀ i, ¬ k ≤ v' i → ∀ j, k ≤ w j → Q (Sum.inr i) j * t ^ (w j - k).toNat = 0 := fun i hi j hj =>
    _root_.PeriodModule.EigenperiodDiagonalMatrix.vanish hE (s := v' i - w j + ((w j - k).toNat : ℤ)) (by rw [Int.toNat_of_nonneg (by omega)]; omega)
      fun g hg => eigen_mul_t_pow hE hg (Q_bot hT hg i j) _
  have hβ' : ∀ j (hj : k ≤ w j) i (hi : k ≤ v i), ∃ β,
      P j (Sum.inl i) * t ^ (v i - k).toNat = ι β * t ^ (w j - k).toNat :=
    fun j hj i hi => _root_.PeriodModule.EigenperiodDiagonalMatrix.coef hE _ fun g hg => by
      rw [eigen_mul_t_pow hE hg (P_top hQP hPQ hT hg j i), Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
      congr 3; ring
  choose βp hβ using hβ'
  let L : ({j // k ≤ w j} → K) →ₗ[K] ({i // k ≤ v' i} → K) := Matrix.mulVecLin fun i j => bq i.1 i.2 j.1 j.2
  let Lb : ({i // k ≤ v i} → K) →ₗ[K] ({j // k ≤ w j} → K) := Matrix.mulVecLin fun j i => βp j.1 j.2 i.1 i.2
  have hker : _root_.LinearMap.ker L ≤ _root_.LinearMap.range Lb := fun a ha => by
    obtain ⟨γ, hγ⟩ := ker_sub hE hPQ hT bq hbq hz βp hβ a fun i h => congrFun (LinearMap.mem_ker.1 ha) ⟨i, h⟩
    exact ⟨γ, funext hγ⟩
  have hr := surj_of L Lb hker (_root_.PeriodModule.EigenperiodDiagonalMatrix.card_split v v' w hw k)
  obtain ⟨a, ha⟩ : _root_.Pi.single (⟨i0, hk.ge⟩ : {i // k ≤ v' i}) (1 : K) ∈ _root_.LinearMap.range L := hr ▸ _root_.Submodule.mem_top
  have hsum : ∀ i (h : k ≤ v' i), ∑ j : {j // k ≤ w j}, bq i h j.1 j.2 * a j = if i = i0 then 1 else 0 :=
    fun i h => by
      have := congrFun ha ⟨i, h⟩
      simp only [L, Pi.single_apply, Subtype.mk.injEq] at this
      exact this
  refine ⟨Q *ᵥ weightedCoordinateVector ι t w k a, fun g hg => by rw [hk]; exact eig_x hT hg (cvec_eigenvector hE a hg), fun i => ?_⟩
  rw [bot_formula bq hbq hz]
  split_ifs with h1 h2 h2
  · rw [hsum i h1, if_pos h2, map_one, one_mul, h2, hk, sub_self, Int.toNat_zero, pow_zero]
  · rw [hsum i h1, if_neg h2, map_zero, zero_mul]
  · exact absurd (h2 ▸ hk.ge) h1
  · rfl

theorem lift (hE : Eigs ι σ χ t V) (hQP : Q * P = 1) (hPQ : P * Q = 1)
    (hT : ∀ g ∈ V, BlockTriangularCharMatrix χ g v v' (e g) * Q.map (σ g) = Q * charPowDiagonal χ g (-w))
    (hw : _root_.Finset.univ.val.map w = _root_.Finset.univ.val.map v + _root_.Finset.univ.val.map v') :
    ∃ W : Matrix ι1 ι2 S, ∀ g ∈ V, charPowDiagonal χ g (-v) * W.map (σ g) + e g = W * charPowDiagonal χ g (-v') := by
  choose x hx1 hx2 using exist_col hE hQP hPQ hT hw
  refine ⟨_root_.Matrix.of fun i i0 => x i0 (Sum.inl i), fun g hg => ?_⟩
  ext i i0
  have := congrFun (hx1 i0 g hg) (Sum.inl i)
  simp only [BlockTriangularCharMatrix, charPowDiagonal, _root_.Matrix.mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, hx2,
    diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Pi.neg_apply,
    apply_ite (σ g), map_one, map_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq'] at this
  simp only [_root_.Matrix.add_apply, charPowDiagonal, diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply, Matrix.of_apply, Pi.neg_apply]
  linear_combination this

end
end EigenColumnLift
end PeriodModule
end
section

open PadicHodge PadicHodge.G

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace DeRhamCyclotomicEigenperiod
noncomputable section
open EigenperiodDiagonalMatrix

variable {p : ℕ} [Fact p.Prime]

def cyclotomicCharacterBdRPlus (g : Γ p) : (BdRPlus p)ˣ := Units.map (fD p).toMonoidHom (epsL g)

theorem coe_cyclotomicCharacterBdRPlus_zpow (g : Γ p) (s : ℤ) :
    ((cyclotomicCharacterBdRPlus g ^ s : (BdRPlus p)ˣ) : BdRPlus p) = fD p ((epsL g ^ s : (Qp p)ˣ) : Qp p) := by
  rw [cyclotomicCharacterBdRPlus, ← map_zpow, Units.coe_map]; rfl

theorem diagonal_eq_charPowDiagonal (g : Γ p) {ι : Type} [DecidableEq ι] (w : ι → ℤ) :
    Matrix.diagonal (fun l => fD p ((epsL g ^ w l : (Qp p)ˣ) : Qp p)) = charPowDiagonal cyclotomicCharacterBdRPlus g w := by
  simp only [charPowDiagonal, coe_cyclotomicCharacterBdRPlus_zpow]

theorem t_bdRPlus_ne_zero : W.tD p ≠ 0 := W.tBdRPlus_associated_xi.ne_zero_iff.2 xB_ne_zero

theorem unit_dec {q : BdRPlus p} (hq : q ≠ 0) : ∃ (n : ℕ) (u : BdRPlus p), IsUnit u ∧ q = W.tD p ^ n * u := by
  obtain ⟨n, u, rfl⟩ := D_fac hq
  obtain ⟨c, hc⟩ := W.tBdRPlus_associated_xi (p := p)
  refine ⟨n, (c : BdRPlus p) ^ n * u, (c.isUnit.pow n).mul u.isUnit, ?_⟩
  rw [← hc, mul_pow, mul_assoc]

theorem expo (V : Subgroup (Γ p)) (hV : IsOpen (V : Set (Γ p))) {n : ℕ} {u : BdRPlus p} (hu : IsUnit u) {s : ℤ}
    (h : ∀ g ∈ V, σDp g (W.tD p ^ n * u) = fD p ((epsL g ^ s : (Qp p)ˣ) : Qp p) * (W.tD p ^ n * u)) :
    s = n ∧ ∀ g ∈ V, σDp g u = u := by
  have key : ∀ g ∈ V, σDp g u = fD p ((epsL g ^ (s - n) : (Qp p)ˣ) : Qp p) * u := fun g hg => by
    have h1 := h g hg
    rw [map_mul, map_pow, W.galois_tBdRPlus] at h1
    have e : fD p ((epsL g ^ s : (Qp p)ˣ) : Qp p) =
        fD p ((epsL g ^ (s - n) : (Qp p)ˣ) : Qp p) * fD p (epsL g) ^ n := by
      rw [← map_pow, ← map_mul, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add,
        sub_add_cancel]
    rw [e, mul_pow] at h1
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero n ((map_ne_zero (fD p)).2 (epsL g).ne_zero))
      (pow_ne_zero n (t_bdRPlus_ne_zero (p := p))))
    linear_combination h1
  have hs : s - n = 0 := by
    by_contra hne
    refine (D_unit u).1 hu ((PadicHodge.tate V hV (thD p u)).2 (s - n) hne fun g hg => ?_)
    rw [← thetaBdR_galois, key g hg, map_mul, thetaBdR_algClosureToBdRPlus]
  refine ⟨by omega, fun g hg => ?_⟩
  rw [key g hg, hs, zpow_zero, Units.val_one, map_one, one_mul]

theorem zero_of (V : Subgroup (Γ p)) (hV : IsOpen (V : Set (Γ p))) {y : BdRPlus p} (h : ∀ g ∈ V, σDp g y = y)
    (h0 : thD p y = 0) : y = 0 := by
  by_contra hy
  obtain ⟨n, u, hu, rfl⟩ := unit_dec hy
  obtain ⟨e1, -⟩ := expo V hV hu (s := 0) fun g hg => by
    rw [zpow_zero, Units.val_one, map_one, one_mul]; exact h g hg
  obtain rfl : n = 0 := by omega
  rw [pow_zero, one_mul] at h0
  exact (D_unit u).1 hu h0

def fixedFieldToDeRhamPlus (V : Subgroup (Γ p)) : IntermediateField.fixedField V →+* BdRPlus p :=
  (fD p).comp (IntermediateField.fixedField V).val.toRingHom

theorem inv_fix (V : Subgroup (Γ p)) (hV : IsOpen (V : Set (Γ p))) {y : BdRPlus p} (h : ∀ g ∈ V, σDp g y = y) :
    ∃ b, y = fixedFieldToDeRhamPlus V b := by
  have hθ : ∀ g ∈ V, σC g (thD p y) = thD p y := fun g hg => by rw [← thetaBdR_galois, h g hg]
  obtain ⟨a, ha, he⟩ := (PadicHodge.tate V hV (thD p y)).1 hθ
  refine ⟨⟨a, (IntermediateField.mem_fixedField_iff _ _).2 ha⟩, ?_⟩
  have := zero_of V hV (y := y - fD p a) (fun g hg => by rw [map_sub, h g hg, galois_algClosureToBdRPlus, ha g hg])
    (by rw [map_sub, thetaBdR_algClosureToBdRPlus, he, sub_self])
  exact sub_eq_zero.1 this

theorem eigs (V : Subgroup (Γ p)) (hV : IsOpen (V : Set (Γ p))) :
    Eigs (fixedFieldToDeRhamPlus V) (fun g => σDp g) cyclotomicCharacterBdRPlus (W.tD p) (V : Set (Γ p)) where
  fix g hg b := by
    change σDp g (fD p b.1) = fD p b.1
    rw [galois_algClosureToBdRPlus, (IntermediateField.mem_fixedField_iff _ _).1 b.2 g hg]
  tt g hg := by rw [W.galois_tBdRPlus, cyclotomicCharacterBdRPlus, Units.coe_map]; rfl
  tne := t_bdRPlus_ne_zero
  eig q s h := by
    by_cases hq : q = 0
    · exact Or.inl hq
    right
    obtain ⟨n, u, hu, rfl⟩ := unit_dec hq
    obtain ⟨e1, e2⟩ := expo V hV hu fun g hg => by rw [h g hg, coe_cyclotomicCharacterBdRPlus_zpow]
    obtain ⟨b, rfl⟩ := inv_fix V hV e2
    exact ⟨n, e1, b, mul_comm _ _⟩

end
end DeRhamCyclotomicEigenperiod
end PeriodModule
end
section

open scoped Matrix
open Matrix

namespace PeriodModule
namespace EigenbasisInductionStep
noncomputable section

variable {S : Type} [CommRing S] (σ : S →+* S) {n κ : Type} [Fintype n] [DecidableEq n] [Fintype κ]
  [DecidableEq κ]

theorem r_of {R N D D' : Matrix n n S} (h1 : D * D' = 1) (hN : R * N.map σ * D = N) : R * N.map σ = N * D' :=
  calc R * N.map σ = R * N.map σ * (D * D') := by rw [h1, Matrix.mul_one]
    _ = (R * N.map σ * D) * D' := by simp only [Matrix.mul_assoc]
    _ = N * D' := by rw [hN]

theorem map_inv {N Ni : Matrix n n S} (h : N * Ni = 1) : N.map σ * Ni.map σ = 1 := by
  rw [← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]

theorem step_T {R d N1 N1i N2 N2i D1 D1' D2 D2' : Matrix n n S} (i1 : N1i * N1 = 1) (i1' : N1 * N1i = 1)
    (i2 : N2i * N2 = 1) (i2' : N2 * N2i = 1) (h1 : D1 * D1' = 1) (h2 : D2 * D2' = 1)
    (hN1 : R * N1.map σ * D1 = N1) (hN2 : R * N2.map σ * D2 = N2) (Mr : Matrix (n ⊕ n) κ S)
    {Dw Dw' : Matrix κ κ S} (hw : Dw * Dw' = 1) (hM : fromBlocks R d 0 R * Mr.map σ * Dw = Mr) :
    fromBlocks D1' (N1i * d * N2.map σ) 0 D2' * (fromBlocks N1i 0 0 N2i * Mr).map σ =
      fromBlocks N1i 0 0 N2i * Mr * Dw' := by
  have a1 : fromBlocks N1i 0 0 N2i * fromBlocks N1 0 0 N2 = (1 : Matrix (n ⊕ n) (n ⊕ n) S) := by
    rw [fromBlocks_multiply, ← fromBlocks_one]; simp [i1, i2]
  have a2 : fromBlocks N1 0 0 N2 * fromBlocks N1i 0 0 N2i = (1 : Matrix (n ⊕ n) (n ⊕ n) S) := by
    rw [fromBlocks_multiply, ← fromBlocks_one]; simp [i1', i2']
  have hNT : fromBlocks N1 0 0 N2 * fromBlocks D1' (N1i * d * N2.map σ) 0 D2' =
      fromBlocks R d 0 R * (fromBlocks N1 0 0 N2).map σ := by
    rw [fromBlocks_map, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.map_zero _ (map_zero σ), Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      r_of σ h1 hN1, r_of σ h2 hN2, ← Matrix.mul_assoc, i1', Matrix.one_mul]
  have hB : fromBlocks R d 0 R * Mr.map σ = Mr * Dw' :=
    calc fromBlocks R d 0 R * Mr.map σ = fromBlocks R d 0 R * Mr.map σ * (Dw * Dw') := by rw [hw, Matrix.mul_one]
      _ = (fromBlocks R d 0 R * Mr.map σ * Dw) * Dw' := by simp only [Matrix.mul_assoc]
      _ = Mr * Dw' := by rw [hM]
  have hTN : fromBlocks D1' (N1i * d * N2.map σ) 0 D2' * (fromBlocks N1i 0 0 N2i).map σ =
      fromBlocks N1i 0 0 N2i * fromBlocks R d 0 R :=
    calc _ = (fromBlocks N1i 0 0 N2i * fromBlocks N1 0 0 N2) * fromBlocks D1' (N1i * d * N2.map σ) 0 D2' *
          (fromBlocks N1i 0 0 N2i).map σ := by rw [a1, Matrix.one_mul]
      _ = fromBlocks N1i 0 0 N2i * ((fromBlocks N1 0 0 N2 * fromBlocks D1' (N1i * d * N2.map σ) 0 D2') *
          (fromBlocks N1i 0 0 N2i).map σ) := by simp only [Matrix.mul_assoc]
      _ = fromBlocks N1i 0 0 N2i * (fromBlocks R d 0 R * ((fromBlocks N1 0 0 N2).map σ *
          (fromBlocks N1i 0 0 N2i).map σ)) := by rw [hNT]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [map_inv σ a2, Matrix.mul_one]
  rw [Matrix.map_mul, ← Matrix.mul_assoc, hTN, Matrix.mul_assoc, hB, ← Matrix.mul_assoc]

theorem step_Z {R d N1 N1i N2 N2i D1 D1' D2 D2' W : Matrix n n S} (i1' : N1 * N1i = 1)
    (i2 : N2i * N2 = 1) (i2' : N2 * N2i = 1) (h1 : D1 * D1' = 1) (h2 : D2 * D2' = 1)
    (hN1 : R * N1.map σ * D1 = N1) (hN2 : R * N2.map σ * D2 = N2)
    (hW : D1' * W.map σ + N1i * d * N2.map σ = W * D2') :
    d = N1 * W * N2i * R - R * (N1 * W * N2i).map σ := by
  have hRi : N2i * R = D2' * N2i.map σ := by
    calc N2i * R = N2i * R * (N2.map σ * N2i.map σ) := by rw [map_inv σ i2', Matrix.mul_one]
      _ = N2i * (R * N2.map σ) * N2i.map σ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [r_of σ h2 hN2, ← Matrix.mul_assoc, i2, Matrix.one_mul]
  have hW' : W * D2' - D1' * W.map σ = N1i * d * N2.map σ := by rw [← hW, add_sub_cancel_left]
  calc d = N1 * (N1i * d * N2.map σ) * N2i.map σ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, i1', Matrix.one_mul, Matrix.mul_assoc, map_inv σ i2',
          Matrix.mul_one]
    _ = N1 * (W * D2' - D1' * W.map σ) * N2i.map σ := by rw [hW']
    _ = N1 * W * (D2' * N2i.map σ) - (N1 * D1') * W.map σ * N2i.map σ := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = N1 * W * (N2i * R) - (R * N1.map σ) * W.map σ * N2i.map σ := by rw [hRi, r_of σ h1 hN1]
    _ = _ := by simp only [Matrix.map_mul, Matrix.mul_assoc]

end
end EigenbasisInductionStep
end PeriodModule
end
section

open scoped Matrix
open Matrix PadicHodge

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace InverseBlockRows
noncomputable section
open EigenperiodDiagonalMatrix BlockTriangularEigenvector EigenColumnLift DeRhamCyclotomicEigenperiod EigenbasisInductionStep

variable {S : Type} [CommRing S] {m : ℕ} {κ : Type}

theorem rows (A : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) S) (X : Matrix (Fin (m + m)) κ S) :
    (reindex finSumFinEquiv finSumFinEquiv A * X).submatrix finSumFinEquiv id =
      A * X.submatrix finSumFinEquiv id := by
  ext i j
  simp only [submatrix_apply, mul_apply, reindex_apply, id]
  rw [← Equiv.sum_comp finSumFinEquiv]
  simp

theorem submatrix_finSumFinEquiv_mul {n : Type} [Fintype n] (X : Matrix (Fin (m + m)) n S) (Y : Matrix n κ S) :
    (X * Y).submatrix finSumFinEquiv id = X.submatrix finSumFinEquiv id * Y := by
  ext i j; simp [mul_apply]

theorem inv_rows (M : GL (Fin (m + m)) S) :
    M.val.submatrix finSumFinEquiv id * (M⁻¹).val.submatrix id finSumFinEquiv = 1 := by
  change M.val.submatrix finSumFinEquiv (Equiv.refl _) * (M⁻¹).val.submatrix (Equiv.refl _) finSumFinEquiv = 1
  rw [submatrix_mul_equiv, Units.mul_inv, submatrix_one_equiv]

theorem inv_rows' (M : GL (Fin (m + m)) S) :
    (M⁻¹).val.submatrix id finSumFinEquiv * M.val.submatrix finSumFinEquiv id = 1 := by
  rw [submatrix_mul_equiv, Units.inv_mul, submatrix_id_id]

theorem blk_inv {n : Type} [Fintype n] [DecidableEq n] {A Ai B Bi : Matrix n n S} (h1 : Ai * A = 1)
    (h2 : Bi * B = 1) : fromBlocks Ai 0 0 Bi * fromBlocks A 0 0 B = 1 := by
  rw [fromBlocks_multiply, ← fromBlocks_one]; simp [h1, h2]

end
end InverseBlockRows

open EigenperiodDiagonalMatrix BlockTriangularEigenvector EigenColumnLift DeRhamCyclotomicEigenperiod EigenbasisInductionStep InverseBlockRows in
theorem tanF (p : ℕ) [Fact p.Prime] (hL : PhiModuleTheory.T.DeRhamBasisLaws p) : TangentFixedEmbeddingDeRham p := by
  intro E _ H m ρ₀ ρ B δ a b _ _ _ hB hD
  obtain ⟨hBr, wB, -, U0, M, hU0, hM⟩ := hD
  have hblk : PhiModuleTheory.T.Blk H B (toL ρ₀) (toL ρ₀) := fun g hg => ⟨_, hB g hg⟩
  obtain ⟨w1, w2, ⟨U1, N1, hU1, hN1⟩, ⟨U2, N2, hU2, hN2⟩, hw⟩ :=
    hL.blk m m H B (toL ρ₀) (toL ρ₀) δ wB hBr hblk ⟨U0, M, hU0, hM⟩
  have hV : IsOpen ((H ⊓ U0 ⊓ U1 ⊓ U2 : Subgroup (Γ p)) : Set (Γ p)) := ((hBr.1.inter hU0).inter hU1).inter hU2
  let f : Qp p → BdRPlus p := fun x => G.fD p (δ⁻¹ x)
  have f0 : f 0 = 0 := by simp [f]
  let R : Γ p → Matrix (Fin m) (Fin m) (BdRPlus p) := fun g => (ρ₀ g).val.map fun a => G.fD p (δ⁻¹ (a : Qp p))
  let d : Γ p → Matrix (Fin m) (Fin m) (BdRPlus p) := fun g =>
    ((ρ g).map epsP).map fun a => G.fD p (δ⁻¹ (a : Qp p))
  have eR : ∀ g, ((toL ρ₀) g).val.map f = R g := fun g => rfl
  have eB : ∀ g ∈ H, (B g).val.map f = reindex finSumFinEquiv finSumFinEquiv (fromBlocks (R g) (d g) 0 (R g)) :=
    fun g hg => by
      rw [hB g hg, reindex_apply, reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero _ f0]; rfl
  let Mr : Matrix (Fin m ⊕ Fin m) (Fin (m + m)) (BdRPlus p) := M.val.submatrix finSumFinEquiv id
  have hMr : ∀ g ∈ H ⊓ U0 ⊓ U1 ⊓ U2, fromBlocks (R g) (d g) 0 (R g) * Mr.map (σDp g) * charPowDiagonal cyclotomicCharacterBdRPlus g wB = Mr :=
    fun g hg => by
      have hMg := hM g hg.1.1.2
      rw [show ((B g).val.map fun x => G.fD p (δ⁻¹ x)) = _ from eB g hg.1.1.1, diagonal_eq_charPowDiagonal] at hMg
      have := congrArg (fun X => X.submatrix finSumFinEquiv id) hMg
      rw [Matrix.mul_assoc, rows, submatrix_finSumFinEquiv_mul] at this
      rw [Matrix.mul_assoc]; exact this
  let Q := fromBlocks (N1⁻¹).val 0 0 (N2⁻¹).val * Mr
  let P := (M⁻¹).val.submatrix id finSumFinEquiv * fromBlocks N1.val 0 0 N2.val
  have hQP : Q * P = 1 := by
    simp only [Q, P, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Mr, inv_rows, Matrix.one_mul, blk_inv (Units.inv_mul N1) (Units.inv_mul N2)]
  have hPQ : P * Q = 1 := by
    simp only [Q, P, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (fromBlocks N1.val 0 0 N2.val), blk_inv (Units.mul_inv N1) (Units.mul_inv N2),
      Matrix.one_mul, inv_rows']
  have hN1g : ∀ g ∈ H ⊓ U0 ⊓ U1 ⊓ U2, R g * N1.val.map (σDp g) * charPowDiagonal cyclotomicCharacterBdRPlus g w1 = N1.val := fun g hg => by
    rw [← eR, ← diagonal_eq_charPowDiagonal]; exact hN1 g hg.1.2
  have hN2g : ∀ g ∈ H ⊓ U0 ⊓ U1 ⊓ U2, R g * N2.val.map (σDp g) * charPowDiagonal cyclotomicCharacterBdRPlus g w2 = N2.val := fun g hg => by
    rw [← eR, ← diagonal_eq_charPowDiagonal]; exact hN2 g hg.2
  have hT : ∀ g ∈ ((H ⊓ U0 ⊓ U1 ⊓ U2 : Subgroup (Γ p)) : Set (Γ p)),
      BlockTriangularCharMatrix cyclotomicCharacterBdRPlus g w1 w2 ((N1⁻¹).val * d g * N2.val.map (σDp g)) * Q.map (σDp g) = Q * charPowDiagonal cyclotomicCharacterBdRPlus g (-wB) :=
    fun g hg => step_T (σDp g) (Units.inv_mul N1) (Units.mul_inv N1) (Units.inv_mul N2) (Units.mul_inv N2)
      (charPowDiagonal_mul_neg g w1) (charPowDiagonal_mul_neg g w2) (hN1g g hg) (hN2g g hg) Mr (charPowDiagonal_mul_neg g wB) (hMr g hg)
  obtain ⟨W, hW⟩ := lift (eigs _ hV) hQP hPQ hT hw
  refine ⟨H ⊓ U0 ⊓ U1 ⊓ U2, N1.val * W * (N2⁻¹).val, hV, fun h _ hU => ?_⟩
  exact step_Z (σDp h) (Units.mul_inv N1) (Units.inv_mul N2) (Units.mul_inv N2) (charPowDiagonal_mul_neg h w1) (charPowDiagonal_mul_neg h w2)
    (hN1g h hU) (hN2g h hU) (hW h hU)

end PeriodModule
end
section

open PadicHodge PadicHodge.G PeriodModule.DualNumberPeriodSplitting
open scoped Matrix

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace DualNumberCompoundDivisibility
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem coef_dualNumber : Coef p (IntegralDualNumber E) := (BreuilKisin.fn p (IntegralDualNumber E) finiteFree_DN).1

theorem red_div {ι : Type} {k : Sg E → ℕ} {x : ι → BmaxPlusWithCoefficients p (IntegralDualNumber E)}
    (hx : ∀ σ i, xiD p (IntegralDualNumber E) ^ k σ ∣ xD (inE E) (eS E σ) * iota p (IntegralDualNumber E) (x i)) (σ : Sg E) (i : ι) :
    xiD p (OE E) ^ k σ ∣ eS E σ * iota p (OE E) (pE E (x i)) := by
  obtain ⟨c, hc⟩ := hx σ i
  refine ⟨xD (prE E) c, ?_⟩
  have h1 := congrArg (xD (prE E)) hc
  have hid : (prE E).comp (inE E) = AlgHom.id ℤ_[p] (OE E) := by ext a; simp
  rw [map_mul, map_mul, map_pow, xD_xiD, xD_xD_eq_comp, hid, xD_id_apply,
    ← (PadicHodge.nat (p := p)).iota_x (IntegralDualNumber E) (OE E) (prE E) coef_dualNumber (PeriodCoefficientDivisibility.isCoefficientRing_integers E)] at h1
  exact h1

theorem prod_tz_eq_tz_sum {ι : Type} (s : Finset ι) (f : ι → ℤ) : ∏ l ∈ s, CyclotomicPeriodPowers.tz p (f l) = CyclotomicPeriodPowers.tz p (∑ l ∈ s, f l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [CyclotomicPeriodPowers.tz]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, CyclotomicPeriodPowers.t_zpow_add]

theorem compound_dmat_eq_mul_diagonal {m i : ℕ} (M : Matrix (Fin m) (Fin m) (BdRPlus p)) (w : Fin m → ℤ) :
    cmp i (CyclotomicPeriodPowers.invariantBasisMatrix M w) = (cmp i M).map (W.dD p) *
      Matrix.diagonal fun I : Sub m i => CyclotomicPeriodPowers.tz p (∑ l ∈ I.1, w l) := by
  rw [CyclotomicPeriodPowers.invariantBasisMatrix, CauchyBinetCompoundMatrix.cmp_mul, CompoundMinorVanishing.cmp_map, CompoundMinorVanishing.cmp_diag]
  congr 2
  funext I
  exact prod_tz_eq_tz_sum _ _

theorem high_div (σ : Sg E) {m i : ℕ} (hi : i ≤ m) (M : GL (Fin m) (BdRPlus p)) (w : Fin m → ℤ)
    (hw : StrictMono w) (q : (BdRPlus p)ˣ) (G : ℕ) (e : ℤ) (K : ℕ)
    (hK : (K : ℤ) = G - e + ∑ l ∈ (CoboundaryLowerPart.top i hi).1, w l) (u : Sub m i → BmaxPlusWithCoefficients p (OE E))
    (hα : ∀ I, ∃ a, DeRhamOfCoboundary.al i (CyclotomicPeriodPowers.tz p (G - e) * W.dD p ((q⁻¹ : (BdRPlus p)ˣ) : BdRPlus p))
      (CyclotomicPeriodPowers.invariantBasisMatrix M.val w) (DualNumberInvariantKernel.DeRhamImage σ u) I = W.dD p a)
    (h0 : DeRhamOfCoboundary.al i (CyclotomicPeriodPowers.tz p (G - e) * W.dD p ((q⁻¹ : (BdRPlus p)ˣ) : BdRPlus p))
      (CyclotomicPeriodPowers.invariantBasisMatrix M.val w) (DualNumberInvariantKernel.DeRhamImage σ u) (CoboundaryLowerPart.top i hi) = 0) :
    ∀ J, ∃ z, PeriodEmbeddingComponent.Φ σ (u J) = W.tD p ^ (K + 1) * z := by
  set r := CyclotomicPeriodPowers.tz p (G - e) * W.dD p ((q⁻¹ : (BdRPlus p)ˣ) : BdRPlus p)
  set α := DeRhamOfCoboundary.al i r (CyclotomicPeriodPowers.invariantBasisMatrix M.val w) (DualNumberInvariantKernel.DeRhamImage σ u)
  set T := CoboundaryLowerPart.top i hi
  have hr0 : IsUnit r := (CyclotomicPeriodPowers.isUnit_tz _).mul ((Units.isUnit _).map (W.dD p))
  have hX := DeRhamOfCoboundary.eq_smul_compound_mulVec r hr0 _ (CyclotomicPeriodPowers.isUnit_det_dmat M w) (DualNumberInvariantKernel.DeRhamImage σ u)
  choose a ha using hα
  let n : Sub m i → ℕ := fun I => (∑ l ∈ I.1, w l - (∑ l ∈ T.1, w l + 1)).toNat
  have htz : ∀ I, I ≠ T → CyclotomicPeriodPowers.tz p (∑ l ∈ I.1, w l) =
      CyclotomicPeriodPowers.tz p (∑ l ∈ T.1, w l + 1) * W.dD p (W.tD p ^ n I) := by
    intro I hI
    have h1 : ∑ l ∈ T.1, w l + 1 ≤ ∑ l ∈ I.1, w l := InitialSubsetWeightSum.sum_top_lt w hw hi I hI
    rw [map_pow, ← CyclotomicPeriodPowers.tz_natCast, ← CyclotomicPeriodPowers.t_zpow_add]
    congr 1
    simp only [n]
    omega
  intro J
  let z : BdRPlus p := ((q⁻¹ : (BdRPlus p)ˣ) : BdRPlus p) *
    ∑ I, (cmp i M.val J I * (if I = T then 0 else W.tD p ^ n I * a I))
  refine ⟨z, W.dD_injective ?_⟩
  have hJ := congrFun hX J
  simp only [DualNumberInvariantKernel.DeRhamImage] at hJ
  rw [hJ, Pi.smul_apply, smul_eq_mul, compound_dmat_eq_mul_diagonal, ← Matrix.mulVec_mulVec,
    show (Matrix.diagonal (fun I : Sub m i => CyclotomicPeriodPowers.tz p (∑ l ∈ I.1, w l)) *ᵥ α) =
      fun I => CyclotomicPeriodPowers.tz p (∑ l ∈ I.1, w l) * α I from funext (Matrix.mulVec_diagonal _ _)]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, z, map_mul, map_sum, map_pow]
  have hr : r * CyclotomicPeriodPowers.tz p (∑ l ∈ T.1, w l + 1) = W.dD p (W.tD p) ^ (K + 1) * W.dD p ((q⁻¹ : (BdRPlus p)ˣ) : BdRPlus p) := by
    simp only [r]
    rw [mul_comm (CyclotomicPeriodPowers.tz p (G - e)), mul_assoc, ← CyclotomicPeriodPowers.t_zpow_add, ← CyclotomicPeriodPowers.tz_natCast]
    rw [show ((↑(K + 1) : ℤ)) = G - e + (∑ l ∈ T.1, w l + 1) by push_cast; rw [hK]; ring]
    ring
  have hsum : (∑ I, W.dD p (cmp i M.val J I) * (CyclotomicPeriodPowers.tz p (∑ l ∈ I.1, w l) * α I)) =
      CyclotomicPeriodPowers.tz p (∑ l ∈ T.1, w l + 1) *
        ∑ I, W.dD p (cmp i M.val J I) * W.dD p (if I = T then 0 else W.tD p ^ n I * a I) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases hI : I = T
    · rw [if_pos hI, hI, h0]
      simp
    · rw [if_neg hI, htz I hI, ha I, RingHom.map_mul]
      ring
  rw [hsum]
  conv_rhs => rw [← mul_assoc, ← hr]
  ring

end
end DualNumberCompoundDivisibility
end PeriodModule
end
section

open PadicHodge PadicHodge.G

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace UnramifiedDeformationCoboundary
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem nu_frob : ∃ F : Γ p, UnramifiedAdditiveCharacter.nu F = 1 := by
  obtain ⟨F, hF⟩ := PhiModuleTheory.G.FrobeniusAtLevel.ex_frob (p := p)
  refine ⟨F, UnramifiedAdditiveCharacter.alg_inj ?_⟩
  have h1 : σA F (UnramifiedAdditiveCharacter.bz p) = φA (UnramifiedAdditiveCharacter.bz p) := by
    ext n
    change σF F ((UnramifiedAdditiveCharacter.bz p).coeff n) = (φA (UnramifiedAdditiveCharacter.bz p)).coeff n
    simp only [UnramifiedAdditiveCharacter.bz, WittVector.map_coeff]
    refine (hF _ (Subtype.prop _)).trans ?_
    simp [φA, WittVector.map_coeff, frobenius_def]
  have h2 := UnramifiedAdditiveCharacter.nu_spec F
  rw [h1, UnramifiedAdditiveCharacter.frobenius_bz_eq_add_one] at h2
  rw [map_one]
  linear_combination -h2

theorem nu_pow (g : Γ p) (n : ℕ) : UnramifiedAdditiveCharacter.nu (g ^ n) = n * UnramifiedAdditiveCharacter.nu g := by
  induction n with
  | zero =>
    have := UnramifiedAdditiveCharacter.nu_mul (1 : Γ p) 1
    simp only [mul_one] at this
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    linear_combination -this
  | succ n ih => rw [pow_succ, UnramifiedAdditiveCharacter.nu_mul, ih]; push_cast; ring

theorem nu_open {V : Subgroup (Γ p)} (hV : IsOpen (V : Set (Γ p))) : ∃ y ∈ V, UnramifiedAdditiveCharacter.nu y ≠ 0 := by
  obtain ⟨F, hF⟩ := nu_frob (p := p)
  have : Finite (Γ p ⧸ V) := Subgroup.quotient_finite_of_isOpen _ hV
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨F ^ V.normalCore.index, V.normalCore_le (V.normalCore.pow_index_mem F), ?_⟩
  rw [nu_pow, hF, mul_one]
  exact_mod_cast Subgroup.FiniteIndex.index_ne_zero

variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem σR_ψ (σ : Sg E) {g : Γ p} (hg : g ∈ PeriodCoefficientDivisibility.ConjugatesFixingSubgroup E) (a : OE E) : PeriodRingGaloisLift.σR g (DualNumberInvariantKernel.ψ σ a) = DualNumberInvariantKernel.ψ σ a := by
  rw [DualNumberInvariantKernel.ψ, RingHom.comp_apply, RingHom.comp_apply, PeriodEmbeddingComponent.Φ_aB, PeriodRingGaloisLift.σR_d, galois_algClosureToBdRPlus, PeriodCoefficientDivisibility.apply_embedding_eq_of_mem_UE hg]

theorem σR_inv (g : Γ p) {x : BdR p} (hx : IsUnit x) (h : PeriodRingGaloisLift.σR g x = x) :
    PeriodRingGaloisLift.σR g (Ring.inverse x) = Ring.inverse x := by
  obtain ⟨u, rfl⟩ := hx
  rw [Ring.inverse_unit]
  have : PeriodRingGaloisLift.σR g ((u⁻¹ : (BdR p)ˣ) : BdR p) * PeriodRingGaloisLift.σR g u = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  rw [h] at this
  calc PeriodRingGaloisLift.σR g ((u⁻¹ : (BdR p)ˣ) : BdR p) = PeriodRingGaloisLift.σR g ((u⁻¹ : (BdR p)ˣ) : BdR p) * (u * ((u⁻¹ : (BdR p)ˣ) : BdR p)) := by
        rw [Units.mul_inv, mul_one]
    _ = ((u⁻¹ : (BdR p)ˣ) : BdR p) := by rw [← mul_assoc, this, one_mul]

theorem embeddingToDeRham_algebraMap_padicInt (σ : Sg E) (z : ℤ_[p]) : DualNumberInvariantKernel.φσ σ (algebraMap ℤ_[p] (OE E) z) = aD p (algebraMap ℤ_[p] (Ainf p) z) := by
  show PeriodEmbeddingComponent.Φ σ (BreuilKisin.aB _ _) = _
  rw [PeriodEmbeddingComponent.Φ_aB, ← algClosureToBdRPlus_padicInt]
  congr 1
  have e : (⟨((algebraMap ℤ_[p] (OE E) z : OE E) : Qp p), (algebraMap ℤ_[p] (OE E) z).2.1⟩ : E) =
      algebraMap ℚ_[p] E (z : ℚ_[p]) := Subtype.ext rfl
  rw [e, AlgHom.commutes]
  rfl

theorem ψ_unit (σ : Sg E) {a : OE E} (ha : a ≠ 0) : IsUnit (DualNumberInvariantKernel.ψ σ a) := by
  refine IsUnit.map (PadicHodge.W.dD p) ?_
  show IsUnit (PeriodEmbeddingComponent.Φ σ (BreuilKisin.aB _ a))
  rw [PeriodEmbeddingComponent.Φ_aB]
  have hne : σ ⟨a, a.2.1⟩ ≠ 0 := fun h => ha (Subtype.ext (by
    have := congrArg Subtype.val ((map_eq_zero_iff σ σ.toRingHom.injective).1 h)
    simpa using this))
  exact ((isUnit_iff_ne_zero.2 hne).map (fD p))

theorem u_cob (σ : Sg E) {H : Subgroup (Γ p)} (η₀ : Γ p → (OE E)ˣ) (η : Γ p → (IntegralDualNumber E)ˣ) (hD : IsUnramifiedDeformation H η₀ η)
    {V : Subgroup (Γ p)} (hV : IsOpen (V : Set (Γ p))) (hVE : V ≤ PeriodCoefficientDivisibility.ConjugatesFixingSubgroup E) (hVH : V ≤ H) :
    (fun h => DualNumberInvariantKernel.ψ σ (DualNumberGaloisSplitting.epsilonPartCharacter η₀ η h)) ∈ CoboundaryLowerPart.Cob (fun g => PeriodRingGaloisLift.σR g) (V : Set (Γ p)) := by
  have hH : IsOpen (H : Set (Γ p)) := hD.2.2.2.op
  let c : Γ p → OE E := fun h => algebraMap ℤ_[p] (OE E) (UnramifiedAdditiveCharacter.nu h)
  have pr := AdditiveHomProportionality.prop (IntegerRingSeparated.eq_zero_of_forall_p_pow_dvd E) hH (DualNumberGaloisSplitting.epsilonPartCharacter η₀ η) c
    (fun a ha b hb => DualNumberGaloisSplitting.bch_mul_eq_add hD ha hb) (fun a _ b _ => by simp only [c, UnramifiedAdditiveCharacter.nu_mul, map_add])
    (fun a ha hd => DualNumberGaloisSplitting.bch_eq_zero_of_deg_zero hD ha hd) (fun a _ hd => by simp only [c, UnramifiedAdditiveCharacter.nu_in hd, map_zero])
    (DualNumberGaloisSplitting.exists_open_subgroup_pow_dvd_bch hD) (fun k => (UnramifiedAdditiveCharacter.exists_open_subgroup_pow_dvd_nu k).imp fun U hU => ⟨hU.1, fun a ha _ => by
      simpa only [c, map_pow, map_natCast] using map_dvd (algebraMap ℤ_[p] (OE E)) (hU.2 a ha)⟩)
  obtain ⟨y, hyV, hy⟩ := nu_open hV
  have hcy : c y ≠ 0 := fun h => hy (by
    have h1 : ((c y : OE E) : Qp p) = 0 := by rw [h]; rfl
    have e : ((c y : OE E) : Qp p) = algebraMap ℚ_[p] (Qp p) ((UnramifiedAdditiveCharacter.nu y : ℤ_[p]) : ℚ_[p]) := rfl
    rw [e] at h1
    have h2 := (algebraMap ℚ_[p] (Qp p)).injective (h1.trans (map_zero _).symm)
    exact PadicInt.coe_eq_zero.1 h2)
  have hu := ψ_unit σ hcy
  set Λ := DualNumberInvariantKernel.ψ σ (DualNumberGaloisSplitting.epsilonPartCharacter η₀ η y) * Ring.inverse (DualNumberInvariantKernel.ψ σ (c y))
  set B := PadicHodge.W.dD p (aD p (UnramifiedAdditiveCharacter.bz p))
  refine ⟨Λ * B, fun h hh => ?_⟩
  have hVh : h ∈ PeriodCoefficientDivisibility.ConjugatesFixingSubgroup E := hVE hh
  have hΛ : PeriodRingGaloisLift.σR h Λ = Λ := by
    rw [map_mul, σR_ψ σ hVh, σR_inv h hu (σR_ψ σ hVh _)]
  have hcB : DualNumberInvariantKernel.ψ σ (c h) = PeriodRingGaloisLift.σR h B - B := by
    rw [DualNumberInvariantKernel.ψ, RingHom.comp_apply, embeddingToDeRham_algebraMap_padicInt, PeriodRingGaloisLift.σR_d, galois_ainfToBdRPlus, UnramifiedAdditiveCharacter.nu_spec, map_add, map_add, add_sub_cancel_left]
  have e := congrArg (DualNumberInvariantKernel.ψ σ) (pr h (hVH hh) y (hVH hyV))
  rw [map_mul, map_mul] at e
  rw [map_mul, hΛ, ← mul_sub, ← hcB]
  calc DualNumberInvariantKernel.ψ σ (DualNumberGaloisSplitting.epsilonPartCharacter η₀ η h)
      = DualNumberInvariantKernel.ψ σ (DualNumberGaloisSplitting.epsilonPartCharacter η₀ η h) * (DualNumberInvariantKernel.ψ σ (c y) * Ring.inverse (DualNumberInvariantKernel.ψ σ (c y))) := by
        rw [Ring.mul_inverse_cancel _ hu, mul_one]
    _ = Λ * DualNumberInvariantKernel.ψ σ (c h) := by rw [← mul_assoc, e]; ring

end
end UnramifiedDeformationCoboundary
end PeriodModule
end
