import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.TensorWithLattice

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z BreuilKisin

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
def CurveOfData.Joins {E E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E'] (le : E ≤ E') {m : ℕ} {lam : Sg E' → Fin m → ℕ}
    (cv : CurveOfData E' m lam) (J : Matrix (Fin m) (Fin m) ℤ) (Ah Nh : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E')))
    (A₁ N₁ : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))) : Prop :=
  IsMon cv.δ cv.CurveMatrix ∧ TyN J cv.CurveMatrix ∧ Over (cv.S.pt cv.S.x0) cv.δ cv.δ₀ ∧ IsSmoothMatrix cv.c.val ∧
    cv.c.val * cv.δ₀.A0.val = Ah.map (mx (inc (cv.S.le cv.S.x0))).B * cv.c.val.map (fB _) ∧
    cv.c.val * cv.CurveMatrix.map (mx (cv.S.pt cv.S.x0)).B = Nh.map (mx (inc (cv.S.le cv.S.x0))).B * cv.c.val ∧
    IsSmoothlyIsomorphicPhiN (cv.δ.A0.val.map (mx (cv.S.pt cv.S.x1)).B) (cv.CurveMatrix.map (mx (cv.S.pt cv.S.x1)).B)
      (cv.k • A₁.map (mx (inc (le.trans (cv.S.le cv.S.x1)))).B) (N₁.map (mx (inc (le.trans (cv.S.le cv.S.x1)))).B)
def CurveOfData.Same {E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E'] {m : ℕ} {lam : Sg E' → Fin m → ℕ} (cv : CurveOfData E' m lam)
    (δs : Dat lam (inc (le_refl E'))) : Prop :=
  cv.c.val.map (iota p (OE (cv.S.fld cv.S.x0))) * cv.δ₀.γ.val * cv.u.val = δs.γ.val.map (xD (inc (cv.S.le cv.S.x0)))
namespace T
variable (p)
def ExistsCurvesFromDiagonalDatum : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (m : ℕ) (J : Matrix (Fin m) (Fin m) ℤ)
  (ι : Type) [Fintype ι] (A₀ : ι → GL (Fin m) (BmaxPlusWithCoefficients p (OE E))) (N : ι → Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))),
  0 < m → IsNilpotent J → (∀ k, IsSmoothMatrix (A₀ k).val) → (∀ k, IsSmoothMatrix (N k)) →
  (∀ k, N k * (A₀ k).val = (p : BmaxPlusWithCoefficients p (OE E)) • ((A₀ k).val * (N k).map (fB _))) → (∀ k, TyN J (N k)) →
  ∃ (E' : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E') (le : E ≤ E') (G₀ : ℕ), ∀ G, G₀ ≤ G → Even G →
    ∃ (lam : Sg E' → Fin m → ℕ) (δs : Dat lam (inc (le_refl E'))) (Nh : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E')))
      (F : ℕ) (_ : NeZero F) (ε : ZMod F → AinfWithCoefficients p (OE E')) (α : ZMod F → Fin m → OE E')
      (ν : ZMod F → Matrix (Fin m) (Fin m) (OE E')) (blk lev : Fin m → ℕ) (β : ℕ → Qp p),
    (∀ σ, Finset.univ.val.map (lam σ) = Finset.univ.val.map fun i : Fin m => i.val * G) ∧ TyN J Nh ∧
    Eps E' F ε ∧ δs.A0.val = ∑ ψ, rB p _ (ε ψ) • Matrix.diagonal (fun l => aB _ (α ψ l)) ∧
    Nh = ∑ ψ, rB p _ (ε ψ) • (ν ψ).map (aB _) ∧ IsMon δs Nh ∧ (∀ ψ a b, b ≤ a → ν ψ a b = 0) ∧
    (∀ l, ((∏ ψ, α ψ l : OE E') : Qp p) = β (blk l) * (p : Qp p) ^ (F * lev l)) ∧ (∀ a, β a ≠ 0) ∧
    (∀ (e : ℕ →₀ ℤ) (k : ℕ) (j : ℤ), 0 < k → ∏ a ∈ e.support, β a ^ (e a * k) = (p : Qp p) ^ j → e = 0) ∧
    (∀ a b, ν 0 a b ≠ 0 ↔ blk a = blk b ∧ lev a + 1 = lev b) ∧
    (∀ j j', blk j = blk j' → j < j' → lev j < lev j') ∧ Monotone blk ∧
    (∀ j, 0 < lev j → ∃ j', blk j' = blk j ∧ lev j' + 1 = lev j) ∧
    ∃ cv : ι → CurveOfData E' m lam, ∀ s, (cv s).Joins le J δs.A0.val Nh (A₀ s).val (N s) ∧ (cv s).Same δs
end T
end
end SemistableCompatibility
