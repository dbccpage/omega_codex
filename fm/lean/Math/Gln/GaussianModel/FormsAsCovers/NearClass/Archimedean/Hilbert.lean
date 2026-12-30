import Gln.GaussianModel.FormsAsCovers.NearClass.Archimedean.PolynomialLimit
import Gln.GaussianModel.FormsAsCovers.NearClass.Thick.Sheaf

namespace FormsAsCovers.Near.Arch

open CategoryTheory RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Tests Mods Cox Filter
open Grand (PolyFun)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r n₀ : ℕ} [NeZero r] {𝔸 : Axes 𝒜 r} [Grand.FineAxes 𝔸] [Module ℝ G] {P : Type} (K : Cox 𝔸 P) (reg : RegularFrom 𝔸 n₀) (γ : G)

theorem isHilbert (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] : IsHilbert (fun u => (PolyFun.shift (K.deg u)).restrictScalars ℝ)
    (.span ℝ (K.nef.map K.ord)) (const r n₀) (thickSheaves R K reg γ) fun M => hilbert (IsomorphismClass.out M.1) :=
  ⟨rfl, rfl, fun M _ => (hilbert_additive.iso (outIso _)).trans (PolyFun.ext fun g => by simp [coe_hilbert, chi])⟩

theorem exists_hilbert (ζ : ℕ → Tests.Poly P) : ∃ ν : PolyFun G →ₗ[ℝ] ℝ, ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] {c},
    letI T := thickSheaves R K reg γ
    (∀ χ, T.IsTest (fun _ => True) 1 χ → (∀ M, Tendsto (fun j => T.op (ζ j) χ M) (hyperfilter ℕ) (nhds (nearTest T ζ χ M))) ∧
      T.IsTest (fun _ => True) c (nearTest T ζ χ)) →
    ∀ M : T.Ob, ν (hilbert (IsomorphismClass.out M.1)) = nearTest T ζ (fun M => hilbert (IsomorphismClass.out M.1) 0) M ∧ |ν (hilbert (IsomorphismClass.out M.1))| ≤ c * T.mass M := by
  refine (exists_functional (fun u => (PolyFun.shift (K.deg u)).restrictScalars ℝ) (.span ℝ (K.nef.map K.ord)) (const r n₀) ζ
    ⟨⟨fun f => f 0, by simp⟩, by simp⟩).imp fun ν h R _ _ _ c near M => ?_
  have chi := K.isTest_chi (R := R) reg fun _ => True
  obtain ⟨lim, test⟩ := near (fun M => hilbert (IsomorphismClass.out M.1) 0) (by
    simp only [coe_hilbert]; exact ⟨fun _ _ _ e => chi.additive e, zero_le_one, fun {M} => chi.le (M := M.1)⟩)
  have e := h _ _ (isHilbert K reg γ R) M _ (lim M)
  exact ⟨e, e ▸ test.le trivial⟩

end FormsAsCovers.Near.Arch
