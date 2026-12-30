import Gln.Reciprocity.LocalLanglands.GodementJacquet.TestFunctions

open NumberField Filter Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace LocalLanglandsTheory
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob)

theorem right_translate_mem_Wh {x : Pt} {ψ : AddChar x.K Circle} {n : ℕ} {ρ : Rp (GLv (Fin n) x.v)} {W} (h : W ∈ Wh ρ ψ) (g : GLv (Fin n) x.v) : SymplecticTransfer.rt g W ∈ Wh ρ ψ := by
  obtain ⟨Λ, l, y, rfl⟩ := h
  exact ⟨Λ, l, ρ.π g y, funext fun k => by rw [SymplecticTransfer.rt, map_mul, Module.End.mul_apply]⟩

theorem j_high (given : J_given) (words : GodementJacquetIntegrals) (model : J_model) : J_high := by
  intro x n ρ ψ two good psi generic P Pd ε
  have pos : 0 < n := by omega
  obtain ⟨⟨δ, sd⟩, κ, κ0, hJ, -, hT⟩ := words x ψ psi
  obtain ⟨wh, const, sgn⟩ := model x n ρ ψ pos good psi
  have T := inversion_of_isSelfDual given sd pos
  have : BorelSpace x.K := ⟨rfl⟩
  have : ProperSpace x.K := SymplecticTransfer.fvProper x.v
  have R := given.2 x.K (selfDual x ψ) (complexChar x ψ) δ sd n
  obtain ⟨Λ₀, m₀⟩ : ∃ Λ, WeightedShifting.IsModel ρ.π (complexChar x ψ) Λ := by
    obtain ⟨W, w, ne⟩ := generic
    obtain ⟨Λ, _, m, -⟩ := ((wh W).1 w).resolve_left ne
    exact ⟨Λ, m⟩
  have fwd (j j' : ℕ) (e : j + j' + 2 = n) (W) (w : W ∈ Wh ρ ψ) :
      ∃ Φ, WeightedShifting.IsTest Φ ∧ ∃ c ∈ WeightedShifting.coeffs ρ.π, WeightedShifting.Agree (selfDual x ψ) (complexChar x ψ) Φ c j j' W := by
    rcases (wh W).1 w with rfl | ⟨Λ, y, m, rfl⟩
    · have z : (0 : GLv (Fin n) x.v → ℂ) = WeightedShifting.coef ρ.π Λ₀ 0 := funext fun g => by rw [WeightedShifting.coef, map_zero, map_zero, Pi.zero_apply]
      rw [z]
      exact (R j j' ρ.Y ρ.π Λ₀ e m₀).1 0
    · exact (R j j' ρ.Y ρ.π Λ e m).1 y
  have bwd (j j' : ℕ) (e : j + j' + 2 = n) (Φ) (t : WeightedShifting.IsTest Φ) (c) (hc : c ∈ WeightedShifting.coeffs ρ.π) :
      ∃ W ∈ Wh ρ ψ, WeightedShifting.Agree (selfDual x ψ) (complexChar x ψ) Φ c j j' W := by
    obtain ⟨y, a⟩ := (R j j' ρ.Y ρ.π Λ₀ e m₀).2 Φ t c hc
    exact ⟨_, (wh _).2 (.inr ⟨Λ₀, y, m₀, rfl⟩), a⟩
  have germ {Φ c j} {W : GLv (Fin n) x.v → ℂ} (h : WeightedShifting.Equal (selfDual x ψ) Φ c j W) (le : j + 2 ≤ n) (b : ℂ) :
      ∀ᶠ s in Germ.far, PsiJ ψ j W (fun _ : GLv (Fin 1) x.v => b) s = κ * b * godementJacquetZeta x ψ Φ c s :=
    Eventually.mono h fun s k => by rw [hJ n j W b s le k.2.1, godementJacquetZeta, k.2.2]
  have germ' {Φ c j} {W : GLv (Fin n) x.v → ℂ} (h : WeightedShifting.Equal (selfDual x ψ) Φ c j W) (le : j + 2 ≤ n) :
      ∀ᶠ s in Germ.far, godementJacquetZeta x ψ Φ c s = PsiJ ψ j W (fun _ : GLv (Fin 1) x.v => κ⁻¹) s :=
    (germ h le κ⁻¹).mono fun s k => by rw [k, mul_inv_cancel₀ κ0, one_mul]
  have e₁ : 0 + (n - 1 - 1) + 2 = n := by omega
  have e₂ : n - 1 - 1 + 0 + 2 = n := by omega
  have l₀ : 0 + 2 ≤ n := by omega
  have l₁ : n - 1 - 1 + 2 ≤ n := by omega
  have inv : (fun _ => κ⁻¹) ∈ Wh (AutomorphicRepresentationsGL.triv (GLv (Fin 1) x.v)) ψ⁻¹ := (const _).2 ⟨_, rfl⟩
  have first : GeneratesLFactorIdeal x.v {Z | ∃ Φ, WeightedShifting.IsTest Φ ∧ ∃ c ∈ WeightedShifting.coeffs ρ.π, Z = godementJacquetZeta x ψ Φ c} P ↔
      GeneratesLFactorIdeal x.v {Ψ | ∃ W ∈ Wh ρ ψ, ∃ W' ∈ Wh (AutomorphicRepresentationsGL.triv (GLv (Fin 1) x.v)) ψ⁻¹, Ψ = PsiJ ψ 0 W W'} P := by
    refine Germ.genL_iff_of_covers ?_ ?_
    · rintro _ ⟨Φ, t, c, hc, rfl⟩
      obtain ⟨W, w, a⟩ := bwd _ _ e₁ Φ t c hc
      exact ⟨1, _, ⟨W, w, _, inv, rfl⟩, (germ' a.1 l₀).mono fun s k => k.trans (one_mul _).symm⟩
    · rintro _ ⟨W, w, W', w', rfl⟩
      obtain ⟨b, rfl⟩ := (const W').1 w'
      obtain ⟨Φ, t, c, hc, a⟩ := fwd _ _ e₁ W w
      exact ⟨κ * b, _, ⟨Φ, t, c, hc, rfl⟩, germ a.1 l₀ b⟩
  have second : GeneratesLFactorIdeal x.v {Z | ∃ Φ, WeightedShifting.IsTest Φ ∧ ∃ c ∈ WeightedShifting.coeffs ρ.π, Z = godementJacquetZeta x ψ Φ (WeightedShifting.inverted c)} Pd ↔
      GeneratesLFactorIdeal x.v {Ψ | ∃ W ∈ Wh ρ ψ, ∃ W' ∈ Wh (AutomorphicRepresentationsGL.triv (GLv (Fin 1) x.v)) ψ⁻¹, Ψ = PsiJ ψ 0 (tilde W) (tilde W')} Pd := by
    refine Germ.genL_iff_of_covers ?_ ?_
    · rintro _ ⟨_, t₀, c, hc, rfl⟩
      obtain ⟨Φ, t, rfl⟩ := exists_transform T t₀
      obtain ⟨W, w, a⟩ := bwd (n - 1 - 1) 0 e₂ Φ t c hc
      have e : tilde (SymplecticTransfer.rt (partialLongWeylElement₂ n 1 x.v)⁻¹ W) = WeightedShifting.dualWhittaker W := by
        rw [(hT n _ pos).2]
        exact congrArg _ (funext fun g => by rw [SymplecticTransfer.rt, SymplecticTransfer.rt, mul_inv_cancel_right])
      refine ⟨1, _, ⟨_, right_translate_mem_Wh w (partialLongWeylElement₂ n 1 x.v)⁻¹, _, inv, rfl⟩, ?_⟩
      rw [e]
      exact (germ' a.2 l₀).mono fun s k => k.trans (one_mul _).symm
    · rintro _ ⟨W, w, W', w', rfl⟩
      obtain ⟨b, rfl⟩ := (const W').1 w'
      obtain ⟨Φ, t, c, hc, a⟩ := fwd (n - 1 - 1) 0 e₂ _ (right_translate_mem_Wh w (partialLongWeylElement₂ n 1 x.v))
      rw [(hT n W pos).2]
      exact ⟨κ * b, _, ⟨_, (T.inversion Φ t).1, c, hc, rfl⟩, germ a.2 l₀ b⟩
  constructor
  · intro h
    refine ⟨first.1 h.factor, second.1 h.dual, fun W w W' w' e e' q q' s => ?_⟩
    obtain ⟨b, rfl⟩ := (const W').1 w'
    obtain ⟨Φ, t, c, hc, a⟩ := fwd _ _ e₁ W w
    rw [(hT n W pos).1] at q'
    rw [sgn, one_pow, one_mul]
    exact Germ.Equation.scale (h.equation Φ t c hc) (h.equation_zero hc) (germ a.1 l₀ b) (germ a.2 l₁ b) e e' q q' s
  · rintro ⟨a₁, a₂, a₃⟩
    refine ⟨fun Φ t c hc => ?_, first.2 a₁, second.2 a₂, fun Φ t c hc => ?_⟩
    · obtain ⟨_, -, a⟩ := bwd _ _ e₁ Φ t c hc
      obtain ⟨Φ', t', rfl⟩ := exists_transform T t
      obtain ⟨_, -, a'⟩ := bwd _ _ e₁ Φ' t' c hc
      exact (Eventually.and a.1 a'.2).mono fun s k => ⟨k.1.1, k.2.1⟩
    · obtain ⟨W, w, a⟩ := bwd _ _ e₁ Φ t c hc
      have E := a₃ W w _ inv
      rw [(hT n W pos).1, sgn, one_pow] at E
      simp only [one_mul] at E
      exact Germ.Equation.congr E (germ' a.1 l₀) (germ' a.2 l₁)

end LocalLanglandsTheory
