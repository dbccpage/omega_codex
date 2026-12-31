import Gln.Results.Clauses.LFunctions.Poles.NormCharacters
import Gln.Results.Clauses.LFunctions.Poles.PoleOrder
import Gln.Reciprocity.LocalLanglands.EulerFactors.RankinSelbergFactors

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Complex
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.LFunctionPoles
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob cf)
open LocalLanglandsTheory (localLFactorInv shifts Completes)

variable {k : Fld} [NumberField k]

theorem poly_mul {f g : ℂ → ℂ} (hf : RankinSelbergTheory.Poly f) (hg : RankinSelbergTheory.Poly g) : RankinSelbergTheory.Poly (f * g) := fun a b => by
  obtain ⟨C, N, h⟩ := hf a b
  obtain ⟨C', N', h'⟩ := hg a b
  refine ⟨C * C', N + N', fun s h1 h2 => ?_⟩
  rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h s h1 h2) (h' s h1 h2) (norm_nonneg _) ((norm_nonneg _).trans (h s h1 h2))

def Clears (A : Isob k) (f : ℂ → ℂ) : Prop := Differentiable ℂ f ∧ RankinSelbergTheory.Poly f ∧ (∀ s : ℂ, 1 / 2 < s.re → f s ≠ 0) ∧
  ∀ s : ℂ, 1 < s.re → HasProd (fun v => (localLFactorInv A v s)⁻¹) (f s / atOne (poles A) s)

theorem entire (K : LocalLanglandsTheory.CompatibilityPrerequisites) (π : CF k) (u : π.f.Unitary) : ∃ (f : ℂ → ℂ) (x : ℝ), Differentiable ℂ f ∧ RankinSelbergTheory.Poly f ∧ (∀ τ ∈ poles {π}, f (1 + τ * I) ≠ 0) ∧
    ∀ s : ℂ, x < s.re → ∃ a, HasProd (fun v => (localLFactorInv {π} v s)⁻¹) a ∧ f s = atOne (poles {π}) s * a := by
  choose P Pd ε J h _ using LocalLanglandsTheory.Loc.one_place K π
  have E := K.inn.ent k _ _ π.f (Hecke.one k).cusp P Pd ε π.2 one_pos u one_unitary J
  have move : ∀ {s a}, HasProd (fun v => ((P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹) a → HasProd (fun v => (localLFactorInv {π} v s)⁻¹) a := fun {s a} =>
    (congrArg (fun F => HasProd F a) (funext fun v : AutomorphicTensorProduct.Pl k => congrArg (·⁻¹) (h v s).1)).mp
  by_cases c : ∃ t : ℝ, π = normPower k (-(t * I))
  · obtain ⟨t, ht⟩ := c
    obtain ⟨f, d, p, n, x, hx⟩ := E.2 t ((dual_one_iff_eq_normPower π t).2 ht)
    have e : poles {π} = {t} := by rw [ht, poles_power]
    rw [e]
    refine ⟨f, x, d, p, fun τ m => Multiset.mem_singleton.1 m ▸ n, fun s hs => (hx s hs).imp fun a ha => ⟨move ha.1, ha.2.trans ?_⟩⟩
    simp [atOne]
  · obtain ⟨f, d, p, x, hx⟩ := E.1 fun t ht => c ⟨t, (dual_one_iff_eq_normPower π t).1 ht⟩
    rw [poles_other (not_exists.1 c)]
    refine ⟨f, x, d, p, fun τ m => absurd m (Multiset.notMem_zero _), fun s hs => (hx s hs).imp fun a ha => ⟨move ha.1, ha.2.trans ?_⟩⟩
    simp [atOne]

theorem clears_single (K : LocalLanglandsTheory.CompatibilityPrerequisites) (G : LocalLanglandsTheory.GrandRiemann) (π : CF k) (u : π.f.Unitary) : ∃ f, Clears {π} f := by
  obtain ⟨f, x, d, p, n, h⟩ := entire K π u
  obtain ⟨T, C, η, Λ, c, z⟩ := G k {π} fun σ m => Multiset.mem_singleton.1 m ▸ u
  obtain rfl : T = poles {π} := eq_poles c (fun s e => by rw [z s e]; norm_num) d n h
  obtain ⟨a, b⟩ := of_poles c d h
  exact ⟨f, d, p, fun s hs e => hs.ne' (z s (a s (by linarith) e)), b⟩

theorem clears (K : LocalLanglandsTheory.CompatibilityPrerequisites) (G : LocalLanglandsTheory.GrandRiemann) (A : Isob k) (u : AutomorphicTensorProduct.Unit A) : ∃ f, Clears A f := by
  induction A using Multiset.induction_on with
  | empty =>
    refine ⟨1, differentiable_const 1, fun _ _ => ⟨1, 0, fun _ _ _ => by simp⟩, fun _ _ => one_ne_zero, fun s _ => ?_⟩
    simp only [fun v => (LocalLanglandsTheory.Loc.prods (0 : Isob k) v s).1, Multiset.map_zero, Multiset.prod_zero, inv_one, atOne, poles, Multiset.zero_bind, Pi.one_apply, div_one]
    exact hasProd_one
  | cons π A ih =>
    obtain ⟨f, d, p, n, h⟩ := clears_single K G π (u π (Multiset.mem_cons_self _ _))
    obtain ⟨f', d', p', n', h'⟩ := ih fun σ m => u σ (Multiset.mem_cons_of_mem m)
    refine ⟨f * f', d.mul d', poly_mul p p', fun s hs => mul_ne_zero (n s hs) (n' s hs), fun s hs => ?_⟩
    have e : ∀ v, (localLFactorInv (π ::ₘ A) v s)⁻¹ = (localLFactorInv {π} v s)⁻¹ * (localLFactorInv A v s)⁻¹ := fun v => by
      rw [(LocalLanglandsTheory.Loc.prods (π ::ₘ A) v s).1, Multiset.map_cons, Multiset.prod_cons, ← (LocalLanglandsTheory.Loc.prods A v s).1, mul_inv]
    rw [funext e, poles_cons, atOne_add, Pi.mul_apply, mul_div_mul_comm]
    exact (h s hs).mul (h' s hs)

theorem withPoles (K : LocalLanglandsTheory.CompatibilityPrerequisites) (G : LocalLanglandsTheory.GrandRiemann) : GrandRiemannWithPoles := fun k _ A u => by
  obtain ⟨f, d, p, n, h⟩ := clears K G A u
  have one : ∀ μ T C η Λ, Completes (localLFactorInv A) μ T C η Λ → (∀ s, Λ s = 0 → s.re ≠ 1) → T = poles A := fun μ T C η Λ c z =>
    eq_poles (x := 1) c z d (fun τ _ => n _ (by norm_num)) fun s hs => ⟨_, h s hs, (mul_div_cancel₀ _ (atOne_ne _ hs)).symm⟩
  obtain ⟨T, C, η, Λ, c, z⟩ := G k A u
  obtain rfl := one _ T C η Λ c fun s e => by rw [z s e]; norm_num
  exact ⟨⟨C, η, Λ, c, z⟩, one, f, d, p, n, h⟩

theorem cuspForms (H : GrandRiemannWithPoles) : CuspFormsEntire := fun k _ π u h => by
  obtain ⟨a, -, f, d, p, -, b⟩ := H k {π} fun σ m => Multiset.mem_singleton.1 m ▸ u
  rw [poles_other h] at a b
  exact ⟨a, f, d, p, fun s hs => by simpa using b s hs⟩

end MainClauses.ArithmeticGeometry.LFunctionPoles
