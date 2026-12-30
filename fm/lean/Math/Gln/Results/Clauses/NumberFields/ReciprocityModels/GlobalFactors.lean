import Gln.Results.Clauses.NumberFields.ReciprocityModels.Steps
import Gln.Results.Clauses.LFunctions.Poles.PoleOrder
import Gln.Results.Clauses.NumberFields.ReciprocityModels.ProductsOverSums

set_option autoImplicit false

open NumberField Filter Complex

namespace MainClauses.ArithmeticGeometry.Model
open AutomorphicRepresentationsGL LocalLanglandsTheory LocalLanglandsTheory.Two LFunctionPoles
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (Isob)
open AutomorphicRepresentation (Rep Fam)
open CompletedLFunctionResults (Aux InverseLocalLFactor₂ Nice Root HasCompletedEulerProduct pol edge)

theorem pol_edge (T : Multiset ℝ) (s : ℂ) : pol (edge T) s = R T s := by
  unfold pol edge R
  rw [Multiset.map_bind, Multiset.prod_bind]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun t _ => by simp [sub_sub])

theorem edge_unique {E E' : ℂ → ℂ} {T T' : Multiset ℝ} {r : Multiset ℂ} (d : Differentiable ℂ E) (d' : Differentiable ℂ E') (hr : ∀ z ∈ r, z.re < 1)
    (h : ∀ s : ℂ, 1 < s.re → ∃ x, E s = pol (edge T + r) s * x ∧ E' s = pol (edge T') s * x)
    (z : ∀ s : ℂ, s.re = 1 → E s ≠ 0) (z' : ∀ s : ℂ, s.re = 1 → E' s ≠ 0) : T = T' := by
  have d1 : Differentiable ℂ fun s => E s * atZero T' s := d.mul (atZero_diff _)
  have d2 : Differentiable ℂ fun s => E' s * pol r s * atZero T s :=
    (d'.mul (differentiable_multiset_prod₂ r (fun a s => s - a) fun _ _ => by fun_prop)).mul (atZero_diff _)
  have e := congrFun (half (F := fun s => E s * atZero T' s * atOne T' s) (G := fun s => E' s * pol r s * atZero T s * atOne T s)
    (d1.mul (atOne_diff _)) (d2.mul (atOne_diff _)) 1 fun s hs => by
      obtain ⟨x, a, b⟩ := h s hs
      have c : pol (edge T + r) s = pol (edge T) s * pol r s := by simp [pol]
      show E s * atZero T' s * atOne T' s = E' s * pol r s * atZero T s * atOne T s
      rw [a, b, c, pol_edge, pol_edge, R_eq, R_eq]
      ring)
  refine le_antisymm (le_of_eq d1 d2 T T' (fun τ _ => ?_) e) (le_of_eq d2 d1 T' T (fun τ _ => ?_) fun s => (e s).symm)
  · exact mul_ne_zero (z _ (by simp)) (atZero_ne _ (by simp))
  · refine mul_ne_zero (mul_ne_zero (z' _ (by simp)) (Multiset.prod_ne_zero fun h0 => ?_)) (atZero_ne _ (by simp))
    obtain ⟨a, ha, e⟩ := Multiset.mem_map.1 h0
    have := hr a ha
    rw [← sub_eq_zero.1 e] at this
    simp at this

variable {ε : LocalCorrespondence.EpsilonFactorFunction} {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] {σ : k ≃+* F} {n : ℕ} {ψ : Fam F n} {A : Isob k}

theorem lam_of_xi (l : LocalFactors ε σ ψ A) {T : Multiset ℝ} {Ξ : ℂ → ℂ} (h : IsEntireCompletedLFunction A 0 T Ξ) (X : Aux F) {s x : ℂ} (hs : 1 < s.re) (hx : HasCompletedEulerProduct X ψ s x) :
    Ξ s = pol (edge T) s * x := by
  obtain ⟨i, p⟩ := h.2.2 s (by simpa using hs)
  have a : HasProd ((fun v => (InverseLocalLFactor₂ X ψ v s)⁻¹) ∘ Sum.inl) (Ξ s * inverseArchimedeanLFactor A s / polar T (s + (0 : ℝ))) := by
    have := (plE σ).hasProd_iff.2 p
    exact (funext fun v => congrArg (fun f : ℂ → ℂ => (f s)⁻¹) (l.finite X v).1 : ((fun v => (InverseLocalLFactor₂ X ψ v s)⁻¹) ∘ Sum.inl) = _) ▸ this
  have b : ∏ w, (InverseLocalLFactor₂ X ψ (.inr w) s)⁻¹ = (inverseArchimedeanLFactor A s)⁻¹ :=
    (Finset.prod_inv_distrib fun w => InverseLocalLFactor₂ X ψ (.inr w) s).trans (congrArg (fun f : ℂ → ℂ => (f s)⁻¹) (l.infinite X).1)
  have e : x = _ * ∏ w, (InverseLocalLFactor₂ X ψ (.inr w) s)⁻¹ := HasProd.unique hx (hasProd_sum a)
  have n := R_ne T hs
  rw [b, ofReal_zero, add_zero, show polar T s = R T s from rfl] at e
  rw [e, pol_edge]
  field_simp

theorem eps_eq (l : LocalFactors ε σ ψ A) (u : ∀ᶠ v in cofinite, localEpsilonFactor A v = 1) (X : Aux F) (c : X.c = 1) (s : ℂ) : CompletedLFunctionResults.globalEpsilon ε X ψ s = epsilon A s := by
  have u : ∀ᶠ v in cofinite, localEpsilonFactor A v s = 1 := u.mono fun v h => congrFun h s
  have e : (fun v => CompletedLFunctionResults.epsAt ε X ψ v s) ∘ Sum.inl = (fun v => localEpsilonFactor A v s) ∘ plE σ := funext fun v => congrFun ((l.finite X v).2 c) s
  have a : HasProd ((fun v => CompletedLFunctionResults.epsAt ε X ψ v s) ∘ Sum.inl) (∏ᶠ v, localEpsilonFactor A v s) := e ▸ (plE σ).hasProd_iff.2 (hasProd_finprod u)
  have u' : ∀ᶠ v in cofinite, CompletedLFunctionResults.epsAt ε X ψ v s = 1 :=
    eventually_sum (((plE σ).injective.tendsto_cofinite.eventually u).mono fun v h => (congrFun e v).trans h)
  exact ((hasProd_finprod u').unique (hasProd_sum a)).trans ((mul_comm _ _).trans (congrArg (· * _) ((l.infinite X).2 c s)))

theorem s_global : St_global := by
  intro H forms loc a ε rec L k _ F _ _ σ n ψ A h
  have f := forms a ε rec L k F σ
  have l := loc a ε rec L k F σ n ψ A h
  suffices AutomorphicTensorProduct.Unit A → _ ∧ _ from ⟨fun u => (this u).1, fun u => (this u).2⟩
  intro u
  obtain ⟨r, m, ρ, x, i, hx⟩ := ((f.isobaric n ψ).1 {0}).1.1 ((f.isobaric n ψ).2.2.2 ⟨A, h, u⟩)
  obtain rfl : x = 0 := funext hx
  have root := ((H.more.1 a ε rec L F).2.1 n r m ρ ψ i).1
  have G := (H.grand.2.2.2.1 k A u).1
  obtain ⟨Ξ, -, xi, -, -, zeros⟩ := G.equation
  obtain ⟨C, η, hC, unit, law⟩ := G.conductor
  obtain ⟨W, -, hW⟩ := root.2
  obtain ⟨X₀, c⟩ := (H.xh.2.2.1 F).1 1
  have e := fun s => (hW X₀ s).symm.trans (eps_eq l G.unramified X₀ c s)
  have cond : CompletedLFunctionResults.globalConductorNorm ψ = C := by
    have e1 := (e (1 / 2)).trans (law _)
    have e2 := (e (-(1 / 2))).trans (law _)
    norm_num at e1 e2
    rw [e1] at e2
    exact ofReal_injective (mul_left_cancel₀ (norm_pos_iff.1 (unit ▸ one_pos)) e2)
  have only (T) (N : Nice ε ψ T) : T = MainClauses.ArithmeticGeometry.poles A := by
    obtain ⟨ψ', d⟩ := (H.xh.2.2.1 F).2.1 n ψ
    obtain ⟨E, _, dE, -, -, -, p, -, -, z⟩ := N X₀ ψ' d
    refine edge_unique (r := 0) dE xi.1 (by simp) (fun s hs => ?_) (fun s hs => z s (.inr hs.ge)) fun s hs z => ?_
    · obtain ⟨x, -, b, -, c, -⟩ := p s hs
      exact ⟨x, by rwa [add_zero], lam_of_xi l xi X₀ hs b⟩
    · have := zeros s z
      norm_num [hs] at this
  have nice (hn : 0 < n) : Nice ε ψ (MainClauses.ArithmeticGeometry.poles A) := by
    have hr : 0 < r := by
      refine Nat.pos_of_ne_zero fun z => hn.ne ?_
      subst z
      have := (f.unique n ψ _ ((f.sums 0 m (fun i => i.elim0) (fun i => i.elim0) ρ n ψ fun i => i.elim0).1 i.1)).1
      simpa [AutomorphicTensorProduct.rank] using this
    obtain ⟨T, N, -⟩ := ((H.xh.1 a ε rec L F).2.1 n r m ρ ψ hr i).1
    exact only T N ▸ N
  refine ⟨⟨fun X => funext fun s => (hW X s).trans (e s), cond ▸ hC, fun hn T => ⟨only T, fun e => e ▸ nice hn⟩⟩, fun hn => ⟨nice hn, root, fun X E dE p => ?_⟩⟩
  obtain rfl : E = Ξ := half dE xi.1 1 fun s hs => (p s hs).elim fun x b => b.2.trans (lam_of_xi l xi X hs b.1).symm
  exact ⟨xi.2.1, fun s z => by simpa using zeros s z⟩

end MainClauses.ArithmeticGeometry.Model
