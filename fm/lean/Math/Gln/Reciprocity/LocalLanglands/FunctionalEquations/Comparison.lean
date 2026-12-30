import Gln.Reciprocity.LocalLanglands.Compatibility.Propositions
import Gln.Reciprocity.LocalLanglands.FunctionalEquations.Products

open NumberField Filter Complex
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace LocalLanglandsTheory
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction SymmetricPowerDeduction.Loc
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob satI SphI)
namespace Cmp
variable {k : Fld} [NumberField k]

theorem same_self {n : ℕ} (π : Cusp k (Fin n)) : RankinSelbergTheory.SameInf π π := by
  have F := LocalHarmonicAnalysis.flathAll k n π
  have key : ∀ {𝕜 : Type} [RCLike 𝕜] {j : GL (Fin n) 𝕜 →* GA k (Fin n)}, (∃ M, IsIrreducibleAdmissibleLieKModule M ∧ π.fin ⊆ Submodule.span ℂ
      {φ | ∃ T, IsGKModuleMap j M π.1 T ∧ (∀ f ∈ M, T f ∈ π.fin) ∧ φ ∈ M.map T}) →
      ∃ M, ShintaniLocalBaseChange.Comp j π.1 M ∧ ShintaniLocalBaseChange.Comp j π.1 M := fun {_ _ j} ⟨M, i, hs⟩ => by
    obtain ⟨φ, h1, h0⟩ := F.ne
    have m : Maps j M π.1 := by
      by_contra c
      refine h0 ((Submodule.span_le (p := ⊥)).2 ?_ (hs h1))
      rintro _ ⟨T, t, -, f, hf, rfl⟩
      by_contra z
      exact c ⟨T, t, f, hf, z⟩
    exact ⟨M, ⟨i, m⟩, i, m⟩
  exact ⟨fun w => key (F.re w), fun w => key (F.co w)⟩

theorem recF_add (x : Pt) (A B : Isob x.k) : finiteParameter x (A + B) = finiteParameter x A + finiteParameter x B := Multiset.add_bind _ _ _
theorem recF_zero (x : Pt) : finiteParameter x 0 = 0 := Multiset.zero_bind _

theorem temperedInf_of_subset {A B : Isob k} (h : ∀ π ∈ A, π ∈ B) (t : TemperedInf B) : TemperedInf A :=
  ⟨fun w a ha => let ⟨π, h1, h2⟩ := Multiset.mem_bind.1 ha; t.1 w a (Multiset.mem_bind.2 ⟨π, h π h1, h2⟩),
    fun w a ha => let ⟨π, h1, h2⟩ := Multiset.mem_bind.1 ha; t.2 w a (Multiset.mem_bind.2 ⟨π, h π h1, h2⟩)⟩

theorem single (gamma : St_gamma) (arch : St_arch) (chars : St_chars) (bridge : St_bridge) (loc : St_local) (K : CompatibilityPrerequisites) (π : CF k) (u : π.f.Unitary)
    (t : TemperedInf ({π} : Isob k)) :
    HasFunctionalEquation₃ (localLFactorInv ({π} : Isob k)) (dualLFactorInv ({π} : Isob k)) (localEpsilonFactor ({π} : Isob k)) fun s => epsInf ({π} : Isob k) * GammaRealQuotient (shifts ({π} : Isob k)) s := by
  have U : AutomorphicTensorProduct.Unit ({π} : Isob k) := fun σ h => by rw [Multiset.mem_singleton.1 h]; exact u
  have u1 : (Hecke.one k).cusp.Unitary :=
    ((chars K).1 k (Hecke.one k) {π} (fun _ => norm_one) U).1 _ (Multiset.mem_singleton_self _)
  obtain ⟨a, b, h⟩ := K.inn.fe k π.rk 1 π.f (Hecke.one k).cusp π.2 one_pos u u1
  have G := h _ _ u u1 (same_self _) (same_self _)
  have e := (arch gamma K k).1 π a b u t G
  obtain ⟨P, Pd, ε, J, hJ⟩ := (loc chars bridge K k).1 π
  obtain ⟨-, db, -, b0, H⟩ := G
  obtain ⟨f, g, Q, df, dg, dQ, Q0, ⟨x, hx⟩, ⟨y, hy⟩, fe⟩ := H P Pd ε J
  refine ⟨((loc chars bridge K k).2 _ U).1.mono fun v h => h.1, f, g, Q, max x y, df, dg, dQ, Q0, fun s hs => ?_, ?_⟩
  · obtain ⟨c, c1, c2⟩ := hx s ((le_max_left _ _).trans_lt hs)
    obtain ⟨d, d1, d2⟩ := hy s ((le_max_right _ _).trans_lt hs)
    refine ⟨c, d, ?_, c2, ?_, d2⟩
    · exact (congrArg (fun F => HasProd F c) (funext fun v : AutomorphicTensorProduct.Pl k => congrArg (·⁻¹) (hJ v s).1)).mp c1
    · exact (congrArg (fun F => HasProd F d) (funext fun v : AutomorphicTensorProduct.Pl k => congrArg (·⁻¹) (hJ v s).2.1)).mp d1
  · refine (Filter.Eventually.and e (Two.ne db b0)).mono fun s ⟨e, z⟩ => ?_
    have e' : a s / b s = epsInf ({π} : Isob k) * GammaRealQuotient (shifts ({π} : Isob k)) s := e
    have p : ∏ᶠ v, localEpsilonFactor ({π} : Isob k) v s = ∏ᶠ v, ε v s := finprod_congr fun v => (hJ v s).2.2.symm
    show f s = epsInf ({π} : Isob k) * GammaRealQuotient (shifts ({π} : Isob k)) s * (∏ᶠ v, localEpsilonFactor ({π} : Isob k) v s) * g (1 - s)
    rw [← e', p]
    refine mul_right_cancel₀ z ?_
    rw [fe s]
    field_simp

theorem all (gamma : St_gamma) (arch : St_arch) (chars : St_chars) (bridge : St_bridge) (loc : St_local) (K : CompatibilityPrerequisites) (A : Isob k) (u : AutomorphicTensorProduct.Unit A)
    (t : TemperedInf A) : HasFunctionalEquation₃ (localLFactorInv A) (dualLFactorInv A) (localEpsilonFactor A) fun s => epsInf A * GammaRealQuotient (shifts A) s := by
  have a := (arch gamma K k).2
  induction A using Multiset.induction_on with
  | empty =>
    have z : ∀ v : AutomorphicTensorProduct.Pl k, finiteParameter (ptV k v) (0 : Isob k) = 0 := fun v => recF_zero _
    refine HasFunctionalEquation₃.one (fun v s => ?_) (fun v s => ?_) (fun v s => ?_) fun s => ?_
    · unfold localLFactorInv; rw [z]; simp [ParameterLFactorInv]
    · unfold dualLFactorInv; rw [z]; simp [ParameterLFactorInv, dualP]
    · unfold localEpsilonFactor; rw [z]; simp [epsPsi]
    · rw [(a 0).1, (a 0).2.2.1]; simp [GammaRealQuotient]
  | cons π A ih =>
    have z : ∀ v : AutomorphicTensorProduct.Pl k, finiteParameter (ptV k v) (π ::ₘ A : Isob k) = finiteParameter (ptV k v) ({π} : Isob k) + finiteParameter (ptV k v) A := fun v =>
      (congrArg (finiteParameter (ptV k v)) (Multiset.singleton_add π A).symm).trans (recF_add (ptV k v) _ _)
    refine (Cmp.single gamma arch chars bridge loc K π (u π (Multiset.mem_cons_self _ _))
      (temperedInf_of_subset (fun σ h => by rw [Multiset.mem_singleton.1 h]; exact Multiset.mem_cons_self _ _) t)).mul
      (ih (fun σ h => u σ (Multiset.mem_cons_of_mem h)) (temperedInf_of_subset (fun σ h => Multiset.mem_cons_of_mem h) t))
      (fun v s => ?_) (fun v s => ?_) (fun v s => ?_) fun s => ?_
    · unfold localLFactorInv; rw [z]; simp only [ParameterLFactorInv, Multiset.map_add, Multiset.prod_add]
    · unfold dualLFactorInv; rw [z]; simp only [ParameterLFactorInv, dualP, Multiset.map_add, Multiset.prod_add]
    · unfold localEpsilonFactor; rw [z]; simp only [epsPsi, Multiset.map_add, Multiset.prod_add]
    · rw [(a (π ::ₘ A)).1, (a (π ::ₘ A)).2.2.1, Multiset.map_cons, Multiset.prod_cons, Multiset.cons_bind, ← (a A).1, ← (a A).2.2.1, Gq_add_eq_mul]
      ring

end Cmp
open Cmp

theorem s_cmp : St_cmp := by
  rintro two gamma arch chars bridge loc K k _ A b μ T C η Λ u t ⟨c, Λ0, hb, hs⟩ S hS
  obtain ⟨-, f, g, Q, x, df, dg, dQ, Q0, hp, fe⟩ := Cmp.all gamma arch chars bridge loc K A u t
  have l := ((loc chars bridge K k).2 A u).2
  have q1 : ∀ v : AutomorphicTensorProduct.Pl k, 1 < RamanujanSelberg.q v := fun v => by
    have := NumberField.HeightOneSpectrum.one_lt_absNorm v
    unfold RamanujanSelberg.q
    exact_mod_cast this
  have := (two k _ μ T C η Λ c Λ0).2 (localLFactorInv A) (dualLFactorInv A) f g Q (fun s => epsInf A * GammaRealQuotient (shifts A) s * ∏ᶠ v, localEpsilonFactor A v s) x S
    (fun v => ⟨(differentiable_euler_and_ne_zero (q1 v) (hb v)).1, (l v).1.1, (l v).1.2.1, (differentiable_euler_and_ne_zero (q1 v) (hb v)).2, (l v).1.2.2.2.1, (l v).1.2.2.2.2⟩) df dg dQ Q0 hp fe
    fun v hv => by
      have h := ((l v).2.2.2.2 (hS v hv).2).2
      have e : localLFactorInv A v = euler (RamanujanSelberg.q v) (b v) := funext fun s => by rw [hs v (hS v hv).2]; exact (h s).1
      exact ⟨e, funext fun s => by rw [(h s).2, e]⟩
  refine this.mono fun s e => e.trans ?_
  show epsInf A * GammaRealQuotient (shifts A) s * (∏ᶠ v, localEpsilonFactor A v s) * _ = epsInf A * GammaRealQuotient (shifts A) s * _
  rw [Cmp.fin fun v hv => (hS v hv).1, Finset.prod_mul_distrib, mul_assoc]

end LocalLanglandsTheory
