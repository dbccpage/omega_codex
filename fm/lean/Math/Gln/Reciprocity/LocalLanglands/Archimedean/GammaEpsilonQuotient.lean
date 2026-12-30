import Gln.Reciprocity.LocalLanglands.Archimedean.GammaFactors

open NumberField Filter Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace LocalLanglandsTheory.Arch
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction SymmetricPowerDeduction.Loc
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob)

theorem ex_ne {V : Type} [AddCommGroup V] [Module ℂ V] {S : Set V} {φ : V} (h : φ ∈ Submodule.span ℂ S) (h0 : φ ≠ 0) : ∃ ψ ∈ S, ψ ≠ 0 := by
  by_contra hn
  push_neg at hn
  rw [Submodule.span_eq_bot.2 hn] at h
  exact h0 ((Submodule.mem_bot ℂ).1 h)

variable {k : Fld} [NumberField k]

theorem shifts_eq (A : Isob k) : shifts A = ∑ w, (realParameter A w).bind shR + ∑ w, (complexParameter A w).bind shC := rfl

theorem prod_shifts (A : Isob k) (f : ℂ → ℂ) : ((shifts A).map f).prod =
    (∏ w, ((realParameter A w).map fun a => ((shR a).map f).prod).prod) * ∏ w, ((complexParameter A w).map fun a => ((shC a).map f).prod).prod := by
  simp only [shifts_eq, Multiset.map_add, Multiset.prod_add, prod_map_sum, Multiset.map_bind, Multiset.prod_bind]

theorem gammaFactor_eq_epsilon_mul_gammaQuotient (A : Isob k) (s : ℂ) : epsInf A * GammaRealQuotient (shifts A) s =
    (∏ w, ((realParameter A w).map fun a => realEpsilon a.1 0 * GammaRealQuotient (shR a) s).prod) * ∏ w, ((complexParameter A w).map fun a => I ^ a.1.natAbs * GammaRealQuotient (shC a) s).prod := by
  simp only [Multiset.prod_map_mul, Finset.prod_mul_distrib]
  rw [mul_mul_mul_comm, GammaRealQuotient, prod_shifts]
  rfl

theorem gam (G : St_gamma) (K : CompatibilityPrerequisites) (π : CF k) (a b : ℂ → ℂ) (hU : π.f.Unitary) (hT : TemperedInf ({π} : Isob k)) (hG : RankinSelbergTheory.Gam π.f (Hecke.one k).cusp a b) :
    MeromorphicEq (a / b) fun s => epsInf ({π} : Isob k) * GammaRealQuotient (shifts ({π} : Isob k)) s := by
  obtain ⟨φ, hφ, h0⟩ := (LocalHarmonicAnalysis.flathAll k _ π.f).ne
  have rR : ∀ w, realParameter ({π} : Isob k) w = π.f.parR w := fun w => Multiset.singleton_bind _ _
  have rC : ∀ w, complexParameter ({π} : Isob k) w = π.f.parC w := fun w => Multiset.singleton_bind _ _
  have hR : ∀ w : RP k, ∃ (e : Fin π.rk → ℕ) (u : Fin π.rk → ℂ), (∃ P ≤ Submodule.span ℂ (principalSeriesKFinite fun i => chR (e i) (u i)), IsGK P ∧ Maps (jR w) P π.f.1) ∧
      ∀ᶠ s in codiscrete ℂ, ∏ i, gR (e i) (u i) s = ((π.f.parR w).map fun a => realEpsilon a.1 0 * GammaRealQuotient (shR a) s).prod := fun w => by
    obtain ⟨ψ, ⟨β, c, ε, T, h1, h2, h3, h4, f, h5, rfl⟩, hψ⟩ := ex_ne ((K.stdS k _ π.f).1 w hφ) h0
    refine ⟨fun i => (InducingCharacters₂ β c ε i).1, fun i => (InducingCharacters₂ β c ε i).2, ⟨realStandardModule β c ε, ?_, h3, T, h4, f, h5, hψ⟩, ?_⟩
    · show _ ≤ Submodule.span ℂ (principalSeriesKFinite fun i => chR (InducingCharacters₂ β c ε i).1 (InducingCharacters₂ β c ε i).2)
      rw [← realInducingCharacter_eq]
      exact Submodule.span_mono fun g hg => hg.1
    · have ht : ∀ j, (c j).2 = 0 := fun j => hT.1 w _ (by rw [rR, h2]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ j))
      filter_upwards [blocks G β c ε h1 ht] with s hs
      refine hs.trans ?_
      rw [h2, Multiset.map_map]
      rfl
  have hC : ∀ w : CP k, ∃ (l : Fin π.rk → ℤ) (z : Fin π.rk → ℂ), (∃ P ≤ Submodule.span ℂ (principalSeriesKFinite fun i => chC (l i) (z i)), IsGK P ∧ Maps (jC w) P π.f.1) ∧
      ∀ s, ∏ i, gC (l i) (z i) s = ((π.f.parC w).map fun a => I ^ a.1.natAbs * GammaRealQuotient (shC a) s).prod := fun w => by
    obtain ⟨ψ, ⟨c, T, h2, h3, h4, f, h5, rfl⟩, hψ⟩ := ex_ne ((K.stdS k _ π.f).2 w hφ) h0
    refine ⟨fun i => (c i).1, fun i => (c i).2, ⟨_, le_rfl, h3, T, h4, f, h5, hψ⟩, fun s => ?_⟩
    rw [h2, Multiset.map_map]
    exact Finset.prod_congr rfl fun j _ => gC_eq_mul_gammaRealQuotient _ (hT.2 w _ (by rw [rC, h2]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ j))) s
  choose e u iR pR using hR
  choose l z iC pC using hC
  obtain ⟨o1, o2⟩ := K.hInd k (Hecke.one k) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun x => by simp [Hecke.one]) fun x => by simp [Hecke.one, chR, chC]
  have h := K.mbX k _ 1 π.f _ e u l z _ _ _ _ a b π.2 one_pos hU o1 ⟨iR, iC⟩ o2 hG
  refine EventuallyEq.trans h ?_
  filter_upwards [eventually_all.2 pR] with s hs
  simp only [TotallyRealFunctoriality.gP, Fin.prod_univ_one, add_zero, gammaFactor_eq_epsilon_mul_gammaQuotient, rR, rC, hs, pC]

theorem realParameter_cons (π : CF k) (A : Isob k) (w) : realParameter (π ::ₘ A) w = realParameter {π} w + realParameter A w := by simp [realParameter]
theorem recC_cons (π : CF k) (A : Isob k) (w) : complexParameter (π ::ₘ A) w = complexParameter {π} w + complexParameter A w := by simp [complexParameter]

theorem eps_prod (A : Isob k) : epsInf A = (A.map fun π => epsInf ({π} : Isob k)).prod := by
  induction A using Multiset.induction_on with
  | empty => simp [epsInf, realParameter, complexParameter]
  | cons π A ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ← ih]
    simp only [epsInf, realParameter_cons, recC_cons, Multiset.map_add, Multiset.prod_add, Finset.prod_mul_distrib]
    ring

theorem eps_ne (A : Isob k) : epsInf A ≠ 0 := by
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun w _ => Multiset.prod_ne_zero fun h => ?_) (Finset.prod_ne_zero_iff.2 fun w _ => Multiset.prod_ne_zero fun h => ?_)
  · obtain ⟨⟨c | c, x⟩, -, h⟩ := Multiset.mem_map.1 h <;> exact pow_ne_zero _ I_ne_zero h
  · obtain ⟨c, -, h⟩ := Multiset.mem_map.1 h
    exact pow_ne_zero _ I_ne_zero h

theorem shifts_bind (A : Isob k) : shifts A = A.bind fun π => shifts ({π} : Isob k) := by
  induction A using Multiset.induction_on with
  | empty => simp [shifts_eq, realParameter, complexParameter]
  | cons π A ih =>
    rw [Multiset.cons_bind, ← ih]
    simp only [shifts_eq, realParameter_cons, recC_cons, Multiset.add_bind, Finset.sum_add_distrib]
    abel

theorem shifts_re (A : Isob k) (h : TemperedInf A) (x : ℂ) (hx : x ∈ shifts A) : 0 ≤ x.re := by
  rw [shifts_eq, Multiset.mem_add] at hx
  rcases hx with hx | hx <;> obtain ⟨w, -, hw⟩ := Multiset.mem_sum.1 hx <;> obtain ⟨a, ha, hxa⟩ := Multiset.mem_bind.1 hw
  · exact re_R a (h.1 w a ha) x hxa
  · exact re_pair _ _ x (h.2 w a ha) hxa

theorem prod_inv_gammaReal_shifts_eq_linvInf (A : Isob k) (s : ℂ) : ((shifts A).map fun x => (Gammaℝ (s + x))⁻¹).prod = inverseArchimedeanLFactor A s := by
  simp only [prod_shifts, prod_inv_gammaReal_shR_eq_Linv, prod_inv_gammaReal_shC_eq_inv_gammaComplex]
  rfl

end LocalLanglandsTheory.Arch

theorem LocalLanglandsTheory.s_arch : LocalLanglandsTheory.St_arch := fun G K _ _ =>
  ⟨Arch.gam G K, fun A => ⟨Arch.eps_prod A, Arch.eps_ne A, Arch.shifts_bind A, Arch.shifts_re A, Arch.prod_inv_gammaReal_shifts_eq_linvInf A⟩⟩
