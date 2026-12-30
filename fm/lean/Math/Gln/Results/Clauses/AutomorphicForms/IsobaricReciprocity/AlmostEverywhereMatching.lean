import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.Steps
import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.Uniqueness

set_option autoImplicit false

open NumberField IsDedekindDomain Matrix Filter Polynomial

namespace MainClauses.ArithmeticGeometry.IsobaricReciprocityDirectSums

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r k : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ}
  {ρ ρ₁ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)} {A A₁ : AutomorphicTensorProduct.Isob F}

def fam (π : Fin k → AutomorphicTensorProduct.CF F) : AutomorphicTensorProduct.Isob F := Finset.univ.val.map π

theorem exists_fam (A : AutomorphicTensorProduct.Isob F) : ∃ (k : ℕ) (π : Fin k → AutomorphicTensorProduct.CF F), A = fam π :=
  Quotient.inductionOn A fun l => ⟨l.length, l.get, by rw [fam, Fin.univ_val_map, List.ofFn_get]; rfl⟩

theorem sum_fam {β : Type} [AddCommMonoid β] (π : Fin k → AutomorphicTensorProduct.CF F) (f : AutomorphicTensorProduct.CF F → β) : ((fam π).map f).sum = ∑ i, f (π i) := by
  rw [fam, Multiset.map_map]; rfl

theorem bind_fam {β : Type} (π : Fin k → AutomorphicTensorProduct.CF F) (f : AutomorphicTensorProduct.CF F → Multiset β) : (fam π).bind f = ∑ i, f (π i) := sum_fam π f

theorem forall_fam {π : Fin k → AutomorphicTensorProduct.CF F} {Q : AutomorphicTensorProduct.CF F → Prop} : (∀ a ∈ fam π, Q a) ↔ ∀ i, Q (π i) := by simp [fam]

theorem card_fam (π : Fin k → AutomorphicTensorProduct.CF F) : (fam π).card = k := by simp [fam]

theorem sat_eq {P : AutomorphicRepresentationsGL.Cusp F (Fin r)} {v α} (h : AutomorphicRepresentationsGL.HeckeM (P.loc v) α) : AutomorphicTensorProduct.sat (P.loc v) = AutomorphicRepresentationsGL.ms α := by
  obtain ⟨β, b, e⟩ := Classical.epsilon_spec (p := fun t => ∃ α, AutomorphicRepresentationsGL.HeckeM (P.loc v) α ∧ t = AutomorphicRepresentationsGL.ms α) ⟨_, α, h, rfl⟩
  exact e.trans (RankinSelbergTheory.GammaVerticalStrips.ms_eq_of_heckeM b h)

theorem rank_eq (h : Matches σ ρ A) : AutomorphicTensorProduct.rank A = r := by
  obtain ⟨k, π, rfl⟩ := exists_fam A
  obtain ⟨v, ⟨un, e⟩, g, 𝔓, max, lies, acts⟩ := (h.and (ReciprocityAllWeights.GaloisAwayFromEll.eventually_exists_frobenius (F := F) (AlgebraicClosure F))).exists
  choose α a using forall_fam.1 un
  have := congrArg Multiset.card (e 𝔓 max lies g acts)
  rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map, charpoly_natDegree_eq_dim, Fintype.card_fin, AutomorphicTensorProduct.satI, bind_fam] at this
  rw [AutomorphicTensorProduct.rank, sum_fam, this, Multiset.card_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [sat_eq (a i)]; simp

theorem cuspForm_ext_of_iso {a b : AutomorphicTensorProduct.CF F} (h : b.rk = a.rk) (iso : LocalHarmonicAnalysis.CuspIsometricEquivalent a.f (h ▸ b.f)) : a = b := by
  obtain ⟨⟨n, P⟩, p⟩ := a
  obtain ⟨⟨m, Q⟩, q⟩ := b
  obtain rfl : m = n := h
  obtain rfl : P = Q := LocalHarmonicAnalysis.multiplicityOne₄ F m P Q iso
  rfl

theorem form_unique (h : Matches σ ρ A) (h₁ : Matches σ ρ A₁) : A = A₁ := by
  have rk := (rank_eq h).trans (rank_eq h₁).symm
  obtain ⟨k, π, rfl⟩ := exists_fam A
  obtain ⟨k', π', rfl⟩ := exists_fam A₁
  rw [AutomorphicTensorProduct.rank, AutomorphicTensorProduct.rank, sum_fam, sum_fam] at rk
  obtain ⟨e, he⟩ := RankinSelbergTheory.Main.isobaric_strong_multiplicity_one F k k' (fun i => (π i).rk) (fun i => (π' i).rk) (fun i => (π i).f) (fun i => (π' i).f)
    (fun i => (π i).2) (fun i => (π' i).2) rk (by
      filter_upwards [h, h₁, ReciprocityAllWeights.GaloisAwayFromEll.eventually_exists_frobenius (F := F) (AlgebraicClosure F)] with v ⟨u, e⟩ ⟨u', e'⟩ ⟨g, 𝔓, max, lies, acts⟩
      choose α a using forall_fam.1 u
      choose β b using forall_fam.1 u'
      have := (e 𝔓 max lies g acts).symm.trans (e' 𝔓 max lies g acts)
      rw [AutomorphicTensorProduct.satI, AutomorphicTensorProduct.satI, bind_fam, bind_fam] at this
      refine ⟨α, β, a, b, ?_⟩
      rw [← Finset.sum_congr rfl fun i _ => sat_eq (a i), ← Finset.sum_congr rfl fun i _ => sat_eq (b i)]
      exact this)
  obtain rfl : π = π' ∘ e := funext fun i => (he i).elim fun h iso => cuspForm_ext_of_iso h iso
  rw [fam, fam, ← Multiset.map_map, Multiset.map_univ_val_equiv]

theorem matches_fam (C : St_charpoly) {π : Fin k → AutomorphicTensorProduct.CF F} {D : Split (PadicAlgCl ℓ) r fun i => (π i).rk}
    {ρs : ∀ i, Gal(AlgebraicClosure F/F) →* GL (Fin (π i).rk) (PadicAlgCl ℓ)} (rep : D.Rep ρ ρs) (h : ∀ i, ReciprocityAllWeights.GaloisAwayFromEll.Matches σ (ρs i) (π i).f) :
    Matches σ ρ (fam π) := by
  filter_upwards [eventually_all.2 h] with v h
  choose α a e using h
  refine ⟨forall_fam.2 fun i => ⟨_, a i⟩, fun 𝔓 max lies g acts => ?_⟩
  rw [((C _ _ _ _ D).2 _ _ (rep g⁻¹)).1, Polynomial.map_prod, roots_prod _ _
    (Finset.prod_ne_zero_iff.2 fun i _ => ((charpoly_monic _).map _).ne_zero), AutomorphicTensorProduct.satI, bind_fam]
  exact Finset.sum_congr rfl fun i _ => (e i 𝔓 max lies g acts).trans (sat_eq (a i)).symm

theorem trace_eq (cont : Continuous ρ) (cont₁ : Continuous ρ₁) (h : Matches σ ρ A) (h₁ : Matches σ ρ₁ A) (g) :
    (ρ g).val.trace = (ρ₁ g).val.trace := by
  refine congrFun (ReciprocityAllWeights.GaloisAwayFromEll.eq_of_frobenius (f := fun g => (ρ g).val.trace) (f' := fun g => (ρ₁ g).val.trace)
    (Units.continuous_val.comp cont).matrix_trace (Units.continuous_val.comp cont₁).matrix_trace ?_) g
  filter_upwards [h, h₁] with v ⟨_, e⟩ ⟨_, e'⟩ 𝔓 max lies g acts
  exact ReciprocityAllWeights.GaloisAwayFromEll.trace_eq_of_roots_eq σ.toRingHom ((e 𝔓 max lies g acts).trans (e' 𝔓 max lies g acts).symm)

theorem matches_of_isomorphic (h : Matches σ ρ A) (iso : ReciprocityAllWeights.GaloisAwayFromEll.Isomorphic ρ ρ₁) : Matches σ ρ₁ A := by
  obtain ⟨T, hT⟩ := iso
  filter_upwards [h] with v ⟨a, e⟩
  refine ⟨a, fun 𝔓 max lies g acts => ?_⟩
  rw [hT, ReciprocityAllWeights.GaloisAwayFromEll.charpoly_conj]
  exact e 𝔓 max lies g acts

end MainClauses.ArithmeticGeometry.IsobaricReciprocityDirectSums
