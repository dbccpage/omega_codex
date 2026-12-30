import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.SteinbergForms
section

open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula

theorem SemistableCompatibility.autB_of_localGlobalIwahoriDefinite : NonPolarizableAndCovers.CuspFormPointExists → SemistableCompatibility.T.LocalGlobalIwahoriDefinite → SemistableCompatibility.T.IwahoriCuspFormGaloisRep := by
  intro hD hL k _ _ p _ ι n P a r w v lo hi hn hG hC hS hA hw hdeg hfix ha
  obtain ⟨l, D, S, Y, α, hla, hP, -, -, hpt⟩ := hD k p ι n P a r {w} hG hC hS hA (by
    intro w' hw'
    rw [Finset.mem_singleton] at hw'
    subst hw'
    refine ⟨hw, ?_, hfix⟩
    rw [Finset.mem_singleton]
    exact hG.spl w' hw)
  obtain ⟨hsst, hbox, -⟩ := hL k p ι n l D S {w} Y _ α r w v hn hG hdeg hP (Finset.mem_singleton_self w) hpt
  refine ⟨hsst, ?_⟩
  obtain ⟨M, hM, hMb⟩ := hbox
  refine ⟨M, hM, fun j hj x hx => ?_⟩
  have hx' := hMb j hj x hx
  rw [hla] at hx'
  have h1 := ha (NonPolarizableAndCovers.emb ι k j) (Fin.last n)
  have h2 := ha (NonPolarizableAndCovers.emb ι k j) 0
  constructor <;> omega
end
section

open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false

def SemistableCompatibility.T.MatchB : Prop := AllL fun k _ _ p _ ι => ∀ (n : ℕ) (P : Cusp k (Fin (n + 1))) a (r : Rep (n + 1) (Ol p))
  (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), 0 < n → NonPolarizableAndCovers.IsGoodField k p ι (n + 1) → Coh a P → SphIn P → NonPolarizableAndCovers.IsAttachedAlmostEverywhere ι P r → w ∈ ovP k p →
  n + 1 ≤ PerfectRingCohomology.deg p k v.P → AutomorphicRepresentationsGL.Fixes (P.loc w) (AutomorphicRepresentationsGL.Iw w (n + 1)) →
  PadicHodge.sst (n + 1) p k v.P r ∧ ∃ α, NonPolarizableAndCovers.HasIwahoriEigenvector (P.loc w) α ∧ ∀ j : Qb →+* Ql p, PadicHodge.Ind j v.P → ∀ f, UnitarySimilitudeShimura.qw w = p ^ f →
    ∀ R N g, PadicHodge.IsWeilDeligneRepOf (PadicHodge.localGaloisComap j k v.P) (PadicHodge.localPullbackRep j r) R N → g ∈ PadicHodge.localGaloisComap j k v.P → PadicHodge.Deg g 0 f →
      (R g).charpoly.map ι.toRingHom = NormalizedHeckePolynomial (n + 1) w (Finset.univ.val.map α) ∧
      ((P.loc w).Sph → (R g).charpoly.map ι.toRingHom = NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (P.loc w)))

theorem SemistableCompatibility.matchB_of : NonPolarizableAndCovers.CuspFormPointExists → NonPolarizableAndCovers.IwahoriRefinements → SemistableCompatibility.T.LocalGlobalIwahoriDefinite → SemistableCompatibility.T.MatchB := by
  intro hD hI hL k _ _ p _ ι n P a r w v hn hG hC hS hA hw hdeg hfix
  obtain ⟨l, D, S, Y, α, hla, hP, -, hα, hpt⟩ := hD k p ι n P a r {w} hG hC hS hA (by
    intro w' hw'
    rw [Finset.mem_singleton] at hw'
    subst hw'
    refine ⟨hw, ?_, hfix⟩
    rw [Finset.mem_singleton]
    exact hG.spl w' hw)
  obtain ⟨hsst, -, hch⟩ := hL k p ι n l D S {w} Y _ α r w v hn hG hdeg hP (Finset.mem_singleton_self w) hpt
  have hev := hα w (Finset.mem_singleton_self w)
  refine ⟨hsst, α w, hev, fun j hj f hf R N g hW hg hd => ⟨hch j hj f hf R N g hW hg hd, fun hs => ?_⟩⟩
  rw [((hI k w (n + 1) (P.loc w) (Nat.succ_pos n) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good P w)).2.2 _ hev).2.1 hs]
  exact hch j hj f hf R N g hW hg hd
end
