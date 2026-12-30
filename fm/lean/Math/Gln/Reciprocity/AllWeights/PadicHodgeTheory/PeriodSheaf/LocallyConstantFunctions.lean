import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.LocallyCyclicTensor
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.AdicCompletion
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.Stalks

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.ClosedImmersionTensor

theorem nat_apply {C : Type 1} [Category.{0} C] {E E' : Fab C} (β : E ⟶ E') {c c' : C} (u : c ⟶ c') (m : E.obj c) :
    (β.app c').hom ((E.map u).hom m) = (E'.map u).hom ((β.app c).hom m) :=
  congrArg (fun t => t.hom m) (β.naturality u)

variable {p : ℕ} [Fact p.Prime]

section
variable {h : PerfectTestObject p ⥤ Type} {n : ℕ} {E : Fab h.Elements} (w : E ⟶ (ab ℤ_[p]).obj (CategoryOfElements.π h ⋙ Lam p n)) [IsIso w]
  {c : h.Elements} {o : E.obj c}
  (ho : (w.app c).hom o = ULift.up (LocallyConstant.const (PrimeSpectrum c.1.A) (1 : ZMod (p ^ n))))

theorem w_inj (c : h.Elements) (m : E.obj c) (hm : (w.app c).hom m = 0) : m = 0 :=
  (injective_iff_map_eq_zero (w.app c).hom).1 ((ConcreteCategory.isIso_iff_bijective (w.app c)).1 inferInstance).1 m hm

include ho

theorem pow_smul_eq_zero : p ^ n • o = 0 := by
  refine w_inj w c _ ?_
  rw [map_nsmul, ho]
  refine ULift.ext _ _ (LocallyConstant.ext fun q => ?_)
  change p ^ n • (1 : ZMod (p ^ n)) = 0
  rw [nsmul_one, ZMod.natCast_self]

theorem exists_local (m : E.obj c) (q : PrimeSpectrum c.1.A) : ∃ ε ∈ (c.1.ult q).U, IsIdempotentElem ε ∧ ∃ j : ℕ,
    ∀ (c' : h.Elements) (u : c ⟶ c'), u.1.g (c.1.sh ε) = 1 → (E.map u).hom (m - j • o) = 0 := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨a, j, ha, hq, k⟩ := exists_const (A := c.1.A) (N := p ^ n) ((w.app c).hom m).down q
  obtain ⟨ε, ⟨i, rfl⟩, -⟩ := c.1.idem a ha
  refine ⟨ε, ⟨i, hq⟩, i, j, fun c' u hu => w_inj w c' _ ?_⟩
  rw [nat_apply, map_sub, map_nsmul, ho]
  exact ULift.ext _ _ (LocallyConstant.ext fun q' => k _ u.1.g hu q')

theorem exists_local' {E' : Fab h.Elements} (β : E ⟶ E') (surj : Function.Surjective (β.app c).hom) (m : E'.obj c)
    (q : PrimeSpectrum c.1.A) : ∃ ε ∈ (c.1.ult q).U, IsIdempotentElem ε ∧ ∃ j : ℕ,
    ∀ (c' : h.Elements) (u : c ⟶ c'), u.1.g (c.1.sh ε) = 1 → (E'.map u).hom (m - j • (β.app c).hom o) = 0 := by
  obtain ⟨m, rfl⟩ := surj m
  obtain ⟨ε, a, i, j, k⟩ := exists_local w ho m q
  refine ⟨ε, a, i, j, fun c' u hu => ?_⟩
  rw [← map_nsmul, ← map_sub, ← nat_apply, k c' u hu, map_zero]

end

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.ClosedImmersionTensor
