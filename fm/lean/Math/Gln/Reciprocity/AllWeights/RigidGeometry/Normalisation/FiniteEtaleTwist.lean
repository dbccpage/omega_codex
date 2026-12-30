import Gln.Reciprocity.AllWeights.RigidGeometry.Normalisation.LeftAdjoint
import Gln.Reciprocity.AllWeights.Schemes.IntegralModels.NormalisationTrace
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.TateSenTheory.KernelCokernelTwist
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.TateSenTheory.AxTate
import Gln.Reciprocity.AllWeights.RigidGeometry.Normalisation.ReductionCoefficient

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

variable {R₀ R : Type} [CommRing R₀] [CommRing R] [Algebra ℤ_[p] R₀] [Algebra ℤ_[p] R] [Algebra R₀ R] [IsScalarTower ℤ_[p] R₀ R]

namespace Red

theorem hasTwist_of_sum {X : Site p} {ι : Type} [Fintype ι] {K K' : ℕ → Coef X} (φ : ∀ n, ι → (K n).Hom (K' n))
    (r : ∀ n, ι → (K' n).Hom (K n)) (e : ℕ) (h : ∀ n c x, ∑ j, (r n j).u.app c ((φ n j).u.app c x) = (p : Ainf p) ^ e • x)
    {j : ℤ} {q : ℕ} (t : HasTwist j fun n => (K' n).H q) : HasTwist j fun n => (K n).H q :=
  retract_pi axTate t (fun n i => (φ n i).H q) (fun n i => (r n i).H q) e fun n => Coef.Hom.sum_comp (φ n) (r n) _ (h n) q

theorem isoUp_of_adj {X X' : Site p} {K : Coef X} {K' : Coef X'} (m : K.Map K') {L : X.C ⥤ X'.C} (adj : L ⊣ m.G)
    (bij : ∀ c, Function.Bijective fun x : K.F.obj c => m.u.app (L.obj c) (K.F.map (adj.unit.app c) x)) (q : ℕ) :
    DeRhamComparison.IsoUp p 0 (m.H q).f := isoUp_of_bijective (bijective_of_adj adj m.u bij q)

theorem exists_iso [Module.Finite R₀ R] (h : FiniteEtale p R₀ R) (n q : ℕ) :
    ∃ f : ((normalisationModPowCoefficient p R₀ R n).H q).Hom (PointsCohomology p R q n), DeRhamComparison.IsoUp p 0 f.f := by
  obtain ⟨L, adj, hL⟩ := exists_adjoint (p := p) h
  exact ⟨_, isoUp_of_adj (counitM closed (restrictAlgebraPoints (IsScalarTower.toAlgHom ℤ_[p] R₀ R)) (fun _ => rfl) n) (L := L) adj
    (fun c => counitM_bijective closed (restrictAlgebraPoints (IsScalarTower.toAlgHom ℤ_[p] R₀ R)) (fun _ => rfl) n (d := L.obj c) (adj.unit.app c) (hL c)) q⟩

end Red

theorem FiniteEtale.up (h : FiniteEtale p R₀ R) {j : ℤ} {q : ℕ} (t : HasTwist j (PointsCohomology p R₀ q)) : HasTwist j (PointsCohomology p R q) := by
  haveI := h.fin
  obtain ⟨e, m, ρ, s, hs⟩ := h.exists_traces
  choose f hf using fun n => Red.exists_iso h n q
  exact (Red.hasTwist_of_sum (K := Red.normalisationModPowCoefficient p R₀ R) (K' := fun n => (cO p n).on (padicAlgebraPoints p R₀))
    (fun n i => Red.trH closed (s i) n) (fun n i => Red.mulH R₀ (ρ i) n) e
    (Red.sum_mul_trace_eq_pow_smul closed ρ s hs) t).map f ⟨0, hf⟩

theorem FiniteEtale.down (h : FiniteEtale p R₀ R) (s : Splits (algebraMap R₀ R)) {j : ℤ} {q : ℕ} (t : HasTwist j (PointsCohomology p R q)) :
    HasTwist j (PointsCohomology p R₀ q) := by
  haveI := h.fin
  obtain ⟨e, u, hu⟩ := h.exists_trace_one s
  choose f hf using fun n => Red.exists_iso h n q
  exact Red.hasTwist_of_sum (K := fun n => (cO p n).on (padicAlgebraPoints p R₀)) (K' := Red.normalisationModPowCoefficient p R₀ R)
    (fun n (_ : Unit) => Red.mulH R₀ (1 : R) n) (fun n _ => Red.trH closed u n) e
    (Red.trace_mul_one_eq_pow_smul closed u hu) (t.comap f ⟨0, hf⟩)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
