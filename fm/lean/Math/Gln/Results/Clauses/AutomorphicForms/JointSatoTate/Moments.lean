import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.Steps
import Gln.Results.Clauses.AutomorphicForms.NewformSatoTate.EquidistributedClasses
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.BoundedVectors
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.AlmostEverywhereMatching

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open NumberField MeasureTheory Filter Matrix
open GeneralLinearForms.MainStatements₂ (PrimeSum CuspidalRep Isobaric)
open GeneralLinearForms.MainStatements₂.Sato2 (Normal Normalised)
open scoped ComplexConjugate Kronecker

namespace MainClauses.ArithmeticGeometry.Joint
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF satI)
open Dict (Same)

section
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {F G : Γ → ℂ}

def IsCharacter (F : Γ → ℂ) : Prop := ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (T : Γ →* Matrix n n ℂ), Continuous T ∧ ∀ y, (T y).trace = F y

theorem IsCharacter.const (n : ℕ) : IsCharacter fun _ : Γ => (n : ℂ) := ⟨Fin n, inferInstance, inferInstance, 1, continuous_const, fun _ => by simp⟩

theorem IsCharacter.mul (a : IsCharacter F) (b : IsCharacter G) : IsCharacter fun y => F y * G y := by
  obtain ⟨n, _, _, S, c, s⟩ := a
  obtain ⟨m, _, _, T, d, t⟩ := b
  have : ContinuousMul ℂ := NonUnitalSeminormedRing.toContinuousMul
  exact ⟨n × m, inferInstance, inferInstance, ⟨⟨fun y => S y ⊗ₖ T y, by simp⟩, fun x y => by simp only [map_mul, mul_kronecker_mul]⟩,
    continuous_matrix fun i j => (c.matrix_elem i.1 j.1).mul (d.matrix_elem i.2 j.2), fun y => (trace_kronecker _ _).trans (by rw [s, t])⟩

theorem IsCharacter.pow (a : IsCharacter F) (j : ℕ) : IsCharacter fun y => F y ^ j := by
  induction j with
  | zero => simpa using IsCharacter.const (Γ := Γ) 1
  | succ j h => simpa only [pow_succ] using h.mul a

theorem IsCharacter.conj (a : IsCharacter F) : IsCharacter fun y => conj (F y) := by
  obtain ⟨n, _, _, S, c, s⟩ := a
  exact ⟨n, inferInstance, inferInstance, (starRingEnd ℂ).mapMatrix.toMonoidHom.comp S, c.matrix_map Complex.continuous_conj,
    fun y => (map_sum (starRingEnd ℂ) _ _).symm.trans (congrArg _ (s y))⟩

theorem IsCharacter.sum {J : Type} [Fintype J] {x : J → Γ → ℂ} (a : ∀ i, IsCharacter (x i)) : IsCharacter fun y => ∑ i, x i y := by
  classical
  choose n _ _ S c s using a
  exact ⟨Σ i, n i, inferInstance, inferInstance, (blockDiagonal'RingHom n ℂ).toMonoidHom.comp (MonoidHom.pi S), (continuous_pi c).matrix_blockDiagonal',
    fun y => (trace_blockDiagonal' _).trans (Finset.sum_congr rfl fun i _ => s i y)⟩
end

theorem primeSum_of_normal (N : GeneralLinearForms.MainStatements₂.Result ∧ GeneralLinearForms.MainStatements₂.AllFieldsComplements) {K J : Type} [Field K] [NumberField K] [Fintype J] (P : J → Isobaric K) (h : ∀ i, Normal (P i))
    (F : (J → ℂ) → ℂ) (hF : ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] (x : J → Γ → ℂ), (∀ i, IsCharacter (x i)) → IsCharacter fun y => F (x · y)) :
    ∃ c : ℂ, PrimeSum (fun v => F fun i => ((P i).roots v).sum) fun x => c * x := by
  obtain ⟨D, -⟩ := (N.2.fields K).sato.components J P h
  obtain ⟨n, _, _, T, c, t⟩ := hF D.Γ (fun i y => (y.val i).val.trace) fun i => ⟨_, inferInstance, inferInstance,
    (Submonoid.subtype _).comp ((Pi.evalMonoidHom _ i).comp D.Γ.subtype), continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val), fun _ => rfl⟩
  borelize ↥D.Γ
  obtain ⟨ν, _, _⟩ := Law.Indep.exists_haar D.Γ
  refine ⟨_, Law.Three.primeSum_congr (Law.Forms.good_trace ν D.law T c).2 (D.roots.mono fun v e => ?_)⟩
  exact (congrArg F (funext fun i => (congrArg Multiset.sum (e i)).symm.trans (trace_eq_sum_roots_charpoly _).symm)).trans (t _).symm

variable (D : AutomorphicFormDictionary) {k : Fld} [NumberField k]
include D

theorem exists_same {ρ : CF k} (u : ρ.f.Unitary) : ∃ π : CuspidalRep k, Same {π} {ρ} := by
  obtain ⟨P, h, -⟩ := (D.2 k).bijection.2 {ρ} fun _ m => Multiset.mem_singleton.1 m ▸ u
  obtain ⟨π, rfl⟩ := Multiset.card_eq_one.1 (Multiset.card_eq_card_of_rel (((D.2 k).members _ _).1 h))
  exact ⟨π, h⟩

theorem normalised (G : GaloisRepDefinitionsComparison) {π : CuspidalRep k} {ρ : CF k} (h : Same {π} {ρ}) (c : AutomorphicRepresentationsGL.Cen ρ.f.1 0) : Normalised π := fun φ m z t pos inf fin g => by
  obtain ⟨σ, rfl, -, ⟨⟨e, he⟩, -⟩, -⟩ := ((D.2 k).cuspidal π ρ).1 h
  have mem := (((G k).2.2.2 π σ e h he fun y => φ (e.symm y)).1 (by simpa using m)).1
  have eq : e (RamanujanSelberg.blockScalarDiagonal π.n z) = AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log t)) := Prod.ext (Prod.ext
    (funext fun w => ((he _).1 w).trans (RamanujanSelberg.AdelicModelIsomorphism.map_diag _ _ _ ((congrFun (congrArg Prod.fst inf) w).trans (Real.exp_log pos).symm)))
    (funext fun w => ((he _).2.1 w).trans (RamanujanSelberg.AdelicModelIsomorphism.map_diag _ _ _ ((congrFun (congrArg Prod.snd inf) w).trans
      ((congrArg Complex.ofReal (Real.exp_log pos)).symm.trans (Complex.ofReal_exp _))))))
    ((he _).2.2.trans (RamanujanSelberg.AdelicModelIsomorphism.map_diag _ _ _ fin))
  have := c _ mem (Real.log t) (e g)
  rw [← eq, ← map_mul] at this
  simpa using this

theorem s_moments (G : GaloisRepDefinitionsComparison) (N : GeneralLinearForms.MainStatements₂.Result ∧ GeneralLinearForms.MainStatements₂.AllFieldsComplements) : St_moments := fun k _ A h a b => by
  obtain ⟨m, ρ, rfl⟩ := IsobaricReciprocityDirectSums.exists_fam A
  have c := IsobaricReciprocityDirectSums.forall_fam.1 h
  choose π same using fun i => exists_same D (ρ := ρ i) ⟨0, rfl, c i⟩
  refine (primeSum_of_normal N (fun i => {π i}) (fun i => .inl ⟨_, rfl, .inl (normalised D G (same i) (c i))⟩) (fun s => (∑ i, s i) ^ a * conj (∑ i, s i) ^ b)
    fun _ _ _ _ x => ((IsCharacter.sum x).pow a).mul ((IsCharacter.sum x).conj.pow b)).imp fun _ p => Law.Three.primeSum_congr p ?_
  filter_upwards [eventually_all.2 fun i => (same i).2] with v e
  have : (satI (IsobaricReciprocityDirectSums.fam ρ) v).sum = ∑ i, (Isobaric.roots {π i} v).sum := by
    rw [satI, IsobaricReciprocityDirectSums.bind_fam, Multiset.sum_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← e i, satI, Multiset.singleton_bind]
  rw [this]

end MainClauses.ArithmeticGeometry.Joint
