import Gln.Results.AllFields.WeilForm.Reduction
import Gln.Results.Clauses.AutomorphicForms.Transfer.GlobalParameter
import Gln.Results.Clauses.GaloisRepresentations.LGroup.ParameterExtension

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace SectionsAndComplements.Close.WeilForm
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)
open BaseChangeAndInduction (UH)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate IdeleClass atPlace modulus)
open MainClauses.ArithmeticGeometry.Lift (U)
open MainClauses.ArithmeticGeometry.Transfer (Grp)
open MainClauses.ArithmeticGeometry.Transfer.Global (mem)

def scale {G : Type} [Group G] {n : ℕ} (l : G → ℂ) (h : ∀ a b, l (a * b) = l a + l b) (u : G →* U n) : G →* GL (Fin n) ℂ :=
  MonoidHom.toHomUnits
    { toFun := fun g => exp (l g) • (u g).val
      map_one' := by
        have : l 1 = 0 := by simpa using h 1 1
        rw [this, map_one, exp_zero, one_smul]
        rfl
      map_mul' := fun a b => by
        rw [h, map_mul, Complex.exp_add, smul_mul_smul_comm]
        rfl }

theorem scale_irreducible {G : Type} [Group G] {n : ℕ} {l : G → ℂ} (h : ∀ a b, l (a * b) = l a + l b) {u : G →* U n} (i : Irred (Transfer.Global.mat u)) :
    IsIrreducible (scale l h u) := ⟨i.1, fun W s => i.2 W fun g v m => by
  have : (exp (l g) • (u g).val) *ᵥ v ∈ W := s g v m
  rw [smul_mulVec] at this
  exact (W.smul_mem_iff (exp_ne_zero _)).1 this⟩

theorem cont_exp {X : Type} [TopologicalSpace X] (c : ℂ) {l : X → ℝ} (h : Continuous l) : Continuous fun x => exp (c * l x) :=
  haveI : ContinuousMul ℂ := NonUnitalSeminormedRing.toContinuousMul
  (continuous_const.mul (continuous_ofReal.comp h)).cexp

variable {D : Datum} (B : Base D) {k : Fld} [NumberField k]
include B

theorem members : ∃ u : ∀ π : AutomorphicTensorProduct.CF k, Grp D k →* U (AutomorphicTensorProduct.rank {π}), ∀ (Y : Isob k) n (R : D.Z → LocalLanglandsTheory.Mat n), IsAttachedParameter Y D R →
    (∀ π ∈ Y, Irred (Transfer.Global.mat (u π))) ∧ ∀ z : Grp D k, (R z).trace = (Y.map fun π => (u π z).val.trace).sum := by
  have L := B.lawsA k
  have : ∀ π : AutomorphicTensorProduct.CF k, ∃ (u : Grp D k →* U (AutomorphicTensorProduct.rank {π})) (r : D.Z → LocalLanglandsTheory.Mat (AutomorphicTensorProduct.rank {π})), AutomorphicTensorProduct.Unit {π} → IsAttachedParameter {π} D r ∧ ∀ z : Grp D k, r z = (u z).val := fun π => by
    by_cases h : AutomorphicTensorProduct.Unit {π}
    · obtain ⟨r, a⟩ := L.par _ h
      obtain ⟨u, -, e⟩ := Transfer.Global.exists_hom B a.2.1
      exact ⟨u, r, fun _ => ⟨a, e⟩⟩
    · exact ⟨1, 0, fun a => (h a).elim⟩
  choose u r hu using this
  have one {Y : Isob k} (a : AutomorphicTensorProduct.Unit Y) {π} (m : π ∈ Y) : AutomorphicTensorProduct.Unit {π} := fun τ hτ => a τ (Multiset.mem_singleton.1 hτ ▸ m)
  refine ⟨u, fun Y n R a => ⟨fun π m => (Transfer.Global.irred B (hu π (one a.1 m)).2).1 ((GlobalCorrespondence₂.irr B (hu π (one a.1 m)).1).1 rfl), ?_⟩⟩
  induction Y using Multiset.induction_on generalizing n R with
  | empty =>
    obtain rfl : n = 0 := L.dim _ _ _ a
    exact fun z => by simp [Matrix.trace]
  | cons π Y ih =>
    obtain ⟨hr, e⟩ := hu π (one a.1 (Multiset.mem_cons_self _ _))
    obtain ⟨r', hr'⟩ := L.par Y fun τ hτ => a.1 τ (Multiset.mem_cons_of_mem hτ)
    obtain ⟨t, ht, et⟩ := (B.reps k).add _ _ (fun z => (r π z).trace) (fun z => (r' z).trace) ⟨r π, hr.2.1, fun _ _ => rfl⟩ ⟨r', hr'.2.1, fun _ _ => rfl⟩
    intro z
    have hz := (mem B _).2 z.2
    rw [Multiset.map_cons, Multiset.sum_cons, ← ih _ r' hr', ← e]
    exact ((L.inj _ _ R t _ _ a (L.add _ _ _ (r π) r' t _ _ hr hr' ht et)).1 (Multiset.singleton_add π Y).symm z hz).trans (et z hz)

omit B in
theorem globalParameters (N : St_norm) (P : St_pieces) (J : St_irreducible) (K : St_core) (T : St_twist) : GlobalParameters := fun F hF k _ s E _ f hf D hD => by
  have B := Pairs.base hD
  have cA := (localGlobal.2 D hD).1
  obtain ⟨-, -, un, K⟩ := K F hF k s E f hf
  obtain ⟨ex, K⟩ := K D hD
  obtain ⟨-, cN, aN, fN, -⟩ := N F hF k
  obtain ⟨T₁, T₂⟩ := T F hF k s E f hf
  refine ⟨ex, fun Φ g => ?_⟩
  have unitary {m} {r : L F k f →* U m} {ρ : D.Z → LocalLanglandsTheory.Mat m} (c : IsContinuous r) (e : ∀ z : Grp D k, ρ z = (r (Φ z)).val) :
      ∃ X, IsAttachedParameter X D ρ ∧ IsLift (fun a => (r a).val) X :=
    let ⟨X, a⟩ := (B.lawsA k).aut m ρ (K Φ m r ρ 0 g c e).1
    ⟨X, a, (K Φ m r ρ X g c e).2 (cA k _ _ _ a)⟩
  have add (c : ℂ) (a b : Grp D k) : c * logNorm (Φ (a * b)).right = c * logNorm (Φ a).right + c * logNorm (Φ b).right := by
    rw [map_mul, SemidirectProduct.mul_right, aN, ofReal_add, mul_add]
  have cΦ : Continuous fun z => ((Φ z).left, (Φ z).right) := g.1.cont.prodMk g.2.cont
  refine ⟨fun Φ' g' e => ?_, fun m r ρ c e => ⟨(K Φ m r ρ 0 g c e).1, fun Y => ?_⟩, fun x m r R Y c e l => ?_⟩
  · obtain ⟨a, one, ha⟩ := Transfer.Global.unique_global B cA hf g.1 g'.1
    refine ⟨.inl a.left, rfl, fun z => ?_⟩
    have := LGroupGaloisRepresentations.Extend.pull_conj (p := toGal F k) (w := SemidirectProduct.rightHom.comp Φ) (φ := galois.comp Φ) (φ' := galois.comp Φ') (fun _ => rfl)
      (fun z => congrArg (toGal F k) (e z)) one ha z
    exact (show Φ' z = ⟨(Φ' z).left, (Φ z).right⟩ from SemidirectProduct.ext rfl (e z).symm).trans this
  · obtain ⟨X, a, l⟩ := unitary c e
    refine ⟨⟨fun y => un _ _ _ _ l y ▸ ⟨a.1, cA k _ _ _ a⟩, fun y => (K Φ m r ρ Y g c e).2 y.2⟩, fun y => ?_⟩
    obtain rfl := un _ _ _ _ l y
    refine ⟨GlobalCorrespondence₂.irr B a, fun τ => ?_⟩
    let ν : Grp D k →* ℂ :=
      { toFun := fun z => exp (-(τ * I) * logNorm (Φ z).right)
        map_one' := by
          have : -(τ * I) * logNorm (Φ 1).right = 0 := by simpa using add (-(τ * I)) 1 1
          rw [this, exp_zero]
        map_mul' := fun a b => by rw [add, Complex.exp_add] }
    refine Transfer.Global.count_eq B a (r := r.comp Φ) e (ν := ν) ⟨cont_exp _ (cN.comp g.2.cont), fun z => ?_, fun p y t z σ h ez => ?_⟩
    · show ‖exp (-(τ * I) * logNorm (Φ z).right)‖ = 1
      rw [norm_exp]
      simp
    · obtain ⟨ι, i, eι⟩ := g.2.fin p y
      exact (congrArg (fun w : Weil F k => exp (-(τ * I) * logNorm w)) (eι ⟨σ, h⟩ t z ez)).trans (fN _ (B.weil.max p y).1 ι i ⟨σ, h⟩ _)
  · obtain ⟨⟨c, d, y, V, cV, -, eV⟩, -⟩ := P F hF k s E _ m (r.comp (.mk' (twist x) (T₁ x).1)) (c.comp ((T₁ x).2.prodMk continuous_snd))
    choose ρ _ eρ using fun j => FunctorialityConsequences.isRep B k ((V j).comp Φ) ((cV j).comp cΦ)
    choose X a lX using fun j => unitary (cV j) (eρ j)
    obtain rfl := un _ _ _ _ (T₂ m c d y _ _ X lX eV) l
    obtain ⟨u, hu⟩ := members B (k := k)
    rw [J _ m R (Σ j, X j) (fun i => AutomorphicTensorProduct.rank {(i.2 : AutomorphicTensorProduct.CF k)}) (fun i => scale (fun z => y i.1 * logNorm (Φ z).right) (add (y i.1)) (u i.2))
      (fun i => scale_irreducible _ ((hu _ _ _ (a i.1)).1 _ Multiset.coe_mem)) fun z => ?_]
    · simp [Multiset.card_sum]
    · rw [e, Fintype.sum_sigma]
      refine (eV (Φ z)).trans (Finset.sum_congr rfl fun j _ => ?_)
      have := (hu _ _ _ (a j)).2 z
      rw [eρ, ← Multiset.map_univ] at this
      refine (congrArg (_ * ·) this).trans ((Finset.mul_sum ..).trans (Finset.sum_congr rfl fun π _ => ?_))
      exact (trace_smul (exp (y j * logNorm (Φ z).right)) (u π z).val).symm

end SectionsAndComplements.Close.WeilForm
