import Gln.Results.AllFields.LawsOfLifts.Steps
import Gln.Results.AllFields.BlockLifts.Main
import Gln.Results.AllFields.LHomomorphisms.Criterion

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical Pointwise

noncomputable section
namespace SectionsAndComplements.Close.LawsOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.FunctorialOperations MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob dualI satI)
open BlockLifts (Splitting IsBlockEmbedding)
open Rest.Hom (regularFunctionsOnDual₂ reg_inv IsGraph)
open Formal (Has)

namespace Tr
variable {k : Fld} {s s' s₀ m m' : ℕ} {E : Fin s → Fld} {E' : Fin s' → Fld} {E₀ : Fin s₀ → Fld} {n : Fin s → ℕ} {n' : Fin s' → ℕ}
  {r : ComplexLGroup k E n →* GL (Fin m) ℂ} {r' : ComplexLGroup k E n →* GL (Fin m') ℂ}

theorem comp {n₀} {u : ComplexLGroup k E n →* ComplexLGroup k E' n'} {v : ComplexLGroup k E₀ n₀ →* ComplexLGroup k E n} (hu : IsLHomomorphism u) (hv : IsLHomomorphism v) : IsLHomomorphism (u.comp v) :=
  ⟨fun a => (hu.1 _).trans (hv.1 a), fun m r a => hv.2 m _ (hu.2 m r a)⟩

theorem comp_algebraic {t : GL (Fin m) ℂ →* GL (Fin m') ℂ} (a : IsAlgebraicLGroupRep r) (a' : FunctorialOperations.IsAlgebraic t) : IsAlgebraicLGroupRep (t.comp r) := by
  refine ⟨a.1.imp fun N p => ⟨p.1, fun g q => by rw [MonoidHom.comp_apply, p.2 g q, map_one]⟩, fun p q => ?_⟩
  have pull : ∀ φ ∈ SatoTateMaximalCompact.regularFunctionsGL (Fin m), (fun a => φ (r ⟨a, 1⟩)) ∈ regularFunctionsOnDual₂ k E n := by
    refine SatoTateMaximalCompact.ZariskiClosure.ind (fun b c => a.2 b c) (fun b c => ?_) (fun c => algebraMap_mem _ c) (fun _ _ => add_mem) fun _ _ => mul_mem
    exact Set.mem_of_eq_of_mem (funext fun a => congrArg (fun z : GL (Fin m) ℂ => z.val b c) (map_inv (r.comp SemidirectProduct.inl) a).symm) (reg_inv (a.2 b c))
  exact pull _ (a' p q)

theorem both (a : IsAlgebraicLGroupRep r) (a' : IsAlgebraicLGroupRep r') : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal k, (g : GQ) ∈ Gal N → r ⟨1, g⟩ = 1 ∧ r' ⟨1, g⟩ = 1 :=
  have ⟨N, _, p⟩ := a.1
  have ⟨N', _, p'⟩ := a'.1
  ⟨N ⊔ N', inferInstance, fun g q => ⟨p g (CharactersWithLocalConditions.Gal_anti le_sup_left q), p' g (CharactersWithLocalConditions.Gal_anti le_sup_right q)⟩⟩

theorem exists_sum (a : IsAlgebraicLGroupRep r) (a' : IsAlgebraicLGroupRep r') :
    ∃ t : _ →* GL (Fin (m + m')) ℂ, IsAlgebraicLGroupRep t ∧ ∀ g, (t g).val.charpoly = (r g).val.charpoly * (r' g).val.charpoly := by
  let f : ComplexLGroup k E n →* Matrix (Fin (m + m')) (Fin (m + m')) ℂ :=
    { toFun g := reindex finSumFinEquiv finSumFinEquiv (fromBlocks (r g).val 0 0 (r' g).val)
      map_one' := by simp only [map_one, Units.val_one, fromBlocks_one, reindex_apply, submatrix_one_equiv]
      map_mul' g h := by
        simp only [map_mul, Units.val_mul, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] }
  refine ⟨f.toHomUnits, ⟨(both a a').imp fun N p => ⟨p.1, fun g q => Units.ext ?_⟩, fun i j => ?_⟩, fun g => (charpoly_reindex _ _).trans (charpoly_fromBlocks_zero₁₂ ..)⟩
  · show reindex _ _ (fromBlocks (r _).val 0 0 (r' _).val) = 1
    simp only [p.2 g q, Units.val_one, fromBlocks_one, reindex_apply, submatrix_one_equiv]
  show (fun g => fromBlocks (r ⟨g, 1⟩).val 0 0 (r' ⟨g, 1⟩).val (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)) ∈ _
  rcases finSumFinEquiv.symm i with p | p <;> rcases finSumFinEquiv.symm j with q | q
  exacts [a.2 p q, zero_mem _, zero_mem _, a'.2 p q]

theorem tensor_algebraic (a : IsAlgebraicLGroupRep r) (a' : IsAlgebraicLGroupRep r') {t} (e : IsTensor r r' t) : IsAlgebraicLGroupRep t := by
  refine ⟨(both a a').imp fun N p => ⟨p.1, fun g q => Units.ext ?_⟩, fun i j => ?_⟩
  · simp only [e _, p.2 g q, Units.val_one, one_kronecker_one, reindex_apply, submatrix_one_equiv]
  · exact Set.mem_of_eq_of_mem (funext fun g => congrFun₂ (e ⟨g, 1⟩) i j)
      (mul_mem (a.2 (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1) (a'.2 (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2))

variable [∀ i, NumberField (E i)] {A : ∀ i, Isob (E i)}

theorem sum_single {t : ℕ} {p : Fin t → Fin s} (A : ∀ j, Isob (E (p j))) (Φ : ∀ i, Isob (E i) → ℂ) (zero : ∀ i, Φ i 0 = 0) (add : ∀ i B C, Φ i (B + C) = Φ i B + Φ i C) (i) :
    Φ i ((∑ j, Pi.single (p j) (A j) : ∀ i, Isob (E i)) i) = ∑ j with p j = i, Φ (p j) (A j) := by
  rw [Finset.sum_apply, Finset.sum_filter]
  refine (map_sum (⟨⟨Φ i, zero i⟩, add i⟩ : _ →+ ℂ) _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
  split_ifs with q
  · subst q
    rw [Pi.single_eq_same]
    rfl
  · rw [Pi.single_eq_of_ne (Ne.symm q), map_zero]

theorem lHom (S : Splitting k A n) : IsLHomomorphism S.β := ⟨S.isBlockEmbedding.right, fun _ _ => S.isBlockEmbedding.algebraic⟩

variable [NumberField k] [∀ i, NumberField (E' i)] [∀ i, NumberField (E₀ i)] (H : Rest.Hom.Result) (h : ∀ i, k ≤ E i)
include h

theorem split (rk : ∀ i, AutomorphicTensorProduct.rank (A i) = n i) : Nonempty (Splitting k A n) := (((BlockLifts.result.2.1 k s E h).2 A).1 n).2 rk

theorem transfer (S : Splitting k A n) : IsTransfer S.f S.x S.β A := fun l i t =>
  have p := ((BlockLifts.result.2.2.1 k s E h A n).1 S l).1
  ⟨fun v g => p.fin v g i t, fun w z => p.real w z i t, fun w z => p.complex w z i t⟩

theorem exists_has (AA : AlmostAll) (rk : ∀ i, AutomorphicTensorProduct.rank (A i) = n i) : ∃ a : AutomorphicTensorProduct.Pl k → ComplexLGroup k E n,
    ∀ {m : ℕ} {r : ComplexLGroup k E n →* GL (Fin m) ℂ}, IsAlgebraicLGroupRep r → ∀ Y, IsLiftAlongRepresentation r A Y ↔ Has Y fun v => r (a v) := by
  obtain ⟨p, q⟩ := (AA k s E h).2 A n rk
  replace p : ∀ᶠ v in cofinite, IsSatake h A v (Classical.epsilon (IsSatake (n := n) h A v)) := p.mono fun v p => Classical.epsilon_spec p.2.1
  exact ⟨_, fun a Y => ⟨fun y => (p.and (((q _ _ a).2 Y).1 y).2).mono fun v c => c.2 _ c.1, fun y => ((q _ _ a).2 Y).2 ((p.and y).mono fun v c => ⟨_, c⟩)⟩⟩

include H

section
variable (h₀ : ∀ i, k ≤ E₀ i) {f : ∀ i, Isob (E₀ i)} {x : Fin s₀ → ℝ} {v : _ →* ComplexLGroup k E n} (un : ∀ i, AutomorphicTensorProduct.Unit (f i)) (hv : IsLHomomorphism v) (a : IsTransfer f x v A)
include h₀ un hv a

theorem ranks (i) : AutomorphicTensorProduct.rank (A i) = n i := (((H.2.1.2.1 k s₀ E₀ h₀ f x un).2 s E n v h hv).2 A a i).1

theorem lift_iff (alg : IsAlgebraicLGroupRep r) (Y) : IsLiftAlongRepresentation r A Y ↔ IsComplexLift f x (r.comp v) Y :=
  have c (S : Splitting k A n) := ((H.2.2.2.2.1 k s E h).1 n _ _ h₀ f x v A un hv a _ _ (fun _ => h _) S.f S.x S.β A S.isSplitting.1 (lHom S) (transfer h S) rfl).2 m r Y alg
  ⟨fun y => (split h y.1).elim fun S => (c S).1 (y.2 S), fun y => ⟨ranks H h h₀ un hv a, fun S => (c S).2 y⟩⟩

theorem transfer_iff (h' : ∀ i, k ≤ E' i) {u : ComplexLGroup k E n →* ComplexLGroup k E' n'} (hu : IsLHomomorphism u) (B) : IsTransferAlongLHomomorphism A u B ↔ IsTransfer f x (u.comp v) B :=
  have c (S : Splitting k A n) := ((H.2.2.2.2.1 k s E h).1 n _ _ h₀ f x v A un hv a _ _ (fun _ => h _) S.f S.x S.β A S.isSplitting.1 (lHom S) (transfer h S) rfl).1 s' E' h' n' u B hu
  ⟨fun y => (split h y.1).elim fun S => (c S).1 (y.2 S), fun y => ⟨ranks H h h₀ un hv a, fun S => (c S).2 y⟩⟩
end

theorem lift_split (S : Splitting k A n) (alg : IsAlgebraicLGroupRep r) (Y) : IsLiftAlongRepresentation r A Y ↔ IsComplexLift S.f S.x (r.comp S.β) Y :=
  lift_iff H h (fun _ => h _) S.isSplitting.1 (lHom S) (transfer h S) alg Y

theorem lift_comp (alg : IsAlgebraicLGroupRep r) {Y} (y : IsLiftAlongRepresentation r A Y) {t : GL (Fin m) ℂ →* GL (Fin m') ℂ} (a : FunctorialOperations.IsAlgebraic t) (Z) : IsLift t Y Z ↔ IsLiftAlongRepresentation (t.comp r) A Z :=
  (split h y.1).elim fun S => ((((H.2.2.2.2.1 k _ _ fun _ => h _).2 S.f S.x S.isSplitting.1).2 m m' _ t Y (S.isBlockEmbedding.algebraic alg) a (y.2 S)).2 Z).trans
    (lift_split H h S (comp_algebraic alg a) Z).symm

variable (h' : ∀ i, k ≤ E' i) {u : ComplexLGroup k E n →* ComplexLGroup k E' n'} (hu : IsLHomomorphism u)
include h' hu

theorem transfer_split (S : Splitting k A n) (B) : IsTransferAlongLHomomorphism A u B ↔ IsTransfer S.f S.x (u.comp S.β) B :=
  transfer_iff H h (fun _ => h _) S.isSplitting.1 (lHom S) (transfer h S) h' hu B

theorem lift_transfer {B} (b : IsTransferAlongLHomomorphism A u B) {r : _ →* GL (Fin m) ℂ} (alg : IsAlgebraicLGroupRep r) (Y) : IsLiftAlongRepresentation (r.comp u) A Y ↔ IsLiftAlongRepresentation r B Y :=
  (split h b.1).elim fun S => (lift_split H h S (hu.2 _ _ alg) Y).trans (lift_iff H h' (fun _ => h _) S.isSplitting.1 (comp hu (lHom S)) (b.2 S) alg Y).symm
end Tr
open Tr

theorem operations (AA : AlmostAll) (H : Rest.Hom.Result) (X : Rest.Ex.Result) : Operations := fun k _ s E _ h A n => by
  refine ⟨fun m r Y alg y => ?_, fun n' u p => ?_⟩
  · obtain ⟨a, has⟩ := exists_has h AA y.1
    have hy := (has alg Y).1 y
    have du : IsAlgebraicLGroupRep (dual r) := comp_algebraic alg fun i j => SatoTateMaximalCompact.ZariskiClosure.inv _ (SatoTateMaximalCompact.ZariskiClosure.entry_mem j i)
    refine ⟨du, (has du _).2 (hy.inv.mono fun v e => (congrArg _ (charpoly_transpose _)).trans e), fun l t a => ⟨comp_algebraic alg a, lift_comp H h alg y a⟩, fun m' r' Y' alg' y' => ?_⟩
    have hy' := (has alg' Y').1 y'
    refine ⟨System.exists_isTensor r r', exists_sum alg alg', fun t e => ?_, fun l t a e => (has a _).2 ((hy.and hy').mono fun v c => ?_)⟩
    · refine ⟨tensor_algebraic alg alg' e, fun Z => (has (tensor_algebraic alg alg' e) Z).trans
        (.trans (eventually_congr ((hy.and hy').mono fun v c => ?_)) (((exactOperations.2.2.2.1 k Y).1 Y').2 Z).1.symm)⟩
      rw [e, charpoly_reindex, System.roots_kronecker, c.1, c.2]
      exact eq_comm
    · rw [e, Polynomial.roots_mul ((charpoly_monic _).mul (charpoly_monic _)).ne_zero, c.1, c.2]
      exact (Multiset.add_bind ..).symm
  choose U hU val tr using fun i => (X.2.2.2.2.1 k s E h n i).1 _ (u i) (p i).2
  obtain ⟨w, hw, e, tr'⟩ := X.2.2.2.2.2.2.1 k s E h n s E n' U fun i => ⟨h i, hU i⟩
  obtain rfl : w = entrywise k E u := MonoidHom.ext fun a => SemidirectProduct.ext (funext₂ fun i t => by
    obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective t
    exact (congrFun (e a i) _).trans (Units.ext (val i a t))) (hw.1 a)
  obtain ⟨S⟩ := split h fun i => (p i).1
  have q (j) := And.intro (h (S.p j)) (S.isSplitting.1 j)
  exact ⟨hw, fun A' => (transfer_split H h h hw S A').trans ((tr' _ _ _ _ _ A q (lHom S) (transfer h S) A').trans
    (forall_congr' fun i => (tr i _ _ _ _ _ A q (lHom S) (transfer h S)).2 _))⟩

theorem induction (H : Rest.Hom.Result) : Induction := fun k _ s E _ h A n m ι i X rk st => by
  obtain ⟨S⟩ := split h rk
  have alg := (((representations k s E h n i).2.2 m ι).1 st).2.1
  have e := (lift_split H h S alg X).trans ((H.2.2.2.2.2.2.1 k s E h n _ _ (fun _ => h _) S.f S.x S.β A S.isSplitting.1 (lHom S) (transfer h S) i).1 m ι X st)
  exact ⟨e, fun x l r Z a => lift_comp H h alg (e.2 x) a Z⟩

theorem blocks (H : Rest.Hom.Result) (X : Rest.Ex.Result) : Blocks := by
  refine ⟨fun k _ s E _ h t p n' n β A b rk => ?_, fun k _ s N m n β A r Y ⟨e, st⟩ rk alg => ?_⟩
  · have hβ : IsLHomomorphism β := ⟨b.right, fun _ _ => b.algebraic⟩
    suffices a : IsTransferAlongLHomomorphism A β (∑ j, Pi.single (p j) (A j)) from ⟨hβ, a, fun m r Y alg => lift_transfer H (fun _ => h _) h hβ a alg Y⟩
    refine ⟨rk, fun S l i u => ?_⟩
    have a (j) := transfer (fun _ => h _) S l j u
    simp only [MonoidHom.comp_apply, b.trace_block]
    refine ⟨fun v g m => ?_, fun w z m => ?_, fun w z => ?_⟩
    · rw [sum_single A (fun _ B => characterAt B _ _ _) (fun _ => characterAt_zero ..) fun _ _ _ => characterAt_add ..]
      exact Finset.sum_congr rfl fun j q => (a j).1 v g ((Finset.mem_filter.1 q).2 ▸ m)
    · rw [sum_single A (fun i B => characterOnNontrivialCoset B (along (l.e w.1) u (E i)) z) (fun _ => trR_zero ..) fun _ _ _ => trR_add ..]
      exact Finset.sum_congr rfl fun j q => (a j).2.1 w z ((Finset.mem_filter.1 q).2 ▸ m)
    · rw [sum_single A (fun i B => characterOnComplexUnits B (along (l.e w) u (E i)) z) (fun _ => trC_zero ..) fun _ _ _ => trC_add ..]
      exact Finset.sum_congr rfl fun j _ => (a j).2.2 w z
  have h (_ : Fin s) : k ≤ k := le_rfl
  obtain ⟨u, hu, val, tr⟩ := (X.2.2.2.2.2.1 k k le_rfl s n).2.1 N e
  have g : IsGraph β u := ⟨hu.1, fun a => Units.ext ((val a 1).trans (st a).symm)⟩
  have a := (((H.2.2.2.2.2.1 k s _ h N).1 n).2.2 β u g).1 hu
  refine (lift_comp H h a ⟨rk, fun S => ?_⟩ alg Y).symm
  exact (((H.2.2.2.2.2.1 k _ _ (fun _ => le_rfl) N).2 S.f S.x _ _ S.isSplitting.1 (S.isBlockEmbedding.algebraic a)).1 (u.comp S.β) ⟨(comp hu (lHom S)).1, fun _ => g.2 _⟩).1
    (((tr _ _ _ _ _ A (fun j => ⟨le_rfl, S.isSplitting.1 j⟩) (lHom S) (transfer h S)).2 _).2 rfl)

theorem adicTransfers (H : Rest.Hom.Result) : AdicTransfers := fun k _ s E _ h ℓ _ c j σ s' E' _ h' A n n' ρ u j' att hu => by
  obtain ⟨⟨S⟩, p⟩ := (BlockLifts.result.2.2.2.1 k s E h ℓ c j σ A n).1 ρ att
  obtain ⟨ρ₁, att₁⟩ := p S
  obtain ⟨ρ₀, e, q⟩ := (BlockLifts.result.2.2.2.1 k s E h ℓ c j σ A n).2 S ρ₁ att₁
  obtain ⟨a, one, q⟩ := (q ρ).1 att
  obtain ⟨τ, e', p, -⟩ := H.2.1.2.2.1 k _ _ (fun _ => h _) ℓ c _ σ S.f S.x ρ₁ S.isSplitting.1 att₁ s' E' n' _ j' h' (comp hu (lHom S))
  let F := (BlockLifts.fromComplex σ).comp (u.comp (toComplex σ.toRingHom))
  let ρ' : Admissible (PadicAlgCl ℓ) k E' n' := ⟨F.comp ρ.1, fun g => (hu.1 _).trans (ρ.2 g)⟩
  have o : (F a).right = 1 := (hu.1 _).trans one
  have cj (g) : ρ'.1 g = F a * τ.1 g * (F a)⁻¹ := by
    rw [← BlockLifts.from_to σ (τ.1 g), e', MonoidHom.comp_apply u, ← e]
    exact (congrArg F (q g)).trans (by rw [map_mul, map_mul, map_inv]; rfl)
  have B := (lGroups.2.2.2.2.2.2.2.2.1 k s' E' h' ℓ c j' σ n').2
  refine ⟨ρ', fun g => BlockLifts.to_from σ _, fun B' => .trans ⟨fun b => (((B ρ').2 B' b).2.2.1 τ).2 ⟨(F a)⁻¹, ?_, fun g => ?_⟩, fun b => (((B τ).2 B' b).2.2.1 ρ').2 ⟨F a, o, cj⟩⟩
    ((p B').trans (transfer_split H h h' hu S B').symm)⟩
  · rw [SemidirectProduct.inv_right, o]
    exact Subtype.ext inv_one
  · rw [cj]
    group

theorem conjugation (H : Rest.Hom.Result) : Conjugation := fun k _ s E _ h ℓ _ c j σ A n S ρ att l w => by
  obtain ⟨ρ', att'⟩ := ((BlockLifts.result.2.2.2.1 k s E h ℓ c j σ A n).1 ρ att).2 S
  obtain ⟨ρ₀, e, q⟩ := (BlockLifts.result.2.2.2.1 k s E h ℓ c j σ A n).2 S ρ' att'
  obtain ⟨a, one, q⟩ := (q ρ).1 att
  obtain ⟨b, one', p⟩ := H.2.1.2.2.2.1 k _ _ (fun _ => h _) ℓ c _ σ S.f S.x ρ' S.isSplitting.1 att' l w
  refine ⟨toComplex σ.toRingHom a * S.β b, ?_, ?_⟩
  · rw [SemidirectProduct.mul_right, S.isBlockEmbedding.right, one', mul_one]
    exact one
  · rw [q, map_mul, map_mul, map_inv, e, p, map_mul S.β, map_mul S.β, map_inv]
    group

end SectionsAndComplements.Close.LawsOfLifts
