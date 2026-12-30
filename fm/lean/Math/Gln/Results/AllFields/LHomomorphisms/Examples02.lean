import Gln.Results.AllFields.LHomomorphisms.ChartLemmas

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix

noncomputable section
namespace SectionsAndComplements.Close.Gq
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model FunctorialLifts
open CharactersWithLocalConditions (Fld Qb Gal)
open AutomorphicRepresentation (Fam)
open AutomorphicTensorProduct (Isob)

namespace ExA

theorem model {k : Fld} [NumberField k] {s s' : ℕ} {K : Fin s → Fld} {K' : Fin s' → Fld} [∀ i, NumberField (K i)] [∀ j, NumberField (K' j)] (h : ∀ i, k ≤ K i) {p : Fin s' → Fin s}
    (le : ∀ j, K (p j) ≤ K' j) {n : Fin s → ℕ} {n' : Fin s' → ℕ} {r : ∀ j, GL (Fin (n (p j))) ℂ →* GL (Fin (n' j)) ℂ} (alg : ∀ j, FunctorialOperations.IsAlgebraic (r j)) {A : ∀ i, Isob (K i)} (rk : ∀ i, AutomorphicTensorProduct.rank (A i) = n i) :
    ∃ u : FunctorialOperations.ComplexLGroup k K n →* FunctorialOperations.ComplexLGroup k K' n', LGroupGaloisRepresentations.IsLHomomorphism u ∧ (∀ a j (g : Gal k), (u a).left j g = r j (a.left (p j) g)) ∧
      ∀ A' B : ∀ j, Isob (K' j), (∀ j, Transfer.IsBaseChange (le j) (A (p j)) (A' j)) → (LawsOfLifts.IsTransferAlongLHomomorphism A u B ↔ ∀ j, FunctorialOperations.IsLift (r j) (A' j) (B j)) := by
  have X := Rest.Ex.result
  have h' (j) := (h _).trans (le j)
  choose U hU val tr using fun j => (X.2.2.1 k s K h n (p j)).2 (K' j) (le j)
  obtain ⟨w, hw, e, tr'⟩ := X.2.2.2.2.2.2.1 k s K h n s' K' _ U fun j => ⟨h' j, hU j⟩
  obtain ⟨⟨C, c, -⟩, T⟩ := LawsOfLifts.result.1.1.2.1 k s K h s' K' h' A n _ w rk hw
  have O {C} (c : LawsOfLifts.IsTransferAlongLHomomorphism A w C) := (LawsOfLifts.result.1.1.2.2.1 k s' K' h' C _).2 n' r fun j => ⟨((T C).2 c).1 j, alg j⟩
  refine ⟨(LawsOfLifts.entrywise k K' r).comp w, LawsOfLifts.Tr.comp (O c).1 hw, fun a j g => congrArg (r j) ((congrFun (e a j) _).trans (Units.ext (val j a g))), fun A' B b => ?_⟩
  have c : LawsOfLifts.IsTransferAlongLHomomorphism A w A' := ⟨rk, fun S =>
    have q (j) := And.intro (h (S.p j)) (S.isSplitting.1 j)
    (tr' _ _ _ _ _ A q (LawsOfLifts.Tr.lHom S) (LawsOfLifts.Tr.transfer h S) A').2 fun j => ((tr j _ _ _ _ _ A q (LawsOfLifts.Tr.lHom S) (LawsOfLifts.Tr.transfer h S)).2 _).2 (b j)⟩
  exact (((T A').2 c).2.2.2 s' K' h' n' _ B (O c).1).trans ((O c).2 B)

theorem exists_le_of_compatible_embeddings {A B M : Type} [Field A] [Field B] [Field M] {a b : Fld} {σ : a ≃+* A} {τ : b ≃+* B} {J : Qb ≃+* M} (κ : A → B) (t : B → M)
    (h : ∀ y : a, t (κ (σ y)) = J y) (h' : ∀ y : b, t (τ y) = J y) : ∃ le : a ≤ b, ∀ y, τ (AutomorphicRepresentationsGL.incl le y) = κ (σ y) :=
  have up (y : a) : ((τ.symm (κ (σ y)) : b) : Qb) = y := J.injective (by rw [← h', τ.apply_symm_apply, h])
  ⟨fun y m => (congrArg (· ∈ b) (up ⟨y, m⟩)).mp (Subtype.prop _), fun y => τ.eq_symm_apply.1 (Subtype.ext (up y).symm)⟩

variable {F : Type} [Field F] {s s' : ℕ} {E : Fin s → Type} {E' : Fin s' → Type} [∀ i, Field (E i)] [∀ i, Algebra F (E i)] [∀ j, Field (E' j)] [∀ j, Algebra F (E' j)] {n : Fin s → ℕ} {n' : Fin s' → ℕ}

section
variable {k : Fld} {σ : k ≃+* F} {J : Qb ≃+* AlgebraicClosure F} {M : Fin s → Fld} {τ : ∀ i, M i ≃+* E i} {Φ : FunctorialOperations.ComplexLGroup k M n ≃* LGroup ℂ F E n} (c : IsChart σ J τ Φ)
include c

theorem right_eq (a) : (Φ a).right = galOf c.lies a.right := AlgEquiv.ext (J.surjective.forall.2 fun z => (c.right a z).trans (galOf_apply c.lies _ z).symm)

theorem exists_gal {i} (t : Emb F (E i)) : ∃ g : Gal k, ∀ y : M i, t (τ i y) = J (g.1 y) := by
  obtain ⟨t, rfl⟩ := (embOf c.lies (c.comm i)).surjective t
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective t
  exact ⟨g, embOf_apply _ _ g⟩

theorem shapiro_iff {K : Type} [Field K] [Algebra F K] [∀ i, Algebra K (E i)] [∀ i, IsScalarTower F K (E i)] {j : AlgebraicClosure K ≃ₐ[F] AlgebraicClosure F} {m : ℕ} (r : LGroup ℂ K E n →* GL (Fin m) ℂ)
    {k' : Fld} {σ' : k' ≃+* K} {J' Φ' Φ₁} (c' : IsChart σ' J' τ Φ') (c₁ : IsChart σ J (fun _ => σ') Φ₁) (e : ∀ z, j (J' z) = J z) {u : _ →* LRes F K m} {u₀ : _ →* Rest.Ex.RestrictionOfScalarsLGroup k k' m}
    (h : ∀ a, u (Φ a) = Φ₁ (u₀ a)) : IsShapiro j r u ↔ LawsOfLifts.IsShapiro (r.comp Φ'.toMonoidHom) u₀ := by
  refine and_congr (Φ.surjective.forall.trans (forall_congr' fun a => ?_)) (Φ.surjective.forall.trans (forall_congr' fun a => Φ'.surjective.forall.trans (forall_congr' fun b =>
    imp_congr (J'.surjective.forall.trans (.trans (forall_congr' fun z => ?_) AlgEquiv.ext_iff.symm)) (imp_congr ⟨fun p i g g' q => ?_, fun p i t => ?_⟩ ?_))))
  · rw [h, right_eq c, right_eq c₁]
    exact (galOf c.lies).injective.eq_iff
  · rw [c'.right, e, e, c.right, J.injective.eq_iff]
  · have x := embOf_apply c'.lies (c'.comm i) g'
    exact (c.left a i g _ fun y => (congrArg j (x y)).trans (q ▸ e _)).symm.trans ((p i _).symm.trans (c'.left b i g' _ x))
  · obtain ⟨g, x⟩ := exists_gal c' t
    exact (c'.left b i g t x).trans ((p i ⟨g.1, CharactersWithLocalConditions.Gal_anti (c₁.le 0) g.2⟩ g rfl).symm.trans (c.left a i _ _ fun y => (congrArg j (x y)).trans (e _)).symm)
  · rw [h, c₁.left _ 0 1 _ fun y => (congrArg j (c'.lies y)).symm.trans (e _)]
    rfl
end

variable [NumberField F] [∀ i, NumberField (E i)] [∀ j, NumberField (E' j)] {ψ : ∀ i, Fam (E i) (n i)}

theorem product (u : ∀ j, LGroup ℂ F E n →* LRes F (E' j) (n' j)) (h : ∀ j, IsLHom (u j)) :
    ∃ w : _ →* LGroup ℂ F E' n', IsLHom w ∧ (∀ a j, (w a).left j = (u j a).left 0) ∧ ∀ φ, IsTransfer w ψ φ ↔ ∀ j, IsTransfer (u j) ψ fun _ => φ j := by
  have o (j a) := (h j).1 a
  refine ⟨⟨⟨fun a => ⟨fun j => (u j a).left 0, a.right⟩, SemidirectProduct.ext (funext fun j => congrArg (·.left 0) (map_one (u j))) rfl⟩, fun a b => SemidirectProduct.ext (funext₂ fun j t => ?_) rfl⟩,
    ⟨fun _ => rfl, continuous_pi fun j => (continuous_apply 0).comp (h j).2.1, fun j => (h j).2.2 0⟩, fun _ _ => rfl, fun φ =>
    ⟨fun p j => ⟨fun v ι l N a b => ?_, fun θ l b => ⟨fun w y => o j (l w) ▸ b.galois w y, Fin.forall_fin_one.2 ((p.2 θ l b).entry j)⟩⟩,
      fun p => ⟨fun v ι l N a b => ?_, fun θ l b => ⟨b.galois, fun j => ((p j).2 θ l b).entry 0⟩⟩⟩⟩
  · show (u j (a * b)).left 0 t = (u j a).left 0 t * (u j b).left 0 (act a.right⁻¹ t)
    rw [map_mul, ← o j a]
    rfl
  · obtain ⟨N', f, x⟩ := p.1 v ι l N a b
    refine ⟨fun _ => N' j, ⟨fun w z => o j (l w) ▸ b.galois w z, fun w => Fin.forall_fin_one.2 fun t => ?_, Fin.forall_fin_one.2 (f.entry j)⟩, fun c g y => Fin.forall_fin_one.2 (x c g y j)⟩
    rw [MonoidHom.comp_apply, o]
    exact f.monodromy w j t
  · choose N' f x using fun j => (p j).1 v ι l N a b
    refine ⟨fun j => N' j 0, ⟨b.galois, fun w j t => ?_, fun j => (f j).entry 0⟩, fun c g y j => x j c g y 0⟩
    have := (f j).monodromy w 0 t
    rwa [MonoidHom.comp_apply, o] at this

variable {x ε rec} (L : LocalCorrespondence.IsLocalLanglandsData x ε rec) (ch : A_charts) (iso : ∀ i, Isobaric rec (ψ i) .univ)
include L ch iso

theorem lifts (p : Fin s' → Fin s) (κ : ∀ j, E (p j) →ₐ[F] E' j) (r : ∀ j, _ →* GL (Fin (n' j)) ℂ) (alg : ∀ j, FunctorialOperations.IsAlgebraic (r j)) : IsLHom (along (n := n) p κ r) ∧
    ∀ (ψ' : ∀ j, Fam (E' j) (n (p j))) φ, (∀ j, IsResAlong (κ j).toRingHom (ψ (p j)) (ψ' j)) → (IsTransfer (along p κ r) ψ φ ↔ ∀ j, IsLift (r j) (ψ' j) (φ j)) := by
  obtain ⟨k, _, ⟨σ⟩⟩ := LiftsAlongModels.exists_model F
  obtain ⟨J, lies⟩ := exists_lies σ
  have t (i) : Emb F (E i) := (nonempty_algHom F (E i) _).some
  have t' (j) : Emb F (E' j) := (nonempty_algHom F (E' j) _).some
  choose γ e using fun j => exists_act ((t' j).comp (κ j)) (t (p j))
  obtain ⟨K, _, τ, Φ, c, f⟩ := exists_isChart n lies t
  obtain ⟨K', _, τ', Φ', c', f'⟩ := exists_isChart n' lies fun j => act (γ j) (t' j)
  choose le comm using fun j => exists_le_of_compatible_embeddings (κ j) _ (fun y => (AlgHom.congr_fun (e j) _).trans (f (p j) y)) (f' j)
  choose A a _ using fun i => LiftsAlongModels.has_of L (τ i) (iso i)
  obtain ⟨u, hu, val, tr⟩ := model c.le le alg fun i => LiftsAlongModels.has_rank L (a i)
  obtain ⟨q, q'⟩ := (((ch x ε rec L F s E n k σ).2 J).2 K τ Φ ψ A c a).2.2 s' E' n' K' τ' Φ' (along p κ r) u c' fun b => SemidirectProduct.ext (funext₂ fun j z => by
    obtain ⟨g, y⟩ := exists_gal c' z
    rw [c'.left _ j g z y, val]
    exact congrArg (r j) (c.left b _ g _ fun w => (congrArg z (comm j w)).symm.trans (y _))) (by rw [right_eq c', hu.1]; exact right_eq c b)
  refine ⟨q.2 hu, fun ψ' φ b => (q' φ (q.2 hu)).trans ?_⟩
  choose A' a' bc using fun j => letI := (κ j).toRingHom.toAlgebra; (LiftsAlongModels.res_iff L (comm j) (a (p j)) (ψ' j)).1 (b j)
  refine .trans ?_ (forall_congr' fun j => ((FunctorialLifts.result x ε rec L (E' j)).2.2.2.2.2.1 _ _ _ _ _ (a' j)).lift _ _ (φ j) (alg j)).symm
  exact (exists_congr fun B => (and_congr_right' (tr A' B bc)).trans forall_and.symm).trans
    (Classical.skolem (p := fun j Y => Has (τ' j) (φ j) Y ∧ FunctorialOperations.IsLift (r j) (A' j) Y)).symm

theorem stages (ta : A_transfersA) (K : Type) [Field K] [NumberField K] [Algebra F K] [∀ i, Algebra K (E i)] [∀ i, IsScalarTower F K (E i)] (j : AlgebraicClosure K ≃ₐ[F] AlgebraicClosure F) (m)
    (r : LGroup ℂ K E n →* GL (Fin m) ℂ) (hol : IsHolomorphic r) : (∃ u, IsShapiro j r u) ∧ ∀ u, IsShapiro j r u → IsLHom u ∧ ∀ χ, (IsTransfer u ψ (fun _ => χ) ↔ IsFunctorialLift r ψ χ) ∧
      ∀ l (c : _ →* GL (Fin l) ℂ) Z, IsFunctorialLift r ψ χ → IsInducedStandard c 0 → (IsFunctorialLift (c.comp u) ψ Z ↔ χ.Ind Z) := by
  obtain ⟨k', _, ⟨σ'⟩⟩ := LiftsAlongModels.exists_model K
  obtain ⟨J', lies'⟩ := exists_lies σ'
  obtain ⟨M, _, τ, Φ', c', -⟩ := exists_isChart n lies' fun i => (nonempty_algHom K (E i) _).some
  let J := J'.trans j.toRingEquiv
  obtain ⟨k, _, σ, f⟩ := FunctorialLifts.exists_model (J.symm.toRingHom.comp (algebraMap F _))
  have lies (a : k) : J a = algebraMap F _ (σ a) := (J.symm_apply_eq.1 (f a)).symm
  obtain ⟨le, comm⟩ := exists_le_of_compatible_embeddings (J := J) (algebraMap F K) (fun y => j (algebraMap K _ y)) (fun y => (j.commutes _).trans (lies y).symm) fun y => (congrArg j (lies' y)).symm
  obtain ⟨Φ, c⟩ : ∃ Φ, IsChart (n := n) σ J τ Φ := ⟨_, isChart (chartOf n lies (le := fun i => le.trans (c'.le i)) fun i a =>
    (c'.comm i (AutomorphicRepresentationsGL.incl le a)).trans (by rw [comm, ← IsScalarTower.algebraMap_apply]))⟩
  obtain ⟨Φ₁, c₁⟩ : ∃ Φ, IsChart (n := fun _ : Fin 1 => m) σ J (fun _ => σ') Φ := ⟨_, isChart (chartOf _ lies (τ := fun _ => σ') fun _ => comm)⟩
  choose A a _ using fun i => LiftsAlongModels.has_of L (τ i) (iso i)
  have q := (((ch x ε rec L K s E n k' σ').2 J').2 M τ Φ' ψ A c' a).1 m r
  obtain ⟨⟨w, sw⟩, st⟩ := LawsOfLifts.result.1.1.2.2.2.2.1 k' s M c'.le k le n m _ (q.1.1 ((((FunctorialLifts.result x ε rec L K).2.2.2.2.2.2 s E n).1.algebraic m r).1.2 hol))
  refine ⟨⟨Φ₁.toMonoidHom.comp (w.comp Φ.symm.toMonoidHom), (shapiro_iff c r c' c₁ (fun _ => rfl) fun b => congrArg (fun z => Φ₁ (w z)) (Φ.symm_apply_apply b)).2 sw⟩, fun u su => ?_⟩
  have e (b) : u (Φ b) = Φ₁ (Φ₁.symm.toMonoidHom.comp (u.comp Φ.toMonoidHom) b) := (Φ₁.apply_symm_apply _).symm
  obtain ⟨hu, tr⟩ := st _ ((shapiro_iff c r c' c₁ (fun _ => rfl) e).1 su)
  obtain ⟨p, p'⟩ := (((ch x ε rec L F s E n k σ).2 J).2 M τ Φ ψ A c a).2.2 1 _ _ _ _ Φ₁ u _ c₁ e
  have key (χ) : IsTransfer u ψ (fun _ => χ) ↔ IsFunctorialLift r ψ χ := (p' _ (p.2 hu)).trans (.trans ⟨fun ⟨B, b, t⟩ => ⟨B 0, b 0, (tr A _).1.1 ((funext fun i => congrArg B (Subsingleton.elim i 0)) ▸ t)⟩,
    fun ⟨Y, y, t⟩ => ⟨fun _ => Y, fun _ => y, (tr A Y).1.2 t⟩⟩ (q.2.2 χ hol).symm)
  refine ⟨p.2 hu, fun χ => ⟨key χ, fun l t Z y i => ?_⟩⟩
  have T := ta x ε rec L F s E n ψ iso 1 _ _ u (p.2 hu)
  have G := (FunctorialLifts.result x ε rec L F).2.2.2.2.2.2 1 (fun _ => K) fun _ => m
  have o := (G.1.algebraic l t).1.1 ((G.1.induced 0).2 l t i).2
  exact ((T.comp _ ((key χ).2 y)).1 l t Z o).trans ((((G.2.1 _ ((T.weak _).1 ((key χ).2 y)).1).2 l t o).2 Z).2.1 0 i)
end ExA

theorem a_examplesA (_ : A_criterion) (ch : A_charts) (ta : A_transfersA) : A_examplesA := fun _ _ _ L _ _ _ _ _ _ _ _ _ _ iso =>
  ⟨fun _ _ _ _ _ _ => ExA.lifts L ch iso, fun _ _ _ _ _ _ => ExA.product, ExA.stages L ch iso ta⟩

end SectionsAndComplements.Close.Gq
