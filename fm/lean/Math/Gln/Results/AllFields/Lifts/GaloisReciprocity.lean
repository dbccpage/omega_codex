import Gln.Results.AllFields.Lifts.Reduction
import Gln.Results.AllFields.Lifts.GaloisInducedRepresentations
import Gln.Results.Clauses.NumberFields.ReciprocityModels.Main
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.GaloisRepresentations
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.HodgeTateWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.FunctorialLifts
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model
open MainClauses.ArithmeticGeometry.Field (HasWeights)
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicRepresentation (Fam)
open AutomorphicTensorProduct (Isob)
namespace InducedRepresentationBlocks

section
variable {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] {σ : k ≃+* F} {θ : Γ k ≃* Γ F} (t : IsTransport σ θ) (i : Qb ≃ₐ[k] AlgebraicClosure k)
  {ℓ n : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ} {ρ : AdicRepresentation F ℓ n} {ψ : Fam F n} {A : Isob k}

variable (σ) in
theorem choices : ∃ θ, IsTransport σ θ ∧ Nonempty (Qb ≃ₐ[k] AlgebraicClosure k) :=
  (exists_transport σ).imp fun _ t => ⟨t, closure_equiv k Qb ⟨inferInstance, .tower_top (K := ℚ) k⟩⟩

theorem isobaric_iff {rec : LocalCorrespondence.Rec} (p : Forms rec σ) (a : Has σ ψ A) (x : ℝ) : Isobaric rec ψ {x} ↔ ∀ π ∈ A, (π.f.twAbs (-x : ℝ)).Unitary :=
  ((p.isobaric n ψ).1 {x}).2.trans ⟨fun ⟨B, b, e⟩ π m => (e π ((p.unique n ψ A a).2.2.1 B b ▸ m)).elim fun _ y => Set.mem_singleton_iff.1 y.1 ▸ y.2,
    fun e => ⟨A, a, fun π m => ⟨x, rfl, e π m⟩⟩⟩

include t
theorem chart : MainClauses.ArithmeticGeometry.Field.IsChart σ (i.autCongr.trans θ) :=
  let ⟨J, h, e⟩ := t
  ⟨i.toRingEquiv.trans J, fun a => (congrArg J (i.commutes a)).trans (h a), fun g z => (e _ _).trans (congrArg (fun y => J (i (g y))) (i.symm_apply_apply z))⟩

theorem tate (j : ℤ) (g) : tateCharacter F ℓ j (θ g) = tateCharacter k ℓ j g :=
  congrArg (fun u : ℤ_[ℓ]ˣ => algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) u ^ (-j)) (MainClauses.ArithmeticGeometry.Field.Galois.Along.cyclotomic (σ := σ) t g)

theorem exists_embedding_hasWeights_iff (e : AlgebraicClosure F →+* PadicAlgCl ℓ) : ∃ e' : Qb →+* PadicAlgCl ℓ, e'.comp (algebraMap k Qb) = e.comp ((algebraMap F _).comp σ.toRingHom) ∧
    ∀ {n} (ρ : AdicRepresentation F ℓ n) h, HasWeights ρ e h ↔ FunctorialOperations.Weights i (ρ.comp θ.toMonoidHom) e' h :=
  let ⟨J, h, c⟩ := chart t i
  ⟨e.comp J.toRingHom, RingHom.ext fun a => congrArg e (h a), fun _ => MainClauses.ArithmeticGeometry.Field.Galois.hasWeights_comp c e⟩

variable {i} in
theorem weights_iff (c : FunctorialOperations.Corresponds i ι (ρ.comp θ.toMonoidHom) A) (e h) : HasWeights ρ e h ↔
    h.map (Int.cast : ℤ → ℂ) = (BaseChangeAndInduction.pE A (ι.toRingHom.comp (e.comp ((algebraMap F _).comp σ.toRingHom)))).map fun a => -(a.2 + (a.1 : ℂ) / 2) := by
  obtain ⟨e', a, b⟩ := exists_embedding_hasWeights_iff t i e
  rw [b, ← a]
  exact FunctorialOperations.st_weights k i ℓ n ι _ A c e' h

variable {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec} (m : Models ε rec F) (p : Forms rec σ)
include m p
theorem down : Corresponds rec ι ρ ψ ↔ ∃ A, Has σ ψ A ∧ FunctorialOperations.Corresponds i ι (ρ.comp θ.toMonoidHom) A :=
  ⟨fun c => ((p.isobaric n ψ).2.1.1 c.2.2.1).imp fun A a => ⟨a, ((m k σ n ψ A a).galois ℓ ι ρ θ i t).1 c⟩, fun ⟨A, a, c⟩ => ((m k σ n ψ A a).galois ℓ ι ρ θ i t).2 c⟩

variable {i}
theorem iff_has (c : FunctorialOperations.Corresponds i ι (ρ.comp θ.toMonoidHom) A) : Corresponds rec ι ρ ψ ↔ Has σ ψ A :=
  (down t i m p).trans ⟨fun ⟨_, b, c'⟩ => form_unique c' c ▸ b, fun a => ⟨A, a, c⟩⟩

theorem via {P : Isob k → Prop} {Q : Prop} (key : ∀ A, FunctorialOperations.Corresponds i ι (ρ.comp θ.toMonoidHom) A ↔ P A) (iso : Q → Isobaric rec ψ .univ) (e : ∀ A, Has σ ψ A → (Q ↔ P A)) :
    Corresponds rec ι ρ ψ ↔ Q :=
  (down t i m p).trans ⟨fun ⟨A, a, c⟩ => (e A a).2 ((key A).1 c), fun q => ((p.isobaric n ψ).2.1.1 (iso q)).imp fun A a => ⟨a, (key A).2 ((e A a).1 q)⟩⟩

variable (i) in
include i in
theorem pure_iff (c : Corresponds rec ι ρ ψ) (w : ℤ) : MainClauses.ArithmeticGeometry.Field.IsPure ι ρ w ↔ Isobaric rec ψ {-(w : ℝ) / 2} :=
  let ⟨_, a, x⟩ := (down t i m p).1 c
  ((((MainClauses.ArithmeticGeometry.Field.st_galois F k σ).2.2.2.2 _ (chart t i)).2.2 ℓ n ρ).2.1 ι w).trans ((pure_model x w).trans (isobaric_iff p a _).symm)
end

section
variable {F K : Type} [Field F] [Field K] [Algebra F K] {res : Γ K →* Γ F}

theorem injective (r : IsRestriction res) : Function.Injective res := fun a b e =>
  let ⟨j, r⟩ := r
  AlgEquiv.ext fun z => j.injective ((r a z).symm.trans ((congrArg (· (j z)) e).trans (r b z)))

theorem isRestriction {f k : Fld} {h : f ≤ k} {s : f ≃+* F} {σ : k ≃+* K} (c : ∀ a : f, σ (AutomorphicRepresentationsGL.incl h a) = algebraMap F K (s a)) {η θ} (t' : IsTransport s η) (t : IsTransport σ θ)
    (r : IsRestriction res) : MainClauses.ArithmeticGeometry.IsRestriction h (η.symm.toMonoidHom.comp (res.comp θ.toMonoidHom)) := by
  obtain ⟨J', a', b'⟩ := t'
  obtain ⟨J, a, b⟩ := t
  obtain ⟨j, r⟩ := r
  refine ⟨J'.trans (j.symm.toRingEquiv.trans J.symm), fun x => ?_, fun g x => ?_⟩
  · show J.symm (j.symm (J' _)) = algebraMap k _ (AutomorphicRepresentationsGL.incl h x)
    rw [RingEquiv.symm_apply_eq, a, a', j.symm.commutes, c, IsScalarTower.algebraMap_apply F K]
  · show J.symm (j.symm (J' (η.symm (res (θ g)) x))) = g (J.symm (j.symm (J' x)))
    rw [RingEquiv.symm_apply_eq, ← b, ← b', η.apply_symm_apply, J.apply_symm_apply, AlgEquiv.symm_apply_eq, ← r, j.apply_symm_apply]

variable (F K) in
theorem exists_restriction [NumberField F] [NumberField K] : ∃ res : Γ K →* Γ F, IsRestriction res :=
  let ⟨j⟩ := closure_equiv F (AlgebraicClosure K) ⟨inferInstance, .trans F K _⟩
  ⟨.mk' (fun g => j.autCongr (g.restrictScalars F)) fun a b => map_mul j.autCongr (a.restrictScalars F) (b.restrictScalars F),
    j, fun g z => congrArg (fun y => j (g y)) (j.symm_apply_apply z)⟩
end

end InducedRepresentationBlocks
open InducedRepresentationBlocks

theorem a_galois : A_models → A_operations → A_lifts → A_galois := fun M O Li a ε rec L F _ _ ℓ n _ ι => by
  refine ⟨modelsAdic.2 a ε rec L F ℓ n ι, fun ρ ψ c => ?_⟩
  obtain ⟨⟨mods, ext⟩, D⟩ := models.2.2.2
  obtain ⟨D, W⟩ := D a ε rec L
  replace M := M a ε rec L
  obtain ⟨-, -, -, -, bc, ai, ten, con, twistAux₂, rst, ind⟩ := exactOperations.2
  obtain ⟨k, _, ⟨σ⟩⟩ := mods.1 F
  obtain ⟨θ, t, ⟨i⟩⟩ := choices σ
  obtain ⟨p, -, d⟩ := D k F σ
  obtain ⟨A, h, x⟩ := (down t i (M F) p).1 c
  refine ⟨fun e => ?_, pure_iff t i (M F) p c, fun n' ρ' ψ' c' => ⟨System.exists_isTensor ρ ρ', fun τ q => ?_⟩, ?_, fun j => ?_,
    fun K _ _ _ => ⟨exists_restriction F K, fun res r => ?_⟩, fun K _ _ _ res r => ?_, fun m r alg => ?_⟩
  · obtain ⟨e', -, w⟩ := exists_embedding_hasWeights_iff t i e
    exact (existsUnique_congr (w ρ)).2 (x.exact.choose_spec.weights e').1
  · obtain ⟨B, h', x'⟩ := (down t i (M F) p).1 c'
    obtain ⟨key, -, wt⟩ := (ten k i ℓ n ι _ A x n' _ B x').2 (τ.comp θ.toMonoidHom) fun g => q (θ g)
    refine ⟨fun χ => via t (M F) p key (fun z => ((((O a ε rec L F).product n n' ψ ψ' c.2.2.1 c'.2.2.1).2 χ).1.1 z).1) fun Y y =>
      ((d n ψ A h).1.tensor n' ψ' B χ Y h' y).trans ⟨fun z => ⟨z.1, z.2.1, z.2.2⟩, fun z => ⟨z.1, z.2, z.3⟩⟩, fun e b b' u u' => ?_⟩
    obtain ⟨e', -, w⟩ := exists_embedding_hasWeights_iff t i e
    exact (w _ _).2 (wt e' b b' ((w _ _).1 u) ((w _ _).1 u'))
  · obtain ⟨y, -, wt⟩ := con k i ℓ n ι _ A x
    refine ⟨fun χ => (iff_has t (ρ := dual ρ) (M F) p y).trans ((d n ψ A h).1.dual χ).symm, fun e b u => ?_⟩
    obtain ⟨e', -, w⟩ := exists_embedding_hasWeights_iff t i e
    exact (w (dual ρ) _).2 (wt e' b ((w _ _).1 u))
  · obtain ⟨τ', v, y⟩ := (twistAux₂ k i ℓ n ι _ A x).2 j
    obtain ⟨τ₀, rfl⟩ : ∃ τ : AdicRepresentation F ℓ n, τ.comp θ.toMonoidHom = τ' := ⟨_, comp_symm (θ := θ.symm)⟩
    have q₀ : MainClauses.ArithmeticGeometry.Field.IsTwist ρ j τ₀ := θ.surjective.forall.2 fun g => (v g).trans (congrArg (· • _) (tate t j g).symm)
    refine ⟨⟨τ₀, q₀⟩, fun τ q => ⟨fun χ => ?_, fun e b u => ?_⟩⟩
    · obtain rfl : τ = τ₀ := MonoidHom.ext fun g => Units.ext ((q g).trans (q₀ g).symm)
      rw [iff_has t (M F) p y, (M F k σ n ψ A h).twist, ofReal_neg, ofReal_intCast]
    · obtain ⟨e', -, w⟩ := exists_embedding_hasWeights_iff t i e
      exact (w τ _).2 ((((((MainClauses.ArithmeticGeometry.Field.st_galois F k σ).2.2.2.2 _ (chart t i)).2.2 ℓ n ρ).2.2.1 j τ).1 q).hasWeights ((w _ _).1 u))
  · obtain ⟨f, k, _, _, le, s, σ, cm⟩ := mods.2 F K
    obtain ⟨η, t', ⟨j⟩⟩ := choices s
    obtain ⟨θ, t, ⟨i⟩⟩ := choices σ
    obtain ⟨A, h, x⟩ := (down t' j (M F) (D f F s).1).1 c
    have key := ((rst f j ℓ n ι _ A x k i le).2 _ (isRestriction cm t' t r)).1
    rw [show (ρ.comp η.toMonoidHom).comp (η.symm.toMonoidHom.comp (res.comp θ.toMonoidHom)) = (ρ.comp res).comp θ.toMonoidHom from
      MonoidHom.ext fun g => congrArg ρ (η.apply_symm_apply _)] at key
    refine ⟨fun χ => via t (M K) (D k K σ).1 key ((((W F).2.2.2.1 K n .univ).1 ψ c.2.2.1).2 χ) fun B b => (ext f k F K le s σ cm A B n χ b).1 ψ h, fun e e' b o u => ?_⟩
    obtain ⟨B, y, -⟩ := (bc f k le A).1
    rw [weights_iff t ((key B).2 y), y.complex]
    refine ((weights_iff t' x e b).1 u).trans (congrArg (fun τ => (BaseChangeAndInduction.pE A τ).map _) (RingHom.ext fun z => congrArg ι ((o _).symm.trans (congrArg e' ?_))))
    exact (IsScalarTower.algebraMap_apply F K _ _).trans (congrArg _ (cm z).symm)
  · obtain ⟨f, k, _, _, le, s, σ, cm⟩ := mods.2 K F
    obtain ⟨η, t', ⟨j⟩⟩ := choices s
    obtain ⟨θ, t, ⟨i⟩⟩ := choices σ
    obtain ⟨A, h, x⟩ := (down t i (M F) (D k F σ).1).1 c
    obtain ⟨⟨m', τ', q'⟩, all⟩ := (ind k i ℓ n ι _ A x f j le).2 _ (isRestriction cm t' t r)
    have key (m) (τ : AdicRepresentation K ℓ m) (q : IsInduced res ρ τ) : m = n * Module.finrank K F ∧ ∀ B, FunctorialOperations.Corresponds j ι (τ.comp η.toMonoidHom) B ↔ Transfer.IsInduction le A B := by
      obtain ⟨τ', q', T⟩ := induced_move (res' := η.symm.toMonoidHom.comp (res.comp θ.toMonoidHom)) (injective r) θ η (fun g => η.apply_symm_apply _) q
      exact ⟨(all m τ' q').1.trans (by rw [degree le s σ]), fun B => (conj_iff T).trans ((all m τ' q').2.1 B)⟩
    refine ⟨?_, fun m τ q => ?_⟩
    · obtain ⟨τ, q, -⟩ := induced_move (res' := res) (η.symm.injective.comp ((injective r).comp θ.injective)) θ.symm η.symm
        (fun g => congrArg (fun z => η.symm (res z)) (θ.apply_symm_apply g).symm) q'
      rw [comp_symm] at q
      obtain rfl := (key _ τ q).1
      exact ⟨τ, q⟩
    obtain ⟨rfl, key⟩ := key m τ q
    refine ⟨rfl, fun χ => via t' (M K) (D f K s).1 key ((((W K).2.2.2.1 F n .univ).2 ψ c.2.2.1).2 χ) fun B b => (ext f k K F le s σ cm B A n ψ h).2 χ b, fun e e' b u => ?_⟩
    obtain ⟨B, y, -⟩ := (ai f k le A).1
    rw [weights_iff t' ((key B).2 y), y.complex, ← RingHom.comp_assoc _ e, ← sum_emb cm (ι.toRingHom.comp e) (BaseChangeAndInduction.pE A) _ fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)),
      finsum_eq_sum_of_fintype, Transfer.multiset_map_finset_sum₃, Transfer.multiset_map_finset_sum₃]
    exact Finset.sum_congr rfl fun z _ => ((weights_iff t x _ _).1 (u z).2).trans (congrArg (fun τ => (BaseChangeAndInduction.pE A τ).map _) (RingHom.ext fun _ => congrArg ι ((u z).1 _)))
  · obtain ⟨τ', v, key, -, wt⟩ := exactLifts.2.2.2.2.2.2.2.2 k i ℓ n ι _ A x m r alg
    obtain ⟨τ, rfl⟩ : ∃ τ : AdicRepresentation F ℓ m, τ.comp θ.toMonoidHom = τ' := ⟨_, comp_symm (θ := θ.symm)⟩
    have lift (χ) : Corresponds rec ι τ χ ↔ IsLift r ψ χ :=
      (down t i (M F) p).trans ((exists_congr fun Y => and_congr_right' (key Y)).trans ((M F k σ n ψ A h).lift m r χ alg).symm)
    refine ⟨τ, θ.surjective.forall.2 v, lift, fun w d deg u => ?_, fun e b z u u' => ?_⟩
    · obtain ⟨Y, y, -⟩ := (exactLifts.2.2.2.2.2.1 k n m r A alg x.exact.choose_spec.rank).2.2.2.1
      replace y := (key Y).2 y
      obtain ⟨χ, z⟩ : ∃ χ : Fam F m, Has σ χ Y := y.exact.choose_spec.rank ▸ p.exist Y
      replace z := (iff_has t (M F) p y).2 z
      rw [pure_iff t i (M F) p z, show -((d * w : ℤ) : ℝ) / 2 = d * (-(w : ℝ) / 2) by push_cast; ring]
      exact ((((Li a ε rec L F n m r ψ alg c.2.2.1).2.2 χ).2 ((lift χ).1 z)).2.1 _ d deg).1 ((pure_iff t i (M F) p c w).1 u)
    · obtain ⟨e', -, w⟩ := exists_embedding_hasWeights_iff t i e
      exact wt e' b z ((w _ _).1 u) ((w _ _).1 u')

end SectionsAndComplements.Close.FunctorialLifts
