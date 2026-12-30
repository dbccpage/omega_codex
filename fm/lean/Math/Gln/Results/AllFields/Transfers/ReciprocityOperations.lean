import Gln.Results.AllFields.Transfers.TensorInductionAsaiTransport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix

noncomputable section
namespace SectionsAndComplements.Close.Gq
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model FunctorialLifts FunctorialLifts.InducedRepresentationBlocks
open MainClauses.ArithmeticGeometry.Field (HasWeights IsPure)
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicRepresentation (Fam)
open AutomorphicTensorProduct (Isob)
namespace Prs

section
variable {k : Fld} [NumberField k] {i : Qb ≃ₐ[k] AlgebraicClosure k} {ℓ n : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ} {ρ ρ' : FunctorialOperations.Rep k ℓ n} {A B : Isob k}

theorem existence : Rest.WeilDeligneOperations₂.Existence := Rest.WeilDeligneOperations₂.result.2.2.2.2.2.1

theorem pair_unique (a : Rest.WeilDeligneOperations₂.IsPair i ι ρ A) (b : Rest.WeilDeligneOperations₂.IsPair i ι ρ B) : A = B := (existence k i ℓ n ι ρ a.geometric).1.unique a b

theorem pair_conj (q : ∃ T, ∀ g, ρ' g = T * ρ g * T⁻¹) (a : Rest.WeilDeligneOperations₂.IsPair i ι ρ A) : Rest.WeilDeligneOperations₂.IsPair i ι ρ' A :=
  ((existence k i ℓ n ι ρ' (q.elim fun T e => FunctorialOperations.Galois.geometric_image ⟨LinearMap.mulRight _ (T⁻¹).val ∘ₗ LinearMap.mulLeft _ T.val, fun g => congrArg Units.val (e g)⟩ a.geometric)).2 A).2
    (IsobaricReciprocityDirectSums.matches_of_isomorphic a.weak q)

theorem corresponds (a : Rest.WeilDeligneOperations₂.IsPair i ι ρ A) (s : IsSemisimple ρ) : FunctorialOperations.Corresponds i ι ρ A := (a.semisimplification.2 ρ ⟨s, fun _ => rfl⟩).1
end

variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec} (L : LocalCorrespondence.IsLocalLanglandsData a ε rec) (M : A_models) {F : Type} [Field F] [NumberField F] {ℓ n : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ} {ρ : AdicRepresentation F ℓ n} {ψ : Fam F n}
include L M

section
variable {k : Fld} [NumberField k] {σ : k ≃+* F} {θ : Γ k ≃* Γ F} (t : IsTransport σ θ) (i : Qb ≃ₐ[k] AlgebraicClosure k) {A : Isob k}
include t

theorem model : IsPair rec ι ρ ψ ↔ ∃ A, Has σ ψ A ∧ Rest.WeilDeligneOperations₂.IsPair i ι (ρ.comp θ.toMonoidHom) A :=
  have key (A) (h : Has σ ψ A) := (M a ε rec L F k σ n ψ A h).2.1 ℓ ι ρ θ i t
  ⟨fun c => (LiftsAlongModels.has_of L σ c.2.1).imp fun A h => ⟨h.1, (key A h.1).1 c⟩, fun ⟨A, h, c⟩ => (key A h).2 c⟩

variable {i}
theorem pair_iff (c : Rest.WeilDeligneOperations₂.IsPair i ι (ρ.comp θ.toMonoidHom) A) : IsPair rec ι ρ ψ ↔ Has σ ψ A :=
  (model L M t i).trans ⟨fun ⟨_, b, c'⟩ => pair_unique c' c ▸ b, fun h => ⟨A, h, c⟩⟩

theorem pair_via {P : Isob k → Prop} (key : ∀ A, Rest.WeilDeligneOperations₂.IsPair i ι (ρ.comp θ.toMonoidHom) A ↔ P A) : IsPair rec ι ρ ψ ↔ ∃ A, Has σ ψ A ∧ P A :=
  (model L M t i).trans (exists_congr fun A => and_congr_right' (key A))
end

variable {K : Type} [Field K] [NumberField K]

theorem restriction [Algebra F K] {res : Γ K →* Γ F} (c : IsPair rec ι ρ ψ) (χ) (r : IsRestriction res) : IsPair rec ι (ρ.comp res) χ ↔ ψ.Res χ := by
  obtain ⟨f, k, _, _, le, s, σ, cm⟩ := inputs.models.2.1 F K
  obtain ⟨η, t', ⟨j⟩⟩ := choices s
  obtain ⟨θ, t, ⟨i⟩⟩ := choices σ
  obtain ⟨A, h, x⟩ := (model L M t' j).1 c
  have key := (((Rest.WeilDeligneOperations₂.result.2.2.2.2.2.2 f j ℓ n ι _ A x).2.2.2.2.2.1 k i le).2 _ (isRestriction cm t' t r)).2.1
  rw [show (ρ.comp η.toMonoidHom).comp (η.symm.toMonoidHom.comp (res.comp θ.toMonoidHom)) = (ρ.comp res).comp θ.toMonoidHom from
    MonoidHom.ext fun g => congrArg ρ (η.apply_symm_apply _)] at key
  exact (pair_via L M t key).trans (LiftsAlongModels.res_iff L cm h χ).symm

variable [Algebra K F] {res : Γ F →* Γ K}

theorem induction (c : IsPair rec ι ρ ψ) (r : IsRestriction res) : (∃ τ : AdicRepresentation K ℓ (n * Module.finrank K F), IsInduced res ρ τ) ∧
    ∀ m (τ : AdicRepresentation K ℓ m) χ, IsInduced res ρ τ → (IsPair rec ι τ χ ↔ ψ.Ind χ) := by
  obtain ⟨f, k, _, _, le, s, σ, cm⟩ := inputs.models.2.1 K F
  obtain ⟨η, t', ⟨j⟩⟩ := choices s
  obtain ⟨θ, t, ⟨i⟩⟩ := choices σ
  obtain ⟨A, h, x⟩ := (model L M t i).1 c
  obtain ⟨⟨m', τ', q'⟩, all⟩ := ((Rest.WeilDeligneOperations₂.result.2.2.2.2.2.2 k i ℓ n ι _ A x).2.2.2.2.2.2.1 f j le).2 _ (isRestriction cm t' t r)
  rw [degree le s σ] at all
  refine ⟨?_, fun m τ χ q => ?_⟩
  · obtain ⟨τ, q, -⟩ := induced_move (res' := res) (η.symm.injective.comp ((injective r).comp θ.injective)) θ.symm η.symm
      (fun g => congrArg (fun z => η.symm (res z)) (θ.apply_symm_apply g).symm) q'
    obtain rfl := (all _ _ q').1
    exact ⟨τ, by rwa [comp_symm] at q⟩
  obtain ⟨τ', q', T, e⟩ := induced_move (res' := η.symm.toMonoidHom.comp (res.comp θ.toMonoidHom)) (injective r) θ η (fun g => η.apply_symm_apply _) q
  obtain ⟨rfl, -, key, -⟩ := all m τ' q'
  exact (pair_via L M t' fun B => .trans ⟨pair_conj ⟨T, e⟩, pair_conj ⟨T⁻¹, fun g => by rw [e]; group⟩⟩ (key B)).trans (LiftsAlongModels.ind_iff L cm h χ).symm

theorem tensorInduction (c : Corresponds rec ι ρ ψ) (r : IsRestriction res) {e} (two : e = 1 ∨ Module.finrank K F = 2) :
    (∃ τ : AdicRepresentation K ℓ (n ^ Module.finrank K F), LawsOfLifts.IsAsaiInduced res e ρ τ) ∧ ∀ m (τ : AdicRepresentation K ℓ m), LawsOfLifts.IsAsaiInduced res e ρ τ → (∀ χ, Corresponds rec ι τ χ ↔ IsAsaiLift e ψ χ) ∧
      (∀ w : ℤ, IsPure ι ρ w → IsPure ι τ (Module.finrank K F * w)) ∧ ∀ c (c' : Emb K F → AlgebraicClosure F →+* PadicAlgCl ℓ) (a : Emb K F → Fin n → ℤ),
        (∀ t, (∀ y : F, c' t (algebraMap F _ y) = c (t y)) ∧ HasWeights ρ (c' t) (Finset.univ.val.map (a t))) → HasWeights τ c (∑ᶠ p : Emb K F → Fin n, {∑ᶠ t, a t (p t)}) := by
  obtain ⟨f, k, _, _, le, s, σ, cm⟩ := inputs.models.2.1 K F
  obtain ⟨η, t', ⟨j⟩⟩ := choices s
  obtain ⟨θ, t, ⟨i⟩⟩ := choices σ
  obtain ⟨-, -, -, asai, -, mK, -⟩ := FunctorialLifts.result a ε rec L K
  have mF := (FunctorialLifts.result a ε rec L F).2.2.2.2.2.1
  obtain ⟨A, h, x⟩ := (down t i mF (LiftsAlongModels.forms L σ)).1 c
  have r' := isRestriction cm t' t r
  obtain ⟨⟨m', τ', q'⟩, all⟩ := LawsOfLifts.result.1.1.2.2.2.2.2.2.2.2.2.2.2.2.1 k i ℓ n ι _ A x f j le _ e r' (degree le s σ ▸ two)
  rw [degree le s σ] at all
  refine ⟨?_, fun m τ q => ?_⟩
  · obtain ⟨τ, q, -⟩ := asaiInduced_move (res' := res) (η.symm.injective.comp ((injective r).comp θ.injective)) (System.Clifford.finiteIndex r'.choose_spec.2) θ.symm η.symm
      (fun g => congrArg (fun z => η.symm (res z)) (θ.apply_symm_apply g).symm) q'
    obtain rfl := (all _ _ q').1
    exact ⟨τ, by rwa [comp_symm] at q⟩
  have fin : res.range.FiniteIndex := r.elim fun u v => System.Clifford.finiteIndex (j := u.symm.toRingEquiv) fun g z =>
    u.symm_apply_eq.2 ((congrArg (res g) (u.apply_symm_apply z).symm).trans (v g _))
  obtain ⟨τ', q', T⟩ := asaiInduced_move (res' := η.symm.toMonoidHom.comp (res.comp θ.toMonoidHom)) (injective r) fin θ η (fun g => η.apply_symm_apply _) q
  obtain ⟨rank, key, wt⟩ := all m τ' q'
  have lift (χ) : Corresponds rec ι τ χ ↔ IsAsaiLift e ψ χ := (down t' j mK (LiftsAlongModels.forms L s)).trans
    ((exists_congr fun Y => and_congr_right' ((conj_iff T).trans (key Y).1)).trans ((M a ε rec L F k σ n ψ A h).2.2 K f le s e m χ cm two).symm)
  obtain ⟨one, laws⟩ := (asai F n ψ c.2.2.1).1 e two m
  obtain ⟨χ, z⟩ := one rank
  replace z := (z χ).2 (LiftsAlongModels.iso_refl χ)
  refine ⟨lift, fun w u => ?_, fun b b' v u => ?_⟩
  · rw [pure_iff t' j mK (LiftsAlongModels.forms L s) ((lift χ).2 z), show -((Module.finrank K F * w : ℤ) : ℝ) / 2 = Module.finrank K F * (-(w : ℝ) / 2) by push_cast; ring]
    exact (laws χ z).2.2 _ ((pure_iff t i mF (LiftsAlongModels.forms L σ) c w).1 u)
  obtain ⟨Y, -, y⟩ := (down t' j mK (LiftsAlongModels.forms L s)).1 ((lift χ).2 z)
  obtain ⟨J, lies⟩ := exists_lies s
  have := (FunctorialOperations.st_weights f j ℓ m ι τ' Y (conj T y) _ _).1 (wt (b.comp J.toRingHom) (fun o => v (embOf lies cm o)) fun o => (FunctorialOperations.st_weights k i ℓ n ι _ A x _ _).2
    (((weights_iff t x _ _).1 (u _).2).trans (congrArg (fun τ => (BaseChangeAndInduction.pE A τ).map _) (RingHom.ext fun d => congrArg ι (((u _).1 _).trans (congrArg b
      ((congrArg (embOf lies cm · (σ d)) (QuotientGroup.out_eq' o).symm).trans (embOf_apply lies cm o.out d))))))))
  rw [weights_iff t' y, ← finsum_comp_equiv ((embOf lies cm).arrowCongr (.refl (Fin n)))]
  refine .trans (congrArg _ (finsum_congr fun p => congrArg _ ?_)) (this.trans (congrArg (fun τ => (BaseChangeAndInduction.pE Y τ).map _) (RingHom.ext fun d => congrArg (fun z => ι (b z)) (lies d))))
  exact (finsum_comp_equiv (embOf lies cm)).symm.trans (finsum_congr fun o => congrArg (fun z => v _ (p z)) (Equiv.symm_apply_apply _ o))

end Prs
open Prs

theorem a_pairs : A_models → A_pairs := fun M a ε rec L F _ _ ℓ n _ ι ρ ψ c => by
  obtain ⟨k, _, ⟨σ⟩⟩ := LiftsAlongModels.exists_model F
  obtain ⟨θ, t, ⟨i⟩⟩ := choices σ
  obtain ⟨A, h, x⟩ := (model L M t i).1 c
  obtain ⟨sum, sub, ten, con, twistAux₂, -, -, com⟩ := Rest.WeilDeligneOperations₂.result.2.2.2.2.2.2 k i ℓ n ι _ A x
  have along := (FunctorialLifts.result a ε rec L F).2.2.2.2.2.1 k σ n ψ A h
  have up {m} (τ' : FunctorialOperations.Rep k ℓ m) : ∃ τ : AdicRepresentation F ℓ m, τ.comp θ.toMonoidHom = τ' := ⟨_, comp_symm (θ := θ.symm)⟩
  refine ⟨⟨?_, fun ρ' s => ?_⟩, fun n' ρ' ψ' c' => ⟨Rest.WeilDeligneOperations₂.exists_isSum ρ ρ', fun τ => ?_⟩, fun m τ ⟨W, p, onto, q⟩ => ?_,
    fun n' ρ' ψ' c' => ⟨System.exists_isTensor ρ ρ', fun τ χ q => ?_⟩, fun χ => (pair_iff L M t (ρ := dual ρ) con.1).trans (LiftsAlongModels.dual_iff L h χ).symm, fun μ η c' => ?_,
    fun K _ _ _ _ => restriction L M c, fun K _ _ _ _ => induction L M c, fun m r alg => ?_, fun K _ _ _ _ e s r => tensorInduction L M ⟨c.1, s, c.2⟩ r⟩
  · obtain ⟨ρ', s⟩ := x.semisimplification.1
    obtain ⟨ρ', rfl⟩ := up ρ'
    exact ⟨ρ', (semisimple_iff θ ρ').1.1 s.1, θ.surjective.forall.2 s.2⟩
  · obtain ⟨y, wt⟩ := x.semisimplification.2 (ρ'.comp θ.toMonoidHom) ⟨(semisimple_iff θ ρ').1.2 s.1, fun g => s.2 (θ g)⟩
    refine ⟨(along.galois ℓ ι ρ' θ i t).2 y, fun e b => ?_, fun w => by simp only [MainClauses.ArithmeticGeometry.Field.IsPure, s.2]⟩
    obtain ⟨e', -, w⟩ := exists_embedding_hasWeights_iff t i e
    rw [w, w, wt]
  · obtain ⟨B, h', x'⟩ := (model L M t i).1 c'
    obtain ⟨-, geo, all⟩ := sum n' _ B x'
    refine ⟨fun q s s' => ?_, fun q => ?_⟩
    · obtain ⟨τ', q', y, -⟩ := LawsOfLifts.result.1.1.2.2.2.2.2.2.2.2.2.2.2.1 k i ℓ n ι _ A (corresponds x ((semisimple_iff θ ρ).1.2 s)) n' _ B (corresponds x' ((semisimple_iff θ ρ').1.2 s'))
      obtain rfl : τ.comp θ.toMonoidHom = τ' := MonoidHom.ext fun g => Units.ext ((q (θ g)).trans (q' g).symm)
      exact (semisimple_iff θ τ).1.1 y.semisimple
    obtain ⟨g, ch⟩ := q.elim (fun q => geo (τ.comp θ.toMonoidHom) fun g => q (θ g)) fun q => ⟨have g := (geometric_iff t).1 q.1; ⟨g.1, g.2, g.3⟩, fun g => q.2 (θ g)⟩
    obtain ⟨y, wt, -⟩ := all _ g ch
    refine ⟨fun χ => (pair_iff L M t y).trans (sum₂_iff h h').symm, fun e b b' u u' => ?_⟩
    obtain ⟨e', -, w⟩ := exists_embedding_hasWeights_iff t i e
    exact (w _ _).2 (wt e' b b' ((w _ _).1 u) ((w _ _).1 u'))
  · obtain ⟨B, le, y, -⟩ := sub m (τ.comp θ.toMonoidHom) ⟨W, p, onto, fun g => q (θ g)⟩
    obtain ⟨χ, z⟩ := LiftsAlongModels.exists_has L σ y.model.choose_spec.2.2.1.exact.choose_spec.rank
    exact ⟨χ, (pair_iff L M t y).2 z, (part_iff L z h).2 le⟩
  · obtain ⟨B, h', x'⟩ := (model L M t i).1 c'
    exact (pair_via L M t ((ten n' _ B x').2 (τ.comp θ.toMonoidHom) fun g => q (θ g)).2.1).trans (LiftsAlongModels.tensor_iff_exists_isProduct L h h' χ).symm
  · obtain ⟨B, h', x'⟩ := (model L M t i).1 c'
    obtain ⟨ζ, z, τ, val, y, -⟩ := twistAux₂.1 _ x'.geometric
    obtain rfl := form_unique z (corresponds x' z.semisimple)
    obtain ⟨τ, rfl⟩ := up τ
    replace val : ∀ g, (τ g).val = (μ g).val.det • (ρ g).val := θ.surjective.forall.2 fun g => (val g).trans (congrArg (· • _) (det_fin_one _).symm)
    refine ⟨τ, val, semisimple_twist ρ (fun g => (μ g).det_ne_zero) val, fun χ => (pair_iff L M t y).trans
      ((M a ε rec L F k σ n ψ A h).1 (Fin 1) ![η] 1 (fun _ => ζ) ζ χ (Fin.forall_fin_one.2 h') (by simp)).symm, fun e b d u u' => ?_⟩
    obtain ⟨e', -, w⟩ := exists_embedding_hasWeights_iff t i e
    obtain ⟨⟨T, q⟩, all⟩ := ten 1 _ _ x'
    obtain ⟨-, key, wt, -⟩ := all T q
    have := wt e' b {d} ((w _ _).1 u) ((w _ _).1 u')
    simp only [Multiset.map_singleton, Multiset.bind_singleton] at this
    exact (w _ _).2 ((y.weights e' _).2 ((((key _).2 ((LiftsAlongModels.products k A).2.1 ζ)).weights e' _).1 this))
  · obtain ⟨τ, val, -, key, -⟩ := com m r alg
    obtain ⟨τ, rfl⟩ := up τ
    exact ⟨τ, θ.surjective.forall.2 val, fun χ => (pair_via L M t key).trans (along.lift m r χ alg).symm⟩

end SectionsAndComplements.Close.Gq
