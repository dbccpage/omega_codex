import Gln.Results.AllFields.Transfers.Uniqueness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix

noncomputable section
namespace SectionsAndComplements.Close.Gq
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model FunctorialLifts
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicRepresentation (Fam)
open AutomorphicTensorProduct (Isob)

variable {F : Type} [Field F] [NumberField F] {s s' : ℕ} {E : Fin s → Type} {E' : Fin s' → Type} [∀ i, Field (E i)] [∀ i, Algebra F (E i)] [∀ j, Field (E' j)] [∀ j, Algebra F (E' j)]
  {n : Fin s → ℕ} {n' : Fin s' → ℕ} {m : ℕ} {u : LGroup ℂ F E n →* LGroup ℂ F E' n'}

theorem holomorphic_iff (C : Chart F E n) (r : LGroup ℂ F E n →* GL (Fin m) ℂ) : IsHolomorphic r ↔ LGroupGaloisRepresentations.IsAlgebraicLGroupRep (r.comp C.Φ.toMonoidHom) :=
  (C.holomorphic_iff r).trans (lGroups.2.2.2.2.1 C.k s C.K C.le n m _).symm

section
variable {k : Fld} [NumberField k] {σ : k ≃+* F} {J : Qb ≃+* AlgebraicClosure F} {K : Fin s → Fld} [∀ i, NumberField (K i)] {τ : ∀ i, K i ≃+* E i} {Φ : FunctorialOperations.ComplexLGroup k K n ≃* LGroup ℂ F E n}
  {K' : Fin s' → Fld} [∀ j, NumberField (K' j)] {τ' : ∀ j, K' j ≃+* E' j} {Φ' : FunctorialOperations.ComplexLGroup k K' n' ≃* LGroup ℂ F E' n'} {u₀ : FunctorialOperations.ComplexLGroup k K n →* FunctorialOperations.ComplexLGroup k K' n'}
  (h : IsChart σ J τ Φ) (h' : IsChart σ J τ' Φ') (e : ∀ a, u (Φ a) = Φ' (u₀ a))
include h h' e

omit [NumberField F] in
theorem over_iff : (∀ a, (u a).right = a.right) ↔ ∀ a, (u₀ a).right = a.right := Φ.surjective.forall.trans (forall_congr' fun a => by
  rw [e, show (Φ' _).right = _ from h'.chart.Φ_right _, show (Φ _).right = _ from h.chart.Φ_right _]
  exact h.chart.gal.injective.eq_iff)

theorem lhom_iff : IsLHom u ↔ LGroupGaloisRepresentations.IsLHomomorphism u₀ := by
  let C := h.chart
  let C' := h'.chart
  have : ∀ i, Finite (Emb F (E i)) := fun i => .of_equiv _ (C.emb i)
  have p {a b} (q : C.Φ a = b) (j t) : (u b).left j (C'.emb j t) = (u₀ a).left j t := q ▸ (congrArg (fun c : LGroup ℂ F E' n' => c.left j (C'.emb j t)) (e a)).trans (C'.Φ_left _ j t)
  have p' {a b} (q : C.Φ a = b) (j t) : (u b).left j t = (u₀ a).left j ((C'.emb j).symm t) := by rw [← p q, Equiv.apply_symm_apply]
  refine .trans (and_congr (over_iff h h' e) ⟨fun ⟨c, d⟩ => ⟨?_, fun j t a b => ?_⟩, fun ⟨c, d⟩ => ⟨?_, fun j t a b => ?_⟩⟩)
    (Rest.Hom.result.2.2.1 k s K h.le s' K' h'.le n n' u₀).2.1.symm
  · exact ((continuous_reindex fun j => C'.emb j).comp (c.comp ((continuous_reindex fun i => (C.emb i).symm).prodMap C.continuous_gal))).congr fun a => funext₂ (p (C.Φ_eq ⟨a.1, a.2⟩))
  · exact (hol_reindex (fun i => (C.emb i).symm) (d j (C'.emb j t) a b)).imp fun φ x g => ⟨(x g).1, (congrArg (·.val a b) (p (C.Φ_inl g) j t)).symm.trans (x g).2⟩
  · exact ((continuous_reindex fun j => (C'.emb j).symm).comp (c.comp ((continuous_reindex fun i => C.emb i).prodMap C.continuous_gal_symm))).congr fun a => (funext₂ (p' (C.Φ_mk a.1 a.2))).symm
  · exact (hol_reindex (fun i => C.emb i) (d j ((C'.emb j).symm t) a b)).imp fun φ x g => ⟨(x g).1, (congrArg (·.val a b) (p' (C.Φ_mk_one g) j t)).trans (x g).2⟩

variable [∀ i, NumberField (E i)] [∀ j, NumberField (E' j)] (core : St_core) {x ε rec} (L : LocalCorrespondence.IsLocalLanglandsData x ε rec) {ψ : ∀ i, Fam (E i) (n i)} {A : ∀ i, Isob (K i)} (a : ∀ i, Has (τ i) (ψ i) (A i)) (hu : IsLHom u)
include core L a hu

theorem exists_transfer : ∃ B, (∀ B', LawsOfLifts.IsTransferAlongLHomomorphism A u₀ B' ↔ B' = B) ∧ (∃ φ, IsTransfer u ψ φ) ∧ ∀ φ, IsTransfer u ψ φ ↔ ∀ j, Has (τ' j) (φ j) (B j) := by
  have l := (lhom_iff h h' e).1 hu
  obtain ⟨⟨B, b, one⟩, T⟩ := LawsOfLifts.result.1.1.2.1 k s K h.le s' K' h'.le A n n' u₀ (fun i => LiftsAlongModels.has_rank L (a i)) l
  choose φ₀ c using fun j => LiftsAlongModels.exists_has L (τ' j) (((T B).2 b).1 j)
  have t := core x ε rec L F s E n s' E' n' k σ J K τ Φ K' τ' Φ' u u₀ ψ A φ₀ B h h' e a c l b
  exact ⟨B, fun B' => ⟨one B', fun q => q ▸ b⟩, ⟨φ₀, t⟩, fun φ => (t.iff_iso (parameters L fun i => LiftsAlongModels.isobaric_univ L (a i))).trans (forall_congr' fun j => (LiftsAlongModels.has_iff L (c j) _).symm)⟩
end

variable [∀ i, NumberField (E i)]

variable (E n) in
omit [NumberField F] in
theorem exists_chartOver {k : Fld} [NumberField k] {σ : k ≃+* F} {J : Qb ≃+* AlgebraicClosure F} [∀ i, Module.Finite F (E i)] (lies : ∀ a : k, J a = algebraMap F _ (σ a)) :
    ∃ (K : Fin s → Fld) (_ : ∀ i, NumberField (K i)) (τ : ∀ i, K i ≃+* E i) (Φ : _), IsChart (n := n) σ J τ Φ :=
  let ⟨K, _, τ, Φ, h, _⟩ := exists_isChart n lies fun i => (nonempty_algHom F (E i) _).some
  ⟨K, ‹_›, τ, Φ, h⟩

section
variable [∀ j, NumberField (E' j)]

variable (u) in
theorem exists_charts : ∃ (C : Chart F E n) (K' : Fin s' → Fld) (_ : ∀ j, NumberField (K' j)) (τ' : ∀ j, K' j ≃+* E' j) (Φ' : _) (u₀ : _ →* _), IsChart C.σ C.J τ' Φ' ∧ ∀ a, u (C.Φ a) = Φ' (u₀ a) := by
  obtain ⟨C, -⟩ := exists_chart n fun i => (nonempty_algHom F (E i) _).some
  obtain ⟨K', _, τ', Φ', h'⟩ := exists_chartOver E' n' C.lies
  exact ⟨C, K', ‹_›, τ', Φ', Φ'.symm.toMonoidHom.comp (u.comp C.Φ.toMonoidHom), h', fun a => (Φ'.apply_symm_apply _).symm⟩

theorem criterion (o : ∀ a, (u a).right = a.right) : (IsLHom u ↔ ∀ m (r : _ →* GL (Fin m) ℂ), IsHolomorphic r → IsHolomorphic (r.comp u)) ∧
    (IsLHom u ↔ ∀ j m (r : _ →* GL (Fin m) ℂ), IsInducedStandard r j → IsHolomorphic (r.comp u)) := by
  obtain ⟨C, K', _, τ', Φ', u₀, h', e⟩ := exists_charts u
  have l := lhom_iff (isChart C) h' e
  have o₀ := (over_iff (isChart C) h' e).1 o
  have onto (m) : Function.Surjective fun r : LGroup ℂ F E' n' →* GL (Fin m) ℂ => r.comp Φ'.toMonoidHom :=
    fun r => ⟨r.comp Φ'.symm.toMonoidHom, MonoidHom.ext fun a => congrArg r (Φ'.symm_apply_apply a)⟩
  have c (m) (r : LGroup ℂ F E' n' →* GL (Fin m) ℂ) : LGroupGaloisRepresentations.IsAlgebraicLGroupRep ((r.comp Φ'.toMonoidHom).comp u₀) ↔ IsHolomorphic (r.comp u) :=
    ((holomorphic_iff C _).trans (iff_of_eq (congrArg _ (MonoidHom.ext fun a => congrArg r (e a))))).symm
  exact ⟨l.trans ((and_iff_right o₀).trans (forall_congr' fun m => (onto m).forall.trans (forall_congr' fun r => imp_congr (holomorphic_iff h'.chart r).symm (c m r)))),
    l.trans ((Rest.Hom.result.2.2.1 C.k s C.K C.le s' K' h'.le n n' u₀).2.2.1.trans ((and_iff_right o₀).trans
      (forall₂_congr fun j m => (onto m).forall.trans (forall_congr' fun r => imp_congr (h'.chart.induced_iff r j).symm (c m r)))))⟩
end

theorem a_criterion : A_criterion := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u => ⟨criterion, fun _ _ _ _ _ _ w p q =>
  (criterion (u := w.comp u) fun a => (q.1 _).trans (p.1 a)).1.2 fun m r hr => (criterion p.1).1.1 p m _ ((criterion q.1).1.1 q m r hr)⟩

variable {x ε rec} (L : LocalCorrespondence.IsLocalLanglandsData x ε rec) {ψ : ∀ i, Fam (E i) (n i)} {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
include L

theorem attached_change {j} (j' : ∀ i, AlgebraicClosure (E i) ≃ₐ[F] AlgebraicClosure F) {ρ : Admissible (PadicAlgCl ℓ) F E n} (h : IsAttached ψ rec j ι ρ) : IsAttached ψ rec j' ι ρ := by
  have B := ((FunctorialLifts.result x ε rec L F).2.2.2.2.2.2 s E n).2.2.2.2 ℓ j ι
  have ⟨τ, e, _⟩ := h
  let g (i) : Γ F := (j i).symm.trans (j' i)
  let t (i) : Emb F (E i) := (j' i).toAlgHom.comp (IsScalarTower.toAlgHom F (E i) _)
  obtain ⟨ρ', e'⟩ := B.shapiro.1 fun i => (MulAut.conj ((ρ.1 (g i)).left i (t i))).toMonoidHom.comp (τ i)
  obtain ⟨τ', e'', c⟩ := ((B.unique ρ ψ h).1 ρ').2 ((((B.shapiro.2 ρ).2 τ e).2.2 ρ' _ e').2 fun i => ⟨_, fun _ => rfl⟩)
  obtain rfl := (B.shapiro.2 ρ').1.unique e' e''
  refine ⟨_, fun i a γ q => mul_inv_eq_of_eq_mul ?_, c⟩
  have v : (ρ.1 (g i)).left i (t i) * (ρ.1 ((g i)⁻¹ * (γ * g i))).left i (act (ρ.1 (g i)).right⁻¹ (t i)) = (ρ.1 γ).left i (t i) * (ρ.1 (g i)).left i (act (ρ.1 γ).right⁻¹ (t i)) :=
    congrArg (fun b : LGroup _ F E n => b.left i (t i)) ((map_mul ρ.1 _ _).symm.trans ((congrArg ρ.1 (mul_inv_cancel_left _ _)).trans (map_mul ρ.1 _ _)))
  rwa [ρ.2, ρ.2, show act γ⁻¹ (t i) = t i from AlgHom.ext fun y => γ.symm_apply_eq.2 ((q _).trans (congrArg (j' i) (a.commutes y))).symm,
    show act (g i)⁻¹ (t i) = (j i).toAlgHom.comp (IsScalarTower.toAlgHom F (E i) _) from AlgHom.ext fun y => congrArg (j i) ((j' i).symm_apply_apply _),
    ← e i a _ fun z => show j i ((j' i).symm (γ (j' i ((j i).symm (j i z))))) = _ by rw [(j i).symm_apply_apply, q, (j' i).symm_apply_apply]] at v

variable (C : Chart F E n) {A : ∀ i, Isob (C.K i)} (a : ∀ i, Has (C.τ i) (ψ i) (A i))

omit [NumberField F] [∀ i, NumberField (E i)] L in
theorem entries_iff (j' : ∀ i, Qb ≃ₐ[C.K i] AlgebraicClosure (C.K i)) : ∃ (j : _) (θ : ∀ i, Γ (C.K i) ≃* Γ (E i)), (∀ i, IsTransport (C.τ i) (θ i)) ∧
    ∀ (ρ : LGroupGaloisRepresentations.Admissible (PadicAlgCl ℓ) C.k C.K n) τ, HasEntries j (C.push ρ) τ ↔ LGroupGaloisRepresentations.HasEntries j' ρ fun i => (τ i).comp (θ i).toMonoidHom := by
  choose j fit using fun i => exists_closure (C.emb i (1 : CharactersWithLocalConditions.Gal C.k))
  let J (i) : Qb ≃+* AlgebraicClosure (E i) := C.J.trans (j i).symm.toRingEquiv
  have hJ (i z) : j i (J i z) = C.J z := (j i).apply_symm_apply _
  have lies (i) (y : C.K i) : J i y = algebraMap (E i) _ (C.τ i y) := (j i).injective ((hJ i y).trans ((fit i _).trans (C.emb_apply i 1 y)).symm)
  refine ⟨j, _, fun i => isTransport_galOf (lies i) (j' i), fun ρ τ => forall_congr' fun i =>
    ((LGroupGaloisRepresentations.gal (j' i)).trans (galOf (lies i))).surjective.forall.trans (forall_congr' fun g => C.gal.surjective.forall.trans (forall_congr' fun γ => imp_congr ?_ ?_))⟩
  · refine (J i).surjective.forall.trans (.trans (forall_congr' fun z => ?_) AlgEquiv.ext_iff.symm)
    rw [MulEquiv.trans_apply, galOf_apply, hJ, hJ, C.gal_apply, C.J.injective.eq_iff]
  · rw [C.push_gal, show (j i).toAlgHom.comp (IsScalarTower.toAlgHom F (E i) _) = _ from AlgHom.ext (fit i), C.Ψ_left]
    rfl

include a

theorem attached_iff (j j') (ρ : LGroupGaloisRepresentations.Admissible (PadicAlgCl ℓ) C.k C.K n) : IsAttached ψ rec j ι (C.push ρ) ↔ LGroupGaloisRepresentations.IsAttached j' ι ρ A := by
  obtain ⟨j₀, θ, t, en⟩ := entries_iff (ℓ := ℓ) C j'
  have onto : Function.Surjective fun (τ : ∀ i, AdicRepresentation (E i) ℓ (n i)) i => (τ i).comp (θ i).toMonoidHom :=
    fun τ => ⟨fun i => (τ i).comp (θ i).symm.toMonoidHom, funext fun i => MonoidHom.ext fun g => congrArg (τ i) ((θ i).symm_apply_apply g)⟩
  exact .trans ⟨attached_change L j₀, attached_change L j⟩ (onto.exists.trans (exists_congr fun τ => (and_congr (en ρ τ) (forall_congr' fun i => LiftsAlongModels.corresponds_iff L (a i) ι _ (j' i) (t i))).symm)).symm

theorem liftL_iff {r : LGroup ℂ F E n →* GL (Fin m) ℂ} (hr : IsHolomorphic r) (χ) : IsFunctorialLift r ψ χ ↔ ∃ Y, Has C.σ χ Y ∧ LawsOfLifts.IsLiftAlongRepresentation (r.comp C.Φ.toMonoidHom) A Y := by
  have rk (i) := LiftsAlongModels.has_rank L (a i)
  obtain ⟨S⟩ := (((BlockLifts.result.2.1 C.k s C.K C.le).2 A).1 n).2 rk
  have c (S) := (((FunctorialLifts.result x ε rec L F).2.2.2.2.2.2 s E n).2.2.1.2 C m r).2 ψ A S χ hr a
  exact ⟨fun l => ((c S).1 l).imp fun Y ⟨p, _⟩ => ⟨p, rk, fun S' => ((c S').1 l).elim fun _ ⟨q, q'⟩ => LiftsAlongModels.has_unique q p ▸ q'⟩, fun ⟨Y, p, q⟩ => (c S).2 ⟨Y, p, q.2 S⟩⟩

omit a L in
theorem a_charts (core : St_core) : A_charts := fun x ε rec L F _ _ s E _ _ _ n k _ σ => by
  refine ⟨exists_lies σ, fun J => ⟨exists_chartOver E n, fun K _ τ Φ ψ A h a => ⟨fun m r => ⟨h.chart.algebraic_iff r, fun i => ⟨h.chart.induced_iff r i, h.chart.asai_iff r i⟩,
    fun χ hr => liftL_iff L h.chart a hr χ⟩, fun ℓ _ ι j j' ρ ρ' q => ?_, fun s' E' _ _ _ n' K' _ τ' Φ' u u₀ h' e => ⟨lhom_iff h h' e, fun φ hu => ?_⟩⟩⟩⟩
  · obtain rfl : ρ = h.chart.push ρ' := Subtype.ext (MonoidHom.ext (h.chart.gal.surjective.forall.2 fun g => by
      have p := ((congrArg (fun γ => toComplex ι.toRingHom (ρ.1 γ)) (h.chart.Φ_right ⟨1, g⟩)).symm.trans (q g)).trans (h.chart.toComplex_push ι ρ' g).symm
      exact SemidirectProduct.ext (funext₂ fun i t => Units.ext (Matrix.ext fun b c => ι.injective (congrArg (fun y : LGroup ℂ F E n => (y.left i t).val b c) p))) (congrArg (·.right) p)))
    exact attached_iff L h.chart a j j' ρ'
  · obtain ⟨B, one, -, t⟩ := exists_transfer h h' e core L a hu
    exact (t φ).trans ⟨fun c => ⟨B, c, (one B).2 rfl⟩, fun ⟨B', c, b⟩ => (one B').1 b ▸ c⟩

end SectionsAndComplements.Close.Gq
