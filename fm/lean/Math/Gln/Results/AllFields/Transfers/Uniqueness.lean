import Gln.Results.AllFields.LHomomorphisms.ChartLemmas

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix

noncomputable section
namespace SectionsAndComplements.Close.Gq
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model FunctorialLifts
open RamanujanSelberg (Pl)
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (lf)
open SectionsAndComplements.Close.FunctorialLifts.Weil (mat intertwine_iff)

theorem san : LocalCorrespondence.LocalDataNonempty := models.2.1.2.1

theorem equiv_iff {F : Type} [Field F] {τ : F →+* ℂ} {n : ℕ} (a b : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)) :
    Nonempty (a.Equiv b) ↔ ∃ X : GL (Fin n) ℂ, ∀ w, (mat b w).val * X.val = X.val * (mat a w).val := by
  refine ⟨fun ⟨e⟩ => ⟨GeneralLinearGroup.toLin.symm (.ofLinearEquiv e.toLinearEquiv), fun w => (intertwine_iff ..).1 fun z => ?_⟩,
    fun ⟨X, x⟩ => ⟨.mk (GeneralLinearGroup.toLin X).toLinearEquiv fun w => LinearMap.ext fun z => ?_⟩⟩
  · have q (y) : (GeneralLinearGroup.toLin.symm (.ofLinearEquiv e.toLinearEquiv)).val *ᵥ y = e y := LinearMap.toMatrix'_mulVec e.toLinearEquiv.toLinearMap y
    rw [q, q, Weil.mat_vec]
    exact (LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' w) z).symm
  · exact ((congrArg (X.val *ᵥ ·) (Weil.mat_vec a w z)).symm.trans ((intertwine_iff ..).2 (x w) z).symm :)

section
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem exists_emb {Ω : Type} [Field Ω] (ι : AlgebraicClosure F →+* Ω) (f : K →+* Ω) (h : ∀ a : F, f (algebraMap F K a) = ι (algebraMap F _ a)) : ∃ t : Emb F K, ∀ y, ι (t y) = f y := by
  let _ := (ι.comp (algebraMap F _)).toAlgebra
  let ι' : AlgebraicClosure F →ₐ[F] Ω := ⟨ι, fun _ => rfl⟩
  let f' : K →ₐ[F] Ω := ⟨f, h⟩
  have mem (y) : f' y ∈ ι'.range := ((Algebra.IsIntegral.isIntegral y).map f').mem_range_algHom_of_minpoly_splits (IsAlgClosed.splits _) ι'
  exact ⟨(AlgEquiv.ofInjectiveField ι').symm.toAlgHom.comp (f'.codRestrict _ mem), fun y => congrArg Subtype.val ((AlgEquiv.ofInjectiveField ι').apply_symm_apply ⟨_, mem y⟩)⟩

theorem exists_through (w : Pl K) {ι} (o : IsOver (w.under (𝓞 F)) ι) :
    ∃ (t : Emb F K) (e : LocalCorrespondence.Ext (lf (w.under (𝓞 F))) (lf w)), e.Over ∧ ∀ y : K, e.b (ι (t y)) = algebraMap (lf w).K _ (algebraMap K _ y) := by
  obtain ⟨e, p⟩ := san.2.2 F K w
  obtain ⟨t, h⟩ := exists_emb ι (e.b.symm.toRingHom.comp ((algebraMap (lf w).K _).comp (algebraMap K _))) fun a =>
    e.b.symm_apply_eq.2 (by rw [o, e.comm, p]; rfl)
  exact ⟨t, e, p, fun y => (congrArg e.b (h y)).trans (e.b.apply_symm_apply _)⟩

theorem eventually_under {P : Pl F → Prop} (h : ∀ᶠ v in cofinite, P v) : ∀ᶠ w : Pl K in cofinite, P (w.under (𝓞 F)) :=
  (Tendsto.cofinite_of_finite_preimage_singleton fun v => AutomorphicRepComparison.TransferUniqueness₂.over_finite v).eventually h
end

variable {F : Type} [Field F] {s s' s'' : ℕ} {E : Fin s → Type} {E' : Fin s' → Type} {E'' : Fin s'' → Type} [∀ i, Field (E i)] [∀ i, Algebra F (E i)] [∀ j, Field (E' j)] [∀ j, Algebra F (E' j)]
  [∀ j, Field (E'' j)] [∀ j, Algebra F (E'' j)] {n : Fin s → ℕ} {n' : Fin s' → ℕ} {n'' : Fin s'' → ℕ} {m : ℕ}

theorem exists_isExp (c : ℂ) (N : ∀ i, Emb F (E i) → LocalCorrespondence.Mat (n i)) : ∃ a, IsExp c N a := ⟨fun i t => (Matrix.isUnit_exp (c • N i t)).unit, fun _ _ => rfl⟩

variable {u : LGroup ℂ F E n →* LGroup ℂ F E' n'} {w : LGroup ℂ F E' n' →* LGroup ℂ F E'' n''} {r : LGroup ℂ F E' n' →* GL (Fin m) ℂ}

theorem monodromy_eq {N} {M M'} (h : ∀ c a, IsExp c N a → IsExp c M (u ⟨a, 1⟩).left) (h' : ∀ c a, IsExp c N a → IsExp c M' (u ⟨a, 1⟩).left) : M = M' :=
  funext₂ fun j t => FunctorialOperations.Local.eq_of_exp fun c => (exists_isExp c N).elim fun a e => (h c a e j t).symm.trans (h' c a e j t)

theorem inl_eq (o : ∀ a, (u a).right = a.right) (a) : ⟨(u ⟨a, 1⟩).left, 1⟩ = u ⟨a, 1⟩ := SemidirectProduct.ext rfl (o ⟨a, 1⟩).symm

variable [∀ i, NumberField (E i)] {ψ ψ' : ∀ i, Fam (E i) (n i)}

theorem isInf_iso {θ : AlgebraicClosure F →+* ℂ} {l} (e : ∀ i, (ψ i).Iso (ψ' i)) (h : IsInf ψ θ l) : IsInf ψ' θ l :=
  ⟨h.galois, fun i t => (h.entry i t).elim fun X p => ((equiv_iff ..).1 ((e i).2 _)).elim fun Y q =>
    ⟨Y * X, fun w' w m => (intertwine_iff ..).2 (LiftsAlongModels.chain ((intertwine_iff ..).1 (p w' w m)) (q w'))⟩⟩

variable [NumberField F]

theorem iso_of_isFin {v : Pl F} {ι l N} (o : IsOver v ι) (h : IsFin ψ v ι l N) (h' : IsFin ψ' v ι l N) (i) (x : Pl (E i)) (q : x.under (𝓞 F) = v) : ((ψ i).fin x).Iso ((ψ' i).fin x) := by
  subst q
  obtain ⟨t, e, -, th⟩ := exists_through x o
  obtain ⟨X, a, b⟩ := h.entry i t x e th
  obtain ⟨X', a', b'⟩ := h'.entry i t x e th
  exact ⟨X' * X⁻¹, HolomorphicFunctoriality.move a a', fun g' => (san.2.1 _ _ e g').exists.elim fun g m => HolomorphicFunctoriality.move (b g' g m) (b' g' g m)⟩

theorem iso_of_isInf {θ : AlgebraicClosure F →+* ℂ} {l} (h : IsInf ψ θ l) (h' : IsInf ψ' θ l) (i) (τ : E i →+* ℂ) (q : τ.comp (algebraMap F _) = θ.comp (algebraMap F _)) :
    Nonempty (((ψ i).inf τ).Equiv ((ψ' i).inf τ)) := by
  obtain ⟨t, rfl⟩ : ∃ t : Emb F (E i), θ.comp t.toRingHom = τ := (exists_emb θ τ (RingHom.congr_fun q)).imp fun _ p => RingHom.ext p
  obtain ⟨X, b⟩ := h.entry i t
  obtain ⟨X', b'⟩ := h'.entry i t
  exact (equiv_iff ..).2 ⟨X' * X⁻¹, fun g => HolomorphicFunctoriality.move ((intertwine_iff ..).1 (b g ⟨g, ArchimedeanLanglandsParameter.W_le q g.2⟩ rfl)) ((intertwine_iff ..).1 (b' g _ rfl))⟩

variable [∀ j, NumberField (E' j)] {φ φ' : ∀ j, Fam (E' j) (n' j)} {v : Pl F}

theorem IsTransferAt.iso (P : Parameters F ψ) (h : IsTransferAt u ψ φ v) (h' : IsTransferAt u ψ φ' v) (j) (x : Pl (E' j)) (q : x.under (𝓞 F) = v) : ((φ j).fin x).Iso ((φ' j).fin x) := by
  obtain ⟨⟨ι, o⟩, P⟩ := P.fin v
  obtain ⟨l, N, f⟩ := (P ι o).1
  obtain ⟨M, a, b⟩ := h ι l N o f
  obtain ⟨M', a', b'⟩ := h' ι l N o f
  obtain rfl := monodromy_eq b b'
  exact iso_of_isFin o a a' j x q

theorem IsTransfer.iso (P : Parameters F ψ) (h : IsTransfer u ψ φ) (h' : IsTransfer u ψ φ') (j) : (φ j).Iso (φ' j) := by
  refine ⟨fun x => (h.1 _).iso P (h'.1 _) j x rfl, fun τ => ?_⟩
  obtain ⟨θ, q⟩ := P.inf.1 (τ.comp (algebraMap F _))
  obtain ⟨l, f⟩ := (P.inf.2 θ).1
  exact iso_of_isInf (h.2 θ l f) (h'.2 θ l f) j τ q.symm

theorem iso_of_eventually {a ε rec} (L : LocalCorrespondence.IsLocalLanglandsData a ε rec) (P : Parameters F ψ) (i : ∀ j, Isobaric rec (φ j) .univ) (i' : ∀ j, Isobaric rec (φ' j) .univ)
    (h : ∀ᶠ v in cofinite, IsTransferAt u ψ φ v) (h' : ∀ᶠ v in cofinite, IsTransferAt u ψ φ' v) (j) : (φ j).Iso (φ' j) :=
  ((models.2.2.2.2 a ε rec L).2 (E' j)).2.1 _ _ _ (i j) (i' j) ((eventually_under (h.and h')).mono fun x p => p.1.iso P p.2 j x rfl)

theorem IsTransferAt.congr (h : IsTransferAt u ψ φ v) (e : ∀ i, (ψ i).Iso (ψ' i)) (e' : ∀ j, (φ j).Iso (φ' j)) : IsTransferAt u ψ' φ' v :=
  fun ι l N o f => (h ι l N o (isFin_iso (fun i => LiftsAlongModels.iso_symm (e i)) f)).imp fun _ p => ⟨isFin_iso e' p.1, p.2⟩

theorem IsTransfer.congr (h : IsTransfer u ψ φ) (e : ∀ i, (ψ i).Iso (ψ' i)) (e' : ∀ j, (φ j).Iso (φ' j)) : IsTransfer u ψ' φ' :=
  ⟨fun v => (h.1 v).congr e e', fun θ l f => isInf_iso e' (h.2 θ l (isInf_iso (fun i => LiftsAlongModels.iso_symm (e i)) f))⟩

theorem IsTransfer.iff_iso (P : Parameters F ψ) (h : IsTransfer u ψ φ) : IsTransfer u ψ φ' ↔ ∀ j, (φ j).Iso (φ' j) := ⟨h.iso P, h.congr fun _ => LiftsAlongModels.iso_refl _⟩

variable (o : ∀ a, (u a).right = a.right) {χ : Fam F m}
include o

theorem IsTransferAt.lift (h : IsTransferAt u ψ φ v) (c : IsLiftAt r φ χ v) : IsLiftAt (r.comp u) ψ χ v := fun ι l N p f =>
  (h ι l N p f).elim fun M q => (c ι _ M p q.1).imp fun _ x => ⟨x.1, fun z a e => (x.2 z _ (q.2 z a e)).trans (by rw [inl_eq o]; rfl)⟩

theorem IsTransfer.lift (h : IsTransfer u ψ φ) (c : IsFunctorialLift r φ χ) : IsFunctorialLift (r.comp u) ψ χ :=
  ⟨fun v => (h.1 v).lift o (c.1 v), fun θ l f => (c.2 θ _ (h.2 θ l f)).imp fun _ x g z => (x g z).trans (by rw [MonoidHom.comp_apply, MonoidHom.comp_apply])⟩

variable [∀ j, NumberField (E'' j)] {C : ∀ j, Fam (E'' j) (n'' j)}

theorem IsTransferAt.comp (h : IsTransferAt u ψ φ v) (c : IsTransferAt w φ C v) : IsTransferAt (w.comp u) ψ C v := fun ι l N p f =>
  (h ι l N p f).elim fun M q => (c ι _ M p q.1).imp fun _ x => ⟨x.1, fun z a e => by simpa only [inl_eq o, MonoidHom.comp_apply] using x.2 z _ (q.2 z a e)⟩

theorem IsTransfer.comp (h : IsTransfer u ψ φ) (c : IsTransfer w φ C) : IsTransfer (w.comp u) ψ C := ⟨fun v => (h.1 v).comp o (c.1 v), fun θ l f => c.2 θ _ (h.2 θ l f)⟩

end SectionsAndComplements.Close.Gq
