import Gln.Results.AllFields.SatoTateIndependence.ComponentsConjugations
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.CharacterNorm
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.SmallSubgroups

set_option autoImplicit false

noncomputable section

open Filter Function
open GeneralLinearForms.MainStatements₂ (unitaryMatrixEigenvalues)
open GeneralLinearForms.Unique (Cpt tr isCh_tr_rep incl componentMapKernel Alike Same Over Inside Cheb)

namespace SectionsAndComplements.Close.Gr.Two.AgreeP
open MainClauses.ArithmeticGeometry
open Lift (U)
open LocalLanglandsTheory
open CharactersWithLocalConditions (Fld)
open Transfer (Grp)
open Joint (image toImage compact_image compact_unitary)
open Name (IsComponents down)

variable {H : Cpt}

section
variable {F : Type} [Field F] [NumberField F]

theorem field [CompactSpace Gal(AlgebraicClosure F/F)] [T2Space Gal(AlgebraicClosure F/F)] [SecondCountableTopology Gal(AlgebraicClosure F/F)] [TotallyDisconnectedSpace (AuxiliaryCompactGroup F)]
    {G : Cpt} (γ : G →ₜ* Gal(AlgebraicClosure F/F)) (onto : Surjective γ) {K : Subgroup H} (j : G →ₜ* K) (sj : Surjective j) {N : ℕ} (J : H →ₜ* U N) (inj : Injective J) :
    ∃ (L : IntermediateField F (AlgebraicClosure F)) (r : Gal(AlgebraicClosure F/F) →* Gal(L/F)) (q : K →* Gal(L/F)), FiniteDimensional F L ∧ IsGalois F L ∧ Surjective r ∧
      (∀ g (a : L), (r g a : AlgebraicClosure F) = g a) ∧ (∀ g, q (j g) = r (γ g)) ∧ ∀ y, q y = 1 ↔ y ∈ j '' (componentMapKernel γ : Set G) := by
  have : IsGalois F (AlgebraicClosure F) := ⟨⟩
  let π := J.comp ((incl K).comp j)
  let V := (componentMapKernel π).map γ.toMonoidHom
  have oV : IsOpen (V : Set Gal(AlgebraicClosure F/F)) := (GeneralLinearForms.Unique.s_small G (AuxiliaryCompactGroup F) γ onto).1 N π
  have e : (IntermediateField.fixedField V).fixingSubgroup = V := InfiniteGalois.fixingSubgroup_fixedField ⟨V, V.isClosed_of_isOpen oV⟩
  obtain ⟨fd, g⟩ := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois (IntermediateField.fixedField V)).1
    (by rw [e]; exact ⟨oV, Subgroup.Normal.map inferInstance γ.toMonoidHom onto⟩)
  let r : Gal(AlgebraicClosure F/F) →* _ := AlgEquiv.restrictNormalHom (IntermediateField.fixedField V)
  have ker : r.ker = V := (IntermediateField.restrictNormalHom_ker _).trans e
  have le : j.toMonoidHom.ker ≤ (r.comp γ.toMonoidHom).ker := fun x m =>
    ker.ge ⟨x, show J (j x).val = 1 by rw [show j x = 1 from m]; exact map_one J, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : K →* _, ∀ x, q (j x) = r (γ x) :=
    ⟨j.toMonoidHom.liftOfRightInverse (surjInv sj) (rightInverse_surjInv sj) ⟨_, le⟩, j.toMonoidHom.liftOfRightInverse_comp_apply _ _ _⟩
  refine ⟨_, r, q, fd, g, AlgEquiv.restrictNormalHom_surjective _, fun s a => AlgEquiv.restrictNormalHom_apply _ s a, hq, sj.forall.2 fun x => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨y, m, ey⟩ := ker.le ((hq x).symm.trans h)
    have o : j y = 1 := Subtype.ext (inj (Eq.trans m (map_one J).symm))
    exact ⟨x * y⁻¹, show γ (x * y⁻¹) = 1 by rw [map_mul, map_inv, show γ y = γ x from ey, mul_inv_cancel], by rw [map_mul, map_inv, o, inv_one, mul_one]⟩
  · rintro ⟨y, m, ey⟩
    rw [← ey, hq, show γ y = 1 from m, map_one]

theorem unique {D : Datum} {k : Fld} {θ : Gal(Qb/k) ≃* Gal(AlgebraicClosure F/F)} {φ : Grp D k →ₜ* H} (onto : ∀ g, ∃ z : Grp D k, θ (k.fixingSubgroupEquiv ⟨D.gal z, z.2⟩) = g)
    {L L₁ q q₁} (h : HasField θ φ L q) (h₁ : HasField θ φ L₁ q₁) : L₁ = L := by
  have : IsGalois F (AlgebraicClosure F) := ⟨⟩
  have mem {L q} (h : HasField θ φ L q) (z : Grp D k) : θ (k.fixingSubgroupEquiv ⟨D.gal z, z.2⟩) ∈ L.fixingSubgroup ↔ toImage φ z ∈ connectedComponent 1 := by
    rw [← h.components.2, IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun m => AlgEquiv.ext fun a => Subtype.ext ((h.gal z a).trans (m a a.2)), fun m a ha => (h.gal z ⟨a, ha⟩).symm.trans (by rw [m]; rfl)⟩
  have e : L₁.fixingSubgroup = L.fixingSubgroup := Subgroup.ext fun g => by
    obtain ⟨z, rfl⟩ := onto g
    exact (mem h₁ z).trans (mem h z).symm
  rw [← InfiniteGalois.fixedField_fixingSubgroup L₁, e, InfiniteGalois.fixedField_fixingSubgroup]
end

variable {ι : Type} {Γ : Cpt} {X Y : Sys ι Γ} (φ : X.Z →ₜ* H) (φ' : Y.Z →ₜ* H)

theorem symm {d : ℕ} {r : X.Z →ₜ* U d} {r' : Y.Z →ₜ* U d} (t : HasSameFrobeniusEigenvalues X Y r r') : HasSameFrobeniusEigenvalues Y X r' r := t.mono fun _ h u' u f' f => (h u u' f f').symm

theorem twin {d : ℕ} (p : H →ₜ* U d) (t : HasSameFrobeniusEigenvalues X Y (p.comp φ) (p.comp φ')) {a b} (r : GeneralLinearForms.Unique.Rel (Cls X φ) (Cls Y φ') a b) : tr p a = tr p b := by
  have := compact_image φ
  have := compact_image φ'
  have := r _ _ (isCh_tr_rep (p.comp (incl _))) (isCh_tr_rep (p.comp (incl _))) (t.mono fun v h u u' ⟨z, f, c⟩ ⟨z', f', c'⟩ k => by
    have e := Name.Norm.tr_pow (G := ⟨image φ⟩) (p.comp (incl _)) c k
    have e' := Name.Norm.tr_pow (G := ⟨image φ'⟩) (p.comp (incl _)) c' k
    have s : unitaryMatrixEigenvalues (p.comp (incl _) (toImage φ z)) = unitaryMatrixEigenvalues (p.comp (incl _) (toImage φ' z')) := h z z' f f'
    exact e.trans ((congrArg (fun m : Multiset ℂ => (m.map (· ^ k)).sum) s).trans e'.symm)) 1
  rwa [pow_one, pow_one] at this

theorem first : ∃ j : image (φ.prod X.γ) →ₜ* image φ, (∀ u, (j u).val = u.val.1) ∧ Surjective j ∧ (∀ z, j (toImage _ z) = toImage φ z) ∧ ∀ v a, Cls X (φ.prod X.γ) v a → Cls X φ v (j a) := by
  obtain ⟨j, hj, sj⟩ := Name.Fibre.exists_map (φ.prod X.γ) φ (.fst _ _) fun _ => rfl
  have e (z) : j (toImage _ z) = toImage φ z := Subtype.ext (hj _)
  exact ⟨j, hj, sj, e, fun v a ⟨z, f, c⟩ => ⟨z, f, e z ▸ j.toMonoidHom.map_isConj c⟩⟩

variable {N : ℕ} (J : H →ₜ* U N)

theorem mem_image (x g) : (x, g) ∈ image ((J.comp φ).prod X.γ) ↔ ∃ u : image (φ.prod X.γ), J u.val.1 = x ∧ u.val.2 = g := by
  obtain ⟨π, hπ, s⟩ := Name.Fibre.exists_map (φ.prod X.γ) ((J.comp φ).prod X.γ) (J.prodMap (.id _)) fun _ => rfl
  refine ⟨fun m => (s ⟨_, m⟩).imp fun u h => Prod.ext_iff.1 (show (J u.val.1, u.val.2) = (x, g) from (hπ u).symm.trans (congrArg Subtype.val h)), ?_⟩
  rintro ⟨u, rfl, rfl⟩
  have := (π u).2
  rwa [hπ] at this

theorem graph (inj : Injective J) (ex : ∀ v, ∃ z, Y.Fr v z) (c : Conj X Y (J.comp φ) (J.comp φ')) : ∃ C : Subgroup (image φ × image φ'), IsClosed (C : Set (image φ × image φ')) ∧
    (∀ x y y', (x, y) ∈ C → (x, y') ∈ C → y = y') ∧
    (∀ u : image (φ.prod X.γ), ∃ u' : image (φ'.prod Y.γ), u'.val.2 = u.val.2 ∧ ∀ x y, x.val = u.val.1 → y.val = u'.val.1 → (x, y) ∈ C) ∧
    (∀ u' : image (φ'.prod Y.γ), ∃ u : image (φ.prod X.γ), ∀ x y, x.val = u.val.1 → y.val = u'.val.1 → (x, y) ∈ C) ∧
    ∀ᶠ v in cofinite, ∀ z, X.Fr v z → ∃ y, Cls Y φ' v y ∧ (toImage φ z, y) ∈ C := by
  obtain ⟨B, h, fr⟩ := c
  have : ContinuousMul (U N) := (Joint.unitaryIsGroup N).toContinuousMul
  let a : image φ × image φ' →ₜ* U N := J.comp ((incl _).comp (.fst _ _))
  let a' : image φ × image φ' →ₜ* U N := J.comp ((incl _).comp (.snd _ _))
  let C := a'.toMonoidHom.eqLocus ((MulAut.conj B).toMonoidHom.comp a.toMonoidHom)
  have mem (x y) : (x, y) ∈ C ↔ J y.val = B * J x.val * B⁻¹ := Iff.rfl
  obtain ⟨π, hπ, s⟩ := Name.Fibre.exists_map φ' (J.comp φ') J fun _ => rfl
  refine ⟨C, isClosed_eq a'.continuous ((continuous_const.mul a.continuous).mul continuous_const), fun x y y' m m' => Subtype.ext (inj (((mem _ _).1 m).trans ((mem _ _).1 m').symm)),
    fun u => ?_, fun u' => ?_, fr.mono fun v hv z f => ?_⟩
  · obtain ⟨u', e, e'⟩ := (mem_image φ' J _ _).1 ((h _ _).1 ((mem_image φ J _ _).2 ⟨u, rfl, rfl⟩))
    exact ⟨u', e', fun x y ex ey => (mem x y).2 (by rw [ex, ey, e])⟩
  · obtain ⟨u, e, -⟩ := (mem_image φ J _ _).1 ((h (B⁻¹ * J u'.val.1 * B) _).2 ((mem_image φ' J _ _).2 ⟨u', by group, rfl⟩))
    exact ⟨u, fun x y ex ey => (mem x y).2 (by rw [ex, ey, e]; group)⟩
  · obtain ⟨z', f'⟩ := ex v
    obtain ⟨y, m, e⟩ := hv z z' f f'
    obtain ⟨y₀, ey⟩ := s ⟨y, m⟩
    obtain rfl : J y₀.val = y := (hπ y₀).symm.trans (congrArg Subtype.val ey)
    refine ⟨y₀ * toImage φ' z' * y₀⁻¹, ⟨z', f', isConj_iff.2 ⟨y₀, rfl⟩⟩, (mem _ _).2 (Eq.trans ?_ e.symm)⟩
    show J (y₀.val * φ' z' * y₀.val⁻¹) = _
    rw [map_mul, map_mul, map_inv]
    rfl

end SectionsAndComplements.Close.Gr.Two.AgreeP
