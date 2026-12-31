import Gln.Results.AllFields.LGroups.GeometricEntries
import Gln.Results.AllFields.Transfers.SatakeElements
import Gln.Results.AllFields.LGroups.AttachedRepresentations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix

noncomputable section
namespace SectionsAndComplements.Close.Gq
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model FunctorialLifts Att SatakeElements
open AutomorphicRepresentation (Fam)

namespace Geo

theorem charpoly_iff {R S : Type} [Field R] [Field S] (f : R →+* S) {d : ℕ} {a b : GL (Fin d) R} :
    (GeneralLinearGroup.map f a).val.charpoly = (GeneralLinearGroup.map f b).val.charpoly ↔ a.val.charpoly = b.val.charpoly :=
  (Eq.congr (charpoly_map a.val f) (charpoly_map b.val f)).trans (Polynomial.map_injective f f.injective).eq_iff

variable {F : Type} [Field F] {s : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ} {ℓ m : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  {j : ∀ i, AlgebraicClosure (E i) ≃ₐ[F] AlgebraicClosure F} {ρ ρ' : Admissible (PadicAlgCl ℓ) F E n} {τ τ' : ∀ i, AdicRepresentation (E i) ℓ (n i)}

variable (ρ ρ') in
def Same : Prop := ∀ g i t, act g t = t → ((ρ'.1 g).left i t).val.charpoly = ((ρ.1 g).left i t).val.charpoly

theorem same_iff (e : HasEntries j ρ τ) (e' : HasEntries j ρ' τ') : Same ρ ρ' ↔ ∀ i y, (τ' i y).val.charpoly = (τ i y).val.charpoly := by
  refine ⟨fun h i y => ?_, fun h g i t fix => ?_⟩
  · have q (z) : (j i).autCongr (y.restrictScalars F) (j i z) = j i (y z) := congrArg (fun x => j i (y x)) ((j i).symm_apply_apply z)
    rw [e i y _ q, e' i y _ q]
    exact h _ i _ (AlgHom.ext fun a => (q _).trans (congrArg (j i) (y.commutes a)))
  obtain ⟨γ, rfl⟩ := exists_act ((j i).toAlgHom.comp (IsScalarTower.toAlgHom F (E i) _)) t
  let y : Γ (E i) := .ofRingEquiv (f := ((j i).symm.autCongr (γ⁻¹ * (g * γ))).toRingEquiv) fun a => (j i).symm_apply_eq.2 (γ.symm_apply_eq.2 (DFunLike.congr_fun fix a))
  have key {ρ : Admissible (PadicAlgCl ℓ) F E n} {τ} (e : HasEntries j ρ τ) {t} (q : act γ⁻¹ t = (j i).toAlgHom.comp (IsScalarTower.toAlgHom F (E i) _)) (fix : act g t = t) :
      ((ρ.1 g).left i t).val.charpoly = (τ i y).val.charpoly := by
    have v : (ρ.1 γ).left i t * (ρ.1 (γ⁻¹ * (g * γ))).left i (act (ρ.1 γ).right⁻¹ t) = (ρ.1 g).left i t * (ρ.1 γ).left i (act (ρ.1 g).right⁻¹ t) :=
      congrArg (fun b : LGroup _ F E n => b.left i t) ((map_mul ρ.1 _ _).symm.trans ((congrArg ρ.1 (mul_inv_cancel_left _ _)).trans (map_mul ρ.1 _ _)))
    rw [ρ.2, ρ.2, act_inv fix, q, ← e i y _ fun z => ((j i).apply_symm_apply _).symm] at v
    rw [eq_mul_inv_of_mul_eq v.symm, Units.val_mul, Units.val_mul, charpoly_mul_comm, Units.inv_mul_cancel_left]
  rw [key e (AlgHom.ext fun a => γ.symm_apply_apply _) fix, key e' (AlgHom.ext fun a => γ.symm_apply_apply _) fix, h]

theorem Same.pow (h : Same ρ ρ') {g i t} {f : ℕ} (fix : act (toComplex ι.toRingHom (ρ'.1 g) ^ f).right t = t) :
    ((toComplex ι.toRingHom (ρ'.1 g) ^ f).left i t).val.charpoly = ((toComplex ι.toRingHom (ρ.1 g) ^ f).left i t).val.charpoly := by
  simp only [← map_pow] at fix ⊢
  exact (charpoly_iff _).2 (h _ i t (ρ'.2 (g ^ f) ▸ fix :))

variable [NumberField F]

theorem pair_iff {rec} {σ σ' : AdicRepresentation F ℓ m} (g : Geometric σ) (g' : Geometric σ') (h : Rest.WeilDeligneOperations₂.IsSemisimplification σ σ') (χ) : IsPair rec ι σ χ ↔ Corresponds rec ι σ' χ := by
  simp only [IsPair, Corresponds, Matching, Eigenvalues, g, g', h.1, h.2, true_and]

variable [∀ i, NumberField (E i)]

theorem Same.classes (h : Same ρ ρ') {g} {φ : LGroup ℂ F E n → GL (Fin m) ℂ} (c : IsClass g φ) :
    (φ (toComplex ι.toRingHom (ρ'.1 g))).val.charpoly = (φ (toComplex ι.toRingHom (ρ.1 g))).val.charpoly :=
  (exists_chart n fun i => (nonempty_algHom F (E i) _).some).elim fun C _ =>
    SatakeElements.classes C ((ρ'.2 g).symm ▸ c :) ((ρ.2 g).trans (ρ'.2 g).symm) fun _ _ _ fix => PureGeometricRepresentations.trace_eq (h.pow fix)

variable {x ε rec} (L : LocalCorrespondence.IsLocalLanglandsData x ε rec) {ψ : ∀ i, Fam (E i) (n i)}
include L

theorem automorphic : (∀ m (r : _ →* GL (Fin m) ℂ), IsHolomorphic r → Geometric (composite r ι ρ)) ↔ ∃ ψ, IsPaired rec ψ j ι ρ := by
  simp only [← hol L]
  refine ⟨fun h => ?_, fun ⟨ψ, τ, e, p⟩ => (geometric_iff e ι).2 fun i => (p i).1⟩
  obtain ⟨τ, e, -⟩ := ((bg L j ι).shapiro.2 ρ).1
  have g := (geometric_iff e ι).1 h
  choose ψ I _ M using fun i => ((Field.result.2.2 x ε rec L (E i)).2.2.1 ℓ _ ι _ (g i)).1
  exact ⟨ψ, τ, e, fun i => ⟨g i, I i, (M i _ (I i)).2 (LiftsAlongModels.iso_refl _)⟩⟩

theorem paired_iff (h : Same ρ ρ') {φ φ'} (p : IsPaired rec φ j ι ρ) (a : IsAttached φ' rec j ι ρ') : IsPaired rec ψ j ι ρ ↔ IsAttached ψ rec j ι ρ' := by
  obtain ⟨τ, e, p⟩ := p
  obtain ⟨τ', e', a⟩ := a
  have key (i) := pair_iff (ι := ι) (rec := rec) (p i).1 (a i).1 ⟨(a i).2.1, (same_iff e e').1 h i⟩ (ψ i)
  exact ⟨fun ⟨_, f, q⟩ => ⟨τ', e', fun i => (key i).1 (((bg L j ι).shapiro.2 ρ).1.unique f e ▸ q i)⟩, fun ⟨_, f, q⟩ => ⟨τ, e, fun i => (key i).2 (((bg L j ι).shapiro.2 ρ').1.unique f e' ▸ q i)⟩⟩

theorem attached (R : Result) (p : IsPaired rec ψ j ι ρ) : (∃ ρ', IsAttached ψ rec j ι ρ') ∧ ∀ ρ', IsAttached ψ rec j ι ρ' → Same ρ ρ' := by
  obtain ⟨τ, e, p⟩ := p
  have S (i) := (((R x ε rec L (E i)).2.2.2.2.1 ℓ _ ι (τ i)).1 _ (p i)).semisimplification
  choose τ₀ h using fun i => (S i).1
  have c (i) := ((S i).2 _ (h i)).1
  refine ⟨((bg L j ι).shapiro.1 τ₀).imp fun _ f => ⟨τ₀, f, c⟩, fun ρ' ⟨τ', e', c'⟩ => (same_iff e e').2 fun i y => ?_⟩
  obtain ⟨T, t⟩ := ((modelsAdic.2 x ε rec L (E i) ℓ _ ι).representation_unique _ _ _ (p i).2.1 (c i).1.1 (c i).2.1 (c' i).1.1 (c' i).2.1 (c i).2.2.2).1 (c' i).2.2.2
  rw [t, Units.val_mul, Units.val_mul, charpoly_mul_comm, Units.inv_mul_cancel_left, (h i).2]

theorem inertia (p : IsPaired rec ψ j ι ρ) : ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∀ c (w : (LocalCorrespondence.lf v).W) g, IsOver v c → (∀ z, c (g z) = w.1.1 (c z)) → LocalCorrespondence.LF.deg w = 0 → (ρ.1 g).left = 1 := by
  have G (i) := ((FunctorialLifts.result x ε rec L F).2.2.2.2.2.2 s E n).1.induced i
  choose r std using fun i => (G i).1
  filter_upwards [eventually_all.2 fun i => unramified ((automorphic L).2 ⟨ψ, p⟩ _ _ ((hol L _).1 ((G i).2 _ _ (std i)).2))] with v H c w g o e d
  refine funext₂ fun i t => Units.ext (Matrix.ext fun a b => ?_)
  obtain ⟨k, hk⟩ := std i
  have val (b) := (congrArg ι.symm (hk (toComplex ι.toRingHom (ρ.1 g)) t t a b)).symm.trans (congrArg (·.val (k (t, a)) (k (t, b))) (H i c w g o e d))
  split_ifs at val
  · exact (ι.symm_apply_apply _).symm.trans ((val b).trans (by simp [one_apply]))
  · simpa using val a
end Geo
open Geo

theorem a_geometrics (R : Result) : GeometricRepresentationsStep := fun x ε rec L F _ _ s E _ _ _ n ℓ _ j ι ρ => by
  have B := bg (n := n) L j ι
  obtain ⟨-, cr, G⟩ := (R x ε rec L F).2.2.2.2.2.2 s E n
  have iso {ψ} (p : IsPaired rec ψ j ι ρ) (i) := (p.choose_spec.2 i).2.1
  have ss {ψ ρ' m} {r : _ →* GL (Fin m) ℂ} (p : IsPaired rec ψ j ι ρ) (a : IsAttached ψ rec j ι ρ') (h : IsHolomorphic r) :
      Geometric (composite r ι ρ') ∧ Rest.WeilDeligneOperations₂.IsSemisimplification (composite r ι ρ) (composite r ι ρ') :=
    ((B.automorphic ρ').2 ⟨ψ, a⟩ m r ((hol L r).2 h)).imp_right fun q => ⟨q, fun g => (charpoly_iff _).2
      (((attached L R p).2 ρ' a).classes (φ := r) ⟨h.1.comp (Continuous.prodMk_left _), fun b c _ _ => ⟨r c, by rw [map_mul, map_mul, map_inv]⟩⟩)⟩
  refine ⟨automorphic L, fun ψ ψ' p => ?_, fun ψ p => ⟨(attached L R p).1, fun _ _ _ a h => (ss p a h).2⟩, fun ψ p => ?_, fun ψ m r χ p h => ?_, fun ψ p s' E' _ _ _ n' u hu => ?_⟩
  all_goals obtain ⟨⟨ρ', a⟩, same⟩ := attached L R p
  · refine (paired_iff L (same ρ' a) p a).trans (((B.unique ρ' ψ a).2 ψ').trans (and_iff_right_of_imp fun e i => ?_))
    obtain ⟨_, _, _, _, h, -⟩ := LiftsAlongModels.model L (iso p i)
    exact LiftsAlongModels.isobaric_univ L ((LiftsAlongModels.has_iff L h _).2 (e i))
  · filter_upwards [inertia L p, B.satake ρ' ψ a] with v un sa c w g o e
    refine ⟨un c w g o e, fun d => ⟨o, w, d, fun z => (congrArg (fun γ : Γ F => c (γ z)) (ρ.2 g)).trans (e z), fun i t u y f Φ th im _ => ?_⟩⟩
    obtain ⟨l, N, h⟩ := (((parameters L (iso p)).fin v).2 c o).1
    obtain ⟨-, -, ⟨b, _⟩, ⟨⟩, hb⟩ := sa c l N o h
    obtain rfl : (l w).right = g := AlgEquiv.ext fun z => c.injective ((h.galois w z).trans (e z).symm)
    have fix := fixed (isFin_conj b h) th im
    have ent := entry (isFin_conj b h) th im
    rw [show ((MulAut.conj (⟨b, 1⟩ : LGroup ℂ F E n)).toMonoidHom.comp l) w = _ from (hb w).symm] at fix ent
    exact ((same ρ' a).pow fix).symm.trans ent
  · exact (pair_iff ((automorphic L).2 ⟨ψ, p⟩ m r h) (ss p a h).1 (ss p a h).2 χ).trans (B.functorial ρ' ψ m r χ a ((hol L r).2 h))
  obtain ⟨σ', e', t⟩ := ((G ψ (iso p)).2.2.2 ℓ j ι ρ' a).transfer s' E' n' u hu
  obtain ⟨φ', ex⟩ := ((G ψ (iso p)).1 s' E' n' u hu).exist
  let σ : Admissible (PadicAlgCl ℓ) F E' n' := ⟨(ofComplex ι.symm.toRingHom).comp (u.comp ((toComplex ι.toRingHom).comp ρ.1)), fun g => (hu.1 _).trans (ρ.2 g)⟩
  have e (g) : toComplex ι.toRingHom (σ.1 g) = u (toComplex ι.toRingHom (ρ.1 g)) :=
    SemidirectProduct.ext (funext₂ fun _ _ => Units.ext (Matrix.ext fun _ _ => ι.apply_symm_apply _)) rfl
  have comp (m) (r : _ →* GL (Fin m) ℂ) : composite r ι σ = composite (r.comp u) ι ρ :=
    MonoidHom.ext fun g => congrArg (fun a => GeneralLinearGroup.map ι.symm.toRingHom (r a)) (e _)
  refine ⟨σ, e, fun j' φ => ?_⟩
  obtain ⟨φ₀, q⟩ := (automorphic (j := j') L).1 fun m r h => comp m r ▸ (automorphic L).2 ⟨ψ, p⟩ m _ (((cr s' E' n' u).1 hu.1).1.1 hu m r h)
  refine (paired_iff L (fun g i y fix => (charpoly_iff ι.toRingHom).1 ?_) q ((t j' φ').2 ((ex φ').2 fun _ => LiftsAlongModels.iso_refl _))).trans (t j' φ)
  show ((toComplex ι.toRingHom (σ'.1 g)).left i y).val.charpoly = ((toComplex ι.toRingHom (σ.1 g)).left i y).val.charpoly
  rw [e, e']
  refine (same ρ' a).classes (φ := fun b => (u b).left i y) ⟨continuous_pi_iff.1 (continuous_pi_iff.1 (hu.2.1.comp (Continuous.prodMk_left g)) i) y, fun b c k k' => ⟨(u c).left i y, ?_⟩⟩
  obtain ⟨z, hz⟩ : ∃ z, u c = ⟨z, 1⟩ := ⟨_, SemidirectProduct.ext rfl ((hu.1 c).trans k')⟩
  beta_reduce
  rw [map_mul, map_mul, map_inv, hz]
  exact congrArg (fun w => z i y * (u b).left i y * (z i w)⁻¹) (act_inv (by rwa [← k, ← hu.1] at fix))

end SectionsAndComplements.Close.Gq
