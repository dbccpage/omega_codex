import Gln.Results.AllFields.LGroups.ShapiroUnitarianTrick
import Gln.Results.AllFields.Covers.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Pointwise

noncomputable section
namespace SectionsAndComplements.Close.Gq.Other
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model FunctorialLifts
open Gr (IsGlobal IsParameter)
open AllSums (Rep Globalises Given mat)
open AllSums.Core (mat_coe)
open _root_.MainClauses.ArithmeticGeometry.Param (IsUnitaryRepOnSubgroup Iso)
open SatoTateMaximalCompact.SelfAdj (dg diagonalExp_val)
open CharactersWithLocalConditions (Fld Qb Gal)
open AutomorphicRepresentation (Fam)
open AutomorphicTensorProduct (Isob)
open LocalLanglandsTheory (Datum GQ SU2)
open Transfer (Grp)

variable {D : Datum} {pos : D.Z → ℝ} {k K : Fld} {F : Type} [Field F] {σ : k ≃+* F} {J : Qb ≃+* AlgebraicClosure F}
  {s m : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ} {φ : Grp D k →* LGroup ℂ F E n}

def inc (le : k ≤ K) : Grp D K →ₜ* Grp D k := ⟨Subgroup.inclusion (Subgroup.comap_mono (CharactersWithLocalConditions.Gal_anti le)), continuous_subtype_val.subtype_mk _⟩

section
variable (galois : ∀ z y, (φ z).right (J y) = J (D.gal z y))
include galois

theorem right_eq (lies : ∀ a : k, J a = algebraMap F _ (σ a)) (z) : (φ z).right = galOf lies ⟨D.gal z, z.2⟩ :=
  AlgEquiv.ext (J.surjective.forall.2 fun y => (galois z y).trans (galOf_apply lies ⟨_, z.2⟩ y).symm)

theorem onto (lies : ∀ a : k, J a = algebraMap F _ (σ a)) (g) : ∃ z, (φ z).right = g := by
  obtain ⟨⟨u, p⟩, rfl⟩ := (galOf lies).surjective g
  obtain ⟨z, rfl⟩ := D.onto u
  exact ⟨⟨z, p⟩, right_eq galois lies _⟩

variable {i} {t : Emb F (E i)} {τ : K ≃+* E i} (fit : ∀ y, t (τ y) = J y)
include fit

theorem fix_iff (z) : act (φ z).right t = t ↔ z.val ∈ (Gal K).comap D.gal :=
  AlgHom.ext_iff.trans (τ.surjective.forall.trans (.trans (forall_congr' fun y => show (φ z).right (t (τ y)) = t (τ y) ↔ _ by rw [fit, galois, J.injective.eq_iff]) mem_gal.symm))

theorem exists_entry (c : Continuous fun z => (φ z).left) (le : k ≤ K) : ∃ ρ : Rep D K (n i), ∀ z, ρ z = (φ (inc le z)).left i t :=
  ⟨⟨.mk' (fun z => (φ (inc le z)).left i t) fun a b => by
    have := (fix_iff galois fit (inc le a)⁻¹).2 (inv_mem a.2)
    rw [map_inv] at this
    rw [map_mul, map_mul]
    exact congrArg (fun y => (φ (inc le a)).left i t * (φ (inc le b)).left i y) this,
    (continuous_pi_iff.1 (continuous_pi_iff.1 c i) t).comp (inc le).continuous⟩, fun _ => rfl⟩
end

theorem polar {ρ : Rep D K m} {x : Fin m → ℝ} {U : D.Z → Matrix (Fin m) (Fin m) ℂ} (o : IsUnitaryRepOnSubgroup ((Gal K).comap D.gal) U) (c : ∀ g a b, x a ≠ x b → U g a b = 0)
    (j : Iso (mat ρ) fun g => of fun a b => exp (x a * pos g : ℝ) * U g a b) : ∃ T, ∀ z : Grp D K, IsPolar x (pos z) (T⁻¹ * ρ z * T) := by
  obtain ⟨X, Y, p, q, e⟩ := j
  have u (z : Grp D K) : U z ∈ unitaryGroup (Fin m) ℂ := mem_unitaryGroup_iff'.2 (o.unitary _ z.2)
  refine ⟨⟨X, Y, p, q⟩, fun z => ⟨Unitary.toUnits ⟨_, u z⟩, u z, fun y => Units.ext ?_, Units.ext ?_⟩⟩
  · show diagonal _ * U z = U z * diagonal _
    ext a b
    rw [diagonal_mul, mul_diagonal]
    by_cases h : x a = x b
    · rw [h, mul_comm]
    · rw [c _ _ _ h, mul_zero, zero_mul]
  · show Y * (ρ z).val * X = diagonal _ * U z
    rw [← mat_coe, mul_assoc, e, ← mul_assoc, q, one_mul]
    ext a b
    rw [diagonal_mul, mul_comm (pos z : ℂ), ← ofReal_mul]
    rfl

theorem IsPolar.unitary {c : ℂ} {A : GL (Fin m) ℂ} (h : IsPolar 0 c A) : A.val ∈ unitaryGroup (Fin m) ℂ := by
  obtain ⟨U, u, -, rfl⟩ := h
  simpa [diagonalExp_val] using u

theorem exists_unitary (ρ : Rep D K m) (u : ∀ z, (ρ z).val ∈ unitaryGroup (Fin m) ℂ) : ∃ r : Param.Rep D K m, Iso (mat ρ) (Param.mat r) :=
  ⟨⟨((Units.coeHom _).comp ρ.toMonoidHom).codRestrict _ u, (Units.continuous_val.comp ρ.continuous).subtype_mk _⟩, AllSums.Polar.iso_of_eq fun _ => rfl⟩

variable [NumberField k] (G : Given D pos)

include G in
theorem restrict (le : k ≤ K) {ρ : Rep D k m} (h : IsSemisimple ρ.toMonoidHom) : IsSemisimple (ρ.comp (inc le)).toMonoidHom := fun W st => by
  obtain ⟨_, c⟩ := (G.2.2.2.2 k).1
  have p := (G.1.1 _ _ (Fin m) _ _ _ G.2.2.2.1.add (c.polar m ρ h)).restrict _ (Subgroup.comap_mono (CharactersWithLocalConditions.Gal_anti le))
  have q := (G.1.1 (Grp D K) _ (Fin m) ⊤ (fun g => pos g) _ (fun a b => G.2.2.2.1.add a b) p).semisimple m ((ρ.comp (inc le)).toMonoidHom.comp (Subgroup.subtype ⊤))
    (AllSums.Polar.iso_of_eq fun g => (mat_coe ρ (inc le g)).symm)
  obtain ⟨W', st', e⟩ := q W fun g => st g
  exact ⟨W', fun g => st' ⟨g, trivial⟩, e⟩

variable [∀ i, NumberField (E i)] {ψ : ∀ i, Fam (E i) (n i)} (g : IsGlobal J ψ φ)
include g

omit [NumberField k] in
theorem global_entry [NumberField K] {i} {t : Emb F (E i)} {τ : K ≃+* E i} (fit : ∀ y, t (τ y) = J y) :
    ∃ ρ : Rep D K (n i), Globalises τ ρ (ψ i) ∧ ∀ (z : Grp D k) h, ρ ⟨z, h⟩ = (φ z).left i t :=
  let ⟨_, ⟨ρ, e, p⟩, q⟩ := g.entry i t K τ fit
  ⟨ρ, p, fun z _ => (congrFun e _).trans (q _ z rfl)⟩

include G
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc in
theorem satake {K : Fin s → Fld} [∀ i, NumberField (K i)] {τ : ∀ i, K i ≃+* E i} {Φ} (h : IsChart (n := n) σ J τ Φ) {A} (a : ∀ i, Has (τ i) (ψ i) (A i)) :
    ∀ᶠ v in cofinite, ∀ p x (l : WW k (ptV k v).P × SU2 →* Grp D k), D.prime p x = (ptV k v).P → (∀ w, l w = D.loc p x w.1 w.2 ∧ D.gal (l w) = w.1) →
      ∀ w, deg k (ptV k v).P w.1 = -1 → LawsOfLifts.IsSatake h.le A v (Φ.symm (φ (l w))) := by
  filter_upwards [LawsOfLifts.satake_of_character h.le A (n := n)] with v H p x l e hl
  refine H (Φ.symm.toMonoidHom.comp (φ.comp l)) (fun w => .trans (AlgEquiv.ext fun y => J.injective ((h.right (Φ.symm (φ (l w))) y).symm.trans ?_)) (hl w).2) fun w i ⟨u, mem⟩ fix => ?_
  · rw [Φ.apply_symm_apply, g.galois]
  obtain ⟨y, rfl⟩ := D.onto u
  have fit : ∀ b, h.chart.emb i (1 : Gal k) (τ i b) = J b := h.chart.emb_apply i 1
  generalize h.chart.emb i (1 : Gal k) = t at fit
  obtain ⟨ρ, ⟨A', a', par⟩, en⟩ := global_entry g fit
  obtain rfl := LiftsAlongModels.has_unique (a i) a'
  have fit' (b) : act (φ ⟨y, mem⟩).right t (τ i b) = J (D.gal y b) := (congrArg _ (fit b)).trans (g.galois _ _)
  have st : act (φ (l w)).right⁻¹ (act (φ ⟨y, mem⟩).right t) = act (φ ⟨y, mem⟩).right t := AlgHom.ext ((τ i).surjective.forall.2 fun b => (φ (l w)).right.symm_apply_eq.2 (by
    rw [fit', g.galois, (hl w).2]
    exact (fit' b).trans (congrArg J ((D.gal y).symm_apply_eq.1 (mem_gal.1 fix b)).symm)))
  have e' : D.prime p (x * y) = (D.gal y)⁻¹ • (ptV k v).P := by rw [← e, LocalLanglandsTheory.WeilAux.prime_eq, LocalLanglandsTheory.WeilAux.prime_eq, map_mul, _root_.mul_inv_rev, mul_smul]
  have mx := (LocalLanglandsTheory.WeilAux.prime_max D p (x * y)).1
  have o : Ov (ptV k v) (ptP (K i) inferInstance _ mx) (D.gal y)⁻¹ := ⟨h.le i, inv_mem mem, e'⟩
  have c := G.2.1 D (K i) _ _ ρ par p (x * y) w.2 mx _ ((o.eqW weil).ge ⟨(o.memW weil).2 (by simp [mul_assoc]), fix⟩)
  have lc : D.loc p (x * y) ((D.gal y)⁻¹ * w.1 * D.gal y) w.2 = ((⟨y, mem⟩ : Grp D k)⁻¹ * l w * ⟨y, mem⟩).val := by
    show _ = y⁻¹ * l w * y
    simp [(hl w).1, Datum.loc, mul_assoc]
  have mem' : ((⟨y, mem⟩ : Grp D k)⁻¹ * l w * ⟨y, mem⟩).val ∈ (Gal (K i)).comap D.gal := show D.gal (y⁻¹ * l w * y) ∈ Gal (K i) by rwa [map_mul, map_mul, map_inv, (hl w).2]
  rw [lc, mat_coe ρ ⟨_, mem'⟩, en, map_mul, map_mul, map_inv, entry, st, Units.val_mul, Units.val_mul, trace_units_conj', e'] at c
  refine .trans (congrArg (·.val.trace) ((h.left (Φ.symm (φ (l w))) i ⟨_, mem⟩ _ fit').symm.trans ?_)) c
  rw [Φ.apply_symm_apply]

end SectionsAndComplements.Close.Gq.Other
