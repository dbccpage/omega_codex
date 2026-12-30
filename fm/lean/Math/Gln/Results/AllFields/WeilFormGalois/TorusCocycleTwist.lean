import Gln.Results.Clauses.GaloisRepresentations.LGroup.GeometricMatrixCoefficients
import Gln.Results.Clauses.GaloisRepresentations.LGroup.ParameterExtension
import Gln.Results.Clauses.AutomorphicForms.Functoriality.CompactForm
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.BrauerNesbitt
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.SemisimpleDecomposition

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix

noncomputable section
namespace SectionsAndComplements.Close.Gr.Realise
open MainClauses.ArithmeticGeometry

theorem representatives (U X : Type) [Group U] [MulAction U X] : ∃ (o : X → X) (s : X → U), (∀ x, s x • o x = x) ∧ ∀ (u : U) x, o (u • x) = o x := by
  choose s hs using fun x : X => (MulAction.orbitRel U X).symm (Quotient.mk_out (s := MulAction.orbitRel U X) x)
  exact ⟨_, s, hs, fun u x => congrArg Quotient.out (Quotient.sound ⟨u, rfl⟩)⟩

variable {G X A : Type} [Group G] [MulAction G X] [Group A] {H : Subgroup G} {m : ℕ}

theorem shapiro (st : ∀ g (x : X), g • x = x ↔ g ∈ H) (c : X → G → A) (mul : ∀ x, ∀ h ∈ H, ∀ h' ∈ H, c x (h * h') = c x h * c x h') (mv : ∀ g x, ∀ h ∈ H, c (g • x) (g * h * g⁻¹) = c x h) :
    ∃ C : G → X → A, (∀ g g' x, C (g * g') x = C g x * C g' (g⁻¹ • x)) ∧ ∀ h ∈ H, ∀ x, C h x = c x h := by
  obtain ⟨o, s, hs, ho⟩ := representatives G X
  have mem (g x) : (s x)⁻¹ * g * s (g⁻¹ • x) ∈ H := (st _ (o x)).1 (by rw [mul_smul, mul_smul, inv_smul_eq_iff, hs, ← ho g⁻¹, hs, smul_inv_smul])
  refine ⟨fun g x => c (o x) ((s x)⁻¹ * g * s (g⁻¹ • x)), fun g g' x => ?_, fun h k x => ?_⟩
  · beta_reduce
    rw [ho, ← mul _ _ (mem g x) _ (mem g' _), _root_.mul_inv_rev, mul_smul]
    congr 1
    group
  · refine (mv (s x) _ _ (mem h x)).symm.trans ?_
    rw [hs, (st _ x).2 (inv_mem k)]
    congr 1
    group

theorem coboundary {C : G → X → A} (co : ∀ g g' x, C (g * g') x = C g x * C g' (g⁻¹ • x)) (U : Subgroup G) (one : ∀ h ∈ U, ∀ x, h • x = x → C h x = 1) :
    ∃ B : X → A, ∀ u ∈ U, ∀ x, C u x * B (u⁻¹ • x) = B x := by
  obtain ⟨o, s, hs, ho⟩ := representatives U X
  replace hs (x) : (s x).1 • o x = x := hs x
  refine ⟨fun x => C (s x) x, fun u k x => ?_⟩
  have e : o (u⁻¹ • x) = o x := ho ⟨_, inv_mem k⟩ x
  beta_reduce
  rw [← co, ← mul_inv_cancel_left (s x).1 (u * _), co, inv_smul_eq_iff.2 (hs x).symm, one _ (mul_mem (inv_mem (s x).2) (mul_mem k (s _).2)), mul_one]
  rw [mul_smul, mul_smul, inv_smul_eq_iff, hs, ← e, hs, smul_inv_smul]

theorem exists_mul_eq_mul_diagonal {τ : G →* GL (Fin m) ℂ} (ss : IsSemisimple τ) (comm : ∀ g g', τ (g * g') = τ (g' * g)) :
    ∃ (P : GL (Fin m) ℂ) (χ : Fin m → G →* ℂˣ), ∀ g, (P⁻¹ * τ g * P).val = diagonal fun p => (χ p g : ℂ) := by
  obtain ⟨k, d, D, a, e, irr⟩ := IsobaricReciprocityDirectSums.st_decompose _ _ _ _ ss
  have val (i g) : (a i g).val = D.p i * (τ g).val * D.s i := by rw [(e g i).1, Matrix.mul_assoc, D.one, Matrix.mul_one]
  choose z hz using fun i g => FunctorialOperations.schur (irr i) (a i g).val fun g' => by rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, val, val, comm]
  let b : Fin m ≃ Σ i, Fin (d i) := (Fintype.equivFinOfCardEq (by simpa using (IsobaricReciprocityDirectSums.st_charpoly _ _ _ _ D).1)).symm
  let P : Matrix (Fin m) (Fin m) ℂ := of fun x p => D.s (b p).1 x (b p).2
  let Q : Matrix (Fin m) (Fin m) ℂ := of fun p x => D.p (b p).1 (b p).2 x
  have one : P * Q = 1 := D.sum ▸ Matrix.ext fun x y => by
    rw [Matrix.sum_apply]
    exact (b.sum_comp fun t => D.s t.1 x t.2 * D.p t.1 t.2 y).trans (Fintype.sum_sigma _)
  let T : GL (Fin m) ℂ := ⟨P, Q, one, mul_eq_one_comm.1 one⟩
  have dg (g) : (T⁻¹ * τ g * T).val = diagonal fun p => z (b p).1 g := by
    rw [mul_assoc, Units.val_mul, Units.inv_mul_eq_iff_eq_mul]
    refine Matrix.ext fun x p => (congrFun₂ (e g (b p).1).2 x (b p).2).trans ?_
    beta_reduce
    rw [hz, mul_diagonal, Matrix.mul_smul, Matrix.mul_one, mul_comm]
    rfl
  have en (p g) : z (b p).1 g = (T⁻¹ * τ g * T).val p p := by rw [dg, diagonal_apply_eq]
  refine ⟨T, fun p => MonoidHom.toHomUnits ⟨⟨z (b p).1, by simp [en]⟩, fun g g' => ?_⟩, dg⟩
  show z (b p).1 (g * g') = z (b p).1 g * z (b p).1 g'
  rw [en, show T⁻¹ * τ (g * g') * T = T⁻¹ * τ g * T * (T⁻¹ * τ g' * T) by rw [map_mul]; group, Units.val_mul, dg, dg, diagonal_mul_diagonal, diagonal_apply_eq]

def torus [Fintype X] (l : Fin m → X → ℤ) : (X → ℂˣ) →* GL (Fin m) ℂ :=
  MonoidHom.toHomUnits ⟨⟨fun t => diagonal fun p => (∏ x, t x ^ l p x : ℂˣ), by simp⟩, fun a b => by simp [mul_zpow, Finset.prod_mul_distrib]⟩

theorem twist [Fintype X] [Nonempty X] (st : ∀ g (x : X), g • x = x ↔ g ∈ H) (c : X → G → ℂˣ) (mul : ∀ x, ∀ h ∈ H, ∀ h' ∈ H, c x (h * h') = c x h * c x h')
    (mv : ∀ g x, ∀ h ∈ H, c (g • x) (g * h * g⁻¹) = c x h) {r : G →* GL (Fin m) ℂ} (ss : IsSemisimple r) (P : GL (Fin m) ℂ) (l : Fin m → X → ℤ)
    (eq : ∀ g p q, (P⁻¹ * r g * P).val p q ≠ 0 → ∀ x, l p (g • x) = l q x) : ∃ T : G →* GL (Fin m) ℂ, IsSemisimple T ∧ (∀ h ∈ H, T h = P * torus l (c · h) * P⁻¹ * r h) ∧
      ∀ U : Subgroup G, (∀ h ∈ U, h ∈ H → ∀ x, c x h = 1) → ∀ u ∈ U, (T u).val.charpoly = (r u).val.charpoly := by
  obtain ⟨C, co, ext⟩ := shapiro st c mul mv
  let D := (MulAut.conj P).toMonoidHom.comp (torus l)
  have hD (t) : D t = P * torus l t * P⁻¹ := rfl
  have key (g t) : D (fun x => t (g⁻¹ • x)) * r g = r g * D t := by
    have : torus l (fun x => t (g⁻¹ • x)) * (P⁻¹ * r g * P) = P⁻¹ * r g * P * torus l t := Units.ext (Matrix.ext fun p q => by
      refine (diagonal_mul ..).trans (.trans ?_ (mul_diagonal ..).symm)
      by_cases z : (P⁻¹ * r g * P).val p q = 0
      · rw [z, mul_zero, zero_mul]
      · rw [mul_comm, ← Equiv.prod_comp (MulAction.toPerm g)]
        simp only [MulAction.toPerm_apply, inv_smul_smul, eq g p q z])
    rw [hD, hD, eq_mul_inv_of_mul_eq this]
    group
  let T : G →* GL (Fin m) ℂ := .mk' (fun g => D (C g) * r g) fun g g' => by
    rw [show C (g * g') = C g * fun x => C g' (g⁻¹ • x) from funext (co g g'), map_mul, map_mul, mul_assoc, ← mul_assoc _ (r g), key, mul_assoc, mul_assoc]
  have on (h) (k : h ∈ H) : T h = P * torus l (c · h) * P⁻¹ * r h := congrArg (D · * r h) (funext (ext h k))
  refine ⟨T, ?_, on, fun U u g k => ?_⟩
  · have : H.subtype.range.FiniteIndex := by
      rw [H.range_subtype, show H = MulAction.stabilizer G (Classical.arbitrary X) from Subgroup.ext fun g => (st g _).symm]
      have := Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer G (Classical.arbitrary X))
      exact Subgroup.finiteIndex_of_finite_quotient
    have s := System.Clifford.isSemisimple_comp H.subtype ss
    let γ (p) : H →* ℂˣ := .mk' (fun h => ∏ x, c x h ^ l p x) fun a b => by simp only [Subgroup.coe_mul, mul _ _ a.2 _ b.2, mul_zpow, Finset.prod_mul_distrib]
    let R (p) : H →* GL (Fin m) ℂ := MonoidHom.toHomUnits ⟨⟨fun h => (γ p h : ℂ) • (r h).val, by
      rw [map_one, Subgroup.coe_one, map_one, Units.val_one, Units.val_one, one_smul]⟩, fun a b => by
      simp only [map_mul, Subgroup.coe_mul, Units.val_mul, mul_smul_mul_comm]⟩
    have hR (p h) : (R p h).val = (γ p h : ℂ) • (r.comp H.subtype h).val := rfl
    refine LGroupGaloisRepresentations.Extend.isSemisimple (res := H.subtype) (LGroupGaloisRepresentations.Coef.semisimple_of_span fun a b => ?_)
    have e : (fun h : H => (T.comp H.subtype h).val a b) = ∑ k, ∑ p, (P.val a p * P⁻¹.val p k) • fun h => (R p h).val k b := funext fun h => by
      refine (congrArg (fun y : GL (Fin m) ℂ => y.val a b) (on h h.2)).trans ?_
      show (P.val * diagonal (fun p => (γ p h : ℂ)) * P⁻¹.val * (r.comp H.subtype h).val) a b = _
      simp only [Finset.sum_apply, Pi.smul_apply, hR, Matrix.smul_apply, smul_eq_mul]
      rw [mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ => by rw [mul_diagonal]; ring
    rw [e]
    refine sum_mem fun k _ => sum_mem fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, R p, k, b, ?_, fun _ => rfl⟩)
    simpa only [IsSemisimple, hR, smul_mulVec, Submodule.smul_mem_iff _ (γ p _).ne_zero] using s
  · obtain ⟨B, hB⟩ := coboundary co U fun h a x f => (ext h ((st h x).1 f) x).trans (u h a ((st h x).1 f) x)
    have : T g = D B * r g * (D B)⁻¹ := eq_mul_inv_of_mul_eq (by
      rw [show T g = D (C g) * r g from rfl, mul_assoc, ← key, ← mul_assoc, ← map_mul]
      exact congrArg (D · * r g) (funext (hB g k)))
    rw [this, Units.val_mul, Units.val_mul, coe_units_inv, charpoly_units_conj]

end SectionsAndComplements.Close.Gr.Realise
