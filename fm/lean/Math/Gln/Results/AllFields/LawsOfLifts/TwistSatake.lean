import Gln.Results.AllFields.LawsOfLifts.Powers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical Pointwise

noncomputable section
namespace SectionsAndComplements.Close.LawsOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.FunctorialOperations MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob dualI twI satI)
namespace Tw
open PowerSums

def scalarUnit (n : ℕ) : ℂˣ →* GL (Fin n) ℂ := Units.map (algebraMap ℂ (LocalLanglandsTheory.Mat n)).toMonoidHom
theorem scalar_val (n : ℕ) (z : ℂˣ) : (scalarUnit n z).val = (z : ℂ) • 1 := Algebra.algebraMap_eq_smul_one _

theorem roots_smul {n : ℕ} (c : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) : (c • M).charpoly.roots = M.charpoly.roots.map (· * c) := roots_iff.2 fun j => by
  rw [_root_.smul_pow, trace_smul, roots_iff.1 rfl, Multiset.map_map, smul_eq_mul, mul_comm, ← Multiset.sum_map_mul_right]
  exact congrArg _ (Multiset.map_congr rfl fun a _ => (mul_pow ..).symm)

theorem roots_sum {G : Type} [Group G] {m c : ℕ} {r : G →* GL (Fin m) ℂ} {p : Fin c → ℕ} {a : ∀ j, G →* GL (Fin (p j)) ℂ} (sum : IsSumOf r a) {z : G} {y : Fin c → ℂ}
    (h : ∀ j, (a j z).val = y j • 1) (g) : (r (z * g)).val.charpoly.roots = ∑ j, (a j g).val.charpoly.roots.map (· * y j) := by
  rw [sum, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun _ _ => (charpoly_monic _).ne_zero)]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul, Units.val_mul, h, smul_one_mul, roots_smul]

variable {k K : Fld} [NumberField k] [NumberField K]

abbrev value (η : Hecke k) (v : AutomorphicTensorProduct.Pl k) : ℂˣ := η.loc v (SymplecticTransfer.unif v)

theorem eventually_satake_heckeCharacter (η : Hecke k) : ∀ᶠ v in cofinite, satI (isobaricOfHecke η) v = {(value η v : ℂ)} := (Chars.unr_ae compatibilityPrerequisites_holds.inn.glob η).mono fun v ⟨z, e⟩ =>
  (Chars.satake_isobaricOfHecke compatibilityPrerequisites_holds.inn.glob η v e).2.trans (congrArg _ ((BaseChangeAndInduction.SupportCharacterSeparation.nu_unif (x := ptV k v) z).symm.trans (congrArg Units.val (DFunLike.congr_fun e.symm _))))

theorem sat_sum {c : ℕ} (ζ : Fin c → Hecke k) (X : Fin c → Isob k) : ∀ᶠ v in cofinite, satI (∑ j, twI (ζ j) (X j)) v = ∑ j, (satI (X j) v).map (· * (value (ζ j) v : ℂ)) :=
  (eventually_all.2 fun j => BaseChangeAndInduction.ae_tw compatibilityPrerequisites_holds.inn.glob (X j) (ζ j)).mono fun _ e => (satake_isobaric_finset_sum ..).trans (Finset.sum_congr rfl fun j _ => e j)

theorem rank_tw (η : Hecke k) (A : Isob k) : AutomorphicTensorProduct.rank (twI η A) = AutomorphicTensorProduct.rank A := congrArg Multiset.sum (Multiset.map_map ..)

theorem abs_sum {s : ℕ} (d : Fin s → ℤ) (z : Fin s → ℂ) : (Hecke.abs k (∑ i, d i * z i)).χ = ∏ i, (Hecke.abs k (z i)).χ ^ d i := MonoidHom.ext fun x => Units.ext (by
  rw [MonoidHom.finsetProd_apply, Units.coe_prod]
  refine (cpow_def_of_ne_zero (idelicNorm_ne_zero x) _).trans ?_
  rw [Finset.mul_sum, exp_sum]
  exact Finset.prod_congr rfl fun i _ => (cpow_def_of_ne_zero (idelicNorm_ne_zero x) _).symm.trans ((cpow_int_mul ..).trans (Units.val_zpow_eq_zpow_val ((Hecke.abs k (z i)).χ x) _).symm))

theorem sat_abs (z : ℂ) (v) : satI (isobaricOfHecke (Hecke.abs k z)) v = {(SymplecticTransfer.qv v : ℂ) ^ (-z)} := by
  have e := (LFunctionPoles.sat_normPower compatibilityPrerequisites_holds.inn.glob z v).2
  rw [Cusp.twAbs_eq, Hecke.one_tw] at e
  exact (Multiset.singleton_bind ..).trans e

omit [NumberField k] [NumberField K] in
theorem inv_one_smul (t : Emb k K) : (1 : Gal k)⁻¹ • t = t := inv_smul_eq_iff.2 (one_smul _ t).symm

theorem placeBelow_eq_of_prime_eq_smul (h : k ≤ K) {v w} {t : Gal k} (e : (ptV K w).P = (t : GQ)⁻¹ • (ptV k v).P) : AutomorphicTensorProduct.und h w = v := by
  have o : WeilDeligneTheory.Ov (ptV k v) (ptV K w) (t : GQ)⁻¹ := ⟨h, inv_mem t.2, e⟩
  refine BaseChangeAndInduction.placeUnder_eq_iff_comap₂.2 (o.mid.ov.symm.trans ?_)
  rw [show w.asIdeal = _ from (ptV K w).ov.symm]
  exact Ideal.ext fun _ => Iff.rfl

variable {s : ℕ} {E : Fin s → Fld} [∀ i, NumberField (E i)] {n : Fin s → ℕ} (h : ∀ i, k ≤ E i)

theorem ae_over {Q : ∀ i, AutomorphicTensorProduct.Pl (E i) → Prop} (q : ∀ i, ∀ᶠ w in cofinite, Q i w) : ∀ᶠ v in cofinite, ∀ i w, AutomorphicTensorProduct.und (h i) w = v → Q i w :=
  eventually_all.2 fun i => BaseChangeAndInduction.ev_ov'.1 (q i)

theorem constant {A B : ∀ i, Isob (E i)} {v} {a : ComplexLGroup k E n} (sa : IsSatake h A v a) (z : Fin s → ℂˣ) (e : ∀ i w, AutomorphicTensorProduct.und (h i) w = v → satI (B i) w = {(z i : ℂ) ^ AutomorphicTensorProduct.fd (h i) w}) :
    IsSatake (n := fun _ => 1) h B v ⟨fun i _ => scalarUnit 1 (z i), a.right⟩ := by
  have pow (j : ℕ) (i t) : ((⟨fun i _ => scalarUnit 1 (z i), a.right⟩ : ComplexLGroup k E fun _ => 1) ^ j).left i t = scalarUnit 1 (z i ^ j) := by
    induction j generalizing t with
    | zero => exact (map_one (scalarUnit 1)).symm
    | succ j ih =>
      rw [pow_succ', pow_succ', map_mul, ← ih (a.right⁻¹ • t)]
      rfl
  refine ⟨sa.1, sa.2.1, fun i t w o => ?_⟩
  rw [pow, scalar_val, e i w (placeBelow_eq_of_prime_eq_smul _ o)]
  exact (congrArg _ Polynomial.map_id.symm).trans (LFunctionPoles.roots_scalar (.id ℂ) _)

theorem scale (A : ∀ i, Isob (E i)) (η : ∀ i, Hecke (E i)) : ∀ᶠ v in cofinite, ∀ (a : ComplexLGroup k E n) (b : ComplexLGroup k E fun _ => 1) (x : ComplexDualGroup k E n), IsSatake h A v a →
    IsSatake h (fun i => isobaricOfHecke (η i)) v b → b.right = a.right → (∀ i t, (x i t).val = (b.left i t).val.det • 1) → IsSatake h (fun i => twI (η i) (A i)) v (⟨x, 1⟩ * a) := by
  filter_upwards [ae_over h fun i => (BaseChangeAndInduction.ae_tw compatibilityPrerequisites_holds.inn.glob (A i) (η i)).and (eventually_satake_heckeCharacter (η i))] with v e a b x sa sb right val
  have r : (⟨x, 1⟩ * a : ComplexLGroup k E n).right = a.right := one_mul _
  have l (i t) : ((⟨x, 1⟩ * a : ComplexLGroup k E n).left i t).val = (b.left i t).val.det • (a.left i t).val := by
    show (x i t).val * (a.left i ((1 : Gal k)⁻¹ • t)).val = _
    rw [val, smul_one_mul, inv_one_smul]
  generalize (⟨x, 1⟩ * a : ComplexLGroup k E n) = c at r l
  have pow (j : ℕ) (i t) : ((c ^ j).left i t).val = ((b ^ j).left i t).val.det • ((a ^ j).left i t).val := by
    induction j generalizing t with
    | zero => exact ((congrArg (· • _) det_one).trans (one_smul ..)).symm
    | succ j ih =>
      rw [pow_succ', pow_succ', pow_succ']
      show (c.left i t).val * ((c ^ j).left i (c.right⁻¹ • t)).val = ((b.left i t).val * ((b ^ j).left i (b.right⁻¹ • t)).val).det • ((a.left i t).val * ((a ^ j).left i (a.right⁻¹ • t)).val)
      rw [l, ih, r, right, det_mul, smul_mul_smul_comm]
  refine ⟨r ▸ sa.1, r ▸ sa.2.1, fun i t w o => ?_⟩
  rw [pow, roots_smul, det_eq_prod_roots_charpoly, sa.2.2 i t w o, sb.2.2 i t w o, (e i w (placeBelow_eq_of_prime_eq_smul _ o)).1, (e i w (placeBelow_eq_of_prime_eq_smul _ o)).2, Multiset.prod_singleton]

end Tw
end SectionsAndComplements.Close.LawsOfLifts
