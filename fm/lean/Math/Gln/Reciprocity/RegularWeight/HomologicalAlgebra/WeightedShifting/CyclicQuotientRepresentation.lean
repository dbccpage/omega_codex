import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.HeckeActionStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.CoboundaryAntisymmetrisation
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.MultilinearCocycle
section
noncomputable section
namespace WeightedShifting
namespace GeometricSumLeftMulRep

theorem root_pow_eq_one (S : Type) [CommRing S] (n : ℕ) :
    (AdjoinRoot.root (∑ i ∈ Finset.range n, Polynomial.X ^ i : Polynomial S)) ^ n = 1 := by
  have h0 : (∑ i ∈ Finset.range n,
      (AdjoinRoot.root (∑ i ∈ Finset.range n, Polynomial.X ^ i : Polynomial S)) ^ i) = 0 := by
    have := AdjoinRoot.eval₂_root (∑ i ∈ Finset.range n, Polynomial.X ^ i : Polynomial S)
    simpa [Polynomial.eval₂_finsetSum] using this
  have h1 := geom_sum_mul (AdjoinRoot.root (∑ i ∈ Finset.range n, Polynomial.X ^ i : Polynomial S)) n
  rw [h0, zero_mul] at h1
  exact (sub_eq_zero.mp h1.symm)

theorem root_pow_val_add (S : Type) [CommRing S] (n : ℕ) [NeZero n] (a b : ZMod n) :
    (AdjoinRoot.root (∑ i ∈ Finset.range n, Polynomial.X ^ i : Polynomial S)) ^ (a + b).val =
      (AdjoinRoot.root (∑ i ∈ Finset.range n, Polynomial.X ^ i : Polynomial S)) ^ a.val *
      (AdjoinRoot.root (∑ i ∈ Finset.range n, Polynomial.X ^ i : Polynomial S)) ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) n]
  rw [pow_add, pow_mul, root_pow_eq_one, one_pow, mul_one]

def leftMulRep (S Γ : Type) [CommRing S] [Group Γ] (p k : ℕ) (lam : Γ →* Multiplicative (ZMod (p ^ k))) (hp : 0 < p) :
    Representation S Γ (ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) :=
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne'⟩
  { toFun := fun γ => LinearMap.mulLeft S (AdjoinRoot.root _ ^ (Multiplicative.toAdd (lam γ)).val)
    map_one' := by
      ext x
      simp
    map_mul' := by
      intro g h
      ext x
      simp only [map_mul, toAdd_mul, LinearMap.mulLeft_apply, Module.End.mul_apply]
      rw [root_pow_val_add, mul_assoc] }

end GeometricSumLeftMulRep

theorem aRepEx_holds : ARepEx := by
  intro S Γ _ _ p k lam hp
  exact ⟨GeometricSumLeftMulRep.leftMulRep S Γ p k lam hp, fun γ x => rfl⟩
end WeightedShifting

end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level Fn)
open AutomorphicCohomology (coefficientCohomology coefficientModule)
noncomputable section
namespace WeightedShifting
namespace AnnihilationUnderIso
theorem kills_of_iso {T : Type} [CommRing T] {X Y : ModuleCat T} (F : X ⟶ Y) [IsIso F] (I : Ideal T)
    (h : Kills I Y) : Kills I X := by
  intro t ht x
  have h1 : F.hom (t • x) = 0 := by rw [map_smul]; exact h t ht _
  have h2 := congrArg (fun f => f.hom (t • x)) (IsIso.hom_inv_id F)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at h2
  rw [← h2, h1, map_zero]
theorem kills_of_equiv {T X Y : Type} [CommRing T] [AddCommGroup X] [Module T X] [AddCommGroup Y] [Module T Y]
    (e : X ≃ₗ[T] Y) (I : Ideal T) (h : Kills I X) : Kills I Y := by
  intro t ht x
  have h1 : e (t • e.symm x) = 0 := by rw [h t ht, map_zero]
  rwa [map_smul, LinearEquiv.apply_symm_apply] at h1
theorem isIso_rep {T Γ : Type} [CommRing T] [Group Γ] {A B : Rep T Γ} (r : A ⟶ B) (hr : Function.Bijective r.hom) :
    IsIso r := by
  have : IsIso ((forget (Rep T Γ)).map r) := (isIso_iff_bijective _).2 hr
  exact isIso_of_reflects_iso r (forget _)
theorem via_fn {S T 𝒢 Λ N : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] [CommRing Λ] [AddCommGroup N]
    [Module S N] {L : Level S 𝒢} (a : L.Act T) (φ : Λ → S) (h : Via φ N) :
    Via (fun c => algebraMap S T (φ c)) (Fn a N) := by
  have key : ∀ (s : S) (f : Fn a N), algebraMap S T s • f = s • f := fun s f => algebraMap_smul T s f
  refine ⟨fun f => ?_, fun c d f => ⟨?_, ?_⟩⟩
  · show algebraMap S T (φ 1) • f = f
    rw [key]; exact ArithmeticGroupCohomology.Fn.ext fun g => h.1 (f.val g)
  · show algebraMap S T (φ (c + d)) • f = algebraMap S T (φ c) • f + algebraMap S T (φ d) • f
    rw [key, key, key]; exact ArithmeticGroupCohomology.Fn.ext fun g => (h.2 c d (f.val g)).1
  · show algebraMap S T (φ (c * d)) • f = algebraMap S T (φ c) • algebraMap S T (φ d) • f
    rw [key, key, key]; exact ArithmeticGroupCohomology.Fn.ext fun g => (h.2 c d (f.val g)).2
end AnnihilationUnderIso
theorem faceKill_holds (hRS : ResSec) (hCmp : Cmp) (hGK : ExtensionCohomologyNilpotence) (hAlt : AltCoh) : FaceKill := by
  intro S T Λ ΓP ΓM 𝔊 𝔓 𝔐 N _ _ _ _ _ _ _ _ _ _ _ π ιP ιM j pr K a o aM p k R y φ I n hp hpk hφ hj hK ho hoM hy
    hPar hkill
  obtain ⟨a', ha', hres⟩ := hRS S T ΓP 𝔊 𝔓 K a j ιP o hj ho
  obtain ⟨r, e, -, -, -, hbij⟩ := hres N (1 : Representation S ΓP N)
  have hiso : IsIso r := AnnihilationUnderIso.isIso_rep r (hbij hK)
  obtain ⟨u, -, hE⟩ := hCmp S T Λ ΓP ΓM 𝔓 𝔐 N ιP ιM π pr (K.comap j) p k R y φ a' aM 1 hp hpk hφ hPar
    (by rw [ha']; exact hoM)
  obtain ⟨E, -⟩ := hE n
  have hmon : HasMonomialCohomologyBasis Λ π.ker y := hAlt ΓP Λ p k R π.ker y hp hpk hPar.hasLatticeOfIndexPrimeTo₂
  have hG := hGK T Λ ΓP ΓM π R n y (fun c => algebraMap S T (φ c)) (coefficientModule aM 1 ιM) I hPar.surj.1 hy hmon
    (AnnihilationUnderIso.via_fn aM φ hφ) hkill
  have h1 := AnnihilationUnderIso.kills_of_equiv E _ hG
  rw [MonoidHom.one_comp] at h1
  exact AnnihilationUnderIso.kills_of_iso ((groupCohomology.functor T ΓP n).map r) _ h1
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace MixedMapInjectivity
theorem unitOfCast {p k : ℕ} [Fact p.Prime] (hk : 0 < k) (c : ZMod (p ^ k))
    (hc : ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) c ≠ 0) : IsUnit c := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h1 : ((c.val : ℕ) : ZMod p) ≠ 0 := by
    rwa [ZMod.castHom_apply, ZMod.cast_eq_val] at hc
  have h2 : Nat.Coprime c.val p := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)]
    intro hd; exact h1 ((ZMod.natCast_eq_zero_iff _ _).mpr hd)
  have h3 : Nat.Coprime c.val (p ^ k) := Nat.Coprime.pow_right _ h2
  rw [← ZMod.natCast_zmod_val c]
  exact (ZMod.unitOfCoprime _ h3).isUnit
theorem addZero {Γ M : Type} [Group Γ] [AddCommGroup M] (f : Γ → M) (hf : ∀ g h, f (g * h) = f g + f h) : f 1 = 0 := by
  have := hf 1 1; simp only [mul_one] at this
  simpa using this
theorem addPow {Γ M : Type} [Group Γ] [AddCommGroup M] (f : Γ → M) (hf : ∀ g h, f (g * h) = f g + f h) (g : Γ) (n : ℕ) :
    f (g ^ n) = n • f g := by
  induction n with
  | zero => simp [addZero f hf]
  | succ n ih => rw [pow_succ, hf, ih, succ_nsmul]
def toZ {Γ M : Type} [Group Γ] [AddCommGroup M] {N₀ : Subgroup Γ} {r : ℕ} (e : Multiplicative (Fin r → ℤ) ≃* N₀)
    (f : Γ → M) (hf : ∀ g h, f (g * h) = f g + f h) : (Fin r → ℤ) →+ M where
  toFun x := f (e (Multiplicative.ofAdd x)).1
  map_zero' := by simp [addZero f hf]
  map_add' x y := by simp [ofAdd_add, hf]
theorem additiveMap_eq_sum_smul_single {Γ M : Type} [Group Γ] [AddCommGroup M] {N₀ : Subgroup Γ} {r : ℕ} (e : Multiplicative (Fin r → ℤ) ≃* N₀)
    (f : Γ → M) (hf : ∀ g h, f (g * h) = f g + f h) (x : Fin r → ℤ) :
    toZ e f hf x = ∑ i, x i • toZ e f hf (Pi.single i 1) := by
  have : toZ e f hf = (AddMonoidHom.mk' (fun x : Fin r → ℤ => ∑ i, x i • toZ e f hf (Pi.single i 1))
      (fun a b => by simp [add_smul, Finset.sum_add_distrib])) := by
    ext i
    simp [Pi.single_apply]
  exact congrArg (fun φ => φ x) this
def updateWithLinearCombination {Λ : Type} [CommRing Λ] {R : ℕ} (c : Fin R → Λ) (τ : Equiv.Perm (Fin R)) (z : Fin R) :
    (Fin R → Λ) →ₗ[Λ] (Fin R → Λ) where
  toFun x := Function.update (fun t => x (τ t)) z (∑ i, c i * x i)
  map_add' x y := by
    ext t; by_cases h : t = z
    · subst h; simp [mul_add, Finset.sum_add_distrib]
    · simp [Function.update_of_ne h]
  map_smul' a x := by
    ext t; by_cases h : t = z
    · subst h; simp [Finset.mul_sum, mul_left_comm]
    · simp [Function.update_of_ne h]
theorem mixInj {Λ : Type} [CommRing Λ] {R : ℕ} (c : Fin R → Λ) (j z : Fin R) (hc : IsUnit (c j)) :
    Function.Injective (updateWithLinearCombination c (Equiv.swap z j) z) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hoff : ∀ i, i ≠ j → x i = 0 := by
    intro i hi
    have hne : Equiv.swap z j i ≠ z := by
      intro h'; apply hi
      have := congrArg (Equiv.swap z j) h'
      simpa using this
    have := congrFun hx (Equiv.swap z j i)
    simpa [updateWithLinearCombination, Function.update_of_ne hne] using this
  have h0 := congrFun hx z
  simp only [updateWithLinearCombination, LinearMap.coe_mk, AddHom.coe_mk, Function.update_self, Pi.zero_apply] at h0
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [hoff i hi, mul_zero]) (by simp)] at h0
  have hj : x j = 0 := (hc.mul_right_eq_zero).mp h0
  ext i; by_cases hi : i = j
  · subst hi; exact hj
  · exact hoff i hi
end MixedMapInjectivity
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace LatticeCoordinateAssembly
open MixedMapInjectivity
theorem assemble {Γ : Type} [Group Γ] (p k R : ℕ) [Fact p.Prime] (hk : 0 < k) (N : Subgroup Γ)
    (ψ : Γ → Fin R → ZMod (p ^ k)) (ℓ : Γ → ZMod (p ^ k)) (hψ : ∀ g h, ψ (g * h) = ψ g + ψ h)
    (hℓ : ∀ g h, ℓ (g * h) = ℓ g + ℓ h) (hP : HasLatticeOfIndexPrimeTo p (ZMod (p ^ k)) N ψ) (a : Γ) (ha : a ∈ N) (h1 : ℓ a = 1) :
    ∃ (hR : 0 < R) (y : Γ → Fin R → ZMod (p ^ k)), (∀ g h, y (g * h) = y g + y h) ∧ (∀ γ, y γ ⟨0, hR⟩ = ℓ γ) ∧
      HasLatticeOfIndexPrimeTo p (ZMod (p ^ k)) N y := by
  obtain ⟨hcomm, htor, N₀, hN₀, ⟨r, e, B, hB⟩, hpow⟩ := hP
  have : Fact (1 < p ^ k) := ⟨Nat.one_lt_pow hk.ne' (Fact.out : p.Prime).one_lt⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hrR : r = R := by
    have := Module.finrank_eq_card_basis B
    simpa using this.symm
  subst hrR
  let ψ' : Γ → Fin r → ZMod (p ^ k) := fun γ i => B.repr (ψ γ) i
  have hψ' : ∀ g h, ψ' (g * h) = ψ' g + ψ' h := by intro g h; ext i; simp [ψ', hψ]
  have hψ'e : ∀ i, ψ' (e (Multiplicative.ofAdd (Pi.single i 1))).1 = Pi.single i 1 := by
    intro i; ext t; simp [ψ', ← hB, Finsupp.single_apply, Pi.single_apply, eq_comm]
  let c : Fin r → ZMod (p ^ k) := fun i => toZ e ℓ hℓ (Pi.single i 1)
  obtain ⟨n, hn, hnN⟩ := hpow a ha
  let x : Fin r → ℤ := Multiplicative.toAdd (e.symm ⟨a ^ n, hnN⟩)
  have hx : toZ e ℓ hℓ x = (n : ZMod (p ^ k)) := by
    show ℓ (e (Multiplicative.ofAdd x)).1 = _
    simp [x, addPow ℓ hℓ, h1]
  rw [additiveMap_eq_sum_smul_single] at hx
  let φ := ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)
  have hsum : ∑ i, (x i : ZMod p) * φ (c i) = (n : ZMod p) := by
    have := congrArg φ hx
    simpa [map_sum, zsmul_eq_mul, c] using this
  have hn0 : (n : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; intro hd
    exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mp (Nat.coprime_comm.mp hn) hd
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum ▸ hn0)
  have hcj : IsUnit (c j) := unitOfCast hk _ (right_ne_zero_of_mul hj)
  have hR : 0 < r := Fin.pos j
  let z : Fin r := ⟨0, hR⟩
  have hM : Function.Bijective (updateWithLinearCombination c (Equiv.swap z j) z) := (mixInj c j z hcj).bijective_of_finite
  let y : Γ → Fin r → ZMod (p ^ k) := fun γ => Function.update (fun t => ψ' γ (Equiv.swap z j t)) z (ℓ γ)
  have hy : ∀ g h, y (g * h) = y g + y h := by
    intro g h; ext t; by_cases ht : t = z
    · subst ht; simp [y, hℓ]
    · simp [y, Function.update_of_ne ht, hψ']
  refine ⟨hR, y, hy, fun γ => by simp [y, z], fun a ha b hb => ⟨(hcomm a ha b hb).1, hy a b⟩, htor, N₀, hN₀,
    ⟨r, e, (Pi.basisFun _ _).map (LinearEquiv.ofBijective _ hM), fun i => ?_⟩, hpow⟩
  ext t; by_cases ht : t = z
  · subst ht; simp [y, updateWithLinearCombination, c, Pi.single_apply]; rfl
  · simp [y, updateWithLinearCombination, Function.update_of_ne ht, hψ'e]
end LatticeCoordinateAssembly
end WeightedShifting
end
end
section
open Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace GeometricSumRoot

variable {S : Type} [CommRing S]

abbrev rt (S : Type) [CommRing S] (N : ℕ) : ArithmeticGroupCohomology.GeometricSumRing S N := AdjoinRoot.root _

theorem geom_zero (N : ℕ) : ∑ i ∈ Finset.range N, rt S N ^ i = 0 := by
  have h := AdjoinRoot.mk_self (f := (∑ i ∈ Finset.range N, Polynomial.X ^ i : Polynomial S))
  rw [map_sum] at h
  simpa [map_pow, AdjoinRoot.mk_X] using h

def wA (S : Type) [CommRing S] (N : ℕ) : ArithmeticGroupCohomology.GeometricSumRing S N :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range i, rt S N ^ j

theorem root_sub_one_mul_weightedSum (N : ℕ) : (rt S N - 1) * wA S N = -(N : ArithmeticGroupCohomology.GeometricSumRing S N) := by
  unfold wA
  rw [Finset.mul_sum]
  simp_rw [mul_geom_sum]
  rw [Finset.sum_sub_distrib, geom_zero]
  simp

theorem eval_one (N : ℕ) : (∑ i ∈ Finset.range N, (X : Polynomial S) ^ i).eval 1 = (N : S) := by
  simp [eval_finset_sum]

variable [IsDomain S]

theorem inj {N : ℕ} (hN : (N : S) ≠ 0) (a : ArithmeticGroupCohomology.GeometricSumRing S N) (h : (rt S N - 1) * a = 0) : a = 0 := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective a
  have e1 : rt S N - 1 = AdjoinRoot.mk _ (X - C 1) := by simp
  rw [e1, ← map_mul, AdjoinRoot.mk_eq_zero] at h
  obtain ⟨g, hg⟩ := h
  have h1 := congrArg (eval 1) hg
  rw [eval_mul, eval_mul, eval_one] at h1
  simp only [eval_sub, eval_X, eval_C, sub_self, zero_mul] at h1
  have hg1 : g.IsRoot 1 := (mul_eq_zero.1 h1.symm).resolve_left hN
  obtain ⟨g', rfl⟩ := (Polynomial.dvd_iff_isRoot).2 hg1
  have hne : (X - C (1 : S)) ≠ 0 := X_sub_C_ne_zero 1
  have : f = (∑ i ∈ Finset.range N, (X : Polynomial S) ^ i) * g' := by
    apply mul_left_cancel₀ hne
    rw [hg]; ring
  rw [AdjoinRoot.mk_eq_zero]
  exact ⟨g', this⟩

end GeometricSumRoot
end WeightedShifting

namespace WeightedShifting
namespace GeometricSumRoot
variable {S : Type} [CommRing S]

theorem cast_zero (p k : ℕ) : ((p ^ k : ℕ) : quotientByPow S p k) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : S) ^ k})), Ideal.Quotient.eq_zero_iff_mem, Nat.cast_pow]
  exact Ideal.subset_span rfl

def reductionModPrimePow₂ (S : Type) [CommRing S] (p k : ℕ) : ArithmeticGroupCohomology.GeometricSumRing S (p ^ k) →+* quotientByPow S p k := ArithmeticGroupCohomology.GeometricSumRing.red (cast_zero p k)

theorem reductionModPrimePow_root (p k : ℕ) : reductionModPrimePow₂ S p k (rt S (p ^ k)) = 1 := by simp [reductionModPrimePow₂, ArithmeticGroupCohomology.GeometricSumRing.red]

theorem red_of (p k : ℕ) (s : S) : reductionModPrimePow₂ S p k (AdjoinRoot.of _ s) = Ideal.Quotient.mk _ s := by simp [reductionModPrimePow₂, ArithmeticGroupCohomology.GeometricSumRing.red]

theorem red_pow_mul (p k m : ℕ) (x : ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) : reductionModPrimePow₂ S p k (rt S (p ^ k) ^ m * x) = reductionModPrimePow₂ S p k x := by
  rw [map_mul, map_pow, reductionModPrimePow_root, one_pow, one_mul]

theorem red_sub_one (p k : ℕ) : reductionModPrimePow₂ S p k (rt S (p ^ k) - 1) = 0 := by
  rw [map_sub, reductionModPrimePow_root, map_one, sub_self]

theorem red_geom (p k m : ℕ) : reductionModPrimePow₂ S p k (∑ j ∈ Finset.range m, rt S (p ^ k) ^ j) = (m : quotientByPow S p k) := by
  simp [map_sum, reductionModPrimePow_root]

theorem reductionModPrimePow_weightedSum (p k : ℕ) : reductionModPrimePow₂ S p k (wA S (p ^ k)) = ∑ i ∈ Finset.range (p ^ k), (i : quotientByPow S p k) := by
  unfold wA
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => red_geom p k i

theorem two_mul_reductionModPrimePow_weightedSum (p k : ℕ) : 2 * reductionModPrimePow₂ S p k (wA S (p ^ k)) = 0 := by
  rw [reductionModPrimePow_weightedSum, mul_comm, ← Nat.cast_sum, ← Nat.cast_ofNat, ← Nat.cast_mul, Finset.sum_range_id_mul_two,
    Nat.cast_mul, cast_zero, zero_mul]

variable [IsDomain S]

theorem key {p k : ℕ} (hp : (p : S) ≠ 0) (a b : ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) (c : S) (m : ℕ)
    (h : (rt S (p ^ k) - 1) * a = (rt S (p ^ k) ^ m - 1) * b + AdjoinRoot.of _ c) :
    2 * reductionModPrimePow₂ S p k a = 2 * ((m : quotientByPow S p k) * reductionModPrimePow₂ S p k b) := by
  set g := ∑ j ∈ Finset.range m, rt S (p ^ k) ^ j
  have gm : (rt S (p ^ k) - 1) * g = rt S (p ^ k) ^ m - 1 := mul_geom_sum _ _
  have h0 : (rt S (p ^ k) - 1) * (a - g * b) = AdjoinRoot.of _ c := by
    rw [mul_sub, ← mul_assoc, gm, h]; ring
  have hc : Ideal.Quotient.mk (Ideal.span {(p : S) ^ k}) c = 0 := by
    rw [← red_of p k, ← h0, map_mul, red_sub_one, zero_mul]
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 hc)
  have hN : ((p ^ k : ℕ) : S) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero _ hp
  have h1 : (rt S (p ^ k) - 1) * (a - g * b + AdjoinRoot.of _ e * wA S (p ^ k)) = 0 := by
    have e2 : AdjoinRoot.of (∑ i ∈ Finset.range (p ^ k), (X : Polynomial S) ^ i) c =
        AdjoinRoot.of _ e * ((p ^ k : ℕ) : ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) := by
      rw [← he, map_mul, Nat.cast_pow, map_pow, map_natCast]
    have e3 := root_sub_one_mul_weightedSum (S := S) (p ^ k)
    calc (rt S (p ^ k) - 1) * (a - g * b + AdjoinRoot.of _ e * wA S (p ^ k))
        = (rt S (p ^ k) - 1) * (a - g * b) + AdjoinRoot.of _ e * ((rt S (p ^ k) - 1) * wA S (p ^ k)) := by ring
      _ = 0 := by rw [h0, e3, e2]; ring
  have ha : a = g * b - AdjoinRoot.of _ e * wA S (p ^ k) := by
    have := inj hN _ h1
    linear_combination this
  rw [ha, map_sub, map_mul, map_mul, red_geom, red_of]
  linear_combination (-(Ideal.Quotient.mk (Ideal.span {(p : S) ^ k}) e)) * two_mul_reductionModPrimePow_weightedSum (S := S) p k

end GeometricSumRoot
end WeightedShifting
end
end
section
open Polynomial CategoryTheory
open scoped Classical
open AutomorphicCohomology (coefficientModule)
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace ReductionKernelSection₂
open GeometricSumRoot

variable {S : Type} [CommRing S]

theorem ker_red [IsDomain S] {p k : ℕ} (hp : (p : S) ≠ 0) (a : ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) (h : reductionModPrimePow₂ S p k a = 0) :
    ∃ b, a = (rt S (p ^ k) - 1) * b := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective a
  obtain ⟨q, hq⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := (1 : S)) (p := f)
  have e1 : AdjoinRoot.mk _ f = AdjoinRoot.of _ (f.eval 1) + (rt S (p ^ k) - 1) * AdjoinRoot.mk _ q := by
    have : f = C (f.eval 1) + (X - C 1) * q := by rw [← hq]; ring
    conv_lhs => rw [this]
    simp [map_add, map_mul]
  rw [e1, map_add, map_mul, red_sub_one, zero_mul, add_zero, red_of, Ideal.Quotient.eq_zero_iff_mem] at h
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 h
  refine ⟨AdjoinRoot.mk _ q - AdjoinRoot.of _ e * wA S (p ^ k), ?_⟩
  have e3 := root_sub_one_mul_weightedSum (S := S) (p ^ k)
  have e2 : AdjoinRoot.of (∑ i ∈ Finset.range (p ^ k), (X : Polynomial S) ^ i) (f.eval 1) =
      AdjoinRoot.of _ e * ((p ^ k : ℕ) : ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) := by
    rw [← he, map_mul, Nat.cast_pow, map_pow, map_natCast]
  rw [e1, e2]
  linear_combination (AdjoinRoot.of (∑ i ∈ Finset.range (p ^ k), (X : Polynomial S) ^ i) e) * e3

def divRootSubOne₂ (p k : ℕ) (v : ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) : ArithmeticGroupCohomology.GeometricSumRing S (p ^ k) :=
  if h : ∃ b, v = (rt S (p ^ k) - 1) * b then h.choose else 0

theorem root_sub_one_mul_divRootSubOne {p k : ℕ} {v : ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)} (h : ∃ b, v = (rt S (p ^ k) - 1) * b) :
    (rt S (p ^ k) - 1) * divRootSubOne₂ p k v = v := by
  unfold divRootSubOne₂; rw [dif_pos h]; exact h.choose_spec.symm

def liftModPrimePow (p k : ℕ) (u : quotientByPow S p k) : ArithmeticGroupCohomology.GeometricSumRing S (p ^ k) :=
  AdjoinRoot.of _ (Function.surjInv Ideal.Quotient.mk_surjective u)

theorem reductionModPrimePow_liftModPrimePow (p k : ℕ) (u : quotientByPow S p k) : reductionModPrimePow₂ S p k (liftModPrimePow p k u) = u := by
  unfold liftModPrimePow; rw [red_of]; exact Function.surjInv_eq _ u

theorem exists_liftModPrimePow_eq_of (p k : ℕ) (u : quotientByPow S p k) : ∃ s, liftModPrimePow p k u = AdjoinRoot.of _ s := ⟨_, rfl⟩

variable {T 𝒢 : Type} [CommRing T] [Algebra S T] [Group 𝒢] {K : Subgroup 𝒢} {N N' : Type}
  [AddCommGroup N] [Module S N] [AddCommGroup N'] [Module S N']

theorem fn_inv {a : (ArithmeticGroupCohomology.Level.triv S K).Act T} (F : ArithmeticGroupCohomology.Fn a N) (k : K) (g : 𝒢) : F.val (g * k) = F.val g := by
  have := F.2 k g
  rw [show ((ArithmeticGroupCohomology.Level.triv S K).χ k) = 1 from rfl, Units.val_one, one_smul] at this
  exact this

def fnMk (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (f : 𝒢 → N) (hf : ∀ (k : K) g, f (g * k) = f g) : ArithmeticGroupCohomology.Fn a N :=
  ⟨f, fun k g => by
    have := hf k g
    show f (g * k) = ((ArithmeticGroupCohomology.Level.triv S K).χ k).val • f g
    rw [show (ArithmeticGroupCohomology.Level.triv S K).χ k = 1 from rfl, Units.val_one, one_smul]; exact this⟩

theorem fnMk_val (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (f : 𝒢 → N) (hf) : (fnMk a f hf).val = f := rfl

def fnC (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (u : N → N') (F : ArithmeticGroupCohomology.Fn a N) : ArithmeticGroupCohomology.Fn a N' :=
  fnMk a (fun g => u (F.val g)) fun k g => by rw [fn_inv]

theorem transl_comp (φ : N →ₗ[S] N') (t : MonoidAlgebra S 𝒢) (f : 𝒢 → N) (g : 𝒢) :
    ArithmeticGroupCohomology.transl N' t (fun y => φ (f y)) g = φ (ArithmeticGroupCohomology.transl N t f g) := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single h c => simp [ArithmeticGroupCohomology.transl_single]

def fnLin (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (φ : N →ₗ[S] N') : ArithmeticGroupCohomology.Fn a N →ₗ[T] ArithmeticGroupCohomology.Fn a N' where
  toFun := fnC a φ
  map_add' F F' := ArithmeticGroupCohomology.Fn.ext fun g => map_add φ _ _
  map_smul' t F := ArithmeticGroupCohomology.Fn.ext fun g => by
    show φ (ArithmeticGroupCohomology.transl N _ F.val g) = ArithmeticGroupCohomology.transl N' _ (fun y => φ (F.val y)) g
    exact (transl_comp φ _ F.val g).symm

theorem fnLin_val (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (φ : N →ₗ[S] N') (F : ArithmeticGroupCohomology.Fn a N) (g : 𝒢) :
    (fnLin a φ F).val g = φ (F.val g) := rfl

variable {Γ : Type} [Group Γ]

def fnHom (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (ι : Γ →* 𝒢) (ρ : Representation S Γ N) (ρ' : Representation S Γ N')
    (φ : N →ₗ[S] N') (hφ : ∀ γ x, φ (ρ γ x) = ρ' γ (φ x)) : coefficientModule a ρ ι ⟶ coefficientModule a ρ' ι :=
  Rep.ofHom { toLinearMap := fnLin a φ, isIntertwining' := fun γ => LinearMap.ext fun F => ArithmeticGroupCohomology.Fn.ext fun g => hφ γ _ }


end ReductionKernelSection₂
end WeightedShifting
end
end
section
open ArithmeticGroupCohomology (IsCoc IsCob)
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace CoboundaryScalarChange
variable {T Λ : Type} [CommRing T] [CommRing Λ] (φ : Λ → T) {V : Type} [AddCommGroup V] [Module T V]

theorem phi_zero (h : Via φ V) (x : V) : φ 0 • x = 0 := by
  have e := (h.2 0 0 x).1
  rw [add_zero] at e
  have e2 := congrArg (· - φ 0 • x) e
  simpa using e2.symm

def psiEnd (h : Via φ V) : Λ →+* Module.End T V where
  toFun c := φ c • LinearMap.id
  map_one' := LinearMap.ext fun x => h.1 x
  map_mul' a b := LinearMap.ext fun x => (h.2 a b x).2
  map_zero' := LinearMap.ext fun x => phi_zero φ h x
  map_add' a b := LinearMap.ext fun x => (h.2 a b x).1

def moduleViaScalars (h : Via φ V) : Module Λ V := Module.compHom V (psiEnd φ h)

theorem moduleViaScalars_smul (h : Via φ V) (c : Λ) (x : V) :
    @HSMul.hSMul Λ V V (@instHSMul Λ V (moduleViaScalars φ h).toSMul) c x = φ c • x := rfl

variable {Q : Type} [Group Q]

def repChangeScalars (M : Rep.{0} T Q) [Module Λ M.V] (hs : ∀ (c : Λ) (x : M.V), c • x = φ c • x) : Representation Λ Q M.V where
  toFun g := { toFun := M.ρ g, map_add' := map_add _,
               map_smul' := fun c x => by simp only [hs, RingHom.id_apply]; exact map_smul (M.ρ g) (φ c) x }
  map_one' := LinearMap.ext fun x => by simp
  map_mul' g g' := LinearMap.ext fun x => by simp

theorem coboundary_congr₂ {G : Type} [Group G] [Module Λ V] (ρ : Representation Λ G V) (ρ' : Representation T G V)
    (he : ∀ g x, ρ g x = ρ' g x) (n : ℕ) (f : (Fin n → G) → V) :
    ArithmeticGroupCohomology.LerayHirschCup.dG ρ n f = ArithmeticGroupCohomology.LerayHirschCup.dG ρ' n f := by
  funext g
  unfold ArithmeticGroupCohomology.LerayHirschCup.dG
  rw [he]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ArithmeticGroupCohomology.PolynomialOperatorMap₂.neg_pow_smul (k := T), ArithmeticGroupCohomology.PolynomialOperatorMap₂.neg_pow_smul (k := Λ)]

variable {Γ : Type} [Group Γ] (M : Rep.{0} T Q) [Module Λ M.V] (hs : ∀ (c : Λ) (x : M.V), c • x = φ c • x)

theorem d_q (n : ℕ) (f : (Fin n → Q) → M.V) :
    (inhomogeneousCochains.d M n).hom f = (inhomogeneousCochains.d (Rep.of (repChangeScalars φ M hs)) n).hom f :=
  (coboundary_congr₂ (repChangeScalars φ M hs) M.ρ (fun _ _ => rfl) n f).symm

theorem d_res (π : Γ →* Q) (n : ℕ) (f : (Fin n → Γ) → M.V) :
    (inhomogeneousCochains.d (Rep.res π M) n).hom f =
      (inhomogeneousCochains.d (Rep.res π (Rep.of (repChangeScalars φ M hs))) n).hom f :=
  (coboundary_congr₂ ((repChangeScalars φ M hs).comp π) (M.ρ.comp π) (fun _ _ => rfl) n f).symm

theorem isCocycle_iff_repChangeScalars (n : ℕ) (f : (Fin n → Q) → M.V) : IsCoc M n f ↔ IsCoc (Rep.of (repChangeScalars φ M hs)) n f := by
  unfold IsCoc; rw [d_q φ M hs]

theorem isCocycle_res_iff_repChangeScalars (π : Γ →* Q) (n : ℕ) (f : (Fin n → Γ) → M.V) :
    IsCoc (Rep.res π M) n f ↔ IsCoc (Rep.res π (Rep.of (repChangeScalars φ M hs))) n f := by
  unfold IsCoc; rw [d_res φ M hs]

theorem cob_q (n : ℕ) (f : (Fin n → Q) → M.V) : IsCob M n f ↔ IsCob (Rep.of (repChangeScalars φ M hs)) n f := by
  cases n with
  | zero => rfl
  | succ n => exact exists_congr fun g => by rw [d_q φ M hs]

theorem cob_res (π : Γ →* Q) (n : ℕ) (f : (Fin n → Γ) → M.V) :
    IsCob (Rep.res π M) n f ↔ IsCob (Rep.res π (Rep.of (repChangeScalars φ M hs))) n f := by
  cases n with
  | zero => rfl
  | succ n => exact exists_congr fun g => by rw [d_res φ M hs]

end CoboundaryScalarChange
end WeightedShifting
end
end
section
open ArithmeticGroupCohomology (IsCoc IsCob)
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace MonomialExpansionRep
variable {Λ Γ Q : Type} [CommRing Λ] [Group Γ] [Group Q] {R : ℕ}

abbrev StrictMonoIndex (R b : ℕ) := {e : Fin b → Fin R // StrictMono e}

abbrev wRep (Λ Q : Type) [CommRing Λ] [Group Q] (R b : ℕ) : Rep.{0} Λ Q := Rep.trivial Λ Q (StrictMonoIndex R b → Λ)

def omegaM (y : Γ → Fin R → Λ) (b : ℕ) (γ : Fin b → Γ) : StrictMonoIndex R b → Λ := fun e => mono y e.1 γ

def strictMonoIndexBasisVector {b : ℕ} (s : StrictMonoIndex R b) : StrictMonoIndex R b → Λ := fun j => if s = j then 1 else 0

theorem proj_W (b : ℕ) : Module.Projective Λ (StrictMonoIndex R b → Λ) := inferInstance

def monoMul (Λ : Type) [CommRing Λ] (R b : ℕ) : MultilinearMap Λ (fun _ : Fin b => Fin R → Λ) (StrictMonoIndex R b → Λ) :=
  MultilinearMap.pi fun e : StrictMonoIndex R b =>
    (MultilinearMap.mkPiAlgebra Λ (Fin b) Λ).compLinearMap fun j => LinearMap.proj (e.1 j)

theorem monoMul_apply (b : ℕ) (v : Fin b → Fin R → Λ) (e : StrictMonoIndex R b) : monoMul Λ R b v e = ∏ j, v j (e.1 j) := by
  simp [monoMul]

theorem isCocycle_monomialCochain₂ (π : Γ →* Q) (y : Γ → Fin R → Λ) (hy : ∀ g h, y (g * h) = y g + y h) (b : ℕ) :
    IsCoc (Rep.res π (wRep Λ Q R b)) b (omegaM y b) := by
  have h := ArithmeticGroupCohomology.InitialProductCocycle.isCocycle_multilinear_translates (Rep.res π (wRep Λ Q R b)) (Representation.trivial Λ Γ (Fin R → Λ)) y
    (fun g h => by simp [hy]) (monoMul Λ R b) (fun g v => by simp)
  have e : (fun γ : Fin b → Γ => monoMul Λ R b fun j =>
      Representation.trivial Λ Γ (Fin R → Λ) (ArithmeticGroupCohomology.headProd γ j) (y (γ j))) = omegaM y b := by
    funext γ s
    simp [monoMul_apply, omegaM, mono]
  rwa [e] at h

theorem expand {b : ℕ} {M : Type} [AddCommGroup M] [Module Λ M] (f : (StrictMonoIndex R b → Λ) →ₗ[Λ] M) (x : StrictMonoIndex R b → Λ) :
    f x = ∑ s, x s • f (strictMonoIndexBasisVector s) := by
  rw [LinearMap.pi_apply_eq_sum_univ f x]; rfl

theorem sum_sub {b : ℕ} {M : Type} [AddCommGroup M] (g : (Fin b → Fin R) → M) :
    ∑ e ∈ Finset.univ.filter (fun e : Fin b → Fin R => StrictMono e), g e = ∑ s : StrictMonoIndex R b, g s.1 :=
  Finset.sum_subtype _ (fun e => by simp) g

end MonomialExpansionRep
end WeightedShifting
end
end
section
open ArithmeticGroupCohomology (IsCoc IsCob)
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace LerayHypothesis
open MonomialExpansionRep
variable {Λ Γ Q : Type} [CommRing Λ] [Group Γ] [Group Q] {R : ℕ}

def linearMapOfMonomialValues₂ {b : ℕ} {M : Type} [AddCommGroup M] [Module Λ M] (F : (Fin b → Fin R) → M) : (StrictMonoIndex R b → Λ) →ₗ[Λ] M where
  toFun v := ∑ s, v s • F s.1
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum, mul_smul]

theorem leray_hyp (π : Γ →* Q) (y : Γ → Fin R → Λ) (hm : HasMonomialCohomologyBasis Λ π.ker y) (M : Type) [AddCommGroup M] [Module Λ M]
    (b : ℕ) :
    (∀ f : (wRep Λ Q R b).V →ₗ[Λ] M,
      IsCob (Rep.trivial Λ π.ker M) b (fun γ => f (omegaM y b fun i => (γ i).1)) → f = 0) ∧
    ∀ z, IsCoc (Rep.trivial Λ π.ker M) b z → ∃ f : (wRep Λ Q R b).V →ₗ[Λ] M,
      IsCob (Rep.trivial Λ π.ker M) b (z - fun γ => f (omegaM y b fun i => (γ i).1)) := by
  refine ⟨fun f hf => ?_, fun z hz => ?_⟩
  · let F : (Fin b → Fin R) → M := fun e => if h : StrictMono e then f (strictMonoIndexBasisVector ⟨e, h⟩) else 0
    have key : (fun γ : Fin b → π.ker => f (omegaM y b fun i => (γ i).1)) = fun γ =>
        ∑ e ∈ Finset.univ.filter (fun e : Fin b → Fin R => StrictMono e), mono y e (fun i => (γ i).1) • F e := by
      funext γ
      rw [sum_sub, expand f]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp [F, s.2, omegaM]
    rw [key] at hf
    have h0 := (hm M b).1 F hf
    have hb : ∀ s : StrictMonoIndex R b, f (strictMonoIndexBasisVector s) = 0 := fun s => by
      have := h0 s.1 s.2
      simpa [F, s.2] using this
    apply LinearMap.ext
    intro x
    rw [expand f x]
    simp [hb]
  · obtain ⟨F, hF⟩ := (hm M b).2 z hz
    refine ⟨linearMapOfMonomialValues₂ F, ?_⟩
    have key : (fun γ : Fin b → π.ker => linearMapOfMonomialValues₂ F (omegaM y b fun i => (γ i).1)) = fun γ =>
        ∑ e ∈ Finset.univ.filter (fun e : Fin b → Fin R => StrictMono e), mono y e (fun i => (γ i).1) • F e := by
      funext γ
      rw [sum_sub]
      rfl
    rw [key]
    exact hF

end LerayHypothesis
end WeightedShifting
end
end
section
open ArithmeticGroupCohomology (IsCoc IsCob headProd)
open ArithmeticGroupCohomology.LerayHirschCup (dG cupHomCochain)
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace LerayCupMonomialCochain
open MonomialExpansionRep
variable {Λ Γ Q : Type} [CommRing Λ] [Group Γ] [Group Q] {R b : ℕ} (M : Rep.{0} Λ Q) (s : StrictMonoIndex R b)

def uCoch {q : ℕ} (z : (Fin q → Q) → M.V) : (Fin q → Q) → ((wRep Λ Q R b).V →ₗ[Λ] M.V) :=
  fun δ => LinearMap.toSpanSingleton Λ M.V (z δ) ∘ₗ LinearMap.proj s

theorem uCoch_apply {q : ℕ} (z : (Fin q → Q) → M.V) (δ : Fin q → Q) (w : StrictMonoIndex R b → Λ) :
    uCoch M s z δ w = w s • z δ := rfl

theorem uCoch_zero {q : ℕ} : uCoch M s (0 : (Fin q → Q) → M.V) = 0 := by
  funext δ; apply LinearMap.ext; intro w
  show w s • (0 : M.V) = 0
  exact smul_zero _

theorem eval_d {q : ℕ} (v : (Fin q → Q) → ((wRep Λ Q R b).V →ₗ[Λ] M.V)) (δ : Fin (q + 1) → Q) (w : StrictMonoIndex R b → Λ) :
    dG (Representation.linHom (wRep Λ Q R b).ρ M.ρ) q v δ w = dG M.ρ q (fun x => v x w) δ := by
  simp [dG, Representation.linHom_apply]

theorem d_uCoch {q : ℕ} (z : (Fin q → Q) → M.V) :
    dG (Representation.linHom (wRep Λ Q R b).ρ M.ρ) q (uCoch M s z) = uCoch M s (dG M.ρ q z) := by
  funext δ; apply LinearMap.ext; intro w
  rw [eval_d]
  show dG M.ρ q (fun x => w s • z x) δ = w s • dG M.ρ q z δ
  simp only [dG, smul_add, Finset.smul_sum, map_smul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

theorem homCochain_basisVector_self {q : ℕ} (z : (Fin q → Q) → M.V) (δ : Fin q → Q) : uCoch M s z δ (strictMonoIndexBasisVector s) = z δ := by
  show (strictMonoIndexBasisVector (Λ := Λ) s s) • z δ = z δ
  simp [strictMonoIndexBasisVector]

def cupWithMonomial₂ (π : Γ →* Q) (y : Γ → Fin R → Λ) {q : ℕ} (z : (Fin q → Q) → M.V) (γ : Fin (b + q) → Γ) : M.V :=
  mono y s.1 (fun j => γ (Fin.castAdd q j)) • M.ρ (π (headProd γ b)) (z fun i => π (γ (Fin.natAdd b i)))

theorem cup_eq_cupWithMonomial (π : Γ →* Q) (y : Γ → Fin R → Λ) {q : ℕ} (z : (Fin q → Q) → M.V) :
    cupHomCochain π (wRep Λ Q R b).ρ M.ρ (omegaM y b) (uCoch M s z) = cupWithMonomial₂ M s π y z := by
  funext γ
  simp only [cupHomCochain, cupWithMonomial₂]
  exact map_smul (M.ρ _) _ _

theorem leray_eq (π : Γ →* Q) (y : Γ → Fin R → Λ) {q : ℕ} (z : (Fin q → Q) → M.V) :
    (fun γ : Fin (b + q) → Γ => Representation.linHom (wRep Λ Q R b).ρ M.ρ (π (headProd γ b))
      (uCoch M s z fun i => π (γ (Fin.natAdd b i))) (omegaM y b fun j => γ (Fin.castAdd q j))) = cupWithMonomial₂ M s π y z := by
  funext γ
  simp only [Representation.linHom_apply, cupWithMonomial₂]
  exact map_smul (M.ρ _) _ _

end LerayCupMonomialCochain
end WeightedShifting
end
end
section
open ArithmeticGroupCohomology (IsCoc IsCob headProd)
open ArithmeticGroupCohomology.LerayHirschCup (dG cupHomCochain)
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace CupProductInjectivity
open MonomialExpansionRep LerayCupMonomialCochain
variable {Λ Γ Q : Type} [CommRing Λ] [Group Γ] [Group Q] {R b : ℕ} (M : Rep.{0} Λ Q) (s : StrictMonoIndex R b)
  (π : Γ →* Q) (y : Γ → Fin R → Λ) (hy : ∀ g h, y (g * h) = y g + y h)

theorem cob_zero {k G : Type} [CommRing k] [Group G] (A : Rep.{0} k G) (n : ℕ) :
    IsCob A n (0 : (Fin n → G) → A.V) := by
  cases n with
  | zero => rfl
  | succ n => exact ⟨0, map_zero _⟩

include hy in
theorem coboundary_monomialCochain_eq_zero : ∀ g, dG (((wRep Λ Q R b).ρ).comp π) b (omegaM y b) g = 0 := fun g =>
  congrFun (isCocycle_monomialCochain₂ π y hy b) g

include hy in
theorem isCocycle_cupWithMonomial₂ {q : ℕ} (z : (Fin q → Q) → M.V) (hz : IsCoc M q z) :
    IsCoc (Rep.res π M) (b + q) (cupWithMonomial₂ M s π y z) := by
  unfold IsCoc
  funext γ
  show dG (M.ρ.comp π) (b + q) (cupWithMonomial₂ M s π y z) γ = 0
  have h0 : dG M.ρ q z = 0 := hz
  rw [← cup_eq_cupWithMonomial, ArithmeticGroupCohomology.LerayHirschCup.cup_d π _ _ _ (coboundary_monomialCochain_eq_zero π y hy) _ γ, d_uCoch, h0, uCoch_zero]
  simp [cupHomCochain]

include hy in
theorem cup_cob {q : ℕ} (z : (Fin q → Q) → M.V) (hz : IsCob M q z) :
    IsCob (Rep.res π M) (b + q) (cupWithMonomial₂ M s π y z) := by
  cases q with
  | zero =>
    have e : z = 0 := hz
    subst e
    have e2 : cupWithMonomial₂ M s π y (0 : (Fin 0 → Q) → M.V) = 0 := by funext γ; simp [cupWithMonomial₂]
    rw [e2]
    exact cob_zero _ _
  | succ q =>
    obtain ⟨v, hv⟩ := hz
    have hv' : dG M.ρ q v = z := hv
    show ∃ g, (inhomogeneousCochains.d (Rep.res π M) (b + q)).hom g = _
    refine ⟨((-1 : Λ) ^ b) • cupHomCochain π (wRep Λ Q R b).ρ M.ρ (omegaM y b) (uCoch M s v), ?_⟩
    rw [map_smul]
    funext γ
    show ((-1 : Λ) ^ b) • dG (M.ρ.comp π) (b + q) (cupHomCochain π (wRep Λ Q R b).ρ M.ρ (omegaM y b) (uCoch M s v)) γ = _
    rw [ArithmeticGroupCohomology.LerayHirschCup.cup_d π _ _ _ (coboundary_monomialCochain_eq_zero π y hy) _ γ, d_uCoch, hv', cup_eq_cupWithMonomial, smul_smul, ← mul_pow, neg_one_mul,
      neg_neg, one_pow, one_smul]

include hy in
theorem cup_inj (hπ : Function.Surjective π) (hm : HasMonomialCohomologyBasis Λ π.ker y) {q : ℕ} (z : (Fin q → Q) → M.V)
    (hz : IsCoc M q z) (hc : IsCob (Rep.res π M) (b + q) (cupWithMonomial₂ M s π y z)) : IsCob M q z := by
  have hzU : IsCoc (Rep.of (Representation.linHom (wRep Λ Q R b).ρ M.ρ)) q (uCoch M s z) := by
    show dG (Representation.linHom (wRep Λ Q R b).ρ M.ρ) q (uCoch M s z) = 0
    have h0 : dG M.ρ q z = 0 := hz
    rw [d_uCoch, h0, uCoch_zero]
  have h := ArithmeticGroupCohomology.lerayH Λ Γ Q π (fun b => wRep Λ Q R b) (fun b => omegaM y b) hπ (fun b => proj_W b)
    (fun b => isCocycle_monomialCochain₂ π y hy b) (fun M _ _ b => LerayHypothesis.leray_hyp π y hm M b) M b q (uCoch M s z) hzU
    (by rw [leray_eq]; exact hc)
  cases q with
  | zero =>
    have h' : uCoch M s z = 0 := h
    show z = 0
    funext δ
    rw [← homCochain_basisVector_self M s z δ, h']
    rfl
  | succ q =>
    obtain ⟨v, hv⟩ := h
    have hv' : dG (Representation.linHom (wRep Λ Q R b).ρ M.ρ) q v = uCoch M s z := hv
    refine ⟨fun x => v x (strictMonoIndexBasisVector s), ?_⟩
    funext δ
    show dG M.ρ q (fun x => v x (strictMonoIndexBasisVector s)) δ = z δ
    rw [← eval_d, hv', homCochain_basisVector_self]

end CupProductInjectivity
end WeightedShifting
end
end
