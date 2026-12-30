import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IntegralReduced.ReducedOfEtale
import Gln.Functoriality.SmallRank.PadicGroups.SupercuspidalCongruences.FourierInversion
section
namespace EichlerShimuraIwahori.LinearFormNonZeroDivisor
open Polynomial
variable {A : Type} [CommRing A]
theorem sum_C_mul_X_pow_mem_nonZeroDivisors {B : Type} [CommRing B] {b : ℕ} (a : Fin b → B) (j : Fin b) (h : a j = 1) :
    (∑ i, C (a i) * X ^ (i : ℕ) : B[X]) ∈ nonZeroDivisors B[X] := by
  refine Polynomial.mem_nonZeroDivisors_iff.2 fun r hr => ?_
  have := congrArg (fun p => coeff p (j : ℕ)) hr
  simpa [coeff_C_mul, finsetSum_coeff, coeff_X_pow, Fin.val_inj, h] using this
theorem content {T : Type} [Fintype T] {b : ℕ} {x u : A} (hx : IsIdempotentElem x)
    (c : T → Fin b → A) (D : T → A) (a : T → Fin b → A) (j : T → Fin b)
    (h1 : ∀ s i, x * c s i = D s * a s i) (h2 : ∀ s, x * a s (j s) = x)
    (H : ∀ (B : Type) [CommRing B] (f : A →+* B), f u = 0 → f x = 1 → ∀ t : Fin b → B,
      ∏ s, ∑ i, f (c s i) * t i = 0) : u ∣ x * ∏ s, D s := by
  let I : Ideal A := Ideal.span {u, 1 - x}
  let f : A →+* A ⧸ I := Ideal.Quotient.mk I
  have fu : f u = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
  have fx : f x = 1 := by
    have : f (1 - x) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
    rw [map_sub, map_one, sub_eq_zero] at this
    exact this.symm
  have fc : ∀ s i, f (c s i) = f (D s) * f (a s i) := fun s i => by
    rw [← map_mul, ← h1, map_mul, fx, one_mul]
  have fa : ∀ s, f (a s (j s)) = 1 := fun s => by
    have := congrArg f (h2 s)
    rwa [map_mul, fx, one_mul] at this
  have h := H (A ⧸ I)[X] (C.comp f) (by simp [fu]) (by simp [fx]) fun i => X ^ (i : ℕ)
  have e : ∀ s, ∑ i, (C.comp f) (c s i) * X ^ (i : ℕ) =
      C (f (D s)) * ∑ i, C (f (a s i)) * X ^ (i : ℕ) := fun s => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [fc, mul_assoc]
  simp_rw [e] at h
  rw [Finset.prod_mul_distrib] at h
  have nz := Submonoid.prod_mem (nonZeroDivisors (A ⧸ I)[X]) (t := Finset.univ)
    fun s _ => sum_C_mul_X_pow_mem_nonZeroDivisors (fun i => f (a s i)) (j s) (fa s)
  have h0 := (mem_nonZeroDivisors_iff.1 nz).2 _ h
  rw [← map_prod, C_eq_zero, ← map_prod] at h0
  obtain ⟨p, q, hpq⟩ := Ideal.mem_span_pair.1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  have x2 : x * x = x := hx
  exact ⟨x * p, by linear_combination (-x) * hpq - q * x2⟩
end EichlerShimuraIwahori.LinearFormNonZeroDivisor
end
section
open TensorProduct
set_option linter.style.haveILetI false
noncomputable section
namespace EichlerShimuraIwahori.IntegralClosureLocalization

theorem pt_field {F Ω T : Type} [Field F] [Field Ω] [IsAlgClosed Ω] [CommRing T] [Algebra F T]
    [Algebra.FiniteType F T] (ι : F →+* Ω) (m : Ideal T) [m.IsMaximal] :
    ∃ φ : T →+* Ω, φ.comp (algebraMap F T) = ι ∧ ∀ x ∈ m, φ x = 0 := by
  letI : Algebra F Ω := ι.toAlgebra
  letI : Field (T ⧸ m) := Ideal.Quotient.field m
  haveI : Algebra.FiniteType F (T ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ F m) Ideal.Quotient.mk_surjective
  haveI : Module.Finite F (T ⧸ m) := finite_of_finite_type_of_isJacobsonRing F (T ⧸ m)
  let l : T ⧸ m →ₐ[F] Ω := IsAlgClosed.lift
  refine ⟨(l : T ⧸ m →+* Ω).comp (Ideal.Quotient.mk m), RingHom.ext fun a => ?_, fun x hx => ?_⟩
  · show l (Ideal.Quotient.mk m (algebraMap F T a)) = ι a
    rw [← Ideal.Quotient.mkₐ_eq_mk F, AlgHom.commutes, AlgHom.commutes]; rfl
  · show l (Ideal.Quotient.mk m x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero]

theorem nullstellensatz_eq_zero_of_field {F Ω T : Type} [Field F] [Field Ω] [IsAlgClosed Ω] [CommRing T] [Algebra F T]
    [Algebra.FiniteType F T] [IsReduced T] (ι : F →+* Ω) (t : T)
    (h : ∀ φ : T →+* Ω, φ.comp (algebraMap F T) = ι → φ t = 0) : t = 0 := by
  haveI : IsJacobsonRing T := isJacobsonRing_of_finiteType (A := F)
  have e := IsJacobsonRing.out' (⊥ : Ideal T) (Ideal.isRadical_bot_iff.mpr ‹_›)
  have : t ∈ (⊥ : Ideal T).jacobson := Ideal.mem_sInf.2 fun {m} hm => by
    haveI := hm.2
    obtain ⟨φ, h1, h2⟩ := pt_field ι m
    have hk : m = RingHom.ker φ := hm.2.eq_of_le (RingHom.ker_ne_top φ) fun x hx => h2 x hx
    rw [hk]; exact h φ h1
  rw [e] at this; exact this

section
variable {O k Ω T : Type} [CommRing O] [Field k] [Algebra O k] (ϖ : O) [IsLocalization.Away ϖ k]
  [Field Ω] [IsAlgClosed Ω] (ι : k →+* Ω) [CommRing T] [Algebra O T] [Algebra.FiniteType O T]

theorem pt_loc (hu : IsUnit (algebraMap O T ϖ)) (m : Ideal T) [m.IsMaximal] :
    ∃ φ : T →+* Ω, φ.comp (algebraMap O T) = ι.comp (algebraMap O k) ∧ ∀ x ∈ m, φ x = 0 := by
  letI : Algebra k T := (IsLocalization.Away.lift ϖ hu).toAlgebra
  haveI : IsScalarTower O k T := IsScalarTower.of_algebraMap_eq fun a => (IsLocalization.lift_eq _ a).symm
  haveI : Algebra.FiniteType k T := Algebra.FiniteType.of_restrictScalars_finiteType O k T
  obtain ⟨φ, h1, h2⟩ := pt_field ι m
  exact ⟨φ, by rw [IsScalarTower.algebraMap_eq O k T, ← RingHom.comp_assoc, h1], h2⟩

theorem nullstellensatz_eq_zero_of_isUnit [IsReduced T] (hu : IsUnit (algebraMap O T ϖ)) (t : T)
    (h : ∀ φ : T →+* Ω, φ.comp (algebraMap O T) = ι.comp (algebraMap O k) → φ t = 0) : t = 0 := by
  letI : Algebra k T := (IsLocalization.Away.lift ϖ hu).toAlgebra
  haveI : IsScalarTower O k T := IsScalarTower.of_algebraMap_eq fun a => (IsLocalization.lift_eq _ a).symm
  haveI : Algebra.FiniteType k T := Algebra.FiniteType.of_restrictScalars_finiteType O k T
  refine nullstellensatz_eq_zero_of_field ι t fun φ hφ => h φ ?_
  rw [IsScalarTower.algebraMap_eq O k T, ← RingHom.comp_assoc, hφ]
end

theorem pow_cancel {R : Type} [CommRing R] {w : R} (htf : ∀ x : R, w * x = 0 → x = 0) :
    ∀ (n : ℕ) (x : R), w ^ n * x = 0 → x = 0 := by
  intro n; induction n with
  | zero => intro x h; simpa using h
  | succ n ih => intro x h; exact ih x (htf _ (by rw [← h]; ring))

theorem exists_algebraMap_eq_of_isIntegral_away_of_reduced {R RK : Type} [CommRing R] [CommRing RK] [Algebra R RK] (w : R) [IsLocalization.Away w RK]
    (htf : ∀ x : R, w * x = 0 → x = 0) (hred : IsReduced (R ⧸ Ideal.span {w})) (x : RK)
    (hx : IsIntegral R x) : ∃ r, algebraMap R RK r = x := by
  have inj : Function.Injective (algebraMap R RK) := IsLocalization.injective RK
    (M := Submonoid.powers w) (by
      rintro _ ⟨n, rfl⟩
      exact mem_nonZeroDivisors_iff.2 ⟨fun z hz => pow_cancel htf n z (by simpa [mul_comm] using hz),
        fun z hz => pow_cancel htf n z (by simpa [mul_comm] using hz)⟩)
  obtain ⟨p, hp, hpx⟩ := hx
  suffices H : ∀ (n : ℕ) (a : R), x * algebraMap R RK (w ^ n) = algebraMap R RK a →
      ∃ r, algebraMap R RK r = x by
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, e⟩ := IsLocalization.surj (Submonoid.powers w) x
    exact H n a e
  intro n
  induction n with
  | zero => intro a e; exact ⟨a, by simpa using e.symm⟩
  | succ n ih =>
    intro a e
    have d : w ^ (n + 1) ∣ a ^ p.natDegree :=
      Polynomial.dvd_pow_natDegree_of_eval₂_eq_zero inj hp (w ^ (n + 1)) a x hpx (by rw [mul_comm]; exact e)
    have hw : w ∣ a := by
      have d1 : w ∣ a ^ p.natDegree := (dvd_pow_self w n.succ_ne_zero).trans d
      rcases Nat.eq_zero_or_pos p.natDegree with h0 | h0
      · rw [h0, pow_zero] at d1; exact d1.trans (one_dvd a)
      · have : IsNilpotent (Ideal.Quotient.mk (Ideal.span {w}) a) := ⟨p.natDegree, by
          rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]; exact d1⟩
        rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]; exact this.eq_zero
    obtain ⟨c, rfl⟩ := hw
    refine ih c ?_
    have u : IsUnit (algebraMap R RK w) := IsLocalization.Away.algebraMap_isUnit w
    apply u.mul_left_cancel
    rw [map_mul] at e
    rw [← e, pow_succ', map_mul]; ring
end EichlerShimuraIwahori.IntegralClosureLocalization
end
end
section
open MvPolynomial
noncomputable section
namespace EichlerShimuraIwahori.LinearFormProductCount
variable {T T' : Type} [CommRing T] [CommRing T'] {J : Type} [Fintype J] {b : ℕ}
def monicLinearForm (l : Fin b → T) : MvPolynomial (Option (Fin b)) T := X none - ∑ i, C (l i) * X (some i)
def linearFormProduct₂ (l : J → Fin b → T) (n : J → ℕ) : MvPolynomial (Option (Fin b)) T := ∏ a, monicLinearForm (l a) ^ n a
def linearFormProductDiff (l : J → Fin b → T) (m : J → ℤ) : MvPolynomial (Option (Fin b)) T :=
  linearFormProduct₂ l (fun a => (m a).toNat) - linearFormProduct₂ l (fun a => (-m a).toNat)
theorem map_lin (φ : T →+* T') (l : Fin b → T) : map φ (monicLinearForm l) = monicLinearForm (fun i => φ (l i)) := by
  simp [monicLinearForm, map_sub, map_sum, map_mul, map_X, map_C]
theorem map_linearFormProduct (φ : T →+* T') (l : J → Fin b → T) (n : J → ℕ) :
    map φ (linearFormProduct₂ l n) = linearFormProduct₂ (fun a i => φ (l a i)) n := by
  simp only [linearFormProduct₂, map_prod, map_pow, map_lin]
theorem map_linearFormProductDiff (φ : T →+* T') (l : J → Fin b → T) (m : J → ℤ) :
    map φ (linearFormProductDiff l m) = linearFormProductDiff (fun a i => φ (l a i)) m := by
  simp only [linearFormProductDiff, map_sub, map_linearFormProduct]
theorem prod_sigma_eq_linearFormProduct (l : J → Fin b → T) (n : J → ℕ) :
    ∏ s : (Σ a, Fin (n a)), (X none - ∑ i, C (l s.1 i) * X (some i)) = linearFormProduct₂ l n := by
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun a _ => ?_
  exact Fin.prod_const (n a) (monicLinearForm (l a))
theorem linearFormProduct_eq_prod_fiber {ζ : Type} [DecidableEq ζ] (Z : J → ζ) (l : J → Fin b → T) (n : J → ℕ) : linearFormProduct₂ l n = ∏ z ∈ Finset.univ.image Z,
      ∏ a ∈ Finset.univ.filter (fun a => Z a = z), monicLinearForm (l a) ^ n a :=
  (Finset.prod_fiberwise_of_maps_to (fun a _ => Finset.mem_image_of_mem Z (Finset.mem_univ a)) _).symm
open Classical in
theorem linearFormProductDiff_eq_zero {ζ : Type} (Z : J → ζ) (l : J → Fin b → T) (m : J → ℤ) (hZ : ∀ a a', Z a = Z a' → l a = l a')
    (hm : ∀ z, ∑ a, (if Z a = z then m a else 0) = 0) : linearFormProductDiff l m = 0 := by
  classical
  have hm : ∀ z, ∑ a, (if Z a = z then m a else 0) = 0 := fun z => by convert hm z
  rw [linearFormProductDiff, sub_eq_zero, linearFormProduct_eq_prod_fiber Z l, linearFormProduct_eq_prod_fiber Z l]
  refine Finset.prod_congr rfl fun z hz => ?_
  obtain ⟨a₀, -, rfl⟩ := Finset.mem_image.1 hz
  have e : ∀ (n : J → ℕ), ∏ a ∈ Finset.univ.filter (fun a => Z a = Z a₀), monicLinearForm (l a) ^ n a =
      monicLinearForm (l a₀) ^ ∑ a ∈ Finset.univ.filter (fun a => Z a = Z a₀), n a := fun n => by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun a ha => ?_
    rw [hZ a a₀ (Finset.mem_filter.1 ha).2]
  rw [e, e]
  congr 1
  have h := hm (Z a₀)
  rw [← Finset.sum_filter] at h
  have : ((∑ a ∈ Finset.univ.filter (fun a => Z a = Z a₀), (m a).toNat : ℕ) : ℤ) =
      ((∑ a ∈ Finset.univ.filter (fun a => Z a = Z a₀), (-m a).toNat : ℕ) : ℤ) := by
    push_cast
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← h]
    refine Finset.sum_congr rfl fun a _ => ?_
    omega
  exact_mod_cast this
theorem count (m : J → ℤ) (P : J → Prop) [DecidablePred P]
    (σ : (Σ a, Fin (m a).toNat) ≃ (Σ a, Fin (-m a).toNat)) (hσ : ∀ s, P (σ s).1 ↔ P s.1) :
    ∑ a, (if P a then m a else 0) = 0 := by
  have key : ∀ n : J → ℕ, ((∑ a, if P a then n a else 0 : ℕ) : ℤ) =
      ∑ s : (Σ a, Fin (n a)), if P s.1 then 1 else 0 := fun n => by
    rw [Fintype.sum_sigma]; push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  have h1 := key (fun a => (m a).toNat)
  have h2 := key (fun a => (-m a).toNat)
  have h3 : (∑ s : (Σ a, Fin (m a).toNat), if P s.1 then (1 : ℤ) else 0) =
      ∑ s : (Σ a, Fin (-m a).toNat), if P s.1 then (1 : ℤ) else 0 := by
    rw [← σ.sum_comp]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [hσ]
  have : ∑ a, (if P a then m a else 0) = ((∑ a, if P a then (m a).toNat else 0 : ℕ) : ℤ) -
      ((∑ a, if P a then (-m a).toNat else 0 : ℕ) : ℤ) := by
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> omega
  rw [this, h1, h2, h3, sub_self]
end EichlerShimuraIwahori.LinearFormProductCount
end
end
section
open TensorProduct
set_option linter.style.haveILetI false
noncomputable section
namespace EichlerShimuraIwahori.SpreadingDescent
open EichlerShimuraIwahori.IntegralClosureLocalization
variable {O k Ω R E : Type} [CommRing O] [IsNoetherianRing O] [IsReduced O] [Field k] [Algebra O k] (ϖ : O)
  [IsLocalization.Away ϖ k] [Field Ω] [IsAlgClosed Ω] (ι : k →+* Ω) [CommRing R] [Algebra O R] [Algebra.Smooth O R]
  [CommRing E] [Algebra R E] [Algebra O E] [IsScalarTower O R E] [Algebra.Etale R E]

theorem desc (hu : IsUnit (algebraMap O E ϖ))
    (hs : ∀ ψ : R →+* Ω, ψ.comp (algebraMap O R) = ι.comp (algebraMap O k) →
      ∃ φ : E →+* Ω, φ.comp (algebraMap R E) = ψ) (h : E)
    (hp : ∀ φ φ' : E →+* Ω, φ.comp (algebraMap O E) = ι.comp (algebraMap O k) →
      φ.comp (algebraMap R E) = φ'.comp (algebraMap R E) → φ h = φ' h)
    (hi : IsIntegral R h) (htf : ∀ x : R, algebraMap O R ϖ * x = 0 → x = 0)
    (hred : IsReduced (R ⧸ Ideal.span {algebraMap O R ϖ})) : ∃ r : R, algebraMap R E r = h := by
  set w := algebraMap O R ϖ
  let L := Localization.Away w
  have hu' : IsUnit (algebraMap R E w) := by rwa [← IsScalarTower.algebraMap_apply]
  letI : Algebra L E := (IsLocalization.Away.lift w hu').toAlgebra
  haveI : IsScalarTower R L E := IsScalarTower.of_algebraMap_eq fun a => (IsLocalization.lift_eq _ a).symm
  haveI : IsScalarTower O L E := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply O R E, IsScalarTower.algebraMap_apply O R L,
      ← IsScalarTower.algebraMap_apply R L E]
  haveI : Algebra.Etale L E := Algebra.Etale.of_restrictScalars R L E
  haveI : Algebra.FiniteType O R := inferInstance
  haveI : Algebra.FiniteType O L := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  have huL : IsUnit (algebraMap O L ϖ) := by
    rw [IsScalarTower.algebraMap_apply O R L]; exact IsLocalization.Away.algebraMap_isUnit w
  have ext : ∀ ψ : L →+* Ω, ψ.comp (algebraMap O L) = ι.comp (algebraMap O k) →
      ∃ φ : E →+* Ω, φ.comp (algebraMap L E) = ψ := fun ψ hψ => by
    obtain ⟨φ, hφ⟩ := hs (ψ.comp (algebraMap R L)) (by
      rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, hψ])
    exact ⟨φ, IsLocalization.ringHom_ext (Submonoid.powers w) (by
      rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, hφ])⟩
  haveI : Module.FaithfullyFlat L E := by
    refine (Module.FaithfullyFlat.iff_flat_and_proper_ideal _ _).2 ⟨inferInstance, fun I hI hIE => ?_⟩
    obtain ⟨m, hm, hIm⟩ := I.exists_le_maximal hI
    obtain ⟨ψ, h1, h2⟩ := pt_loc ϖ ι huL m
    obtain ⟨φ, hφ⟩ := ext ψ h1
    have key : ∀ x ∈ I • (⊤ : Submodule L E), φ x = 0 := fun x hx =>
      Submodule.smul_induction_on hx (fun a ha y _ => by
        rw [Algebra.smul_def, map_mul, ← RingHom.comp_apply, hφ, h2 a (hIm ha), zero_mul])
        (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
    have h1' : (1 : E) ∈ I • (⊤ : Submodule L E) := by rw [hIE]; exact Submodule.mem_top
    exact one_ne_zero ((map_one φ).symm.trans (key 1 h1'))
  haveI : Algebra.Smooth O E := Algebra.Smooth.comp O R E
  haveI : Algebra.Smooth O (E ⊗[L] E) := Algebra.Smooth.comp O E (E ⊗[L] E)
  haveI : IsReduced (E ⊗[L] E) := Algebra.Smooth.isReduced_of_isReduced_of_isNoetherianRing O _
  haveI : Algebra.FiniteType O E := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  haveI : Algebra.FiniteType O (E ⊗[L] E) := Algebra.FiniteType.trans (S := E) inferInstance inferInstance
  have hT : IsUnit (algebraMap O (E ⊗[L] E) ϖ) := by
    rw [IsScalarTower.algebraMap_apply O E (E ⊗[L] E)]; exact hu.map _
  have z : h ⊗ₜ[L] (1 : E) - 1 ⊗ₜ h = 0 := nullstellensatz_eq_zero_of_isUnit ϖ ι hT _ fun φT hφT => by
    let φ : E →+* Ω := φT.comp Algebra.TensorProduct.includeLeftRingHom
    let φ' : E →+* Ω := φT.comp (Algebra.TensorProduct.includeRight (R := L) (A := E)).toRingHom
    have e1 : φ.comp (algebraMap O E) = ι.comp (algebraMap O k) := by
      rw [← hφT, IsScalarTower.algebraMap_eq O E (E ⊗[L] E)]; rfl
    have e2 : φ.comp (algebraMap L E) = φ'.comp (algebraMap L E) := RingHom.ext fun a => by
      simp only [φ, φ', RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
      congr 1
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
    have e3 : φ h = φ' h := hp φ φ' e1 (by
      rw [IsScalarTower.algebraMap_eq R L E, ← RingHom.comp_assoc, e2, RingHom.comp_assoc])
    rw [map_sub, sub_eq_zero]; exact e3
  have hEsq := Algebra.IsEffective.of_faithfullyFlat L E
  obtain ⟨x, hx⟩ := (hEsq h).1 (by rw [Algebra.TensorProduct.includeLeftSubRight_apply]; exact z)
  change algebraMap L E x = h at hx
  haveI : Algebra.Smooth O L := Algebra.Smooth.comp O R L
  haveI : IsReduced L := Algebra.Smooth.isReduced_of_isReduced_of_isNoetherianRing O L
  have inj : Function.Injective (algebraMap L E) := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => nullstellensatz_eq_zero_of_isUnit ϖ ι huL a fun ψ hψ => ?_
    obtain ⟨φ, hφ⟩ := ext ψ hψ
    rw [← hφ, RingHom.comp_apply, ha, map_zero]
  have hxi : IsIntegral R x := by
    obtain ⟨p, hp1, hp2⟩ := hi
    refine ⟨p, hp1, inj ?_⟩
    rw [map_zero, Polynomial.hom_eval₂, ← IsScalarTower.algebraMap_eq, hx]; exact hp2
  have htf' : ∀ y : R, w * y = 0 → y = 0 := htf
  obtain ⟨r, hr⟩ := exists_algebraMap_eq_of_isIntegral_away_of_reduced w htf' hred x hxi
  exact ⟨r, by rw [IsScalarTower.algebraMap_apply R L E, hr, hx]⟩
end EichlerShimuraIwahori.SpreadingDescent
end
end
section
open TensorProduct
set_option linter.style.haveILetI false
noncomputable section
namespace EichlerShimuraIwahori.ReducedFibreVanishing
open EichlerShimuraIwahori.IntegralClosureLocalization
variable {O R : Type} [CommRing O] [CommRing R] [Algebra O R] [Algebra.Smooth O R] (ϖ : O)

theorem torsion_eq_zero_of_algebraMap_mul_eq_zero [IsDomain O] (hϖ : ϖ ≠ 0) : ∀ x : R, algebraMap O R ϖ * x = 0 → x = 0 := by
  have h1 : IsSMulRegular O ϖ := fun a b e => mul_left_cancel₀ hϖ e
  have h2 := IsSMulRegular.of_flat (S := R) h1
  intro x hx
  exact h2 (by simpa [smul_eq_mul] using hx)

theorem redFib (hm : (Ideal.span {ϖ}).IsMaximal) : IsReduced (R ⧸ Ideal.span {algebraMap O R ϖ}) := by
  letI : Field (O ⧸ Ideal.span {ϖ}) := Ideal.Quotient.field _
  haveI : IsReduced ((O ⧸ Ideal.span {ϖ}) ⊗[O] R) :=
    Algebra.Smooth.isReduced_of_isReduced_of_isNoetherianRing (O ⧸ Ideal.span {ϖ}) _
  have e : Ideal.span {algebraMap O R ϖ} = (Ideal.span {ϖ}).map (algebraMap O R) := by
    rw [Ideal.map_span, Set.image_singleton]
  let g : R ⧸ Ideal.span {algebraMap O R ϖ} ≃+* (O ⧸ Ideal.span {ϖ}) ⊗[O] R :=
    (Ideal.quotEquivOfEq e).trans ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot R (Ideal.span {ϖ})).toRingEquiv.trans
      (Algebra.TensorProduct.comm O R (O ⧸ Ideal.span {ϖ})).toRingEquiv)
  exact isReduced_of_injective g.toRingHom g.injective

theorem vanish [Algebra.FiniteType O R] {Ω : Type} [Field Ω] [IsAlgClosed Ω] (hm : (Ideal.span {ϖ}).IsMaximal)
    (res : O →+* Ω) (hres : res ϖ = 0) (r : R)
    (hv : ∀ ψ : R →+* Ω, ψ.comp (algebraMap O R) = res → ψ r = 0) : algebraMap O R ϖ ∣ r := by
  letI : Field (O ⧸ Ideal.span {ϖ}) := Ideal.Quotient.field _
  haveI := redFib (R := R) ϖ hm
  have hle : Ideal.span {ϖ} ≤ (Ideal.span {algebraMap O R ϖ}).comap (algebraMap O R) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact Ideal.subset_span rfl
  letI : Algebra (O ⧸ Ideal.span {ϖ}) (R ⧸ Ideal.span {algebraMap O R ϖ}) :=
    (Ideal.quotientMap _ (algebraMap O R) hle).toAlgebra
  haveI : IsScalarTower O (O ⧸ Ideal.span {ϖ}) (R ⧸ Ideal.span {algebraMap O R ϖ}) :=
    IsScalarTower.of_algebraMap_eq fun a => rfl
  haveI : Algebra.FiniteType O (R ⧸ Ideal.span {algebraMap O R ϖ}) := Algebra.FiniteType.trans (S := R)
    inferInstance (Algebra.FiniteType.of_surjective (Algebra.ofId R _) Ideal.Quotient.mk_surjective)
  haveI : Algebra.FiniteType (O ⧸ Ideal.span {ϖ}) (R ⧸ Ideal.span {algebraMap O R ϖ}) :=
    Algebra.FiniteType.of_restrictScalars_finiteType O _ _
  have hle' : Ideal.span {ϖ} ≤ RingHom.ker res := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact hres
  let ι : O ⧸ Ideal.span {ϖ} →+* Ω := Ideal.Quotient.lift _ res hle'
  have z := nullstellensatz_eq_zero_of_field ι (Ideal.Quotient.mk _ r) fun φ hφ => by
    have := hv (φ.comp (Ideal.Quotient.mk _)) (RingHom.ext fun a => by
      show φ (algebraMap (O ⧸ Ideal.span {ϖ}) (R ⧸ Ideal.span {algebraMap O R ϖ}) (Ideal.Quotient.mk _ a)) = res a
      rw [← RingHom.comp_apply, hφ]; exact Ideal.Quotient.lift_mk _ _ _)
    simpa using this
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]; exact z
end EichlerShimuraIwahori.ReducedFibreVanishing
end
end
section
noncomputable section
namespace EichlerShimuraIwahori.SectionAnnihilatorFactor
variable {A : Type} [CommRing A]

def quotientOneSubSection (e : A) (t : A ⧸ Ideal.span {1 - e}) : A := e * Function.surjInv Ideal.Quotient.mk_surjective t

theorem kill {e : A} (he : IsIdempotentElem e) {x : A} (hx : x ∈ Ideal.span {1 - e}) : e * x = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  linear_combination (-c) * he.eq

theorem sec_mk {e : A} (he : IsIdempotentElem e) (a : A) : quotientOneSubSection e (Ideal.Quotient.mk _ a) = e * a := by
  have h := Function.surjInv_eq (Ideal.Quotient.mk_surjective (I := Ideal.span {1 - e})) (Ideal.Quotient.mk _ a)
  rw [Ideal.Quotient.eq] at h
  have := kill he h
  rw [quotientOneSubSection]; linear_combination this

theorem sec_mul {e : A} (he : IsIdempotentElem e) (t s : A ⧸ Ideal.span {1 - e}) : quotientOneSubSection e (t * s) = quotientOneSubSection e t * quotientOneSubSection e s := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective t
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective s
  rw [← map_mul, sec_mk he, sec_mk he, sec_mk he]
  linear_combination (-a * c) * he.eq

theorem sec_add {e : A} (he : IsIdempotentElem e) (t s : A ⧸ Ideal.span {1 - e}) : quotientOneSubSection e (t + s) = quotientOneSubSection e t + quotientOneSubSection e s := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective t
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective s
  rw [← map_add, sec_mk he, sec_mk he, sec_mk he]; ring

theorem sec_zero {e : A} (he : IsIdempotentElem e) : quotientOneSubSection e 0 = 0 := by
  rw [← map_zero (Ideal.Quotient.mk (Ideal.span {1 - e})), sec_mk he, mul_zero]

theorem sec_one {e : A} (he : IsIdempotentElem e) : quotientOneSubSection e 1 = e := by
  rw [← map_one (Ideal.Quotient.mk (Ideal.span {1 - e})), sec_mk he, mul_one]

theorem sec_sum {e : A} (he : IsIdempotentElem e) {ι : Type} (s : Finset ι) (t : ι → A ⧸ Ideal.span {1 - e}) :
    quotientOneSubSection e (∑ i ∈ s, t i) = ∑ i ∈ s, quotientOneSubSection e (t i) :=
  map_sum (AddMonoidHom.mk' (quotientOneSubSection e) (sec_add he)) t s

theorem e_mul_sec {e : A} (he : IsIdempotentElem e) (t : A ⧸ Ideal.span {1 - e}) : e * quotientOneSubSection e t = quotientOneSubSection e t := by
  rw [quotientOneSubSection, ← mul_assoc, he.eq]

theorem bind {n : ℕ} (e : Fin n → A) (he : CompleteOrthogonalIdempotents e) (m : Fin n → ℕ)
    (e' : ∀ j, Fin (m j) → A ⧸ Ideal.span {1 - e j}) (he' : ∀ j, CompleteOrthogonalIdempotents (e' j)) :
    CompleteOrthogonalIdempotents (fun t : (Σ j, Fin (m j)) => quotientOneSubSection (e t.1) (e' t.1 t.2)) := by
  have hi := fun j => he.idem j
  refine ⟨⟨fun t => ?_, fun t t' htt => ?_⟩, ?_⟩
  · show quotientOneSubSection _ _ * quotientOneSubSection _ _ = quotientOneSubSection _ _
    rw [← sec_mul (hi t.1), ((he' t.1).idem t.2).eq]
  · obtain ⟨j, r⟩ := t
    obtain ⟨j', r'⟩ := t'
    by_cases hj : j = j'
    · subst hj
      have hr : r ≠ r' := fun h => htt (by rw [h])
      show quotientOneSubSection _ _ * quotientOneSubSection _ _ = 0
      rw [← sec_mul (hi j), (he' j).ortho hr, sec_zero (hi j)]
    · show quotientOneSubSection _ _ * quotientOneSubSection _ _ = 0
      rw [← e_mul_sec (hi j), ← e_mul_sec (hi j')]
      have : e j * e j' = 0 := he.ortho hj
      linear_combination (quotientOneSubSection (e j) (e' j r) * quotientOneSubSection (e j') (e' j' r')) * this
  · rw [Fintype.sum_sigma]
    simp only
    rw [← he.complete]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sec_sum (hi j), (he' j).complete, sec_one (hi j)]

theorem factor {e : A} (he : IsIdempotentElem e) (t : A ⧸ Ideal.span {1 - e}) {A' : Type} [CommRing A']
    (g : A →+* A') (hg : g (quotientOneSubSection e t) = 1) :
    ∃ g' : A ⧸ Ideal.span {1 - e} →+* A', g'.comp (Ideal.Quotient.mk _) = g ∧ g' t = 1 := by
  have h1 : g e = 1 := by
    have h2 : g e * g (Function.surjInv Ideal.Quotient.mk_surjective t) = 1 := by rw [← map_mul]; exact hg
    calc g e = g e * (g e * g (Function.surjInv Ideal.Quotient.mk_surjective t)) := by rw [h2, mul_one]
      _ = g (e * e) * g (Function.surjInv Ideal.Quotient.mk_surjective t) := by rw [map_mul]; ring
      _ = 1 := by rw [he.eq, h2]
  have hk : ∀ a ∈ Ideal.span {1 - e}, g a = 0 := fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, map_sub, map_one, h1, sub_self, mul_zero]
  refine ⟨Ideal.Quotient.lift _ g hk, RingHom.ext fun a => Ideal.Quotient.lift_mk (Ideal.span {1 - e}) g hk, ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective t
  rw [Ideal.Quotient.lift_mk]
  rw [sec_mk he, map_mul, h1, one_mul] at hg
  exact hg

theorem drop {ι : Type} [Fintype ι] (e : ι → A) (he : CompleteOrthogonalIdempotents e) :
    ∃ (r : ℕ) (e'' : Fin r → A), CompleteOrthogonalIdempotents e'' ∧ ∀ j, ∃ i, e'' j = e i ∧ e i ≠ 0 := by
  classical
  let eq := Fintype.equivFin {i // e i ≠ 0}
  refine ⟨_, fun j => e (eq.symm j).1, ⟨⟨fun j => he.idem _, fun j j' hj => he.ortho fun h => hj ?_⟩, ?_⟩,
    fun j => ⟨_, rfl, (eq.symm j).2⟩⟩
  · exact eq.symm.injective (Subtype.ext h)
  · rw [Equiv.sum_comp eq.symm (fun i => e i.1), ← he.complete,
      ← Finset.sum_subtype (Finset.univ.filter fun i => e i ≠ 0) (fun i => by simp) e, Finset.sum_filter_ne_zero]
end EichlerShimuraIwahori.SectionAnnihilatorFactor
end
end
section
open scoped Matrix Classical Topology
open AutomorphyLiftingStatement UnitarySimilitudeShimura.Cl UnitaryTraceFormula.SmallMatrixCongruences Crystallinity.HeckeEigenvalueField₂
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.TwistedTranslationSum
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {G Γ κ κ' : Type} [Group G] [Group Γ] [Fintype κ] [DecidableEq κ]
  [Fintype κ'] [DecidableEq κ'] [TopologicalSpace G] [IsTopologicalGroup G] {j : Γ →* G}
def ScaledTwistedTranslationSum (τ : G →* Matrix κ κ ℂ) (c : ℂ) (J : Finset G) : Module.End ℂ (G → κ → ℂ) where
  toFun f x := c • ∑ a ∈ J, τ a *ᵥ f (x * a)
  map_add' f g := by
    funext x
    simp only [Pi.add_apply, Matrix.mulVec_add, Finset.sum_add_distrib, smul_add]
  map_smul' d f := by
    funext x
    simp only [Pi.smul_apply, Matrix.mulVec_smul, ← Finset.smul_sum, RingHom.id_apply]
    rw [smul_comm]
theorem scaledTwistedTranslationSum_apply (τ : G →* Matrix κ κ ℂ) (c : ℂ) (J : Finset G) (f x) :
    ScaledTwistedTranslationSum τ c J f x = c • ∑ a ∈ J, τ a *ᵥ f (x * a) := rfl
theorem ctr_scaledTwistedTranslationSum {τ : G →* Matrix κ κ ℂ} {c : ℂ} {J : Finset G} (h : ∀ a ∈ J, ∀ y z, ‖ι.symm (c * τ a y z)‖ ≤ 1) :
    HasOperatorNormLe₂ ι 1 (ScaledTwistedTranslationSum τ c J) := fun f r hf x y => by
  have r0 : 0 ≤ r := (norm_nonneg _).trans (hf x y)
  rw [one_mul, scaledTwistedTranslationSum_apply]
  have e : (c • ∑ a ∈ J, τ a *ᵥ f (x * a)) y = ∑ a ∈ J, ∑ z, c * τ a y z * f (x * a) z := by
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum, Matrix.mulVec, dotProduct, mul_assoc]
  rw [e, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg r0 fun a ha => ?_
  rw [map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg r0 fun z _ => ?_
  rw [map_mul, norm_mul]
  exact (mul_le_mul (h a ha y z) (hf _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul r)
theorem scaledTwistedTranslationSum_tw (τ : G →* Matrix κ κ ℂ) (c : ℂ) (J : Finset G) (F) : ScaledTwistedTranslationSum τ c J (tw τ F) = c • tw τ (TT J F) := by
  funext x
  show c • ∑ a ∈ J, τ a *ᵥ tw τ F (x * a) = c • (τ x⁻¹ *ᵥ ∑ a ∈ J, F (x * a))
  rw [Matrix.mulVec_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [twist_apply_mul_right, Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mulVec]
theorem scaledTwistedTranslationSum_mulVec {τ : G →* Matrix κ κ ℂ} {τ' : G →* Matrix κ' κ' ℂ} {J : Finset G} (c : ℂ) (A : Matrix κ' κ ℂ)
    (hA : ∀ a ∈ J, A * τ a = τ' a * A) (f : G → κ → ℂ) :
    ScaledTwistedTranslationSum τ' c J (fun g => A *ᵥ f g) = fun g => A *ᵥ ScaledTwistedTranslationSum τ c J f g := by
  funext x
  rw [scaledTwistedTranslationSum_apply, scaledTwistedTranslationSum_apply, Matrix.mulVec_smul, Matrix.mulVec_sum]
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hA a ha]
theorem coreX (hc : ∃ Q : Set G, IsCompact Q ∧ ∀ g, ∃ γ, ∃ q ∈ Q, g = j γ * q)
    {τ : G →* Matrix κ κ ℂ} {τ' : G →* Matrix κ' κ' ℂ} (hτ : ∀ a b, Continuous fun g => ι.symm (τ g a b))
    (hτ' : ∀ a b, Continuous fun g => ι.symm (τ' g a b)) {F} (hl : ∀ γ g, F (j γ * g) = τ (j γ) *ᵥ F g) (F0 : F ≠ 0)
    (W₀ : Subgroup G) (oW : IsOpen (W₀ : Set G)) (hW : ∀ u ∈ W₀, ∀ g, F (g * u) = F g)
    (K : Subgroup G) (cK : IsCompact (K : Set G)) (oK : IsOpen (K : Set G))
    (U₀ : Set G) (hU : ∀ g ∈ U₀, g ∈ W₀ ∧ g ∈ K) {I : Type} (JJ : I → Finset G)
    (hA : ∀ v : κ → ℂ, v ≠ 0 → ∃ A : Matrix κ' κ ℂ, A *ᵥ v ≠ 0 ∧ (∀ g ∈ U₀, A * τ g = τ' g * A) ∧
      ∀ i, ∀ g ∈ JJ i, A * τ g = τ' g * A) (c : I → ℂ)
    (hJ : ∀ i, ∀ g ∈ JJ i, (∀ a b, ‖ι.symm (c i * τ g a b)‖ ≤ 1) ∧ ∀ a b, ‖ι.symm (c i * τ' g a b)‖ ≤ 1)
    (t : I → ℂ) (ht : ∀ i, TT (JJ i) F = t i • F) {β : Type} (P : β → (I → ℂ) → Prop)
    (lev : ∀ W : Subgroup G, IsOpen (W : Set G) → U₀ ⊆ W → ∀ k₀, ∃ (U : Subgroup G) (k : ℕ) (χ : G → ZMod (l ^ k)), U ≤ W ∧
      k₀ ≤ k ∧ (∀ γ g, g⁻¹ * j γ * g ∈ U → γ = 1) ∧ (∀ u ∈ U, ∀ v ∈ U, χ (u * v) = χ u + χ v) ∧
      ∀ ψ : AddChar (ZMod (l ^ k)) ℂ, ψ ≠ 1 → ∀ Φ : G → κ' → ℂ, (∀ γ g, Φ (j γ * g) = τ' (j γ) *ᵥ Φ g) →
        (∀ u ∈ U, ∀ g, Φ (g * u) = ψ (χ u) • Φ g) → Φ ∈ Submodule.span ℂ {Ψ | IsEquivariantSmoothForm j (τ'.comp j) Ψ ∧ Ψ ≠ 0 ∧
          ∃ b s, P b s ∧ ∀ i, TT (JJ i) Ψ = s i • Ψ}) :
    ∃ α : I → Ol l, (∀ i, ι (α i) = c i * t i) ∧ ∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (y : J → β) (b : J → I → Ol l),
      (∀ x, ∃ s, P (y x) s ∧ ∀ i, ι (b x i) = c i * s i) ∧
      ∀ Q, (∀ x, MvPolynomial.eval (b x) Q = 0) → (l : Ol l) ^ m ∣ MvPolynomial.eval α Q := by
  obtain ⟨r, r0, hr⟩ := tw_bd (ι := ι) hc hτ (F := F) ⟨hl, W₀, oW, hW⟩
  have TF : ∀ i, ScaledTwistedTranslationSum τ (c i) (JJ i) (tw τ F) = (c i * t i) • tw τ F := fun i => by
    rw [scaledTwistedTranslationSum_tw, ht, map_smul, smul_smul]
  let α : I → Ol l := fun i => ⟨ι.symm (c i * t i), int_eig (ctr_scaledTwistedTranslationSum fun g hg => (hJ i g hg).1) hr (tw_ne F0) (TF i)⟩
  have hα : ∀ i, ι (α i) = c i * t i := fun i => ι.apply_symm_apply _
  refine ⟨α, hα, fun m => ?_⟩
  obtain ⟨x₀, hx⟩ := Function.ne_iff.1 (tw_ne (τ := τ) F0)
  obtain ⟨A, A0, A1, A2⟩ := hA _ hx
  obtain ⟨a, ha⟩ := Function.ne_iff.1 A0
  let f : G → κ' → ℂ := fun g => A *ᵥ tw τ F g
  let cA := ‖fun x : κ' × κ => ι.symm (A x.1 x.2)‖
  have hf : Bd ι f (cA * r) := fun g y => padicNorm_mulVec_le_of_nonneg (norm_nonneg _) r0.le
    (fun a b => norm_le_pi_norm (fun x : κ' × κ => ι.symm (A x.1 x.2)) (a, b)) (hr g) y
  generalize cA * r = r' at hf
  have p0 : 0 < ‖ι.symm (f x₀ a)‖ := norm_pos_iff.2 (by simpa using ha)
  have r0' : 0 < r' := p0.trans_le (hf _ _)
  have l0 : (l : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have l1 : ‖(l : Ql l)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[l] (Ql l)), norm_algebraMap']; exact Padic.norm_p_lt_one
  set η := ‖(l : Ql l) ^ m‖ * ‖ι.symm (f x₀ a)‖ with hη
  have η0 : 0 < η := mul_pos (norm_pos_iff.2 (pow_ne_zero _ l0)) p0
  have η1 : η ≤ r' := (mul_le_of_le_one_left p0.le (by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) l1.le)).trans (hf _ _)
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one (div_pos η0 r0') l1
  obtain ⟨W₁, o1, w1, w2⟩ := exW hτ hτ' A K cK oK (div_pos η0 r0)
  obtain ⟨U, k, χ, UW, kk, fr, χm, up⟩ := lev (W₀ ⊓ W₁) (oW.inter o1) (fun g hg => ⟨(hU g hg).1, w1 g (hU g hg).2 (A1 g hg)⟩) k₀
  have : NeZero (l ^ k) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  obtain ⟨s, sU, hs⟩ := sec j U fr
  let H : G → κ' → ℂ := fun g => τ' (s g)⁻¹ *ᵥ f (g * (s g)⁻¹)
  let Φ : AddChar (ZMod (l ^ k)) ℂ → G → κ' → ℂ := fun ψ g => ψ (χ (s g)) • τ' (g * (s g)⁻¹) *ᵥ f (g * (s g)⁻¹)
  let Hz : ZMod (l ^ k) → G → κ' → ℂ := fun z g => if χ (s g) = z then H g else 0
  have fl : ∀ γ g, f (j γ * g) = f g := fun γ g => by simp only [f, tw_left hl]
  have e1 : ∀ ψ, tw τ' (Φ ψ) = ∑ z, ψ z • Hz z := fun ψ => funext fun g => by
    simp only [tw_apply, Φ, Hz, H, Finset.sum_apply, Pi.smul_apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← map_mul,
      inv_mul_cancel_left, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have e2 : ∑ z, Hz z = H := funext fun g => by simp [Hz, Finset.sum_apply]
  have b1 : Bd ι (f - H) η := fun g y => by
    have w := UW (sU g)
    have q1 : tw τ F g = τ (s g)⁻¹ *ᵥ tw τ F (g * (s g)⁻¹) := by
      conv_lhs => rw [← inv_mul_cancel_right g (s g), twist_apply_mul_right, hW _ w.1]
      rfl
    have q : (f - H) g = (A * τ (s g)⁻¹ - τ' (s g)⁻¹ * A) *ᵥ tw τ F (g * (s g)⁻¹) := by
      simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← q1, Pi.sub_apply, f, H]
    rw [q]
    exact (padicNorm_mulVec_le_of_nonneg (div_pos η0 r0).le r0.le (w2 _ (inv_mem w.2)) (hr _) y).trans_eq (div_mul_cancel₀ _ r0.ne')
  have b2 : Bd ι (Hz 0) r' := fun g y => by
    by_cases e : χ (s g) = 0
    · have := (hf.add ((b1.smul (-1)).mono (s := r') fun _ => by simpa using η1)) g y
      simpa [Hz, e] using this
    · simpa [Hz, e] using r0'.le
  have sp : ∀ ψ : {ψ : AddChar (ZMod (l ^ k)) ℂ // ψ ≠ 1}, _ := fun ψ => Submodule.mem_span_set'.1 (up ψ.1 ψ.2 (Φ ψ.1)
    (fun γ g => by
      have := hs γ g 1 (one_mem _)
      rw [mul_one, mul_one] at this
      simp only [Φ, this, mul_assoc, fl, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← map_mul])
    fun u hu g => by
      have := hs 1 g u hu
      rw [map_one, one_mul] at this
      simp only [Φ, this, χm _ (sU g) u hu, AddChar.map_add_eq_mul, mul_inv_rev, mul_assoc, mul_inv_cancel_left, smul_smul]
      congr 1; ring)
  choose n cf y hy using sp
  choose b s' Pb hb using fun ψ x => (y ψ x).2.2.2
  have hb' : ∀ ψ x i, ScaledTwistedTranslationSum τ' (c i) (JJ i) (tw τ' (y ψ x).1) = (c i * s' ψ x i) • tw τ' (y ψ x).1 := fun ψ x i => by
    rw [scaledTwistedTranslationSum_tw, hb, map_smul, smul_smul]
  let cc : (Σ ψ, Fin (n ψ)) → I → Ol l := fun x i => ⟨ι.symm (c i * s' x.1 x.2 i),
    (tw_bd (ι := ι) hc hτ' (y x.1 x.2).2.1).elim fun _ h =>
      int_eig (ctr_scaledTwistedTranslationSum fun g hg => (hJ i g hg).2) h.2 (tw_ne (y x.1 x.2).2.2.1) (hb' _ _ i)⟩
  refine ⟨Σ ψ, Fin (n ψ), inferInstance, fun x => b x.1 x.2, cc,
    fun x => ⟨s' x.1 x.2, Pb x.1 x.2, fun i => ι.apply_symm_apply _⟩, fun Q hQ => ?_⟩
  obtain ⟨D, d1, d2⟩ := ex_D (ι := ι) (fun i => ScaledTwistedTranslationSum (κ := κ') τ' (c i) (JJ i)) (fun i => ctr_scaledTwistedTranslationSum fun g hg => (hJ i g hg).2) Q
  have f1 : D H = ((l ^ k : ℕ) : ℂ) • D (Hz 0) := by
    rw [← e2, map_sum]
    refine four (fun z => D (Hz z)) fun ψ h1 => ?_
    simp only [← map_smul, ← map_sum, ← e1]
    rw [← hy ⟨ψ, h1⟩, map_sum, map_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [map_smul, map_smul, d2 _ (cc ⟨⟨ψ, h1⟩, x⟩) fun i => by rw [hb']; exact congrArg (· • _) (ι.apply_symm_apply _).symm, hQ]
    simp
  have f2 : D f = ι (MvPolynomial.eval α Q : Ol l) • f := d2 f α fun i => by
    show ScaledTwistedTranslationSum τ' (c i) (JJ i) (fun g => A *ᵥ tw τ F g) = ι (α i) • fun g => A *ᵥ tw τ F g
    rw [scaledTwistedTranslationSum_mulVec _ A (A2 i), TF i, hα]
    funext g
    simp only [Pi.smul_apply, Matrix.mulVec_smul]
  have f3 : Bd ι (D f) η := by
    rw [← sub_add_cancel f H, map_add, f1]
    refine ((d1 _ _ b1).mono fun _ => by linarith).add (((d1 _ _ b2).smul _).mono fun _ => ?_)
    rw [map_natCast, Nat.cast_pow, norm_pow, one_mul]
    exact (le_div_iff₀ r0').1 ((pow_le_pow_of_le_one (norm_nonneg _) l1.le kk).trans hk₀.le)
  have := f3 x₀ a
  rw [f2, hη] at this
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, norm_mul, RingEquiv.symm_apply_apply] at this
  have h3 := le_of_mul_le_mul_right this p0
  refine ⟨⟨(MvPolynomial.eval α Q : Ol l) / (l : Ql l) ^ m, mem_Ol.2 ?_⟩, Subtype.ext ?_⟩
  · rw [norm_div]; exact div_le_one_of_le₀ h3 (norm_nonneg _)
  · push_cast; field_simp
end EichlerShimuraIwahori.TwistedTranslationSum
end
end
