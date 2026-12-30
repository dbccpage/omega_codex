import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
section

noncomputable section
namespace NormFunctor.FreeQuotientModules
open Finsupp

theorem fr_congr {A B R X κ : Type} [CommRing A] [CommRing B] [CommRing R] [Algebra A B]
    [AddCommGroup X] [Module R X] (s s' : B →+* R) (𝔪 : Ideal A) (r : ℕ) (hr : 𝔪 ^ r = ⊥)
    (hs : ∀ x, s (algebraMap A B x) = s' (algebraMap A B x))
    (hc : ∀ x, s' x - s x ∈ 𝔪.map (s.comp (algebraMap A B)))
    (u : X ≃+ (κ →₀ B)) (hu : ∀ b v, u (s b • v) = b • u v) :
    ∃ u' : X ≃+ (κ →₀ B), ∀ b v, u' (s' b • v) = b • u' v := by
  classical
  let e : κ → X := fun k => u.symm (single k 1)
  let Φ : (κ →₀ B) →+ X := Finsupp.liftAddHom fun k =>
    { toFun := fun x => s' x • e k
      map_zero' := by simp
      map_add' := fun x y => by simp [add_smul] }
  have hΦ1 : ∀ k x, Φ (single k x) = s' x • e k := fun k x => by simp [Φ]
  have hΦ : ∀ b f, Φ (b • f) = s' b • Φ f := by
    intro b f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [smul_add, map_add, hf, hg]
    | single k x => rw [Finsupp.smul_single, smul_eq_mul, hΦ1, hΦ1, map_mul, mul_smul]
  have hI : ∀ t ∈ 𝔪.map (s.comp (algebraMap A B)), ∀ v : X,
      u (t • v) ∈ (𝔪 • ⊤ : Submodule A (κ →₀ B)) := by
    intro t ht
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ht
    · rintro _ ⟨m, hm, rfl⟩ v
      have : u ((s.comp (algebraMap A B)) m • v) = m • u v := by
        simp only [RingHom.comp_apply]
        rw [hu, algebraMap_smul]
      rw [this]
      exact Submodule.smul_mem_smul hm trivial
    · intro v; simp
    · intro x y _ _ hx hy v
      rw [add_smul, map_add]
      exact Submodule.add_mem _ (hx v) (hy v)
    · intro c x _ hx v
      rw [smul_eq_mul, mul_comm, mul_smul]
      exact hx _
  have hd : ∀ f, u (Φ f) - f ∈ (𝔪 • ⊤ : Submodule A (κ →₀ B)) := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      have := Submodule.add_mem _ hf hg
      convert this using 1
      simp only [map_add]; abel
    | single k x =>
      have h1 : single k x = u (s x • e k) := by
        rw [hu]; simp [e]
      have h2 : u (s' x • e k) - single k x = u ((s' x - s x) • e k) := by
        rw [sub_smul, map_sub, ← h1]
      rw [hΦ1, h2]
      exact hI _ (hc x) _
  let ν : Module.End A (κ →₀ B) :=
    { toFun := fun f => u (Φ f) - f
      map_add' := fun f g => by simp only [map_add]; abel
      map_smul' := fun m f => by
        have h1 : m • f = algebraMap A B m • f := (algebraMap_smul B m f).symm
        have h2 : u (Φ (m • f)) = m • u (Φ f) := by
          rw [h1, hΦ, ← hs, hu, algebraMap_smul]
        simp only [RingHom.id_apply, h2, smul_sub] }
  have hν : ∀ f, ν f = u (Φ f) - f := fun _ => rfl
  have hp : ∀ k f, (ν ^ k) f ∈ (𝔪 ^ k • ⊤ : Submodule A (κ →₀ B)) := by
    intro k
    induction k with
    | zero => intro f; simp
    | succ k ih =>
      intro f
      have hpw : (ν ^ (k + 1)) f = ν ((ν ^ k) f) := by
        rw [pow_succ']; rfl
      rw [hpw]
      have hz := ih f
      refine Submodule.smul_induction_on hz ?_ ?_
      · intro m hm t _
        rw [map_smul, pow_succ, Submodule.mul_smul]
        exact Submodule.smul_mem_smul hm (hd t)
      · intro x y hx hy
        rw [map_add]
        exact Submodule.add_mem _ hx hy
  have hnil : IsNilpotent ν := by
    refine ⟨r, LinearMap.ext fun f => ?_⟩
    have := hp r f
    rw [hr, Submodule.bot_smul] at this
    simpa using this
  have hunit : IsUnit (1 + ν) := IsNilpotent.isUnit_one_add (R := Module.End A (κ →₀ B)) hnil
  have hbij : Function.Bijective (⇑(1 + ν : Module.End A (κ →₀ B))) := (Module.End.isUnit_iff _).1 hunit
  have hcomp : (⇑(1 + ν : Module.End A (κ →₀ B))) = u ∘ Φ := by
    funext f
    simp [hν]
  have hΦb : Function.Bijective Φ := by
    rw [hcomp] at hbij
    exact (Function.Bijective.of_comp_iff' u.bijective _).1 hbij
  let w := AddEquiv.ofBijective Φ hΦb
  refine ⟨w.symm, fun b v => ?_⟩
  apply w.injective
  rw [AddEquiv.apply_symm_apply]
  have h1 : w (b • w.symm v) = s' b • w (w.symm v) := hΦ _ _
  rw [h1, AddEquiv.apply_symm_apply]

theorem free_quot {A B R X κ : Type} [CommRing A] [CommRing B] [CommRing R]
    [AddCommGroup X] [Module R X] (s : B →+* R) (ε : B →+* A) (g : A →+* B) (a : A →+* R) (𝔷 : Ideal R)
    (hεg : ∀ x, ε (g x) = x) (hsg : ∀ x, s (g x) = a x) (hz : 𝔷 = (RingHom.ker ε).map s)
    (u : X ≃+ (κ →₀ B)) (hu : ∀ b v, u (s b • v) = b • u v) :
    ∃ v : (X ⧸ (𝔷 • ⊤ : Submodule R X)) ≃+ (κ →₀ A), ∀ (x : A) y, v (a x • y) = x • v y := by
  classical
  let E : X →+ (κ →₀ A) := (Finsupp.mapRange.addMonoidHom (ε : B →+ A)).comp u.toAddMonoidHom
  have hE0 : ∀ v k, E v k = ε (u v k) := fun _ _ => rfl
  have hE : ∀ b v, E (s b • v) = ε b • E v := by
    intro b v
    ext k
    simp [hE0, hu]
  have hsurj : Function.Surjective E := by
    intro f
    refine ⟨u.symm (f.mapRange g (map_zero g)), ?_⟩
    ext k
    simp [hE0, hεg]
  have hk1 : ∀ t ∈ 𝔷, ∀ y, E (t • y) = 0 := by
    intro t ht
    rw [hz] at ht
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ht
    · rintro _ ⟨m, hm, rfl⟩ y
      rw [hE, RingHom.mem_ker.1 hm, zero_smul]
    · intro y; simp
    · intro x y _ _ hx hy v
      rw [add_smul, map_add, hx, hy, add_zero]
    · intro c x _ hx v
      rw [smul_eq_mul, mul_comm, mul_smul]
      exact hx _
  have hk2 : ∀ f : κ →₀ B, (∀ k, ε (f k) = 0) → u.symm f ∈ (𝔷 • ⊤ : Submodule R X) := by
    intro f hf
    rw [← Finsupp.sum_single f, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    have h1 : u.symm (single k (f k)) = s (f k) • u.symm (single k 1) := by
      apply u.injective
      rw [hu]; simp
    rw [h1]
    refine Submodule.smul_mem_smul ?_ trivial
    rw [hz]
    exact Ideal.mem_map_of_mem _ (RingHom.mem_ker.2 (hf k))
  have hker : ∀ y, E y = 0 ↔ y ∈ (𝔷 • ⊤ : Submodule R X) := by
    intro y
    constructor
    · intro h
      have := hk2 (u y) (fun k => by rw [← hE0, h]; rfl)
      simpa using this
    · intro h
      refine Submodule.smul_induction_on h ?_ ?_
      · intro t ht y _
        exact hk1 t ht y
      · intro x y hx hy
        rw [map_add, hx, hy, add_zero]
  let L : X →ₗ[ℤ] (κ →₀ A) := E.toIntLinearMap
  have hL : (𝔷 • ⊤ : Submodule R X).restrictScalars ℤ = LinearMap.ker L := by
    ext y
    simp only [Submodule.restrictScalars_mem, LinearMap.mem_ker]
    exact (hker y).symm
  let v : (X ⧸ (𝔷 • ⊤ : Submodule R X)) ≃+ (κ →₀ A) :=
    (Submodule.Quotient.restrictScalarsEquiv ℤ (𝔷 • ⊤ : Submodule R X)).symm.toAddEquiv.trans
      ((Submodule.quotEquivOfEq _ _ hL).toAddEquiv.trans
        (L.quotKerEquivOfSurjective hsurj).toAddEquiv)
  have hv : ∀ y, v (Submodule.Quotient.mk y) = E y := fun y => rfl
  refine ⟨v, fun x y => ?_⟩
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [← Submodule.Quotient.mk_smul, hv, hv, ← hsg, hE, hεg]
end NormFunctor.FreeQuotientModules
end
end
section

noncomputable section
namespace NormFunctor.AugmentationMap
open IsLocalRing AddMonoidAlgebra

section grp
variable {A G : Type} [CommRing A] [AddCommGroup G]
def augMap : AddMonoidAlgebra A G →+* A :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id A) 1 fun _ _ => Commute.all _ _

theorem augMap_single (g : G) (x : A) : augMap (single g x : AddMonoidAlgebra A G) = x := by
  simp [augMap, AddMonoidAlgebra.liftNCRingHom_single]

theorem augMap_alg (x : A) : augMap (algebraMap A (AddMonoidAlgebra A G) x) = x := by
  rw [AddMonoidAlgebra.coe_algebraMap]
  simp [augMap_single]

theorem augMap_surj : Function.Surjective (augMap : AddMonoidAlgebra A G →+* A) :=
  fun x => ⟨_, augMap_alg x⟩

theorem nil_of_aug (l m : ℕ) (hl : l.Prime) (hlA : IsNilpotent (l : A)) (hG : ∀ g : G, (l ^ m) • g = 0)
    (x : AddMonoidAlgebra A G) (hx : IsNilpotent (augMap x)) : IsNilpotent x := by
  have hlB : IsNilpotent (l : AddMonoidAlgebra A G) := by
    have := hlA.map (algebraMap A (AddMonoidAlgebra A G))
    simpa using this
  have hg : ∀ g : G, IsNilpotent ((single g 1 : AddMonoidAlgebra A G) - 1) := by
    intro g
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hl ((single g 1 : AddMonoidAlgebra A G) - 1) 1 m
    have h1 : (single g 1 : AddMonoidAlgebra A G) ^ l ^ m = 1 := by
      rw [AddMonoidAlgebra.single_pow, hG g, one_pow]; rfl
    rw [sub_add_cancel, h1, one_pow] at hr
    have h2 : ((single g 1 : AddMonoidAlgebra A G) - 1) ^ l ^ m =
        -((l : AddMonoidAlgebra A G) * (((single g 1 : AddMonoidAlgebra A G) - 1) * r)) := by
      linear_combination -hr
    have h3 : IsNilpotent (((single g 1 : AddMonoidAlgebra A G) - 1) ^ l ^ m) := by
      rw [h2]
      exact (Commute.all _ _ |>.isNilpotent_mul_right hlB).neg
    exact IsNilpotent.of_pow h3
  let 𝔑 := nilradical (AddMonoidAlgebra A G)
  have hext : (Ideal.Quotient.mk 𝔑) =
      ((Ideal.Quotient.mk 𝔑).comp (algebraMap A (AddMonoidAlgebra A G))).comp augMap := by
    refine AddMonoidAlgebra.ringHom_ext (fun b => ?_) fun g => ?_
    · simp only [RingHom.comp_apply, augMap_single, AddMonoidAlgebra.coe_algebraMap, Function.comp,
        Algebra.algebraMap_self, RingHom.id_apply]
    · simp only [RingHom.comp_apply, augMap_single, map_one]
      rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk 𝔑), ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (mem_nilradical.2 (hg g))
  have h1 : x - algebraMap A _ (augMap x) ∈ 𝔑 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    exact congrArg (fun f => f x) hext
  have h2 := Ideal.add_mem _ h1 (mem_nilradical.2 (hx.map (algebraMap A (AddMonoidAlgebra A G))))
  rw [sub_add_cancel] at h2
  exact mem_nilradical.1 h2

theorem local_alg [IsLocalRing A] (l m : ℕ) (hl : l.Prime) (hlA : IsNilpotent (l : A))
    (hG : ∀ g : G, (l ^ m) • g = 0) (hn : ∀ x ∈ maximalIdeal A, IsNilpotent x) :
    ∃ _ : IsLocalRing (AddMonoidAlgebra A G),
      maximalIdeal (AddMonoidAlgebra A G) =
        (maximalIdeal A).comap (augMap : AddMonoidAlgebra A G →+* A) := by
  have hmax : ((maximalIdeal A).comap (augMap : AddMonoidAlgebra A G →+* A)).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ augMap_surj
  have hle : ∀ J : Ideal (AddMonoidAlgebra A G), J.IsMaximal →
      J = (maximalIdeal A).comap (augMap : AddMonoidAlgebra A G →+* A) := by
    intro J hJ
    refine (hmax.eq_of_le hJ.ne_top fun x hx => ?_).symm
    exact (nilradical_le_prime J) (mem_nilradical.2 (nil_of_aug l m hl hlA hG x (hn _ hx)))
  have hloc : IsLocalRing (AddMonoidAlgebra A G) :=
    IsLocalRing.of_unique_max_ideal ⟨_, hmax, fun J hJ => hle J hJ⟩
  exact ⟨hloc, hle _ (maximalIdeal.isMaximal _)⟩

omit [AddCommGroup G] in
theorem fin_alg [Finite A] [Finite G] : Finite (AddMonoidAlgebra A G) :=
  have : Finite (G →₀ A) := Finite.of_equiv _ (Finsupp.equivFunOnFinite (α := G) (M := A)).symm
  Finite.of_equiv _ (AddMonoidAlgebra.coeffEquiv (R := A) (M := G)).symm
end grp

section tw
variable {A R ι : Type} [CommRing A] [CommRing R] [Fintype ι] {M : ℕ} [NeZero M]

def chiMap (w : ι → R) (hw : ∀ i, w i ^ M = 1) : Multiplicative (ι → ZMod M) →* R where
  toFun g := ∏ i, w i ^ (g.toAdd i).val
  map_one' := by simp
  map_mul' g h := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    show w i ^ (Multiplicative.toAdd g i + Multiplicative.toAdd h i).val = _
    rw [ZMod.val_add, ← pow_eq_pow_mod _ (hw i), pow_add]

def groupAlgebraCharacterRingHom (a : A →+* R) (w : ι → R) (hw : ∀ i, w i ^ M = 1) : AddMonoidAlgebra A (ι → ZMod M) →+* R :=
  AddMonoidAlgebra.liftNCRingHom a (chiMap w hw) fun _ _ => Commute.all _ _

theorem groupAlgebraCharacterRingHom_alg (a : A →+* R) (w : ι → R) (hw : ∀ i, w i ^ M = 1) (x : A) :
    groupAlgebraCharacterRingHom a w hw (algebraMap A _ x) = a x := by
  rw [AddMonoidAlgebra.coe_algebraMap]
  simp [groupAlgebraCharacterRingHom, AddMonoidAlgebra.liftNCRingHom_single]

theorem groupAlgebraCharacterRingHom_gen [DecidableEq ι] (a : A →+* R) (w : ι → R) (hw : ∀ i, w i ^ M = 1) (i : ι) :
    groupAlgebraCharacterRingHom a w hw (single (Pi.single i 1) 1) = w i := by
  simp only [groupAlgebraCharacterRingHom, AddMonoidAlgebra.liftNCRingHom_single, map_one, one_mul]
  show ∏ j, w j ^ ((Pi.single i 1 : ι → ZMod M) j).val = w i
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
  rw [Pi.single_eq_same, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ (hw i), pow_one]

theorem eq_prod [DecidableEq ι] (g : ι → ZMod M) :
    (single g 1 : AddMonoidAlgebra A (ι → ZMod M)) =
      ∏ i, (single (Pi.single i 1) 1 : AddMonoidAlgebra A (ι → ZMod M)) ^ (g i).val := by
  have h : g = ∑ i, (g i).val • (Pi.single i 1 : ι → ZMod M) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j (fun i _ hi => by simp [hi.symm])
      (by simp)]
    simp only [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  have hO : ∀ h : ι → ZMod M, (single h 1 : AddMonoidAlgebra A (ι → ZMod M)) =
      AddMonoidAlgebra.of A (ι → ZMod M) (Multiplicative.ofAdd h) := fun _ => rfl
  conv_lhs => rw [h, hO, ofAdd_sum, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ofAdd_nsmul, map_pow, ← hO]

theorem congr_mod [DecidableEq ι] (t₁ t₂ : AddMonoidAlgebra A (ι → ZMod M) →+* R) (𝔧 : Ideal R)
    (h₀ : ∀ x, t₁ (algebraMap A _ x) - t₂ (algebraMap A _ x) ∈ 𝔧)
    (h₁ : ∀ i, t₁ (single (Pi.single i 1) 1) - t₂ (single (Pi.single i 1) 1) ∈ 𝔧)
    (x : AddMonoidAlgebra A (ι → ZMod M)) : t₁ x - t₂ x ∈ 𝔧 := by
  have hext : (Ideal.Quotient.mk 𝔧).comp t₁ = (Ideal.Quotient.mk 𝔧).comp t₂ := by
    refine AddMonoidAlgebra.ringHom_ext (fun b => ?_) fun g => ?_
    · have := h₀ b
      rw [AddMonoidAlgebra.coe_algebraMap] at this
      simpa [Ideal.Quotient.eq] using this
    · simp only [RingHom.comp_apply]
      rw [eq_prod, map_prod, map_prod, map_prod, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, map_pow, map_pow, map_pow]
      congr 1
      exact Ideal.Quotient.eq.2 (h₁ i)
  rw [← Ideal.Quotient.eq]
  exact congrArg (fun f => f x) hext
end tw
end NormFunctor.AugmentationMap
end
end
section

open Polynomial

noncomputable section
namespace NormFunctor.FixedSpanFiniteness

section gen
variable {R : Type} [CommRing R] (H : Subring R) {k N : ℕ} (x : Fin k → R)

def mono (e : Fin k → Fin N) : R := ∏ j, x j ^ (e j : ℕ)

def rest (e : Fin k → Fin N) (j : Fin k) : R := ∏ j' ∈ Finset.univ.erase j, x j' ^ (e j' : ℕ)

theorem mono_eq (e : Fin k → Fin N) (j : Fin k) : mono x e = x j ^ (e j : ℕ) * rest x e j := by
  unfold mono rest
  exact (Finset.mul_prod_erase Finset.univ (fun j' => x j' ^ (e j' : ℕ)) (Finset.mem_univ j)).symm

theorem rest_update (e : Fin k → Fin N) (j : Fin k) (a : Fin N) : rest x (Function.update e j a) j = rest x e j := by
  unfold rest
  refine Finset.prod_congr rfl fun j' hj' => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj')]

theorem mono_update (e : Fin k → Fin N) (j : Fin k) (a : Fin N) :
    mono x (Function.update e j a) = x j ^ (a : ℕ) * rest x e j := by
  rw [mono_eq x _ j, rest_update, Function.update_self]

theorem span_top (hN : 0 < N) (hx : ∀ j, ∃ p : R[X], p.Monic ∧ p.natDegree = N ∧ (∀ i, p.coeff i ∈ H) ∧ p.eval (x j) = 0)
    (T : Type) [CommRing T] [Algebra T R] (hT : ∀ c, algebraMap T R c ∈ H) (htop : Algebra.adjoin T (Set.range x) = ⊤) :
    Submodule.span H (Set.range (mono (N := N) x)) = ⊤ := by
  set Sp := Submodule.span H (Set.range (mono (N := N) x)) with hSp
  have hm : ∀ e, mono x e ∈ Sp := fun e => Submodule.subset_span ⟨e, rfl⟩
  have key : ∀ j, ∀ v ∈ Sp, x j * v ∈ Sp := by
    intro j v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨e, rfl⟩ := hv
      rw [mono_eq x e j, ← mul_assoc, ← pow_succ']
      by_cases he : (e j : ℕ) + 1 < N
      · have := mono_update x e j ⟨_, he⟩
        rw [← this]; exact hm _
      · have he' : (e j : ℕ) + 1 = N := by have := (e j).isLt; omega
        obtain ⟨p, hpm, hpd, hpc, hpe⟩ := hx j
        have hpow : x j ^ N = -∑ i : Fin N, p.coeff i * x j ^ (i : ℕ) := by
          have h0 := hpe
          rw [hpm.as_sum, hpd] at h0
          simp only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C] at h0
          rw [Fin.sum_univ_eq_sum_range (fun i => p.coeff i * x j ^ i)]
          linear_combination h0
        rw [he', hpow, neg_mul, Finset.sum_mul]
        refine Sp.neg_mem (Sp.sum_mem fun i _ => ?_)
        rw [mul_assoc, ← mono_update x e j i]
        exact Sp.smul_mem (⟨_, hpc i⟩ : H) (hm _)
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact Sp.add_mem ha hb
    | smul c a _ ha =>
      rw [mul_smul_comm]
      exact Sp.smul_mem c ha
  let B : Subalgebra T R :=
    { carrier := {r | ∀ v ∈ Sp, r * v ∈ Sp}
      mul_mem' := fun {a b} ha hb v hv => by rw [mul_assoc]; exact ha _ (hb v hv)
      add_mem' := fun {a b} ha hb v hv => by rw [add_mul]; exact Sp.add_mem (ha v hv) (hb v hv)
      algebraMap_mem' := fun c v hv => Sp.smul_mem (⟨_, hT c⟩ : H) hv }
  have hB : Algebra.adjoin T (Set.range x) ≤ B := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact key j
  rw [htop] at hB
  have h1 : (1 : R) ∈ Sp := by
    have := hm (fun _ => ⟨0, hN⟩)
    simpa [mono] using this
  refine eq_top_iff.2 fun r _ => ?_
  have := hB (Algebra.mem_top : r ∈ ⊤) 1 h1
  rwa [mul_one] at this
end gen

section fix
variable {R W : Type} [CommRing R] [Group W] [Fintype W] [MulSemiringAction W R]

def orbitProductPolynomial (y : R) : R[X] := ∏ σ : W, (X - C (σ • y))

theorem orbitProductPolynomial_monic (y : R) : (orbitProductPolynomial (W := W) y).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem orbitProductPolynomial_degree [Nontrivial R] (y : R) : (orbitProductPolynomial (W := W) y).natDegree = Fintype.card W := by
  unfold orbitProductPolynomial
  rw [natDegree_prod_of_monic _ _ fun σ _ => monic_X_sub_C _]
  simp

theorem orbitProductPolynomial_eval (y : R) : (orbitProductPolynomial (W := W) y).eval y = 0 := by
  unfold orbitProductPolynomial
  rw [eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp)

theorem orbitProductPolynomial_coeff (y : R) (i : ℕ) : (orbitProductPolynomial (W := W) y).coeff i ∈ FixedPoints.subring R W := by
  intro g
  have hmap : (orbitProductPolynomial (W := W) y).map (MulSemiringAction.toRingHom W R g) = orbitProductPolynomial (W := W) y := by
    unfold orbitProductPolynomial
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C, MulSemiringAction.toRingHom_apply, smul_smul]
    exact Fintype.prod_equiv (Equiv.mulLeft g) _ _ fun σ => rfl
  have := congrArg (fun p => p.coeff i) hmap
  simpa [coeff_map] using this

theorem span_fix (T : Type) [CommRing T] [Algebra T R] (hT : ∀ c (g : W), g • algebraMap T R c = algebraMap T R c)
    {k : ℕ} (x : Fin k → R) (htop : Algebra.adjoin T (Set.range x) = ⊤) :
    Submodule.span (FixedPoints.subring R W) (Set.range (mono (N := Fintype.card W) x)) = ⊤ := by
  by_cases hR : Nontrivial R
  · refine span_top _ x Fintype.card_pos (fun j => ⟨orbitProductPolynomial (W := W) (x j), orbitProductPolynomial_monic _, orbitProductPolynomial_degree _, orbitProductPolynomial_coeff _, orbitProductPolynomial_eval _⟩) T
      (fun c g => hT c g) htop
  · rw [not_nontrivial_iff_subsingleton] at hR
    exact Subsingleton.elim _ _

theorem span_fin (T : Type) [CommRing T] [Algebra T R] (hT : ∀ c (g : W), g • algebraMap T R c = algebraMap T R c)
    {k : ℕ} (x : Fin k → R) (htop : Algebra.adjoin T (Set.range x) = ⊤) :
    ∃ γ : Fin (Fintype.card W ^ k) → R, Submodule.span (FixedPoints.subring R W) (Set.range γ) = ⊤ := by
  have e : (Fin k → Fin (Fintype.card W)) ≃ Fin (Fintype.card W ^ k) :=
    Fintype.equivFinOfCardEq (α := Fin k → Fin (Fintype.card W)) (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])
  refine ⟨fun i => mono x (e.symm i), ?_⟩
  have : Set.range (fun i => mono x (e.symm i)) = Set.range (mono (N := Fintype.card W) x) :=
    e.symm.surjective.range_comp (mono (N := Fintype.card W) x)
  rw [this]
  exact span_fix T hT x htop
end fix
end NormFunctor.FixedSpanFiniteness
end
end
section

open CharactersWithLocalConditions
open scoped Classical

noncomputable section
namespace NormFunctor.ResidueApproximation

def galoisCosetClass (L₁ : Fld) (g : G) : G ⧸ Gal L₁ := QuotientGroup.mk g

theorem res_eq {L₁ : Fld} {g h : G} : galoisCosetClass L₁ g = galoisCosetClass L₁ h ↔ g⁻¹ * h ∈ Gal L₁ := QuotientGroup.eq

theorem fin_res (L₁ : Fld) [FiniteDimensional ℚ L₁] : Finite (G ⧸ Gal L₁) :=
  Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal L₁)

theorem cls_ex (U : Ultrafilter ℕ) (L₁ : Fld) [FiniteDimensional ℚ L₁] (γ : ℕ → G) :
    ∃ t, {n | galoisCosetClass L₁ (γ n) = t} ∈ U := by
  have := fin_res L₁
  obtain ⟨t, ht⟩ := Ultrafilter.eq_pure_of_finite (U.map fun n => galoisCosetClass L₁ (γ n))
  refine ⟨t, ?_⟩
  have : ({t} : Set (G ⧸ Gal L₁)) ∈ U.map fun n => galoisCosetClass L₁ (γ n) := by rw [ht]; exact rfl
  exact this

def ultrafilterCosetClass (U : Ultrafilter ℕ) (L₁ : Fld) (γ : ℕ → G) : G ⧸ Gal L₁ :=
  if h : ∃ t, {n | galoisCosetClass L₁ (γ n) = t} ∈ U then h.choose else galoisCosetClass L₁ 1

theorem cls_mem (U : Ultrafilter ℕ) (L₁ : Fld) [FiniteDimensional ℚ L₁] (γ : ℕ → G) :
    {n | galoisCosetClass L₁ (γ n) = ultrafilterCosetClass U L₁ γ} ∈ U := by
  have h := cls_ex U L₁ γ
  rw [ultrafilterCosetClass, dif_pos h]; exact h.choose_spec

def galoisCosetRepresentative (L L₁ : Fld) (t : G ⧸ Gal L₁) : G :=
  if h : ∃ c ∈ Gal L, galoisCosetClass L₁ c = t then h.choose else 1

theorem rep_spec {L L₁ : Fld} {t : G ⧸ Gal L₁} (h : ∃ c ∈ Gal L, galoisCosetClass L₁ c = t) :
    galoisCosetRepresentative L L₁ t ∈ Gal L ∧ galoisCosetClass L₁ (galoisCosetRepresentative L L₁ t) = t := by
  rw [galoisCosetRepresentative, dif_pos h]; exact h.choose_spec

theorem coset_out {L L₁ : Fld} (hn : GalOver L L₁) {σ σ₀ c y g : G} (hσ₀ : σ₀ ∈ Gal L) (hc : c ∈ Gal L)
    (hx : σ * (σ₀⁻¹ * c) ∉ Gal L₁) (hg : g ∈ Gal L₁) (hy : galoisCosetClass L₁ y = galoisCosetClass L₁ c) :
    σ * (g * (σ₀⁻¹ * y)) ∉ Gal L₁ := by
  intro h
  have hh : c⁻¹ * y ∈ Gal L₁ := res_eq.1 hy.symm
  have hk : (c⁻¹ * σ₀) * g * (c⁻¹ * σ₀)⁻¹ ∈ Gal L₁ :=
    hn.2 _ (mul_mem (inv_mem hc) hσ₀) _ hg
  apply hx
  have e : σ * (σ₀⁻¹ * c) = (σ * (g * (σ₀⁻¹ * y))) * (c⁻¹ * y)⁻¹ * ((c⁻¹ * σ₀) * g * (c⁻¹ * σ₀)⁻¹)⁻¹ := by
    group
  rw [e]
  exact mul_mem (mul_mem h (inv_mem hh)) (inv_mem hk)

theorem basis_of {K : Type} [Field K] {m : ℕ} (S : Set G) (φ : G → Matrix (Fin m) (Fin m) K)
    (h : Submodule.span K {Y | ∃ g ∈ S, Y = φ g} = ⊤) :
    ∃ g : Fin m × Fin m → G, (∀ i, g i ∈ S) ∧ LinearIndependent K (fun i => φ (g i)) ∧
      Submodule.span K (Set.range fun i => φ (g i)) = ⊤ := by
  obtain ⟨b, hbs, hsp, hli⟩ := exists_linearIndependent K {Y | ∃ g ∈ S, Y = φ g}
  rw [h] at hsp
  have : Finite b := hli.finite
  have := Fintype.ofFinite b
  let bs := Module.Basis.mk hli (by rw [Subtype.range_coe, hsp])
  have hc : Fintype.card b = Fintype.card (Fin m × Fin m) := by
    rw [← Module.finrank_eq_card_basis bs, Module.finrank_matrix]; simp
  let e : Fin m × Fin m ≃ b := (Fintype.equivOfCardEq hc).symm
  have hm : ∀ i, ∃ g ∈ S, (e i : Matrix (Fin m) (Fin m) K) = φ g := fun i => hbs (e i).2
  choose g hgS hg using hm
  refine ⟨g, hgS, ?_, ?_⟩
  · have e2 : (fun i => φ (g i)) = Subtype.val ∘ e := funext fun i => (hg i).symm
    rw [e2]; exact hli.comp e e.injective
  · have hr : (Set.range fun i => φ (g i)) = b := by
      ext Y; constructor
      · rintro ⟨i, rfl⟩; show φ (g i) ∈ b; rw [← hg i]; exact (e i).2
      · intro hY; exact ⟨e.symm ⟨Y, hY⟩, by show φ (g _) = Y; rw [← hg]; simp⟩
    rw [hr, hsp]

def near (Dn : ℕ → Set G) (N : ℕ → Fld) (γ : ℕ → G) (n : ℕ) : G :=
  if h : ∃ x ∈ Dn n, (γ n)⁻¹ * x ∈ Gal (N n) then h.choose
  else if h' : (Dn n).Nonempty then h'.some else γ n

theorem ap_mem {Dn : ℕ → Set G} {N : ℕ → Fld} (h : ∀ n, (Dn n).Nonempty) (γ : ℕ → G) (n : ℕ) :
    near Dn N γ n ∈ Dn n := by
  unfold near
  split_ifs with h1
  · exact h1.choose_spec.1
  · exact (h n).some_mem
  · exact absurd (h n) ‹_›

theorem ap_near {Dn : ℕ → Set G} {N : ℕ → Fld} (γ : ℕ → G) (n : ℕ) [FiniteDimensional ℚ (N n)]
    (hc : γ n ∈ closure (Dn n)) : (γ n)⁻¹ * near Dn N γ n ∈ Gal (N n) := by
  have ho : IsOpen {x : G | (γ n)⁻¹ * x ∈ Gal (N n)} :=
    (isOpen_Gal (N n)).preimage (continuous_const_mul _)
  obtain ⟨x, hx1, hx2⟩ := mem_closure_iff.1 hc _ ho (by simpa using (Gal (N n)).one_mem)
  have h : ∃ x ∈ Dn n, (γ n)⁻¹ * x ∈ Gal (N n) := ⟨x, hx2, hx1⟩
  unfold near
  rw [dif_pos h]; exact h.choose_spec.2

end NormFunctor.ResidueApproximation

end
end
section

open Matrix

noncomputable section
namespace NormFunctor.AdjugateTraceBilinear
variable {R : Type} [CommRing R] {m : ℕ}

def adjugateBilinear {I : Type} [Fintype I] [DecidableEq I] (Γ : Matrix I I R) (a b : I → R) : R :=
  a ⬝ᵥ (Γ.adjugate *ᵥ b)

theorem num_map {S : Type} [CommRing S] (f : R →+* S) {I : Type} [Fintype I] [DecidableEq I]
    (Γ : Matrix I I R) (a b : I → R) : f (adjugateBilinear Γ a b) = adjugateBilinear (Γ.map f) (f ∘ a) (f ∘ b) := by
  unfold adjugateBilinear
  rw [RingHom.map_dotProduct]
  congr 1
  funext i
  simp only [Function.comp, RingHom.map_mulVec]
  have := RingHom.map_adjugate f Γ
  simp only [RingHom.mapMatrix_apply] at this
  rw [this]

def twistedTraceGramMatrix (s : Matrix (Fin m) (Fin m) R) (g : Fin m × Fin m → Matrix (Fin m) (Fin m) R) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) R := Matrix.of fun j i => (s * (g j * g i)).trace

theorem tr_mul (A B : Matrix (Fin m) (Fin m) R) :
    (A * B).trace = ∑ x : Fin m × Fin m, A x.2 x.1 * B x.1 x.2 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp [Matrix.trace, Matrix.mul_apply]

theorem keyId (s s₀ Y : Matrix (Fin m) (Fin m) R) (g : Fin m × Fin m → Matrix (Fin m) (Fin m) R) :
    (twistedTraceGramMatrix s g).det * (s₀ * Y).trace =
      adjugateBilinear (twistedTraceGramMatrix s g) (fun i => (s₀ * g i).trace) (fun j => (s * (g j * Y)).trace) := by
  set M : Matrix (Fin m × Fin m) (Fin m × Fin m) R := Matrix.of fun x i => g i x.1 x.2
  set P : Matrix (Fin m × Fin m) (Fin m × Fin m) R := Matrix.of fun j x => (s * g j) x.2 x.1
  set y : Fin m × Fin m → R := fun x => Y x.1 x.2
  set w : Fin m × Fin m → R := fun x => s₀ x.2 x.1
  have h1 : twistedTraceGramMatrix s g = P * M := by
    ext j i
    simp only [twistedTraceGramMatrix, P, M, Matrix.of_apply, Matrix.mul_apply, ← mul_assoc, tr_mul]
  have h2 : (fun j => (s * (g j * Y)).trace) = P *ᵥ y := by
    funext j
    simp only [P, y, Matrix.mulVec, dotProduct, Matrix.of_apply, ← mul_assoc, tr_mul]
  have h3 : (fun i => (s₀ * g i).trace) = w ᵥ* M := by
    funext i
    simp only [w, M, Matrix.vecMul, dotProduct, Matrix.of_apply, tr_mul]
  have h4 : (s₀ * Y).trace = w ⬝ᵥ y := by
    simp only [w, y, dotProduct, tr_mul]
  have h5 : M * (M.adjugate * P.adjugate) * P = (M.det * P.det) • (1 : Matrix _ _ R) := by
    rw [← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
      Matrix.adjugate_mul, smul_smul]
  rw [h1, h2, h3, h4, adjugateBilinear, Matrix.adjugate_mul_distrib, ← dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, h5, Matrix.det_mul]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  ring

theorem gam_det_ne {K : Type} [Field K] (s : Matrix (Fin m) (Fin m) K) (hs : IsUnit s)
    (g : Fin m × Fin m → Matrix (Fin m) (Fin m) K) (hg : LinearIndependent K g)
    (hsp : Submodule.span K (Set.range g) = ⊤) : (twistedTraceGramMatrix s g).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  set Z := ∑ i, v i • g i
  let f : Matrix (Fin m) (Fin m) K →ₗ[K] K :=
    { toFun := fun W => (s * (W * Z)).trace
      map_add' := fun a b => by simp [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c a => by simp [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul] }
  have hf : f = 0 := by
    refine LinearMap.ext_on_range hsp fun j => ?_
    have := congrFun hv j
    simp only [Matrix.mulVec, dotProduct, twistedTraceGramMatrix, Matrix.of_apply, Pi.zero_apply] at this
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Z, Finset.mul_sum,
      Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hZ : Z = 0 := by
    ext q p
    obtain ⟨u, hu⟩ := hs
    have := LinearMap.congr_fun hf ((↑u⁻¹ : Matrix (Fin m) (Fin m) K) * Matrix.single p q 1)
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, ← hu, ← Matrix.mul_assoc,
      Units.mul_inv, Matrix.one_mul] at this
    simpa [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq,
      Finset.sum_ite_eq'] using this
  exact hv0 (funext fun i => (Fintype.linearIndependent_iff.1 hg v hZ) i)

end NormFunctor.AdjugateTraceBilinear

end
end
