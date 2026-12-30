import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.AdicSum
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Algebra.Ring.GeomSum

namespace ChangeOfWeight.TateRestrictedSeries

variable {A : Type*} [CommRing A] (I : Ideal A) {ι : Type*}

def IsRes (f : MvPowerSeries ι A) : Prop := IsNull I (fun j => MvPowerSeries.coeff j f)

variable {I}

theorem IsRes.mul {f g : MvPowerSeries ι A} (hf : IsRes I f) (hg : IsRes I g) : IsRes I (f * g) := by
  classical
  intro k
  refine (Set.Finite.image2 (· + ·) (hf k) (hg k)).subset fun n hn => ?_
  by_contra hno
  apply hn
  show MvPowerSeries.coeff n (f * g) ∈ I ^ k
  rw [MvPowerSeries.coeff_mul]
  refine Submodule.sum_mem _ fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  by_cases h1 : MvPowerSeries.coeff p.1 f ∈ I ^ k
  · exact Ideal.mul_mem_right _ _ h1
  by_cases h2 : MvPowerSeries.coeff p.2 g ∈ I ^ k
  · exact Ideal.mul_mem_left _ _ h2
  exact absurd ⟨p.1, h1, p.2, h2, hp⟩ hno

theorem IsRes.add {f g : MvPowerSeries ι A} (hf : IsRes I f) (hg : IsRes I g) : IsRes I (f + g) := by
  have := IsNull.add hf hg
  unfold IsRes
  convert this using 1
  funext j; simp

theorem isRes_C (r : A) : IsRes I (MvPowerSeries.C (σ := ι) r) := by
  classical
  refine IsNull.of_support {0} fun j hj => ?_
  rw [MvPowerSeries.coeff_C, if_neg (by simpa using hj)]

variable (I ι)

def RestrictedSeriesSubalgebra : Subalgebra A (MvPowerSeries ι A) where
  carrier := {f | IsRes I f}
  mul_mem' := IsRes.mul
  add_mem' := IsRes.add
  algebraMap_mem' r := isRes_C r

variable {I ι}

theorem mem_restrictedSeriesSubalgebra {f : MvPowerSeries ι A} : f ∈ RestrictedSeriesSubalgebra I ι ↔ IsRes I f := Iff.rfl

def Res (R : Type*) [CommRing R] [IsLocalRing R] (σ : Type*) : Subalgebra R (MvPowerSeries σ R) :=
  RestrictedSeriesSubalgebra (IsLocalRing.maximalIdeal R) σ

theorem coeff_mul_mem_of_left {J : Ideal A} {f g : MvPowerSeries ι A}
    (hf : ∀ j, MvPowerSeries.coeff j f ∈ J) (n : ι →₀ ℕ) : MvPowerSeries.coeff n (f * g) ∈ J := by
  classical
  rw [MvPowerSeries.coeff_mul]
  exact Submodule.sum_mem _ fun p _ => Ideal.mul_mem_right _ _ (hf p.1)

theorem coeff_pow_mem {g : MvPowerSeries ι A} (hg : ∀ j, MvPowerSeries.coeff j g ∈ I) (k : ℕ)
    (n : ι →₀ ℕ) : MvPowerSeries.coeff n (g ^ k) ∈ I ^ k := by
  classical
  induction k generalizing n with
  | zero =>
    simp only [pow_zero, Ideal.one_eq_top, Submodule.mem_top]
  | succ k ih =>
    rw [pow_succ (I) k, pow_succ g k, MvPowerSeries.coeff_mul]
    exact Submodule.sum_mem _ fun p _ => Ideal.mul_mem_mul (ih p.1) (hg p.2)

end ChangeOfWeight.TateRestrictedSeries
