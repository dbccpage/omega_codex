import Gln.GaussianModel.Foundations.Motives.Limits.LengthLaws
import Gln.GaussianModel.Foundations.Motives.Limits.Existence
import Gln.GaussianModel.Foundations.Motives.Arithmetic.GaloisFrobenius

noncomputable section
namespace GaussianFoundations.Motives.SubspaceLimitRule
open Filter Topology MeasureTheory Set Places TopologicalSpace
open Integers (placesOver)
variable {𝒰 : Ultrafilter ℕ} {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}

structure Keeps (Λ : SubspaceLimitRule 𝒰 L L) (F : Frobenii D) : Prop where
  prime (p) : Λ.Over (D.div p) (D.div p) (placesOver D p) (placesOver D p)
  frob (p) : (prime p).joint.Law (fun _ v => F (p, v)) fun v => F (p, v)

variable (𝒰) in
theorem eventually_keeps (F : Frobenii D) : ∀ᶠ Λ in limiterFilter 𝒰 L, Λ.Keeps F := by
  have : Countable (Clopens GalQ) := Clopens.countable_iff_secondCountable.2 inferInstance
  choose V pos eq using fun p (U : Clopens GalQ) => F.exists_part p U.2
  filter_upwards [eventually_countable_forall.2 fun p => eventually_div 𝒰 (D.div p),
    eventually_countable_forall.2 fun p => eventually_countable_forall.2 fun U => eventually_div 𝒰 (V p U)] with Λ d m
  have h p : Λ.Over (D.div p) (D.div p) (placesOver D p) (placesOver D p) := ⟨D.div_nonneg p, D.div_nonneg p, d p, rfl, rfl⟩
  refine ⟨h, fun p => .of_separates ⟨univ, isCompact_univ, by simp⟩ fun a b n => ?_⟩
  obtain ⟨U, c, x, y⟩ := exists_isClopen_of_totally_separated n
  have e : ∀ᵐ v ∂placesOver D p, min (order (V p ⟨U, c⟩) v / D.ord p v) 1 = U.indicator 1 (F (p, v)) :=
    (h p).ae_left.2 <| (eq p ⟨U, c⟩).mono fun v e q => by by_cases k : F (p, v) ∈ U <;> simp [e, k, q.ne']
  refine ⟨U.indicator 1, c.continuous_indicator continuous_const, ?_, by simp_all⟩
  convert (((h p).law_order (pos p _) (pos p _) (m p _) one_pos).congr (.of_forall fun _ => e) e).mem continuous_id with ⟨_, _ | _⟩ <;> rfl

end GaussianFoundations.Motives.SubspaceLimitRule
