import Gln.GaussianModel.RankTwo.BaseField.Flow
import Gln.GaussianModel.RankTwo.BaseField.Equidistribution
import Gln.GaussianModel.Foundations.Integers.ThetaCode

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Integers Lin.Sub Filter Topology Galois MeasureTheory
variable {L L' : Lin} [World L] [World L'] {ι : Type} [Finite ι] {Z Z' : Flow} {X : L.Sub ι}

@[reducible] def rayPrimes : Primes posFlow where
  P := RayPrime
  cls p := posFlow.of p.frob
  pos_pos := log_prime_pos
  tendsto_pos := tendsto_log_prime
  equidistributed f c s := by
    simp only [posFlow.exp_of, RayPrime.frob_fst, Real.exp_log (prime_pos _)]
    have := tendsto_frob (f ∘ posFlow.of) c s
    simp only [sub_eq_add_neg] at this
    exact this.trans (congrArg 𝓝 (posFlow.integral_out _)).ge

structure Integers.Theta (L : Lin) [World L] where
  primes : PrimeDivisors L RayPrime
  A : Posn → L.Sub Unit
  uniformContinuous : UniformContinuous A
  ht_le : ∃ C, ∀ t, Bdl (A t) ∧ ht (A t) ≤ C * Real.exp t.1
  congruent : ∃ C, ∀ h > 0, ∀ᶠ p : RayPrime in cofinite, ∀ t : Posn, ∀ j ≥ (1 : ℕ),
    distAt ((h * Real.exp t.1 * Real.log p) • primes.div p) (A (t + j • p.frob)) (A t) ≤ C * h
  injective : Function.Injective A

namespace Integers.Theta
variable (Θ : Theta L)

def field : SubField L := fieldOf Θ.A

theorem constants_le : constants L ≤ Θ.field := constants_le_fieldOf _
@[simp] theorem mem (t) : Θ.field (Θ.A t) := fieldOf_self _ _
theorem exists_ne : ∃ s t, Θ.A s ≠ Θ.A t := ⟨(0, 0), (1, 0), Θ.injective.ne (by simp)⟩

@[simps] def map (φ : WeakExt L L') : Theta L' where
  primes := φ.primes Θ.primes
  A t := φ (Θ.A t)
  uniformContinuous := φ.isometry.uniformContinuous.comp Θ.uniformContinuous
  ht_le := Θ.ht_le.imp fun _ h t => (φ.ht_le (h t).1).imp_right (·.trans (h t).2)
  congruent := by simpa only [φ.primes_div, ← map_smul, φ.distAt_eq] using Θ.congruent
  injective := φ.isometry.injective.comp Θ.injective

@[simps A toPrimeDivisors] def code : Code L rayPrimes where
  toPrimeDivisors := Θ.primes
  A z := Θ.A (posFlow.out z)
  bdl _ := (Θ.ht_le.choose_spec _).1
  uniformContinuous := Θ.uniformContinuous
  ht_le := Θ.ht_le.imp fun _ h _ => (h _).2
  congruent ε e := by
    obtain ⟨C, k⟩ := Θ.congruent
    obtain ⟨h, p, l⟩ := exists_pos_mul_lt e C
    exact ⟨h, p, (k h p).mono fun q k z => by simpa [Flow.exp] using (k (posFlow.out z) 1 le_rfl).trans l.le⟩
  exists_ne := Θ.exists_ne

theorem lipschitz : Θ.code.Lipschitz :=
  Θ.congruent.imp fun _ k h p => (k h p).mono fun _ k z j l => k (posFlow.out z) j l

theorem faithful : Θ.code.Faithful := fun u _ h => (one_mul u).symm.trans (Θ.injective (h 1))

theorem mem_symmetries (u) : u ∈ symmetries Θ.code.A := GaussianFoundations.Integers.mem_symmetries fun _ g z _ n => Θ.code.rk_translate g z n u

end Integers.Theta

structure Above (Θ : Integers.Theta L) (Z : Flow) where
  field : SubField L
  act : Acts Z field
  le : Θ.field ≤ field
  posn : Z → Posn
  toLogPosition_fst (u) : (posn u).1 = Z.pos u
  continuous_toLogPosition : Continuous posn
  act_theta (u t) : act u (Θ.A t) = Θ.A (t + posn u)

structure Cover (Θ : Integers.Theta L) (Z : Flow) extends Above Θ Z where
  faithful (g) : posn g = 0 → (∀ (ι : Type) [Finite ι] (X : L.Sub ι), field X → act g X = X) → g = 1
  fixed {ι : Type} [Finite ι] {X : L.Sub ι} : field X → (∀ g, posn g = 0 → act g X = X) → Θ.field X
  leg : LogLeg → Z
  leg_add (x y) : leg (x + y) = leg x * leg y
  leg_comm (x z) : leg x * z = z * leg x
  position_leg (x) : posn (leg x) = RankTwoForms.posn (x.1, x.2.1, 0)
  continuous_leg : Continuous leg
  position_surjective : Function.Surjective posn

attribute [simp] Above.toLogPosition_fst Cover.position_leg
attribute [fun_prop] Above.continuous_toLogPosition Cover.continuous_leg

@[simps field posn leg] def Integers.Theta.cover (Θ : Theta L) : Cover Θ posFlow :=
  have h := exists_acts Θ.code.uniformContinuous.continuous (.id _) Θ.mem_symmetries
  ⟨⟨Θ.field, h.choose, le_rfl, posFlow.out, fun _ => rfl, posFlow.continuous_out, h.choose_spec⟩, fun _ h _ => h, fun h _ => h,
    fun x => posFlow.of (posn (x.1, x.2.1, 0)), (posn.comp (LogLeg.ofMain.comp LogLeg.main)).map_add, fun _ _ => mul_comm' .., fun _ => rfl, by fun_prop,
    fun t => ⟨posFlow.of t, rfl⟩⟩

abbrev Integers.Theta.tr (Θ : Theta L) (t : Posn) : PartialFieldEmb Θ.field L := Θ.cover.act (posFlow.of t)

end RankTwoForms
