import Gln.GaussianModel.RankTwo.BaseField.Existence.NumberFieldCodes
import Gln.GaussianModel.SteinbergRankThree.Labels.GroundFields

noncomputable section

namespace SteinbergRankThree.Origin
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Motives Maass Filter Topology NumberField
open Maass.Legs.ReciprocityClassField.ClassField

variable {L : Lin} [World L]

theorem exists_ground (W : AllFields .factorial L) [HasReadings L] (swaps : (Neutral : Class L).HasSwaps) {C} (charges : Theta.Marks.HasCharges L C) :
    ∃ (e : ℕ → ℕ+) (L₀ : Lin) (_ : World L₀) (Λ : ModelUltralimit (hyperfilter ℕ) (fun _ => L) (fun n => e n) L₀),
      Nonempty (RayClassTheory.Ground (.stretch Λ fun _ => W)) := by
  let B := W.base (Classical.arbitrary _) swaps ⟨C, charges⟩
  obtain ⟨a, fast⟩ := eventually_atTop.1 B.eventually_theta
  choose b code using fun k : {K : Subfield Qbar // NumberField K} × ℕ+ => have := k.1.2; RayClassTheory.exists_rate W charges k.1.1.subtype k.2.ne_zero
  obtain ⟨num, inj⟩ := exists_injective_nat ({K : Subfield Qbar // NumberField K} × ℕ+)
  have (n : ℕ) : ∃ e : ℕ+, (n + 1).factorial ∣ e ∧ a n ≤ e ∧ ∀ k ∈ num ⁻¹' .Iic n, b k n ≤ e := by
    have t : Tendsto (fun m : ℕ => (((n + 1).factorial * (m + 1) : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun m => m.le_succ.trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))) tendsto_id)
    obtain ⟨m, h⟩ := (t.eventually ((eventually_ge_atTop (a n)).and (((Set.finite_Iic n).preimage inj.injOn).eventually_all.2 fun k _ => eventually_ge_atTop (b k n)))).exists
    exact ⟨⟨_, by positivity⟩, ⟨m + 1, rfl⟩, h⟩
  choose e d l big using this
  obtain ⟨L₀, _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => L) (fun n => e n) Nat.hyperfilter_le_atTop (by simp)
  obtain ⟨S, Θ, primes, term⟩ := fast (fun n => e n) l Λ
  obtain rfl := AllFields.splitting_stretch Λ (fun _ => W) term
  refine ⟨e, L₀, _, Λ, ⟨Θ, primes.symm, fun n g ne => ?_, fun {F} _ _ i N n => ?_⟩⟩
  · obtain ⟨_, _, _, _, charges, ⟨ψ⟩⟩ := B.scaling n
    exact Fields.exists_fieldCode ψ Λ (term · n) (Fields.Splitting.divisorDegree_part_pos _ n) charges (fun n => (d n).imp fun _ h => mod_cast h) ne
  have k : NumberField i.fieldRange := .of_ringEquiv _ _ i.rangeRestrictFieldEquiv
  obtain ⟨M, A, h, faithful⟩ := code (⟨_, k⟩, ⟨N, Nat.pos_of_ne_zero n⟩) Λ ((eventually_ge_atTop _).mono (big · _))
  exact RayClassTheory.nonempty_ideleCode i.rangeRestrictFieldEquiv _ _ h faithful

instance instNonempty : Nonempty Origin := by
  obtain ⟨L, _, W, swaps, readings, sep, bits, C, kurt⟩ := HasSeparatingModel.out
  obtain ⟨e, L₀, _, Λ, ⟨G⟩⟩ := exists_ground W swaps (Fields.NumberFieldEmbedding.hasCharges bits kurt)
  obtain ⟨L₁, _, φ, -, large⟩ := Integers.largeExtensions.exists_large L₀ G.Θ.primes (Λ.hasSwaps_neutral fun _ => swaps)
  have := ChargedBitReadingsExist.emb φ.toEmb φ.map_perm φ.neutral_iff.2 (ChargedBitReadingsExist.limit Λ.toEquivariantLimit fun _ => readings)
  obtain ⟨c, p, sep⟩ := sep.stretch Λ
  refine ⟨_, L₁, _, G.map φ, ⟨c, p, fun J ε q => (sep J ε q).mono fun n h k g => ?_⟩, fun n => Scale.eventually_stretch.2 (.of_forall fun _ =>
    Nat.hyperfilter_le_atTop ((eventually_ge_atTop (n : ℕ)).mono fun _ l => (Nat.dvd_factorial n.2 l).mul_left _))⟩
  obtain ⟨X, x, h⟩ := h k g
  exact ⟨φ X, φ.neutral_iff.2 x, by simpa only [HardSubspace₂.moved, ← φ.map_right, ← φ.map_map, φ.excess_hom_eq] using h⟩

end SteinbergRankThree.Origin
