import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FirstMoment.FarNearTestAnnihilation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Moments.FarClasses

namespace FormsAsCovers.Summit.Near

open FormsAsCovers.Tests Fibres Filter NumberField Finset
open Real (exp)
open Grand (HasField Fld fdeg)
open Grand.Limit (Divisors units IsConvex)
open FormsAsCovers.Graph (Pair IsGauss step base)
open GaussianFoundations.Ideles (Place DegOne)

variable {P : Type} [Divisors P] {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [IsGauss (Fld n)] {pr : P → Pair n} {bad : Finset (Place (Fld n))} {ψ : ℝ → ℝ}
  {η : ℝ} {V W₀ υ υ' : P → ℝ} {Y : GaussianFoundations.Flow} {Fr : DegOne (Fld n) → Y}

theorem IsBandOffFiniteFibres.exists_support (trunk : IsBandOffFiniteFibres pr V W₀) (G : Summit.Cover.Graphs (n := base n) Fr fun p => (pr p).det) (fam : Infinity.True.IsFamily pr) (near : IsStrip pr bad ψ 0 V)
    (bell : IsBell η ψ) (small : η ≤ 1 / 10) (x : υ ∈ units P) (y : υ' ∈ units P) (ℓ : ℝ) : ∃ c L₀ : ℝ, ∀ s : Finset ℝ, (∀ L ∈ s, L₀ ≤ L) → ∃ W R g : P → ℝ,
      (∀ L ∈ s, IsTrimmed pr V W η ℓ L) ∧ IsCore pr V R υ υ' ∧ R ≤ W ⊔ 0 ∧ W ≤ W₀ ∧ (IsConvex g ∧ 0 ≤ g) ∧ IsConvex (g - R) ∧
        IsConvex (-W) ∧ g ≤ -W ⊔ 0 + υ ⊔ 0 + υ' ⊔ 0 ∧ ∃ w ∈ units P, -W ⊔ 0 - w ≤ -W₀ ⊔ 0 + (#s * c) • fastPencil pr := by
  obtain ⟨C, pC, before⟩ := (trunk.posPart.onBand le_sup_right near bell small).exists_before
  obtain ⟨M, steps⟩ := exists_steps_le (n := n)
  obtain ⟨L₀, late⟩ := (steps.and ((eventually_gt_atTop 1).and (eventually_gt_atTop (3 + ℓ)))).exists_forall_of_atTop
  refine ⟨C * exp ℓ * M, L₀, fun s large => ?_⟩
  obtain ⟨W, w, t, unit, le, trim, low⟩ : ∃ W w, IsBandOffFiniteFibres pr V W ∧ w ∈ units P ∧ W ≤ W₀ ∧ (∀ L ∈ s, IsTrimmed pr V W η ℓ L) ∧ W₀ - W ≤ w + (#s * (C * exp ℓ * M)) • fastPencil pr := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨W₀, 0, trunk, by simp⟩
    | cons L s _ i =>
      obtain ⟨big, rest⟩ := (forall_mem_cons ..).1 large
      obtain ⟨⟨W, w, t, unit, le, trim, low⟩, steps, one, three⟩ := And.intro (i rest) (late L big)
      obtain ⟨S, _, period, all⟩ := exists_window n (r := 2 * η) (L := L) (by linarith)
      have pos : 0 ≤ C * exp (-(L - ℓ)) := by positivity
      have k := t.sub fam S pos
      have l := sub_le_self W (smul_nonneg pos (sum_nonneg (s := S) (f := leg pr) fun _ _ => leg_nonneg))
      refine ⟨_, _, k, add_mem unit ((units P).smul_mem (C * exp (-(L - ℓ))) (sum_mem (t := S) fun 𝔭 _ => (G.areFibres 𝔭).unit (G.areFibres 𝔭).mem)), l.trans le,
        (forall_mem_cons ..).2 ⟨⟨k.1, k.2, fun 𝔭 j m _ e => before _ (by linarith) S _ (sub_le_sub_right (le.trans le_sup_left) _) _ (mem_singleton.1 e ▸ all 𝔭 j m)⟩,
          fun L m => ⟨k.1, k.2, fun 𝔭 j near _ e p q => (trim L m).before 𝔭 j near _ e p (q.trans_le (l p))⟩⟩, fun p => ?_⟩
      have z : 0 ≤ fastPencil pr p := div_nonneg (Grand.Chain.z_nonneg _) (Nat.cast_nonneg _)
      have := mul_le_mul_of_nonneg_left (steps S fun 𝔭 m => ⟨_, (period 𝔭 m).trans (by linarith)⟩) (show 0 ≤ C * exp ℓ * fastPencil pr p by positivity)
      replace low := low p
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, sum_sub_distrib, ← sum_mul, smul_eq_mul, card_cons, Nat.cast_succ,
        show exp (-(L - ℓ)) = exp ℓ * exp (-L) by rw [← Real.exp_add]; ring_nf] at low ⊢
      change _ ≤ _ + _ * (∑ 𝔭 ∈ S, leg pr 𝔭 p - (∑ 𝔭 ∈ S, step 𝔭) * fastPencil pr p) + _
      linarith
  have zero : IsConvex (0 : P → ℝ) := Divisors.unit_mem (zero_mem _)
  have c := Divisors.add_mem (Divisors.add_mem t.concave (Divisors.sup_mem (Divisors.unit_mem x) zero)) (Divisors.sup_mem (Divisors.unit_mem y) zero)
  refine ⟨W, _, _, trim, t.isCore x y, fun p => by dsimp; grind only [max_def], le, ⟨Divisors.sup_mem c zero, le_sup_right⟩, ?_, t.concave,
    fun p => by dsimp; grind only [max_def], w, unit, fun p => ?_⟩
  · exact (congrArg IsConvex (funext fun p => by dsimp; grind only [max_def])).mp c
  have a := low p; have b := le p
  dsimp at a ⊢; grind only [max_def]

end FormsAsCovers.Summit.Near
