import Gln.GaussianModel.RankTwo.Points.Blocks.VanishingMeanErrors
import Gln.GaussianModel.RankTwo.Points.RandomPoints.TypicalPrimes

noncomputable section
namespace RankTwoForms.Planes.States
open Points Points.Blocks Filter Topology Finset Real
open scoped Classical

def usual : Filter (RayPrime × ℕ) := .comk (fun S => Rare fun p => (p : ℝ)⁻¹ * #{x ∈ range p | (p, x) ∈ S}) (.of_tendsto (by simp))
  (fun _ h _ s => h.mono (.of_forall fun p => by gcongr)) fun _ h _ k => (h.add k).mono (.of_forall fun p => by
    rw [← mul_add]; gcongr; exact_mod_cast (card_le_card (by grind)).trans (card_union_le ..))

variable {S : RayPrime × ℕ → Prop} {C ε : ℝ}

theorem usual_iff [DecidablePred S] : (∀ᶠ x in usual, S x) ↔ Rare fun p => (p : ℝ)⁻¹ * #{x ∈ range p | ¬S (p, x)} := by
  rw [Filter.Eventually, usual, mem_comk]; congr!

theorem usual_iff_slopes [DecidablePred S] : (∀ᶠ x in usual, S x) ↔ Rare fun p => slopes p fun x => if ¬S (p, x % p) then 1 else 0 := by
  simp only [usual_iff, fun p => slopes_mod p fun x => if ¬S (p, x) then 1 else 0, sum_boole]

theorem usual_fst : Tendsto Prod.fst usual cofinite := tendsto_iff_eventually.2 fun _ h => usual_iff.2 <|
  (Rare.of_tendsto tendsto_const_nhds).mono (h.mono fun p h => by simp [h])

theorem usual_snd : Tendsto Prod.snd usual atTop := tendsto_atTop.2 fun n => usual_iff.2 <|
  ((Rare.of_tendsto tendsto_prime.inv_tendsto_atTop).mul n.cast_nonneg).mono <| .of_forall fun p => by
    rw [Pi.inv_apply, mul_comm]; gcongr; exact (card_le_card (t := range n) (by grind)).trans (by simp)

theorem usual_principal : ∃ᶠ x in usual, x.1.Principal := fun e => by
  refine (le_of_tendsto_of_tendsto' ((RayPrime.tendsto_window_principal one_le_two).comp tendsto_exp_atTop) (usual_iff_slopes.1 e) fun t => ?_).not_gt (by positivity)
  refine (sum_le_sum fun p m => ?_).trans (sum_le_sum_of_subset_of_nonneg (fun p m => ?_) fun _ _ _ => by positivity) <;> simp at m
  · simp [m.2]
  have a := log_le_log (mod_cast p.2.pos) m.1.1; have b := log_lt_log (exp_pos t) m.1.2
  simp [log_mul] at a b ⊢; constructor <;> linarith [log_two_lt_d9]

instance : usual.NeBot := (frequently_true_iff_neBot _).1 (usual_principal.mono fun _ _ => trivial)

theorem usual_le {d : RayPrime → ℕ → ℝ} (e : 0 < ε) (h : ∀ᶠ ζ : ℕ in atTop, (∀ p, 0 ≤ d p ζ) ∧ ∀ S : Finset RayPrime, ∑ p ∈ S, log p / √p * d p ζ ≤ C * log ζ) :
    ∀ᶠ x in usual, d x.1 x.2 ≤ ε := by
  obtain ⟨n, h⟩ := eventually_atTop.1 h
  have r := Rare.residues (n := 1) (d := fun p ζ => if n < ζ 0 then d p (ζ 0) else 0) (C := |C|) (by grind) fun t o ζ l S => by
    split_ifs with k
    · grw [(h _ k.le).2, ← (log_le_iff_le_exp (mod_cast k.pos)).2 (l 0), ← le_abs_self]
    · simp; positivity
  refine usual_iff_slopes.2 (((r.mul (inv_nonneg.2 e.le)).add (usual_iff_slopes.1 (usual_snd.eventually_gt_atTop n))).mono (.of_forall fun p => ?_))
  simp only [Weight.pow_succ_apply, Fin.cons_zero, Weight.const, Weight.IsMean.mass_eq, one_mul, ← Weight.const_mul, ← Weight.map_add]
  refine Weight.IsFinite.mono _ fun x => ?_
  by_cases k : n < x % p <;> simp only [k, ↓reduceIte, not_true, not_false_iff, add_zero] <;> split
  exacts [(one_le_inv_mul₀ e).2 (le_of_not_ge ‹_›), mul_nonneg (by positivity) ((h _ k.le).1 p), by simp, by simp]

end RankTwoForms.Planes.States
