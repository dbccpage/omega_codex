import Gln.GaussianModel.Foundations.Lines.SpecialClasses.ForcedConditions
import Gln.GaussianModel.Foundations.Lines.SpecialClasses.ConditionLowerBounds
import Gln.GaussianModel.Foundations.Lines.SpecialClasses.Sums

namespace GaussianFoundations.Lines.Special
open Finset
variable {N L F : Type} [CompleteLattice L] [Legs (N × Fin 8) L] [Fintype F] {r r' : N} {A : Line L r} {A' : Line L r'}
  {k l k' l' : Fin 8} {X : L} {d τ c : ℝ} {n : ℕ}

theorem rk_le_of_forced {a : F → A.Point} {b : F → A'.Point} (hr : r ≠ r') (h : k ≠ l) (h' : k' ≠ l')
    (ns : ∀ d w τ c, ¬IsSpecial k k' a b d w τ c) (hτ : 0 < τ) (hX : X ≤ below A k l d ⊓ below A' k' l' n)
    (lies : Lies ({(r, k), (r, l)} ∪ {(r', k'), (r', l')}) X) (hc : ∀ s α, X ⊓ (A.tripod l).x s ≤
      weighted (total ((a α).step k) (A.tripod l).x) (total ((b α).step k') (A'.tripod l').x) τ (s + c)) :
    rk ({(r, k), (r, l)} ∪ {(r', k'), (r', l')}) X ≤ (A.unit * A'.unit) ^ 2 *
      ∑ t ∈ range n, (n - t) * ((d - Fintype.card F * (c - 1 - τ * (t + 1) - τ * (n - t) / 2) + 1 / 2) ^ 2 / 2) := by
  have fin := finRank_of_below hr (by simpa) (by simpa) hX lies
  have κ := (mul_pos A.unit_pos A'.unit_pos).le
  have nn (t) (m : t ∈ range n) : (0 : ℝ) ≤ n - t := sub_nonneg.2 (mod_cast (mem_range.1 m).le)
  obtain ⟨b₁, b₂⟩ := le_inf_iff.1 (hX.trans (inf_le_inf ((Graded.total_deg_le ..).trans inf_le_right) ((Graded.total_deg_le ..).trans inf_le_right)))
  let f (s : ℕ) := rk ({(r, k), (r, l)} ∪ {(r', k'), (r', l')}) (X ⊓ (A.tripod l).x s)
  have step (s : ℕ) : f s - f (s + 1) ≤ ∑ t ∈ range n, (A.unit * A'.unit) ^ 2 *
      ((n - t) * max (d - Fintype.card F * (c - 1 - τ * (t + 1) - τ * (n - t) / 2) - s) 0) := by
    have le : (A.tripod l).x (s + 1) ≤ (A.tripod l).x s := (A.tripod l).flag_x.anti (by simp)
    have fin := fin.inf_left (Y := (A.tripod l).x s) (by legs)
    have e := realExcess_eq _ _ ((A.tripod l).x (s + 1)) fin
    rw [inf_assoc, inf_eq_right.2 le] at e
    simp only [f, Nat.cast_succ, ← e]
    refine (excess_le_sum (range n) (fun t => (A.tripod l).deg s ⊔ (A.tripod l).x (s + 1) ⊔ ((A'.tripod l').deg t ⊔ (A'.tripod l').x (t + 1)))
      (fun Z m h => ?_) fin).trans (sum_le_sum fun t m => ?_)
    · have h := le_of_layers (t := n) {(r', l')} (A'.tripod l').flag_x (A'.tripod l').isCompl fun t m => h t (mem_range.2 (mod_cast m))
      have h := (le_inf h (m.trans (inf_le_of_left_le b₂))).trans (Exact.proj_le {(r', l')} ((A'.tripod l').isCompl n).disjoint le_rfl)
      exact (le_inf (h.trans_eq (sup_comm ..)) (m.trans inf_le_right)).trans_eq (proj_of_le ((A.tripod l).isCompl s).symm.disjoint le)
    · have e := excess_coeff_le (X := X ⊓ (A.tripod l).x s) (a := a) (b := b) (d := d) (w := n) (c := s + c) hr (isCurve_const h.symm 0)
        (isCurve_const h'.symm 0) hτ s.cast_nonneg t.cast_nonneg
      rw [Set.pair_comm (r, l), Set.pair_comm (r', l'), below, below, total_comm, total_comm (A'.tripod l').deg] at e
      refine (e (inf_le_of_left_le hX) fin.lies fun α => by rw [total_comm, total_comm _ ((b α).step k')]; exact hc s α).trans ?_
      refine (mul_le_mul_of_nonneg_left (rk_sections_le_max (by simp [hr]) ns (nn t m) hτ) κ).trans_eq ?_
      rw [defect, sum_const, card_univ, nsmul_eq_mul]; ring_nf
  have total := sum_le_sum (s := range ⌈d⌉₊) fun s _ => step s
  have zero : X ⊓ (A.tripod l).x ⌈d⌉₊ = ⊥ := (((A.tripod l).isCompl d).disjoint.mono b₁ ((A.tripod l).flag_x.anti (Nat.le_ceil d))).eq_bot
  rw [sum_range_sub', sum_comm] at total
  simp only [f, zero, rk_bot, sub_zero, Nat.cast_zero, (A.tripod l).flag_x.top le_rfl, inf_top_eq, ← mul_sum] at total
  exact total.trans (by gcongr with t m; exacts [nn t m, sum_posPart_le ..])

theorem exists_isSpecial [Field F] [Infinite A.Point] [Infinite A'.Point] (hr : r ≠ r') (k l : Fin 8) (hq : 47 ≤ Fintype.card F)
    (a : F →+* A.Point) (b : F →+* A'.Point) : ∃ d w τ c, IsSpecial k l a b d w τ c := by
  by_contra! ns
  rename' l => k'
  obtain ⟨l, h⟩ : ∃ l, k ≠ l := (exists_ne k).imp fun _ => Ne.symm
  obtain ⟨l', h'⟩ : ∃ l, k' ≠ l := (exists_ne k').imp fun _ => Ne.symm
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℝ) = 10 ^ 8 := ⟨10 ^ 8, by norm_num⟩
  obtain ⟨q, card⟩ : ∃ q : ℝ, Fintype.card F = q := ⟨_, rfl⟩
  replace hq : 47 ≤ q := card ▸ mod_cast hq
  have ne : (r, k) ≠ (r, l) := by simpa
  have ne' : (r', k') ≠ (r', l') := by simpa
  choose u hu using fun p : F × F => exists_isCurve h (a p.1) (a p.2)
  choose y hy using fun p : F × F => exists_isCurve h' (b p.1) (b p.2)
  obtain ⟨C, eC⟩ : ∃ C : F × F → L, ∀ p, weighted (u p) (y p) 1 n = C p := ⟨_, fun _ => rfl⟩
  obtain ⟨P, eP⟩ : ∃ P : F × F → L, ∀ p : F × F,
    weighted (total ((a p.1).step k) ((a p.2).step l)) (total ((b p.1).step k') ((b p.2).step l')) (q / 2) (q * n) = P p := ⟨_, fun _ => rfl⟩
  obtain ⟨T, eT⟩ : ∃ T, below A k l (q ^ 2 * n) ⊓ below A' k' l' n = T := ⟨_, rfl⟩
  have hC p : Lies ({(r, k), (r, l)} ∪ {(r', k'), (r', l')}) (C p) :=
    eC p ▸ lies_weighted (fun s => ((hu p).lies s).mono Set.subset_union_left) fun s => ((hy p).lies s).mono Set.subset_union_right
  have hP p : Lies ({(r, k), (r, l)} ∪ {(r', k'), (r', l')}) (P p) := by rw [← eP]; legs
  have hT : FinRank _ T := finRank_of_below hr ne ne' eT.ge (by rw [← eT]; legs)
  have hG := hT.inf_left (lies_iInf hP)
  have hH := hG.inf_left (lies_iInf hC)
  have all : rk ({(r, k), (r, l)} ∪ {(r', k'), (r', l')}) T = (A.unit * A'.unit) ^ 2 * ((q ^ 2 * n) ^ 2 / 2 * (n ^ 2 / 2)) := by
    have := A.unit_pos; have := A'.unit_pos
    rw [← eT, rk_mul {(r, k), (r, l)} {(r', k'), (r', l')} (e := rfl), rk_of_rank (Graded.rank_total _ _ ne _),
      rk_of_rank (Graded.rank_total _ _ ne' _)]
    simp (disch := positivity) only [Line.unit_eq, max_eq_left]; ring
  have points := (excess_le_sum (C := ⨅ p, P p) univ P (fun Z _ h => by simpa using h) hT hP).trans <| sum_le_card_nsmul _ _ _ fun p _ =>
    eT ▸ eP p ▸ excess_point_le (τ := q / 2) (c := q * n) (n := n) hr ne ne' (by positivity) (by rw [hn]; linarith) (a p.1) (a p.2) (b p.1) (b p.2)
  have lines := (excess_le_sum (C := ⨅ p, C p) univ C (fun Z _ h => by simpa using h) hG hC).trans <| sum_le_card_nsmul _ _ _ fun p _ =>
    eC p ▸ excess_curve_le (τ := q / 2) (c := q * n) (b := b) hr (hu p) (hy p) a.injective (by linarith) (by rw [hn]; linarith)
      (by rw [card]; linarith) (inf_le_of_left_le eT.ge) hG.lies fun γ => inf_le_of_right_le (iInf_le_of_le (p.1 * γ + p.2, γ) (by simp [← eP]))
  have upper := rk_le_of_forced (τ := q / 2) (c := q * (n - 2) - 1) hr h h' ns (by positivity) (inf_le_of_left_le (inf_le_of_left_le eT.ge)) hH.lies
    fun s β => by
      rw [← card, ← add_sub_assoc]
      exact forced hr h h' (fun γ => ⟨γ - β, by simp⟩) ns (fun α => hu (α, β)) (fun α => hy (α, β))
        (fun α => inf_le_of_left_le (inf_le_of_right_le (iInf_le_of_le (α, β) (eC _).ge))) inf_le_right
  rw [realExcess_eq _ _ _ hT] at points
  rw [realExcess_eq _ _ _ hG] at lines
  simp only [card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul, card] at points lines upper
  refine (mul_lt_mul_of_pos_left (bogomolov hq hn) (pow_pos (mul_pos A.unit_pos A'.unit_pos) 2)).not_ge ?_
  linear_combination points + lines + upper - all

end GaussianFoundations.Lines.Special
