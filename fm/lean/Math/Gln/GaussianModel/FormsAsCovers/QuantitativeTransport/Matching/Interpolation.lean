import Gln.GaussianModel.AllRanks.Transport.GenericPoints
import Gln.GaussianModel.AllRanks.Variety.SystemProducts
import Gln.GaussianModel.AllRanks.Code.Main

noncomputable section
namespace FormsAsCovers.Rate.Match
open GaussianFoundations GaussianFoundations.Laurent Maass Finset Function

variable {K κ : Type} [OpField K] [Fintype κ] {S T : Set Site} {r : ℝ}

theorem exists_copies (cS : S.Countable) (cT : T.Countable) (d : Disjoint S T) (n : ℕ) :
    ∃ h : Fin n → Laurent.Sym, (∀ k, ∀ s ∈ S, h k s = s) ∧ Pairwise fun k l => Disjoint (h k '' T) (h l '' T) := by
  induction n with
  | zero => exact ⟨1, by simp, Subsingleton.pairwise⟩
  | succ n ih =>
    obtain ⟨h, fix, p⟩ := ih
    obtain ⟨g, e, new⟩ := exists_perm_disjoint cS cT (Set.countable_iUnion fun k => cT.image (h k)) <| Set.disjoint_iUnion_left.2 fun k =>
      Set.disjoint_right.2 fun s m ⟨t, n, e⟩ => Set.disjoint_left.1 d m ((h k).injective (e.trans (fix k s m).symm) ▸ n)
    rw [Set.disjoint_iUnion_left] at new
    exact ⟨Fin.cons g h, Fin.cases e fix, pairwise_fin_succ_iff.2 ⟨new, fun k => (new k).symm, p⟩⟩

theorem exists_near_inverse (s : K) : ∃ z, ‖1 - s * z‖ ≤ 1 - ‖s‖ ∧ ‖1 - z * s‖ ≤ 1 - ‖s‖ := by
  obtain ⟨z, h⟩ := OpField.regular s
  have k {e : K} (i : e * e = e) (l : ‖s‖ ≤ ‖e‖) : ‖1 - e‖ ≤ 1 - ‖s‖ := by
    have := rank_add i (IsIdempotentElem.one_sub i) (by simp [mul_sub, i]) (by simp [sub_mul, i])
    rw [add_sub_cancel, OpField.norm_one] at this; linarith
  exact ⟨z, k (by rw [← mul_assoc, h]) ((congrArg _ h).ge.trans (rank_mul_le_left ..)),
    k (by rw [mul_assoc, ← mul_assoc s, h]) (le_trans (by rw [← mul_assoc, h]) (rank_mul_le_right s _))⟩

theorem le_norm_mul (s t : K) : ‖s‖ + ‖t‖ - 1 ≤ ‖s * t‖ := by
  obtain ⟨z, -, h⟩ := exists_near_inverse s
  have := norm_add_le_of_le (rank_mul_le_left (1 - z * s) t) (rank_mul_le_right z (s * t))
  rw [show (1 - z * s) * t + z * (s * t) = t by noncomm_ring] at this; linarith

theorem exists_generator {u : κ → K} (cS : S.Countable) (cT : T.Countable) (d : Disjoint S T) (lies : ∀ a, Lies (T ∪ S) (u a)) (n : ℕ)
    (low : ∀ A : Fin n → κ → K, Lies Tᶜ A → ∃ c : κ → K, Lies Tᶜ c ∧ (∀ i, ∑ a, A i a * c a = 0) ∧ r ≤ ‖∑ a, u a * c a‖) :
    ∃ (γ : K) (c : κ → K), Lies Sᶜ γ ∧ ‖γ‖ ≤ (n + 1 : ℝ)⁻¹ ∧ r ≤ ‖∑ a, u a * (γ * c a)‖ ∧
      ∀ g, Lies T g → (∀ a, Commute g (u a)) → Commute g (∑ a, u a * (γ * c a)) := by
  obtain ⟨h, fix, apart⟩ := exists_copies cS cT d (n + 1)
  have inv k s (m : s ∈ S) : (h k)⁻¹ s = s := by rw [Equiv.Perm.inv_eq_iff_eq, fix k s m]
  choose c off zero big using fun k : Fin (n + 1) => low (fun l a => (h k)⁻¹ • h (k.succAbove l) • u a) <| lies_pi.2 fun l => lies_pi.2 fun a =>
    (((lies a).image _).image _).mono <| by
      rintro _ ⟨_, ⟨t, m | m, rfl⟩, rfl⟩ n
      · exact Set.disjoint_left.1 (apart (k.succAbove_ne l)) ⟨t, m, rfl⟩ ⟨_, n, by simp⟩
      rw [fix _ t m, inv _ t m] at n; exact Set.disjoint_left.1 d m n
  let s k := ∑ a, u a * c k a
  choose z near _ using fun k => exists_near_inverse (s k)
  obtain ⟨x, sub⟩ := Set.countable_iff_exists_subset_range.1 (Set.countable_range (Sum.elim u s))
  choose θ unit oθ eq using fun k => OpField.swaps (h k)⁻¹ S (h k • x ·) cS (inv k)
  replace eq k i : θ k * h k • Sum.elim u s i = Sum.elim u s i * θ k := by
    obtain ⟨m, e⟩ := sub ⟨i, rfl⟩; simpa only [e, inv_smul_smul] using eq k m
  choose θ' right using fun k => (unit k).exists_right_inv
  obtain ⟨A, cA, sub', o⟩ : ∃ A : Set Site, A.Countable ∧ S ⊆ A ∧ Lies A (s, z, θ, fun k a => h k • u a, fun k a => h k • c k a) :=
    (exists_lies _).elim fun A h => ⟨A ∪ S, h.1.union cS, Set.subset_union_right, h.2.mono Set.subset_union_left⟩
  simp only [lies_prod, lies_pi] at o
  obtain ⟨E, mul, sum, rank, new⟩ : ∃ E : Fin (n + 1) → Fin (n + 1) → K, (∀ i j k l, E i j * E k l = if j = k then E i l else 0) ∧ ∑ i, E i i = 1 ∧
      (∀ i, ‖E i i‖ = (n + 1 : ℝ)⁻¹) ∧ ∀ i j, Lies (A ∪ T)ᶜ (E i j) := by
    obtain ⟨E, mul, sum, rank⟩ := exists_matrix_units K (Fin (n + 1))
    obtain ⟨g, -, o⟩ := Grand.Transport.exists_off (Set.finite_range E.uncurry) Set.finite_empty (cA.union cT) (by simp)
    exact ⟨(g • E · ·), by simp [← smul_mul', mul], by simp [← smul_sum, sum], by simp [rank], fun i j => o _ ⟨(i, j), rfl⟩⟩
  have ap {y : K} (l : Lies A y) i j : y ⫫ E i j := l.apart (new i j) (Set.disjoint_left.2 fun _ a b => b (.inl a))
  have main : ∑ a, u a * ((∑ l, θ l * E l 0) * ∑ k, h k • c k a * (E 0 k * θ' k)) = ∑ k, s k * E k k := by
    have one a l k : u a * (θ l * E l 0 * (h k • c k a * (E 0 k * θ' k))) = θ l * (h l • u a * h k • c k a) * (E l k * θ' k) := by
      have := eq l (.inl a)
      rw [mul_assoc (θ l), ← (ap (o.2.2.2.2 k a) l 0).commute.left_comm, ← mul_assoc (E l 0), mul, ite_eq_left rfl, ← mul_assoc (θ l) (h l • u a)]
      erw [this]; simp only [mul_assoc, Sum.elim_inl]
    simp only [sum_mul_sum]; simp only [mul_sum, one]
    rw [sum_comm]; simp only [sum_comm (γ := κ), ← sum_mul, ← mul_sum]
    refine sum_congr rfl fun l _ => (Fintype.sum_eq_single l fun k ne => ?_).trans ?_
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq ne.symm
      have := congrArg (h k • ·) (zero k i)
      simp only [smul_sum, smul_mul', smul_inv_smul, smul_zero] at this; simp [this]
    simp only [← smul_mul', ← smul_sum]
    erw [eq l (.inr l)]; rw [mul_assoc, (ap (o.2.2.1 l) l l).commute.left_comm, right, mul_one]; rfl
  refine ⟨∑ l, θ l * E l 0, _, ?_, ?_, le_of_le_of_eq ?_ (congrArg _ main.symm), fun g l com => main ▸ ?_⟩
  · exact (lying K Sᶜ).sum_mem fun l _ => (lying K _).mul_mem (oθ l) ((new l 0).mono (Set.compl_subset_compl.2 fun _ m => .inl (sub' m)))
  · exact le_trans (by simp [sum_mul, mul_assoc, mul]) ((rank_mul_le_right (∑ l, θ l * E l 0) _).trans (rank 0).le)
  · have e : 1 = (∑ k, s k * E k k) * ∑ k, z k * E k k + ∑ k, (1 - s k * z k) * E k k := by
      simp [sum_mul_sum, fun k l => (ap (o.2.1 l) k k).commute.symm.mul_mul_mul_comm, mul, sub_mul, sum]
    have k : ‖∑ k, (1 - s k * z k) * E k k‖ ≤ ∑ _k : Fin (n + 1), (1 - r) * (n + 1 : ℝ)⁻¹ := norm_sum_le_of_le _ fun k _ => by
      grw [(OpField.tensor (ap ((lying K A).sub_mem (one_mem _) ((lying K A).mul_mem (o.1 k) (o.2.1 k))) k k)).2, rank, near, ← big k]
    have := (congrArg norm e).trans_le ((norm_add_le ..).trans (add_le_add (rank_mul_le_left ..) k))
    simp only [OpField.norm_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ] at this
    rw [mul_left_comm, mul_inv_cancel₀ (by positivity)] at this; linarith
  exact .sum_right _ _ _ fun k _ => .mul_right (.sum_right _ _ _ fun a _ => (com a).mul_right (l.apart ((off k).apply a) disjoint_compl_right).commute)
    (l.apart (new k k) (Set.disjoint_left.2 fun _ a b => b (.inr a))).commute

end FormsAsCovers.Rate.Match
