import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Entropy.SublinearBound
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Entropy.Majority
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.RandomBranchSample.PolynomialGerms

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

open Entropy CompleteMetricLattice

variable {Λ Λ' : DepthSpace} {G : Ground Λ} {H : Ground Λ'} {P : PrimeDepths Λ} {𝓠 : Filter ℕ} {ι : Type*} {F : Filter ι}
  {y B : ℝ → G.Sub} {n : ℕ} {ε σ b s : ℝ} {Q : Set ℕ}

theorem Built.rename (h : Built P y n B) (g : ℕ ↪ ℕ) : Built P y n fun u => (G.rename g).sub (B u) := by
  induction h with
  | letter n f => simpa only [G.rename_rename_sub] using Built.letter n _
  | rational n h => exact .rational n (h.map _)
  | sup _ _ a b => simpa only [SupHomClass.map_sup] using a.sup b
  | inf _ _ a b => simpa only [InfHomClass.map_inf] using a.inf b

theorem Built.vote_built_majority (h : Built P y n B) (N j : ℕ) : Built P y (n + 2 * N) fun u => Majority.majorityVoteSubspace (B u) N j := by
  unfold Majority.majorityVoteSubspace
  induction N generalizing j with
  | zero => cases j <;> simp only [atLeast_zero, atLeast_zero_succ] <;> exact .rational _ (.const_germ _)
  | succ N ih =>
    simp only [atLeast_succ]
    exact ((ih j).mono (Nat.le_succ _)).sup ((ih (j - 1)).inf ((h.rename _).mono (by omega)))

theorem Value.map_majorityVoteSubspace (v : Value G H) (N j : ℕ) : v (fun u => Majority.majorityVoteSubspace (B u) N j) = Majority.majorityVoteSubspace (v B) N j := by
  unfold Majority.majorityVoteSubspace
  induction N generalizing j with
  | zero => cases j <;> simp only [atLeast_zero, atLeast_zero_succ, v.map_top, v.map_bot]
  | succ N ih => simp only [atLeast_succ, v.map_sup, v.map_inf, ih]; simp only [Ground.copy₂, v.map_rename]

theorem Built.invariant (h : Built P y n B) (hy : Invariant P atTop Q ε y) (hε : 0 < ε) (share : HasShare Q s) (pos : 0 < s) :
    Invariant P atTop Q (22 ^ n * ε) B := by
  induction h with
  | letter n f => exact (hy.map _).mono le_rfl (le_mul_of_one_le_left hε.le (one_le_pow₀ (by norm_num)))
  | rational n h => exact (rational_iff.1 h _ (by positivity)).mono (subset_univ _) le_rfl
  | sup _ _ a b => exact (a.sup_inf b (by positivity) share pos).1.mono le_rfl (le_of_eq (by ring))
  | inf _ _ a b => exact (a.sup_inf b (by positivity) share pos).2.mono le_rfl (le_of_eq (by ring))

theorem Fine.built [thick : IsThick 𝓠] {y B : ι → ℝ → G.Sub} (hy : Fine P atTop 𝓠 F y) (h : ∀ᶠ i in F, Built P (y i) n (B i)) :
    Fine P atTop 𝓠 F B := fun ε pos => by
  obtain ⟨Q, mem, inv⟩ := hy (ε / 22 ^ n) (by positivity)
  obtain ⟨s, hs, share⟩ := thick.exists_share Q mem
  exact ⟨Q, mem, (h.and inv).mono fun i h => (h.1.invariant h.2 (by positivity) share hs).mono le_rfl (le_of_eq (by field_simp))⟩

variable (P) in
theorem Value.exists_built (v : Value G H) (hb : 0 < b) (hσ : 0 < σ) : ∃ n, ∀ ⦃y t A T' T R⦄,
    (v.rational P).IsPiece σ t (v y) A T' T R → b ≤ relVal (v y ⊓ T) T' →
      ∃ B, Built P y n B ∧ dist (v B) (H.tensor.left A) ≤ 18 * σ := by
  obtain ⟨N, vote⟩ := Majority.exists_dist_majorityVoteSubspace_le H hb (show 0 < 3 * σ by positivity)
  obtain ⟨g, hg⟩ := exists_trans_eq (IndexRelabelling.factor (0 : ℕ)) (b := IndexRelabelling.even) (c := IndexRelabelling.odd) fun m n => by simp; omega
  refine ⟨2 + 2 * N, fun y t A T' T R piece size => ?_⟩
  obtain ⟨j, near⟩ := vote _ _ _ _ size (piece.dist_le hσ.le)
  obtain ⟨T', hT', rfl⟩ := piece.mem_lower
  obtain ⟨R, hR, rfl⟩ := piece.mem
  have built : Built P y 2 fun u => G.tensor.left (y u) ⊓ R u ⊔ G.tensor.left (T' u) :=
    .sup (.inf (G.left_eq ▸ .letter 0 _) (.rational _ hR)) (.rational _ (Algebraic.left hT'))
  refine ⟨_, (built.vote_built_majority N j).rename g, ?_⟩
  rw [show H.tensor.left A = (H.rename g).sub ((H.copy 0).sub A) by rw [Ground.copy, H.rename_rename_sub, hg, H.left_eq]]
  simp only [v.map_rename, v.map_majorityVoteSubspace, v.map_sup, v.map_inf, v.map_left, Embedding.dist_sub]
  linarith

theorem Fine.exists_built [IsThick 𝓠] {A : ι → ℝ → G.Sub} (base : G.HasBaseCurve P) (hA : Fine P atTop 𝓠 F A) (hε : 0 < ε) :
    ∃ (k n : ℕ) (F' : Filter (Fin k → ι)), F'.NeBot ∧ F' ≤ lists F k ∧ ∀ᶠ x in F ×ˢ F',
      ∃ B, Built P (productOf A x.2) n B ∧ ∀ᶠ u in atTop, dist (B u) (G.tensor.left (A x.1 u)) ≤ ε := by
  obtain ⟨Λ', H, ⟨v⟩⟩ := exists_value G
  have hσ : 0 < ε / 36 := by positivity
  let big : Set ι := {i | ε / 2 ≤ val (v (A i))}
  obtain ⟨k, F', neBot, le, b, hb, pieces⟩ := exists_pieces (F := F ⊓ 𝓟 big) (A := A) (a := min 1 (ε / 4)) v base
    (hA.comp (tendsto_id.mono_left inf_le_left)) ⟨by positivity, min_le_left ..⟩ (eventually_inf_principal.2 (by
      filter_upwards [v.eventually_val hA (show 0 < ε / 4 by positivity)] with i near (mem : ε / 2 ≤ _)
      exact near.mono fun u h => min_le_of_right_le (by linarith [(abs_le.1 h).1]))) hσ
  replace le : F' ≤ lists F k := le.trans (Filter.pi_mono fun _ => inf_le_left)
  obtain ⟨n, built⟩ := v.exists_built P hb hσ
  have : ∀ᶠ x in F ×ˢ F', ∃ B, Built P (productOf A x.2) n B ∧ dist (v B) (H.tensor.left (v (A x.1))) ≤ ε / 2 := by
    obtain ⟨p, hp, q, hq, h⟩ := eventually_prod_iff.1 pieces
    filter_upwards [(eventually_inf_principal.1 hp).prod_mk hq] with x hx
    obtain mem | small := le_total (ε / 2) (val (v (A x.1)))
    · obtain ⟨t, T', T, R, piece, size⟩ := h (hx.1 mem) hx.2
      exact (built piece size).imp fun B h => ⟨h.1, h.2.trans_eq (by ring)⟩
    · exact ⟨_, .rational n .bot, by simpa [dist_of_le (bot_le (α := H.Sub)), val_bot] using small⟩
  obtain ⟨B, hB⟩ := skolem.1 this
  refine ⟨k, n, F', neBot, le, ?_⟩
  filter_upwards [hB, v.eventually_dist (((fine_productOf hA k).comp (tendsto_snd.mono_right le)).built (hB.mono fun _ h => h.1))
    (hA.comp tendsto_fst).left (half_pos hε)] with x h near
  exact ⟨B x, h.1, near.mono fun u hu => by rw [v.map_left] at hu; linarith [h.2]⟩

end FontaineMazurTheory.Monodromy
