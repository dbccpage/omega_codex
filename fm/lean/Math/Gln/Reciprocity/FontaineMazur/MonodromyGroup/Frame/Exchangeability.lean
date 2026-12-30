import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Frame.Defs

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

namespace Exchangeable

open Function

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {𝓠 : Filter ℕ} {A F : ℝ → G.Sub} {S : ℕ → ℝ → ℝ → G.Sub}
  {κ : Type} {ε : ℝ}

theorem _root_.FontaineMazurTheory.Monodromy.IsFrameOrHighLevelSample.mono {m n : ℕ} {V} (h : IsFrameOrHighLevelSample F S n V) (le : m ≤ n) : IsFrameOrHighLevelSample F S m V :=
  h.imp id fun ⟨k, hk, h⟩ => ⟨k, le.trans hk, h⟩

variable (h : Exchangeable P 𝓠 A F S) (Φ : Word (ℕ × ℕ × κ))
include h

theorem val_eq (c : κ → ℝ) {V : ℕ → ℝ → G.Sub} {o : ℕ} (late : ∀ s, IsFrameOrHighLevelSample F S 0 (V s)) (eq : V o = F) :
    val (Φ.eval (branchLetter V c)) = val (Φ.eval (branchLetter (update V o fun v => G.tensor.right (A v)) c)) :=
  eq_of_forall_dist_le fun ε pos => (h.exchange Φ ε pos).elim fun _ h => h c V o late (.inl eq)

theorem exists_abs_val_eval_sub_le (pos : 0 < ε) : ∃ m₀, ∀ (c : κ → ℝ) (V : ℕ → ℝ → G.Sub), (∀ s, IsFrameOrHighLevelSample F S m₀ (V s)) →
    |val (Φ.eval (branchLetter V c)) - val (Φ.eval (branchLetter (fun _ => F) c))| ≤ ε := by
  obtain ⟨n, hn⟩ := (Φ.letters.map Prod.fst).toFinset.exists_nat_subset_range
  obtain ⟨m₀, hm⟩ := h.exchange Φ (ε / (n + 1)) (by positivity)
  refine ⟨m₀, fun c V late => ?_⟩
  let W (k s : ℕ) := if s < k then V s else F
  have obj564 k s : IsFrameOrHighLevelSample F S m₀ (W k s) := by dsimp only [W]; split_ifs; exacts [late s, .inl rfl]
  have key (k : ℕ) : |val (Φ.eval (branchLetter (W k) c)) - val (Φ.eval (branchLetter (fun _ => F) c))| ≤ k * (ε / (n + 1)) := by
    induction k with
    | zero => simp [W]
    | succ k ih =>
      have step := hm c (W (k + 1)) k (fun s => (obj564 _ s).mono (Nat.zero_le _)) (obj564 _ _)
      have same X : update (W (k + 1)) k X = update (W k) k X := by
        funext s; simp only [update_apply, W]; split_ifs <;> first | rfl | omega
      rw [same, ← h.val_eq Φ c (fun s => (obj564 _ s).mono (Nat.zero_le _)) (by simp [W])] at step
      exact (abs_sub_le _ _ _).trans ((add_le_add step ih).trans (by push_cast; linarith))
  have : Φ.eval (branchLetter V c) = Φ.eval (branchLetter (W (n + 1)) c) := Φ.eval_congr fun a ha => by
    have := Finset.mem_range.1 (hn (List.mem_toFinset.2 (List.mem_map_of_mem ha)))
    simp [branchLetter, W, this.le]
  exact this ▸ (key _).trans (by push_cast; field_simp; rfl)

theorem exists_exchangeable_tail_update (pos : 0 < ε) : ∃ m₀, ∀ (c : κ → ℝ) (V : ℕ → ℝ → G.Sub) (o : ℕ), (∀ s, IsFrameOrHighLevelSample F S m₀ (V s)) →
    |val (Φ.eval (branchLetter (update V o fun v => G.tensor.right (A v)) c)) -
      val (Φ.eval (branchLetter (fun _ => F) c))| ≤ ε := by
  refine (h.exists_abs_val_eval_sub_le Φ pos).imp fun m₀ hm c V o late => ?_
  have highIterateCombination_smul s : IsFrameOrHighLevelSample F S m₀ (update V o F s) := by rw [update_apply]; split_ifs; exacts [.inl rfl, late s]
  simpa only [h.val_eq Φ c (fun s => (highIterateCombination_smul s).mono (Nat.zero_le _)) (update_self o F V), update_idem] using hm c _ highIterateCombination_smul

theorem val_frame (u : ℝ) : val (F u) = val (A u) := by
  simpa [branchLetter] using h.val_eq (.var (0, 0, u)) id (V := fun _ => F) (o := 0) (fun _ => .inl rfl) rfl

end Exchangeable

end FontaineMazurTheory.Monodromy
