import Gln.GaussianModel.FormsAsCovers.Sheaf.Growth.RayPowers

namespace FormsAsCovers.Rate
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set MulOpposite
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal

variable {K F : Type} [OpField K] [OpField F] [Consts K F] {N A : Set F} {T : Set GaussianFoundations.Site} {Λ z η : ℝ} {w : F}

theorem exists_general (c : T.Countable) (la : ∀ t ∈ A, Lies T t) (fin : Rk (span Kᵐᵒᵖ (N * A)) (ideal K w) ≠ ∞) (e : K) (pos : 0 < η) :
    ∃ f ∈ span Kᵐᵒᵖ N, f * emb K F e = f ∧ (span Kᵐᵒᵖ A).map (lmul K f) ≤ span Kᵐᵒᵖ (N * A) ∧ ∀ s ∈ N, ∀ u : K, Lies Tᶜ u → u * e = u →
      ∀ a ∈ span Kᵐᵒᵖ A, w ∣ f * a → ∃ r, ‖r‖ ≤ η ∧ s * emb K F u * a - r ∈ (span Kᵐᵒᵖ A).map (lmul K f) ⊔ ideal K w := by
  obtain ⟨S, count, l⟩ := exists_lies (w, e)
  obtain ⟨lw, le⟩ : Lies (S ∪ T) w ∧ Lies (S ∪ T) e := by simpa using l.mono subset_union_left
  let P f := f ∈ span Kᵐᵒᵖ N ∧ f * emb K F e = f ∧ ∀ a ∈ span Kᵐᵒᵖ A, f * a ∈ span Kᵐᵒᵖ (N * A)
  let φ (f : Subtype P) := Rk ((span Kᵐᵒᵖ A).map (lmul K f.1)) (ideal K w)
  have : Nonempty (Subtype P) := ⟨0, by simp [P]⟩
  have top : iSup φ ≠ ∞ := ne_top_of_le_ne_top fin (iSup_le fun f => Rk.mono_left (Submodule.map_le_iff_le_comap.2 f.2.2.2))
  obtain ⟨f, best⟩ := lt_iSup_iff.1 ((ENNReal.lt_add_right top (ENNReal.ofReal_pos.2 (half_pos pos)).ne').trans_eq (ENNReal.iSup_add _))
  refine ⟨f, f.2.1, f.2.2.1, Submodule.map_le_iff_le_comap.2 f.2.2.2, fun s m u lu eq a mem dvd => ?_⟩
  obtain ⟨t, lt, h⟩ := flanders_rank_inequality (count.union c) (fun t m => (la t m).mono subset_union_right) (Y := ideal K w)
    (fun c l _ ⟨x, e⟩ => ⟨emb K F c * x, e ▸ (commute_off l lw).left_comm x⟩) f (s * emb K F u) mem dvd
  have new : P (f + s * emb K F u * emb K F t) := by
    rw [mul_assoc, ← map_mul]
    refine ⟨add_mem f.2.1 (Submodule.smul_mem _ (op (u * t)) (subset_span m)), ?_, fun b k => ?_⟩
    · rw [add_mul, f.2.2.1, mul_assoc, map_mul, (commute_off lt (le.of fun g e => (map_smul (emb K F) g _).symm.trans (congrArg _ e))).right_comm, ← map_mul _ u e, eq]
    rw [add_mul, mul_assoc]
    exact add_mem (f.2.2.2 b k) ((span_le (p := (span Kᵐᵒᵖ (N * A)).comap (lmul K s))).2 (fun _ k => subset_span (mul_mem_mul m k))
      (const_mul_mem (lies_mul lu (lt.mono (by simp))) la k))
  obtain ⟨r, small, k⟩ := exists_of_Rk_lt (K := K) (x := s * emb K F u * a) (Y := (span Kᵐᵒᵖ A).map (lmul K f.1) ⊔ ideal K w) (r := η) <| by
    refine lt_of_add_lt_add_left (h.trans_lt (((ENNReal.mul_lt_mul_iff_right two_ne_zero (by simp)).2 ((le_iSup φ ⟨_, new⟩).trans_lt best)).trans_eq ?_))
    rw [mul_add, two_mul (ENNReal.ofReal _), ← ENNReal.ofReal_add, add_halves] <;> positivity
  exact ⟨_, (rank_mul_le_right ..).trans ((norm_hom (emb K F).toRingHom r).trans_le small.le), k⟩

theorem exists_factor [Serves K F] (n : N.Finite) (a : A.Finite) (c : T.Countable) (la : ∀ t ∈ A, Lies T t) (ln : ∀ s ∈ N, Lies Tᶜ s) (p : 0 < Λ) (z0 : 0 ≤ z)
    (few : Rk (span Kᵐᵒᵖ (N * A)) (ideal K w) ≤ .ofReal (Λ * z)) (m : ℕ) [NeZero m] (pos : 0 < η) :
    ∃ σ ∈ span Kᵐᵒᵖ A, excess K Λ A ∅ - m * z - η ≤ ‖σ‖ ∧ ∃ b ∈ span Kᵐᵒᵖ N, ∃ e : K, ‖e‖ = (m : ℝ)⁻¹ ∧
      ∀ s ∈ N, ∃ α ∈ span Kᵐᵒᵖ A, ∃ r, ‖r‖ ≤ η ∧ w ∣ σ * s - b * emb K F e * α - r := by
  obtain ⟨E, mul, sum, rank, lE⟩ : ∃ E : Fin m → Fin m → K, (∀ i j k, E i j * E j k = E i k) ∧ ∑ i, E i i = 1 ∧ ‖E 0 0‖ = (m : ℝ)⁻¹ ∧ ∀ i j, Lies Tᶜ (E i j) := by
    obtain ⟨E, e, o, r⟩ := exists_matrix_units K (Fin m)
    obtain ⟨h, l⟩ := exists_copy_off E c
    exact ⟨h • E, by simp [← smul_mul', e], by simpa [Finset.smul_sum] using congrArg (h • ·) o, by simp [r], fun i j => (l.apply i).apply j⟩
  have m0 : (0 : ℝ) < m := mod_cast NeZero.pos m
  obtain ⟨f, mem, fix, le, h⟩ := exists_general c la (ne_top_of_le_ne_top ENNReal.ofReal_ne_top few) (E 0 0) (div_pos pos m0)
  obtain ⟨σ, ms, ker, big⟩ : ∃ σ ∈ span Kᵐᵒᵖ A, σ ∈ ⨅ i, ((ideal K w).comap (lmul K f)).comap (lmul K (emb K F (E 0 i))) ∧ excess K Λ A ∅ - m * z - η < ‖σ‖ := by
    by_contra! no
    have := (Sheaf.Growth.le_Rk a p no).trans <| (Rk.iInf_le_sum ..).trans <| Finset.sum_le_card_nsmul _ _ _ fun i _ => few.trans' <| by
      rw [← Rk.map_left, ← Rk.map_left]
      exact Rk.mono_left ((Submodule.map_mono (Submodule.map_le_iff_le_comap.2 fun _ => const_mul_mem (lE 0 i) la)).trans le)
    rw [← ENNReal.ofReal_nsmul, ENNReal.ofReal_le_ofReal_iff (by positivity), Finset.card_fin, nsmul_eq_mul] at this
    nlinarith
  obtain ⟨S, count, lN⟩ := exists_lies_all (n.insert σ).countable
  obtain ⟨g, still, away⟩ := GaussianFoundations.exists_copy c (count.mono (sdiff_subset (t := T))) count disjoint_sdiff_right
  obtain ⟨_, ⟨θ, rfl⟩, lθ, swap⟩ := Serves.out (K := K) g T (fun _ => σ) c still
  have conj : g • σ = emb K F θ * σ * emb K F ↑θ⁻¹ := by rw [show emb K F θ * σ = g • σ * emb K F θ from swap 0, mul_assoc, ← map_mul]; simp
  refine ⟨g • σ, conj ▸ Submodule.smul_mem _ (op (↑θ⁻¹ : K)) (const_mul_mem lθ la ms), by simpa using big.le, f, mem, _, rank, fun s k => ?_⟩
  have comm : Commute (g • σ) s := (((lN σ (.inl rfl)).image g).apart ((lN s (.inr k)).inter (ln s k)) (disjoint_left.2 fun _ ⟨t, i, e⟩ ⟨j, o⟩ =>
    disjoint_left.1 away j ⟨t, ⟨i, fun x => o (e ▸ (still t x).symm ▸ x)⟩, e⟩)).commute
  choose r small near using fun i => h s k (θ * E i 0) (lies_mul lθ (lE ..)) (by rw [mul_assoc, mul]) _ (const_mul_mem (lE 0 i) la ms) ((Submodule.mem_iInf _).1 ker i)
  obtain ⟨_, ⟨α, ma, rfl⟩, _, ⟨x, rfl⟩, e⟩ := Submodule.mem_sup.1 (sum_mem fun i (_ : i ∈ Finset.univ) => near i)
  replace e : f * α + w * x = s * emb K F θ * σ - ∑ i, r i := by
    simpa only [lmul_apply, Finset.sum_sub_distrib, ← mul_assoc _ _ σ, mul_assoc s _ (emb K F _), ← map_mul, mul_assoc θ.1, mul, ← Finset.sum_mul, ← Finset.mul_sum,
      ← map_sum, sum, mul_one] using e
  refine ⟨_, Submodule.smul_mem _ (op (↑θ⁻¹ : K)) ma, (∑ i, r i) * emb K F ↑θ⁻¹, ?_, x * emb K F ↑θ⁻¹, ?_⟩
  · grw [rank_mul_le_left, norm_sum_le_of_le _ fun i _ => small i]; simp [mul_div_cancel₀ _ m0.ne']
  · rw [comm, fix, conj, smul_eq, MulOpposite.unop_op]; linear_combination (norm := noncomm_ring) -e * emb K F ↑θ⁻¹

variable (K) in
def Factors (N A : Set F) (ε η : ℝ) : Prop := ∃ σ ∈ span Kᵐᵒᵖ A, 1 - ε ≤ ‖σ‖ ∧ ∃ b ∈ span Kᵐᵒᵖ N, ∃ (c : K) (w : F), ‖c‖ ≤ ε ∧ ‖w‖ ≤ η ∧
  ∀ s ∈ N, ∃ a ∈ span Kᵐᵒᵖ A, w ∣ σ * s - b * emb K F c * a

theorem Factors.copy {ε} (g : 𝔖) : Factors K N A ε η → Factors K ((g • ·) '' N) ((g • ·) '' A) ε η
  | ⟨σ, ms, big, b, mb, c, w, sc, sw, h⟩ => ⟨_, copy_mem_span g ms, by simpa using big, _, copy_mem_span g mb, g • c, g • w, by simpa, by simpa,
    forall_mem_image.2 fun s m => let ⟨a, ma, x, e⟩ := h s m; ⟨_, copy_mem_span g ma, g • x, by simpa [smul_sub, map_smul] using congrArg (g • ·) e⟩⟩

theorem exists_factors [Serves K F] (n : N.Finite) (a : A.Finite) (p : 0 < Λ) (z0 : 0 ≤ z) (few : Rk (span Kᵐᵒᵖ (tens N A)) (ideal K w) ≤ .ofReal (Λ * z))
    (m : ℕ) [NeZero m] {ε : ℝ} (small : (m : ℝ)⁻¹ ≤ ε) (rich : 1 - ε < excess K Λ A ∅ - m * z) (lt : ‖w‖ < η) : ∃ g : 𝔖, Factors K N ((g • ·) '' A) ε η := by
  obtain ⟨g, eg⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.even n.countable
  obtain ⟨h, eh⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.odd a.countable
  suffices Factors K (ev '' N) (od '' A) ε η by
    rw [image_congr (f := ev) eg, image_congr (f := od) eh] at this
    exact ⟨g⁻¹ * h, by simpa only [image_image, inv_smul_smul, image_id', mul_smul] using this.copy g⁻¹⟩
  obtain ⟨T, count, l⟩ := exists_lies_all (a.image od).countable
  obtain ⟨θ, pos, tiny⟩ := exists_pos_mul_lt (sub_pos.2 lt) (n.image ev).toFinset.card
  obtain ⟨σ, ms, big, b, mb, c, rank, all⟩ := exists_factor (n.image ev) (a.image od) (count.mono inter_subset_left)
    (forall_mem_image.2 fun t m => (l _ ⟨t, m, rfl⟩).inter (lies_range_odd_oddEmbedding t))
    (forall_mem_image.2 fun s _ => (lies_ev s).mono (disjoint_halves.mono_right inter_subset_right).subset_compl_right) p z0 few m (lt_min pos (sub_pos.2 rich))
  choose! α ma r sr dvd using all
  obtain ⟨y, all, sy⟩ := exists_dvd_all (n.image ev).toFinset r
  obtain ⟨x, left, right, sx⟩ := exists_ideal_sup K w y
  refine ⟨σ, ms, ?_, b, mb, c, x, rank.trans_le small, ?_, fun s m => ⟨_, ma s m, by simpa using add_mem (left (dvd s m)) (right (all s ((Finite.mem_toFinset _).2 m)))⟩⟩
  · grw [← big, min_le_right, ← image_empty od, excess_image_oddEmbedding a finite_empty, image_empty]; simp
  · grw [sx, sy, Finset.sum_le_card_nsmul _ _ _ fun s m => sr s ((Finite.mem_toFinset _).1 m), nsmul_eq_mul, min_le_left]; linarith

end FormsAsCovers.Rate
