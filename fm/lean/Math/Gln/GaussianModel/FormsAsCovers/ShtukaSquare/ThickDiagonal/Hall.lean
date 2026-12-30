import Gln.GaussianModel.AllRanks.Variety.CommonDenominators

namespace FormsAsCovers.Blur.Diagonal
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology MulOpposite Grand.Variety
open Submodule (span subset_span span_le)
open scoped ENNReal Pointwise

variable {K F : Type} [OpField K] [OpField F] [Consts K F] {N A B : Set F} {Λ θ r : ℝ} {y : F}

theorem exists_denominator_of_samples [Serves K F] (n : N.Finite) (a : A.Finite) (b : B.Finite) (ap : ∀ s ∈ N, ∀ t ∈ A, s ⫫ t) (l : 0 < Λ) (r0 : 0 ≤ r) (lt : r + ‖y‖ < θ)
    (h : ∀ f ∈ span Kᵐᵒᵖ N, (∀ s ∈ A, f * s ∈ span Kᵐᵒᵖ (N * A)) → Rk ((span Kᵐᵒᵖ A).map (lmul K f)) (span Kᵐᵒᵖ B ⊔ ideal K y) ≤ .ofReal (Λ * r)) {m : ℕ} (p : 0 < m) :
    ∃ σ ∈ span Kᵐᵒᵖ A, excess K Λ A ∅ ≤ m * θ + ‖σ‖ ∧ ∃ (g : 𝔖) (w : F), ‖w‖ ≤ θ + (m : ℝ)⁻¹ ∧
      ∀ s ∈ N, g • s ⫫ σ ∧ g • s * σ ∈ span Kᵐᵒᵖ ((g • ·) '' B) ⊔ ideal K w := by
  obtain ⟨T, c, ha⟩ := exists_lies_all a.countable
  obtain ⟨G, u, v, off, idem, nG, one⟩ : ∃ (G : K) (u v : Fin m → K), Lies Tᶜ (G, u, v) ∧ G * G = G ∧ ‖G‖ = (m : ℝ)⁻¹ ∧ ∑ k, u k * G * v k = 1 := by
    obtain ⟨u, v, e⟩ := exists_compression (x := corner K m) (n := m) (by simp [corner_spec.2, p.ne'])
    obtain ⟨g, l⟩ := exists_copy_off (corner K m, u, v) c
    exact ⟨g • corner K m, g • u, g • v, l, by rw [← smul_mul', corner_spec.1], by simp [corner_spec.2], by simpa [Finset.smul_sum] using congrArg (g • ·) e⟩
  replace off k : Lies Tᶜ (u k * G) := lies_mul ((lies_prod.1 (lies_prod.1 off).2).1.apply k) (lies_prod.1 off).1
  set Y := span Kᵐᵒᵖ B ⊔ ideal K y
  let P := {f : F | f * emb K F G = f ∧ f ∈ span Kᵐᵒᵖ N ∧ ∀ s ∈ A, f * s ∈ span Kᵐᵒᵖ (N * A)}
  have le f (i : f ∈ P) : Rk ((span Kᵐᵒᵖ A).map (lmul K f)) Y ≤ .ofReal (Λ * r) := h f i.2.1 i.2.2
  have := n.fintype
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) (Fintype.card (N × Fin m) * 2)
  obtain ⟨f, i, max⟩ : ∃ f ∈ P, ∀ g ∈ P, Rk ((span Kᵐᵒᵖ A).map (lmul K g)) Y < Rk ((span Kᵐᵒᵖ A).map (lmul K f)) Y + .ofReal η := by
    have k := ENNReal.lt_add_right (ne_top_of_le_ne_top (by simp) (iSup₂_le le)) (ENNReal.ofReal_pos.2 η0).ne'
    rw [ENNReal.biSup_add (s := P) ⟨0, by simp [P]⟩, lt_biSup_iff] at k
    exact k.imp fun f ⟨i, k⟩ => ⟨i, fun g j => lt_of_le_of_lt (le_iSup₂_of_le g j le_rfl) k⟩
  let Z := span Kᵐᵒᵖ A ⊓ Y.comap (lmul K f)
  have key g (j : g ∈ P) z (k : z ∈ Z) : Rk (Kᵐᵒᵖ ∙ (g * z)) ((span Kᵐᵒᵖ A).map (lmul K f) ⊔ Y) < .ofReal (2 * η) := by
    obtain ⟨S, c, s⟩ := exists_lies_all (((a.union b).insert y).insert (emb K F G)).countable
    simp only [forall_mem_insert, mem_union, or_imp, forall_and] at s
    obtain ⟨t, o, e⟩ := flanders_rank_inequality (Y := Y) c s.2.2.1 (fun c o x m => by
      obtain ⟨b, m, _, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 m
      rw [mul_add]; exact Submodule.add_mem_sup (const_mul_mem o s.2.2.2 ‹_›) ⟨_, (commute_off o s.2.1).left_comm z⟩) f g k.1 k.2
    have := e.trans_lt <| ENNReal.mul_lt_mul_right (by simp) (by simp) <| max (f + g * emb K F t) ⟨by rw [add_mul, (commute_off o s.1).right_comm, i.1, j.1],
      add_mem i.2.1 (Submodule.smul_mem _ (op t) j.2.1), 
      fun x m => by rw [add_mul, (commute_off o (s.2.2.1 x m)).right_comm]; exact add_mem (i.2.2 x m) (Submodule.smul_mem _ (op t) (j.2.2 x m))⟩
    rw [mul_add] at this
    simpa [ENNReal.ofReal_mul] using lt_of_add_lt_add_left this
  let W := ⨆ k, Z.map (lmul K (emb K F (u k * G)))
  have sub : W ≤ span Kᵐᵒᵖ A := iSup_le fun k => Submodule.map_le_iff_le_comap.2 fun _ m => const_mul_mem (off k) ha m.1
  have near : Rk (span Kᵐᵒᵖ A) W ≤ m * .ofReal (Λ * r) := by
    refine (Rk.mono_left (X' := ⨆ k, (span Kᵐᵒᵖ A).map (lmul K (emb K F (u k * G)))) (span_le.2 fun s m => ?_)).trans <| (Rk.iSup_le_sum ..).trans <|
      le_trans (Finset.sum_le_card_nsmul _ _ _ fun k _ => (Rk.anti_right (le_iSup _ k)).trans ((Rk.map_le ..).trans (le_trans ?_ (le f i)))) (by simp)
    · rw [← mul_one s, ← map_one (emb K F), ← one, map_sum, Finset.mul_sum]
      exact sum_mem fun k _ => Submodule.mem_iSup_of_mem k ⟨_, Submodule.smul_mem _ (op (v k)) (subset_span m),
        ((commute_off (off k) (ha s m)).left_comm _).trans (by simp)⟩
    · rw [Rk.self_inf, Rk.map_left]
  obtain ⟨_, le', ⟨S, rfl⟩, e⟩ := Rk.exists_fg_near (X := W) (Y := ⊥) (ne_top_of_le_ne_top (Rk_ne_top (Submodule.fg_span a) ⊥) (Rk.mono_left sub))
    (ε := .ofReal (Λ * m * (θ - r))) (ENNReal.ofReal_pos.2 (mul_pos (by positivity) (by linarith [norm_nonneg y]))).ne'
  obtain ⟨σ, mem, dvd⟩ := exists_sample K S.finite_toSet
  refine ⟨σ, sub (le' mem), excess_le (mul_nonneg m.cast_nonneg (by linarith [norm_nonneg y])) ?_, ?_⟩
  · refine (Rk.triangle _ W _).trans ((add_le_add near ((Rk.anti_right (sup_le (le_sup_of_le_right ((span_le (p := ideal K σ)).2 dvd)) bot_le)).trans e.le)).trans ?_)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul m.cast_nonneg, ← ENNReal.ofReal_add (by positivity) (ENNReal.ofReal_pos.1 e.bot_lt).le]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨z, hz, rfl⟩ : ∃ z : Fin m → F, (∀ k, z k ∈ Z) ∧ ∑ k, emb K F (u k * G) * z k = σ := by
    obtain ⟨x, m, e⟩ := (Submodule.mem_iSup_iff_exists_finsupp ..).1 (le' mem)
    choose z m k using m
    exact ⟨z, m, by rw [← e, Finsupp.sum_fintype _ _ fun _ => rfl]; exact Finset.sum_congr rfl fun i _ => k i⟩
  have := a.to_subtype
  obtain ⟨g, fix, ap⟩ := Apart.exists_away (x := (Subtype.val : N → F)) (w := (Subtype.val : A → F))
    (pi_apart.2 fun s => .symm (pi_apart.2 fun t : A => (ap s s.2 t t.2).symm)) (∑ k, emb K F (u k * G) * z k)
  obtain ⟨x, range⟩ := countable_iff_exists_subset_range.1 (n.union (a.union b)).countable
  obtain ⟨_, ⟨t, rfl⟩, -, swap⟩ := Serves.out (K := K) g ∅ x countable_empty nofun
  replace swap s (m : s ∈ N ∪ (A ∪ B)) : emb K F t * s = g • s * emb K F t := let ⟨k, e⟩ := range m; e ▸ swap k
  have comm s (m : s ∈ A) : Commute (Units.map (emb K F : K →* F) t).1 s := (swap s (.inr (.inl m))).trans (congrArg (· * _) (congrFun fix ⟨s, m⟩))
  choose c nc hc using fun q : N × Fin m => exists_of_Rk_lt <| key (q.1 * emb K F (t⁻¹.1 * (u q.2 * G))) ⟨by simp only [mul_assoc, ← map_mul, idem],
    Submodule.smul_mem _ (op _) (subset_span q.1.2), fun s m => by
      rw [Commute.right_comm (by rw [map_mul]; exact (comm s m).units_inv_left.mul_left (commute_off (off _) (ha s m)))]
      exact Submodule.smul_mem _ (op _) (subset_span (mul_mem_mul q.1.2 m))⟩ _ (hz q.2)
  obtain ⟨w₁, d, n₁⟩ := exists_dvd_all .univ fun q : N × Fin m => op (c q) • (q.1 * emb K F (t⁻¹.1 * (u q.2 * G)) * z q.2)
  obtain ⟨w, d', nw⟩ := exists_dvd_all .univ ![w₁, y, f]
  refine ⟨g, emb K F t * w, ?_, fun s m => ⟨ap.apply ⟨s, m⟩, ?_⟩⟩
  · have := n₁.trans (Finset.sum_le_card_nsmul _ _ (2 * η) fun q _ => (rank_mul_le_right ..).trans (by simpa using (nc q).le))
    have k := i.1 ▸ rank_mul_le_right f (emb K F G)
    simp only [Fin.sum_univ_three, Matrix.cons_val, Finset.card_univ, nsmul_eq_mul, OpHom.rank_map] at nw this k
    linarith [rank_mul_le_right (emb K F t) w]
  have : s * emb K F t⁻¹.1 * ∑ k, emb K F (u k * G) * z k ∈ span Kᵐᵒᵖ B ⊔ ideal K w := by
    rw [Finset.mul_sum]
    refine sum_mem fun k _ => ?_
    have l : (span Kᵐᵒᵖ A).map (lmul K f) ⊔ Y ≤ span Kᵐᵒᵖ B ⊔ ideal K w :=
      sup_le (le_sup_of_le_right fun _ ⟨_, _, e⟩ => e ▸ (d' 2 (by simp)).mul_right _) (sup_le_sup_left (ideal_mono (d' 1 (by simp))) _)
    simpa [mul_assoc] using add_mem (l (hc (⟨s, m⟩, k))) (Submodule.mem_sup_right ((d' 0 (by simp)).trans (d (⟨s, m⟩, k) (by simp))))
  obtain ⟨b, i, _, ⟨x, rfl⟩, e⟩ := Submodule.mem_sup.1 this
  refine Submodule.mem_sup.2 ⟨emb K F t * b, (span_le (p := (span Kᵐᵒᵖ ((g • ·) '' B)).comap (lmul K (emb K F t)))).2 (fun s m =>
    mem_of_eq_of_mem (s := span Kᵐᵒᵖ ((g • ·) '' B)) (swap s (.inr (.inr m))) (Submodule.smul_mem _ (op t.1) (subset_span (mem_image_of_mem (g • ·) m)))) i, _, ⟨x, rfl⟩, ?_⟩
  rw [mul_assoc, ← mul_add, e, ← mul_assoc, ← mul_assoc, swap s (.inl m), mul_assoc (g • s), ← map_mul]; simp

theorem exists_greedy {Y : Submodule Kᵐᵒᵖ F} {c : ℝ≥0∞} (fin : c ≠ ∞) {k : ℕ} (h : Rk (span Kᵐᵒᵖ (N * A)) Y ≤ k * c) : ∃ τ : Fin k → F, (∀ j, τ j ∈ span Kᵐᵒᵖ N) ∧
    ∀ f ∈ span Kᵐᵒᵖ N, (∀ s ∈ A, f * s ∈ span Kᵐᵒᵖ (N * A)) → Rk ((span Kᵐᵒᵖ A).map (lmul K f)) (span Kᵐᵒᵖ (range τ * A) ⊔ Y) ≤ c := by
  induction k generalizing Y with
  | zero => exact ⟨0, by simp, fun f _ m => (Rk.mono ((Submodule.map_span_le ..).2 m) le_sup_right).trans (h.trans (by simp))⟩
  | succ k i =>
    by_cases! small : ∀ f ∈ span Kᵐᵒᵖ N, (∀ s ∈ A, f * s ∈ span Kᵐᵒᵖ (N * A)) → Rk ((span Kᵐᵒᵖ A).map (lmul K f)) Y ≤ c
    · exact ⟨0, by simp, fun f m n => (Rk.anti_right le_sup_right).trans (small f m n)⟩
    obtain ⟨f, m, n, big⟩ := small
    rw [← sup_eq_right.2 ((Submodule.map_span_le (lmul K f) ..).2 n), Rk.sup_left, Nat.cast_succ, add_one_mul, add_comm _ c] at h
    obtain ⟨τ, mem, good⟩ := i ((ENNReal.add_le_add_iff_left fin).1 ((add_le_add big.le le_rfl).trans h))
    refine ⟨Fin.cons f τ, Fin.cases m mem, fun g x y => (good g x y).trans_eq' (congrArg _ ?_)⟩
    rw [Fin.range_cons, insert_eq, union_mul, Submodule.span_union, singleton_mul, Submodule.map_span, sup_left_comm, sup_assoc]; rfl

end FormsAsCovers.Blur.Diagonal
