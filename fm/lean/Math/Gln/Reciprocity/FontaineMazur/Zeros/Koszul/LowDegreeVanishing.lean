import Gln.Reciprocity.FontaineMazur.Zeros.Koszul.VertexDeletion

open MetricLattice Finset

namespace FontaineMazurTheory.Zeros.Koszul.Setting

open Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {G : Ground Λ} {Q : Form K} {ι : Type} [DecidableEq ι] [Fintype ι]
  {A B e : ℝ} {s J X : Finset ι} {j : ι} {P D : ι → Pt K → ℝ} {m : ℤ} {S : Setting G Q ι}

variable (S) in
structure Exhausted (J : Finset ι) (P : ι → Pt K → ℝ) : Prop where
  edge : ∀ j ∈ J, ∀ l ∈ J, S.E j l = 0
  deg_eq : ∀ j ∈ J, deg (P j) + 2 * S.half j = 1

theorem Exhausted.erase (h : S.Exhausted J P) (j : ι) : S.Exhausted (J.erase j) P :=
  ⟨fun _ a _ b => h.1 _ (mem_of_mem_erase a) _ (mem_of_mem_erase b), fun _ a => h.2 _ (mem_of_mem_erase a)⟩

theorem Exhausted.add (h : S.Exhausted J P) (out : j ∉ J) (Ψ) : S.Exhausted J (P + Pi.single j Ψ) :=
  ⟨h.1, fun l hl => by simpa [ne_of_mem_of_not_mem hl out] using h.2 l hl⟩

omit [DecidableEq ι] [Fintype ι] in
theorem free_of_notMem (out : j ∉ J) : ∀ a ∈ J ×ˢ (univ : Finset Bool), a.1 ≠ j :=
  fun _ h => ne_of_mem_of_not_mem (mem_product.1 h).1 out

omit [DecidableEq ι] [Fintype ι] in
theorem letters_of_mem (h : j ∈ J) (b : Bool) : (j, b) ∈ J ×ˢ univ := mem_product.2 ⟨h, mem_univ _⟩

theorem Fit.low_of_all (h : S.Fit 0 0 (s ×ˢ univ) s P 0) (hJ : S.Exhausted s P) (he : 0 ≤ e) (hm : 1 ≤ m) :
    S.excess more e m (s ×ˢ univ) s P 0 0 ≤ 0 := by
  obtain rfl | ⟨j, hj⟩ := s.eq_empty_or_nonempty
  · exact S.coords.excess_nonpos (h.off P) alternates_more fun T mem => .inl (by simp_all [more])
  have full : ∀ T ∈ faces (away (s ×ˢ univ) j), deg (S.shift (P + Pi.single j (S.both j)) T j) = 1 := fun T mem => by
    rw [S.shift_of_free (fun _ h => (mem_away.1 h).2) mem, deg_add_single h.top.test (S.test_both j), if_pos rfl, deg_both, hJ.2 j hj]
  have zero : ∀ T ∈ faces (away (s ×ˢ univ) j), S.terms s (P + Pi.single j (S.both j)) 0 0 T = ⊥ := fun T mem =>
    eq_bot_mono ((S.space_le hj).trans inf_le_left) <| CompleteMetricLattice.eq_bot_of_val_nonpos <| by
      simp [S.val_eq_max_one_sub_deg j (S.test_shift (test_add_single h.top.test (S.test_both j) j) T j), full T mem]
  refine (h.excess_both alternates_more he hj (letters_of_mem hj) fun T mem => ?_).trans
    (S.coords.excess_nonpos (h.off _) alternates_more fun T mem => .inr (zero T mem))
  rw [zero T mem, rank, S.χ.rank_eq_chi hj, S.χ.chi_of_zero fun l hl => hJ.1 j hj l (mem_of_mem_erase hl), full T mem]
  simp

theorem Fit.low (h : S.Fit A B (J ×ˢ univ) s P D) (sub : J ⊆ s) (hJ : S.Exhausted J P) (he : #s * B < e) (hm : 1 ≤ m) :
    S.excess more e m (J ×ˢ univ) s P D D ≤ 0 := by
  induction s using eraseInduction generalizing A B J P D e m with | H s ih => ?_
  have pos : 0 < e := he.trans_le' <| mul_nonneg (by positivity) <|
    (wt_nonneg (h.top.bounded S.spare).nonneg).trans (h.top.bounded _).wt_le
  refine raise_induction (s := s) (p := fun D => S.excess more e m (J ×ˢ univ) s P D D ≤ 0) h.top.bounded
    (fun D _ zero => ?_) fun j hj D Ψ hΨ hD hD' before => ?_
  · refine (S.coords.excess_congr (V' := S.terms s P 0 0) fun T _ => S.space_congr fun l hl => by simp [zero l hl]).trans_le ?_
    obtain rfl | lt := sub.eq_or_ssubset
    · exact h.old.low_of_all hJ pos.le hm
    obtain ⟨j, hj, out⟩ := exists_of_ssubset lt
    exact h.old.of_base pos hj (free_of_notMem out) fun fit room => ih j hj fit (subset_erase.2 ⟨sub, out⟩) hJ room hm
  replace h := h.change hD
  have jets : ∀ {J P m}, S.Fit A B (J ×ˢ univ) s P D → J ⊆ s.erase j → S.Exhausted J P → 1 ≤ m →
      S.excess more e m (insert (S.spare, true) (J ×ˢ univ)) s P D (D + Pi.single j Ψ) ≤ 0 := fun h sub hJ hm =>
    h.far_jets alternates_more he hj (free_of_notMem (subset_erase.1 sub).2)
      (free_of_notMem (notMem_mono (subset_erase.1 sub).1 h.spare)) hΨ hD' fun _ _ _ _ fit room => ih j hj fit sub hJ room hm
  refine (h.raise alternates_more (free_of_notMem (notMem_mono sub h.spare)) hD'
    (le_add_of_nonneg_right (Pi.single_nonneg.2 hΨ.nonneg))).trans (add_nonpos before ?_)
  by_cases mem : j ∈ J
  · refine S.excess_vertex (S.off_terms h.spare h.slight (h.change hD').slight P) (fun b => mem_insert_of_mem (letters_of_mem mem b))
      (h.ne hj) ?_ (jets (away_product J ▸ h.mono away_subset) (erase_subset_erase j sub) (hJ.erase j) (by omega))
      fun b => jets (away_product J ▸ h.link (letters_of_mem mem b)) (erase_subset_erase j sub) ((hJ.erase j).add (by simp) _) (by omega)
    rw [← away_product, away, filter_insert, if_pos (h.ne hj).symm, away]
  · exact jets h (subset_erase.2 ⟨sub, mem⟩) hJ (by omega)

theorem Fit.low_union (h : S.Fit 0 0 ((X ∪ J) ×ˢ univ) s P 0) (sub : X ∪ J ⊆ s) (apart : Disjoint X J) (hJ : S.Exhausted J P)
    (hm : #X < m) : S.excess more 1 m ((X ∪ J) ×ˢ univ) s P 0 0 ≤ 0 := by
  induction X using Finset.induction generalizing P m with
  | empty => rw [empty_union] at *; exact h.low sub hJ (by simp) hm
  | insert j X out ih =>
    rw [insert_union] at *
    rw [disjoint_insert_left] at apart
    rw [insert_subset_iff] at sub
    rw [card_insert_of_notMem out] at hm
    have eq : away (insert j (X ∪ J) ×ˢ univ) j = (X ∪ J) ×ˢ univ := by rw [away_product, erase_insert (by simp [out, apart.1])]
    have letters := letters_of_mem (mem_insert_self j (X ∪ J))
    exact S.excess_vertex (h.off P) letters (h.ne sub.1) eq (ih (eq ▸ h.mono away_subset) sub.2 apart.2 hJ (by omega))
      fun b => ih (eq ▸ h.link (letters b)) sub.2 apart.2 (hJ.add apart.1 _) (by omega)

end FontaineMazurTheory.Zeros.Koszul.Setting
