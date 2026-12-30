import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.ProductValues.SectionProducts
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.SectionGluing

namespace SteinbergRankThree.Separation.ProductValueBounds
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Real Finset

variable {K : Lin} [Tensor K] {Q I : Type}

theorem exists_complement {A Y J Z : K.Sub Unit} {η : ℝ} (a : Indep A J) (y : Indep Y J) (l : Z ≤ A ⊓ J) (d : Z ⊓ Y = ⊥)
    (r : rk Z = (1 - rk Y) * rk J) (e : rk A + rk Y ≤ 1 + η) (p : 0 ≤ η) : ∃ C, (C = ⊥ ∨ C = Y ⊓ A) ∧ rk C ≤ η ∧ A ⊓ J ≤ Z ⊔ C ⊓ J := by
  obtain z | z := (rk_nonneg J).eq_or_lt'
  · exact ⟨⊥, .inl rfl, by simpa, by simp [rk_eq_zero.1 z]⟩
  have le : Z ⊔ Y ⊓ A ⊓ J ≤ A ⊓ J := sup_le l (by gcongr; exact inf_le_right)
  have s := rk_sup_add_inf Z (Y ⊓ A ⊓ J)
  rw [show Z ⊓ (Y ⊓ A ⊓ J) = ⊥ by simp [← inf_assoc, d], rk_bot, (y.inf_left a).rk_inf, r] at s
  have m := rk_mono le
  have := rk_sup_add_inf Y A
  have : rk (Y ⊔ A) ≤ 1 := by simpa using rk_mono (le_top (a := Y ⊔ A))
  rw [a.rk_inf] at m
  exact ⟨_, .inr rfl, by nlinarith, (eq_of_le_of_rk_le le (by rw [a.rk_inf]; nlinarith)).ge⟩

variable [Complete K] [IsRich K]

theorem mul_rk_sup_le [Fintype Q] {P J : Q → K.Sub Unit} {N : K.Sub Unit} {S : Set Site} {μ : ℝ} (p : 0 ≤ μ) (c : S.Countable) (oP : ∀ q, On S (P q))
    (oJ : ∀ q, On Sᶜ (J q)) (oN : On Sᶜ N) (r : ∀ q, μ ≤ exc (J q) N) (Z) : μ * rk (univ.sup P) ≤ exc Z N + ∑ q, exc (P q ⊓ J q) Z := by
  obtain e | ⟨⟨q⟩⟩ := isEmpty_or_nonempty Q
  · simp
  have top (X : K.Sub Unit) : rk X ≤ 1 := by simpa using rk_mono (le_top (a := X))
  obtain ⟨C, -, l, -, rC, gen⟩ := rich_top.exists_general_between (Y := J) (t := 1 - μ) (fun _ => auxiliaryOperator_top) trivial trivial (le_top (a := N))
    (by have := r q; have := top (J q ⊔ N); unfold exc at *; linarith) (by simpa)
  have onto (q) : J q ⊔ C = ⊤ := (gen q).elim (fun h => eq_of_le_of_rk_le le_top (by
    linarith [top ⊤, r q, excess_eq_rank_sub_rank_inf₂ (J q) N, rk_mono (le_inf inf_le_left h), rk_sup_add_inf (J q) C])) top_unique
  obtain ⟨g, f, o⟩ := exists_perm_off_family (X := fun q : Option Q => q.elim N J) c (Option.rec oN oJ) fun _ : Unit => C
  replace o := o ()
  replace l : N ≤ perm g C := (f none).ge.trans ((perm g).mono l)
  have le (q) : P q ≤ P q ⊓ J q ⊔ perm g C := by
    have e : J q ⊔ perm g C = ⊤ := by simpa [show perm g (J q) = J q from f q] using congr(perm g $(onto q))
    conv_lhs => rw [← inf_top_eq (P q), ← e, Indep.inf_sup (On.indep_compl (oP q) (oJ q)) (On.indep_compl (oP q) o)]
    exact sup_le_sup_left inf_le_right _
  calc _ = exc (univ.sup P) (perm g C) := by
        rw [excess_eq_rank_sub_rank_inf₂, (On.indep_compl (Class.finsetSup _ fun q _ => oP q) o).rk_inf, Emb.rk_eq, rC]; ring
    _ ≤ exc ((univ.sup fun q => P q ⊓ J q) ⊔ perm g C) (perm g C) :=
        excess_mono₃ (Finset.sup_le fun q m => (le q).trans (sup_le_sup_right (le_sup (f := fun q => P q ⊓ J q) m) _)) le_rfl
    _ ≤ _ := by
        grw [excess_sup_le₂, excess_self₃, add_zero, ← l, excess_triangle₄ _ Z, add_comm, ← exc_finsetSup_le_sum, Finset.sup_const ⟨q, mem_univ q⟩]

variable [Datum] {𝒥 : Jets K} {V : Set Addr} {w θ η α : ℝ}

theorem splits {A : Addr → K.Sub Unit} {S : Set Site} (h : 𝒥.IsFunction w θ V η A) (cut : 𝒥.HasCutoffs) (hw : 0 < w) (hθ : 0 < θ) (hη : 0 ≤ η)
    (hα : 0 ≤ α) (cS : S.Countable) (oA : ∀ u, On S (A u)) (d : Disjoint S 𝒥.sites) [Fintype I] {c : I → Set Addr} {z : I → Addr} {f : Q → I} {u : Q → Addr}
    (dis : Pairwise fun p q => Disjoint (c p) (c q)) (centre : ∀ p, c p ⊆ about V (z p)) (near : ∀ q, c (f q) ⊆ about V (u q))
    (le : ∀ u, rk (A u) ≤ α) (r : ∀ q, rk (A (u q)) ≤ rk (A (z (f q))) + η) :
    Splits 𝒥 (fun q => 𝒥.sub (c (f q)) θ) (fun q => A (u q)) S (2 * w) α (2 * η) := fun T cT => by
  obtain ⟨F, M, X, cF, dF, oM, oX, rX, sec, tr⟩ :=
    h.exists_glue (α := min α 1) cut hw hθ ⟨le_min hα zero_le_one, min_le_right ..⟩ cS oA d cT dis centre
  refine ⟨F, M, X, cF, dF, oM, oX, rX.trans_le (min_le_left ..), sec.poly, fun q => ?_⟩
  obtain ⟨X', l, Y, oX', oY, lo, sum, inj⟩ := tr (f q)
  have := oA (u q); have := 𝒥.on_sub (c (f q)) θ
  obtain ⟨C, e, rC, span⟩ := exists_complement (A := A (u q)) (Y := Y) (J := 𝒥.sub (c (f q)) θ) (Z := M.image (X' ⊓ 𝒥.sub (c (f q)) θ)) (η := 2 * η)
    (by sites) (by sites)
    (Lin.Map.image_le_iff.2 fun x m => by simpa [𝒥.sub_zero] using sec.takes (u q) _ (near q) θ x trivial m.2)
    (le_bot_iff.1 fun _ ⟨m, y⟩ => by obtain ⟨x, n, rfl⟩ := Lin.Map.mem_image.1 m; simp [inj θ x n.1 n.2 y])
    (by
      have : X' ⊓ 𝒥.sub (c (f q)) θ ⊓ M.ker = ⊥ := le_bot_iff.1 fun x m =>
        Lin.Sub.mem_bot.2 (inj θ x m.1.1 m.1.2 (bot_le (a := Y) (Lin.Map.mem_preimage.1 m.2)))
      rw [Lin.Map.rk_image, excess_eq_rank_sub_rank_inf₂, this, Indep.rk_inf (by sites), ← sum]; simp)
    (by
      have : rk (A (u q)) ≤ 1 := by simpa using rk_mono (le_top (a := A (u q)))
      have := le (u q); have := r q
      have := (le_min (le_min (by linarith) (by linarith)) (by linarith) : rk (A (u q)) - 2 * η ≤ min (min α 1) (rk (A (z (f q))) - η))
      linarith)
    (by positivity)
  exact ⟨C, by obtain rfl | rfl := e <;> sites, rC, by grw [span, l]⟩

theorem exists_centres {c : Set Addr} (h : 0 ∈ c) (s : Finset Addr) : ∃ t : Finset Addr, (t : Set Addr).PairwiseDisjoint (about c) ∧
    ∀ u ∈ s, ∃ z ∈ t, ¬Disjoint (about c u) (about c z) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨∅, by simp⟩
  | insert u s _ k =>
    obtain ⟨t, d, k⟩ := k
    by_cases! e : ∃ z ∈ t, ¬Disjoint (about c u) (about c z)
    · exact ⟨t, d, forall_mem_insert .. |>.2 ⟨e, k⟩⟩
    refine ⟨insert u t, by rw [coe_insert]; exact d.insert fun z m _ => e z m, forall_mem_insert .. |>.2 ⟨?_, by grind⟩⟩
    exact ⟨u, by simp, Set.not_disjoint_iff.2 ⟨u, by simpa⟩⟩

end SteinbergRankThree.Separation.ProductValueBounds
