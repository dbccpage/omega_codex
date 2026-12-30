import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.Weights

namespace SteinbergRankThree.Descent

open GaussianFoundations GaussianFoundations.Galois Maass Filter Matrices

variable {I J : Type} {K F : I → Lin} [∀ i, Tensor (K i)] [∀ i, Complete (K i)] [∀ i, IsRich (K i)] [∀ i, Tensor (F i)] [∀ i, Complete (F i)]
  [∀ i, IsRich (F i)] {S P : Set Site}

theorem exists_flatCopy (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] (e : ∀ i, SitedFieldEmbedding (K i) (F i)) (A : J → ∀ i, (F i).Sub Unit)
    [∀ j, HasLim (A j)] (s : S.Countable) (inf : S.Infinite) (p : P.Countable) (inf' : P.Infinite) (d : Disjoint S P)
    {R : J → Set Site} (sub : ∀ j, R j ⊆ P) (o : ∀ j i, On (S ∪ R j) (A j i))
    (h : ∀ t : Finset J, ∀ ε > 0, ∀ᶠ i in 𝒰, ∃ d : Spread (e i).range S P ε, d.Dense (e i).range ⊤ ∧ ∀ j ∈ t, d.Dense (e i).range (A j i))
    (j₀ : J) : ∃ c : FlatCopy (SitedFieldEmbedding.uprod 𝒰 e) S P (fun j => ulim 𝒰 (A j)) j₀, ∀ j, On (S ∪ R j) (c.copy j) := by
  classical
  choose c X own r rises bound using fun t : Finset J × ℕ => exists_near_copy 𝒰 e (fun j : ↥(insert j₀ t.1) => A j) s inf p inf' d (sub ·) (o ·)
    (fun ε pos => (h (insert j₀ t.1) ε pos).mono fun _ ⟨d, _, k⟩ => ⟨d, fun j => k j j.2⟩) ⟨j₀, by simp⟩ (Nat.one_div_pos_of_nat (n := t.2))
  obtain ⟨𝒱, v⟩ := Ultrafilter.exists_le (atTop ×ˢ atTop : Filter (Finset J × ℕ))
  choose f hf using fun (j) (t : Finset J × ℕ) => show ∃ k : ↥(insert j₀ t.1), j ∈ insert j₀ t.1 → k.1 = j by
    by_cases m : j ∈ insert j₀ t.1
    exacts [⟨⟨j, m⟩, fun _ => rfl⟩, ⟨⟨j₀, by simp⟩, (absurd · m)⟩]
  have mem (j) : ∀ᶠ t in 𝒱, (f j t).1 = j := (tendsto_fst.mono_left v).eventually_ge_atTop {j} |>.mono fun t l => hf j t (by simp_all)
  have x (t j) := On.mono (own t j) (Set.union_subset_union_right S (sub j))
  have (j : J) := HasLim.of_on (s.union p) fun t => x t (f j t)
  refine ⟨⟨.uprod 𝒱 c, fun j => ulim 𝒱 fun t => X t (f j t), fun j => on_ultralimit (.of_forall fun t => x t _),
    fun j => rk_ultralimit_eq (tendsto_const_nhds.congr' ((mem j).mono fun t m => by simp only [r, m])), fun a => ?_, fun g j Z k z => ?_⟩,
    fun j => on_ultralimit ((mem j).mono fun t m => by simpa only [m] using own t (f j t))⟩
  · refine (le_of_tendsto_of_tendsto' (tendsto_surplus 𝒱 _ P a)
      ((tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_snd.mono_left v)).const_add _) fun t => ?_).trans_eq (add_zero _)
    rw [show f j₀ t = ⟨j₀, by simp⟩ from Subtype.ext (hf _ _ (by simp))]; exact bound t a
  · refine ge_of_tendsto (FlatAmalgam.tendsto_test 𝒱 c _ (fun (p : _ × _) t => X t (f (j p.2) t)) Z) ?_
    filter_upwards [eventually_all.2 fun i => mem (j i)] with t m
    simpa only [m] using rises t g (fun i => f (j i) t) k z

theorem nonempty_flatCopy (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] (e : ∀ i, SitedFieldEmbedding (K i) (F i)) (A : J → ∀ i, (F i).Sub Unit)
    [∀ j, HasLim (A j)] (s : S.Countable) (inf : S.Infinite) (p : P.Countable) (inf' : P.Infinite) (d : Disjoint S P) (o : ∀ j i, On (S ∪ P) (A j i))
    (h : ∀ t : Finset J, ∀ ε > 0, ∀ᶠ i in 𝒰, ∃ d : Spread (e i).range S P ε, d.Dense (e i).range ⊤ ∧ ∀ j ∈ t, d.Dense (e i).range (A j i))
    (j₀ : J) : Nonempty (FlatCopy (SitedFieldEmbedding.uprod 𝒰 e) S P (fun j => ulim 𝒰 (A j)) j₀) :=
  (exists_flatCopy 𝒰 e A s inf p inf' d (fun _ => subset_rfl) o h j₀).nonempty

end SteinbergRankThree.Descent
