import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Filtration.Limits
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Branches.Main
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.RandomBranchSample.Main
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.FrobeniusSubgroup.Main
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Separation.Main
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Marks.NegligibleChanges
import Gln.Reciprocity.FontaineMazur.Extension.BaseChange.Curve
import Gln.Reciprocity.FontaineMazur.Ground.Product.DisjointFactors

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {𝓠 : Filter ℕ} {K : Type} [Group K] [CompactGroup K]
  {V : Frobenius P K}

namespace Generator

theorem exists_trans_eq (f : ℕ ↪ ℕ) {f' c : ℕ ↪ ℕ} (ne : ∀ m n, f' m ≠ c n) : ∃ g : ℕ ↪ ℕ, f.trans g = f' :=
  (IndexRelabelling.exists_glue f.injective f'.injective c ne).imp fun _ h => Function.Embedding.ext h.1

theorem exists_sum [IsThick 𝓠] {A : ℕ → ℝ → G.Sub} (hA : ∀ n, Algebraic P atTop 𝓠 (A n)) :
    ∃ B : ℝ → G.Sub, Algebraic P atTop 𝓠 B ∧
      ∀ n, ∃ C : G.Sub, 0 < val C ∧ ∀ u, B u ⊓ G.tensor.right C = G.tensor.left (A n u) ⊓ G.tensor.right C := by
  set t : ℕ → ℝ := fun n => (1 / 2) ^ n
  have anti : StrictAnti t := pow_right_strictAnti₀ (by norm_num) (by norm_num)
  have clamp (n) : max 0 (min 1 (t n)) = t n := by
    rw [min_eq_right (pow_le_one₀ (by norm_num) (by norm_num)), max_eq_right (by positivity)]
  set υ := G.uniform
  set C : ℕ → G.Sub := fun n => υ.above (t (n + 1)) ⊓ υ.below (t n)
  have low {m n} (le : n ≤ m) : C m ≤ υ.below (t n) := inf_le_of_right_le (υ.mono (anti.antitone le))
  set T : ℕ → ℝ → G.Sub := fun n u => G.tensor.left (A n u) ⊓ G.tensor.right (C n)
  refine ⟨fun u => ⨆ n, T n u, .of_approx fun ε pos => ?_, fun n => ⟨C n, ?_, fun u => ?_⟩⟩
  · have finite (s : Finset ℕ) : Algebraic P atTop 𝓠 fun u => s.sup (T · u) := by
      induction s using Finset.cons_induction with
      | empty => exact .bot
      | cons i s _ ih => simpa only [Finset.sup_cons] using ((hA i).left.inf (.const_germ (G.tensor.right (C i)))).sup ih
    obtain ⟨N, (small : t N < ε)⟩ := exists_pow_lt_of_lt_one pos (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨_, finite (.range N), .of_forall fun u => ?_⟩
    have : ⨆ n, T n u ≤ (Finset.range N).sup (T · u) ⊔ G.tensor.right (υ.below (t N)) := iSup_le fun n => by
      rcases lt_or_ge n N with lt | le
      · exact le_sup_of_le_left (Finset.le_sup (f := (T · u)) (Finset.mem_range.2 lt))
      · exact le_sup_of_le_right (inf_le_of_right_le (G.tensor.right_mono (low le)))
    have := (val_mono this).trans (CompleteMetricLattice.val_sup_le ..)
    rw [G.tensor.val_right, G.dim_eq, υ.val_below, clamp] at this
    rw [dist_of_le (Finset.sup_le fun n _ => le_iSup (T · u) n)]
    linarith
  · have a := val_sup_add_val_inf (υ.above (t (n + 1))) (υ.below (t n))
    rw [υ.val_above, υ.val_below, clamp, clamp] at a
    have b := (CompleteMetricLattice.val_le_mass (υ.above (t (n + 1)) ⊔ υ.below (t n))).trans_eq G.dim_eq
    linarith [anti n.lt_add_one]
  · refine le_antisymm ?_ (le_inf (le_iSup (T · u) n) inf_le_right)
    have : ⨆ n, T n u ≤ G.tensor.left (A n u) ⊔ G.tensor.right (υ.below (t (n + 1)) ⊔ υ.above (t n)) := iSup_le fun m => by
      rcases eq_or_ne m n with rfl | ne
      · exact le_sup_of_le_left inf_le_left
      refine le_sup_of_le_right (inf_le_of_right_le (G.tensor.right_mono ?_))
      rcases ne.lt_or_gt with lt | lt
      · exact le_sup_of_le_right (inf_le_of_left_le (υ.anti (anti.antitone lt)))
      · exact le_sup_of_le_left (low lt)
    have zero : C n ⊓ (υ.below (t (n + 1)) ⊔ υ.above (t n)) = ⊥ := by
      rw [inf_assoc, inf_comm (υ.below _), sup_inf_assoc_of_le _ (υ.mono (anti n.lt_add_one).le), (υ.isCompl _).symm.inf_eq_bot,
        sup_bot_eq, (υ.isCompl _).symm.inf_eq_bot]
    refine (inf_le_inf_right _ this).trans_eq ?_
    rw [inf_comm, G.tensor.right_inf_sup, zero, BotHomClass.map_bot, sup_bot_eq]

theorem iSup_copy {C : G.Sub} (pos : 0 < val C) : ⨆ k : ℕ, (G.copy k).sub C = ⊤ := by
  refine CompleteMetricLattice.eq_top_of_mass_le (G.dim_eq.trans_le (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨N, small⟩ := exists_pow_lt_of_lt_one hε (sub_lt_self 1 pos)
  have := G.one_sub_val_sup_copy (Finset.range N) fun _ => C
  rw [Finset.prod_const, Finset.card_range] at this
  linarith [val_mono (Finset.sup_le (s := .range N) fun k _ => le_iSup (fun k : ℕ => (G.copy k).sub C) k)]

theorem exists_summand (h : V.Generates 𝓠) {y : K → ℝ → G.Sub} (hy : V.IsCoverFun y) {A B : ℝ → G.Sub} {C : G.Sub} {f : ℕ ↪ ℕ}
    (one : ∀ u, y 1 u = (G.rename f).sub (B u)) (pos : 0 < val C) (deg : C.DegGE 0)
    (eq : ∀ u, B u ⊓ G.tensor.right C = G.tensor.left (A u) ⊓ G.tensor.right C) :
    ∃ z : K → ℝ → G.Sub, V.IsCoverFun z ∧ ∀ u, z 1 u = G.tensor.left (A u) := by
  have each (k : ℕ) : ∃ z : K → ℝ → G.Sub, V.IsCoverFun z ∧ ∀ u, z 1 u = G.tensor.left (A u) ⊓ G.tensor.right ((G.copy k).sub C) := by
    have ne (m n) : IndexRelabelling.even m ≠ (IndexRelabelling.factor k).trans IndexRelabelling.odd n := by simp; omega
    obtain ⟨g, hg⟩ := exists_trans_eq f (f' := IndexRelabelling.join _ _ ne) (c := (IndexRelabelling.spare ℕ true).trans IndexRelabelling.odd) fun m n => by
      rw [IndexRelabelling.join_apply]
      split_ifs
      · simp; omega
      · simp
    refine ⟨_, (hy.inf h (((OnCover.const deg).map (G.rename IndexRelabelling.odd)).map (G.rename f))).map (G.rename g), fun u => ?_⟩
    rw [one, ← InfHomClass.map_inf, ← G.right_eq, eq, G.rename_rename_sub, hg]
    simp only [InfHomClass.map_inf, G.left_eq, G.right_eq, Ground.copy, G.rename_rename_sub, IndexRelabelling.even_trans_join, IndexRelabelling.odd_trans_join]
  choose z hz one using each
  refine ⟨_, Frobenius.isCoverFun_iSup h hz, fun u => ?_⟩
  simp only [one, ← G.tensor.left_inf_right_iSup, iSup_copy pos, TopHomClass.map_top, inf_top_eq]

end Generator

theorem exists_cover_of_algebraic [IsThick 𝓠] [G.SplitPlaces] (base : G.HasBaseCurve P) {ι : Type*} [Countable ι]
    (A : ι → {A : ℝ → G.Sub // Algebraic P atTop 𝓠 A}) :
    ∃ (Λ' : DepthSpace) (G' : Ground Λ') (Φ : Passage G G'), G'.HasBaseCurve (P.map Φ.depth) ∧
      ∃ (K : Type) (_ : Group K) (_ : CompactGroup K) (V : Frobenius (P.map Φ.depth) K), V.IsExactCover G' 𝓠 ∧
        ∀ i, ∃ y : K → ℝ → G'.Sub, V.IsCoverFun y ∧ ∀ u, y 1 u = G'.tensor.left (Φ.family (A i) u) := by
  have : Nonempty {A : ℝ → G.Sub // Algebraic P atTop 𝓠 A} := ⟨_, .bot⟩
  obtain ⟨S, all⟩ := countable_iff_exists_subset_range.1 (countable_range A)
  obtain ⟨B, hB, parts⟩ := Generator.exists_sum fun n => (S n).2
  obtain ⟨Λ', G', Φ, _, X, _, _, _, _, 𝔪, _, _, Y, 𝓜, normal, x, f, given⟩ := exists_isNormal base hB.left (hB.closable base)
  have base' : G'.HasBaseCurve (P.map Φ.depth) := (base.hasBaseCurve_of_isIteratedLimit Φ.limit.backports_of_isFar).extension Φ.extension
  obtain ⟨K, _, _, V, cover, y, hy, one⟩ := normal.exists_isCover base' x
  obtain ⟨V', near, exact⟩ := cover.exists_isExactCover base'
  refine ⟨Λ', G', Φ, base', K, _, _, V', exact, fun i => ?_⟩
  obtain ⟨n, hn⟩ := all (mem_range_self i)
  obtain ⟨C, pos, eq⟩ := parts n
  rw [hn] at eq
  have old : Φ.limit.SubLim (fun _ => C) (Φ.limit.old C) := Φ.limit.subLim_constLimit C
  refine Generator.exists_summand exact.1 (near.isCoverFun hy) (B := Φ.family B) (f := IndexRelabelling.even.trans f)
    (C := Φ.extension.sub (Φ.limit.old C)) (fun u => ?_) (by simpa) (Φ.extension.degGE_sub (Φ.limit.degGE_zero_copy C)) fun u => ?_
  · rw [one, given, Passage.family, (hB.left.subLim_far Φ.limit u).unique (Φ.limit.tensor.left (hB.subLim_far Φ.limit u)),
      Φ.extension.sub_left, G'.left_eq, G'.rename_rename_sub]
    rfl
  · have a := (hB.subLim_far Φ.limit u).inf (Φ.limit.tensor.right old)
    simp only [eq] at a
    simpa [Passage.family] using congrArg Φ.extension.sub
      (a.unique ((Φ.limit.tensor.left ((A i).2.subLim_far Φ.limit u)).inf (Φ.limit.tensor.right old)))

end FontaineMazurTheory.Monodromy
