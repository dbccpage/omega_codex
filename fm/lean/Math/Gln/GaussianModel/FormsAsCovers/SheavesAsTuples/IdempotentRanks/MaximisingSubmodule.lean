import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.IdempotentRanks.CompactPairing
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.ShadowSubspace
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.FlatSubspaces.Defs
import Gln.GaussianModel.MaassForms.RichFields.SupermodularMaximisers
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

namespace FormsAsCovers.Tuples.Pairs
open GaussianFoundations Lin.Sub
open GaussianFoundations.Galois (SitedFieldEmbedding SubField)

variable {k L L' : Lin} [Tensor k] [Tensor L] [Tensor L'] {S T W : Set Site} {c : ℝ}

theorem exists_fresh (c : T.Countable) : ∃ W : Set Site, W.Countable ∧ W.Infinite ∧ Disjoint T W :=
  let ⟨u, i, n⟩ := Site.exists_new ℕ c
  ⟨_, Set.countable_range u, Set.infinite_range_of_injective i, Set.disjoint_right.2 (Set.forall_mem_range.2 n)⟩

structure Meets (i : SitedFieldEmbedding k L) (j : SitedFieldEmbedding k L') (W : Set Site) (c : ℝ) (X : L.Sub Unit) (Y : L'.Sub Unit) : Prop where
  nonneg : 0 ≤ c
  rk_eq : rk Y = c * rk X
  le (C) : On Wᶜ C → c * rk (X ⊓ i C) ≤ rk (Y ⊓ j C)

section
variable {i : SitedFieldEmbedding k L} {j : SitedFieldEmbedding k L'} {X : L.Sub Unit} {Y : L'.Sub Unit} {I K Z C : k.Sub Unit}

theorem Meets.split (h : Meets i j W c X Y) (oI : On Wᶜ I) (oK : On Wᶜ K) (x : Split (i I) (i K) X) : Split (j I) (j K) Y := by
  unfold Split at *; linarith [h.le I oI, h.le K oK, h.rk_eq, mul_le_mul_of_nonneg_left x h.nonneg]

theorem Meets.pair (h : Meets i j W c X Y) (d : I ⊓ K = ⊥) (x : Split (i I) (i K) X) (z : Split I K C) (oC : On T C) (oI : On Wᶜ I) (oK : On Wᶜ K)
    (w : On Wᶜ C) (oX : On Tᶜ X) (oY : On Tᶜ Y) : rk (Y ⊓ j C ⊓ j I) = c * rk (X ⊓ i C ⊓ i I) := by
  have a := h.le _ (Class.inf _ w oI)
  have b := h.le _ (Class.inf _ w oK)
  have d' : i I ⊓ i K = ⊥ := by rw [← i.map_inf, d, i.map_bot]
  have e := congrArg (c * ·) ((x.inf d' (z.map i.toEmb)).eq d')
  have l := parts_le (I := j I) (K := j K) (by rw [← j.map_inf, d, j.map_bot]) (Y ⊓ j C)
  simp only [(On.indep_compl (i.on oC) oX).symm.rk_inf, (On.indep_compl (j.on oC) oY).symm.rk_inf, Emb.rk_eq, h.rk_eq, Hom.map_inf, ← inf_assoc] at a b e l
  linarith

theorem _root_.FormsAsCovers.Tuples.Dominates.meets (h : Dominates i W X Z) : Meets i (.id k) W 1 X Z :=
  ⟨zero_le_one, by simp [h.rk_eq], fun _ o => by simpa using h.le o⟩

theorem _root_.FormsAsCovers.Tuples.Dominates.pair_eq (h : Dominates i W X Z) (d : I ⊓ K = ⊥) (x : Split (i I) (i K) X) (z : Split I K C) (oC : On T C)
    (oI : On Wᶜ I) (oK : On Wᶜ K) (w : On Wᶜ C) (oX : On Tᶜ X) (oZ : On Tᶜ Z) : rk (Z ⊓ C ⊓ I) = rk (X ⊓ i C ⊓ i I) := by
  simpa using h.meets.pair d x z oC oI oK w oX oZ

end

variable {I K X Z : L.Sub Unit}

def gain (I X Z Y : L.Sub Unit) : ℝ := rk (X ⊓ Y ⊓ I) - rk (Z ⊓ Y ⊓ I)

theorem gain_map (σ : SitedFieldEmbedding L L') (Y) : gain (σ I) (σ X) (σ Z) (σ Y) = gain I X Z Y := by simp only [gain, ← σ.map_inf, σ.rk_eq]

theorem map_mem_submoduleSet (σ : SitedFieldEmbedding L L') (x : X ∈ subs I K S) : σ X ∈ subs (σ I) (σ K) S := ⟨σ.on x.1, x.2.map σ.toEmb⟩

theorem valuation_gain (d : I ⊓ K = ⊥) (x : X ∈ subs I K S) (z : Z ∈ subs I K S) : IsValuation (subs I K Sᶜ) (gain I X Z) := fun A a B b => by
  unfold gain; linarith [valuation_right d x A a B b, valuation_right d z A a B b]

variable [Complete L] [Complete L']

theorem exists_gain_eq (p : (⊤ : SubField L).HasPackings) (c : S.Countable) (d : I ⊓ K = ⊥) (x : X ∈ subs I K S) (z : Z ∈ subs I K S) (σ : SitedFieldEmbedding L L')
    {Y} (y : Y ∈ subs (σ I) (σ K) Sᶜ) : ∃ B ∈ subs I K Sᶜ, rk B = rk Y ∧ gain I X Z B = gain (σ I) (σ X) (σ Z) Y := by
  obtain ⟨T, l, cT, o⟩ := On.exists_countable y.1
  have l : Disjoint S T := Set.subset_compl_iff_disjoint_left.1 l
  obtain ⟨U, cU, oI, oK⟩ := Site.exists_large ((eventually_on I).and (eventually_on K))
  obtain ⟨W, -, inf, w⟩ := exists_fresh ((c.union cT).union cU)
  obtain ⟨B, oB, h⟩ := exists_dominates p σ o cT inf (by sites)
  have e {X} (x : X ∈ subs I K S) : rk (X ⊓ B ⊓ I) = rk (σ X ⊓ Y ⊓ σ I) := by
    have := x.1
    rw [inf_comm X, inf_comm (σ X)]; apply h.pair_eq d y.2 x.2 x.1 <;> sites
  exact ⟨B, ⟨by sites, h.meets.split (by sites) (by sites) y.2⟩, h.rk_eq, by simp only [gain, e x, e z]⟩

theorem exists_best (p : (⊤ : SubField L).HasPackings) (j : SitedFieldEmbedding k L) {I K Z : k.Sub Unit} (c : S.Countable) (d : I ⊓ K = ⊥) (top : Split I K ⊤)
    (x : X ∈ subs (j I) (j K) S) (z : Z ∈ subs I K S) : ∃ Y, Maass.IsMaximiser (· ∈ subs (j I) (j K) Sᶜ) (gain (j I) X (j Z)) Y ∧ HasPrecompactConjugates j Y := by
  replace d : j I ⊓ j K = ⊥ := by rw [← j.map_inf, d, j.map_bot]
  replace z := map_mem_submoduleSet j z
  have h : Maass.Supermodular (· ∈ subs (j I) (j K) Sᶜ) (gain (j I) X (j Z)) :=
    ⟨⟨_, bot_mem_submoduleSet⟩, fun a b => (isSublattice_submoduleSet d).supClosed a b, fun a b => (isSublattice_submoduleSet d).infClosed a b,
      fun a b => (valuation_gain d x z _ a _ b).ge,
      fun _ => isClosed_submoduleSet.inter (isClosed_le (g := gain (j I) X (j Z)) continuous_const (by unfold gain; fun_prop)),
      1, fun _ _ => (sub_le_self _ (rk_nonneg _)).trans (rk_le_one _)⟩
  refine ⟨_, h.least, fun ε pos => ?_⟩
  obtain ⟨δ, δ0, near⟩ := h.stable (half_pos pos)
  have best := h.least
  generalize Maass.leastMax (· ∈ subs (j I) (j K) Sᶜ) (gain (j I) X (j Z)) = Y at best near ⊢
  obtain ⟨N, H⟩ := exists_agree δ0
  refine ⟨N + 1, fun Ω _ _ i σ e => ?_⟩
  have e (a) (C : k.Sub Unit) : σ a (j C) = i C := by rw [← e a]; rfl
  have d' (a) : σ a (j I) ⊓ σ a (j K) = ⊥ := by rw [← Hom.map_inf, d, Lax.map_bot]
  have m {X S} (x : X ∈ subs (j I) (j K) S) (a b) : σ b X ∈ subs (σ a (j I)) (σ a (j K)) S := by simpa only [e] using map_mem_submoduleSet (σ b) x
  obtain ⟨a, b, ne, l⟩ := H (σ · X) (σ · Y) N.lt_succ_self (d' 0) (by simpa [e] using top.map i.toEmb) (m x 0) (m best.mem 0)
  refine ⟨a, b, ne, ?_⟩
  obtain ⟨A, mA, rA, gA⟩ := exists_gain_eq p c d x z (σ a) ((isSublattice_submoduleSet (d' a)).infClosed (m best.mem a a) (m best.mem a b))
  obtain ⟨B, mB, -, gB⟩ := exists_gain_eq p c d x z (σ a) ((isSublattice_submoduleSet (d' a)).supClosed (m best.mem a a) (m best.mem a b))
  have v := valuation_gain (d' a) (m x a a) (m z a a) _ (m best.mem a a) _ (m best.mem a b)
  have u : gain (j I) X (j Z) Y ≤ gain (σ a (j I)) (σ a X) (σ a (j Z)) (σ b Y) + δ := by
    rw [← gain_map (σ b)]; simp only [gain, e] at l ⊢; linarith
  rw [gain_map] at v
  have := near A mA (by linarith [best.le mB])
  rw [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, Emb.rk_eq, Emb.rk_eq]; linarith [rk_le_rk_add_excess Y A]

end FormsAsCovers.Tuples.Pairs
