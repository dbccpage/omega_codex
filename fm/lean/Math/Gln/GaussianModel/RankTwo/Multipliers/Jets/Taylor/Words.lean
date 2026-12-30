import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.MaassForms.Variety.Hull.Product
import Gln.GaussianModel.MaassForms.Variety.SlowSequences
import Gln.GaussianModel.Foundations.Sites.Words
import Gln.GaussianModel.RankTwo.BaseChange.GroundField

namespace RankTwoForms.Binomial
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Finset

variable {Ω : Lin} [Tensor Ω] {T : ℕ → Set Site} {k : SubField Ω} {N A R B Z : Ω.Sub Unit} {Λ : ℝ}

theorem inf_sup_le {β : Type} [Inhabited β] {s : Finset β} {X : ℕ → β → Ω.Sub Unit} (d : Pairwise fun i j => Disjoint (T i) (T j)) (o : ∀ i b, On (T i) (X i b))
    {I : Finset ℕ} (z : ∀ i ∈ I, On (T i)ᶜ Z) (h : ∀ f : ℕ → β, (∀ i ∈ I, f i ∈ s) → Z ⊓ I.inf (fun i => X i (f i)) ≤ B) : Z ⊓ I.inf (fun i => s.sup (X i)) ≤ B := by
  induction I using Finset.induction generalizing Z with
  | empty => exact h default (by simp)
  | insert i I n ih =>
    simp only [forall_mem_insert, inf_insert] at z h ⊢
    have off : On (T i)ᶜ (Z ⊓ I.inf fun i => s.sup (X i)) :=
      Class.inf _ z.1 (Class.finsetInf _ fun j m => Class.finsetSup _ fun b _ => On.compl (o j b) (d (ne_of_mem_of_not_mem m n).symm))
    rw [← inf_assoc, inf_right_comm, show _ ⊓ s.sup (X i) = _ by simpa using inf_pow_finsetSup (s := s) fun b _ => (On.indep_compl (o i b) off).symm]
    refine Finset.sup_le fun b m => (inf_right_comm ..).le.trans <| ih (fun j m => Class.inf _ (z.2 j m) (On.compl (o i b) (d (ne_of_mem_of_not_mem m n)))) fun f l => ?_
    refine le_trans (le_of_eq ?_) (h (Function.update f i b) (by grind))
    rw [inf_assoc, Function.update_self]
    exact congrArg _ (congrArg _ (inf_congr rfl (by grind)))

theorem atLeast_sup_le {X Y : ℕ → Ω.Sub Unit} (d : Pairwise fun i j => Disjoint (T i) (T j)) (x : ∀ i, On (T i) (X i)) (y : ∀ i, On (T i) (Y i)) {q r s : ℕ}
    (l : r + s ≤ q + 1) (I : Finset ℕ) : atLeast I (fun i => X i ⊔ Y i) q ≤ atLeast I X r ⊔ atLeast I Y s := atLeast_le_iff.2 fun t m e => by
  refine le_trans (by simp) (inf_sup_le (s := univ) (X := fun i b => cond b (X i) (Y i)) (Z := ⊤) (I := t) d (by simp [x, y]) (by simp) fun f _ => inf_le_right.trans ?_)
  have := card_filter_add_card_filter_not (s := t) (f · = true)
  by_cases h : r ≤ #{i ∈ t | f i = true}
  · exact le_sup_of_le_left (le_trans (Finset.le_inf fun i m => inf_le_of_le (mem_filter.1 m).1 (by simp_all)) (inf_le_atLeast ((filter_subset ..).trans m) h))
  · exact le_sup_of_le_right (le_trans (Finset.le_inf fun i m => inf_le_of_le (mem_filter.1 m).1 (by simp_all))
      (inf_le_atLeast (t := {i ∈ t | ¬f i = true}) ((filter_subset ..).trans m) (by omega)))

theorem extend_copies {S T U V : Set Site} {g : ℕ → Perm Site} (c : Copies S T g) (t : T.Countable) (u : U.Countable) (v : V.Countable) :
    ∃ g' : ℕ → Perm Site, Copies ∅ (T ∪ U) g' ∧ (∀ i, ∀ s ∈ T, g' i s = g i s) ∧ ∀ i, Disjoint V (g' i '' (U \ T)) := by
  have u' : (U \ T).Countable := u.mono Set.sdiff_subset
  obtain ⟨p, d, new⟩ := exists_copies ℕ Set.countable_empty u' (v.union (Set.countable_iUnion fun i => t.image (g i))) (Set.empty_disjoint _)
  simp only [Set.disjoint_union_left, Set.disjoint_iUnion_left] at new
  choose f a b using fun i => Site.exists_glue₂ t u' (g i) (p i) Set.disjoint_sdiff_right ((new i).2 i)
  refine ⟨f, ⟨by simp, by simp, fun i j n => ?_⟩, a, fun i => Set.image_congr (b i) ▸ (new i).1⟩
  have e (i) : f i '' (T ∪ U) = g i '' T ∪ p i '' (U \ T) := by rw [← Set.union_sdiff_self, Set.image_union, Set.image_congr (a i), Set.image_congr (b i)]
  simp only [e, Set.disjoint_union_left, Set.disjoint_union_right]
  exact ⟨⟨c.pairwise n, ((new i).2 j).symm⟩, (new j).2 i, d.pairwise n⟩

theorem price_excess_sup_minimiser_le [Complete Ω] {S : Set Site} (r : k.Rich) (h : IsMinimiser k Λ N A R) (s : S.Countable) (n : On S N) (a : On S A) (b : k B) (o : On Sᶜ B)
    (z : k Z) (l : Z ≤ N) : exc Z (B ⊔ R) ≤ Λ * exc Z (B ⊔ A) := by
  obtain ⟨G, g, og, c⟩ := r.exists_isCompl_off (le_baseConstants_of_swaps r.swaps b) s o
  have split : N ≤ B ⊔ N ⊓ G := by
    have := (On.indep_compl n o).inf_sup (On.indep_compl n og)
    rw [c.sup_eq_top] at this; order
  have e : B ⊔ N ⊓ G ⊓ (Z ⊔ B) = Z ⊔ B := by rw [← sup_inf_assoc_of_le _ le_sup_right]; order
  have ker := kernel_inf_sup n a og o
  rw [inf_comm G, c.inf_eq_bot] at ker
  have m : k (N ⊓ G ⊓ (Z ⊔ B)) := k.inf (k.inf h.source g) (Class.sup _ z b)
  have le : N ⊓ G ⊓ (Z ⊔ B) ≤ N ⊓ G := inf_le_left
  generalize N ⊓ G ⊓ (Z ⊔ B) = X at e m le
  have same (Y) : exc Z (B ⊔ Y) = exc X (B ⊔ Y) := by
    have := congrArg (exc · (B ⊔ Y)) ((sup_comm ..).trans e)
    simpa [Hulls.excess_sup_eq_add₅] using this.symm
  rw [same, same]
  refine (excess_mono₃ le_rfl le_sup_right).trans ((h.exc_le_mul_exc_sup m (by order)).trans (mul_le_mul_of_nonneg_left ?_ h.nonneg))
  rw [← Hulls.excess_self_inf₃ X (B ⊔ A)]
  exact excess_mono₃ le_rfl (le_trans (inf_le_inf le (sup_comm ..).le) (by rw [ker]; order))

theorem const_mem (K : Ground) {ι : Type} [Finite ι] (X : K.k.Sub ι) : K.S.V.const (Fun.const _ X) := K.S.const_eq ▸ SitedFieldEmbedding.range_self ..

theorem field_map {K L : Ground} (f : K.Hom L) {A : (Fun K.k).Sub Unit} (a : K.S.V.field A) : L.S.V.field (Fun.map f.emb A) := by
  obtain ⟨⟨_, _, h, _⟩, rfl⟩ := f.change; exact h a

theorem isMinimiser_map {K L : Ground} (f : K.Hom L) {N A R : (Fun K.k).Sub Unit} (h : IsMinimiser K.S.V.const Λ N A R) (a : K.S.V.field A) :
    IsMinimiser L.S.V.const Λ (Fun.map f.emb N) (Fun.map f.emb A) (Fun.map f.emb R) := by
  obtain ⟨⟨_, c, _, _, e, _⟩, rfl⟩ := f.change
  exact ⟨h.nonneg, c h.source, c h.mem, by simpa using h.le, (e h.source a h.nonneg).trans (by simpa using h.eq)⟩

end RankTwoForms.Binomial
