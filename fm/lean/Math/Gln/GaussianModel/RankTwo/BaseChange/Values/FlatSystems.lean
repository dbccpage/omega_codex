import Gln.GaussianModel.RankTwo.BaseChange.Values.Defs
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Embedding
import Gln.GaussianModel.RankTwo.Foundations.Weights.RieszExtension
import Gln.GaussianModel.MaassForms.Subsystems.Compactness.RankOneRescaling
import Gln.GaussianModel.MaassForms.Classes.HallLemma

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {k k' : Lin} [Tensor k] [Tensor k'] {ι κ : Type} [Finite ι] [Finite κ] {R : Set Site} {ε δ δ' Λ : ℝ}

namespace Values
variable {A : k.Sub Unit} {C C' X Y : k.Sub ι}

theorem excess_pow_le_excess_pow_sup (i : Indep Y A) (C : k.Sub ι) : exc C (A.pow ι) ≤ exc C (A.pow ι ⊔ Y) + (1 - rk A) * rk Y := by
  have := excess_triangle₄ C (A.pow ι ⊔ Y) (A.pow ι)
  have := excess_sup_le₂ (A.pow ι) Y (A.pow ι)
  rw [excess_self₃, exc_pow_eq_rk_mul_one_sub i] at this
  linarith

theorem excess_inf_le_add_of_indep (i : Indep X A) (j : Indep Y A) (C C' : k.Sub ι) :
    exc (C ⊓ C') (A.pow ι ⊔ X ⊓ Y) ≤ exc C (A.pow ι ⊔ X) + exc C' (A.pow ι ⊔ Y) := by
  simpa only [sup_comm (A.pow ι), inf_sup_pow i j] using excess_inf_inf ..

theorem pow_inf_sup {N : k.Sub Unit} (i : Indep Y N) (j : Indep Y A) : (N.pow ι ⊔ Y) ⊓ (A.pow ι ⊔ Y) = (N ⊓ A).pow ι ⊔ Y := by
  refine (eq_of_le_of_rk_le (by rw [pow_inf]; exact le_inf (sup_le_sup_right inf_le_left _) (sup_le_sup_right inf_le_right _)) ?_).symm
  have := rk_sup_add_inf (Y ⊔ N.pow ι) (Y ⊔ A.pow ι)
  rw [← sup_sup_distrib_left, ← pow_sup, rk_sup_pow i, rk_sup_pow j, rk_sup_pow (i.sup_right j)] at this
  simp only [sup_comm _ Y, rk_sup_pow (i.inf_right j)]
  exact le_of_eq (by linear_combination this - (Nat.card ι - rk Y) * rk_sup_add_inf N A)

theorem rankModulo_sup_le_add (A X Y C C' : k.Sub ι) : exc (C ⊔ C') (A ⊔ (X ⊔ Y)) ≤ exc C (A ⊔ X) + exc C' (A ⊔ Y) := by
  rw [sup_sup_distrib_left A]; exact excess_sup_sup ..

end Values

namespace Fun

abbrev mean : Weight ℕ := ultrafilterLimitMean (hyperfilter ℕ)

theorem share_eq (a : ℕ → k.Sub ι) (J) : mean.share a J = exc (const k J) (ulim _ a) :=
  ultrafilterLimitMean_eq (by simpa using tendsto_exc_ultralimit (hyperfilter ℕ) (fun _ => J) a)

@[simp] theorem map_const (σ : SitedFieldEmbedding k k') (X : k.Sub ι) : map σ (const k X) = const k' (σ X) := by simp

theorem Flat.mono {A : (Fun k).Sub Unit} (h : Flat ε A) (l : ε ≤ δ) : Flat δ A :=
  ⟨h.pos, fun K => le_trans (by have := h.pos; gcongr) (h.le K)⟩

theorem Flat.nonneg {A : (Fun k).Sub Unit} (h : Flat ε A) : 0 ≤ ε := by have := h.le ⊥; simp [excess_eq_rank_sub_rank_inf₂] at this; nlinarith [h.pos]

protected theorem Flat.perm {A : (Fun k).Sub Unit} (h : Flat ε A) (g) : Flat ε (perm g A) :=
  ⟨by simpa using h.pos, fun K => by simpa [← Emb.excess_hom_eq (perm g⁻¹) (const k K)] using h.le (perm g⁻¹ K)⟩

variable [Complete k] [Complete k']

theorem rawHull_eq (Λ : ℝ) (N : k.Sub ι) (a : ℕ → k.Sub ι) : rawHull (const k).range Λ (const k N) (ulim _ a) = mean.hull Λ N a :=
  (Function.Surjective.iInf_congr (fun K : k.Sub ι => (⟨const k K, SitedFieldEmbedding.range_self _ K⟩ : {K : (Fun k).Sub ι // (const k).range K}))
    (fun ⟨_, K, _, e⟩ => ⟨K, Subtype.ext e⟩) fun K => by simp [share_eq]).symm

theorem rawHull_map (f : SitedFieldEmbedding k k') (N : k.Sub ι) (A : (Fun k).Sub ι) (l : 0 ≤ Λ) :
    rawHull (const k').range Λ (const k' (f N)) (map f A) = rawHull (const k).range Λ (const k N) A := by
  obtain ⟨a, _, rfl⟩ := exists_ultralimit_eq A
  rw [SitedFieldEmbedding.uprod_ultralimit, rawHull_eq, rawHull_eq, Weight.hull_emb]

variable {A : (Fun k).Sub Unit}

theorem flat_iff (p : rk A < 1) : Flat ε A ↔ 1 - ε ≤ rawHull (const k).range (1 - rk A)⁻¹ ⊤ A := by
  have q := sub_pos.2 p
  have (K : k.Sub Unit) : (1 - rk A) * (rk K - ε) ≤ exc (const k K) A ↔ 1 - ε ≤ exc ⊤ (const k K) + (1 - rk A)⁻¹ * exc (const k K) A := by
    rw [← le_inv_mul_iff₀ q, excess_of_ge₂ le_top]; simp; constructor <;> intro <;> linarith
  exact ⟨fun h => le_rawHull fun _ ⟨K, _, e⟩ => e ▸ (this K).1 (h.le K),
    fun h => ⟨p, fun K => (this K).2 (h.trans (rawHull_le (by positivity) (SitedFieldEmbedding.range_self _ K)))⟩⟩

theorem Flat.map (h : Flat ε A) (f : SitedFieldEmbedding k k') : Flat ε (map f A) := by
  have := rawHull_map f ⊤ A (inv_nonneg.2 (sub_pos.2 h.pos).le)
  simp only [Lax.map_top] at this
  rw [flat_iff (by simpa using h.pos), Emb.rk_eq, this, ← flat_iff h.pos]; exact h

theorem Flat.le_pow (h : Flat ε A) (K : k.Sub ι) : (1 - rk A) * (rk K - Nat.card ι * ε) ≤ exc (const k K) (A.pow ι) := by
  have := Falls.copies (E := Unit) (P := (const k).range.toClass) (N := ⊤) (A := fun _ => A) (c := 1 - rk A) (s := (1 - rk A) * ε)
    (by rintro _ ⟨K, -, rfl⟩ -; have := h.le K; simp; linarith) ι _ ((const k).range_self K) (by simp)
  simp at this; linarith

variable {C C' X : k.Sub ι} {Y Y' : (Fun k).Sub ι}

theorem Flat.rk_le (h : Flat ε A) (i : Indep Y A) (e : exc (const k C) (A.pow ι ⊔ Y) ≤ (1 - rk A) * δ) : rk C ≤ rk Y + δ + Nat.card ι * ε :=
  le_of_mul_le_mul_left (by linarith [h.le_pow C, Values.excess_pow_le_excess_pow_sup i (const k C)]) (sub_pos.2 h.pos)

namespace Presents

omit [Complete k] in
theorem mono (h : Presents δ A C Y) (l : δ ≤ δ') : Presents δ' A C Y :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_left l (sub_nonneg.2 (rk_le_one A))), by linarith [h.2]⟩

omit [Complete k] in
protected theorem const (A : (Fun k).Sub Unit) (C : k.Sub ι) : Presents 0 A C (const k C) := ⟨by simp [excess_eq_zero₂.2 le_sup_right], by simp⟩

omit [Complete k] [Complete k'] in
protected theorem emb (h : Presents δ A C Y) (σ : SitedFieldEmbedding k k') : Presents δ (map σ A) (σ C) (map σ Y) :=
  ⟨by rw [← map_const, ← Lax.map_pow, ← Hom.map_sup, Emb.excess_hom_eq, Emb.rk_eq]; exact h.1, by simpa using h.2⟩

omit [Complete k] in
protected theorem perm (h : Presents δ A C Y) (g) : Presents δ (perm g A) (perm g C) (perm g Y) :=
  ⟨by rw [SitedFieldEmbedding.map_perm, ← Lax.map_pow, ← Hom.map_sup, Emb.excess_hom_eq, Emb.rk_eq]; exact h.1, by simpa using h.2⟩

theorem near (h : Presents δ A C Y) (i : Indep Y A) (j : Indep Y' A) : Presents (δ + dist Y Y') A C Y' := by
  refine ⟨?_, by linarith [h.2, abs_le.1 (abs_rk_sub_le Y Y')]⟩
  have := excess_sup_pow₂ i j
  simp only [sup_comm _ (A.pow ι)] at this
  nlinarith [excess_triangle₄ (const k C) (A.pow ι ⊔ Y) (A.pow ι ⊔ Y'), h.1, excess_le_dist₂ Y Y', rk_le_one A]

protected theorem inf (h : Presents δ A C Y) (h' : Presents δ' A C' Y') (a : Flat ε A) (i : Indep Y A) (j : Indep Y' A) :
    exc (const k (C ⊓ C')) (A.pow ι ⊔ Y ⊓ Y') ≤ (1 - rk A) * (δ + δ') ∧ rk (Y ⊓ Y') ≤ rk (C ⊓ C') + 2 * (δ + δ') + Nat.card ι * ε := by
  refine ⟨by rw [Hom.map_inf]; linarith [Values.excess_inf_le_add_of_indep i j (const k C) (const k C'), h.1, h'.1], ?_⟩
  have := a.rk_le (C := C ⊔ C') (δ := δ + δ') (i.sup_left j) (by
    rw [Hom.map_sup]; linarith [Values.rankModulo_sup_le_add (A.pow ι) Y Y' (const k C) (const k C'), h.1, h'.1])
  linarith [rk_sup_add_inf C C', rk_sup_add_inf Y Y', h.2, h'.2]

theorem abs_rk_inf (h : Presents ε A C Y) (a : Flat ε A) (oA : On Rᶜ A) (oY : On R Y) (oX : On R X) :
    |rk (X ⊓ C) - rk (const k X ⊓ Y)| ≤ (Nat.card ι + 2) * ε := by
  have i := On.indep_compl ((const k).on oX) oA
  have j := On.indep_compl oY oA
  obtain ⟨p, q⟩ := (Presents.const A X).inf h a i j
  exact abs_le.2 ⟨by linarith, by linarith [a.rk_le (i.inf_left j) p, a.nonneg]⟩

theorem excess_map_le_of_presents (h : Presents δ A C Y) (f : Mat ι κ) : exc (const k (C.map f)) (A.pow κ ⊔ Y.map f) ≤ (1 - rk A) * δ := by
  refine le_trans (le_trans ?_ (excess_map_le₃ f _ _)) h.1
  rw [Hom.map_map, Lin.Sub.map_sup]
  exact excess_mono₃ le_rfl (sup_le_sup_right (by rintro _ ⟨x, m, rfl⟩; exact mem_pow.2 (Falls.app_mem f (mem_pow.1 m))) _)

theorem excess_const_comap_le (h : Presents δ A C Y) (i : Indep Y A) (f : Mat κ ι) : exc (const k (C.comap f)) (A.pow κ ⊔ Y.comap f) ≤ (1 - rk A) * δ := by
  refine le_trans (le_trans ?_ (excess_comap_le₄ f _ _)) h.1
  rw [Hom.map_comap, sup_comm _ Y, comap_sup_pow i, sup_comm]

theorem rk_map (h : Presents δ A C Y) (a : Flat ε A) (i : Indep Y A) (f : Mat ι κ) : rk (Y.map f) ≤ rk (C.map f) + 2 * δ + Nat.card ι * ε := by
  have e : const k (ker f) = ker f := by simp
  have j : Indep (const k (ker f)) A := by rw [e]; sites
  have := a.rk_le (i.inf_left j) (h.inf (.const A (ker f)) a i j).1
  rw [e] at this
  linarith [rk_exact f C, rk_exact f Y, h.2]

theorem rk_comap (h : Presents δ A C Y) (a : Flat ε A) (i : Indep Y A) (f : Mat κ ι) : rk (Y.comap f) ≤ rk (C.comap f) + 2 * δ + Nat.card ι * ε := by
  have e : const k (.map f ⊤) = .map f ⊤ := by simp
  have := (h.inf (.const A (.map f ⊤)) a i (by rw [e]; sites)).2
  have r := (const k).rk_eq (.map f ⊤)
  rw [e] at this r
  simp only [GaussianFoundations.rk_comap, excess_eq_rank_sub_rank_inf₂, inf_comm (Lin.Sub.map f ⊤)]
  linarith

end Presents
end Fun
end RankTwoForms
