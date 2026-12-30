import Gln.GaussianModel.FormsAsCovers.NearClass.Diagonal.Operators
import Gln.GaussianModel.FormsAsCovers.HallTheorem.RankRings
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.Basic
import Gln.GaussianModel.Foundations.CurveSquare.Jets
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Specialisation
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Lin.Sub Finset FormsAsCovers.Tuples
open Grand.Volume (Exact)
open Grand.Variety (emb)
open scoped Grand.Volume
variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {ι I : Type} [Finite ι] {X Y N : Ω.Sub ι} {P Q V D K K' z z' : Ω.Sub Unit} {S T U : Set Site} {m r η : ℝ} {a : Op Ω}

theorem rk_meet_pow (i : Indep X P) : rk (X ⊓ P.pow ι) = rk P * rk X := by linarith [rk_sup_pow i, rk_sup_add_inf X (P.pow ι), rk_pow (ι := ι) P]

theorem exc_inf_pow_of_indep (i : Indep X P) (j : Indep Y P) : exc (X ⊓ P.pow ι) Y = rk P * exc X Y := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_right_comm, rk_meet_pow i, rk_meet_pow (Class.inf (Apart P) i j), mul_sub]

theorem exc_sup_pow_of_indep (i : Indep X P) (j : Indep Y P) : exc X (Y ⊔ P.pow ι) = (1 - rk P) * exc X Y := by
  rw [exc, exc, ← sup_assoc, rk_sup_pow j, rk_sup_pow (Class.sup (Apart P) i j)]; ring

theorem join_pow_inf (i : Indep X P) (j : Indep X Q) : (X ⊔ P.pow ι) ⊓ (X ⊔ Q.pow ι) = X ⊔ (P ⊓ Q).pow ι := .symm <| eq_of_le_of_rk_le (by rw [pow_inf]; exact sup_inf_le) <| by
  have := rk_sup_add_inf (X ⊔ P.pow ι) (X ⊔ Q.pow ι)
  rw [← sup_sup_distrib_left, ← pow_sup, rk_sup_pow i, rk_sup_pow j, rk_sup_pow (Indep.symm (Class.sup (Apart X) i.symm j.symm))] at this
  rw [rk_sup_pow (Indep.symm (Class.inf (Apart X) i.symm j.symm))]
  linear_combination this + (rk X - Nat.card ι) * rk_sup_add_inf P Q

theorem inf_join_pow (i : Indep X P) (j : Indep Y P) : (X ⊔ P.pow ι) ⊓ (Y ⊔ P.pow ι) = X ⊓ Y ⊔ P.pow ι := .symm <| eq_of_le_of_rk_le (by simpa only [sup_comm] using sup_inf_le (a := P.pow ι)) <| by
  have := rk_sup_add_inf (X ⊔ P.pow ι) (Y ⊔ P.pow ι)
  rw [← sup_sup_distrib_right, rk_sup_pow i, rk_sup_pow j, rk_sup_pow (Class.sup (Apart P) i j)] at this
  rw [rk_sup_pow (Class.inf (Apart P) i j)]
  linear_combination this + (rk P - 1) * rk_sup_add_inf X Y

theorem excess_finsetInf_le_sum (s : Finset I) (N : Ω.Sub ι) (X : I → Ω.Sub ι) : exc N (s.inf X) ≤ ∑ i ∈ s, exc N (X i) := by
  induction s using Finset.cons_induction with
  | empty => simp [exc]
  | cons i s _ h => grw [inf_cons, sum_cons, excess_inf_le₂, h]

omit [Tensor Ω] in
theorem mem_graph_iff {w} : w ∈ a.graph ↔ a (w (.inl ())) = w (.inr ()) := SteinbergRankThree.Bundles.DeFinettiTheory.mem_graph

def under (a : Op Ω) (X : Ω.Sub ι) : Ω.Sub ι := ((inter fun i : ι => a.graph.comap (.pull (Sum.map (fun _ => i) fun _ => i))) ⊓ X.comap .fst).map .snd

theorem mem_under {v} : v ∈ under a X ↔ ∃ u ∈ X, (a <| u ·) = v := by
  simp only [under, Lin.Sub.mem_map, Lin.Sub.mem_inf, Lin.Sub.mem_inter, Lin.Sub.mem_comap, mem_graph_iff]
  exact ⟨fun ⟨w, ⟨g, m⟩, e⟩ => ⟨_, m, e ▸ funext (by simpa using g)⟩, fun ⟨u, m, e⟩ => ⟨Sum.elim u v, by simp [← e, m]⟩⟩

@[gcongr] theorem under_mono (l : X ≤ Y) : under a X ≤ under a Y := fun _ m => mem_under.2 ((mem_under.1 m).imp fun _ => .imp_left (l ·))

theorem exc_under_le : exc (under a X) (under a Y) ≤ exc X Y := by grw [under, under, excess_map_le₃, excess_inf_inf, excess_self₃, zero_add, excess_comap_le₄]

theorem under_pow : under a (P.pow ι) = (img a P).pow ι := SetLike.ext fun v => by
  simp only [mem_under, Lin.Sub.mem_pow, mem_img, Classical.skolem, forall_and, funext_iff]

theorem under_le (o : On S X) (l : Lies Sᶜ a) : under a X ≤ X := fun _ m => by
  obtain ⟨u, k, rfl⟩ := mem_under.1 m
  exact Op.apply_mem ⟨S, o, Op.lies_iff.1 l⟩ k

theorem exists_img [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] (hp : k P) (hq : k Q) (l : rk Q ≤ rk P) (c : S.Countable) (x : On Sᶜ P) (y : On Sᶜ Q) :
    ∃ a : Op Ω, k a.graph ∧ Lies Sᶜ a ∧ img a P = Q := by
  obtain ⟨a, m, e⟩ : ∃ a : Op Ω, k a.graph ∧ img a P = Q := by
    obtain ⟨⟨p, rfl⟩, q, rfl⟩ := And.intro (Grand.Volume.exists_range k hp) (Grand.Volume.exists_range k hq)
    simp only [Op.rk_range, OpHom.rank_map] at l
    obtain ⟨a, b, e⟩ := exists_factor l
    obtain ⟨u, h⟩ := OpField.regular q
    refine ⟨_, (Grand.Volume.const_iff k).2 ⟨q * u * a, rfl⟩, ?_⟩
    rw [img_range]
    refine le_antisymm (by simpa only [map_mul, mul_assoc] using Op.range_mul_le) (.trans (le_of_eq ?_) (Op.range_mul_le (y := emb _ _ b)))
    simp only [← map_mul]; rw [mul_assoc _ a, mul_assoc _ _ b, e, h]
  obtain ⟨T, sub, t, o⟩ := Class.prod (On Sᶜ) x y
  obtain ⟨g, fix, off⟩ := Near.Diagonal.exists_move t c (Set.subset_compl_iff_disjoint_right.1 sub) (Nominal.lies a)
  have same : perm g P = P ∧ perm g Q = Q := by
    have := o g fix
    exact ⟨by simpa using congrArg (·.comap .inl) this, by simpa using congrArg (·.comap .inr) this⟩
  exact ⟨g • a, by simpa using m, off, by rw [← same.1, img_smul, e, same.2]⟩

structure Thick (T U : Set Site) (m r η : ℝ) (V D K z : Ω.Sub Unit) : Prop where
  disjoint : Disjoint T U
  on_V : On U V
  on_D : On (T ∪ U) D
  on_K : On T K
  on_z : On U z
  D_le : D ≤ V
  z_le : z ≤ V
  free : z ⊓ D = ⊥
  rk_z : rk z = r
  rk_K : rk K = 1 - m
  small : exc V D ≤ r + m * r + η
  large : m * r ≤ exc V (K ⊔ z ⊔ D)

namespace Thick
variable (h : Thick T U m r η V D K z) (h' : Thick T U m r η V D K' z')
include h

theorem map (σ : SitedFieldEmbedding Ω Ω') : Thick T U m r η (σ V) (σ D) (σ K) (σ z) :=
  ⟨h.1, σ.on h.2, σ.on h.3, σ.on h.4, σ.on h.5, σ.mono h.6, σ.mono h.7, by simpa using congrArg (σ ·) h.8, by simp [h.9], by simp [h.10], by simpa using h.11,
    by simpa only [← Hom.map_sup, Emb.excess_hom_eq] using h.12⟩

theorem on : On (T ∪ U) (K ⊔ z ⊔ D) := Class.sup _ (Class.sup _ (On.mono h.on_K le_sup_left) (On.mono h.on_z le_sup_right)) h.on_D

theorem count : exc ((K ⊔ z ⊔ D) ⊓ V) (z ⊔ D) + exc V (K ⊔ z ⊔ D) ≤ m * r + η := by
  have := rk_sup_add_inf z D
  rw [h.free, rk_bot, h.rk_z] at this
  rw [excess_of_ge₂ (le_inf (by gcongr; exact le_sup_right) (sup_le h.z_le h.D_le)), excess_eq_rank_sub_rank_inf₂, inf_comm]
  linarith [h.small, excess_of_ge₂ h.D_le]

theorem excess_sup_inf_le : exc ((K ⊔ z ⊔ D) ⊓ V) (z ⊔ D) ≤ η := by linarith [h.count, h.large]
theorem le : exc V (K ⊔ z ⊔ D) ≤ m * r + η := (le_add_of_nonneg_left (exc_nonneg ..)).trans h.count
theorem nonneg : 0 ≤ η := (exc_nonneg ..).trans h.excess_sup_inf_le

include h' in
theorem unit (top : K ⊔ K' = ⊤) : exc (z ⊓ (K' ⊔ z' ⊔ D)) K' ≤ η := by
  have rank {A B : Ω.Sub Unit} (a : On T A) (b : On U B) : rk (B ⊓ A) = rk A * rk B := by simpa using rk_meet_pow (On.indep b a h.1.symm)
  have cover : V ≤ (K ⊔ z ⊔ D) ⊓ V ⊔ (K' ⊔ z' ⊔ D) := (eq_of_le_of_rk_le (a := V ⊓ K ⊔ V ⊓ K') (by simp) (by
    have a := rk_sup_add_inf (V ⊓ K) (V ⊓ K'); have b := rk_sup_add_inf K K'
    rw [← inf_inf_distrib_left, rank h.on_K h.on_V, rank h'.on_K h.on_V, rank (Class.inf _ h.on_K h'.on_K) h.on_V] at a
    simp [top] at b; linear_combination rk V * b - a)).ge.trans (by order)
  have : m * r ≤ η + exc z (K' ⊔ z' ⊔ D) := by
    grw [h'.large, excess_triangle₄ V (z ⊔ D ⊔ (K' ⊔ z' ⊔ D)), excess_mono₃ cover le_rfl, excess_sup_right_le, h.excess_sup_inf_le]
    simp [exc, sup_assoc, sup_left_comm D]
  rw [excess_eq_rank_sub_rank_inf₂] at this ⊢
  rw [inf_assoc, inf_of_le_right (show K' ≤ K' ⊔ z' ⊔ D by order), rank h'.on_K h.on_z, h.rk_z, h'.rk_K]
  linarith [h.rk_z]

theorem fills {n : ℕ} {K' z' : ℕ → Ω.Sub Unit} (h' : ∀ j, Thick T U m r η V D (K' j) (z' j)) (top : ∀ j, K ⊔ K' j = ⊤) (bot : (range n).inf K' = ⊥) :
    exc ((K ⊔ z ⊔ D) ⊓ V ⊓ (range n).inf fun j => K' j ⊔ z' j ⊔ D) D ≤ (n + 1) * η := by
  set W := (range n).inf fun j => K' j ⊔ z' j ⊔ D
  have a := (excess_finsetInf_le_sum (range n) (z ⊓ W) K').trans (sum_le_card_nsmul _ _ η fun j l => (excess_mono₃ (inf_le_inf_left _ (inf_le l)) le_rfl).trans (h.unit (h' j) (top j)))
  rw [bot, card_range, nsmul_eq_mul] at a
  grw [excess_triangle₄ _ ((z ⊔ D) ⊓ W), excess_inf_right_le, h.excess_sup_inf_le, sup_comm, sup_inf_assoc_of_le _ (show D ≤ W from Finset.le_inf fun _ _ => le_sup_right), excess_sup_le₂, excess_self₃,
    excess_mono₃ le_rfl bot_le, a]
  linarith
end Thick

theorem exists_spread {B : Class Ω} {V D X N₀ : Ω.Sub ι} {Q : I → Ω.Sub ι} {u : ℕ → I} {n : ℕ} {Λ e : ℝ} (v : B V) (d : B D) (le : D ≤ V) (pos : 0 < e) (price : 0 ≤ Λ)
    (fills : exc (V ⊓ (range n).inf (Q <| u ·)) D ≤ n * e) (n₀ : B N₀) (l₀ : N₀ ≤ V)
    (move : ∀ i j N, B N → D ≤ N → N ≤ V → ∃ M, B M ∧ D ≤ M ∧ M ≤ V ⊓ Q j ∧ rk N - Λ * exc N X ≤ rk M - Λ * exc M X + exc N (Q i) + e) (dx : D ≤ X) :
    ∃ N, B N ∧ N ≤ V ∧ exc N₀ D - Λ * exc N₀ X ≤ exc N D - Λ * exc N X + e ∧ ∀ i, exc N D - Λ * exc N X ≤ n * (exc N (Q i) + 3 * e) := by
  let f (N : Ω.Sub ι) := rk N - Λ * exc N X
  have top (N) : f N ≤ rk N := sub_le_self _ (mul_nonneg price (exc_nonneg ..))
  obtain ⟨N, ⟨b, lo, hi⟩, best⟩ : ∃ N, (B N ∧ D ≤ N ∧ N ≤ V) ∧ ∀ M, B M → D ≤ M → M ≤ V → f M ≤ f N + e := by
    obtain ⟨_, ⟨N, m, rfl⟩, l⟩ := exists_lt_of_lt_csSup (s := f '' {N | B N ∧ D ≤ N ∧ N ≤ V}) ⟨_, D, ⟨d, le_rfl, le⟩, rfl⟩ (sub_lt_self _ pos)
    exact ⟨N, m, fun M x y z => le_trans (le_csSup (s := f '' {N | B N ∧ D ≤ N ∧ N ≤ V}) ⟨rk V, Set.forall_mem_image.2 fun N m => (top N).trans (rk_mono m.2.2)⟩ ⟨M, ⟨x, y, z⟩, rfl⟩) (sub_le_iff_le_add.1 l.le)⟩
  refine ⟨N, b, hi, ?_, fun i => ?_⟩ <;> rw [excess_of_ge₂ lo]
  · have := best _ (B.sup n₀ d) le_sup_right (sup_le l₀ le)
    simp only [f, exc, sup_assoc, sup_of_le_right dx] at this ⊢; linarith
  have (k : ℕ) : ∃ M, B M ∧ D ≤ M ∧ M ≤ V ⊓ (range k).inf (Q <| u ·) ∧ f N ≤ f M + k * (exc N (Q i) + 2 * e) := by
    induction k with
    | zero => exact ⟨N, b, lo, by simpa⟩
    | succ k ih =>
      obtain ⟨⟨M, x, y, l, g⟩, M', x', y', l', g'⟩ := And.intro ih (move i (u k) N b lo hi)
      refine ⟨M ⊓ M', B.inf x x', le_inf y y', by rw [range_add_one, inf_insert]; order, ?_⟩
      have a := best _ (B.sup x x') (by order) (by order)
      have : exc (M ⊓ M') X + exc (M ⊔ M') X ≤ exc M X + exc M' X := by
        have := rk_sup_add_inf (M ⊔ X) (M' ⊔ X)
        rw [← sup_sup_distrib_right] at this
        simp only [exc]; linarith [rk_mono (show M ⊓ M' ⊔ X ≤ (M ⊔ X) ⊓ (M' ⊔ X) by order)]
      simp only [f] at a g ⊢; push_cast
      linarith [rk_sup_add_inf M M', mul_le_mul_of_nonneg_left this price]
  obtain ⟨M, -, y, l, g⟩ := this n
  have := (excess_mono₃ l le_rfl).trans fills
  linarith [top M, excess_of_ge₂ y, show f N = _ from rfl]

theorem Thick.exists_move [Complete Ω] [Products Ω] {B : SubField Ω} [Exact B] {K₀ z₀} (h : Thick T U m r η V D K z) (h' : Thick T U m r η V D K' z')
    (h₀ : Thick T U m r η V D K₀ z₀) (top : K ⊔ K₀ = ⊤) (c : S.Countable) (sub : T ⊆ S) (off : U ⊆ Sᶜ) (x : On S X) (x' : On (T ∪ U)ᶜ X) (d : B D) (b : B z) (b' : B z')
    (n : B N) (lo : D.pow ι ≤ N) (hi : N ≤ V.pow ι) : ∃ M, B M ∧ D.pow ι ≤ M ∧ M ≤ V.pow ι ⊓ (K' ⊔ z' ⊔ D).pow ι ∧
      rk N ≤ rk M + exc N ((K ⊔ z ⊔ D).pow ι) + Nat.card ι * η ∧ exc M (X ⊔ (K₀ ⊔ z₀ ⊔ D).pow ι) ≤ exc N (X ⊔ (K₀ ⊔ z₀ ⊔ D).pow ι) + Nat.card ι * η := by
  obtain ⟨a, mem, lies, e⟩ := exists_img b b' (h'.rk_z.trans h.rk_z.symm).le c (On.mono h.on_z off) (On.mono h'.on_z off)
  have le : under a (N ⊓ z.pow ι) ≤ z'.pow ι := e ▸ under_pow (ι := ι) (Ω := Ω) ▸ under_mono inf_le_right
  refine ⟨under a (N ⊓ z.pow ι) ⊔ D.pow ι, by unfold under; exact B.sup (B.map (B.inf (B.inter fun _ => B.comap mem) (B.comap (B.inf n (B.pow b))))) (B.pow d), le_sup_right, ?_, ?_, ?_⟩
  · grw [le, ← pow_sup, ← pow_inf]; exact Lin.Sub.pow_mono (le_inf (sup_le h'.z_le h.D_le) (by order))
  · have a₁ := exc_under_le (a := a) (X := z.pow ι) (Y := N ⊓ z.pow ι)
    rw [under_pow, e, excess_of_ge₂ le, excess_of_ge₂ inf_le_right, rk_pow, rk_pow, h.rk_z, h'.rk_z] at a₁
    have a₂ := rk_sup_add_inf (under a (N ⊓ z.pow ι)) (D.pow ι)
    rw [bot_unique (a := _ ⊓ D.pow ι) (by grw [le, ← pow_inf, h'.free, pow_bot]), rk_bot] at a₂
    have a₃ : exc N ((z ⊔ D).pow ι) ≤ exc N ((K ⊔ z ⊔ D).pow ι) + Nat.card ι * η := by
      grw [excess_triangle₄ N (((K ⊔ z ⊔ D) ⊓ V).pow ι), excess_pow, h.excess_sup_inf_le, pow_inf, excess_inf_le₂, excess_eq_zero₂.2 hi, add_zero]
    rw [excess_eq_rank_sub_rank_inf₂, pow_sup, ← inf_sup_assoc_of_le _ lo] at a₃
    linarith [rk_sup_le (N ⊓ z.pow ι) (D.pow ι)]
  · have keep := under_le (Class.sup _ x (Class.pow _ (On.mono h₀.on_K sub))) lies
    have eq := join_pow_inf (On.indep_compl (On.mono h.on_z le_sup_right) x').symm (On.indep_compl h₀.on x').symm
    grw [excess_sup_le₂, (excess_eq_zero₂ (a := D.pow ι)).2 (le_sup_of_le_right (Lin.Sub.pow_mono le_sup_right)), add_zero,
      excess_mono₃ le_rfl (keep.trans (sup_le_sup_left (Lin.Sub.pow_mono (by order : K₀ ≤ K₀ ⊔ z₀ ⊔ D)) X)), exc_under_le,
      excess_triangle₄ _ (X ⊔ (z ⊓ (K₀ ⊔ z₀ ⊔ D)).pow ι), excess_sup_sup, excess_self₃, excess_pow, h.unit h₀ top, ← eq, excess_inf_le₂, excess_eq_zero₂.2 (by order), zero_add, zero_add, inf_le_left]

end FormsAsCovers.Summit.Prime
