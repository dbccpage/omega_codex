import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Copies.SamplePoints
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Copies.Values
import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.HullAsTestLimit

noncomputable section

namespace SteinbergRankThree.Descent

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Finset RankTwoForms.Algebraicity₂.Gauss

open scoped BigOperators

variable {ι κ α : Type} [Finite ι] [Finite κ] [Fintype α] [Nonempty α] {Λ δ ε : ℝ}

namespace Copy

variable {k Ω : Lin} [Tensor k] [Complete k] [Tensor Ω]

theorem abs_meanHull (c : SitedFieldEmbedding k Ω) {A : Ω.Sub ι} {v : α → k.Sub ι} (h : ∀ C, |(𝔼 a, rk (C ⊔ v a)) - rk (c C ⊔ A)| ≤ δ) (l : 0 ≤ Λ) (N) :
    |meanHull Λ N v + Λ * (𝔼 a, rk (v a)) - (rawHull c.range Λ (c N) A + Λ * rk A)| ≤ Λ * δ := by
  have e (K) : 𝔼 a, exc K (v a) = (𝔼 a, rk (K ⊔ v a)) - 𝔼 a, rk (v a) := expect_sub_distrib ..
  have p : rawHull c.range Λ (c N) A + Λ * rk A - Λ * δ - Λ * (𝔼 a, rk (v a)) ≤ meanHull Λ N v := le_meanHull fun K _ => by
    have := rawHull_le (N := c N) (A := A) l (c.range_self K)
    rw [Emb.excess_hom_eq, exc.eq_1 _ A] at this
    rw [e]; linear_combination this + Λ * (abs_le.1 (h K)).1
  have q : meanHull Λ N v + Λ * (𝔼 a, rk (v a)) - Λ * δ - Λ * rk A ≤ rawHull c.range Λ (c N) A := by
    refine le_unnormalisedHull_of_le (c.range_self N) l fun K k s => ?_
    obtain ⟨K, rfl⟩ := (SitedFieldEmbedding.range_apply _).1 k
    have := meanHull_le v l ((Emb.le_iff _).1 s)
    rw [e] at this
    rw [Emb.excess_hom_eq, exc.eq_1 _ A]; linear_combination this + Λ * (abs_le.1 (h K)).2
  rw [abs_le]; constructor <;> linarith

omit [Complete k] in
theorem meanHull_le_of_falls {𝒩 : Class k} {b b' N : k.Sub ι} {v : α → k.Sub ι} (n : 𝒩 N) (m : ∀ a, 𝒩 (v a)) (o : 1 ≤ Λ)
    (h : ∀ (β : Type) [Finite β] (Z), 𝒩 Z → rk (b'.right β ⊔ Z) ≤ rk (b.right β ⊔ Z)) :
    meanHull Λ N (b' ⊔ v ·) + Λ * 𝔼 a, rk (b' ⊔ v a) ≤ meanHull Λ N (b ⊔ v ·) + Λ * 𝔼 a, rk (b ⊔ v a) := by
  classical
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨θ, t, small⟩ := exists_pos_mul_lt e (meanHull Λ N (b' ⊔ v ·) + 𝔼 a, rk (b' ⊔ v a))
  obtain ⟨r, d, D, _, _, X, -, d0, lo, hi, test⟩ := exists_poly (α := α) ι o t
  have split (b : k.Sub ι) (z : Fin r → α) : rk (poly X (N.right D) d ⊔ .pi fun j => (b ⊔ v (z j)).right D) =
      rk (b.right (Fin r × D) ⊔ (poly X (N.right D) d ⊔ .pi fun j => (v (z j)).right D).reindex (Equiv.prodAssoc ..).symm) := by
    have p : b.right (Fin r × D) = (Lin.Sub.pi fun _ : Fin r => b.right D).reindex (Equiv.prodAssoc ..).symm := by ext; simp
    have q (A : k.Sub ι) : (b ⊔ A).right D = b.right D ⊔ A.right D := pi_sup ..
    simp only [q]
    rw [p, ← reindex_sup, rk_reindex, pi_sup, sup_left_comm]
  have le := expect_le_expect (s := univ) fun z _ => (split b' z).trans_le <|
    (h _ _ (𝒩.reindex (𝒩.sup (poly_mem (𝒩.right n)) (𝒩.pi fun _ => 𝒩.right (m _))))).trans (split b z).ge
  have u (b : k.Sub ι) (j : Fin r) : 𝔼 z : Fin r → α, rk (b ⊔ v (z j)) = 𝔼 a, rk (b ⊔ v a) := by rw [← expect_update _ j]; simp
  have p := (test N (b' ⊔ v ·)).1
  have q := (test N (b ⊔ v ·)).2
  simp only [exc, expect_sub_distrib, rk_pi, rk_right, expect_sum_comm, ← mul_expect, u, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.card_eq_fintype_card] at p q
  have z (b : k.Sub ι) : 0 ≤ Fintype.card D * 𝔼 a, rk (b ⊔ v a) := mul_nonneg (by simp) (expect_nonneg fun _ _ => rk_nonneg _)
  grw [← small]
  refine le_of_mul_le_mul_left (a := (d * Fintype.card D : ℝ)) ?_ (by positivity)
  linarith [mul_le_mul_of_nonneg_left lo (z b), mul_le_mul_of_nonneg_left hi (z b')]

end Copy

namespace Base.Over.Hom

variable {G : HaarGroup} {A : Base G} {B E : A.Over} {U : Set Site} {b : B.k.Sub ι} {Z : B.Ω.Sub ι}

def Falls (r : B.Hom E) (U : Set Site) (b : B.k.Sub ι) (b' : E.k.Sub ι) : Prop :=
  ∀ (β : Type) [Finite β] (Z : B.k.Sub (β × ι)), On Uᶜ Z → rk (b'.right β ⊔ r.emb Z) ≤ rk (b.right β ⊔ Z)

section
variable {r : B.Hom E} {b' : E.k.Sub ι}

theorem Falls.of_inf (e : rk b' = rk b)
    (h : ∀ (β : Type) [Finite β] (Z : B.k.Sub (β × ι)), On Uᶜ Z → rk (b.right β ⊓ Z) ≤ rk (b'.right β ⊓ r.emb Z)) : r.Falls U b b' :=
  fun β _ Z o => by
    have p := excess_eq_rank_sub_rank_inf₂ (b.right β) Z
    have q := excess_eq_rank_sub_rank_inf₂ (b'.right β) (r.emb Z)
    simp only [exc, rk_right, Emb.rk_eq, e] at p q
    linarith [h β Z o]

theorem Falls.map (h : r.Falls U b b') (g : Mat ι κ) : r.Falls U (b.map g) (b'.map g) := fun β _ Z o => by
  let f : Mat (β × ι) (β × κ) := .of (fun p u => g.app (fun i => p (u.1, i)) u.2) fun _ _ _ => Mat.app_natural ..
  have e {L : Lin} (b : L.Sub ι) : (b.map g).right β = (b.right β).map f := by
    ext y
    simp only [mem_right, Lin.Sub.mem_map]
    refine ⟨fun h => ?_, fun ⟨x, m, e⟩ a => ⟨_, m a, by simp [← e, f]⟩⟩
    choose x m e using h
    exact ⟨fun p => x p.1 p.2, m, by ext; simp [f, e]⟩
  have p := excess_map_mat f (b.right β) Z
  have q := excess_map_mat f (b'.right β) (r.emb Z)
  simp only [exc, ← GaussianFoundations.Hom.map_comap, Emb.rk_eq, ← e] at p q
  linarith [h β (Z.comap f) (Class.comap _ o)]

theorem Falls.const_le (h : r.Falls U b b') {Z} (o : On Uᶜ Z) : rk (b' ⊔ r.emb Z) ≤ rk (b ⊔ Z) := by
  have e {L : Lin} (b : L.Sub ι) : b.right Unit = b.reindex (Equiv.punitProd ι).symm := by ext; simp [Unique.forall_iff]
  simpa only [e, Lax.map_reindex, ← reindex_sup, rk_reindex] using h Unit (Z.reindex (Equiv.punitProd ι).symm) (Class.reindex _ o)

end

variable {k : Lin} [Tensor k] [Complete k] [IsRich k] {j : SitedFieldEmbedding A.k k} {r : B.Hom (A.extend j)} {b' : k.Sub ι}

variable (r) in
theorem exists_sample (z : B.v.field Z) (o : On U Z) (e : 0 < ε) : ∃ (n : ℕ) (v : Fin (n + 1) → B.k.Sub ι), (∀ a, On U (v a)) ∧
    ∀ X, |(𝔼 a, rk (X ⊔ r.emb (v a))) - rk ((A.extend j).const X ⊔ r.fn.emb Z)| ≤ ε := by
  obtain ⟨Y, y, s⟩ := r.exists_values z o
  obtain ⟨n, x, m, h⟩ := (A.extend j).v.exists_sample y (s := {x | r.var.Rational x}) Surface.Ground.Pointed.out e
  choose v eq using fun a => (SitedFieldEmbedding.range_apply ((A.extend j).const.comp r.emb)).1 ((s (x a)).2 (m a))
  refine ⟨n, v, fun a => ((A.extend j).const.comp r.emb).on_iff.1 (eq a ▸ (s _).1), fun X => ?_⟩
  refine le_of_eq_of_le ?_ (h _ ((A.extend j).const_eq.ge (SitedFieldEmbedding.range_self _ X)))
  congr 3; ext a
  rw [← eq, ← (A.extend j).const.rk_eq, GaussianFoundations.Hom.map_sup]; rfl

theorem Falls.rk_le (h : r.Falls U b b') (z : B.v.field Z) (o : On Uᶜ Z) : rk ((A.extend j).const b' ⊔ r.fn.emb Z) ≤ rk (B.const b ⊔ Z) := by
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨_, v, u, s⟩ := r.exists_sample z o (half_pos e)
  have c := B.v.const_le (B.const_eq.ge (B.const.range_self b))
  rw [← r.fn.emb.rk_eq (Class.sup _ c z), r.fn.emb.map_sup c z, r.fn_const]
  have : 𝔼 a, rk (b' ⊔ r.emb (v a)) ≤ 𝔼 a, rk (r.emb b ⊔ r.emb (v a)) :=
    expect_le_expect fun a _ => by rw [← GaussianFoundations.Hom.map_sup, Emb.rk_eq]; exact h.const_le (u a)
  linarith [(abs_le.1 (s b')).1, (abs_le.1 (s (r.emb b))).2]

theorem Falls.rawHull_le (h : r.Falls U b b') (z : B.v.field Z) (o : On Uᶜ Z) {N} (n : B.v.const N) (u : On Uᶜ N) (l : 0 ≤ Λ) :
    letI X := (A.extend j).const b' ⊔ r.fn.emb Z
    rawHull (A.extend j).v.const Λ (r.fn.emb N) X + Λ * rk X ≤ rawHull B.v.const Λ N (B.const b ⊔ Z) + Λ * rk (B.const b ⊔ Z) := by
  obtain one | one := le_total Λ 1
  · have := h.rk_le (Class.sup _ (B.v.const_le n) z) (Class.sup _ u o)
    rw [r.fn.emb.map_sup (B.v.const_le n) z, sup_left_comm, sup_left_comm _ N] at this
    rw [unnormalisedHull_of_le_one n l one, unnormalisedHull_of_le_one (r.fn.const n) l one, exc, exc]
    linear_combination Λ * this
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (half_pos e) Λ
  obtain ⟨_, v, w, s⟩ := r.exists_sample z o d
  have c := B.v.const_le (B.const_eq.ge (B.const.range_self b))
  rw [← r.rawHull_fn n (Class.sup _ c z) l, ← r.fn.emb.rk_eq (Class.sup _ c z), r.fn.emb.map_sup c z, r.fn_const]
  obtain ⟨N, rfl⟩ := (SitedFieldEmbedding.range_apply _).1 (B.const_eq.le n)
  rw [r.fn_const, (A.extend j).const_eq]
  have p (b) := abs_le.1 (Copy.abs_meanHull (A.extend j).const (A := (A.extend j).const b ⊔ r.fn.emb Z) (v := fun a => b ⊔ r.emb (v a))
    (fun C => by simpa only [GaussianFoundations.Hom.map_sup, sup_assoc] using s (C ⊔ b)) l (r.emb N))
  have := Copy.meanHull_le_of_falls (𝒩 := (On Uᶜ).image r.emb.toHom) (b := r.emb b) (b' := b') (N := r.emb N) (v := fun a => r.emb (v a))
    ⟨N, B.const.on_iff.1 u, rfl⟩ (fun a => ⟨_, w a, rfl⟩) one fun β _ _ ⟨Z, o, e⟩ =>
      e ▸ (h β Z o).trans_eq (by rw [← r.emb.rk_eq, GaussianFoundations.Hom.map_sup, Lax.map_right])
  linarith [(p b').1, (p (r.emb b)).2]

end Base.Over.Hom

end SteinbergRankThree.Descent
