import Gln.GaussianModel.Foundations.Integers.FinitenessCriterion.Hull
import Gln.GaussianModel.Foundations.Galois.GeneralPosition.Main

noncomputable section
namespace GaussianFoundations.Motives.Recurrence
open Galois Lin.Sub Filter Topology Finset
variable {L : Lin} [Tensor L] (K : SubField L) {W : Set Site} {A G B U U' V : L.Sub Unit} {t τ m δ v : ℝ}

def Bound (G : L.Sub Unit) (τ m : ℝ) : Prop := ∀ U, K U → rk (U ⊓ G) ≤ τ * rk U + m

structure Frame (W : Set Site) (A : L.Sub Unit) (δ : ℝ) (G B : L.Sub Unit) : Prop where
  pos : 0 < rk G
  on : On Wᶜ G
  mem : K B
  bound : Bound K G (rk G) (δ * rk G)
  rk_le : rk B ≤ rk A + δ
  exc_le : exc (G ⊓ A) B ≤ δ * rk G

def Attains (W : Set Site) (A : L.Sub Unit) (t v : ℝ) : Prop :=
  ∀ ε > 0, ∃ G B, On Wᶜ G ∧ K B ∧ Bound K G t ε ∧ v - ε ≤ 2 * rk (B ⊓ G ⊓ A) - t * rk B

def part (U U' X : L.Sub Unit) : ℝ := exc (X ⊓ U) U'

variable {K}

theorem part_eq (l : U' ≤ U) (X) : part U U' X = rk (X ⊓ U) - rk (X ⊓ U') := by rw [part, excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 l]

theorem part_mono {X Y} (l : X ≤ Y) : part U U' X ≤ part U U' Y := excess_mono₃ (inf_le_inf_right _ l) le_rfl

theorem Bound.copy (h : Bound K G τ m) (g) : Bound K (perm g G) τ m := fun U k => by
  simpa [← (perm g).rk_eq (_ ⊓ G)] using h _ (K.perm_mem g⁻¹ k)

theorem on_compl_of_fix {ι : Type} [Finite ι] {X : L.Sub ι} {g : Equiv.Perm Site} (o : On Wᶜ X) (f : ∀ s ∈ W, g s = s) : On Wᶜ (perm g X) := by
  simpa only [g.image_compl, Site.image_of_fix f] using On.image o g

theorem exists_move {ι : Type} [Finite ι] {S : Set Site} (cS : S.Countable) (cW : W.Countable) (d : Disjoint S W) (X : L.Sub ι) :
    ∃ g : Equiv.Perm Site, (∀ s ∈ S, g s = s) ∧ On Wᶜ (perm g X) := by
  obtain ⟨T, cT, e, o⟩ := exists_on_union S X
  obtain ⟨g, f, k⟩ := exists_copy cS cT cW e
  exact ⟨g, f, On.compl (On.copy o f) (Set.disjoint_union_right.2 ⟨d.symm, k⟩)⟩

variable [Complete L] (rich : K.Rich) (cW : W.Countable) (a : On W A)
include rich cW

theorem exists_complement (k : K U) (o : On Wᶜ U) {ε : ℝ} (e : 0 < ε) : ∃ C, K C ∧ On Wᶜ C ∧ rk (U ⊓ C) ≤ ε ∧ 1 - ε ≤ rk (U ⊔ C) := by
  obtain ⟨C, c, l, l'⟩ := SubField.complement le_rfl rich.1 rich.2 k e
  obtain ⟨S, sub, cS, o⟩ := On.exists_countable o
  obtain ⟨g, f, off⟩ := exists_move cS cW (Set.subset_compl_iff_disjoint_right.1 sub) C
  refine ⟨_, K.perm_mem g c, off, ?_⟩
  rw [← On.fixed o f, ← Hom.map_inf, ← Hom.map_sup, Emb.rk_eq, Emb.rk_eq]
  exact ⟨l, by simpa [exc, add_comm] using l'⟩

include a

theorem Attains.step (h : Attains K W A t v) (v0 : 0 ≤ v) (t0 : 0 ≤ t) (l : U' ≤ U) (k : K U) (k' : K U') (o : On Wᶜ U) (o' : On Wᶜ U')
    (og : On Wᶜ G) (thin : ∀ V, K V → part U U' (V ⊓ G) ≤ t * part U U' V) (kv : K V) :
    Attains K W A t (2 * part U U' (V ⊓ G ⊓ A) - t * part U U' V + (1 - (rk U - rk U')) * v) := fun η p => by
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt p (5 + t + 2 * v)
  obtain ⟨D, kd, od, d, d'⟩ := exists_complement rich cW k' o' e
  obtain ⟨C, kc, oc, c, c'⟩ := exists_complement rich cW (K.inf k kd) ((On _).inf o od) e
  obtain ⟨G₁, B₁, o₁, k₁, b₁, v₁, i, i'⟩ : ∃ G B, On Wᶜ G ∧ K B ∧ Bound K G t ε ∧ v - ε ≤ 2 * rk (B ⊓ G ⊓ A) - t * rk B ∧
      Indep C B ∧ Indep C (B ⊓ G ⊓ A) := by
    obtain ⟨G, B, o, k, b, v⟩ := h ε e
    obtain ⟨S, sub, cS, oc⟩ := On.exists_countable oc
    obtain ⟨g, f, off⟩ := exists_move cW cS (Set.subset_compl_iff_disjoint_left.1 sub) (B.prod (B ⊓ G ⊓ A))
    refine ⟨_, _, on_compl_of_fix o f, K.perm_mem g k, b.copy g, ?_⟩
    rw [← On.fixed a f, ← Hom.map_inf, ← Hom.map_inf, Emb.rk_eq, Emb.rk_eq]
    rw [Lax.map_prod] at off
    exact ⟨v, On.indep_compl oc (by simpa only [Lin.Sub.map_fst_prod] using (On _).map (f := .fst) off),
      On.indep_compl oc (by simpa only [Lin.Sub.map_snd_prod] using (On _).map (f := .snd) off)⟩
  have lift {X} (l : U' ≤ X) : rk (X ⊓ D) ≤ rk X - rk U' + ε := by
    linarith [rk_sup_add_inf X D, rk_sup_add_inf U' D, rk_mono (sup_le_sup_right l D)]
  refine ⟨(G ⊓ U ⊔ U') ⊓ D ⊔ C ⊓ G₁, (V ⊓ U ⊔ U') ⊓ D ⊔ C ⊓ B₁, by in_class, by in_class, fun X kx => ?_, ?_⟩
  · have b₀ : Bound K ((G ⊓ U ⊔ U') ⊓ D) t ε := fun Y ky => by
      have := thin (Y ⊓ D ⊔ U') (by in_class)
      have h₁ : exc (Y ⊓ ((G ⊓ U ⊔ U') ⊓ D)) U' ≤ part U U' ((Y ⊓ D ⊔ U') ⊓ G) := by
        unfold part exc; rw [inf_assoc, inf_sup_assoc_of_le (G ⊓ U) le_sup_right]; gcongr ?_ - _; exact rk_mono (by order)
      have h₂ : part U U' (Y ⊓ D ⊔ U') ≤ rk Y := (excess_mono₃ (show _ ≤ Y ⊔ U' by order) le_rfl).trans (by simpa [exc] using excess_le_rk₂ Y U')
      rw [excess_eq_rank_sub_rank_inf₂] at h₁
      nlinarith [rk_mono (show Y ⊓ ((G ⊓ U ⊔ U') ⊓ D) ⊓ U' ≤ U' ⊓ D by order)]
    have le : (G ⊓ U ⊔ U') ⊓ D ≤ U ⊓ D := by order
    generalize (G ⊓ U ⊔ U') ⊓ D = G₀ at *
    have h₁ := b₀ ((X ⊔ C) ⊓ (U ⊓ D)) (by in_class)
    have h₂ := b₁ (X ⊓ C) (by in_class)
    have h₃ : rk ((X ⊔ C) ⊓ (U ⊓ D)) + rk (X ⊓ C) ≤ rk X + ε := by
      linarith [rk_sup_add_inf (X ⊔ C) (U ⊓ D), rk_sup_add_inf X C, rk_sup_add_inf (U ⊓ D) C, rk_mono (show U ⊓ D ⊔ C ≤ X ⊔ C ⊔ U ⊓ D by order)]
    have h₄ : rk (X ⊓ (G₀ ⊔ C ⊓ G₁)) ≤ rk ((X ⊔ C) ⊓ (U ⊓ D) ⊓ G₀) + rk (X ⊓ (C ⊓ G₁)) := by
      linarith [rk_sup_add_inf X (G₀ ⊔ C ⊓ G₁), rk_sup_le G₀ (C ⊓ G₁), rk_sup_add_inf X (C ⊓ G₁), rk_sup_add_inf (X ⊔ C ⊓ G₁) G₀,
        rk_mono (show X ⊔ C ⊓ G₁ ⊔ G₀ ≤ X ⊔ (G₀ ⊔ C ⊓ G₁) by order), rk_mono (show (X ⊔ C ⊓ G₁) ⊓ G₀ ≤ (X ⊔ C) ⊓ (U ⊓ D) ⊓ G₀ by order)]
    rw [inf_assoc] at h₂
    linarith [mul_le_mul_of_nonneg_left h₃ t0, mul_nonneg v0 e.le]
  · have r {X} (o : On Wᶜ X) : rk (A ⊓ X) = rk A * rk X := (On.indep_compl a o).rk_inf
    have h₀ := lift (le_sup_right : U' ≤ V ⊓ U ⊔ U')
    obtain ⟨Y, y, h₁⟩ : ∃ Y ≤ (V ⊓ U ⊔ U') ⊓ (G ⊓ U ⊔ U') ⊓ A ⊓ D, part U U' (V ⊓ G ⊓ A) - ε ≤ rk Y := by
      refine ⟨(V ⊓ G ⊓ A ⊓ U ⊔ A ⊓ U') ⊓ (A ⊓ D), by order, ?_⟩
      rw [part_eq l]
      nlinarith [r o', r od, rk_sup_add_inf (V ⊓ G ⊓ A ⊓ U) (A ⊓ U'), rk_sup_add_inf (V ⊓ G ⊓ A ⊓ U ⊔ A ⊓ U') (A ⊓ D), rk_le_one A,
        rk_mono (show V ⊓ G ⊓ A ⊓ U ⊔ A ⊓ U' ⊔ A ⊓ D ≤ A by order), rk_mono (show V ⊓ G ⊓ A ⊓ U ⊓ (A ⊓ U') ≤ V ⊓ G ⊓ A ⊓ U' by order),
        mul_le_mul_of_nonneg_left (d'.trans (rk_sup_le U' D)) (rk_nonneg A)]
    have h₂ := rk_sup_add_inf Y (C ⊓ (B₁ ⊓ G₁ ⊓ A))
    have h₃ := rk_mono (show Y ⊔ C ⊓ (B₁ ⊓ G₁ ⊓ A) ≤ ((V ⊓ U ⊔ U') ⊓ D ⊔ C ⊓ B₁) ⊓ ((G ⊓ U ⊔ U') ⊓ D ⊔ C ⊓ G₁) ⊓ A by clear * - y; order)
    have h₄ := rk_mono (show Y ⊓ (C ⊓ (B₁ ⊓ G₁ ⊓ A)) ≤ U ⊓ D ⊓ C by clear * - y l; order)
    have h₅ := mul_le_mul_of_nonneg_left ((rk_sup_le _ _).trans (add_le_add h₀ i.rk_inf.le)) t0
    have h₆ : 1 - (rk U - rk U') - 2 * ε ≤ rk C := by linarith [lift l, rk_sup_le (U ⊓ D) C]
    rw [i'.rk_inf] at h₂; rw [part.eq_1 U U' V, exc]
    linarith [mul_le_mul_of_nonneg_left v₁ (rk_nonneg C), mul_le_mul_of_nonneg_left h₆ v0, mul_le_mul_of_nonneg_left (rk_le_one C) e.le]

omit [Complete L] rich cW in
theorem Attains.exists_frame (h : Attains K W A t ((1 - δ) * rk A * t)) (t0 : 0 < t) (pos : 0 < rk A) (d : 0 < δ) (d' : δ ≤ 1 / 4) :
    ∃ G B, Frame K W A (10 * δ) G B := by
  obtain ⟨G, B, o, k, b, v⟩ := h (δ * rk A * t / 2) (by positivity)
  have r : rk (G ⊓ A) = rk G * rk A := (On.indep_compl a o).symm.rk_inf
  have w : rk (B ⊓ G ⊓ A) ≤ rk G * rk A := r ▸ rk_mono (by order)
  have w' := (rk_mono (inf_le_left (b := A))).trans (b B k)
  have one := mul_le_mul_of_nonneg_left (rk_le_one A) (mul_pos d t0).le
  have up : rk G ≤ (1 + δ) * t := by have := b ⊤ K.top; simp at this; nlinarith
  have low : (1 - 2 * δ) * t ≤ rk G := le_of_mul_le_mul_right (by linarith) pos
  have half : t / 2 ≤ rk G := by nlinarith
  have m := mul_le_mul_of_nonneg_left half d.le
  have m' := mul_le_mul_of_nonneg_left up pos.le
  have := mul_pos d t0
  refine ⟨G, B, by linarith, o, k, fun U u => ?_, le_of_mul_le_mul_left (by linarith) t0, ?_⟩
  · linarith [b U u, mul_le_mul_of_nonneg_left low (rk_nonneg U), mul_le_mul_of_nonneg_left (rk_le_one U) this.le]
  · rw [excess_eq_rank_sub_rank_inf₂, inf_comm _ B, ← inf_assoc]; linarith

variable (no : ∀ t > 0, ¬Attains K W A t ((1 - δ) * rk A * t)) (d : 0 ≤ δ) (d' : δ ≤ 1)
include no d'

theorem part_le (t0 : 0 < t) (l : U' ≤ U) (k : K U) (k' : K U') (o : On Wᶜ U) (o' : On Wᶜ U') (og : On Wᶜ G)
    (thin : ∀ V, K V → part U U' (V ⊓ G) ≤ t * part U U' V) (kv : K V) :
    2 * part U U' (V ⊓ G ⊓ A) - t * part U U' V ≤ (1 - δ) * rk A * t * (rk U - rk U') := by
  have down {v w} (h : Attains K W A t v) (l : w ≤ v) : Attains K W A t w := fun ε e =>
    have ⟨G, B, o, k, b, h⟩ := h ε e; ⟨G, B, o, k, b, by linarith⟩
  by_contra! big
  obtain ⟨c, p, e⟩ := exists_pos_add_of_lt' big
  have all (n : ℕ) : Attains K W A t (n * c) := by
    induction n with
    | zero => exact fun ε e => ⟨⊥, ⊥, by simp, K.bot, fun U _ => by simpa using add_nonneg (mul_nonneg t0.le (rk_nonneg U)) e.le, by simpa using e.le⟩
    | succ n h =>
      refine down (h.step rich cW a (by positivity) t0.le l k k' o o' og thin kv) ?_
      push_cast; nlinarith [not_le.1 (mt (down h) (no t t0)), rk_mono l]
  obtain ⟨n, h⟩ := exists_lt_nsmul p ((1 - δ) * rk A * t)
  exact no t t0 (down (all n) (by simpa using h.le))

include d

theorem Bound.inf {θ m' : ℝ} (p : 0 < θ) (p' : θ < 1) (pos : 0 < τ) (og : On Wᶜ G) (b : Bound K G (θ * τ) m) (b' : Bound K G (θ * (2 * τ)) m') :
    Bound K (G ⊓ A) τ (rk A * ((1 - δ) * m + δ * m') / θ) := fun V kv => by
  obtain ⟨t, t0, first, next, lim⟩ : ∃ t : ℕ → ℝ, (∀ j, 0 < t j) ∧ t 0 = 2 ∧ (∀ j, t (j + 1) = θ * t j) ∧ ∃ n, t n ≤ τ :=
    ⟨fun j => θ ^ j * 2, fun _ => by positivity, by simp, fun _ => by ring, (exists_pow_lt_of_lt_one (half_pos pos) p').imp fun _ _ => by linarith⟩
  have super (X Y : L.Sub Unit) : rk (X ⊓ G) + rk (Y ⊓ G) ≤ rk ((X ⊔ Y) ⊓ G) + rk (X ⊓ Y ⊓ G) :=
    (rk_sup_add_inf ..).ge.trans (add_le_add (rk_mono (by order)) (rk_mono (by order)))
  choose U k best large using fun j => Integers.Criterion.exists_best (fun U : L.Sub Unit => K U) (fun U => rk (U ⊓ G) - t j * rk U) 1 K.top
    (K.closed _) (fun h k => ⟨K.sup h k, K.inf h k⟩) (by fun_prop) (fun X => by nlinarith [rk_le_one (X ⊓ G), t0 j, rk_nonneg X])
    fun X Y => by linear_combination super X Y + t j * rk_sup_add_inf X Y
  have o j : On Wᶜ (U j) := by
    obtain ⟨S, sub, c, og⟩ := On.exists_countable og
    refine On.mono ((on_iff c).2 fun g f => eq_of_le_of_rk_le (large j _ (K.perm_mem g (k j)) ?_) (by simp)) sub
    rw [← (perm g).rk_eq (U j ⊓ G), Hom.map_inf, On.fixed og f, Emb.rk_eq]
  have l j : U j ≤ U (j + 1) := le_sup_left.trans <| large (j + 1) (U j ⊔ U (j + 1)) (K.sup (k _) (k _)) <| by
    have : t (j + 1) ≤ t j := by nlinarith [next j, t0 j]
    linear_combination super (U j) (U (j + 1)) + best j _ (K.inf (k j) (k (j + 1))) + t (j + 1) * rk_sup_add_inf (U j) (U (j + 1)) +
      mul_le_mul_of_nonneg_left (rk_mono (inf_le_left : U j ⊓ U (j + 1) ≤ _)) (sub_nonneg.2 this)
  have zero : U 0 = ⊥ := rk_eq_zero.1 <| by
    have := best 0 ⊥ K.bot; simp [first] at this; linarith [rk_nonneg (U 0), rk_mono (inf_le_left : U 0 ⊓ G ≤ _)]
  have thin j {Y} (y : K Y) X (x : K X) : part Y (U j) (X ⊓ G) ≤ t j * part Y (U j) X := by
    rw [part, part, excess_eq_rank_sub_rank_inf₂, exc]
    linarith [best j _ (K.sup (K.inf x y) (k j)), super (X ⊓ Y) (U j), rk_mono (show X ⊓ G ⊓ Y ≤ X ⊓ Y ⊓ G by order),
      rk_mono (show X ⊓ Y ⊓ U j ⊓ G ≤ X ⊓ G ⊓ Y ⊓ U j by order)]
  let s (τ : ℝ) n := ∑ j ∈ range n, (rk (U (j + 1)) - rk (U j)) * max (t j - τ) 0
  have sum {τ m} (b : Bound K G (θ * τ) m) n : θ * s τ n ≤ m ∧ (τ ≤ t n → θ * s τ n ≤ rk (U n ⊓ G) - θ * τ * rk (U n)) := by
    induction n with
    | zero => simpa [s, zero] using b ⊥ K.bot
    | succ n ih =>
      simp only [s, sum_range_succ] at ih ⊢
      obtain h | h := le_or_gt τ (t n)
      · have := best (n + 1) _ (k n)
        rw [next] at this; rw [max_eq_left (sub_nonneg.2 h)]
        exact ⟨by linarith [ih.2 h, b _ (k (n + 1))], fun _ => by linarith [ih.2 h]⟩
      · rw [max_eq_right (sub_nonpos.2 h.le)]; exact ⟨by simpa using ih.1, fun _ => by nlinarith [next n, t0 n]⟩
  have main n : rk (V ⊓ G ⊓ A ⊓ U n) - τ * rk (V ⊓ U n) ≤ rk A * ((1 - δ) * s τ n + δ * s (2 * τ) n) := by
    induction n with
    | zero => simp [s, zero]
    | succ n ih =>
      have h₁ := part_le rich cW a no d' (t0 n) (l n) (k _) (k _) (o _) (o _) og (thin n (k _)) kv
      have h₂ := (part_mono (inf_le_left (b := A))).trans (thin n (k (n + 1)) V kv)
      have h₃ : part (U (n + 1)) (U n) (V ⊓ G ⊓ A) ≤ rk A * (t n * (rk (U (n + 1)) - rk (U n))) := by
        refine (part_mono (show _ ≤ A ⊓ G by order)).trans ?_
        have r j := (On.indep_compl a ((On _).inf og (o j))).rk_inf
        simpa [part_eq (l n), inf_assoc, r, ← mul_sub] using mul_le_mul_of_nonneg_left (thin n (k (n + 1)) ⊤ K.top) (rk_nonneg A)
      suffices part (U (n + 1)) (U n) (V ⊓ G ⊓ A) - τ * part (U (n + 1)) (U n) V ≤
          rk A * (rk (U (n + 1)) - rk (U n)) * ((1 - δ) * max (t n - τ) 0 + δ * max (t n - 2 * τ) 0) by
        simp only [s, sum_range_succ, part_eq (l n)] at ih this ⊢; linarith
      refine le_of_mul_le_mul_left ?_ (t0 n)
      obtain x | x := le_total 0 (t n - 2 * τ)
      · rw [max_eq_left x, max_eq_left (by linarith)]; linear_combination τ * h₁ + mul_le_mul_of_nonneg_left h₃ x
      obtain y | y := le_total 0 (t n - τ)
      · rw [max_eq_right x, max_eq_left y]; linear_combination mul_le_mul_of_nonneg_left h₁ y + mul_le_mul_of_nonneg_left h₂ (neg_nonneg.2 x)
      · rw [max_eq_right x, max_eq_right y]
        exact mul_le_mul_of_nonneg_left (by nlinarith [show 0 ≤ part (U (n + 1)) (U n) V from exc_nonneg ..]) (t0 n).le
  obtain ⟨n, last⟩ := lim
  have := ((part_mono (inf_le_left (b := A))).trans (thin n K.top V kv)).trans (mul_le_mul_of_nonneg_right last (exc_nonneg ..))
  simp only [part_eq le_top, inf_top_eq] at this
  have fin : rk A * ((1 - δ) * s τ n + δ * s (2 * τ) n) ≤ rk A * ((1 - δ) * m + δ * m') / θ := by
    rw [le_div_iff₀ p, mul_assoc]; exact mul_le_mul_of_nonneg_left (by nlinarith [(sum b n).1, (sum b' n).1]) (rk_nonneg A)
  rw [← inf_assoc]; linarith [main n]

end GaussianFoundations.Motives.Recurrence
