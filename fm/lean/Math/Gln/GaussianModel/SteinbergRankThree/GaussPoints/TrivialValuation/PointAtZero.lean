import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Primes.RealExponentField.Field
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Primes.RealExponentField.LeadingTerms

noncomputable section
namespace SteinbergRankThree.Gauss.Trivial
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Function Primes.Numbers
open Maass.Adic (Scalars)
open Maass.Reduction.ValuationRanks.Valuations (HasValue)

variable {k F : Lin} [Tensor k] [Tensor F] {ι κ α β : Type} [Finite ι] [Finite κ] [Fintype α] [Fintype β]

theorem lead_one (e : α → ℝ) (Y : k.Sub (α × ι)) : lead (SitedFieldEmbedding.id k).toPoint 1 e Y = lowest e Y := congrArg (lowest e) (by ext; simp)

theorem lowest_le {Y : k.Sub (α × ι)} {Z} (d : β → ℝ) (h : α → β) (l : Y.map (push h) ≤ Z) : lowest (fun a => d (h a)) Y ≤ lowest d Z := by
  simp only [← lead_one]; exact (lead_push ..).trans (lead_mono _ _ l)

variable [Complete k] (j : SitedFieldEmbedding k F) (t : AddChar ℝ (Scalars F))

def atZero (A : F.Sub ι) : k.Sub ι := ⨆ P : {P : Primes.Numbers.Poly k ι // P.val j t ≤ A}, lowest P.1.e P.1.Y

variable {j t} (P : Primes.Numbers.Poly k ι) {A B : F.Sub ι}

theorem le_atZero (l : P.val j t ≤ A) : lowest P.e P.Y ≤ atZero j t A := le_iSup_of_le ⟨P, l⟩ le_rfl

theorem atZero_mono (l : A ≤ B) : atZero j t A ≤ atZero j t B := iSup_le fun P => le_atZero _ (P.2.trans l)

theorem map_atZero_le (f : Mat ι κ) (A) : (atZero j t A).map f ≤ atZero j t (A.map f) := map_le_iff.2 <| iSup_le fun P => map_le_iff.1 <|
  le_trans (by simp only [← lead_one]; apply lead_each) (le_atZero (P.1.map f) (by simpa using map_mono f P.2))

theorem mem_atZero (e : ι → ℝ) {X : k.Sub ι} (y) (m : y ∈ X) (p : ∀ i, 0 ≤ e i) :
    (fun i => if e i = 0 then y i else 0) ∈ atZero j t ((Poly.of e X).val j t) := by
  classical
  let := Fintype.ofFinite ι
  exact le_atZero _ le_rfl ((mem_lowest (e := e)).2 ⟨_, Lin.Sub.mem_map.2 ⟨y, m, rfl⟩, by simp [(p _).not_gt], by simp⟩)

variable (h : Rational j t)
include h

omit [Complete k] in
theorem rk_lowest_le : rk (lowest P.e P.Y) ≤ rk (P.val j t) := le_of_windows P.e (rk_nonneg _) fun v => by
  refine le_trans ?_ (h.rk_span P.Y v)
  rw [← sum_rk_lowest v.d_inj]
  refine le_trans ?_ (Finset.sum_le_univ_sum_of_nonneg (s := .map ⟨v.base, fun a b e => v.r_inj (by simp [← v.d_base, e])⟩ .univ) fun _ => rk_nonneg _)
  rw [Finset.sum_map, ← nsmul_eq_mul]; refine Finset.card_nsmul_le_sum _ _ _ fun g m => rk_mono ?_
  have := lowest_le (v.d · - v.r g) (v.shift g) (Finset.le_sup (f := fun g => P.Y.map (push (v.shift g))) m)
  simp only [v.d_shift, add_sub_cancel_left] at this; rwa [← v.d_base] at this

theorem rk_atZero : rk (atZero j t (P.val j t)) = rk (P.val j t) := by
  have : Nonempty {Q : Primes.Numbers.Poly k ι // Q.val j t ≤ P.val j t} := ⟨P, le_rfl⟩
  refine le_antisymm (rk_iSup_le (fun P Q => ⟨⟨P.1.sup Q, by simp [P.2, Q.2]⟩, lowest_le (P.1.sup Q).e .inl le_sup_left,
    lowest_le (P.1.sup Q).e .inr le_sup_right⟩) fun Q => (rk_lowest_le _ h).trans (rk_mono Q.2))
    (le_of_windows P.e (rk_nonneg _) fun v => (h.le_rk P.Y v).trans ?_)
  rw [← sum_rk_lowest v.d_inj, ← nsmul_eq_mul]; simp only [sub_eq_neg_add]
  exact Finset.sum_le_card_nsmul _ _ _ fun b _ => rk_mono (le_atZero ⟨_, _⟩ ((value_shift ..).trans (value_span ..)))

theorem perm_atZero (g) : perm g (atZero j t (P.val j t)) = atZero j t ((P.move (perm g) 1).val j t) := by
  refine eq_of_le_of_rk_le (((perm g).map_iSup _).trans_le (iSup_le fun Q => ?_)) (by rw [Emb.rk_eq, rk_atZero _ h, rk_atZero _ h]; simp)
  rw [map_lowest (perm g).toHom _ one_pos]; exact le_atZero (Q.1.move (perm g) 1) (by simpa using Q.2)

theorem exists_origin : ∃ z : Galois.Point F k, (∀ {ι : Type} [Finite ι] (X : k.Sub ι), z (j X) = X) ∧
    ∀ {s}, 0 < s → HasValue z.toSpec (Scalars.val (t s)) 0 := by
  obtain ⟨z, e⟩ := h.exists_point (fun P => atZero j t (P.val j t)) (rk_atZero · h) (fun _ _ => sup_le (atZero_mono (by simp)) (atZero_mono (by simp)))
    (by simp [map_atZero_le]) fun P g => (perm_atZero P h g).symm
  refine ⟨z, fun X => .symm (eq_of_le_of_rk_le (fun y m => ?_) (by simp)), fun {s} p => .of_ge fun u => ?_⟩
  · rw [← Poly.val_const j t, e]; simpa [-Poly.val_of] using mem_atZero (j := j) (t := t) 0 y m (by simp)
  have := mem_atZero (j := j) (t := t) (Sum.elim 0 fun _ => s) (X := (1 : k.Map Unit Unit).graph) (Sum.elim u u) (Lin.Map.mem_graph.2 rfl) (by simp [p.le])
  rw [← e, Poly.val_number] at this; unfold Lin.Sub.Rel; convert this using 1; ext (_ | _) <;> simp [p.ne']

end SteinbergRankThree.Gauss.Trivial
