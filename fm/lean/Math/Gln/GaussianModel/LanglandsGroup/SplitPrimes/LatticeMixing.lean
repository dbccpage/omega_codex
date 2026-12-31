import Gln.GaussianModel.LanglandsGroup.SplitPrimes.HeightLowerBound
import Gln.GaussianModel.LanglandsGroup.Lattice.Main
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Basic

namespace LanglandsGroupTheory.Split
open GaussianFoundations GaussianFoundations.Sheaf Maass Finset
open GaussianFoundations.Probe (Separate)

variable {L : Lin} [World L] {ι α β I : Type} [Finite ι] [Fintype α] [Fintype β] [Fintype I] {V : L.Div} {J J' : α → L.Div}

theorem excessLength_le_add (p : 0 ≤ V) (X X' Y : L.Sub ι) : excessLength V X Y ≤ excessLength V X' Y + ddeg V * exc X X' := by
  rw [excessLength_eq_red p, excessLength_eq_red p, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith [excess_triangle₄ (red V X) (red V X') (red V Y), (red V).excess_spec_le X X']) (divisor_degree_nonneg p)

theorem excessLength_neutral (p : 0 ≤ V) {X Y : L.Sub ι} (x : Neutral X) (y : Neutral Y) : excessLength V X Y = ddeg V * exc X Y := by
  rw [excessLength_eq_red p, exc, ← red_sup x y, Spec.rk_eq, Spec.rk_eq, exc]

theorem latDeg_super {Y : α → L.Sub ι} {X A : L.Sub ι} (y : ∀ k, Bdl (Y k)) (s : Separate J) (x : Bdl X) (a : Bdl A) :
    latDeg Y J X + latDeg Y J A ≤ latDeg Y J (X ⊔ A) + latDeg Y J (X ⊓ A) := by
  rw [latDeg_eq y s x, latDeg_eq y s a, latDeg_eq y s (Bdl.sup x a), latDeg_eq y s (Bdl.inf x a), sheaf_inf x a, inf_inf_distrib_right]
  have top : sat (latSheaf Y J) = ⊤ := by simp [latSheaf, sat_ideal, show (⊤ : L.Sub Unit).pow ι = ⊤ by ext; simp]
  have := height_anti (F := sheaf X ⊓ latSheaf Y J ⊔ sheaf A ⊓ latSheaf Y J) (G := sheaf (X ⊔ A) ⊓ latSheaf Y J)
    (sup_le (inf_le_inf_right _ (sheaf_mono (Bdl.sup x a) le_sup_left)) (inf_le_inf_right _ (sheaf_mono (Bdl.sup x a) le_sup_right)))
    (by simp only [Hom.map_inf, Hom.map_sup, top, sat_sheaf x, sat_sheaf a, sat_sheaf (Bdl.sup x a), inf_top_eq, le_rfl])
  linarith [height_sup_add_inf (sheaf X ⊓ latSheaf Y J) (sheaf A ⊓ latSheaf Y J)]

theorem separate_of_le (s : Separate J) (p : ∀ k, 0 ≤ J' k) (l : ∀ k, J' k ≤ J k) : Separate J' :=
  ⟨p, fun i j n => le_antisymm ((divisor_degree_mono (inf_le_inf (l i) (l j))).trans (s.inf n).le) (divisor_degree_nonneg (le_inf (p i) (p j)))⟩

variable {Q : Partition L β} (q : Q.In Neutral)

theorem excess_sup_event (s : Finset β) (p : β → Prop) [DecidablePred p] : exc (s.sup Q) (event Q p) = ∑ a ∈ s, if p a then 0 else rk (Q a) := by
  classical
  rw [exc, event_eq, ← sup_union, Q.rk_sup, Q.rk_sup, ← sdiff_union_self_eq_union, sum_union sdiff_disjoint, add_sub_cancel_right, sdiff_eq_filter,
    sum_filter]
  simp

include q

theorem neutral_event (p : β → Prop) : Neutral (event Q p) := Neutral.finsetSup fun a _ => q a

theorem hasSummandSlopeBoundsCost_diagonal (p : α → β → Prop) [∀ k a, Decidable (p k a)] (sep : Separate J) :
    HasSummandSlopeBoundsCost Q Bdl (-latDeg (fun k => event Q (p k)) J ·) fun a => ∑ k, if p k a then 0 else ddeg (J k) := by
  classical
  refine ⟨fun a => (q a).1, ?_, fun {s a X} n x l => ?_⟩
  · simp [latDeg, excessLength_neutral (sep.nonneg _) Neutral.bot (neutral_event q _), excess_eq_zero₂.2 bot_le]
  have neutral (s : Finset β) : Neutral (s.sup Q) := Neutral.finsetSup fun a _ => q a
  have h₁ := latDeg_super (fun k => (neutral_event q (p k)).1) sep x (neutral s).1
  have h₂ k : excessLength (J k) (s.sup Q) (event Q (p k)) + (if p k a then 0 else ddeg (J k)) * exc X (s.sup Q) ≤
      excessLength (J k) (X ⊔ s.sup Q) (event Q (p k)) := by
    split_ifs with m
    · simpa [excess_eq_zero₂.2 le_sup_right] using excessLength_le_add (sep.nonneg k) (s.sup Q) (X ⊔ s.sup Q) (event Q (p k))
    have h := excessLength_le_add (sep.nonneg k) ((insert a s).sup Q) (X ⊔ s.sup Q) (event Q (p k))
    rw [excessLength_neutral (sep.nonneg k) (neutral _) (neutral_event q _), excess_sup_event] at h ⊢
    rw [excess_of_ge₂ (by rw [sup_insert]; exact sup_le l le_sup_right), Q.rk_sup, sum_insert n, sum_insert n, ite_eq_right m] at h
    rw [exc, Q.rk_sup]; linarith
  replace h₂ := sum_le_sum fun k (_ : k ∈ univ) => h₂ k
  rw [sum_add_distrib, ← sum_mul] at h₂
  simp only [latDeg] at h₁ ⊢
  linarith [(neutral s).2, ht_nonneg (Bdl.sup x (neutral s).1)]

variable (Q) in
noncomputable def against (sign : β → I → Bool) (k : I × Bool) : L.Sub Unit := event Q (sign · k.1 ≠ k.2)

theorem latDeg_add_le {sign : β → I → Bool} {Δ Δ' : I × Bool → L.Div} {d ρ κ : ℝ} {c : β → ℝ} {X : L.Sub Unit} (sep : Separate (Δ ⊔ Δ'))
    (p : ∀ k, 0 ≤ Δ k) (p' : ∀ k, 0 ≤ Δ' k) (e : ∀ k, ddeg (Δ k) = d) (e' : ∀ k, ddeg (Δ' k) = d) (inf : ∀ k, ddeg (Δ k ⊓ Δ' k) = (1 - ρ) * d)
    (σ : I → Bool) (k : 0 ≤ κ) (hc : ∀ a, κ * c a = ρ * d * ∑ i, if sign a i = σ i then 1 else -1) (x : Bdl X) :
    latDeg (against Q sign) Δ X + latDeg (against Q sign) Δ' X + 2 * (Fintype.card I * d) * rk X +
      κ * ∫ τ, rk X - rk (X ⊓ event Q (τ < c ·)) - rk (X ⊓ event Q (c · ≤ τ)) ≤ 0 := by
  have sup k : ddeg (Δ k ⊔ Δ' k) = (1 + ρ) * d := by
    have := congrArg ddeg (inf_add_sup (Δ k) (Δ' k))
    rw [map_add, map_add, inf, e, e'] at this; linarith
  let mix (σ : I → Bool) (k : I × Bool) := if k.2 = σ k.1 then Δ k ⊔ Δ' k else Δ k ⊓ Δ' k
  have H σ : HasSummandSlopeBoundsCost Q Bdl (-latDeg (against Q sign) (mix σ) ·) fun a => Fintype.card I * d + ρ * d * ∑ i, if sign a i = σ i then 1 else -1 := by
    convert hasSummandSlopeBoundsCost_diagonal q (fun (k : I × Bool) a => sign a k.1 ≠ k.2) (separate_of_le (J' := mix σ) sep ?_ ?_) using 2 with _ a
    · rfl
    · simp only [Fintype.sum_prod_type, ite_not, sum_ite_eq, mem_univ, ite_true]
      rw [mul_sum, ← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [mix]; split_ifs <;> simp only [sup, inf] <;> ring
    · intro k; simp only [mix]; split_ifs; exacts [le_sup_of_le_left (p k), le_inf (p k) (p' k)]
    · intro k; simp only [mix]; split_ifs; exacts [le_rfl, inf_le_sup]
  have h := HasSummandSlopeBoundsCost.width_le (Q := Q) (c := c) (R := Fintype.card I * d) (by simpa only [hc] using H σ)
    (h' := (-latDeg (against Q sign) (mix (!σ ·)) ·)) (by
      convert H (!σ ·) using 3 with a
      rw [mul_neg, hc, ← mul_neg, ← sum_neg_distrib]; congr 2; ext i
      cases sign a i <;> cases σ i <;> simp) k x
  have : ∑ k, (excessLength (mix σ k) X (against Q sign k) + excessLength (mix (!σ ·) k) X (against Q sign k)) =
      ∑ k, (excessLength (Δ k) X (against Q sign k) + excessLength (Δ' k) X (against Q sign k)) := sum_congr rfl fun k _ => by
    rw [← excessLength_sup_add_inf (Δ k)]
    by_cases e : k.2 = σ k.1 <;> simp [mix, Bool.eq_not, e, add_comm]
  simp only [sum_add_distrib, latDeg] at this h ⊢
  linarith

end LanglandsGroupTheory.Split
