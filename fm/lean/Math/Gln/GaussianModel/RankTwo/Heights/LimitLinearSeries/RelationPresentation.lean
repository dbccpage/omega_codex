import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.GeneralGenerators
import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.LatticeBasis
import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.DirectSumInvariance

noncomputable section
namespace RankTwoForms.Heights.Limit
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField FinModule
variable {E K : Lin} [Tensor E] [Complete E] [Tensor K] [ValuedField K] {α ι : Type} [Finite ι] {T : Set Site} {c d d' e e' x v θ : ℝ} {n : ℕ}

theorem nearly_sumIn {L L' : K.Mod ι} {G G' : Fin n → K.Mod ι} (C) (l : Nearly d e L L') (g : ∀ j, Nearly d' e' (G j) (G' j)) :
    Nearly (n * (d + d')) (n * (e + e')) (sumIn L C G) (sumIn L' C G') := by
  simpa [sumIn] using Nearly.finsetSup .univ fun j => (l.inf_inf (g j)).inf_right ((sub C).pow ι)

theorem sumIn_left (μ : Type) [Finite μ] (L : K.Mod ι) (C) (G : Fin n → K.Mod ι) : (sumIn L C G).left μ = sumIn (L.left μ) C fun j => (G j).left μ := by
  unfold sumIn
  induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
  | empty => ext; simp [funext_iff]
  | cons j s _ k => rw [Finset.sup_cons, Finset.sup_cons, left_sup, k, left_inf, left_inf]; congr 2; ext; simp

theorem gens_left (μ : Type) [Finite μ] (Y Z : K.Mod ι) : gens (Y.left μ) (Z.left μ) = Nat.card μ * gens Y Z :=
  tendsto_nhds_unique (tendsto_gens ..) <| ((tendsto_gens Y Z).const_mul _).congr fun t => by rw [Lax.map_left, ← left_sup, len_left _ _, mul_div_assoc]

def relOf (θ : ℝ) (L S : K.Mod ι) (H : α → Fin n → K.Mod ι) (C : α → K.Sub Unit) (i : Option α) : K.Mod ι :=
  i.elim S fun i => sumIn L (C i) (fun j => twist θ (H i j) ⊔ S) ⊔ S

theorem relOf_left (μ : Type) [Finite μ] (L S : K.Mod ι) (H : α → Fin n → K.Mod ι) (C i) :
    (relOf θ L S H C i).left μ = relOf θ (L.left μ) (S.left μ) (fun i j => (H i j).left μ) C i := by
  cases i <;> simp only [relOf, Option.elim, Lax.map_left, left_sup, sumIn_left]

structure Ready (T : Set Site) (θ e x v : ℝ) (D G S : K.Mod ι) (H : α → Fin n → K.Mod ι) (C : α → K.Sub Unit) (y : FinModule K (Option α) ι) : Prop where
  off : ValuedField.Lies Tᶜ y.lattice
  off' : ValuedField.Lies Tᶜ S
  kills : twist θ y.lattice ≤ S
  span : span D ≤ span G
  top : Nearly (θ * e) (v * e) (D ⊓ G) (y.lattice ⊔ S)
  core : Nearly 0 (v * e) (sub (core D)) S
  big : v * (1 - e) ≤ gens D G
  short : LenLe (v * (θ * (1 + e))) y.lattice S
  small : Nearly (θ * e) (v * e) S (twist θ G)
  small' (i j) : Nearly (θ * e) (v * e) S (twist θ (H i j))
  sound (i) : LenLe (v * (θ * x)) (y.lattice ⊓ relOf θ y.lattice S H C i) (y.rel i)
  complete (i) : LenLe (v * (θ * x)) (y.lattice ⊓ y.rel i) (relOf θ y.lattice S H C i)

theorem Ready.left {D G S : K.Mod ι} {H : α → Fin n → K.Mod ι} {C y} (h : Ready T θ e x v D G S H C y) (μ : Type) [Finite μ] :
    Ready T θ e x (Nat.card μ * v) (D.left μ) (G.left μ) (S.left μ) (fun i j => (H i j).left μ) C (y.left μ) where
  off := Class.left _ h.off
  off' := Class.left _ h.off'
  kills := by rw [left_lattice, Lax.map_left]; exact fun _ m => mem_left.2 fun k => h.kills (mem_left.1 m k)
  span := by rw [Lax.map_left, Lax.map_left]; exact fun _ m => mem_left.2 fun k => h.span (mem_left.1 m k)
  top := by simpa only [left_inf, left_sup, mul_assoc, left_lattice] using h.top.left μ
  core := by simpa only [Lax.map_left, mul_assoc] using h.core.left μ
  big := by rw [gens_left, mul_assoc]; grw [h.big]
  short := by rw [mul_assoc]; exact h.short.left μ
  small := by simpa only [Lax.map_left, mul_assoc] using h.small.left μ
  small' i j := by simpa only [Lax.map_left, mul_assoc] using (h.small' i j).left μ
  sound i := by simpa only [mul_assoc, left_rel, left_lattice, left_inf, relOf_left] using (h.sound i).left μ
  complete i := by simpa only [mul_assoc, left_rel, left_lattice, left_inf, relOf_left] using (h.complete i).left μ

namespace Family
variable (F : Family E K) {D G : MainLog → K.Mod ι} {H : α → Fin n → MainLog → K.Mod ι} {P : MainLog → K.Mod Unit} {C : α → E.Sub Unit}

theorem exists_matches (cT : T.Countable) (t : θ ∈ Set.Ioc 0 1) (p : e ∈ Set.Ioc 0 1) (x0 : 0 ≤ x) (hD : F.IsBoundedRelationImage c Tᶜ D) (hG : F.IsBoundedRelationImage c Tᶜ G)
    (hH : ∀ i j, F.IsBoundedRelationImage c .univ (H i j)) (hP : F.IsBoundedRelationImage c .univ P) (hC : ∀ i, F.Costs c (C i) ∧ On T (C i)) :
    ∃ Φ : α → E.Sub (Unit ⊕ Unit), (∀ i, F.Costs (6 * n * c) (Φ i)) ∧ ∀ u k S y w, Ready T θ e x 1 (twist k (D u)) (G u) S (H · · u) (F.emb u <| C ·) y →
      Nearly (θ * e) e (twist θ (P u)) (ball 0) → Nearly (θ * e) e (ball 0) (twist θ (P u)) →
      ∃ Γ, ValuedField.Lies Tᶜ Γ ∧ Matches (θ * (140 * (n + 1) * e + x)) (presented θ w fun i => F.emb u (Option.elim i ⊥ Φ)) y Γ := by
  obtain ⟨⟨t, t₁⟩, p, p₁⟩ := And.intro t p
  have te : θ * e ≤ e := mul_le_of_le_one_left p.le t₁
  have tp := mul_pos t p
  obtain ⟨Ξ, cΞ, oΞ, hΞ⟩ := F.exists_limit hD hG cT tp
  have np : 0 ≤ n * (θ * e) := by positivity
  have w (i) : F.IsBoundedRelationImage (6 * n * c) ∅ᶜ fun u => sumIn (P u) (F.emb u (C i)) fun j => (sub (F.emb u Ξ)).relPreimage (H i j u) ⊔ ball 0 :=
    ((F.isBoundedRelationImage_finsetSup .univ fun j => (hP.inf (((hH i j).relPreimage cΞ (on_univ _)).sup F.relationLattice_ball_zero)).inf (F.relationLattice_sub_emb (hC i).1 (on_univ _))).mono
      (by simp; linarith) (by simp)).congr fun u => by simp [sumIn]
  choose Φ cΦ _ hΦ using fun i => F.exists_generators (w i) (F.relationLattice_sub_emb (F.of_neutral (Class.bot _)) (Class.bot _)) Set.countable_empty p
  refine ⟨Φ, cΦ, fun u k S y w h q₁ q₂ => ?_⟩
  obtain ⟨off, off', kills, sp, top, co, big, short, small, small', sound, complete⟩ := h
  simp only [one_mul] at top co big short small small' sound complete
  obtain ⟨l₁, l₂, l₃⟩ := hΞ u k e p.le (by simpa using sp) big
  replace oΞ := (F.emb u).on oΞ
  replace hΦ (i) := hΦ i u
  generalize F.emb u Ξ = X at *
  have inj : Nearly (2 * (θ * e)) (5 * e) ((sub X).relPreimage S) (ball θ) := by
    have := l₂.twist θ
    simp only [Hom.map_relPreimage, twist_sub, twist_ball, add_zero] at this
    exact ((small.relPreimage _).trans this).mono
  have zero : Nearly 0 (8 * e) ((sub X).relImage ⊥) S := by
    have := l₃.rankModulo_core_le_of_nearly
    simpa using ((Nearly.nearly_zero_excess (core ((sub X).relImage (ball 0))) _).trans co).mono (d' := 0) (e' := 8 * e)
  have m := (matches_of_basis (J := fun b : Option (α × Fin n) => b.elim S fun b => twist θ (H b.1 b.2 u) ⊔ S) t kills (Option.rec le_rfl fun _ => le_sup_right)
    (((l₁.inf_self.trans_le (inf_relPreimage_le ..)).trans (((l₃.inf_right _).trans top).relPreimage _)).mono (d' := 2 * (θ * e)) (e' := 8 * e))
    inj.mono zero (by linarith [short.le]) 0 0).sums (fun i => (F.emb u).on (hC i).2) (by sites)
  have near (i) := And.intro ((hΦ i).2.1.twist θ) (((hΦ i).2.2.2 ((gens_le_rk ..).trans (by simpa using rk_le_card (ι := Unit) _))).twist θ)
  have tw (i) : twist θ (sumIn (P u) (F.emb u (C i)) fun j => (sub X).relPreimage (H i j u) ⊔ ball 0) =
      sumIn (twist θ (P u)) (F.emb u (C i)) fun j => (sub X).relPreimage (twist θ (H i j u)) ⊔ ball θ := by simp [sumIn]
  simp only [tw, Hom.map_relImage, twist_sub, twist_ball, add_zero, Lax.map_bot, sup_bot_eq] at near
  have z : LenLe (θ * x) y.lattice y.lattice := (LenLe.of_le le_rfl).mono (by positivity)
  have b : LenLe ((4 * n + 9) * (θ * e)) (ball 0 : K.Mod Unit) (ball 0) := (LenLe.of_le le_rfl).mono
  refine ⟨_, ?_, ((Matches.trans (matches_of_near (y := presented θ w _) (y' := sums _ _) (by exact b) (by exact b) ?_ ?_) m).trans
    (matches_of_near (by exact z) (by exact z) (by exact sound) (by exact complete))).mono ?_⟩
  · exact Class.relComp _ (Class.inf _ (Class.relOfMat _) (Class.prod _ off off)) (Class.relComp _ (by sites) (Class.inf _ (Class.relOfMat _) (by simp)))
  · rintro (_ | i)
    · exact (LenLe.of_le (inf_le_of_right_le (sup_le_sup_right (by simp [relImage]) _))).mono
    · refine (((((near i).1.trans (nearly_sumIn _ q₁ fun j => .of_le ?_)).sup_sup (.of_le le_sup_right)).of_le_left inf_le_right).lenLe_ball inf_le_left
        (le_sup_of_le_right le_sup_right)).mono
      exact sup_le_sup_right (relPreimage_mono le_rfl le_sup_left) _
  · rintro (_ | i)
    · exact ((((inj.sup (.refl _)).trans_le le_sup_right).of_le_left inf_le_right).lenLe_ball inf_le_left le_sup_right).mono
    · exact (((((nearly_sumIn _ q₂ fun j => ((small' i j).sup_self.relPreimage _).sup_right _).trans (near i).2).sup_sup (inj.sup (.refl _))).of_le_left
        inf_le_right).lenLe_ball inf_le_left le_sup_right).mono
  · nlinarith [mul_le_of_le_one_right np p₁, mul_le_of_le_one_right tp.le p₁]

theorem exists_alike [Countable α] {m : ℕ} (r : m * v = 1) (cT : T.Countable) (t : θ ∈ Set.Ioc 0 1) (p : e ∈ Set.Ioc 0 1) (x0 : 0 ≤ x) (hD : F.IsBoundedRelationImage (v * c) Tᶜ D)
    (hG : F.IsBoundedRelationImage (v * c) Tᶜ G) (hH : ∀ i j, F.IsBoundedRelationImage (v * c) .univ (H i j)) (hP : F.IsBoundedRelationImage c .univ P) (hC : ∀ i, F.Costs c (C i) ∧ On T (C i)) :
    ∃ Φ : α → E.Sub (Unit ⊕ Unit), (∀ i, F.Costs (6 * n * c) (Φ i)) ∧ ∀ u k S y, Ready T θ e x v (twist k (D u)) (G u) S (H · · u) (F.emb u <| C ·) y →
      Nearly (θ * e) e (twist θ (P u)) (ball 0) → Nearly (θ * e) e (ball 0) (twist θ (P u)) → 0 < y.unit →
      Alike T (θ * (140 * (n + 1) * e + x) * (v / y.unit)) (presented θ (v / y.unit) fun i => F.emb u (Option.elim i ⊥ Φ)) y := by
  have : NeZero m := ⟨fun z => by simp [z] at r⟩
  have v0 : v ≠ 0 := right_ne_zero_of_mul_eq_one r
  have k {S G} (h : F.IsBoundedRelationImage (v * c) S (ι := ι) G) : F.IsBoundedRelationImage c S fun u => (G u).left (Fin m) := by simpa [← mul_assoc, r] using h.left (Fin m)
  refine (F.exists_matches cT t p x0 (k hD) (k hG) (fun i j => k (hH i j)) hP hC).imp fun Φ h => ⟨h.1, fun u k S y g a b q => ?_⟩
  obtain ⟨Γ, o, h⟩ := h.2 u k (S.left (Fin m)) (y.left (Fin m)) (v / y.unit) (by simpa [r] using g.left (Fin m)) a b
  have i : (v / y.unit)⁻¹ = m * y.unit := by field_simp; linarith
  have : (0 : ℝ) < m := by simpa using NeZero.pos m
  exact ((h.alike (ε' := θ * (140 * (n + 1) * e + x) * (v / y.unit)) o (by rw [presented_unit, i]; positivity) (by simpa using i)
    (by rw [presented_unit, mul_inv_cancel_right₀ (by positivity)])).trans (alike_left cT g.off q _) cT).mono (by simp)

end Family
end RankTwoForms.Heights.Limit
