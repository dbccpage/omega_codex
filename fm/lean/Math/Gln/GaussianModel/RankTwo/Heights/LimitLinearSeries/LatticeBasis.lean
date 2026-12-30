import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.ModuleEquivalence

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField
variable {K : Lin} [Tensor K] [ValuedField K] {α β ι κ : Type} [Finite ι] [Finite κ] {T : Set Site} {d e ε θ : ℝ}

theorem relImage_sup_le {L : Lin} {R : L.Sub (ι ⊕ κ)} {X : L.Sub ι} (l : X ≤ R.map .fst) (Y) : R.relImage (X ⊔ Y) ≤ R.relImage X ⊔ R.relImage Y := fun z m => by
  obtain ⟨_, m, r⟩ := mem_relImage.1 m
  obtain ⟨x, a, y, b, rfl⟩ := mem_sup.1 m
  obtain ⟨v, s⟩ := mem_map_fst.1 (l a)
  exact mem_sup.2 ⟨v, mem_relImage.2 ⟨x, a, s⟩, z - v, mem_relImage.2 ⟨y, b, by simpa using r.sub s⟩, by simp⟩

theorem relImage_inf_pad (Γ : K.Mod (ι ⊕ κ)) (Y : K.Mod ι) {C : K.Sub Unit} (a : Apart (sub C) Γ) :
    Γ.relImage (Y ⊓ (sub C).pow ι) ≤ Γ.relImage Y ⊓ (sub C).pow κ ⊔ Γ.relImage ⊥ := fun z m => by
  obtain ⟨x, ⟨y, c⟩, r⟩ := mem_relImage.1 m
  obtain ⟨v, s, c⟩ := mem_map_fst.1 ((map_inf_spectator .fst Γ a).ge ⟨mem_map_fst.2 ⟨z, r⟩, c⟩)
  exact mem_sup.2 ⟨v, ⟨mem_relImage.2 ⟨x, y, s⟩, mem_pow.2 fun k => mem_pow.1 c (.inr k)⟩, z - v, mem_relImage.2 ⟨_, by simp, r.sub s⟩, by simp⟩

theorem Nearly.lenLe_ball {Y Z : K.Mod Unit} (h : Nearly d e Y Z) (l : Y ≤ ball 0) (k : ball θ ≤ Z) (p : 0 ≤ θ := by positivity) : LenLe (d + θ * e) Y Z :=
  (h.lenLe (r := 1) (θ := θ) l (by simpa) (by simp [rk_nonneg])).mono

theorem Nearly.finsetSup {Y Z : α → K.Mod ι} (s : Finset α) (h : ∀ a, Nearly d e (Y a) (Z a)) : Nearly (s.card * d) (s.card * e) (s.sup Y) (s.sup Z) := by
  induction s using Finset.cons_induction with
  | empty => simpa using Nearly.refl _
  | cons a s _ k => rw [Finset.sup_cons, Finset.sup_cons]; exact ((h a).sup_sup k).mono (by simp; linarith) (by simp; linarith)

variable {n : ℕ}

def sumIn (L : K.Mod ι) (C : K.Sub Unit) (G : Fin n → K.Mod ι) : K.Mod ι := Finset.univ.sup fun j => L ⊓ G j ⊓ (sub C).pow ι

namespace FinModule

@[simps] def sums (y : FinModule K (Option (α × Fin n)) ι) (C : α → K.Sub Unit) : FinModule K (Option α) ι :=
  ⟨y.lattice, (·.elim (y.rel none) fun i => sumIn y.lattice (C i) (fun j => y.rel (some (i, j))) ⊔ y.rel none), y.unit⟩

theorem Matches.image_sums {y : FinModule K (Option (α × Fin n)) ι} {y' : FinModule K _ κ} {Γ} (h : Matches ε y y' Γ) {C : α → K.Sub Unit}
    (a : ∀ i, Apart (sub (C i)) Γ) (i) : LenLe ((2 * n + 1) * ε) (Γ.relImage ((y.sums C).rel i)) ((y'.sums C).rel i) := by
  obtain _ | i := i
  · exact (h.image none).mono (le_mul_of_one_le_left h.fst.nonneg (le_add_of_nonneg_left (by positivity)))
  have (s : Finset (Fin n)) : LenLe ((2 * s.card + 1) * ε) (Γ.relImage ((s.sup fun j => y.lattice ⊓ y.rel (i, j) ⊓ (sub (C i)).pow ι) ⊔ y.rel none))
      ((s.sup fun j => y'.lattice ⊓ y'.rel (i, j) ⊓ (sub (C i)).pow κ) ⊔ y'.rel none) := by
    induction s using Finset.cons_induction with
    | empty => simpa using h.image none
    | cons j s _ k =>
      rw [Finset.sup_cons, Finset.sup_cons, sup_assoc, sup_assoc]
      generalize (s.sup fun j => y.lattice ⊓ y.rel (i, j) ⊓ (sub (C i)).pow ι) ⊔ y.rel none = W at k
      have l := (((h.fst.of_le_left (X := y.lattice ⊓ y.rel (i, j) ⊓ (sub (C i)).pow ι) (inf_le_of_left_le inf_le_left)).inf_self.sup_right W).relImage Γ).trans_le
        (relImage_sup_le inf_le_right W)
      refine ((l.trans_le ?_).trans ((((h.image (i, j)).inf_left y'.lattice).inf_right _).sup_sup k)).mono (by rw [Finset.card_cons]; push_cast; linarith)
      refine sup_le ((relImage_mono le_rfl (inf_le_of_left_le (inf_le_inf_right _ inf_le_right))).trans ((relImage_inf_pad Γ _ (a i)).trans ?_)) le_sup_right
      rw [inf_of_le_right (h.relImage_le _)]; gcongr; exact bot_le
  simpa [sumIn] using this .univ

protected theorem Matches.sums {y : FinModule K (Option (α × Fin n)) ι} {y' : FinModule K _ κ} {Γ} (h : Matches ε y y' Γ) {C : α → K.Sub Unit}
    (c : ∀ i, On T (C i)) (o : ValuedField.Lies Tᶜ Γ) : Matches ((2 * n + 1) * ε) (y.sums C) (y'.sums C) Γ :=
  have l : ε ≤ (2 * n + 1) * ε := le_mul_of_one_le_left h.fst.nonneg (by simp)
  ⟨h.le, h.fst.mono l, h.snd.mono l, h.image_sums fun i => ⟨T, lies_sub.2 (c i), o⟩, fun i => by
    simpa only [relImage_relSymm] using h.symm.image_sums (fun i => ⟨T, lies_sub.2 (c i), Class.relSymm _ o⟩) i⟩

theorem matches_of_basis {Ξ : K.Sub (Unit ⊕ ι)} {L S : K.Mod ι} {J : β → K.Mod ι} (p : 0 < θ) (kills : twist θ L ≤ S) (le : ∀ b, S ≤ J b)
    (into : Nearly d e (ball 0) ((sub Ξ).relPreimage (L ⊔ S))) (inj : Nearly d e ((sub Ξ).relPreimage S) (ball θ))
    (zero : Nearly 0 e ((sub Ξ).relImage ⊥) S) (short : len L S ≤ θ * (1 + e)) (u v : ℝ) :
    Matches (2 * d * (1 + e) + 4 * θ * e) ⟨ball 0, fun b => (sub Ξ).relPreimage (J b) ⊔ ball θ, u⟩ ⟨L, J, v⟩ ((sub Ξ ⊔ (ball θ).prod S) ⊓ (ball 0).prod L) := by
  set Γ := (sub Ξ ⊔ (ball θ).prod S) ⊓ (ball 0).prod L
  have d0 := into.depth
  have := mul_nonneg p.le into.nonneg
  have := mul_nonneg d0 into.nonneg
  have im (Y) : Γ.relImage Y ≤ (sub Ξ).relImage (Y ⊔ ball θ) ⊔ S := (relImage_mono inf_le_left le_rfl).trans (relImage_sup_prod ..).le
  have pre {J} (l : S ≤ J) : Γ.relPreimage J ≤ (sub Ξ).relPreimage J ⊔ ball θ :=
    (relPreimage_mono inf_le_left le_rfl).trans (by rw [relPreimage_sup_prod, sup_of_le_left l])
  have l₁ (Y) : Γ.relPreimage Y ≤ ball 0 := fun _ m => let ⟨_, _, r⟩ := mem_relPreimage.1 m; (rel_prod.1 r.2).1
  have l₂ (Y) : Γ.relImage Y ≤ L := fun _ m => let ⟨_, _, r⟩ := mem_relImage.1 m; (rel_prod.1 r.2).2
  have b0 : (ball θ : K.Mod Unit) ≤ ball 0 := ball_le_ball p.le
  have dom : ball 0 ⊓ ((sub Ξ).relPreimage (L ⊔ S) ⊔ ball θ) ≤ Γ.map .fst := fun x ⟨a, m⟩ =>
    let ⟨z, m, r⟩ := mem_relPreimage.1 ((relPreimage_sup_prod ..).ge m); mem_map_fst.2 ⟨z, r, rel_prod.2 ⟨a, m⟩⟩
  have fst := ((into.trans_le le_sup_left).inf_self.trans_le dom).lenLe_ball le_rfl ((le_inf b0 le_sup_right).trans dom)
  have g : gens (Γ.relImage ⊤) S ≤ 1 + e := by
    have : Nearly 0 1 (⊤ : K.Mod Unit) ⊥ := ⟨le_rfl, ⊤, by simp⟩
    simpa [twist_zero] using (((this.relImage (sub Ξ)).trans zero).sup_self.of_le_left (by simpa [sup_comm] using im ⊤)).gens_le
  refine ⟨inf_le_right, fst.mono, ?_, fun b => ?_, fun b => (LenLe.of_le (pre (le b))).mono⟩
  · have w : L ≲ S := ⟨θ, kills⟩
    have s : L ⊓ S ≤ Γ.relImage ⊤ := fun x m => mem_relImage.2 ⟨0, trivial, le_sup_right (a := sub Ξ) (rel_prod.2 ⟨zero_mem _, m.2⟩), rel_prod.2 ⟨zero_mem _, m.1⟩⟩
    have l := l₂ ⊤
    have a := len_add s l (by within)
    rw [len_inf, inf_comm, len_inf_of_le l] at a
    rw [← relPreimage_top] at fst
    have := ((fst.trans ((LenLe.mk (l.trans_within w) le_rfl).relPreimage Γ |>.of_le_left
      (by simpa using inf_relPreimage_le Γ ⊤ ⊤))).trans ((inj.sup_self.of_le_left ((pre le_rfl).trans (sup_comm ..).le)).lenLe_ball (l₁ _) le_rfl)).le
    rw [len_ball_ball p.le] at this
    simp only [sub_zero, Nat.card_unique, Nat.cast_one, mul_one] at this
    rw [← relImage_top]
    exact ⟨(Within.rfl.inf w).trans_le s, by dsimp only; linarith⟩
  · have a : Nearly d e (ball θ) ((sub Ξ).relPreimage (J b)) := by
      simpa using (into.twist θ).trans_le (Z := (sub Ξ).relPreimage (J b)) (by
        rw [Hom.map_relPreimage, twist_sub, Hom.map_sup]; exact relPreimage_mono le_rfl ((sup_le kills (twist_le _ p.le)).trans (le b)))
    have := ((((a.sup_self.relImage (sub Ξ)).trans_le (relImage_relPreimage_le ..)).trans (zero.trans_le (le b)).sup_self).sup (.of_le (le b))).of_le_left
      (X := Γ.relImage ((sub Ξ).relPreimage (J b) ⊔ ball θ)) (by simpa using im ((sub Ξ).relPreimage (J b) ⊔ ball θ))
    exact (this.lenLe (θ := θ) (relImage_mono le_rfl le_top) (((twist θ).mono (l₂ _)).trans (kills.trans (le b))) ((gens_anti _ (le b)).trans g)).mono

end FinModule
end RankTwoForms.Heights
