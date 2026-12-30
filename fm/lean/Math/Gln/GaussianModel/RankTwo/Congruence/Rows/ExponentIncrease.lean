import Gln.GaussianModel.RankTwo.Congruence.Rows.Witness
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Length

noncomputable section
namespace RankTwoForms.Congruence
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset

variable {K : Lin} [Tensor K] [ValuedField K] {P α : Type} {S T : Set Site} {M R X Y Z : K.Mod Unit} {a i κ : K.Sub Unit} {e θ : ℝ}

theorem len_mul_values (z : Lies Tᶜ Z) (ha : On Tᶜ a) (x : Lies T X) (y : Lies T Y) (k : On T κ) (b : Z ≲ ball 0) (w : X ≲ Y ⊔ sub κ) :
    len (Z * X) (Z * Y ⊔ sub (a ⊔ κ)) = exc (span Z) a * len X (Y ⊔ sub κ) := by
  rw [← fibreRank_sup_sub Z a, ← len_mul_right (Z ⊔ sub a) X (Y ⊔ sub κ), sup_sub_mul_sup_sub, len_inf_of_le, sup_mul_eq, len_sup_of_le]
  · exact le_sup_of_le_right (by rw [sub_mul_eq, sub_le_sub_iff_le]; exact inf_le_left.trans le_sup_left)
  · rw [← span_le_iff, span_mul]
    exact inf_le_inf (by simp) (by simpa using w.span_le)

theorem sum_len_le_len_sup (F : Finset α) {X D : α → K.Mod Unit} (x : ∀ l k, l ≠ k → X l ≤ D k) (y : ∀ l, Y ≤ D l) (w : ∀ l, X l ≲ Y) :
    ∑ l ∈ F, len (X l) (D l) ≤ len (F.sup X) Y := by
  induction F using Finset.cons_induction with
  | empty => simp
  | cons l F n ih =>
    rw [sum_cons, sup_cons, len_sup_eq _ _ _ (by simp [w])]
    exact add_le_add (len_mono_right _ (sup_le (Finset.sup_le fun k h => x k l (by grind)) (y l)) ((w l).trans_le le_sup_right)) ih

theorem exists_placed {U : Set Site} (s : S.Countable) (t : T.Countable) (u : U.Countable) (g : Equiv.Perm Site) (d : Disjoint T (g '' U))
    (Y : K.Mod Unit) : ∃ k : Equiv.Perm Site, (∀ x ∈ T, k x = x) ∧ (∀ x ∈ U ∩ Tᶜ, k x = g x) ∧ Lies (T ∪ g '' U ∪ Sᶜ) (move k Y) := by
  obtain ⟨k, k₁, k₂⟩ := Site.exists_glue₂ t (u.mono (Set.inter_subset_left (t := Tᶜ))) 1 g (by sites) (by simp; sites)
  obtain ⟨V, v, dv, y⟩ := exists_lies_union (T ∪ g '' U) (move k Y)
  obtain ⟨f, f₁, f₂⟩ := exists_copy (t.union (u.image g)) v s dv
  refine ⟨f * k, fun x h => by simp [k₁ x h, f₁ x (.inl h)], fun x h => by simp [k₂ x h, f₁ _ (.inr ⟨x, h.1, rfl⟩)], ?_⟩
  rw [move_mul]
  exact Lies.mono (Lies.copy y f₁) (Set.union_subset_union_right _ f₂.subset_compl_left)

namespace Witness
variable {A I : P → K.Sub Unit} (W : Witness M A I θ)

theorem gain_eq (e a i) : W.gain e a i = ∑ l, len (W.Z l) (W.without e l ⊔ sub (a ⊔ perm (W.copy l) i)) / e := by
  refine sum_congr rfl fun l _ => ?_
  rw [lattice, ← insert_erase (mem_univ l), sup_insert, sup_left_comm, len_sup_of_le (le_sup_left.trans le_sup_left)]

theorem span_le (l) : span (W.Z l) ≤ span M := by simpa using span.mono (W.le l)

theorem lattice_le (h : 0 ≤ θ) : W.lattice ≤ twist (-θ) M := sup_le (le_twist _ (by simpa)) (Finset.sup_le fun l _ => W.le l)

structure Rise (S T : Set Site) (e : ℝ) (Λ R Y L : K.Mod Unit) : Prop where
  le : L ≤ Λ * R
  ge : twist e (Λ * R) ≤ L
  inner {a i κ : K.Sub Unit} : On S a → (∀ l, On (W.copy l '' W.sites)ᶜ a) → On W.sites i → On Tᶜ i → On T κ →
    e * W.gain e a i * exc (span R) κ ≤ len (Λ * R) (L ⊔ sub (a ⊔ κ)) + W.length * (exc (span M) a * len Y (twist e R ⊔ sub (i ⊔ κ)))
  outer {a κ : K.Sub Unit} : On S a → (∀ l, On (W.copy l '' W.sites)ᶜ a) → On T κ →
    len (Λ * R) (L ⊔ sub (a ⊔ κ)) ≤ W.length * (exc (span M) a * len R (Y ⊔ twist e R ⊔ sub κ))
  base : M * R ≤ L

set_option maxHeartbeats 600000 in
theorem exists_rise (b : M ≲ ball 0) (s : S.Countable) (t : T.Countable) (d : Disjoint S T) (m : Lies S M) :
    ∃ Λ, (∃ g : Equiv.Perm Site, (∀ x ∈ S, g x = x) ∧ move g W.lattice = Λ) ∧ Lies Tᶜ Λ ∧ M ≤ Λ ∧ (0 ≤ θ → Λ ≤ twist (-θ) M) ∧
      ∀ e R Y, 0 < e → Lies T R → R ≲ ball 0 → Y ≤ R → ∃ L, W.Rise S T e Λ R Y L := by
  obtain ⟨V, v, hV⟩ := exists_lies_family W.Z
  obtain ⟨g, gs, gt⟩ := exists_perm_disjoint s (v.union (Set.countable_iUnion fun l => W.countable.image (W.copy l))) t d.symm
  simp only [Set.image_union, Set.image_iUnion, Set.disjoint_union_right, Set.disjoint_iUnion_right] at gt
  obtain ⟨gv, gc⟩ := gt
  have gm := Lies.fixed m gs
  obtain ⟨Z, hZ⟩ : ∃ Z : _ → K.Mod Unit, ∀ l, move g (W.Z l) = Z l := ⟨_, fun _ => rfl⟩
  have z (l) : Lies (g '' V) (Z l) := hZ l ▸ Lies.image (hV l) g
  have zc (l) : Lies (g '' (W.copy l '' W.sites)ᶜ) (Z l) := hZ l ▸ Lies.image (W.lies l) g
  have off (l e) : Lies Tᶜ (M ⊔ (univ.erase l).sup Z ⊔ twist e (Z l)) :=
    Class.sup _ (Class.sup _ (by sites) (by sites)) (by have := z l; sites)
  have zm (l) : Z l ≲ M := by simpa [hZ, gm] using (W.le l).within.move g
  have hΛ : move g W.lattice = M ⊔ univ.sup Z := by simp [lattice, gm, hZ, Function.comp_def]
  refine ⟨M ⊔ univ.sup Z, ⟨g, gs, hΛ⟩, by sites, le_sup_left, fun h => by simpa [hΛ, gm] using (move g).mono (W.lattice_le h),
    fun e R Y he r br y => ?_⟩
  choose k k₁ k₂ k₃ using fun l => exists_placed (s.union (v.image g)) t W.countable (g * W.copy l)
    (by rw [Equiv.Perm.coe_mul, Set.image_comp]; exact gc l) (Y ⊔ twist e R)
  simp only [Equiv.Perm.coe_mul, Set.image_comp] at k₃
  have kr (l) := Lies.fixed r (k₁ l)
  obtain ⟨X, hX⟩ : ∃ X : _ → K.Mod Unit, ∀ l, move (k l) (Y ⊔ twist e R) = X l := ⟨_, fun _ => rfl⟩
  simp only [hX] at k₃
  have xl (l) : X l ≤ R := by rw [← hX]; exact ((move _).mono (sup_le y (twist_le _ he.le))).trans (kr l).le
  have xg (l) : twist e R ≤ X l := by simp [← hX, kr]
  have zl (l) : Z l * X l ≤ Z l * R := by have := k₃ l; have := z l; have := zc l; exact mul_le_mul_of_apart le_rfl (xl l)
  have zg (l) : twist e (Z l * R) ≤ Z l * X l := by
    have := k₃ l; have := z l; have := zc l
    rw [← mul_twist]; exact mul_le_mul_of_apart le_rfl (xg l)
  have E : (M ⊔ univ.sup Z) * R = M * R ⊔ univ.sup fun l => Z l * R := by rw [sup_mul_eq, finsetSup_mul]
  set L := M * R ⊔ univ.sup fun l => Z l * X l
  have zL (l) : Z l * X l ≤ L := le_sup_of_le_right (le_sup (f := fun l => Z l * X l) (mem_univ l))
  have w (B l) : Z l * R ≲ L ⊔ B := ⟨e, (zg l).trans ((zL l).trans le_sup_left)⟩
  refine ⟨L, ?_, ?_, fun {a i κ} as ac hi it hκ => ?_, fun {a κ} as ac hκ => ?_, le_sup_left⟩ <;> rw [E]
  · exact sup_le_sup_left (sup_mono_fun fun l _ => zl l) _
  · rw [Hom.map_sup, Hom.map_finsetSup]
    exact sup_le_sup (twist_le _ he.le) (sup_mono_fun fun l _ => zg l)
  · let B (l) := M ⊔ (univ.erase l).sup Z ⊔ twist e (Z l)
    let C (l) := B l * R ⊔ sub (a ⊔ (perm (k l) i ⊔ κ))
    have hB (l) : Lies Tᶜ (B l) := off l e
    have step (l) : len (W.Z l) (W.without e l ⊔ sub (a ⊔ perm (W.copy l) i)) * exc (span R) κ ≤
        len (Z l * R) (Z l * X l ⊔ C l) + exc (span M) a * len Y (twist e R ⊔ sub (i ⊔ κ)) := by
      have := k₃ l; have := z l; have := zc l; have := gc l; have := hB l; have := xl l; have := zl l
      have ga := On.fixed as gs
      have : On (g '' (W.copy l '' W.sites)ᶜ) a := ga ▸ On.image (ac l) g
      have ki : perm (k l) i = perm g (perm (W.copy l) i) := by rw [On.congr (On.inter hi it) (k₂ l), perm_mul]
      have : On (g '' (W.copy l '' W.sites)) (perm (k l) i) := ki ▸ On.image (On.image hi _) g
      have zb : twist e (Z l) ≤ B l := le_sup_right
      have c : Z l * twist e R ≤ B l * R := by rw [mul_twist, ← twist_mul]; exact mul_le_mul_of_apart zb le_rfl
      have c' : Z l * R ≲ Z l * twist e R := by simp
      have h₁ : len (W.Z l) (W.without e l ⊔ sub (a ⊔ perm (W.copy l) i)) = len (Z l) (B l ⊔ sub (a ⊔ perm (k l) i)) := by
        rw [← len_move g]; simp [without, B, gm, hZ, ga, ki, Function.comp_def]
      have h₂ : len Y (twist e R ⊔ sub (i ⊔ κ)) = len (X l) (twist e R ⊔ sub (perm (k l) i ⊔ κ)) := by
        rw [← len_sup_of_le (W := twist e R) le_sup_left, ← len_move (k l), hX]; simp [kr, On.fixed hκ (k₁ l)]
      clear ki
      rw [h₁, mul_comm, ← len_mul_values (T := Tᶜ) (by sites) (by sites) (by sites) (by sites) (by sites) br (by within), mul_comm R, mul_comm R,
        sup_comm κ, sup_assoc a, len_eq_of_le_left (zl l) _, h₂]
      grw [← (zm l).span_le]
      · rw [← len_mul_values (by sites) (by sites) (k₃ l) (by sites) (by sites) ((zm l).trans b) (by within)]
        exact add_le_add le_rfl (len_mono_right _ (sup_le_sup_right c _))
      all_goals exact len_nonneg _ _
    have := sum_le_sum fun l (_ : l ∈ univ) => step l
    rw [gain_eq, ← sum_div, mul_div_cancel₀ _ he.ne', sum_mul]
    refine this.trans ?_
    rw [sum_add_distrib]
    refine add_le_add ((sum_len_le_len_sup _ (fun l j n => ?_) (fun l => ?_) (w (sub (a ⊔ κ)))).trans_eq ?_) (by simp)
    · have := z l; have := hB j
      exact le_sup_of_le_right (le_sup_of_le_left (mul_le_mul_of_apart (I' := B j) (le_sup_of_le_left (le_sup_of_le_right (le_sup (by simpa)))) le_rfl))
    · have := hB l
      have h {N} (n : Lies Tᶜ N) (h : N ≤ B l) : N * R ≤ Z l * X l ⊔ C l := le_sup_of_le_right (le_sup_of_le_left (mul_le_mul_of_apart h le_rfl))
      refine sup_le (sup_le (h (by sites) (le_sup_left.trans le_sup_left)) (Finset.sup_le fun j _ => ?_))
        (le_sup_of_le_right (le_sup_of_le_right (sub.mono (sup_le_sup_left le_sup_right _))))
      obtain rfl | n := eq_or_ne j l
      exacts [le_sup_left, (zl j).trans (h (by sites) (le_sup_of_le_left (le_sup_of_le_right (le_sup (by simpa)))))]
    · rw [sup_comm (M * R), len_sup_of_le (le_sup_left.trans le_sup_left)]
  · rw [sup_comm (M * R), len_sup_of_le (le_sup_left.trans le_sup_left)]
    refine (len_finsetSup_le _ _ _ fun l _ => w _ l).trans ((sum_le_card_nsmul _ _ (exc (span M) a * len R (Y ⊔ twist e R ⊔ sub κ))
      fun l _ => ?_).trans (by simp))
    have := k₃ l; have := z l; have := zc l; have := xg l; have := zg l
    have : On (g '' (W.copy l '' W.sites)ᶜ) a := On.fixed as gs ▸ On.image (ac l) g
    rw [← len_move (k l) R, Hom.map_sup (move (k l)), hX, kr, move_sub, On.fixed hκ (k₁ l)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (excess_mono₃ (zm l).span_le le_rfl) (len_nonneg _ _))
    rw [← len_mul_values (by sites) (by sites) (by sites) (k₃ l) (by sites) ((zm l).trans b) (by within)]
    exact len_mono_right _ (sup_le_sup_right (zL l) _)

end Witness
end RankTwoForms.Congruence
