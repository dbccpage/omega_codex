import Gln.GaussianModel.RankTwo.SecondReduction.Series.ValuedEmbeddings.ValuedSubfields
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.CountableParts
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.ReducedTests

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField Equiv

variable {K K' L : Lin} [Tensor K] [ValuedField K] [Tensor K'] [ValuedField K'] [Tensor L] {ι κ G J : Type} [Finite ι] [Finite κ]
  {s : G → Type} [∀ g, Finite (s g)] {A : ∀ g, K.Sub (s g)} {A' : ∀ g, K'.Sub (s g)}

theorem ValuedField.map_lat_sigma [Fintype G] (f : ∀ g, Mat (s g) κ) (A : ∀ g, K.Sub (s g)) :
    (lat (.sigma A)).map (∑ g, (f g).comp (.pull (Sigma.mk g))) = Finset.univ.sup fun g => (lat (A g)).map (f g) := by
  classical
  have e (x : _ → (Data.lin K).M) (T : Finset G) : (∑ g ∈ T, (f g).comp (.pull (Sigma.mk g))).app x = ∑ g ∈ T, (f g).app fun i => x ⟨g, i⟩ := by
    induction T using Finset.cons_induction <;> simp [*, Function.comp_def]
  have m (x) : x ∈ lat (.sigma A) ↔ ∀ g, (fun i => x ⟨g, i⟩) ∈ lat (A g) := by rw [lat, ← sigma_ball]; simp [-sigma_ball, lat, forall_and]
  refine le_antisymm (map_le_iff.2 fun x h => ?_) (Finset.sup_le fun g _ => map_le_iff.2 fun x h => ?_) <;> rw [Lin.Sub.mem_comap]
  · rw [e]; exact sum_mem fun g u => Finset.le_sup (α := K.Mod κ) u (Lin.Sub.mem_map.2 ⟨_, (m x).1 h g, rfl⟩)
  refine Lin.Sub.mem_map.2 ⟨fun i => Pi.single (M := fun g => s g → _) g x i.1 i.2, (m _).2 fun k => ?_, ?_⟩
  · obtain rfl | n := eq_or_ne k g <;> simp [*]; all_goals exact zero_mem _
  · rw [e, Finset.sum_eq_single g (fun k _ n => by simp [n]) (by simp)]; simp

variable (J s κ) in
abbrev BlockTest := Finset (J × Σ g, Mat (s g) κ)

namespace BlockTest
variable (T : BlockTest κ J s) (p : G → J → Perm Site)

def value (t : Tests L) (θ : ℝ) (A : ∀ g, L.Sub (s g)) : ℝ :=
  t θ (∑ a : T, a.1.2.2.comp (.pull fun i => ⟨a, i⟩)) (blockOf A (fun a : T => p a.1.2.1 a.1.1) (·.1.2.1))

def range (A : ∀ g, K.Sub (s g)) : K.Mod κ := T.sup fun a => (lat (perm (p a.2.1 a.1) (A a.2.1))).map a.2.2

theorem value_eq (θ) (A : ∀ g, K.Sub (s g)) : T.value p (.of K) θ A = len (T.range p A) (ball θ) / θ := by
  rw [range, ← Finset.sup_attach, ← Finset.univ_eq_attach, ← map_lat_sigma]; rfl

open Classical in
def after (f : Mat κ ι) : BlockTest ι J s := T.image fun a => (a.1, ⟨a.2.1, f.comp a.2.2⟩)

theorem range_after (f : Mat κ ι) (A : ∀ g, K.Sub (s g)) : (T.after f).range p A = (T.range p A).map f := by
  classical
  rw [range, range, after, Finset.sup_image, Finset.apply_sup_eq_sup_comp (Lin.Sub.map f) (by simp [Lin.Sub.map_sup]) (by simp)]
  congr 1; ext; simp

variable (A A') in
def Agree : Prop := ∀ n (T : BlockTest (Fin n) J s) (θ : ℚ), 0 < θ → T.value p (.of K') θ A' = T.value p (.of K) θ A

variable {p} in
theorem Agree.len_eq (h : Agree A A' p) (T : BlockTest κ J s) (θ) : len (T.range p A') (ball θ) = len (T.range p A) (ball θ) := by
  have l {K : Lin} [Tensor K] [ValuedField K] (A : ∀ g, K.Sub (s g)) : T.range p A ≤ ball 0 := Finset.sup_le fun _ _ => map_le_ball _ (lat_le_ball _)
  refine (Rat.denseRange_cast (𝕜 := ℝ)).induction_on θ (isClosed_eq ?_ ?_) fun θ => ?_
  iterate 2 exact continuous_len continuous_const (by unfold ball; fun_prop) (within_ball (l _))
  obtain n | q := le_or_gt θ 0
  · rw [len_of_le ((l _).trans (ball_le_ball (mod_cast n))), len_of_le ((l _).trans (ball_le_ball (mod_cast n)))]
  have e {K : Lin} [Tensor K] [ValuedField K] (A : ∀ g, K.Sub (s g)) :
      len ((T.after (.pull (Finite.equivFin κ).symm)).range p A) (ball θ) = len (T.range p A) (ball θ) := by
    rw [range_after, len_map _ _ _ (within_ball (map_le_ball _ (l A)) _)]; exact congrArg _ (ball_reindex ..)
  simpa [value_eq, e, q.ne'] using h _ (T.after (.pull (Finite.equivFin κ).symm)) θ q

end BlockTest

def ValuedField.Twists (A : ∀ g, K.Sub (s g)) : Prop := ∀ t : ℚ, 0 ≤ t → ∃ g, ∃ f : Mat (s g) Unit, (lat (A g)).map f = ball t

theorem BlockTest.Agree.exists_isValued (h : Agree A A' fun _ => id) (tw : Twists A) : ∃ σ : PartialFieldEmb (.gen A) K', σ.IsValued ∧ ∀ g, σ (A g) = A' g := by
  classical
  let R {ι : Type} [Finite ι] (M : K.Mod ι) (M' : K'.Mod ι) := ∃ T : BlockTest ι (Perm Site) s, T.range (fun _ => id) A = M ∧ T.range (fun _ => id) A' = M'
  have gen (g) : R (lat (A g)) (lat (A' g)) := ⟨{(1, ⟨g, 1⟩)}, by simp [range]⟩
  have map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {M M'} : R M M' → R (M.map f) (M'.map f) := fun ⟨T, e⟩ => ⟨T.after f, by simp [range_after, e]⟩
  have sup {ι : Type} [Finite ι] {M N : K.Mod ι} {M' N'} : R M M' → R N N' → R (M ⊔ N) (M' ⊔ N') := by
    rintro ⟨T, rfl, rfl⟩ ⟨U, rfl, rfl⟩; exact ⟨T ∪ U, Finset.sup_union, Finset.sup_union⟩
  have same ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) ⦃X X'⦄ (r : R (lat X) (lat X')) (θ : ℝ) (_ : θ > 0) : test θ f X' = test θ f X := by
    obtain ⟨T, a, b⟩ := map f r; rw [test, test, ← a, ← b, h.len_eq]
  let b : Pairing K K' := ⟨fun X X' => R (lat X) (lat X'), fun {ι} _ => by
    obtain ⟨g, f, e⟩ := tw 0 le_rfl
    have r := map f (gen g)
    rw [e, map_lat_eq_ball e (by simp) (same f (gen g))] at r
    simpa using rel_polyball (R := R (ι := ι)) ⟨∅, rfl, rfl⟩ sup fun _ f => map f r,
    fun {ι κ} _ _ _ _ _ _ x y => by
      have e : Mat.inl.comp .fst + Mat.inr.comp .snd = (1 : Mat (ι ⊕ κ) (ι ⊕ κ)) := by ext x (_ | _) <;> simp
      simpa [← map_lat_prod, e] using sup (map .inl x) (map .inr y)⟩
  obtain ⟨F, σ, v, e⟩ := b.exists_isValued (fun _ _ u _ _ ⟨T, a, b⟩ => ⟨T.image fun a => (u * a.1, a.2), by
    rw [← move_lat, ← move_lat, ← a, ← b]; simp [range, Function.comp_def, perm_mul]⟩) same fun t p =>
      have ⟨g, f, e⟩ := tw t p.le; ⟨_, _, _, _, f, gen g, e⟩
  exact ⟨σ.restrict (SubField.gen_le.2 fun g => (e (gen g)).1), v.restrict _, fun g => (e (gen g)).2⟩

theorem exists_isValued (tw : Twists A) (h : ∀ ⦃α : Type⦄ [Finite α] (p : α → Perm Site) (g : α → G) (n) (f : Mat _ (Fin n)), ∀ θ > 0,
    test θ f (blockOf A' p g) = test θ f (blockOf A p g)) : ∃ σ : PartialFieldEmb (.gen A) K', σ.IsValued ∧ ∀ g, σ (A g) = A' g :=
  BlockTest.Agree.exists_isValued (fun _ T θ p => h (α := T) _ _ _ _ θ (mod_cast p)) tw

theorem exists_valued_emb_of_countable_copies {S : G → Set Site} (f : ∀ g, (S g).Finite) {R : Set Site} (c : R.Countable) : ∃ p : G → ℕ ⊕ Bool → Perm Site,
    ∀ {K K' : Lin} [Tensor K] [ValuedField K] [Tensor K'] [ValuedField K'] {s : G → Type} [∀ g, Finite (s g)] {A : ∀ g, K.Sub (s g)} {A' : ∀ g, K'.Sub (s g)},
      (∀ g, On (S g) (A g)) → (∀ g, On R (A' g)) → Twists A → BlockTest.Agree A A' p → ∃ σ : PartialFieldEmb (.gen A) K', σ.IsValued ∧ ∀ g, σ (A g) = A' g := by
  classical
  obtain ⟨V, v, i, -⟩ := exists_infinite_off c
  choose p _ all using fun g => exists_positions (f g) v i
  choose w fix d using fun g => exists_copy (f g).countable (c.mono (Set.sdiff_subset (t := S g))) c Set.disjoint_sdiff_right
  refine ⟨fun g => Sum.elim (p g) (cond · (w g) 1), fun {K K'} _ _ _ _ s _ A A' o r tw h => BlockTest.Agree.exists_isValued (fun n T θ _ => ?_) tw⟩
  have o' (g) : On (S g) (A' g) := by
    refine On.of_copy (On.mono (r g) (by simp)) (fix g) ((d g).mono_left Set.sdiff_subset)
      (eq_of_le_of_rk_le (lat_le_lat_iff.1 (le_of_forall_le_sup_ball fun θ => le_of_len (by within) ?_)) (by simp))
    have a := h.len_eq (κ := s g) {(.inr true, ⟨g, 1⟩), (.inr false, ⟨g, 1⟩)} θ; have b := h.len_eq (κ := s g) {(.inr false, ⟨g, 1⟩)} θ
    simp [BlockTest.range, On.fixed (o g) (fix g)] at a b
    rw [len_sup_eq ..] at a; linarith
  obtain ⟨u, -, l⟩ := exists_perm_into Set.countable_empty (T.countable_toSet.biUnion fun a _ => (f a.2.1).countable.image a.1) i (Set.empty_disjoint _)
  choose! k e using fun a (m : a ∈ T) => all a.2.1 (u * a.1) <| by
    rintro _ ⟨x, h, rfl⟩; simpa using l ⟨_, Set.mem_biUnion m ⟨x, h, rfl⟩, rfl⟩
  let U : BlockTest (Fin n) (ℕ ⊕ Bool) s := T.image fun a => (.inl (k a), a.2)
  have e {K : Lin} [Tensor K] [ValuedField K] {A : ∀ g, K.Sub (s g)} (o : ∀ g, On (S g) (A g)) :
      U.range (fun g => Sum.elim (p g) (cond · (w g) 1)) A = move u (T.range (fun _ => id) A) := by
    simp only [BlockTest.range, U, Finset.sup_image, Hom.map_finsetSup]
    exact Finset.sup_congr rfl fun a m => by simp [On.congr (o _) (e a m), perm_mul]
  rw [T.value_eq, T.value_eq, ← len_move u, ← e o', move_ball, h.len_eq, e o, ← move_ball u, len_move, move_ball]

end RankTwoForms
