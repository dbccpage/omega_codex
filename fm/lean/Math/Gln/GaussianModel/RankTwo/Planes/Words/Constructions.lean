import Gln.GaussianModel.RankTwo.Planes.Words.ShadowInclusions

noncomputable section
namespace RankTwoForms.Planes.Letters.WordConstruction
open GaussianFoundations Maass Lin.Sub
open scoped BigOperators
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {α : Type} {S J : Set Site} {s : Source L α}

variable (W) in
theorem exists_list (T ι : Type) [Fintype T] [Nonempty T] [Fintype ι] [Nonempty ι] (c : S.Countable ∧ J.Countable) (d : Disjoint S J) (A : ℝ) :
    ∃ (F : WordConstruction W (.lists W T S J ι A)) (j : ι × T ↪ F.T), ∀ x a t, (F.word x).flag (j (a, t)) = (x a).flag t := by
  obtain ⟨J', c', d', p, h⟩ := Word.exists_pad W T c d
  have m {l : ℝ} (z : 0 ≤ l) : l ≤ max A 1 * l := le_mul_of_one_le_left z (by simp)
  refine ⟨{
    T := (ι × Bool) × T, S, J := J', countable := ⟨c.1, c'⟩, disjoint := d', mass := 1 / 2, C := max A 1, mass_pos := by simp, C_pos := by simp
    word x := .join fun a => p (x a.1) a.2
    rk_eq x := by simp [Word.join, Fintype.sum_prod_type, (h _).1, (h _).2.1]; ring
    bounded k := .join fun a => ((h _).2.2 _).1 _ ⟨le_max_of_le_left (k _).1, fun V => le_max_of_le_left ((k _).2 V)⟩
    size {x l} k := .join fun a => ((h _).2.2 _).2.1 _ ?_
    close {x y V t} _ k := .join fun a => ((h _).2.2 _).2.2 _ _ _ ?_ }, ⟨fun a => ((a.1, true), a.2), fun _ _ => by grind⟩, fun x a t =>
      (Word.flag_join (fun a : ι × Bool => p (x a.1) a.2) (a, true) t).trans (by simp only [Word.flag, (h _).1])⟩
  · have := m (nonneg_of_mul_nonneg_right ((ht_nonneg (x a.1).bdl).trans (k _).1) (by positivity))
    exact ⟨(k _).1.trans (by gcongr), fun F V u v => ((k _).2 F V u v).trans this⟩
  · have := m ((abs_nonneg _).trans (k a.1).1)
    exact ⟨(k _).1.trans this, fun X o => ((k _).2 X o).trans this⟩

theorem exists_mul (F F' : WordConstruction W s) : ∃ (G : WordConstruction W s) (e : F.T × F'.T ≃ G.T) (g : Equiv.Perm Site),
    Disjoint F.S (g '' F'.S) ∧ G.mass = F.mass * F'.mass ∧ ∀ x t t', ∀ r > 0, ∀ r' > 0,
      (F.word x).flag t r ⊓ perm g ((F'.word x).flag t' r') ≤ (G.word x).flag (e (t, t')) (r * r') := by
  have c := F.countable.1.union F.countable.2
  obtain ⟨g, d⟩ := Site.exists_disjoint (F'.countable.1.union F'.countable.2) c
  rw [Set.image_union] at d
  have c' := And.intro (F'.countable.1.image g) (F'.countable.2.image g)
  have d' := (Set.disjoint_image_iff g.injective).2 F'.disjoint
  refine ⟨{
    T := F.T × F'.T, S := F.S ∪ g '' F'.S, J := F.J ∪ g '' F'.J, mass := F.mass * F'.mass, C := F.C + F'.C
    countable := ⟨F.countable.1.union c'.1, F.countable.2.union c'.2⟩
    disjoint := by simp only [Set.disjoint_union_left, Set.disjoint_union_right] at d ⊢; exact ⟨⟨F.disjoint, d.1.2.symm⟩, d.2.1, d'⟩
    word x := .mul d (F.word x) ((F'.word x).move g)
    mass_pos := mul_pos F.mass_pos F'.mass_pos
    C_pos := add_pos F.C_pos F'.C_pos
    rk_eq x := (rk_tens (On.indep (F.word x).on ((F'.word x).move g).on d)).trans (by simp [Word.move, F.rk_eq, F'.rk_eq]; ring)
    bounded k := (F.bounded k).mul d (F'.bounded k)
    size k := add_mul F.C .. ▸ (F.size k).mul d ((F'.size k).move g)
    close m k := add_mul F.C .. ▸ (F.close m k).mul d ((F'.close m k).move g) c (c'.1.union c'.2) }, .refl _, g, d.mono (by simp) (by simp), rfl,
      fun x t t' r p r' _ => ?_⟩
  rw [← Word.flag_move]; exact Word.flag_mul _ _ F.countable c' F.disjoint d' d p.le r' t t'

theorem exists_mean (F : WordConstruction W s) (H : Type) [Fintype H] [Nonempty H] : ∃ (G : WordConstruction W (s.families H)) (e : F.T ≃ G.T), G.mass = F.mass ∧
    ∀ x, ∀ r > 0, (∀ σ t, (F.word (x σ)).flag t (Fintype.card H * r) ≤ (G.word x).flag (e t) r) ∧ ∀ ε > 0,
      𝔼 t, exc ((G.word x).flag (e t) r) (Finset.univ.sup fun σ => (F.word (x σ)).flag t (ε * r)) ≤ ε * 𝔼 t, rk ((G.word x).flag (e t) r) := by
  obtain ⟨J, c, d, m, h⟩ := Word.exists_mean W F.T H F.countable F.disjoint
  refine ⟨{
    T := F.T, S := F.S, J, countable := ⟨F.countable.1, c⟩, disjoint := d, mass := F.mass, C := F.C, mass_pos := F.mass_pos, C_pos := F.C_pos
    word x := m (F.word <| x ·)
    rk_eq x := ?_
    bounded k := (h _).2.1 _ fun a => F.bounded (k a)
    size k := (h _).2.2.1 _ fun a => F.size (k a)
    close := fun v ⟨π, k⟩ => (h _).2.2.2 _ _ _ π fun a => F.close v (k a) }, .refl _, rfl,
      fun x r p => ⟨fun a t => Word.le_flag_mean (h (F.word <| x ·)).1 a t r, fun _ => Word.excess_flag_mean_le (h (F.word <| x ·)).1 p⟩⟩
  simpa [Word.sols_top, F.rk_eq, div_eq_iff, mul_comm] using (h (F.word <| x ·)).1 _ fun _ => Class.top _

end RankTwoForms.Planes.Letters.WordConstruction
