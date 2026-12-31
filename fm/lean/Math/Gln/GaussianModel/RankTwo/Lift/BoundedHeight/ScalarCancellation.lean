import Gln.GaussianModel.RankTwo.Lift.BoundedHeight.Defs
import Gln.GaussianModel.RankTwo.Lift.Basic.AmbientMonoid
import Gln.GaussianModel.RankTwo.Heights.Sections.ScalarCancellation
import Gln.GaussianModel.RankTwo.Points.Values.ExistenceUniqueness

noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations hiding Apart
open GaussianFoundations.Galois Maass Lin.Sub ValuedField Heights.Sections

variable {K : Lin} [Tensor K] [ValuedField K] {T T' R R' : Set Site} {Z Z' : K.Sub Unit} {d d' : K.Mod Unit → K.Mod Unit}

theorem len_twist_sup_sub (X : K.Mod Unit) (Z : K.Sub Unit) {θ} (p : 0 ≤ θ) (b : X ≲ ball 0 := by within) : len X (twist θ X ⊔ sub Z) = θ * exc (span X) Z := by
  simpa [twist_zero, len_ball_ball p] using len_mul_target (ball 0) (ball θ) X ⊥ Z

namespace IsDown

protected theorem id : IsDown (⊥ : K.Sub Unit) ∅ ∅ id :=
  ⟨by simp, by simp, by simp [rk_bot], monotone_id, rfl, by simp, by simp, by simp, by simp, by simp [rk_bot]⟩

variable (h : IsDown Z T R d)
include h

theorem off (Y) (y : Lies (T ∪ R)ᶜ Y := by sites) : d Y = Y := by simpa [h.one, twist_zero] using h.mul Y (ball 0)

theorem lies_of {U X} (x : Lies U X) (l : T ∪ R ⊆ U) : Lies U (d X) := Lies.mono (h.lies x) (Set.union_subset le_rfl l)

theorem le_off {X Y} (l : X ≤ Y) (y : Lies (T ∪ R)ᶜ Y := by sites) : d X ≤ Y := (h.mono l).trans (h.off Y).le

theorem sup_kernel (X) (x : Lies Rᶜ X := by sites) : d (X ⊔ sub Z) = d X := by simpa [h.off ⊤] using h.inf ⊤ X

theorem len_off (X Y) (w : X ≲ Y ⊔ sub Z := by within) (x : Lies Rᶜ X := by sites) (y : Lies (T ∪ R)ᶜ Y := by sites) :
    len (d X) Y = len X (Y ⊔ sub Z) / (1 - rk Z) := by rw [← h.len_eq X Y, h.off Y]

theorem rk_eq (X) (b : X ≤ ball 0) (x : Lies Rᶜ X := by sites) : rk (span (d X)) = exc (span X) Z / (1 - rk Z) := by
  have e : d (twist 1 X) = twist 1 (d X) := by simpa using h.mul (ball 1) X
  have := h.len_eq X (twist 1 X)
  rwa [e, len_twist_self _ zero_le_one (h.le_off b).within, len_twist_sup_sub X Z zero_le_one, one_mul, one_mul] at this

protected theorem comp (k : IsDown Z' T' R' d') (a : Disjoint (T ∪ R) (T' ∪ R')) : IsDown (Z ⊔ Z') (T ∪ T') (R ∪ R') fun X => d' (d X) := by
  have := h.disjoint; have := k.disjoint; have := h.on_sites; have := k.on_sites
  have r : 1 - rk (Z ⊔ Z') = (1 - rk Z) * (1 - rk Z') := by
    linarith [rk_sup_add_inf Z Z', (show Indep Z Z' by sites).rk_inf]
  have o {X} (x : Lies (R ∪ R')ᶜ X) : Lies R'ᶜ (d X) := h.lies_of (by sites) (by sites)
  refine ⟨by sites, by sites, r ▸ mul_pos h.pos k.pos, k.mono.comp h.mono, by rw [h.one, k.one], fun x => Lies.mono (k.lies (h.lies x)) (by sites), ?_,
    fun X Y x y => by rw [h.sup X Y, k.sup _ _ (o x) (o y)], fun X Y x y => ?_, fun X Y w x y => ?_⟩
  · rintro Y X y ⟨U, u, x⟩
    rw [h.mul Y X, k.mul Y _ (by sites) (by sites [h.lies x])]
  · rw [Hom.map_sup, ← sup_assoc, sup_right_comm, h.inf X (Y ⊔ sub Z'), h.sup Y (sub Z'), h.off (sub Z'), k.inf _ _ (o x) (o y)]
  · rw [Hom.map_sup, ← sup_assoc, sup_right_comm] at w ⊢
    have e : d (Y ⊔ sub Z') = d Y ⊔ sub Z' := by rw [h.sup Y (sub Z'), h.off (sub Z')]
    rw [r, ← div_div, ← h.len_eq X (Y ⊔ sub Z'), e]
    refine k.len_eq _ _ (w.imp fun t l => ?_) (o x) (o y)
    rw [← e, ← h.sup_kernel (Y ⊔ sub Z'), ← ball_mul_eq, ← h.mul (ball t) X]
    exact h.mono (by simpa)

end IsDown

theorem exists_perm_image (t : T.Countable) (c : T'.Countable) (i : R.Infinite) (a : Disjoint T R) :
    ∃ g : Equiv.Perm Site, (∀ s ∈ T, g s = s) ∧ g '' (T' \ T) ⊆ R := by
  classical
  obtain ⟨n, inj⟩ := Set.countable_iff_exists_injOn.1 c
  have m (n) := (i.natEmbedding _ n).2
  have k {a b} (h : (i.natEmbedding _ a).1 = i.natEmbedding _ b) : a = b := (i.natEmbedding _).injective (Subtype.ext h)
  obtain ⟨g, h⟩ := Site.exists_extend (t.union c) (f := fun s => if s ∈ T then s else i.natEmbedding _ (n s)) fun s _ s' _ h => by
    have := m (n s); have := m (n s'); have := @k (n s) (n s'); have := fun a b => @inj s a s' b; grind
  exact ⟨g, fun s m => by simpa [m] using h s (.inl m), by rintro _ ⟨s, x, rfl⟩; have := h s (.inr x.1); have := m (n s); grind⟩

omit [Tensor K] [ValuedField K] in
theorem exists_infinite (t : T.Countable) : ∃ R : Set Site, R.Countable ∧ R.Infinite ∧ Disjoint T R :=
  let ⟨u, i, n⟩ := Site.exists_new ℕ t
  ⟨.range u, Set.countable_range u, Set.infinite_range_of_injective i, by grind⟩

theorem exists_isDown (t : T.Countable) (z : On T Z) (r : rk Z < 1) (i : R.Infinite) (a : Disjoint T R) : ∃ d, IsDown Z T R d := by
  obtain ⟨c, -, e⟩ := exists_integral_cancel t z r t
  obtain ⟨g, f, o⟩ := exists_perm_image t c.countable i a
  rw [c.disjoint.sdiff_eq_right] at o
  obtain ⟨c, o, e⟩ : ∃ c : Cancel T Z ⊤, c.new ⊆ R ∧ lower c (ball 0) = ball 0 :=
    ⟨c.copy g (Set.EqOn.image_eq_self f) (On.fixed z f) (by simp), o, by
      change (sub ((perm g).onMap c.ψ).graph).relPreimage (pow (Fin c.n) _) = _
      rw [← Hom.map_graph]
      simpa [lower, -Hom.map_graph, On.fixed z f, move_sub] using congr(move g $e)⟩
  exact ⟨lower c, a, z, sub_pos.2 r, fun _ _ => lower_mono c, e, fun x => Lies.mono (lies_lower c x) (by sites), fun _ _ _ _ => lower_mul c,
    fun _ _ _ _ => lower_sup c, fun _ _ _ _ => by rw [lower_inf c le_sup_right, lower_sup_kernel], fun _ _ _ _ _ => len_lower c⟩

end RankTwoForms.Lift
