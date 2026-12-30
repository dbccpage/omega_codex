import Gln.GaussianModel.FormsAsCovers.Period.Divisors.PlacesOverShtukas
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Volume.Transfer

namespace FormsAsCovers.Period.Over

open Grand Grand.Place Grand.Toric
open Chow (of)

variable {E E' : Type} [AddCommGroup E] [AddCommGroup E'] {m : ℕ} {Y : Numbers E m} {D N : Val E → ℝ} {g g' : E' →+ E}

variable (Y) in
def nulls : AddSubmonoid (Val E → ℝ) where
  carrier := {D | IsNull Y D}
  zero_mem' := ⟨.zero, le_rfl, by simp⟩
  add_mem' a b := ⟨a.1.add b.1, add_nonneg a.2 b.2, fun x => by rw [Chow.of_add a.1 b.1, add_mul, map_add, a.3, b.3, add_zero]⟩

theorem IsNull.num_le (z : IsNull Y N) {D D'} (a : IsToric D) (b : IsToric D') (l : D ≤ D' + N) {x} (n : x ∈ nef E) : Y.num (of D * x) ≤ Y.num (of D' * x) := by
  simpa only [Chow.of_add b z.1, add_mul, map_add, z.3, add_zero] using num_mono Y a (b.add z.1) l n

variable [Module ℚ E]

variable (Y) in
def trivialUnits : Submodule ℚ E where
  carrier := {v | ∃ N ∈ nulls Y, ∀ G : Val E, |G v| ≤ N G}
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  add_mem' := fun ⟨_, a, x⟩ ⟨_, b, y⟩ => ⟨_, add_mem a b, fun G => by grw [map_add, abs_add_le, x, y]; rfl⟩
  smul_mem' q _ := fun ⟨N, a, x⟩ => ⟨_, nsmul_mem a ⌈|(q : ℝ)|⌉₊, fun G => by
    rw [Val.map_rat, abs_mul, Pi.smul_apply, nsmul_eq_mul]; exact mul_le_mul (Nat.le_ceil _) (x G) (abs_nonneg _) (Nat.cast_nonneg _)⟩

theorem mem_trivialUnits {v} (h : ∀ Q, IsPolytope Q → Volume.vol Y (Q + seg v) = Volume.vol Y Q) : v ∈ trivialUnits Y := by
  have z := Powers.Vol.num_eq_zero Y (seg_nonneg v) fun d e H p => ⟨0, .zero, by
    subst e
    have eq := (div_left_inj' (by positivity)).1 (h H p)
    have u := (Under.left (of_mem_nef p) (of_mem_nef (isPolytope_seg v))).pow d
    rw [Chow.of_add p.toric (isToric_seg v), pow_succ', pow_succ', add_mul, map_add] at eq
    rw [add_zero]; linarith [u.le' Y p, u.le Y (seg_nonneg v)]⟩
  have neg : of (seg (-v)) = of (seg v) := by
    rw [show seg (-v) = seg v - fun G => G v by ext; simp [seg]; grind, Chow.of_sub (isToric_seg v) (isToric_unit v)]; simp
  exact ⟨seg v + seg (-v), add_mem ⟨isToric_seg _, seg_nonneg _, z⟩ ⟨isToric_seg _, seg_nonneg _, neg ▸ z⟩, fun G => by simp [seg]⟩

theorem comap_congr (h : ∀ v, g v - g' v ∈ trivialUnits Y) : Y.comap g = Y.comap g' := by
  suffices ∀ g g' : E' →+ E, (∀ v, g v - g' v ∈ trivialUnits Y) → ∀ (k) (P : Fin k → _), (∀ i, IsPolytope (P i)) → ∀ s : Finset _, ∀ x ∈ nef E,
      Y.num (Chow.map g (∏ i ∈ s, of (P i)) * x) ≤ Y.num (Chow.map g' (∏ i ∈ s, of (P i)) * x) from Numbers.ext <| Chow.linearMap_ext fun k P p => by
    simpa only [mul_one, Numbers.comap_num] using (this g g' h k P p .univ 1 (one_mem _)).antisymm (this g' g (sub_mem_comm_iff.1 <| h ·) k P p .univ 1 (one_mem _))
  intro g g' h k P p s
  choose N null le using h
  have one {P x} (p : IsPolytope P) (n : x ∈ nef E) : Y.num (Chow.map g (of P) * x) ≤ Y.num (Chow.map g' (of P) * x) := by
    rw [Chow.map_of _ p.toric, Chow.map_of _ p.toric]
    have ⟨s, ne, e⟩ := p
    refine IsNull.num_le (sum_mem (S := nulls Y) (t := s) fun v _ => null v) (p.comp g).toric (p.comp g').toric (fun G => ?_) n
    simp only [e, Pi.add_apply, Finset.sum_apply]
    refine Finset.sup'_le _ _ fun v m => le_trans ?_ (add_le_add (Finset.le_sup' _ m) (Finset.single_le_sum (fun v _ => (null v).2 G) m))
    exact sub_le_iff_le_add'.1 (map_sub G (g v) (g' v) ▸ le_of_abs_le (le v G))
  have mem (g : E' →+ E) (i) : Chow.map g (of (P i)) ∈ nef E := Chow.map_of g (p i).toric ▸ of_mem_nef ((p i).comp g)
  refine s.induction (by simp) fun i s ne l x n => ?_
  simp only [Finset.prod_insert ne, map_mul, mul_assoc]
  grw [one (p i) (mul_mem (map_prod (Chow.map g) _ s ▸ prod_mem fun i _ => mem g i) n), mul_left_comm, l _ (mul_mem (mem g' i) n), mul_left_comm]

theorem exists_retraction [Module ℚ E'] (inj : Function.Injective g) (onto : ∀ v, ∃ φ, v - g φ ∈ trivialUnits Y) :
    ∃ r : E →+ E', (∀ φ, r (g φ) = φ) ∧ (Y.comap g).comap r = Y := by
  obtain ⟨r, back⟩ := g.toRatLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  obtain ⟨s, forth⟩ := ((trivialUnits Y).mkQ ∘ₗ g.toRatLinearMap).exists_rightInverse_of_surjective <| LinearMap.range_eq_top.2 <|
    (trivialUnits Y).mkQ_surjective.forall.2 fun v => (onto v).imp fun _ m => ((Submodule.Quotient.eq _).2 m).symm
  replace back (φ) : r (g φ) = φ := DFunLike.congr_fun back φ
  let t := (r + s ∘ₗ (trivialUnits Y).mkQ ∘ₗ (LinearMap.id - g.toRatLinearMap ∘ₗ r)).toAddMonoidHom
  refine ⟨t, by simp [t, back], .trans (Numbers.ext (LinearMap.ext (by simp [Chow.map_comp])))
    ((comap_congr (Y := Y) (g := g.comp t) (g' := .id _) fun v => ?_).trans (Numbers.ext (LinearMap.ext (by simp))))⟩
  have : g (s ((trivialUnits Y).mkQ (v - g (r v)))) - (v - g (r v)) ∈ trivialUnits Y := (Submodule.Quotient.eq _).1 (DFunLike.congr_fun forth _)
  convert this using 1
  change g (r v + s ((trivialUnits Y).mkQ (v - g (r v)))) - v = _
  rw [map_add]; abel

end FormsAsCovers.Period.Over
