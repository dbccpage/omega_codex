import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.NarrowDenominators.Exhaustion

namespace FormsAsCovers.Summit.Model
open Grand.Limit Filter Topology

variable {P P' ι κ : Type} [Divisors P] [Divisors P'] {d d' : ℕ} (X : Model P d)

def AtMost (Z A B : P → ℝ) : Prop := X.Negligible Z (A - B)⁺

def ExcessTendstoZero (Z : P → ℝ) (l : Filter ι) (A B : ι → P → ℝ) : Prop :=
  ∀ ⦃U⦄, X.IsBig U → ∀ᶠ i in l, ∀ᶠ N : ℝ in atTop, X.Effective (U + N • Z - (A i - B i)⁺)

variable {X} {X' : Model P' d'} {π : (P → ℝ) → P' → ℝ} {Z W : P → ℝ} {l : Filter ι} {c : ℝ}

namespace ExcessTendstoZero
variable {A B A' B' D E : ι → P → ℝ} (h : X.ExcessTendstoZero Z l A B)

theorem of_eventually (h : ∀ᶠ i in l, X.AtMost Z (A i) (B i)) : X.ExcessTendstoZero Z l A B := fun _ big => h.mono fun _ k => k big

include h

theorem comp {l' : Filter κ} {f : κ → ι} (t : Tendsto f l' l) : X.ExcessTendstoZero Z l' (A <| f ·) (B <| f ·) := fun _ big => t.eventually (h big)

theorem mono (le : ∀ᶠ i in l, ∀ p, D i p - E i p ≤ max (A i p - B i p) 0) : X.ExcessTendstoZero Z l D E := fun _ big =>
  ((h big).and le).mono fun _ k => k.1.mono fun _ e => e.mono (sub_le_sub_left (fun p => max_le (k.2 p) (le_max_right ..)) _)

theorem combine (k : X.ExcessTendstoZero Z l A' B') (le : ∀ i p, D i p - E i p ≤ max (A i p - B i p) 0 + max (A' i p - B' i p) 0) : X.ExcessTendstoZero Z l D E := fun U big => by
  filter_upwards [h (big.smul one_half_pos), k (big.smul one_half_pos)] with i a b
  refine ((tendsto_id.atTop_div_const two_pos).eventually (a.and b)).mono fun N e => (e.1.add e.2).mono fun p => ?_
  have := le i p
  simp only [posPart_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.sup_apply, Pi.zero_apply, smul_eq_mul, id]; grind

theorem trans (k : X.ExcessTendstoZero Z l B D) : X.ExcessTendstoZero Z l A D := h.combine k (by grind)

theorem add (k : X.ExcessTendstoZero Z l A' B') : X.ExcessTendstoZero Z l (A + A') (B + B') := h.combine k (by dsimp; grind)

theorem sup (k : X.ExcessTendstoZero Z l A' B) : X.ExcessTendstoZero Z l (A ⊔ A') B := h.combine k (by dsimp; grind)

theorem smul (z : 0 ≤ c) : X.ExcessTendstoZero Z l (c • A) (c • B) := by
  obtain ⟨k, le⟩ := exists_nat_ge (c - 1)
  have : X.ExcessTendstoZero Z l ((k + 1 : ℝ) • A) ((k + 1 : ℝ) • B) := by
    clear le
    induction k with
    | zero => simpa using h
    | succ k ih => simpa [add_smul] using ih.add h
  refine this.mono (.of_forall fun i p => ?_)
  dsimp; rw [le_max_iff]
  exact (le_total (B i p) (A i p)).imp (fun _ => by nlinarith) fun _ => by nlinarith

theorem base (k : X.Negligible W Z) (z : 0 ≤ Z) (w : 0 ≤ W) : X.ExcessTendstoZero W l A B := fun U big => (h (big.smul one_half_pos)).mono fun i a =>
  let ⟨N, e⟩ := a.exists
  (k.smul w z N (big.smul one_half_pos)).mono fun _ f => (e.add f).mono (le_of_eq (by module))

theorem pull (f : X.Hom X' π) : X'.ExcessTendstoZero (π Z) l (π <| A ·) (π <| B ·) := fun U big => by
  obtain ⟨t, x, z⟩ := ((big.eventually_smul (f.isPull.convex X.isConvex_first)).and eventually_mem_nhdsWithin).exists
  refine (h (X.isBig_first.smul z)).mono fun i a => a.mono fun N y => (x.add (y.pull f)).mono fun p => ?_
  obtain ⟨q, e⟩ | e := f.isPull.apply p <;>
    simp only [e, posPart_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.sup_apply, Pi.zero_apply, smul_eq_mul] <;> clear * - <;> grind

end ExcessTendstoZero

namespace AtMost
variable {A B A' B' D E : P → ℝ}

theorem atMost_of_excessTendstoZero [l.NeBot] (h : X.ExcessTendstoZero Z l (fun _ => A) fun _ => B) : X.AtMost Z A B := fun _ big => eventually_const.1 (h big)

theorem of_le (z : 0 ≤ Z) (le : A ≤ B) : X.AtMost Z A B := (Negligible.zero z).mono (sup_le (sub_nonpos.2 le) le_rfl)

variable (h : X.AtMost Z A B)
include h

theorem late (l : Filter ι) : X.ExcessTendstoZero Z l (fun _ => A) fun _ => B := .of_eventually (.of_forall fun _ => h)

theorem mono (le : ∀ p, D p - E p ≤ max (A p - B p) 0) : X.AtMost Z D E := Negligible.mono h fun p => max_le (le p) (le_max_right ..)

theorem trans (k : X.AtMost Z B D) : X.AtMost Z A D := atMost_of_excessTendstoZero ((h.late (pure ())).trans (k.late _))

theorem add (k : X.AtMost Z A' B') : X.AtMost Z (A + A') (B + B') := atMost_of_excessTendstoZero ((h.late (pure ())).add (k.late _))

theorem sup (k : X.AtMost Z A' B) : X.AtMost Z (A ⊔ A') B := atMost_of_excessTendstoZero ((h.late (pure ())).sup (k.late _))

theorem smul (z : 0 ≤ c) : X.AtMost Z (c • A) (c • B) := atMost_of_excessTendstoZero ((h.late (pure ())).smul z)

theorem base (k : X.Negligible W Z) (z : 0 ≤ Z) (w : 0 ≤ W) : X.AtMost W A B := Negligible.trans h k z w

theorem pull (f : X.Hom X' π) : X'.AtMost (π Z) (π A) (π B) := atMost_of_excessTendstoZero ((h.late (pure ())).pull f)

end AtMost
end FormsAsCovers.Summit.Model
