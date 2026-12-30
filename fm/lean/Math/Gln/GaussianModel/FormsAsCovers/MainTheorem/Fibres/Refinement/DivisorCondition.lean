import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.ThickComplexApproximation

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open CategoryTheory RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Transport Finset
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests (Cox RegularFrom)
open FormsAsCovers.Tests.Cox (IsomorphismClass ob)

section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Module ℝ G] [Algebra ℚ R] [NeZero r] {P : Type} {K : Cox 𝔸 P} {reg : RegularFrom 𝔸 0} {Z D : P → ℝ} {N : IsomorphismClass 𝔸 R} {g a b : G}

variable (K Z D g) in
def AtMost : Prop := ∃ x, K.ord x ⊓ Z = 0 ∧ D ≤ K.ord g + K.ord x

omit [NeZero r] in
theorem atMost_of (div : ∃ x, K.ord x = (D - K.ord g)⁺) (pos : 0 ≤ Z) (le : ∀ p, 0 < Z p → D p ≤ K.ord g p) : AtMost K Z D g := by
  obtain ⟨x, e⟩ := div
  use x; rw [e]
  exact ⟨funext fun p => (pos p).eq_or_lt'.elim (fun z => by simp [show Z p = 0 from z]) fun z => by simpa [posPart_eq_zero.2 (sub_nonpos.2 (le p z))] using z.le,
    sub_le_iff_le_add'.1 (le_posPart _)⟩

omit [NeZero r] in
theorem AtMost.smul {c : ℝ} (pos : 0 < c) : AtMost K Z D g → AtMost K Z (c • D) (c • g) := fun ⟨x, e, l⟩ => ⟨c • x, funext fun p => by
  obtain ⟨z, k⟩ | ⟨z, k⟩ := min_eq_iff.1 (congrFun e p) <;> rw [z] at k
  exacts [by simpa [z] using k, by simpa [z] using mul_nonneg pos.le k], by
    simpa using smul_le_smul_of_nonneg_left l pos.le⟩

theorem AtMost.annihilates_form_of_atMost (l : AtMost K Z D g) (mem : ∃ S, K.ord S = Z) (pos : 0 ≤ K.ord g) (on : (K.sheaves reg R).LiesOn Z N) (k : K.Killed D N) : Annihilates₂ (K.form g) N := by
  obtain ⟨S, rfl⟩ := mem; obtain ⟨x, e, l⟩ := l
  induction N using IsomorphismClass.ind with | _ N =>
  obtain ⟨⟨a, a0, le, k⟩, x0, S0⟩ := And.intro (K.killed_ob_iff.1 k) (le_inf_iff.1 e.ge)
  have : IsIso (N.obj.times (K.form x).cen (K.form x).g) := Tests.Mods.avoids_of_nil (K.noZero e) (fades_ob_iff_nil.1 ((liesOn_iff S0).1 on))
  replace k := kills_id.1 (k.of_dvd (z := K.form g * K.form x) ⟨K.form (g + x - a), by
    rw [← K.form_add pos x0, ← K.form_add a0 (by simpa using le.trans (sup_le l (add_nonneg pos x0))), add_sub_cancel]⟩)
  obtain ⟨i, h⟩ := exists_times_mul (K.form g) (K.form x) N.obj
  exact annihilates_ob_iff.2 (kills_id.2 (Limits.zero_of_comp_mono _ (Limits.zero_of_comp_mono _ (h.symm.trans k))))

theorem killed_of {n : ℕ} (pos : 0 ≤ K.ord a) (k : Annihilates₂ (K.form a ^ n) N) {c : ℝ} (le : n ≤ c) : K.Killed (c • K.ord a) N := by
  induction N using IsomorphismClass.ind with | _ N =>
  exact K.killed_ob_iff.2 ⟨(n : ℝ) • a, by rw [map_smul]; positivity, le_sup_of_le_left (by rw [map_smul]; gcongr), annihilates_ob_iff.1 (by rwa [K.form_smul pos])⟩

theorem AtMost.kill {m n : ℕ} (l : AtMost K Z (((m * n : ℕ) : ℝ) • K.ord a) g) (mem : ∃ S, K.ord S = Z) (x : 0 ≤ K.ord a) (y : 0 ≤ K.ord g) (on : (K.sheaves reg R).LiesOn Z N)
    (k : Annihilates₂ ((K.form a ^ m) ^ n) N) : Annihilates₂ (K.form g) N := l.annihilates_form_of_atMost mem y on (killed_of x (by rwa [pow_mul]) le_rfl)

end
end FormsAsCovers.Summit.Fibres.Finer
