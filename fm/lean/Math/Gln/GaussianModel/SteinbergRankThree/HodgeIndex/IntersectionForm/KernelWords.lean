import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.IntersectionForm.VanishingSubsystems
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.PointWeightCost.ImposingPoint

noncomputable section

namespace SteinbergRankThree.Hodge.Form
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hulls Letters

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {s J e l c L : ℝ} {X M : Sys Ω} {K : List V.points.Pt → Sys Ω}

theorem Vanishes.gain (h : Vanishes V s J e X K) (p : 0 < s) (d : V.points.VanishingCodimGe M s l (J * l) c) (m : M.Over V.const V.field) (c0 : 0 ≤ c)
    (cl : c ≤ l) (L0 : 0 ≤ L) (r : ℕ) : ∀ᶠ E in lists V.points.generic r,
      (K E * M).raw V.const L + M.rank * (r * (c * (K E).rank - l * e)) ≤ (X * M).raw V.const (L + r * l) := by
  obtain ⟨N, A, Y, h, rfl, rfl⟩ := h
  have l0 := c0.trans cl
  induction r generalizing L with
  | zero => simp
  | succ r i =>
    refine eventually_lists_succ.2 ((i (add_nonneg L0 l0)).mono fun E i => ?_)
    obtain ⟨j, n, a, z, le, B, b, o⟩ := h.restrict (h.meet E)
    filter_upwards [d.step m p c0 l0 (mul_nonneg j l0) L0 n a b z le] with y st
    have u : exc (Y y ⊓ meet N Y E) A ≤ exc (meet N Y E) A := excess_mono₃ inf_le_right le_rfl
    have v := excess_mono₃ (le_sup_left (a := meet N Y E) (b := B)) (le_refl A)
    rw [excess_sup_eq_add₅] at v
    rw [positiveOrderDefect_eq_defect p] at o
    have := M.rank_nonneg
    have := exc_nonneg B A
    rw [show L + (r + 1 : ℕ) * l = L + l + r * l by push_cast; ring]
    simp only [Sys.rank_sys, meet_cons, Nat.cast_succ] at i ⊢
    linear_combination st + i + M.rank * (r + 1) * c * u + M.rank * c * v + M.rank * l * o + M.rank * exc B A * cl

theorem Vanishes.words (h : Vanishes V s J (e * X.rank) X K) (s0 : 0 ≤ s) (e0 : 0 ≤ e) (a b : ℕ) :
    ∃ Z, Vanishes V (a * s) J (3 ^ b * e * (X ^ b).rank) (X ^ b) Z ∧
      ∀ E, X.rank / 2 ≤ (K E).rank → (1 - 2 ^ a * (3 / 4) ^ b) * (X ^ b).rank ≤ (Z E).rank := by
  suffices ∀ a : ℤ, ∃ Z, Vanishes V (a * s) J (3 ^ b * e * (X ^ b).rank) (X ^ b) Z ∧
      ∀ E, X.rank / 2 ≤ (K E).rank → (1 - 2 ^ a * (3 / 4) ^ b) * (X ^ b).rank ≤ (Z E).rank from mod_cast this a
  induction b with
  | zero =>
    intro a
    obtain p | p := le_total a 0
    · exact ⟨_, (zero h.price .one).mono (mul_nonpos_of_nonpos_of_nonneg (mod_cast p) s0) (by simpa), fun _ _ => by simp; positivity⟩
    · exact ⟨_, (Small.old h.price (Class.top _) (Class.bot _) (Class.bot _) le_top).vanishes.mono le_rfl (by simpa), fun _ _ =>
        le_trans (by simpa using one_le_zpow₀ (one_le_two (α := ℝ)) p) (Sys.rank_nonneg _)⟩
  | succ b i =>
    intro a
    obtain ⟨⟨_, v, u⟩, _, v', u'⟩ := And.intro (i (a - 1)) (i a)
    obtain ⟨N, A, q⟩ := (X ^ b).exists_rep
    rw [pow_succ X]
    rw [← q] at v v' u u' ⊢
    obtain ⟨W, w, rfl⟩ := vanishes_sys.1 v
    obtain ⟨W', w', rfl⟩ := vanishes_sys.1 v'
    obtain ⟨S, c, o, o'⟩ := Site.exists_large (w.eventually_lies.and w'.eventually_lies)
    replace h := h.exists_off c
    obtain ⟨N', A', Y, h, l, rfl, rfl⟩ := h
    rw [sys_mul o.1 o.2 l.1 l.2, Sys.rank_sys (N ⊓ N'), excess_inf_sup_of_on_compl₂ o.1 o.2 l.1 l.2]
    refine ⟨_, (((w.mul h c o l).mono (s' := a * s + 0) (by push_cast; linarith) le_rfl).sup
      (w'.mul (.zero h.price h.source h.kernel) c o' ⟨l.1, l.2, fun _ => l.1⟩)).vanishes.mono (by simp) ?_, fun E k => ?_⟩
    all_goals simp only [Sys.rank_sys] at *
    · have := exc_nonneg N A
      have := exc_nonneg N' A'
      linear_combination e * exc N A * exc N' A' * one_le_pow₀ (n := b) (show (1 : ℝ) ≤ 3 by simp)
    have m : meet N W' E ⊓ N' ⊔ meet N W E ⊓ meet N' Y E ≤ meet (N ⊓ N') (fun y => W y ⊓ Y y ⊔ W' y ⊓ N') E := by
      conv_lhs => left; rw [← meet_const (N := N') (E := E)]
      simp only [← meet_inf]
      exact sup_le (meet_mono le_rfl fun _ => le_sup_right) (meet_mono le_rfl fun _ => le_sup_left)
    grw [← m, excess_sup_eq_add₅, show A ⊔ A' ⊔ meet N W E ⊓ meet N' Y E ≤ A ⊔ (A' ⊔ meet N' Y E) by grw [inf_le_right, sup_assoc],
      excess_inf_sup_of_on_compl₂ (o.meet E) o.2 (l.meet E) l.2, excess_inf_sup_of_on_compl₂ (o'.meet E) o.2 l.1 (Class.sup _ l.2 (l.meet E)), ← u E k, ← u' E k, exc_sup_eq_sub_of_le meet_le]
    · have := exc_nonneg N A
      rw [zpow_sub_one₀ two_ne_zero]
      linear_combination 2 ^ a / 2 * (3 / 4) ^ b * exc N A * k
    all_goals simp

end SteinbergRankThree.Hodge.Form
