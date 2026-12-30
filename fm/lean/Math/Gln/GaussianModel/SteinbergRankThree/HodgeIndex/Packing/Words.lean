import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.IntersectionForm.VanishingSubsystems
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Degree

noncomputable section

namespace SteinbergRankThree.Hodge.Packing
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hulls Form

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {s s' d w w' J e δ σ ε ε' : ℝ} {r : ℕ} {X X' : Sys Ω} {K Z : List V.points.Pt → Sys Ω}

variable (V) in
def Packs (r : ℕ) (s w ε : ℝ) (X : Sys Ω) : Prop := ∃ P K, V.Narrow P w 0 ∧ Vanishes V s 1 (ε * (X * P).rank) (X * P) K ∧
  ∀ᶠ E in lists V.points.generic r, (1 - ε) * (X * P).rank ≤ (K E).rank

theorem Packs.zero (x : X.Over V.const V.field) : Packs V r 0 0 0 X :=
  ⟨1, fun _ => X, .one le_rfl le_rfl, by simpa using Vanishes.zero zero_le_one x, by simp⟩

theorem Packs.mono (h : Packs V r s w ε X) (a : s' ≤ s) (b : w ≤ w') (c : ε ≤ ε') : Packs V r s' w' ε' X :=
  have ⟨P, K, p, v, g⟩ := h
  have z := (X * P).rank_nonneg
  ⟨P, K, p.mono b le_rfl, v.mono a (by gcongr), g.mono fun _ => le_trans (by gcongr)⟩

variable [Complete Ω]

theorem Packs.mul (h : Packs V r s w ε X) (h' : Packs V r s' w' ε' X') : Packs V r (s + s') (w + w') (ε + ε') (X * X') := by
  obtain ⟨⟨P, K, p, v, g⟩, P', K', p', v', g'⟩ := And.intro h h'
  refine ⟨P * P', fun E => K E * K' E, by simpa using p.mul p', ?_⟩
  rw [mul_mul_mul_comm X]
  generalize X * P = Y, X' * P' = Y' at *
  refine ⟨(v.mul v').mono le_rfl (by rw [Sys.rank_mul]; linarith), ?_⟩
  filter_upwards [g, g'] with E g g'
  have := Y.rank_nonneg; have := Y'.rank_nonneg
  simp only [Sys.rank_mul]
  linear_combination Y'.rank * g + Y.rank * g' + mul_nonneg (sub_nonneg.2 (v.isSub E).rank_le) (sub_nonneg.2 (v'.isSub E).rank_le)

theorem exists_words (z : Vanishes V s J (e * X.rank) X Z) (k : Vanishes V (s + d) J (e * X.rank) X K) (d0 : 0 ≤ d) (e0 : 0 ≤ e) (δ0 : 0 ≤ δ)
    (σ1 : σ ≤ 1) (b : ℕ) (a : ℤ) : ∃ W, Vanishes V (b * s + a * d) J ((3 ^ b - 1) * e * (X ^ b).rank) (X ^ b) W ∧
      ∀ E, (1 - δ) * X.rank ≤ (Z E).rank → σ * X.rank ≤ (K E).rank → (1 - b * δ - 2 ^ a * (1 - σ / 2) ^ b) * (X ^ b).rank ≤ (W E).rank := by
  induction b generalizing a with
  | zero =>
    obtain p | p := le_total a 0
    · exact ⟨_, (Vanishes.zero z.price .one).mono (by simpa using mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.2 p) d0) (by simp),
        fun _ _ _ => by simp; positivity⟩
    · exact ⟨_, (Small.old z.price (Class.top _) (Class.bot _) (Class.bot _) le_top).vanishes.mono le_rfl (by simp), fun _ _ _ =>
        le_trans (by simpa using one_le_zpow₀ (one_le_two (α := ℝ)) p) (Sys.rank_nonneg _)⟩
  | succ b i =>
    obtain ⟨⟨_, v, u⟩, _, v', u'⟩ := And.intro (i (a - 1)) (i a)
    clear i
    obtain ⟨N, A, q⟩ := (X ^ b).exists_rep
    rw [pow_succ X]
    rw [← q] at v v' u u' ⊢
    obtain ⟨W, w, rfl⟩ := vanishes_sys.1 v
    obtain ⟨W', w', rfl⟩ := vanishes_sys.1 v'
    obtain ⟨S, c, o, o'⟩ := Site.exists_large (w.eventually_lies.and w'.eventually_lies)
    obtain ⟨N', A', Y, Y', h, h', l, l', rfl, rfl, rfl⟩ : ∃ N A Y Y', Small V (s + d) J (e * X.rank) N A Y ∧ Small V s J (e * X.rank) N A Y' ∧
        Lies Sᶜ N A Y ∧ Lies Sᶜ N A Y' ∧ sys N A = X ∧ (fun E => sys (meet N Y E) A) = K ∧ (fun E => sys (meet N Y' E) A) = Z := by
      obtain ⟨N, A, Y, h, rfl, rfl⟩ := k
      obtain ⟨Y', h', rfl⟩ := vanishes_sys.1 z
      obtain ⟨T, t, l, l'⟩ := Site.exists_large (h.eventually_lies.and h'.eventually_lies)
      obtain ⟨g, d⟩ := Site.exists_disjoint t c
      have off {Y : V.points.Pt → _} (o : Lies T N A Y) : Lies Sᶜ (perm g N) (perm g A) fun y => perm g (Y y) :=
        .mono ⟨On.image o.1 g, On.image o.2 g, fun y => On.image (o.3 y) g⟩ d.subset_compl_left
      exact ⟨_, _, _, _, h.copy g, h'.copy g, off l, off l', by simp only [← perm_meet, sys_perm, and_self]⟩
    rw [sys_mul o.1 o.2 l.1 l.2, Sys.rank_sys (N ⊓ N'), excess_inf_sup_of_on_compl₂ o.1 o.2 l.1 l.2]
    have := exc_nonneg N A
    refine ⟨_, (((w.mul h c o l).mono (by push_cast; linarith) le_rfl).sup (w'.mul h' c o' l')).vanishes.mono (by push_cast; linarith) ?_,
      fun E z k => ?_⟩
    · have := exc_nonneg N' A'
      simp only [Sys.rank_sys]
      linear_combination e * exc N A * exc N' A' * one_le_pow₀ (n := b) (show (1 : ℝ) ≤ 3 by simp)
    specialize u E z k
    specialize u' E z k
    simp only [Sys.rank_sys] at u u' z k ⊢
    have m : meet N W' E ⊓ meet N' Y' E ⊔ meet N W E ⊓ meet N' Y E ≤ meet (N ⊓ N') (fun y => W y ⊓ Y y ⊔ W' y ⊓ Y' y) E := by
      simp only [← meet_inf]
      exact sup_le (meet_mono le_rfl fun _ => le_sup_right) (meet_mono le_rfl fun _ => le_sup_left)
    have lo := excess_mono₃ (le_sup_left (a := meet N' Y' E) (b := meet N' Y E)) (le_refl A')
    have hi := excess_mono₃ (sup_le (a := meet N' Y' E) (b := meet N' Y E) meet_le meet_le) (le_refl A')
    rw [excess_sup_eq_add₅] at lo hi
    grw [← m, excess_sup_eq_add₅, show A ⊔ A' ⊔ meet N W E ⊓ meet N' Y E ≤ A ⊔ (A' ⊔ meet N' Y E) by grw [inf_le_right, sup_assoc],
      excess_inf_sup_of_on_compl₂ (o.meet E) o.2 (l.meet E) l.2, excess_inf_sup_of_on_compl₂ (o'.meet E) o.2 (l'.meet E) (Class.sup _ l.2 (l.meet E)), ← u, ← u']
    · have : 0 ≤ 1 - σ / 2 := by linarith
      rw [zpow_sub_one₀ two_ne_zero, Nat.cast_succ, pow_succ]
      linear_combination exc N A * (2 ^ a * (1 - σ / 2) ^ b * (k / 2 + hi) + b * δ * hi + lo + z)
    all_goals simp

end SteinbergRankThree.Hodge.Packing
