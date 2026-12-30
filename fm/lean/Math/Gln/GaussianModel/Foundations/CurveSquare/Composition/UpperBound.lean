import Gln.GaussianModel.Foundations.CurveSquare.Composition.UpperBoundTerm
import Gln.GaussianModel.Foundations.CurveSquare.Composition.LargeNumbers

noncomputable section
namespace GaussianFoundations.Rules.Compose
open Filter MeasureTheory Finset
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z}

theorem excess_split₂ {u : Family L → L.Sub Unit} (h : ∀ G H, u (G ∪ H) = u G ⊓ u H) (G P e : Family L) (k : ℕ → Family L) (z : u (P ⊻ k 0) = ⊤) (r : ℕ) :
    exc (u (G ⊻ (e ∪ k r))) (u (P ⊻ (e ∪ k r))) ≤
      exc (u (G ⊻ e)) (u (P ⊻ e)) + ∑ i ∈ range r, exc (u (G ⊻ (e ∪ k r) ∪ P ⊻ (e ∪ k i))) (u (P ⊻ k (i + 1))) := by
  simp only [sups_union_right, h]
  generalize u (G ⊻ k r) = X
  induction r with
  | zero => simpa [z] using excess_mono₃ inf_le_left le_rfl
  | succ r ih =>
    rw [sum_range_succ]; simp only [excess_eq_rank_sub_rank_inf₂] at ih ⊢
    have : rk (u (G ⊻ e) ⊓ X ⊓ (u (P ⊻ e) ⊓ u (P ⊻ k r)) ⊓ u (P ⊻ k (r + 1))) ≤ rk (u (G ⊻ e) ⊓ X ⊓ (u (P ⊻ e) ⊓ u (P ⊻ k (r + 1)))) := rk_mono (by order)
    linarith

variable (C) in
structure Setting where
  φ : Z → ℝ
  r : ℕ
  (ψ R : ℕ → Z → ℝ)
  zero : ψ 0 = 0
  mono : Monotone ψ
  fin : C.Fin φ
  fin_ψ (i) : C.Fin (ψ i)
  fin_R (i) : C.Fin (R i)
  lead {F x : Factor C} (i) : Disjoint F.sites x.sites → x.Γ (F.K φ) ⊓ F.K (ψ i) ≤ F.K (ψ (i + 1)) ⊔ x.K (R i)

variable (C) in
def bound (v w e : ℝ) (c : (Z → ℝ) × ℝ × ℝ) : ℝ := C.V c.1 (v + |c.2.1|) (w + |c.2.2|) + e * (v + |c.2.1| + (w + |c.2.2|) + e)

namespace Setting
variable (s : Setting C) (F : Factor C)

def weight : Option (Fin s.r) → ℝ
  | none => 1 - rk (F.K s.φ)
  | some i => rk (F.K (s.ψ i)) - rk (F.K (s.ψ (i + 1)))

def move : Option (Fin s.r) → (Z → ℝ) × ℝ × ℝ
  | none => (0, ⨍ x, x ∂slopes (F.K s.φ) ⊤, 0)
  | some i => (s.R i, 0, ⨍ x, x ∂slopes (F.K (s.ψ (i + 1))) (F.K (s.ψ i)))

def all (F : ℕ → Factor C) : ℕ → Family L
  | 0 => {(⊥, ⊥)}
  | n + 1 => two ((F n).K s.φ) ((F n).K (s.ψ s.r)) ⊻ all F n

theorem anti {i j : ℕ} (l : i ≤ j) : F.K (s.ψ j) ≤ F.K (s.ψ i) := F.K_anti (s.fin_ψ i).1.profile (s.fin_ψ j).1.profile (s.mono l)

variable [C.Wide]

theorem _root_.GaussianFoundations.Rules.Compose.core_K {φ} (f : C.Fin φ) : Core C F.sites (F.K φ) := ⟨F.alg_K φ, F.bundle_kernel_of_finite f, F.on_K φ⟩

theorem cell (i : ℕ) : Cell C F.sites (two (F.K s.φ) (F.K (s.ψ i))) (F.K (s.ψ (i + 1))) (F.K (s.ψ i)) (s.R i) :=
  ⟨F.countable, .two (core_K F s.fin) (core_K F (s.fin_ψ _)), core_K F (s.fin_ψ _), core_K F (s.fin_ψ _), s.anti F i.le_succ, s.fin_R i,
    fun x _ => by simp [two, meet], fun x d => by simpa [two, meet] using s.lead i d⟩

theorem upper [C.Subadditive] {ε : ℝ} (p : 0 < ε) : ∃ T ≥ 0, ∀ (F' : ℕ → Factor C) (x y : Factor C), (∀ j, ∃ g, F.Copy (F' j) g) →
    (Pairwise fun i j => Disjoint (F' i).sites (F' j).sites) → (∀ j, Disjoint (F' j).sites x.sites) → (∀ j, Disjoint (F' j).sites y.sites) →
    Disjoint x.sites y.sites → ∀ (n : ℕ) E, T + n * ε ≤ E → x.width * y.width * (1 - rk (meet x.Γ y.Γ (s.all F' n))) ≤
      (walk (s.weight F) (s.move F))^[n] (bound C x.width y.width E) 0 := by
  obtain ⟨T, T₀, st, st'⟩ := ((eventually_ge_atTop 0).and <| (eventually_steady (integrable_slopes (isSubbundlePair_top (F.bundle_kernel_of_finite s.fin))) p).and <|
    eventually_all.2 fun i : Fin s.r => eventually_steady (integrable_slopes (s.cell F i).isSubbundlePair_of_cell) p).exists
  refine ⟨T, T₀, fun F' x y copy dF dx dy d n E l => ?_⟩
  have E₀ : 0 ≤ E := le_trans (by positivity) l
  have unit (G : Family L) : G ⊻ {(⊥, ⊥)} = G := by simp [show ((⊥, ⊥) : L.Sub Unit × L.Sub Unit) = ⊥ from rfl]
  suffices h : ∀ {S S' G A B B' R a a' e}, Cell C S G B B' R → Core C S' A → Near T A ⊤ a e → Near T B B' a' e → T + e + n * ε ≤ E →
      Disjoint S S' → Disjoint (S ∪ S') x.sites → Disjoint (S ∪ S') y.sites → (∀ j < n, Disjoint (S ∪ S') (F' j).sites) →
      x.width * y.width * exc (meet x.Γ y.Γ (G ⊻ {(A, ⊥)} ⊻ s.all F' n)) (meet x.Γ y.Γ ({(⊥, B)} ⊻ {(A, ⊥)} ⊻ s.all F' n)) ≤
        (1 - rk A) * (rk B' - rk B) * (walk (s.weight F) (s.move F))^[n] (bound C x.width y.width E) (R, a, a') by
    have := h (S' := ∅) .empty (Class.bot _) .top .top (by simpa) (by simp) (by simp) (by simp) (by simp)
    rw [unit, unit, sups_comm {_}, unit] at this; simpa [excess_eq_rank_sub_rank_inf₂, Prod.mk_zero_zero] using this
  clear l
  induction n with
  | zero =>
    intro S S' G A B B' R a a' e c k n n' l dS dx dy _
    have r := sub_nonneg.2 (rk_mono c.le); have r' := sub_nonneg.2 (rk_le_one A); have := x.width_pos; have := y.width_pos
    have h := n.h0_le (isSubbundlePair_top (Core.bundle_of_core k)); have h' := n'.h0_le c.isSubbundlePair_of_cell; have := h0_nonneg c.isSubbundlePair_of_cell (-|a'|)
    simp [abs_of_nonneg T₀] at h h' l
    rw [all, unit, unit]
    refine (c.excess_term_upper_bound k dS dx dy d (a := |a|) (a' := |a'|) (by positivity) (by positivity)).trans ?_
    grw [h.trans (mul_le_mul_of_nonneg_left l r'), h'.trans (mul_le_mul_of_nonneg_left l r)]
    simp only [Function.iterate_zero, id, bound]; linarith
  | succ n ih =>
    intro S S' G A B B' R a a' e c k near near' l dS dx' dy' dj
    obtain ⟨g, copy⟩ := copy n
    have ⟨d₁, d₂⟩ := Set.disjoint_union_left.1 (dj n n.lt_succ_self)
    have l : T + (e + ε) + n * ε ≤ E := by push_cast at l; linarith
    have dj j (l : j < n) := (dj j (l.trans n.lt_succ_self)).union_left (dF l.ne')
    have κ := core_K (F' n) s.fin
    have sp := excess_split₂ (u := fun G => meet x.Γ y.Γ (G ⊻ {(A, ⊥)} ⊻ s.all F' n)) (fun _ _ => by simp only [sups_union_left, meet_union])
      G {(⊥, B)} {((F' n).K s.φ, ⊥)} (fun i => {(⊥, (F' n).K (s.ψ i))}) (by rw [meet_sups]; simp [s.zero]) s.r
    simp only [all, ← sups_assoc, sups_right_comm _ {(A, ⊥)} (two ..)]
    refine (mul_le_mul_of_nonneg_left sp (mul_pos x.width_pos y.width_pos).le).trans ?_
    rw [Function.iterate_succ_apply', walk, Fintype.sum_option, mul_add, mul_add, sum_range, mul_sum, mul_sum]
    refine add_le_add ?_ (sum_le_sum fun i _ => ?_)
    · have t := adds_quot_quot (Core.bundle_of_core k) (Core.bundle_of_core κ) (Core.indep k κ d₂)
      have h := ih c (Class.sup _ (Core.inl k _) (Core.inr κ _)) (near.adds t.symm (by
        rw [copy.K, ← (perm g).map_top, slopes_perm g (isSubbundlePair_top (F.bundle_kernel_of_finite s.fin))]; exact st)) (near'.mono c.le p.le) l (dS.union_right d₁)
      simp only [← Set.union_assoc] at h
      convert h (dx'.union_left (dx n)) (dy'.union_left (dy n)) dj using 1
      · simp only [sups_assoc _ {_} {_}, singleton_sups_singleton, Prod.mk_sup_mk, sup_comm A, sup_bot_eq, bot_sup_eq]
      · rw [(Core.indep k κ d₂).rk_sup]; simp [weight, move, copy.K]; ring
    · have c' := s.cell (F' n) i
      have t := (corner c.isSubbundlePair_of_cell c'.isSubbundlePair_of_cell (Core.on c.core) (Core.on c.core') (On.compl (Core.on c'.core) d₁) (On.compl (Core.on c'.core') d₁)).1
      have h := ih (c.cons c' d₁ κ (core_K _ (s.fin_ψ s.r)) (s.anti _ i.2)) k (near.mono le_top p.le) (near'.adds t.symm (by
        rw [copy.K, copy.K, slopes_perm g (s.cell F i).isSubbundlePair_of_cell]; exact st' i)) l (dS.union_left d₂.symm)
      simp only [Set.union_right_comm S _ S'] at h
      convert h (dx'.union_left (dx n)) (dy'.union_left (dy n)) dj using 1
      · simp only [two, singleton_sups_singleton, Prod.mk_sup_mk, sup_bot_eq]
      · rw [t.rk_eq]; simp [weight, move, copy.K]; ring

end Setting
end GaussianFoundations.Rules.Compose
