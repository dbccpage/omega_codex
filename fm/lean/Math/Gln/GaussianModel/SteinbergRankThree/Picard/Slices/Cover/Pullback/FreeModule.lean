import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.Pullback.GradedCoefficients
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.ShiftsAndQuotients

noncomputable section

namespace SteinbergRankThree.Picard.Slices.Nets.Cover
open GaussianFoundations Finset MvPolynomial

variable {κ S : Type} [DecidableEq κ] [CommRing S] {N : Nets κ S} (X : N.Cover) {D a b e : κ → ℕ} (E : Graded N.sec D) {k l d : X.ι → ℕ}
  {μ ν : X.ι × Fin 2 →₀ ℕ} {f g : MvPolynomial (X.ι × Fin 2) S} {s : S}

open Classical in
def times (k l : X.ι → ℕ) (f : MvPolynomial (X.ι × Fin 2) S) : (Power.lin E.L (X.Mon D)).Map Unit Unit := Power.matrix fun μ ν =>
  if ν.1 ≤ μ.1 ∧ f.coeff (μ.1 - ν.1) ≠ 0 then E.act (X.rest k ν.1) (X.rest l μ.1) (f.coeff (μ.1 - ν.1)) else 0

variable {X E} {x : Unit → X.Mon D → E.L.M} {v : Unit → E.L.M}

theorem coeff_mem (h : f ∈ X.sec d) (ν) : f.coeff ν ∈ X.slot N.sec d ν := by
  refine (AddSubgroup.closure_le ((X.slot N.sec d ν).comap (coeffAddMonoidHom ν))).2 ?_ h
  rintro _ ⟨a, μ, e, s, m, rfl⟩
  show (monomial μ s).coeff ν ∈ X.slot N.sec d ν
  rw [coeff_monomial]
  split_ifs with h
  · rwa [← h, slot_eq e]
  · exact zero_mem _

theorem degree_add (p : a ∘ X.π + pencilDegree μ = k) (q : e ∘ X.π + pencilDegree ν = d) (r : k + d = l) :
    (a + e) ∘ X.π + pencilDegree (μ + ν) = l := by
  rw [← r, ← p, ← q, pencilDegree_add, add_add_add_comm (a ∘ _)]; rfl

open Classical in
theorem times_term_apply (h : pencilDegree μ ≤ D ∘ X.π) (ν : X.Mon D) : X.coef ν.1 (X.times E k l f (X.term D μ v)) =
    if μ ≤ ν.1 ∧ f.coeff (ν.1 - μ) ≠ 0 then E.act (X.rest k μ) (X.rest l ν.1) (f.coeff (ν.1 - μ)) v else 0 := by
  rw [coef_val, times, Power.matrix_apply]
  simp only [← coef_val, coef_term h]
  rw [Fintype.sum_eq_single (α := X.Mon D) ⟨μ, h⟩ fun ξ n => by rw [ite_eq_right (c := ξ.1 = μ) fun e => n (Subtype.ext e), map_zero]]
  dsimp only
  split_ifs <;> first | rfl | contradiction

theorem ext_val {L : Lin} {x y : Unit → X.Mon D → L.M} (h : ∀ μ : X.Mon D, X.coef μ.1 x = X.coef μ.1 y) : x = y := by
  ext i μ; exact congrFun ((coef_val μ).symm.trans ((h μ).trans (coef_val μ))) i

theorem times_term (p : a ∘ X.π + pencilDegree μ = k) (q : e ∘ X.π + pencilDegree ν = d) (r : k + d = l) (w : l ≤ D ∘ X.π) (m : v ∈ E.top a) :
    X.times E k l (monomial ν s) (X.term D μ v) = X.term D (μ + ν) (E.act a (a + e) s v) := ext_val fun ξ => by
  have t := degree_add p q r
  rw [times_term_apply (le_window p (le_self_add.trans (r.trans_le w))).2, coef_term (le_window t w).2]
  by_cases h : ξ.1 = μ + ν
  · by_cases z : s = 0
    · simp [h, z, Graded.act_zero rfl (le_window t w).1 m]
    · simp [h, z, rest_eq p, rest_eq t]
  · rw [ite_eq_right h]
    refine ite_eq_right fun ⟨u, z⟩ => z ?_
    rw [coeff_monomial]; exact ite_eq_right fun z => h (by rw [z, add_tsub_cancel_of_le u])

theorem times_add (r : k + d = l) (w : l ≤ D ∘ X.π) (F : f ∈ X.sec d) (G : g ∈ X.sec d) (m : x ∈ X.spread D E.top k) :
    X.times E k l (f + g) x = X.times E k l f x + X.times E k l g x := by
  induction m using spread_induction with
  | zero => simp only [map_zero, add_zero]
  | add x y _ _ h k => simp only [map_add, h, k, add_add_add_comm]
  | term a μ v _ p m =>
    refine ext_val fun ξ => ?_
    simp only [map_add, times_term_apply (le_window p (le_self_add.trans (r.trans_le w))).2]
    by_cases u : μ ≤ ξ.1
    swap; · simp [u]
    obtain ⟨ν, u⟩ := exists_add_of_le u
    have F := coeff_mem F ν
    have G := coeff_mem G ν
    by_cases q : ∃ e : κ → ℕ, e ∘ X.π + pencilDegree ν = d
    · obtain ⟨e, q⟩ := q
      have t := degree_add p q r
      have z (s : S) {_ : Decidable (s ≠ 0)} : (if s ≠ 0 then E.act a (a + e) s v else 0) = E.act a (a + e) s v := by
        by_cases z : s = 0 <;> simp [z, Graded.act_zero rfl (le_window t w).1 m]
      rw [slot_eq q] at F G
      classical simp only [u, le_self_add, true_and, add_tsub_cancel_left, rest_eq p, rest_eq t, z]
      exact E.act_add rfl (le_window t w).1 F G m
    · rw [slot_eq_bot q, AddSubgroup.mem_bot] at F G
      simp [u, F, G]

@[elab_as_elim] theorem sec_induction {P : ∀ f, f ∈ X.sec d → Prop} (zero : P 0 (zero_mem _))
    (add : ∀ f g m n, P f m → P g n → P (f + g) (add_mem m n))
    (term : ∀ e ν s m, e ∘ X.π + pencilDegree ν = d → s ∈ N.sec e → P (monomial ν s) m) {f} (m : f ∈ X.sec d) : P f m := by
  refine AddSubgroup.closure_induction'' (p := P) ?_ ?_ zero add m <;> rintro _ ⟨e, ν, q, s, h, rfl⟩
  · exact term _ _ _ _ q h
  · simpa only [map_neg] using term _ _ _ (X.monomial_mem q (neg_mem h)) q (neg_mem h)

@[simp] theorem times_zero : X.times E k l 0 x = 0 := ext_val fun μ => by
  rw [coef_val, times, Power.matrix_apply]; simp

theorem times_mem (A : E.Sub) (r : k + d = l) (w : l ≤ D ∘ X.π) (F : f ∈ X.sec d) (m : x ∈ X.spread D A.obj k) :
    X.times E k l f x ∈ X.spread D A.obj l := by
  induction F using sec_induction with
  | zero => rw [times_zero]; exact zero_mem _
  | add f g F G h k => rw [times_add r w F G (spread_mono A.le_top m)]; exact add_mem h k
  | term e ν s _ q h => induction m using spread_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ h k => rw [map_add]; exact add_mem h k
    | term a μ v _ p m =>
      have t := degree_add p q r
      rw [times_term p q r w (A.le_top _ m)]; exact term_mem t w (A.act_mem rfl (le_window t w).1 h m)

theorem times_mul {d' l'} (r : k + d = l) (r' : l + d' = l') (w' : l' ≤ D ∘ X.π) (F : f ∈ X.sec d') (G : g ∈ X.sec d)
    (m : x ∈ X.spread D E.top k) : X.times E k l' (f * g) x = X.times E l l' f (X.times E k l g x) := by
  have w := le_self_add.trans (r'.trans_le w')
  have t : k + (d' + d) = l' := by rw [← r', ← r]; abel
  induction F using sec_induction with
  | zero => simp
  | add f f' F F' h k => rw [add_mul, times_add t w' (X.mul_mem F G) (X.mul_mem F' G) m, h, k, times_add r' w' F F' (times_mem E.whole r w G m)]
  | term e' ν' s' F q' h' => induction G using sec_induction with
    | zero => simp only [mul_zero, times_zero, map_zero]
    | add g g' G G' h k => rw [mul_add, times_add t w' (X.mul_mem F G) (X.mul_mem F G') m, h, k, times_add r w G G' m, map_add]
    | term e ν s _ q h => induction m using spread_induction with
      | zero => simp only [map_zero]
      | add x y _ _ h k => simp only [map_add, h, k]
      | term a μ v _ p m =>
        have u := degree_add p q r
        rw [monomial_mul_monomial, times_term p (degree_add q' q rfl) t w' m, times_term p q r w m,
          times_term u q' r' w' (E.act_top rfl (le_window u w).1 h m), ← E.act_mul rfl rfl (le_window (degree_add u q' r') w').1 h' h m,
          add_comm ν', add_comm e', add_assoc, add_assoc]

variable (X E) in
abbrev free : Graded X.sec (D ∘ X.π) where
  L := Power.lin E.L (X.Mon D)
  top := X.spread D E.top
  bot := X.spread D E.bot
  bot_le _ := spread_mono E.bot_le
  act := X.times E
  act_top := times_mem E.whole
  act_bot := times_mem E.null
  act_add := times_add
  act_mul := times_mul
  act_one {k x} w m := by
    induction m using spread_induction with
    | zero => exact map_zero _
    | add x y _ _ h k => rw [map_add, h, k]
    | term a μ v _ p m =>
      exact (times_term (e := 0) (ν := 0) (d := 0) p rfl rfl w m).trans (by rw [add_zero, add_zero, E.act_one (le_window p w).1 m])

theorem coef_times_monomial (r : k + pencilDegree ν = l) (w : l ≤ D ∘ X.π) (m : x ∈ X.spread D E.top k) (ξ) :
    X.coef ξ (X.times E k l (monomial ν 1) x) = if ν ≤ ξ then X.coef (ξ - ν) x else 0 := by
  induction m using spread_induction with
  | zero => simp only [map_zero, ite_self]
  | add x y _ _ h k => simp only [map_add, h, k]; split_ifs <;> simp
  | term a μ v _ p m =>
    have q : (0 : κ → ℕ) ∘ X.π + pencilDegree ν = _ := zero_add _
    have u := le_window p (le_self_add.trans (r.trans_le w))
    rw [times_term p q r w m, add_zero, E.act_one u.1 m, coef_term u.2, coef_term (le_window (degree_add p q r) w).2]
    by_cases h : ν ≤ ξ
    · simp only [h, tsub_eq_iff_eq_add_of_le h, ite_true]
    · rw [ite_eq_right h, ite_eq_right (by rintro rfl; exact h le_add_self)]

theorem coef_times_C (r : k + e ∘ X.π = l) (w : l ≤ D ∘ X.π) (m : x ∈ X.spread D E.top k) (ξ) :
    X.coef ξ (X.times E k l (C s) x) = E.act (X.rest k ξ) (X.rest k ξ + e) s (X.coef ξ x) := by
  induction m using spread_induction with
  | zero => simp only [map_zero]
  | add x y _ _ h k => simp only [map_add, h, k]
  | term a μ v _ p m =>
    have u := le_window p (le_self_add.trans (r.trans_le w))
    rw [C_apply, times_term (e := e) (ν := 0) p rfl r w m, add_zero, coef_term u.2, coef_term u.2]
    split_ifs with h
    · rw [h, rest_eq p]
    · rw [map_zero]

end SteinbergRankThree.Picard.Slices.Nets.Cover
