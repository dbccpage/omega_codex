import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cuts.GeneratedSubspaces

noncomputable section

namespace SteinbergRankThree.Picard.Slices
open GaussianFoundations Lin.Map

variable {ι S : Type} [DecidableEq ι] [CommRing S] {D d a b c e : ι → ℕ} {s : S} {R : Pencils ι S} {E : Graded R.sec D} {X : E.L.Sub Unit}
  {F F' F'' : (ι → ℕ) → E.L.Sub Unit} {k : ι}

def Maps (F F' : (ι → ℕ) → E.L.Sub Unit) (e : ι → ℕ) (s : S) : Prop := ∀ ⦃a b⦄, a + e = b → b ≤ D → times E a b s (F a) ≤ F' b

def Stable (F : (ι → ℕ) → E.L.Sub Unit) : Prop := ∀ ⦃a b s⦄, R.Hom a b s → b ≤ D → times E a b s (F a) ≤ F b

variable [Complete E.L] {δ : ℝ} {H : Heart R E d δ}

theorem Stable.gen_le (h : Stable F) (l : b ≤ D) (x : X ≤ F a) : gen E a b X ≤ F b := (gen_mono x).trans (Slices.gen_le.2 fun _ m => h m l)

namespace Heart.Good

variable (g : H.Good F) (g' : H.Good F')
include g

theorem succ (l : a + Pi.single k 1 ≤ D) : F (a + Pi.single k 1) = raise E a k (F a) := H.generated g l

theorem le_of_raise (l : a + Pi.single k 1 ≤ D) (x : X ≤ E.top a) (h : raise E a k X ≤ F (a + Pi.single k 1)) : X ≤ F a := fun y m =>
  H.saturated g l (x m) (Fin.forall_fin_two.2 ((sup_le_iff.1 h).imp (· (mem_image.2 ⟨y, m, rfl⟩)) (· (mem_image.2 ⟨y, m, rfl⟩))))

variable [Fintype ι]

theorem le_gen (p : a ≤ b) (l : b ≤ D) : F b ≤ gen E a b (F a) := by
  refine degree_induction (P := fun b => F b ≤ gen E a b (F a)) p ((times_one (p.trans l) (H.le_top g a)).ge.trans (R.hom_one a).le_gen) fun c k _ q h => ?_
  grw [g.succ (q.trans l), h, ← gen_gen (b := c) (q.trans l) (H.le_top g a)]
  exact sup_le (R.hom_x ..).le_gen (R.hom_x ..).le_gen

theorem gen_le (sp : Spans E e) (p : a + e ≤ b) (q : b ≤ c) (l : c ≤ D) (x : X ≤ E.top a) (h : gen E a b X ≤ F b) : gen E a c X ≤ F c :=
  degree_induction (P := fun c => gen E a c X ≤ F c) q h fun c k q r h => by grw [sp (p.trans q) (r.trans l) x, h, g.succ (r.trans l)]

theorem gen_le_gen (sp : Spans E e) (p : a ≤ b) (q : b + e ≤ c) (l : c ≤ D) : gen E a c (F a) ≤ gen E b c (F b) := by
  refine degree_induction (P := fun b => _ ≤ gen E b c (F b)) p le_rfl fun a k _ r h => h.trans ?_
  obtain ⟨u, h⟩ := exists_add_of_le (le_trans (by gcongr) q : a + Pi.single k 1 + e ≤ c)
  obtain rfl : c = a + e + u + Pi.single k 1 := by rw [h]; abel
  grw [sp le_self_add l (H.le_top g a), raise_gen l (H.le_top g a), g.succ (r.trans (le_self_add.trans (q.trans l)))]

include g'

theorem maps (m : s ∈ R.sec e) (p : a + e = b) (l : b ≤ D) (h : times E a b s (F a) ≤ F' b) : Maps F F' e s := by
  let P (a) := times E a (a + e) s (F a) ≤ F' (a + e)
  have key {a} (l : a + e ≤ D) : P a ↔ P 0 := degree_induction (P := (P · ↔ P 0)) (a := 0) (by simp) .rfl fun c k _ q h => by
    replace q : c + e + Pi.single k 1 ≤ D := by grw [add_right_comm, q, l]
    have hom : R.Hom c _ s := ⟨e, rfl, m⟩
    rw [← h]; unfold P
    rw [add_right_comm, g.succ (le_trans (by simp) q), ← hom.raise_times q (H.le_top g c)]
    exact ⟨g'.le_of_raise q (hom.times_le (le_self_add.trans q) (H.le_top g c)), fun h => by grw [h, g'.succ q]⟩
  subst p; rintro c _ rfl q; exact (key q).2 ((key l).1 h)

theorem excess_le_four_pow_mul (p : a ≤ D) (q : b ≤ D) : exc (F b) (F' b) ≤ 4 ^ (∑ k, D k) * exc (F a) (F' a) := by
  let f (a) := exc (F a) (F' a)
  have step {a k} (l : a + Pi.single k 1 ≤ D) : f (a + Pi.single k 1) ≤ 2 * f a ∧ f a ≤ 2 * f (a + Pi.single k 1) := by
    have e {F} (g : H.Good F) : F a = (E.act a (a + Pi.single k 1) (R.x k 0)).preimage (F (a + Pi.single k 1)) ⊓
        (E.act a (a + Pi.single k 1) (R.x k 1)).preimage (F (a + Pi.single k 1)) ⊓ E.top a :=
      le_antisymm (by simp [← image_le_iff, H.generated g l, H.le_top g a])
        (g.le_of_raise l inf_le_right (sup_le (image_le_iff.2 (by order)) (image_le_iff.2 (by order))))
    unfold f; constructor
    · grw [H.generated g l, H.generated g' l, excess_sup_sup, excess_image_le₄, excess_image_le₄, two_mul]
    · rw [e g, e g']; grw [excess_inf_right_le, excess_inf_inf, excess_preimage_le₄, excess_preimage_le₄, two_mul]
  have key {a} (l : a ≤ D) : f a ≤ 2 ^ (∑ k, a k) * f 0 ∧ f 0 ≤ 2 ^ (∑ k, a k) * f a := by
    refine degree_induction (P := fun a => f a ≤ 2 ^ (∑ k, a k) * f 0 ∧ f 0 ≤ 2 ^ (∑ k, a k) * f a) (a := 0) (by simp) (by simp) fun c k _ q h => ?_
    have := step (q.trans l)
    rw [show ∑ i, (c + Pi.single k 1 : ι → ℕ) i = ∑ i, c i + 1 by simp [Finset.sum_add_distrib]]
    exact ⟨by grw [this.1, h.1, pow_succ', mul_assoc], by grw [h.2, this.2, pow_succ, mul_assoc]⟩
  have pos (a) : 0 ≤ f a := exc_nonneg ..
  calc f b ≤ 2 ^ (∑ k, b k) * (2 ^ (∑ k, a k) * f a) := by grw [(key q).1, (key p).2]
    _ ≤ 2 ^ (∑ k, D k) * (2 ^ (∑ k, D k) * f a) := by have := pos a; gcongr; exacts [one_le_two, q _, one_le_two, p _]
    _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num [f]

theorem le (p : a ≤ D) (q : b ≤ D) (h : F a ≤ F' a) : F b ≤ F' b :=
  excess_eq_zero₂.1 (le_antisymm (by simpa [excess_eq_zero₂.2 h] using g.excess_le_four_pow_mul g' p q) (exc_nonneg ..))

omit g' in
theorem stable (sp : Spans E e) (p : e ≤ c) (l : c ≤ D) (h : gen E 0 c (F 0) ≤ F c) : Stable F := by
  rintro a _ s ⟨b, rfl, m⟩ q
  replace l : b ⊔ c ≤ D := sup_le (le_add_self.trans q) l
  obtain ⟨u, w⟩ := exists_add_of_le (le_sup_left : b ≤ b ⊔ c)
  replace w := (w.trans (add_comm ..)).symm
  refine g.maps g m w l ?_ rfl q
  grw [Pencils.Hom.le_gen ⟨b, w, m⟩, g.le_gen (a := 0) (b := u) (by simp) (le_self_add.trans (w.trans_le l)), gen_gen l (H.le_top g 0)]
  exact g.gen_le sp (by simpa) le_sup_right l (H.le_top g 0) h

end Heart.Good

end SteinbergRankThree.Picard.Slices
