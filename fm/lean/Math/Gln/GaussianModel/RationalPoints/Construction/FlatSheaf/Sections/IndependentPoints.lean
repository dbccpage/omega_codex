import Gln.GaussianModel.Foundations.Slopes.TensorSlopes02

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology MeasureTheory Finset
variable {L : Lin} [World L] {ι : Type} [Finite ι] {B E X Y : L.Sub ι} {A A' : ℕ → L.Sub ι} {Q Q' : L.Sub Unit} {J : ℕ → L.Sub Unit} {s : Finset ℕ}
  {S : Set Site} {e ν : ℝ}

theorem rk_and_ht_of_h0 (q : IsSubbundlePair X Y) {r d : ℝ} (h : Tendsto (fun a => h0 X Y a - (d + a * r)) atTop (𝓝 0)) : rk Y - rk X = r ∧ ht X - ht Y = d := by
  have t : Tendsto (fun a => ht X - ht Y - d + a * (rk Y - rk X - r)) atTop (𝓝 0) := by
    simpa using (h.sub (tendsto_h1 q)).congr (f₂ := fun a => ht X - ht Y - d + a * (rk Y - rk X - r)) fun a => by linarith [h0_sub_h1 X Y a]
  have u := tendsto_const_nhds_iff.1 (((t.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).sub t).congr (f₂ := fun _ => rk Y - rk X - r)
    fun a => by simp; ring)
  rw [sub_self] at u
  simp only [u, mul_zero, add_zero, tendsto_const_nhds_iff] at t
  constructor <;> linarith

structure Single (Q' Q : L.Sub Unit) (e ν : ℝ) : Prop where
  subq : IsSubbundlePair Q' Q
  h0_eq (a) : h0 Q' Q a = e * max (a - ν) 0

namespace Single
variable (h : Single Q' Q e ν)
include h

theorem rk_and_ht : rk Q - rk Q' = e ∧ ht Q' - ht Q = -(ν * e) :=
  rk_and_ht_of_h0 h.subq (tendsto_const_nhds.congr' ((eventually_ge_atTop ν).mono fun a l => by simp [h.h0_eq, l]; ring))

theorem h0_adds {X' Y' : L.Sub ι} (p : Adds X Y Q' Q X' Y') (a) : h0 X' Y' a = e * h0 X Y (a - ν) := by
  have n : 0 ≤ e := h.rk_and_ht.1 ▸ sub_nonneg.2 (rk_mono h.subq.le)
  have : slopes Q' Q = e.toNNReal • .dirac (-ν) :=
    slopes_eq h.subq ((integrable_dirac (by simp)).smul_measure_nnreal) fun a => by simp [h.h0_eq, NNReal.smul_def, n, neg_add_eq_sub]
  simp [p.symm.h0_eq, this, NNReal.smul_def, n, neg_add_eq_sub]

end Single

theorem excess_finsetInf_le₅ (B : L.Sub ι) (A A' : ℕ → L.Sub ι) (s : Finset ℕ) : exc (B ⊓ s.inf A') (B ⊓ s.inf A) ≤ ∑ k ∈ s, exc (A' k) (A k) := by
  refine (excess_inf_inf ..).trans ?_
  rw [excess_self₃, zero_add]
  induction s using Finset.induction with
  | empty => simp
  | insert k s n h => grw [inf_insert, inf_insert, sum_insert n, excess_inf_inf, h]

theorem h0_finsetInf_le (b : Bdl B) (q : ∀ k ∈ s, IsSubbundlePair (A k) (A' k)) (r : rk (B ⊓ s.inf A') - rk (B ⊓ s.inf A) = ∑ k ∈ s, (rk (A' k) - rk (A k))) (a) :
    h0 (B ⊓ s.inf A) (B ⊓ s.inf A') a ≤ ∑ k ∈ s, h0 (A k) (A' k) a ∧ ∑ k ∈ s, h1 (A k) (A' k) a ≤ h1 (B ⊓ s.inf A) (B ⊓ s.inf A') a := by
  have u : IsSubbundlePair (B ⊓ s.inf A) (B ⊓ s.inf A') := ⟨Bdl.inf b (Bdl.finsetInf fun k m => (q k m).1), Bdl.inf b (Bdl.finsetInf fun k m => (q k m).2),
    inf_le_inf_left _ (inf_mono_fun fun k m => (q k m).le)⟩
  have p (k : s) := q k k.2
  have v : IsSubbundlePair (.pi fun k : s => A k) (.pi fun k : s => A' k) :=
    ⟨Bdl.pi fun k => (p k).1, Bdl.pi fun k => (p k).2, fun x m => Lin.Sub.mem_pi.2 fun k => (p k).le (Lin.Sub.mem_pi.1 m k)⟩
  let f : Mat ι (s × ι) := .pull Prod.snd
  have c (A : ℕ → L.Sub ι) : (Lin.Sub.pi fun k : s => A k).comap f = s.inf A := by ext; simp [f]
  have l : (B ⊓ s.inf A').map f ≤ .pi fun k : s => A' k := map_le_iff.2 (inf_le_right.trans (c A').ge)
  have i : B ⊓ s.inf A' ⊓ (Lin.Sub.pi fun k : s => A k).comap f = B ⊓ s.inf A := by
    rw [c, inf_assoc, inf_eq_right.2 (inf_mono_fun fun k m => (q k m).le)]
  have o : (B ⊓ s.inf A').map f ⊔ (.pi fun k : s => A k) = .pi fun k : s => A' k := by
    refine eq_of_le_of_rk_le (sup_le l v.le) ?_
    have x := rk_exact f (B ⊓ s.inf A')
    have y := rk_exact f (B ⊓ s.inf A' ⊓ (Lin.Sub.pi fun k : s => A k).comap f)
    rw [map_inf_comap, inf_assoc _ _ (ker f), inf_eq_right.2 (comap_mono f bot_le), i] at y
    have z := rk_sup_add_inf ((B ⊓ s.inf A').map f) (.pi fun k : s => A k)
    rw [← sum_coe_sort, sum_sub_distrib] at r
    rw [rk_pi] at z ⊢; linarith
  have x := h0_le_of_injective u v l i a
  have y := h1_le_of_surjective u v (map_le_iff.2 (i ▸ inf_le_right)) o a
  rw [h0_pi p] at x
  refine ⟨by rwa [← sum_coe_sort], le_trans (le_of_eq ?_) y⟩
  have z := h0_sub_h1 (.pi fun k : s => A k) (.pi fun k : s => A' k) a
  have w := sum_congr (s₁ := univ) rfl fun (k : s) _ => h0_sub_h1 (A k) (A' k) a
  rw [h0_pi p, ht_pi fun k => (p k).1, ht_pi fun k => (p k).2, rk_pi, rk_pi] at z
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at w
  rw [← sum_coe_sort]; linarith

def box (Q : L.Sub Unit) (J : ℕ → L.Sub Unit) (E : L.Sub ι) (s : Finset ℕ) (A : ℕ → L.Sub ι) : L.Sub ι :=
  E ⊓ Q.pow ι ⊓ s.inf fun k => (J k).pow ι ⊔ A k ⊓ Q.pow ι

theorem box_mono (l : ∀ k ∈ s, A k ≤ A' k) : box Q J E s A ≤ box Q J E s A' :=
  inf_le_inf_left _ (inf_mono_fun fun k m => sup_le_sup_left (inf_le_inf_right _ (l k m)) _)

theorem box_self : box Q J E s (fun _ => E) = E ⊓ Q.pow ι := inf_eq_left.2 (Finset.le_inf fun _ _ => le_sup_right)
theorem box_bot : box Q J E s (fun _ => ⊥) = E ⊓ (Q ⊓ s.inf J).pow ι := by
  simp only [box, bot_inf_eq, sup_bot_eq]; ext; simp only [Lin.Sub.mem_inf, mem_finsetInf, Lin.Sub.mem_pow]; aesop

structure Independent (Q : L.Sub Unit) (J : ℕ → L.Sub Unit) (s : Finset ℕ) (S : Set Site) (e ν : ℝ) : Prop where
  on : On S Q
  on_J (k) : On S (J k)
  one (k) : Single (J k) Q e ν
  all : Single (Q ⊓ s.inf J) Q (s.card * e) ν

namespace Independent
variable (h : Independent Q J s S e ν)
include h

private theorem rk_layer (k) (o : On Sᶜ X) : rk ((J k).pow ι ⊔ X ⊓ Q.pow ι) = Nat.card ι * rk (J k) + rk X * e := by
  rw [rk_layer_pow (On.indep_compl h.on o).symm (On.indep_compl (h.on_J k) o).symm (h.one k).subq.le, (h.one k).rk_and_ht.1]

private theorem on_all : On S (Q ⊓ s.inf J) := Class.inf _ h.on (Class.finsetInf _ fun k _ => h.on_J k)

private theorem rk_le (o : ∀ k, On Sᶜ (A k)) (o' : ∀ k, On Sᶜ (A' k)) (l : ∀ k, A k ≤ A' k) :
    rk (box Q J E s A') - rk (box Q J E s A) ≤ e * (∑ k ∈ s, rk (A' k) - ∑ k ∈ s, rk (A k)) := by
  rw [← excess_of_ge₂ (box_mono fun k _ => l k), ← sum_sub_distrib, mul_sum]
  refine (excess_finsetInf_le₅ ..).trans (sum_le_sum fun k _ => ?_)
  rw [excess_of_ge₂ (sup_le_sup_left (inf_le_inf_right _ (l k)) _), h.rk_layer k (o k), h.rk_layer k (o' k)]; linarith

variable (oe : On Sᶜ E) (o : ∀ k, On Sᶜ (A k))
include oe o

theorem rk_box (l : ∀ k, A k ≤ E) : rk (box Q J E s A) = rk E * (rk Q - s.card * e) + e * ∑ k ∈ s, rk (A k) := by
  have x := h.rk_le (E := E) o (fun _ => oe) l
  have y := h.rk_le (E := E) (fun _ => Class.bot _) o fun _ => bot_le
  rw [box_self, rk_inf_pow (On.indep_compl h.on oe).symm] at x
  rw [box_bot, rk_inf_pow (On.indep_compl h.on_all oe).symm, show rk (Q ⊓ s.inf J) = rk Q - s.card * e by linarith [h.all.rk_and_ht.1]] at y
  simp only [sum_const, nsmul_eq_mul, rk_bot] at x y; linarith

variable (b : Bdl E) (o' : ∀ k, On Sᶜ (A' k)) (q : ∀ k, IsSubbundlePair (A k) (A' k)) (l : ∀ k, A' k ≤ E)
include b o' q l

private theorem h0_le (a) : h0 (box Q J E s A) (box Q J E s A') a ≤ e * ∑ k ∈ s, h0 (A k) (A' k) (a - ν) ∧
    ht (box Q J E s A) - ht (box Q J E s A') - e * (∑ k ∈ s, (ht (A k) + ν * rk (A k)) - ∑ k ∈ s, (ht (A' k) + ν * rk (A' k))) ≤
      h0 (box Q J E s A) (box Q J E s A') a - e * ∑ k ∈ s, h0 (A k) (A' k) (a - ν) := by
  have p k := adds_layer (q k) (h.one k).subq (On.indep_compl (Class.prod _ (h.on_J k) h.on) (Class.prod _ (o k) (o' k))).symm
  have r : rk (box Q J E s A') - rk (box Q J E s A) = ∑ k ∈ s, (rk ((J k).pow ι ⊔ A' k ⊓ Q.pow ι) - rk ((J k).pow ι ⊔ A k ⊓ Q.pow ι)) := by
    simp only [h.rk_box oe o' l, h.rk_box oe o fun k => (q k).le.trans (l k), h.rk_layer _ (o _), h.rk_layer _ (o' _), add_sub_add_left_eq_sub,
      sum_sub_distrib, ← sum_mul]; ring
  obtain ⟨x, y⟩ := h0_finsetInf_le (Bdl.inf b (Bdl.pow h.all.subq.2)) (fun k _ => (p k).isSubbundlePair_tensor) r a
  have z := h0_sub_h1 (box Q J E s A) (box Q J E s A') a
  have d k : ht ((J k).pow ι ⊔ A k ⊓ Q.pow ι) - ht ((J k).pow ι ⊔ A' k ⊓ Q.pow ι) = e * ((ht (A k) + ν * rk (A k)) - (ht (A' k) + ν * rk (A' k))) := by
    rw [(p k).ht_eq, (h.one k).rk_and_ht.1, (h.one k).rk_and_ht.2]; ring
  have w := sum_congr (s₁ := s) rfl fun k _ => h0_sub_h1 ((J k).pow ι ⊔ A k ⊓ Q.pow ι) ((J k).pow ι ⊔ A' k ⊓ Q.pow ι) a
  simp only [d, (h.one _).h0_adds (p _)] at w x
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← r, sum_sub_distrib] at w
  rw [← mul_sum] at x
  exact ⟨x, by unfold box at *; linarith⟩

theorem h0_box (a) : h0 (box Q J E s A) (box Q J E s A') a = e * ∑ k ∈ s, h0 (A k) (A' k) (a - ν) := by
  have x := h.h0_le oe (fun _ => Class.bot _) b o (fun k => isSubbundlePair_bot (q k).1) (fun k => (q k).le.trans (l k)) a
  have y := h.h0_le oe o b o' q l a
  have z := h.h0_le oe o' b (fun _ => oe) (fun k => ⟨(q k).2, b, l k⟩) (fun _ => le_rfl) a
  have t : ht (box Q J E s fun _ => ⊥) - ht (box Q J E s fun _ => E) = -(s.card * e) * (ht E + ν * rk E) := by
    rw [box_bot, box_self, ht_inf_pow b h.all.subq.1 (On.indep_compl h.on_all oe).symm, ht_inf_pow b h.all.subq.2 (On.indep_compl h.on oe).symm]
    linear_combination rk E * h.all.rk_and_ht.2 - ht E * h.all.rk_and_ht.1
  simp only [sum_const, nsmul_eq_mul, rk_bot, ht_bot] at x z
  linarith [x.1, x.2, y.1, y.2, z.1, z.2]

end Independent
end GaussianFoundations.Points.Construction.Flat
