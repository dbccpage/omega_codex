import Gln.GaussianModel.SteinbergForms.Descent.Transport.Towers.Grading
import Gln.GaussianModel.SteinbergForms.Descent.Transport.TypeConvergence

noncomputable section

namespace SteinbergForms.Descent.Transport
open GaussianFoundations Lin.Sub Cx Filter Topology Finset

variable {Ω F : Lin} [Tensor Ω] [Tensor F] {J J' W : Type} [Preorder J] [Preorder J'] {A E : Cx Ω J} {X : Ω.Sub Unit} {n : ℤ} {j : J} {B : FreeIntComplex}

theorem h_eq_cycles : E.h n j = rk (E.cycles n j) + rk (E.cycles (n - 1) j) - rk (E.sub (n - 1) j) := by
  rw [h_eq, ← rk_exact E.d (E.sub (n - 1) j), cycles, cycles, bounds]; ring

theorem h_cut (i : ∀ n, Indep (E.sub n j) X) : (E.cut X).h n j = rk X * E.h n j := by
  have c (n) : rk ((E.cut X).cycles n j) = rk (E.cycles n j) * rk X := by
    rw [cycles, inf_right_comm]; exact rk_inf_pow ((i n).inf_left ((Apart X).comap (Class.bot _)))
  rw [h_eq_cycles, h_eq_cycles, c, c, rk_inf_pow (i _)]; ring

theorem below_eq_sum {α : Type*} {Y : α → Cx Ω J'} {k : α → J'} {c : α → ℝ} {s : Finset α} (h : ∀ n, E.h n j = ∑ a ∈ s, c a * (Y a).h n (k a)) (n) :
    E.below n j = ∑ a ∈ s, c a * (Y a).below n (k a) :=
  eq_of_succ (f := (E.below · j)) (g := fun n => ∑ a ∈ s, c a * (Y a).below n (k a))
    (by filter_upwards [E.eventually_below, s.eventually_all.2 fun a _ => (Y a).eventually_below] with n p q; simp +contextual [p, q])
    (fun n e => by simp only [below_succ, mul_sub, sum_sub_distrib, h, e]) n

theorem below_eq_mul {Y : Cx Ω J'} {k c} (h : ∀ n, E.h n j = c * Y.h n k) (n) : E.below n j = c * Y.below n k := by
  simpa using below_eq_sum (Y := fun _ : Unit => Y) (k := fun _ => k) (c := fun _ => c) (s := univ) (by simpa using h) n

theorem below_cut (i : ∀ n, Indep (E.sub n j) X) : (E.cut X).below n j = rk X * E.below n j := below_eq_mul (fun _ => h_cut i) n

theorem sum_h_le (s : Finset ℤ) : ∑ n ∈ s, E.h n j ≤ E.size j := by
  rw [size, finsum_eq_sum_of_support_subset (s := s ∪ (E.finite_h j).toFinset) _ (by simp)]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => h_nonneg ..

theorem size_le {c} (h : ∀ s : Finset ℤ, ∑ n ∈ s, E.h n j ≤ c) : E.size j ≤ c := (finsum_eq_sum _ (E.finite_h j)).trans_le (h _)

theorem abs_below_sub_le {Y : Cx F J} {c} (h : ∀ s : Finset ℤ, ∑ n ∈ s, |E.h n j - Y.h n j| ≤ c) : |E.below n j - Y.below n j| ≤ c := by
  obtain ⟨m, l, p, q⟩ := ((eventually_le_atBot n).and (E.eventually_below.and Y.eventually_below)).exists
  refine le_trans ?_ (h (Ico m n))
  induction n, l using Int.leInduction with
  | base => simp [p, q]
  | succ n l k => grw [below_succ, below_succ, sub_sub_sub_comm, abs_sub, k, ← insert_Ico_right_eq_Ico_add_one l, sum_insert (by simp)]

theorem below_le_size : E.below n j ≤ E.size j := by
  have := abs_below_sub_le (E := E) (Y := .zero Ω J) (n := n) (j := j) fun s => le_of_eq_of_le (by simp [abs_of_nonneg (h_nonneg E ..)]) (sum_h_le (E := E) (j := j) s)
  rw [below_eq_mul (E := .zero Ω J) (Y := E) (k := j) (c := 0) (by simp)] at this; simpa using le_of_abs_le this

theorem size_cone_le (f : A.Hom E) {D : Finset ℤ} {c} (a : ∀ n ∉ D, A.sub n j = ⊥) (e : ∀ n ∉ D, E.sub n j = ⊥)
    (h : ∀ n ∈ D, rk (A.sub n j) + rk (E.sub n j) - 2 * rk ((A.sub n j).map f.mat) ≤ c) : f.cone.size j ≤ #D * c := by
  have l (n) : rk ((A.sub n j).map f.mat) ≤ rk (E.sub n j) := rk_mono (map_le_iff.2 fun _ => f.mem)
  have b (n) : rk ((A.sub n j).map f.mat) ≤ rk (f.cone.bounds n j) := le_trans (rk_mono (b := (f.cone.bounds n j).map .snd) (map_le_iff.2 fun x m =>
    ⟨_, ⟨Sum.elim x 0, mem_prod.2 ⟨by simpa using m, by simp⟩, rfl⟩, by simp [← Pi.zero_def]⟩)) (rk_map_le .snd _)
  have k {g : ℤ → ℝ} (p : ∀ n, 0 ≤ g n) (z : ∀ n ∉ D, g n = 0) (s) : ∑ n ∈ s, g n ≤ ∑ n ∈ D, g n :=
    (sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => p _).trans (sum_subset subset_union_right fun n _ => z n).ge
  refine size_le fun s => le_trans ?_ ((sum_le_sum h).trans (by simp))
  have u := k (fun n => sub_nonneg.2 (l n)) (by simp +contextual [a, e]) s
  have v := k (fun n => sub_nonneg.2 (rk_map_le f.mat (A.sub n j))) (by simp +contextual [a]) (s.map (addRightEmbedding 1))
  have := add_le_add u v
  simp only [sum_map, ← sum_add_distrib, addRightEmbedding_apply] at this
  exact (sum_le_sum fun n _ => by rw [h_eq_sub, rk_prod]; linarith [b n, b (n + 1)]).trans (this.trans (sum_le_sum fun _ _ => by linarith))

section
variable [DecidableEq J] (ω : Oper Ω B J J') (k : J')

def term (c : ℤ × J) : Ω.Sub B.κ := ((ω.sub k).map (keep (ω.corner · k = c.2))).map (keep fun a => (B.deg a, ω.corner a k) = c)

theorem mem_term {c x} : x ∈ term ω k c ↔ x ∈ ω.sub k ∧ ∀ a, (B.deg a, ω.corner a k) ≠ c → x a = 0 := by
  refine ⟨?_, fun h => ⟨_, ⟨x, h.1, rfl⟩, by ext a; by_cases e : (B.deg a, ω.corner a k) = c; exacts [by simp [← e], by simp [e, h.2]]⟩⟩
  rintro ⟨_, ⟨x, m, rfl⟩, rfl⟩; refine ⟨?_, by simp +contextual⟩
  convert ω.graded (fun n S => if (n, S) = c then 1 else 0) m using 2 with a
  by_cases e : (B.deg a, ω.corner a k) = c; exacts [by simp [← e], by simp [e]]

theorem keep_mem_term {c : ℤ × J} {x} (h : x ∈ (ω.act E).cycles n k) (z : ∀ i a, B.deg a < c.1 → x (i, a) = 0) :
    (keep fun p : E.ι × _ => (B.deg p.2, ω.corner p.2 k) = c).app x ∈ (E.cycles (n - c.1) c.2).tens (term ω k c) := by
  rw [mem_cycles, Oper.mem_apply] at h
  refine mem_tens.2 ⟨fun a => ?_, fun i => (mem_term ω k).2 ⟨by simpa using ω.graded (fun n S => if (n, S) = c then 1 else 0) (h.1.1 i), by simp +contextual⟩⟩
  obtain rfl | e := eq_or_ne (B.deg a, ω.corner a k) c; swap; simp [e]
  refine mem_cycles.2 ⟨by simpa using h.1.2 a, funext fun i => ?_⟩
  have : B.d.app (fun a => x (i, a)) a = 0 := app_eq_zero fun b r => z i b (by simp [B.support r])
  simpa [this] using congr(B.sign a • $(h.2) (i, a))

theorem mem_of_term {c : ℤ × J} {x} (h : x ∈ (E.sub (n - c.1) c.2).tens (term ω k c)) :
    x ∈ (ω.act E).sub n k ∧ ∀ i a, (B.deg a, ω.corner a k) ≠ c → x (i, a) = 0 := by
  simp only [mem_tens, mem_term] at h
  have z (i) := (h.2 i).2
  rw [Oper.mem_apply]; refine ⟨⟨fun i => (h.2 i).1, fun a => ?_⟩, z⟩
  obtain rfl | e := eq_or_ne (B.deg a, ω.corner a k) c; exacts [h.1 a, by simp [z, e]]

variable (i : ∀ n S, Indep (E.sub n S) ((ω.sub k).map (keep (ω.corner · k = S))))
include i

theorem h_act_le [Fintype B.κ] : (ω.act E).h n k ≤ Nat.card B.κ * ∑ c ∈ univ.image fun a => (B.deg a, ω.corner a k), E.h (n - c.1) c.2 := by
  let t (a) := (B.deg a, ω.corner a k)
  obtain ⟨U, u⟩ : ∃ U : Finset (ℤ × J) → Ω.Sub (E.ι × B.κ), ∀ {s x}, x ∈ U s ↔ ∀ i a, t a ∉ s → x (i, a) = 0 :=
    ⟨fun s => .ker (keep fun p => t p.2 ∉ s), by simp [funext_iff]⟩
  have main (n) (s : Finset (ℤ × J)) : rk ((ω.act E).cycles n k ⊓ U s) ≤ ∑ c ∈ s, rk (E.cycles (n - c.1) c.2) * rk (term ω k c) ∧
      ∑ c ∈ s, rk (E.sub (n - c.1) c.2) * rk (term ω k c) ≤ rk ((ω.act E).sub n k ⊓ U s) := by
    induction s using Finset.induction_on_min_value (Prod.fst : ℤ × J → ℤ) with
    | empty => simp [show U ∅ = ⊥ by ext; simp [u, funext_iff]]
    | insert c s new min ih =>
      have ind : Indep (E.sub (n - c.1) c.2) (term ω k c) := ((Apart _).map (i ..).symm).symm
      have e : U (insert c s) ⊓ .ker (keep fun p => t p.2 = c) = U s := by ext x; simp [u, funext_iff]; clear * - new; grind
      have r (X) := rk_exact (keep fun p : E.ι × _ => t p.2 = c) (X ⊓ U (insert c s))
      simp only [inf_assoc, e] at r
      rw [sum_insert new, sum_insert new, ← rk_tens ind, ← rk_tens (X := E.cycles (n - c.1) c.2) (ind.inf_left ((Apart _).comap (Class.bot _))), ← r, ← r,
        add_comm (rk (_ ⊓ U s)), add_comm (rk (_ ⊓ U s))]
      refine ⟨add_le_add (rk_mono (map_le_iff.2 fun x h => ?_)) ih.1, add_le_add (rk_mono fun x h => ?_) ih.2⟩
      · rw [Lin.Sub.mem_inf, u] at h
        exact Lin.Sub.mem_comap.2 (keep_mem_term ω k h.1 fun i b l => h.2 i b fun m => l.not_ge ((mem_insert.1 m).elim (fun e => (congrArg Prod.fst e).ge) (min _)))
      · obtain ⟨h, z⟩ := mem_of_term ω k h
        exact Lin.Sub.mem_map.2 ⟨x, Lin.Sub.mem_inf.2 ⟨h, u.2 fun i a m => z i a fun e => m (e ▸ mem_insert_self ..)⟩, by ext ⟨i, a⟩; simp +contextual [t, z]⟩
  have all : U (univ.image t) = ⊤ := top_unique fun _ _ => u.2 (by simp)
  replace main (n) := main n (univ.image t)
  simp only [all, inf_top_eq] at main
  grw [h_eq_cycles, (main _).1, (main _).1, ← (main _).2, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun c _ => le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (rk_le_card (term ω k c)) (h_nonneg ..))
  rw [h_eq_cycles, sub_right_comm n 1]; ring

theorem size_act_le {c} (h : ∀ S, E.size S ≤ c) (pos : 0 ≤ c) : (ω.act E).size k ≤ Nat.card B.κ ^ 2 * c := size_le fun s => by
  have := Fintype.ofFinite B.κ
  grw [sum_le_sum fun n _ => h_act_le ω k i, ← mul_sum, sum_comm, sq, mul_assoc]; gcongr
  refine (sum_le_card_nsmul _ _ c fun p _ => le_trans ?_ ((sum_h_le (s.map (Equiv.subRight p.1).toEmbedding)).trans (h p.2))).trans ?_
  exacts [by simp, by grw [nsmul_eq_mul, card_image_le]; simp]

end

def Confined (M : W → Cx Ω J) : Prop := ∀ᶠ n in cofinite, ∀ w j, (M w).sub n j = ⊥

namespace Confined
variable {M N : W → Cx Ω J} (c : Confined M) {l : Filter W} {G : Cx F J}
include c

theorem cut (X : W → Ω.Sub Unit) : Confined fun w => (M w).cut (X w) := c.mono fun _ h _ _ => by simp [h]

theorem cone (d : Confined N) (f : ∀ w, (M w).Hom (N w)) : Confined fun w => (f w).cone := by
  filter_upwards [(add_left_injective 1).tendsto_cofinite.eventually c, d] with n a e w j; ext; simp [a, e, funext_iff]

theorem act (ω : Oper Ω B J J') : Confined fun w => ω.act (M w) := by
  filter_upwards [eventually_all.2 fun a => (sub_left_injective (b := B.deg a)).tendsto_cofinite.eventually c] with n h w j
  exact le_bot_iff.1 fun x m => funext fun p => congrFun (Lin.Sub.mem_bot.1 ((h ..).le ((ω.mem_apply.1 m).2 p.2))) p.1

theorem eventually_sum (t : ∀ n, Tendsto (fun w => (M w).h n j) l (𝓝 (G.h n j))) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ w in l, ∀ s : Finset ℤ, ∑ n ∈ s, |(M w).h n j - G.h n j| ≤ ε := by
  have f := eventually_cofinite.1 (c.and G.eventually_h)
  filter_upwards [(tendsto_finsetSum f.toFinset fun n _ => ((t n).sub_const (G.h n j)).abs).eventually_le_const (u := ε) (by simpa)] with w h s
  refine (sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => abs_nonneg _).trans ((sum_subset subset_union_right fun n _ m => ?_).ge.trans h)
  obtain ⟨a, b⟩ := not_not.1 (mt f.mem_toFinset.2 m)
  rw [b, sub_zero, abs_eq_zero]; exact (h_le_rk.trans (by simp [a])).antisymm (h_nonneg ..)

theorem eventually_below (t : ∀ n, Tendsto (fun w => (M w).h n j) l (𝓝 (G.h n j))) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ w in l, ∀ n, G.below n j ≤ (M w).below n j + ε :=
  (c.eventually_sum t pos).mono fun _ h n => by linarith [neg_le_of_abs_le (abs_below_sub_le (n := n) h)]

end Confined

namespace Tracking
variable {l : Filter W} (t : Tracking Ω F l) {G : Cx F J}

theorem h {x : W → ℤ → Ω.Sub G.ι} (r : ∀ n, t.rel (G.sub n j) (x · n)) (n) :
    Tendsto (fun w => GaussianFoundations.exc (x w n ⊓ .ker G.d) ((x w (n - 1)).map G.d)) l (𝓝 (G.h n j)) := t.exc (t.inf (r n) (t.comap _ t.bot)) (t.map _ (r _))

theorem act {x : W → ℤ → J → Ω.Sub G.ι} (r : ∀ n j, t.rel (G.sub n j) (x · n j)) (ω : Oper Ω B J J') (e : GaussianFoundations.Hom Ω F)
    (c : ∀ j, t.rel (e (ω.sub j)) fun _ => ω.sub j) (n j) : t.rel (((ω.map e).act G).sub n j) fun w => ω.apply (fun m => x w (n - m)) j :=
  t.inf (t.pi fun _ => c j) (t.inter fun _ => t.comap _ (r ..))

end Tracking
end SteinbergForms.Descent.Transport
