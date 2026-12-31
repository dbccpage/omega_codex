import Gln.GaussianModel.SteinbergForms.Descent.Kernels.Basic
import Gln.GaussianModel.SteinbergForms.Descent.Complexes.EulerCharacteristic

noncomputable section
namespace SteinbergForms.Descent
open GaussianFoundations Lin.Sub Filter Function

variable {Ω Ω' : Lin} {J I Λ : Type} [Preorder J] [DecidableEq I] [DecidableEq Λ] {j : Λ → ℤ} {l : Λ} {a b c : ℤ}

namespace Kernel
variable {K K' : Kernel Ω I Λ}

theorem Exact.cone {s : Form Ω Λ} (h : K.Exact (j - s.width) l) (h' : K.Exact j l) (C) : (K.cone s C).Exact j l := by
  constructor <;> rintro (p | i) <;> simp only [add_sub_right_comm]
  exacts [h.sup, h'.sup, h.inf, h'.inf]

theorem Exact.map (h : K.Exact j l) (φ : GaussianFoundations.Hom Ω Ω') : (K.map φ).Exact j l := ⟨h.1, h.2⟩

theorem exact_test (σ : I → Form Ω Λ) (k : List I) (h : ∀ k' : List I, k'.Sublist k → K.Exact (j - (k'.map fun i => (σ i).width).sum) l) :
    (K.test σ k).Exact j l := by
  induction k generalizing j with
  | nil => simpa using h [] .slnil
  | cons i k H => exact (H fun k' s => by simpa [sub_sub] using h (i :: k') (by simpa using s)).cone (H fun k' s => h k' (s.cons _)) _

theorem Only.ignores {L} (o : K.Only L) (n : l ∉ L) : (∀ i, K.move (Pi.single l 1) i = i) ∧ ∀ j, K.box (j + Pi.single l 1) = K.box j :=
  have e (k) (m : k ∈ L) : (Pi.single l 1 : Λ → ℤ) k = 0 := Pi.single_eq_of_ne (ne_of_mem_of_not_mem m n) _
  ⟨o.move e, fun _ => o.box (by simpa using e)⟩

theorem Exact.mul {L} (h : K.Exact j l) (h' : K'.Exact j l) (o : K.Only L) (o' : K'.Only Lᶜ) : (K.mul K').Exact j l := by
  have := @h.sup; have := @h.inf; have := @h'.sup; have := @h'.inf
  by_cases m : l ∈ L
  · constructor <;> simp only [o'.ignores (not_not.2 m)] <;> grind
  · constructor <;> simp only [o.ignores m] <;> grind

theorem Exact.family (h : K.Exact j l) {F : Family Ω J Λ} (p : F.ι → K.κ) (m : ∀ a i, p (F.move a i) = K.move a (p i))
    (z : ∀ {j n S x}, x ∈ F.sub j n S → ∀ i, ¬K.box j (p i) → x i = 0)
    (k : ∀ {j j' n S x} a i y, x ∈ F.sub j n S → (∀ c, ¬K.box j' (p c) → y c = 0) →
      (∃ s t : ℤ, ∀ c, (K.box i (p (F.move a c)) → y c = s • x (F.move a c)) ∧ (¬K.box i (p (F.move a c)) → y c = t • x (F.move a c))) → y ∈ F.sub j' n S) :
    F.Exact j l := by
  classical
  have e : (0 : Λ → ℤ) ≤ Pi.single l 1 := by simp
  refine ⟨fun n S => le_antisymm (fun x h' => ?_) (sup_le (F.sub_mono (by simp) n S) (map_le_iff.2 fun x h => by simpa using F.move_mem e le_rfl h)),
    fun n S => le_antisymm (le_inf (F.sub_mono (by simp) n S) fun x h => by simpa using F.move_mem e le_rfl h) fun x h' => ?_⟩
  · refine mem_sup.2 ⟨_, k 0 j (fun c => if K.box j (p c) then x c else 0) h' (by simp +contextual) ⟨1, 0, by simp +contextual⟩, _,
      Lin.Sub.mem_map.2 ⟨_, k (-Pi.single l 1) j (fun c => if K.box j (p (F.move (-Pi.single l 1) c)) then 0 else x (F.move (-Pi.single l 1) c)) h' (fun c n => ?_)
        ⟨0, 1, by simp +contextual⟩, rfl⟩, ?_⟩
    · exact ite_eq_left_iff.2 fun b => z h' _ fun q => (h.sup q).elim b (by simpa [m, ← K.move_add] using n)
    · ext c; simp [← F.move_add]; split <;> simp
  · refine k 0 j x h'.1 (fun c n => ?_) ⟨1, 1, by simp⟩
    have z₁ := z h'.1 c
    have z₂ := z (Lin.Sub.mem_comap.1 h'.2) (F.move (-Pi.single l 1) c)
    have := @h.inf (p (F.move (-Pi.single l 1) c))
    simp only [← m, Mat.pull_app, ← F.move_add, add_neg_cancel, F.move_zero] at this z₂; tauto

theorem mix_mem (K : Kernel Ω I Λ) (a i) {s t : ℤ} {x y : K.κ → Ω.M} (h : x ∈ K.sub)
    (e : ∀ c, (K.box i (K.move a c) → y c = s • x (K.move a c)) ∧ (¬K.box i (K.move a c) → y c = t • x (K.move a c))) : y ∈ K.sub := by
  classical
  convert K.move_mem a (add_mem (zsmul_mem h t) (zsmul_mem (K.box_mem i (y := fun c => if K.box i c then x c else 0) h
    (by simp +contextual) (by simp +contextual)) (s - t))) with c
  by_cases b : K.box i (K.move a c) <;> simp [b, e c, sub_smul]

theorem Exact.act (h : K.Exact j l) (G) : (K.act G).Exact j l := by
  refine h.family Prod.snd (by simp) (fun m p => mem_within.1 (mem_right.1 m.1 p.1).2 p.2) ?_
  rintro j j' n S x a i y m z ⟨s, t, e⟩
  refine ⟨mem_right.2 fun g => ⟨K.mix_mem a i (mem_right.1 m.1 g).1 fun c => e (g, c), mem_within.2 fun c => z (g, c)⟩, mem_inter.2 fun c => ?_⟩
  have := mem_inter.1 m.2 (K.move a c)
  simp only [deg_move, corner_move, Lin.Sub.mem_comap, Mat.pull_app] at this ⊢
  by_cases b : K.box i (K.move a c)
  · simp only [fun g => (e (g, c)).1 b]; exact zsmul_mem this s
  · simp only [fun g => (e (g, c)).2 b]; exact zsmul_mem this t

theorem Exact.spaces (h : K.Exact j l) : (K.spaces J).Exact j l := by
  refine h.family id (by simp) (fun m => mem_within.1 m.1.2) ?_
  rintro j j' n S x a i y m z ⟨s, t, e⟩
  refine ⟨⟨K.mix_mem a i m.1.1 e, mem_within.2 z⟩, mem_within.2 fun c d => ?_⟩
  have := e c
  simp only [mem_within.1 m.2 (K.move a c) (by simpa using d), smul_zero] at this; tauto

def gap (f : ℤ → ℝ) (a b c : ℤ) : ℝ := (c - b) * f a + (b - a) * f c - (c - a) * f b

theorem gap_nonneg {f : ℤ → ℝ} (p : a ≤ b) (q : b ≤ c) (h : ∀ i, a ≤ i → i + 1 < c → 2 * f (i + 1) ≤ f i + f (i + 1 + 1)) : 0 ≤ gap f a b c := by
  have k (i) (p : a ≤ i) (q : i < c) : f i - f a ≤ (i - a) * (f (i + 1) - f i) := by
    induction i, p using Int.leInduction with
    | base => simp
    | succ i p H =>
      have := H (by omega); have := h i p q; have : (a : ℝ) ≤ i := mod_cast p
      push_cast; nlinarith
  clear h
  induction c, q using Int.leInduction with
  | base => simp [gap]
  | succ c q H =>
    obtain rfl | p := p.eq_or_lt
    · simp [gap]
    have H := H fun i p q => k i p (by omega)
    have k := k c (by omega) (by omega)
    rify at p q; unfold gap at *; push_cast
    refine nonneg_of_mul_nonneg_right ?_ (sub_pos.2 (p.trans_le q))
    linarith [mul_nonneg (show (0 : ℝ) ≤ c + 1 - a by linarith) H, mul_le_mul_of_nonneg_left k (sub_pos.2 p).le]

end Kernel

open Kernel

namespace Family
variable (F : Family Ω J Λ) (l) {X Y : Ω.Sub F.ι}

theorem map_t (a) (X : Ω.Sub F.ι) : X.map (F.t a) = X.comap (F.t (-a)) := by
  ext x
  simp only [Lin.Sub.mem_map, Lin.Sub.mem_comap, Mat.pull_app]
  exact ⟨by rintro ⟨y, m, rfl⟩; simpa [← F.move_add], fun m => ⟨_, m, by simp [← F.move_add]⟩⟩

def grow (X : Ω.Sub F.ι) : Ω.Sub F.ι := X ⊔ X.map (F.t (Pi.single l 1))

def shrink (X : Ω.Sub F.ι) : Ω.Sub F.ι := X ⊓ X.comap (F.t (Pi.single l 1))

theorem gc : GaloisConnection (F.grow l) (F.shrink l) := fun _ _ => by simp [grow, shrink, map_le_iff]

variable {F l} (n : ℤ) (S : J)

theorem Exact.bounds (h : F.Exact j l) : (F.twist (j + Pi.single l 1)).bounds n S = F.grow l ((F.twist j).bounds n S) := by
  simp only [Cx.bounds, h.sup, grow, Lin.Sub.map_sup, Lin.Sub.map_map]; congr 1
  ext; simp [funext_iff, F.d_move]

theorem Exact.cycles (h : F.Exact j l) : (F.twist j).cycles n S = F.shrink l ((F.twist (j + Pi.single l 1)).cycles n S) := by
  ext; simp [Cx.cycles, shrink, h.inf n S, funext_iff, F.d_move]; tauto

theorem bounds_add (m : ℕ) (h : ∀ i < m, F.Exact (j + Pi.single l (i : ℤ)) l) :
    (F.twist (j + Pi.single l (m : ℤ))).bounds n S = (F.grow l)^[m] ((F.twist j).bounds n S) := by
  induction m with
  | zero => simp [Cx.bounds]
  | succ m H => rw [iterate_succ_apply', ← H fun i p => h i (by omega), ← (h m (by omega)).bounds, add_assoc, ← Pi.single_add]; rfl

theorem cycles_eq (m : ℕ) (h : ∀ i < m, F.Exact (j + Pi.single l (i : ℤ)) l) :
    (F.twist j).cycles n S = (F.shrink l)^[m] ((F.twist (j + Pi.single l (m : ℤ))).cycles n S) := by
  induction m with
  | zero => simp [Cx.cycles]
  | succ m H => rw [H fun i p => h i (by omega), (h m (by omega)).cycles, add_assoc, ← Pi.single_add]; rfl

variable (F l) [Ranked Ω]

@[simp] theorem rk_map_t (a) (X : Ω.Sub F.ι) : rk (X.map (F.t a)) = rk X :=
  rk_map_eq fun x _ h => funext fun i => by simpa [← F.move_add] using congrFun h (F.move (-a) i)

@[simp] theorem rk_comap_t (a) (X : Ω.Sub F.ι) : rk (X.comap (F.t a)) = rk X := by rw [← F.rk_map_t (-a) X, map_t, neg_neg]

theorem rk_grow (X) : rk X + rk (F.grow l (F.grow l X)) ≤ 2 * rk (F.grow l X) := by
  have := rk_sup_add_inf (F.grow l X) ((F.grow l X).map (F.t (Pi.single l 1)))
  have k := rk_mono (le_inf (le_sup_right : _ ≤ F.grow l X) (map_mono _ (le_sup_left : _ ≤ F.grow l X)))
  simp only [rk_map_t, grow] at *; linarith

theorem rk_shrink (X) : 2 * rk (F.shrink l X) ≤ rk (F.shrink l (F.shrink l X)) + rk X := by
  have := rk_sup_add_inf (F.shrink l X) ((F.shrink l X).comap (F.t (Pi.single l 1)))
  have k := rk_mono (sup_le (inf_le_right : F.shrink l X ≤ _) (comap_mono _ (inf_le_left : F.shrink l X ≤ _)))
  simp only [rk_comap_t, shrink] at *; linarith

variable (j) in
structure Triple (a b c : ℤ) : Prop where
  left : a ≤ b
  right : b ≤ c
  exact (i) : a ≤ i → i < c → F.Exact (update j l i) l

namespace Triple
variable {F l} (h : F.Triple j l a b c)
include h

theorem convex {f : (Λ → ℤ) → ℝ} (k : ∀ j, F.Exact j l → F.Exact (j + Pi.single l 1) l →
    2 * f (j + Pi.single l 1) ≤ f j + f (j + Pi.single l 1 + Pi.single l 1)) : 0 ≤ gap (fun i => f (update j l i)) a b c := by
  have e (i) : update j l i + Pi.single l 1 = update j l (i + 1) := by ext k; by_cases e : k = l <;> simp [e]
  exact gap_nonneg h.left h.right fun i p q => by simpa only [e] using k _ (h.exact i p (by omega)) (e i ▸ h.exact _ (by omega) q)

theorem bounds : gap (fun i => rk ((F.twist (update j l i)).bounds n S)) a b c ≤ 0 := by
  have := h.convex (f := fun j => -rk ((F.twist j).bounds n S)) fun j p q => by
    rw [q.bounds, p.bounds]; linarith [F.rk_grow l ((F.twist j).bounds n S)]
  unfold gap at *; linarith

theorem cycles : 0 ≤ gap (fun i => rk ((F.twist (update j l i)).cycles n S)) a b c :=
  h.convex (f := fun j => rk ((F.twist j).cycles n S)) fun j p q => by rw [p.cycles, q.cycles]; exact F.rk_shrink l _

theorem sub : gap (fun i => rk (F.sub (update j l i) n S)) a b c = 0 := by
  have := h.convex (f := fun j => -rk (F.sub j n S)) fun j p q => by
    have := F.rk_grow l (F.sub j n S)
    simp only [grow, ← p.sup, ← q.sup] at this; linarith
  have := h.convex (f := fun j => rk (F.sub j n S)) fun j p q => by rw [p.inf, q.inf]; exact F.rk_shrink l _
  unfold gap at *; linarith

theorem cohomology : 0 ≤ gap (fun i => (F.twist (update j l i)).h n S) a b c := by
  have := h.bounds n S; have := h.cycles n S
  simp only [gap, Cx.h_eq] at *; linarith

theorem below_eq : gap (fun i => (F.twist (update j l i)).below n S) a b c = -gap (fun i => rk ((F.twist (update j l i)).bounds n S)) a b c := by
  revert n
  refine Cx.eq_of_succ ?_ fun n e => ?_
  · have z (i) : ∀ᶠ n in atBot, (F.twist (update j l i)).below n S = 0 ∧ (F.twist (update j l i)).bounds n S = ⊥ := by
      filter_upwards [(F.twist (update j l i)).eventually_below,
        atBot_le_cofinite ((sub_left_injective (b := (1 : ℤ))).tendsto_cofinite.eventually (F.bounded (update j l i)))] with n p q
      simp [p, Cx.bounds, q S]
    filter_upwards [z a, z b, z c] with n p q r; simp only [gap, p, q, r]; simp
  · have := h.sub n S
    simp only [gap, Cx.below_succ, Cx.h_eq_sub] at *; linarith

theorem below : 0 ≤ gap (fun i => (F.twist (update j l i)).below n S) a b c := by linarith [h.below_eq n S, h.bounds n S]

theorem euler : gap (fun i => (F.twist (update j l i)).euler S) a b c = 0 := by
  have z (i) := (F.twist (update j l i)).eventually_below_eq S
  obtain ⟨n, e⟩ := eventually_atTop.1 ((z a).and ((z b).and (z c)))
  have p := h.below (2 * |n|) S
  have q := h.below (2 * |n| + 1) S
  simp only [gap, e (2 * |n|) (by grind), e (2 * |n| + 1) (by grind), (even_two_mul _).neg_one_zpow, (odd_two_mul_add_one _).neg_one_zpow] at *
  linarith

theorem le_size : gap (fun i => (F.twist (update j l i)).h n S) a b c ≤ gap (fun i => (F.twist (update j l i)).size S) a b c := by
  have z (i) : HasSum (fun n => (F.twist (update j l i)).h n S) ((F.twist (update j l i)).size S) := by
    rw [Cx.size, finsum_eq_sum _ (Cx.finite_h _ S)]; exact hasSum_sum_of_ne_finset_zero (by simp)
  exact le_hasSum ((((z a).mul_left _).add ((z c).mul_left _)).sub ((z b).mul_left _)) n fun m _ => h.cohomology m S

theorem span {X} (p : (F.twist (update j l a)).bounds n S ≤ X) :
    (c - b) * rk X + (b - a) * rk ((F.twist (update j l c)).bounds n S) ≤ (c - a) * rk ((F.grow l)^[(b - a).toNat] X) := by
  have e (i) (p : a ≤ i) : (F.grow l)^[(i + 1 - a).toNat] X = F.grow l ((F.grow l)^[(i - a).toNat] X) := by
    rw [← iterate_succ_apply' (F.grow l)]; congr 1; omega
  have := gap_nonneg (f := fun i => -rk ((F.grow l)^[(i - a).toNat] X)) h.left h.right fun i p _ => by
    rw [e (i + 1) (by omega), e i p]; linarith [F.rk_grow l ((F.grow l)^[(i - a).toNat] X)]
  have k (i) (q : a ≤ i) (r : i ≤ c) : (F.twist (update j l i)).bounds n S ≤ (F.grow l)^[(i - a).toNat] X := by
    induction i, q using Int.leInduction with
    | base => simpa
    | succ i q H =>
      rw [e i q, show update j l (i + 1) = update j l i + Pi.single l 1 by ext k; by_cases e : k = l <;> simp [e], (h.exact i q r).bounds]
      exact (F.gc l).monotone_l (H (by omega))
  have q : (0 : ℝ) ≤ b - a := by simpa using h.left
  grw [k c (h.left.trans h.right) le_rfl]
  simp only [gap, sub_self, Int.toNat_zero, iterate_zero, id] at this; linarith

theorem cospan {Y} (p : Y ≤ (F.twist (update j l c)).cycles n S) :
    (c - a) * rk ((F.shrink l)^[(c - b).toNat] Y) ≤ (c - b) * rk ((F.twist (update j l a)).cycles n S) + (b - a) * rk Y := by
  have e (i) (p : i < c) : (F.shrink l)^[(c - i).toNat] Y = F.shrink l ((F.shrink l)^[(c - (i + 1)).toNat] Y) := by
    rw [← iterate_succ_apply' (F.shrink l)]; congr 1; omega
  have := gap_nonneg (f := fun i => rk ((F.shrink l)^[(c - i).toNat] Y)) h.left h.right fun i _ p => by
    rw [e i (by omega), e (i + 1) p]; exact F.rk_shrink l _
  have k (i) (q : i ≤ c) (r : a ≤ i) : (F.shrink l)^[(c - i).toNat] Y ≤ (F.twist (update j l i)).cycles n S := by
    induction i, q using Int.leInductionDown with
    | base => simpa
    | pred i q H =>
      rw [e (i - 1) (by omega), (h.exact _ r (by omega)).cycles, sub_add_cancel,
        show update j l (i - 1) + Pi.single l 1 = update j l i by ext k; by_cases e : k = l <;> simp [e]]
      exact (F.gc l).monotone_u (H (by omega))
  have q : (0 : ℝ) ≤ c - b := by simpa using h.right
  grw [← k a (h.left.trans h.right) le_rfl]
  simp only [gap, sub_self, Int.toNat_zero, iterate_zero, id] at this; linarith

end Triple
end Family
end SteinbergForms.Descent
