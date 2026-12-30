import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.NullSets

namespace FormsAsCovers.Graph
open Grand.Limit Filter Topology Set
noncomputable section
variable {d : ℕ} {P : Type} [Meets d P] {u v c f D H K : P → ℝ} {x y : Cycle P} {l : Filter P} {S S' : Set P} {ι : Type*}

def under (D : P → ℝ) : Submodule ℝ (P → ℝ) where
  carrier := {u | IsDivisor u ∧ ∃ C, ∀ p, |u p| ≤ C * D p}
  zero_mem' := ⟨.zero, 0, by simp⟩
  add_mem' := fun ⟨a, A, h⟩ ⟨b, B, k⟩ => ⟨a.add b, A + B, fun p => by grw [Pi.add_apply, abs_add_le, h, k, add_mul]⟩
  smul_mem' := fun c _ ⟨a, A, h⟩ => ⟨a.const_mul c, |c| * A, fun p => by grw [Pi.smul_apply, smul_eq_mul, abs_mul, h, mul_assoc]⟩

theorem under_of_le (h : u ∈ under D) (a : IsDivisor v) (le : ∀ p, |v p| ≤ |u p|) : v ∈ under D := ⟨a, h.2.imp fun _ k p => (le p).trans (k p)⟩

structure Local (l : Filter P) (D : P → ℝ) where
  B : (P → ℝ) →ₗ[ℝ] Cycle P →ₗ[ℝ] ℝ
  nonneg {u : P → ℝ} {x : Cycle P} : u ∈ under D → (∀ᶠ p in l, 0 ≤ u p) → Nef x → 0 ≤ B u x
  le {u : P → ℝ} {x : Cycle P} : u ∈ under D → (∀ p, 0 ≤ u p) → Nef x → B u x ≤ deg (cl u * x)
  symm {u v : P → ℝ} : u ∈ under D → v ∈ under D → ∀ x, B u (cl v * x) = B v (cl u * x)
  apart {u v : P → ℝ} : u ∈ under D → IsDivisor v → (∀ p, u p = 0 ∨ v p = 0) → ∀ x, B u (cl v * x) = 0

variable (P) in
def global : Local (almost P) majorant where
  B := (LinearMap.mul ℝ _ ∘ₗ cl).compr₂ deg
  nonneg a h n := n.almost_nonneg a.1 h
  le _ _ _ := le_rfl
  symm _ _ _ := congrArg deg (mul_left_comm ..)
  apart a b h x := by simp [← mul_assoc, cl_mul_cl a.1 b h]

namespace Local
variable (T : Local l D)

theorem mono (a : u ∈ under D) (b : v ∈ under D) (h : ∀ᶠ p in l, u p ≤ v p) (n : Nef x) : T.B u x ≤ T.B v x := by
  simpa using T.nonneg (sub_mem b a) (by simpa) n

protected theorem congr (a : u ∈ under D) (b : v ∈ under D) (h : ∀ᶠ p in l, u p = v p) : T.B u = T.B v := by
  ext x
  induction x using cycle_induction with
  | nef x n => exact (T.mono a b (h.mono fun _ => Eq.le) n).antisymm (T.mono b a (h.mono fun _ => Eq.ge) n)
  | _ => simp [*]

protected theorem abs_le (a : u ∈ under D) (b : v ∈ under D) (h : ∀ᶠ p in l, |u p| ≤ v p) (n : Nef x) : |T.B u x| ≤ T.B v x :=
  abs_le'.2 ⟨T.mono a b (h.mono fun _ => (le_abs_self _).trans) n, by simpa using T.mono (neg_mem a) b (h.mono fun _ => (neg_le_abs _).trans) n⟩

theorem dominated (a : u ∈ under D) (b : v ∈ under D) (h : ∀ᶠ p in l, |u p| ≤ v p) (dom : Dominates H f) (n : Nef x) :
    |T.B u (cl f * x)| ≤ T.B v (cl H * x) := by
  have i := T.abs_le a b h (n.cons dom.1)
  have j := T.abs_le a b h (n.cons dom.2)
  simp only [cl_add, cl_sub, add_mul, sub_mul, map_add, map_sub, abs_le] at i j ⊢
  constructor <;> linarith [i.1, i.2, j.1, j.2]

theorem eq_zero_of_cut (a : u ∈ under D) (h : ∀ δ > 0, ∀ v ∈ under D, (∀ p, v p = 0 ∨ δ * majorant p ≤ |u p|) → T.B v x = 0) : T.B u x = 0 := by
  obtain ⟨C, k⟩ : ∃ C, ∀ v ∈ under D, ∀ δ, (∀ p, |v p| ≤ δ * majorant p) → |T.B v x| ≤ δ * C := by
    clear h
    induction x using cycle_induction with
    | nef x n =>
      refine ⟨deg (cl majorant * x), fun v m δ le => ?_⟩
      have m' := under_of_le m m.1.abs (by simp)
      exact (T.abs_le m m' (by simp) n).trans ((T.le m' (by simp) n).trans (le_of_abs_le (n.abs_le m'.1 .majorant (by simpa))))
    | add x y a b =>
      obtain ⟨⟨A, a⟩, B, b⟩ := a, b
      exact ⟨A + B, fun v m δ l => by grw [map_add, abs_add_le, a v m δ l, b v m δ l, mul_add]⟩
    | smul c x a =>
      obtain ⟨A, a⟩ := a
      exact ⟨|c| * A, fun v m δ l => by grw [map_smul, smul_eq_mul, abs_mul, a v m δ l, mul_left_comm]⟩
  refine abs_nonpos_iff.1 (le_zero_of_small (C := C) fun δ z _ => ?_)
  have pos (p : P) := (mul_pos z (majorant_pos p)).le
  have m := under_of_le a ((IsDivisor.majorant.const_mul δ).clip a.1) fun p => abs_clamp_le_abs (pos p)
  have := h δ z _ (sub_mem a m) fun p => (le_total _ _).imp_left fun k => by simp [clamp_eq_self_of_abs_le k]
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at this
  exact this ▸ k _ m δ fun p => abs_clip_le (pos p)

def ker (S : Set P) : Ideal (Cycle P) where
  carrier := {y | ∀ u ∈ under D, (∀ᶠ p in l, u p ≠ 0 → p ∈ S) → ∀ x, T.B u (y * x) = 0}
  zero_mem' := by simp
  add_mem' a b u m h x := by simp [add_mul, a u m h, b u m h]
  smul_mem' c y a u m h x := by rw [smul_eq_mul, mul_comm c, mul_assoc, a u m h]

abbrev res (S : Set P) : Cycle P →ₐ[ℝ] Cycle P ⧸ T.ker S := Ideal.Quotient.mkₐ ℝ _

theorem eq_of_res (a : u ∈ under D) (h : ∀ᶠ p in l, u p ≠ 0 → p ∈ S) (e : T.res S x = T.res S y) : T.B u x = T.B u y := by
  simpa [sub_eq_zero] using Ideal.Quotient.eq.1 e u a h 1

theorem eq_zero (a : u ∈ under D) (b : IsDivisor v) (h : ∀ᶠ p in l, u p = 0 ∨ v p = 0) (x) : T.B u (cl v * x) = 0 := by
  refine T.eq_zero_of_cut a fun δ z w m cut => ?_
  obtain ⟨M, pos, le⟩ := b.exists_le
  have m' := under_of_le (Submodule.smul_mem _ (M / δ) a) ((a.1.const_mul (M / δ)).abs.clip b) fun p => abs_clip_le (abs_nonneg _)
  have := T.apart m (b.sub m'.1) (fun p => (cut p).imp_right fun k => sub_eq_zero.2 (clamp_eq_self_of_abs_le ?_).symm) x
  · rw [cl_sub, sub_mul, map_sub, T.symm m m', T.congr m' (zero_mem _) (h.mono fun p k => ?_)] at this
    · simpa using this
    · obtain k | k := k
      · simp [k]
      · simp only [k]; exact clamp_eq_self_of_abs_le (abs_zero.trans_le (abs_nonneg _))
  · grw [le, abs_mul, ← k, abs_of_pos (by positivity), ← mul_assoc, div_mul_cancel₀ _ z.ne']

theorem res_congr (a : IsDivisor u) (b : IsDivisor v) (h : ∀ᶠ p in l, p ∈ S → u p = v p) : T.res S (cl u) = T.res S (cl v) :=
  Ideal.Quotient.eq.2 fun _ m k x => cl_sub u v ▸ T.eq_zero m (a.sub b) (by filter_upwards [h, k]; grind) x

theorem res_flat (a : IsDivisor v) (flat : FlatOn S' f) (h : ∀ᶠ p in l, p ∈ S → p ∈ S' ∧ v p = f p) : T.res S (cl v) = 0 := by
  obtain ⟨H, K, i, j, e⟩ := flat
  have key {u} (m : u ∈ under D) (k : ∀ᶠ p in l, u p ≠ 0 → p ∈ S) (x) (n : Nef x) : T.B (fun p => max (u p) 0) (cl v * x) = 0 := by
    have m := under_of_le m (m.1.max .zero) (by grind)
    have k : ∀ᶠ p in l, max (u p) 0 ≠ 0 → p ∈ S := k.mono (by grind)
    have p := T.eq_of_res m k (x := cl v * x) (y := cl H * x) (by rw [map_mul, map_mul, T.res_congr a i.isDivisor (h.mono (by grind))])
    have q := T.eq_of_res m k (x := cl v * x) (y := -cl K * x) (by rw [map_mul, map_mul, T.res_congr a j.isDivisor.neg (h.mono (by grind)), cl_neg])
    rw [neg_mul, map_neg] at q
    linarith [T.nonneg m (by simp) (n.cons i), T.nonneg m (by simp) (n.cons j)]
  refine Ideal.Quotient.eq_zero_iff_mem.2 fun u m k => eq_zero_of_nef _ fun x n => ?_
  rw [show u = (fun p => max (u p) 0) - fun p => max ((-u) p) 0 by ext; simp, map_sub, LinearMap.sub_apply, key m k x n,
    key (neg_mem m) (by simpa using k) x n, sub_self]

theorem res_pow [Fintype ι] [Nonempty ι] {f : ι → P → ℝ} (a : IsDivisor v) (flat : ∀ i, FlatOn S' (f i))
    (h : ∀ᶠ p in l, p ∈ S → p ∈ S' ∧ IsLeast (range (f · p)) (v p)) : T.res S (cl v) ^ Fintype.card ι = 0 := by
  choose H K c _ e using id flat
  have div := IsDivisor.inf' Finset.univ_nonempty fun i => (c i).isDivisor
  have := congrArg (T.res S) (prod_eq_zero (fun i => (c i).isDivisor.sub div) (fun i p => sub_nonneg.2 (Finset.inf'_le _ (Finset.mem_univ i)))
    fun p => (Finset.exists_mem_eq_inf' Finset.univ_nonempty (H · p)).imp fun _ k => sub_eq_zero.2 k.2.symm)
  have z (i) := T.res_flat (S := S) (c i).isDivisor (flat i) (h.mono fun p k m => ⟨(k m).1, (e i p (k m).1).1.symm⟩)
  rw [T.res_congr a div (h.mono fun p k m => ?_)]
  · simp only [map_prod, cl_sub, map_sub, z, zero_sub, Finset.prod_const] at this
    rwa [map_zero, neg_pow, neg_one_pow_mul_eq_zero_iff] at this
  obtain ⟨m, ⟨i, q⟩, le⟩ := k m
  simp only [← fun i => (e i p m).1]
  exact le_antisymm (Finset.le_inf' _ _ fun i _ => le ⟨i, rfl⟩) ((Finset.inf'_le _ (Finset.mem_univ i)).trans_eq q)

theorem rees {k : ℕ} (m : c ∈ under D) (pos : ∀ p, 0 ≤ c p) (hK : IsConvex K) (hH : IsConvex H) (flat : FlatOn S' f)
    (h : ∀ᶠ p in l, 0 < c p → p ∈ S' ∧ c p = -K p ∧ H p ≤ f p) (vol : T.B c ((-cl c) ^ k) = 0) : T.B c (cl H ^ k) ≤ 0 := by
  obtain ⟨U, V, -, hV, e⟩ := id flat
  have z := T.res_flat (S := {p | 0 < c p}) hV.isDivisor flat.neg (h.mono (by grind))
  obtain ⟨M, zM, le⟩ := (hH.add hV).isDivisor.exists_le
  refine le_zero_of_small (C := M * deg (cl majorant * cl H ^ k)) fun δ zδ _ => ?_
  obtain ⟨G, eG⟩ : ∃ G, G = fun p => δ * (H p + V p) := ⟨_, rfl⟩
  have hG : IsConvex G := eG ▸ (hH.add hV).const_mul zδ.le
  have neg : ∀ᶠ p in l, 0 < c p → c p = -K p ∧ G p ≤ 0 := h.mono fun p k q => ⟨(k q).2.1, eG ▸ mul_nonpos_of_nonneg_of_nonpos zδ.le (by grind)⟩
  set c' := fun p => min (c p) |G p|
  have m' : c' ∈ under D := under_of_le m (m.1.min hG.isDivisor.abs) fun p => by have := pos p; grind
  have hL := hK.max hG
  set L := fun p => max (K p) (G p)
  have supp : ∀ᶠ p in l, c p ≠ 0 → p ∈ {p | 0 < c p} := .of_forall fun p => (pos p).lt_of_ne'
  have supp' : ∀ᶠ p in l, (c - c') p ≠ 0 → p ∈ {p | 0 < c p} := .of_forall fun p => by simp only [Pi.sub_apply, c']; grind
  have a := T.res_congr (S := {p | 0 < c p}) hK.isDivisor m.1.neg (neg.mono (by grind))
  have b := T.res_congr (S := {p | 0 < c p}) hL.isDivisor m'.1.neg (neg.mono (by grind))
  rw [cl_neg] at a b
  set y := ∑ i ∈ .range k, cl K ^ i * cl L ^ (k - 1 - i)
  have low : T.B c (cl L ^ k) = -T.B (c - c') (cl K * y) := by
    have g := congrArg (T.res {p | 0 < c p}) (show y * _ = _ from geom_sum₂_mul (cl K) (cl L) k)
    rw [T.eq_of_res m supp (y := (-cl c) ^ k + cl (c - c') * y), map_add, vol, T.symm m (sub_mem m m'),
      T.eq_of_res (sub_mem m m') supp' (x := cl K * y) (y := -cl c * y) (by rw [map_mul, map_mul, a]), neg_mul, map_neg, neg_neg, zero_add]
    simp only [map_mul, map_sub, map_pow, map_add, map_neg, a, b] at g ⊢
    linear_combination g
  have nn : 0 ≤ T.B (c - c') (cl K * y) := by
    rw [Finset.mul_sum, map_sum]
    exact Finset.sum_nonneg fun i _ => T.nonneg (sub_mem m m') (by simp [c']) (((Made.pow hK _).mul (.pow hL _)).cons hK)
  have up := T.mono (sub_mem m m') m (.of_forall fun p => by simp [c', pos p]) (.pow hL k)
  rw [T.eq_of_res (sub_mem m m') (S := {p | c' p < c p}) (.of_forall fun p => by simp only [Pi.sub_apply, c']; grind) (y := cl G ^ k)
      (by rw [map_pow, map_pow, T.res_congr hL.isDivisor hG.isDivisor (neg.mono fun p => by have := pos p; simp only [mem_ofPred_eq, c', L]; clear * - this; grind)]),
    T.eq_of_res (sub_mem m m') supp' (y := (δ • cl H) ^ k) (by simp only [eG, cl_mul, cl_add, map_pow, map_smul, map_add, z, add_zero]), smul_pow, map_smul] at up
  have : T.B (c - c') (cl H ^ k) ≤ 0 := nonpos_of_mul_nonpos_right (up.trans (by linarith)) (pow_pos zδ k)
  rw [map_sub, LinearMap.sub_apply, sub_nonpos] at this
  refine this.trans ((T.le m' (by simp [c', pos]) (.pow hH k)).trans ((le_of_abs_le ((Made.pow hH k).abs_le m'.1 .majorant fun p => ?_)).trans_eq (mul_assoc ..)))
  grw [abs_of_nonneg (by simp [c', pos]), mul_assoc, ← le]
  simp [c', eG, abs_of_pos zδ]

end Local

theorem deg_apart (a : IsDivisor u) (b : IsDivisor v) (h : ∀ᶠ p in almost P, u p = 0 ∨ v p = 0) (x) : deg (cl u * (cl v * x)) = 0 :=
  (global P).eq_zero ⟨a, a.exists_le.imp fun _ => And.right⟩ b h x

end
end FormsAsCovers.Graph
