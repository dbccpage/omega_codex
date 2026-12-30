import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Jets.Translates.Classes

namespace SteinbergRankThree

open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Variety Power Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {X X' Z : Sys Ω} {a a' c t ε η : ℝ}

theorem eventually_forall_of_local {α β : Type*} [TopologicalSpace α] {K : Set α} {l : Filter β} {Q : β → α → Prop} (k : IsCompact K)
    (h : ∀ g ∈ K, ∃ N ∈ 𝓝 g, ∀ᶠ x in l, ∀ g ∈ N, Q x g) : ∀ᶠ x in l, ∀ g ∈ K, Q x g :=
  k.induction_on (p := fun N => ∀ᶠ x in l, ∀ g ∈ N, Q x g) (by simp) (fun _ _ i h => h.mono fun _ h g m => h g (i m))
    (fun _ _ h h' => (h.and h').mono fun _ h g m => m.elim (h.1 g) (h.2 g)) fun g m => (h g m).imp fun _ h => ⟨nhdsWithin_le_nhds h.1, h.2⟩

theorem Hodge.Variety.exists_full_near {V : Variety Ω} (z : V.Finite Z) (t0 : 0 < t) (c0 : 0 ≤ c) (e : 0 < ε) (w : 0 < η)
    (lt : c - ε < t ^ 2 * (V.cls Z ⬝ V.cls Z)) : ∃ δ > 0, ∀ᶠ s in atTop, ∀ Y : Sys Ω, Y.Over V.const V.field →
      Sys.Covers V.const δ Y Z → Sys.Covers V.const δ Z Y → Full V (Y ^ ⌊t * s⌋₊) s η c ε := by
  obtain ⟨r, lt, r0, rt⟩ := (((Continuous.tendsto (f := fun r => r ^ 2 * (V.cls Z ⬝ V.cls Z)) (by fun_prop) t).eventually_const_lt lt).filter_mono
    nhdsWithin_le_nhds |>.and (Ioo_mem_nhdsLT t0)).exists
  have keeps := (fixedVol_eq z (hasVolume z) ▸ keeps_fixedVol z) r r0.le
  have u0 := mul_nonneg (sq_nonneg r) (cls_dot_nonneg (V := V) Z Z)
  generalize r ^ 2 * (V.cls Z ⬝ V.cls Z) = u at lt keeps u0
  obtain ⟨δ, h, d : 0 < δ⟩ := ((persist V (lt_min e (sub_pos.2 lt)) u0 w).and eventually_mem_nhdsWithin).exists
  obtain ⟨C, narrow⟩ := exists_narrow_pow z (half_pos d)
  obtain ⟨N, h⟩ := h (C * r)
  obtain ⟨r', less, keeps⟩ := keeps _ (half_pos d) δ d
  obtain ⟨k, h, keeps, k0⟩ := ((tendsto_natCast_atTop_atTop.atTop_div_const r0).eventually (h.and (keeps.and (eventually_gt_atTop 0)))).exists
  obtain ⟨θ, θ0, small⟩ := exists_pos_mul_lt (half_pos d) (k * (1 + u))
  refine ⟨θ, θ0, ?_⟩
  filter_upwards [eventually_ge_atTop (N * (k / r)), eventually_gt_atTop 0, (tendsto_id.const_mul_atTop (sub_pos.2 rt)).eventually_ge_atTop 1]
    with s large s0 (gap : 1 ≤ _ * s) Y y a b
  have p : 0 ≤ k * θ := by positivity
  have := V.pads_neBot (mul_pos d k0)
  refine (h Y k y ?_ ?_ s large _ ?_).mono (y.pow _) s0 w u0 c0 (min_le_left ..) (by linarith [min_le_right ε (u - (c - ε))])
  · exact ((narrow k).covers (b.pow z.over y k) (y.pow k)).mono (le_of_eq (by field)) (by linarith [mul_nonneg p u0])
  · refine lt_of_lt_of_le (b := u - δ / 2 - k * θ * u) (by linarith) (le_padHull (y.pow k) k0 d u0 (Eventually.frequently ?_))
    filter_upwards [keeps k ((mul_le_mul_of_nonneg_right less.le k0.le).trans_eq (by field)), V.pad_over (mul_pos d k0)] with p f o
    linarith [level_le_of_covers (a.pow y z.over k) k0 u0 o]
  · exact le_of_eq_of_le (by field) (mul_le_mul_of_nonneg_right (show r * s ≤ ⌊t * s⌋₊ by linarith [Nat.lt_floor_add_one (t * s)]) k0.le)

namespace Surface.Var

variable {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {K : Set G}

theorem shifted_shifted (x : X.Over v.const v.field) (g h : G) : v.shifted h (v.shifted g X) = v.shifted (g * h) X := by
  have ⟨n, a, _⟩ := x
  exact (Sys.map_sys _ (v.act.mem _ (v.const_le n)) (v.act.mem _ a)).trans
    congr(sys $(v.act.mul_apply g h (v.const_le n)) $(v.act.mul_apply g h a)).symm

theorem hull_mul_shifted_le (h : Sys.Covers v.const 0 X X') (x : X.Over v.const v.field) (x' : X'.Over v.const v.field) (z : Z.Over v.const v.field)
    (g : G) (l : 0 ≤ c) : (Z * v.shifted g X').hull v.const c ≤ (Z * v.shifted g X).hull v.const c := by
  have o := over_shifted z g⁻¹
  rw [← shifted_inv z g, ← shifted_mul o g x, ← shifted_mul o g x', hull_shifted (o.mul x), hull_shifted (o.mul x')]
  simpa using (h.mul_left o).hull_le l

theorem eventually_covers_mul_shifted (x : X.Over v.const v.field) (x' : X'.Over v.const v.field) (g : G) (e : 0 < ε) : ∀ᶠ h in 𝓝 g,
    Sys.Covers v.const ε (X * v.shifted h X') (X * v.shifted g X') ∧ Sys.Covers v.const ε (X * v.shifted g X') (X * v.shifted h X') := by
  filter_upwards [((continuous_const_mul g⁻¹).tendsto' g 1 (by simp)).eventually (eventually_covers_shifted (over_shifted x' g) e)] with h c
  rw [shifted_shifted x', mul_inv_cancel_left] at c
  exact ⟨c.1.mul_left x, c.2.mul_left x⟩

variable [IsRich Ω] [v.Pointed] (x : v.variety.Finite X) (x' : v.variety.Finite X') (k : IsCompact K) (a0 : 0 ≤ a) (a1 : 0 ≤ a') (c0 : 0 ≤ c)
  (e : 0 < ε) (w : 0 < η) (lt : ∀ g ∈ K, letI ζ := a • v.variety.cls X + v.shiftCl g (a' • v.variety.cls X'); c - ε < ζ ⬝ ζ)
include x x' k a0 a1 c0 e w lt

theorem eventually_full_shifted :
    ∀ᶠ s in atTop, ∀ g ∈ K, ∀ m m' : ℕ, a * s ≤ m → a' * s ≤ m' → Full v.variety (X ^ m * v.shifted g (X' ^ m')) s η c ε := by
  refine eventually_forall_of_local k fun g m => ?_
  have lim := ((tendsto_nat_floor_mul_div_atTop a0).smul_const (v.variety.cls X)).add
    (((v.shiftCl g).continuous.tendsto _).comp ((tendsto_nat_floor_mul_div_atTop a1).smul_const (v.variety.cls X')))
  obtain ⟨j, h, j0⟩ := (((((continuous_id.hodgeDot continuous_id).tendsto _).comp lim).eventually_const_lt (lt g m)).and (eventually_gt_atTop 0)).exists
  have f := finite_shifted (x'.pow ⌊a' * j⌋₊) g
  obtain ⟨δ, d, h⟩ := exists_full_near ((x.pow ⌊a * j⌋₊).mul f) (inv_pos.2 j0) c0 e w (h.trans_eq (by
    simp only [cls_mul (x.pow _) f, cls_shifted (x'.pow _), cls_pow x, cls_pow x', Function.comp, id, map_smul, add_dot, dot_add, smul_dot, dot_smul]
    ring))
  refine ⟨_, eventually_covers_mul_shifted (v := v) (x.over.pow ⌊a * j⌋₊) (x'.over.pow ⌊a' * j⌋₊) g d, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with s h s0 g near m m' l l'
  have le {a} {m : ℕ} (a0 : 0 ≤ a) (l : a * s ≤ m) : ⌊a * j⌋₊ * ⌊j⁻¹ * s⌋₊ ≤ m := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_mul]
    grw [Nat.floor_le (by positivity), Nat.floor_le (by positivity), ← l]
    exact le_of_eq (by field)
  filter_upwards [h _ ((x.pow _).mul (finite_shifted (x'.pow _) g)).over near.1 near.2, v.variety.pad_over (mul_pos w s0)] with p h o
  obtain ⟨i, rfl⟩ := exists_add_of_le (le a0 l)
  obtain ⟨i', rfl⟩ := exists_add_of_le (le a1 l')
  have y := (finite_shifted x' g).over
  rw [shifted_pow (v := v) x'.over] at h ⊢
  refine h.trans ((level_le_of_covers (Sys.covers_mul v.variety.polarised_const_rich (((x.over.pow _).mul (y.pow _)).pow _) ((x.over.pow i).mul (y.pow i')))
    s0 c0 o).trans_eq ?_)
  rw [zero_mul, add_zero, mul_pow, mul_mul_mul_comm, pow_add, pow_add, pow_mul, pow_mul]

end Surface.Var

end SteinbergRankThree
