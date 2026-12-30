import Gln.GaussianModel.SteinbergForms.Descent.Kernels.Naturality

noncomputable section
namespace SteinbergForms.Descent.Kernel.Seq
open GaussianFoundations GaussianFoundations.Galois Maass Filter Function Topology

variable {Ω : Lin} [Tensor Ω] {Λ : Type} [DecidableEq Λ] {K : ℕ → Kernel Ω Empty Λ} {p : (Λ → ℝ) → ℝ} {deg : (Λ → ℝ) → ℤ}
  {a b : ℕ → ℤ} {j j' : ℕ → Λ → ℤ} {u u' : Λ → ℝ} {l : Λ} {n : ℤ} {A B r ρ : ℝ}

variable (K j j' n ρ) in
def Spreads : Prop := ∀ δ > 0, ∀ᶠ v in atTop, ((K v).spaces Unit).Spreads (j v) (j' v) n () ρ δ

theorem Sharp.spreads (h : Sharp K j n r) {f g : ℕ → ℝ} {x y δ} (s : ∀ᶠ v in atTop, ((K v).spaces Unit).Spreads (j v) (j' v) n () (f v) (g v))
    (a : Tendsto f atTop (𝓝 x)) (b : Tendsto g atTop (𝓝 y)) (e : y + |ρ - x| * r < δ) : ∀ᶠ v in atTop, ((K v).spaces Unit).Spreads (j v) (j' v) n () ρ δ := by
  filter_upwards [s, (b.add ((a.const_sub ρ).abs.mul h.main)).eventually_lt_const e] with v s e using s.mono e.le

theorem SequenceTendsTo.ratio (x : SequenceTendsTo a A) (y : SequenceTendsTo b B) (e : A < B) {f : ℕ → ℝ} (t : Tendsto (fun v => f v / v) atTop (𝓝 r)) :
    Tendsto (fun v => f v / (b v - a v)) atTop (𝓝 (r / (B - A))) :=
  (t.div (y.sub x) (sub_pos.2 e).ne').congr' <| (eventually_gt_atTop 0).mono fun v z => by simpa using div_div_div_cancel_right₀ (by positivity) _ _

theorem Tends.spreads_line (t : Tends K p deg) (h : KernelSequenceCondition j u) (x : SequenceTendsTo a A) (y : SequenceTendsTo b B) (o : ∀ v, a v ≤ b v) (e : 0 < p (update u l A) * p (update u l B)) :
    Spreads K (fun v => update (j v) l (a v)) (fun v => update (j v) l (b v)) (deg (update u l A)) (|p (update u l B)| / |p (update u l A)|) := by
  intro δ z
  have k {a A} (x : SequenceTendsTo a A) := t.sharp (h.update l x)
  have d : deg (update u l B) = deg (update u l A) := by simpa using t.table.same (u := update u l A) (l := l) (s := B) (by simpa)
  have o' : A ≤ B := le_of_tendsto_of_tendsto' x y fun v => by grw [o v]
  have forward (C) (c : B < C) := (k x).spreads (δ := δ) (ρ := |p (update u l B)| / |p (update u l A)|)
    (((t.windows.triple h l x (to_floor C)).and (y.lt (to_floor C) c)).mono fun v h => (h.1 _ (o v) h.2.le).forward _ () ((o v).trans_lt h.2))
    (x.ratio (to_floor C) (o'.trans_lt c) (r := C - B) (by simpa [SequenceTendsTo] using (to_floor C).sub y))
    (x.ratio (to_floor C) (o'.trans_lt c) (tendsto_gap x y (to_floor C) (k x).main (d ▸ (k y).main) ((k (to_floor C)).any _)))
  obtain ⟨c, s, H⟩ := line t.affine u l
  simp only [H] at e forward
  obtain rfl | n := eq_or_ne s 0
  · have n : c ≠ 0 := by simpa using e
    have d (C) : deg (update u l C) = deg (update u l A) := by simpa using t.table.same (u := update u l A) (l := l) (s := C) (by simpa [H])
    obtain ⟨C, q⟩ := exists_gt (max B (A + (B - A) * |c| / δ))
    obtain ⟨q, q'⟩ := max_lt_iff.1 q
    have : 0 < C - A := by linarith
    simp only [H]; refine forward C q ?_
    simp only [d, mul_zero, add_zero, ite_true, div_self (abs_ne_zero.2 n)]
    rw [abs_of_nonneg (a := 1 - _) (sub_nonneg.2 ((div_le_one this).2 (by linarith)))]; field_simp at q' ⊢; linarith
  obtain ⟨C, rfl⟩ : ∃ C, c = -C * s := ⟨-c / s, by field⟩
  simp only [← add_mul, neg_add_eq_sub, abs_mul] at H e forward
  obtain ⟨q, q'⟩ | ⟨q, q'⟩ := mul_pos_iff.1 (pos_of_mul_pos_left (a := (A - C) * (B - C)) (by linarith) (mul_self_nonneg s))
  · have c := sub_pos.1 q
    refine (k x).spreads (((t.windows.triple h l (to_floor C) y).and ((to_floor C).lt x c)).mono fun v h => (h.1 _ h.2.le (o v)).backward _ () h.2)
      ((to_floor C).ratio x c (r := B - C) (by simpa [SequenceTendsTo] using y.sub (to_floor C)))
      (((to_floor C).ratio x c (r := B - A) (by simpa [SequenceTendsTo] using y.sub x)).mul ((k (to_floor C)).any _)) ?_
    simpa [H, abs_of_pos q, abs_of_pos q', mul_div_mul_right, n]
  · simp only [H, abs_mul]; refine forward C (sub_neg.1 q') ?_
    simpa [abs_of_neg q, abs_of_neg q', mul_div_mul_right, n, mul_left_comm]

variable [Fintype Λ]

theorem Tends.spreads (t : Tends K p deg) (x : KernelSequenceCondition j u) (y : KernelSequenceCondition j' u') (o : ∀ v, j v ≤ j' v) (e : ∀ s : Finset Λ, 0 < p (s.piecewise u' u) * p u) :
    deg u' = deg u ∧ Spreads K j j' (deg u) (|p u'| / |p u|) := by
  suffices ∀ s : Finset Λ, deg (s.piecewise u' u) = deg u ∧ Spreads K j (fun v => s.piecewise (j' v) (j v)) (deg u) (|p (s.piecewise u' u)| / |p u|) by
    simpa using this .univ
  have n := right_ne_zero_of_mul (e ∅).ne'
  refine Finset.induction ⟨by simp, fun δ z => .of_forall fun v => by simpa [n] using .refl z.le⟩ fun l s m ⟨d, H⟩ => ?_
  have c : 0 < p (s.piecewise u' u) * p ((insert l s).piecewise u' u) := pos_of_mul_pos_left (by linarith [mul_pos (e s) (e (insert l s))]) (mul_self_nonneg (p u))
  have k {R : Type} (f g : Λ → R) : update (s.piecewise f g) l (g l) = s.piecewise f g := by simp [m]
  simp only [Finset.piecewise_insert] at c ⊢
  have L := t.spreads_line (l := l) (j := fun v => s.piecewise (j' v) (j v)) (u := s.piecewise u' u) (fun l => by by_cases m : l ∈ s <;> simp [m, x l, y l])
    (x l) (y l) (o · l) (by rwa [k])
  simp only [k, d] at L
  refine ⟨(t.table.same c).trans d, fun δ z => ?_⟩
  have := left_ne_zero_of_mul c.ne'
  have z : 0 < δ / (|p (update (s.piecewise u' u) l (u' l))| / |p (s.piecewise u' u)| + 1) := by positivity
  filter_upwards [H _ z, L _ z] with v a b
  convert a.trans b (by positivity) using 1 <;> field

variable [Complete Ω] [IsRich Ω]

theorem Tends.cone (t : Tends K p deg) {a : Λ → ℝ} (z : 0 ≤ a) (lo : 0 ≤ r) : ∃ K' : ℕ → Kernel Ω Empty Λ, Windows K' ∧
    ∀ u, (∀ s : Finset Λ, 0 < p (s.piecewise u (u - a)) * p (u - a)) → ∀ n ∈ ({deg u, deg u - 1} : Set ℤ),
      0 ≤ (-1) ^ n * (p u - r * p (u - a)) → Sharp K' (fl u) n |p u - r * p (u - a)| := by
  choose s w g i H using fun v : ℕ => (K v).exists_form (m := fl a v) (ε := 1 / (v + 1)) (fun l => Int.floor_nonneg.2 (mul_nonneg (z l) v.cast_nonneg)) lo (by positivity)
  have k {j u} (h : KernelSequenceCondition j u) : KernelSequenceCondition (fun v => j v - (s v).width) (u - a) := fun l => by simp only [w]; exact (h l).sub (kernelSequenceCondition_fl a l)
  refine ⟨fun v => (K v).cone (s v) ∅, fun j j' u u' x y => ?_, fun u e n m c => ?_⟩
  · filter_upwards [t.windows x y, t.windows (k x) (k y)] with v x y i a b l using (y _ (by grw [a]) (by grw [b]) l).cone (x i a b l) _
  obtain ⟨d, S⟩ := t.spreads (k (kernelSequenceCondition_fl u)) (kernelSequenceCondition_fl u) (fun v l => by simpa [w, fl, Int.floor_nonneg] using mul_nonneg (z l) v.cast_nonneg) e
  have x := t.sharp (kernelSequenceCondition_fl u)
  have y := d ▸ t.sharp (k (kernelSequenceCondition_fl u))
  replace i (v j n) := (K v).spaces_mem (P := Apart (s v).sub) (i v) j n ()
  let f (v) := ((K v).spaces Unit).hom (s v) (fl u v)
  have R : Tendsto (fun v => (f v).rank (deg u) ()) atTop (𝓝 (min (|p (u - a)| * r) |p u|)) := by
    refine tendsto_order.2 ⟨fun c h => ?_, fun c h => (((y.main.mul_const r).min x.main).eventually_lt_const h).mono fun v =>
      (le_min (((f v).rank_le_source ..).trans (by rw [Family.h_tens (i v _), g])) ((f v).rank_le_target ..)).trans_lt⟩
    obtain ⟨δ, z, h⟩ := exists_pos_add_of_lt' h
    have q : min r (|p u| / |p (u - a)|) * |p (u - a)| = c + δ := by
      rw [h, min_mul_of_nonneg _ _ (abs_nonneg _), mul_comm, div_mul_cancel₀ _ (abs_ne_zero.2 (right_ne_zero_of_mul (e ∅).ne'))]
    filter_upwards [S _ (half_pos z), ((y.main.const_mul (min r (|p u| / |p (u - a)|))).sub tendsto_one_div_add_atTop_nhds_zero_nat).eventually_const_lt
      (u := c + δ / 2) (by linarith)] with v a b
    have := H v _ _ _ _ (d ▸ a); unfold Kernel.h at this; linarith
  have sx := abs_eq_sign (t.sign u); have sy := d ▸ abs_eq_sign (t.sign (u - a))
  have hi := (x.size.add (y.size.mul_const r)).sub (R.const_mul 2)
  have up (v) := size_cone (f v) (deg u)
  simp only [Family.size_tens (i _ _), g] at up
  rw [abs_eq_sign c]
  obtain rfl | rfl := m
  · refine .of_le (by convert x.main.sub R using 2; rw [min_eq_left] <;> simp only [sx, sy] <;> linarith)
      (by convert hi using 2; rw [min_eq_left] <;> simp only [sx, sy] <;> linarith) (f := fun v => (cx (K v) (fl u v)).h (deg u) () - (f v).rank (deg u) ())
      (fun v => ?_) fun v => complex_cone_empty_eq_hom_cone (K v) .. ▸ up v
    rw [complex_cone_empty_eq_hom_cone, (f v).h_cone]; linarith [(f v).rank_le_source (deg u + 1) ()]
  · simp only [zpow_sub_one₀ (neg_ne_zero.2 (one_ne_zero' ℝ)), inv_neg_one] at c ⊢
    refine .of_le (by convert (y.main.mul_const r).sub R using 2; rw [min_eq_right] <;> simp only [sx, sy] <;> linarith)
      (by convert hi using 2; rw [min_eq_right] <;> simp only [sx, sy] <;> linarith)
      (f := fun v => (cx (K v) (fl u v - (s v).width)).h (deg u) () * r - (f v).rank (deg u) ()) (fun v => ?_) fun v => complex_cone_empty_eq_hom_cone (K v) .. ▸ up v
    rw [complex_cone_empty_eq_hom_cone, (f v).h_cone, sub_add_cancel, Family.h_tens (i v _), g]; linarith [(f v).rank_le_target (deg u - 1) ()]

theorem exists_slope (h : MultiAffine p) (u a : Λ → ℝ) :
    ∃ g : ℝ → ℝ, Continuous g ∧ g 0 = ∑ l, a l * (p (update u l 1) - p (update u l 0)) ∧ ∀ η, p (u - η • a) = p u - η * g η := by
  suffices ∀ s : Finset Λ, ∃ g : ℝ → ℝ, Continuous g ∧ g 0 = ∑ l ∈ s, a l * (p (update u l 1) - p (update u l 0)) ∧ ∀ η, p (u - η • s.piecewise a 0) = p u - η * g η by
    simpa using this .univ
  have := h.continuous
  refine Finset.induction ⟨0, continuous_const, by simp⟩ fun l s m ⟨g, c, z, e⟩ =>
    ⟨fun η => a l * (p (update (u - η • s.piecewise a 0) l 1) - p (update (u - η • s.piecewise a 0) l 0)) + g η, by fun_prop, by simp [m, z], fun η => ?_⟩
  have x := h (u - η • s.piecewise a 0) l (u l)
  rw [update_eq_self_iff.2 (by simp [m]), e] at x
  rw [show u - η • (insert l s).piecewise a 0 = update (u - η • s.piecewise a 0) l (u l - η * a l) by
    ext k; by_cases e : k = l <;> simp [e, Finset.piecewise_insert], h]
  simp only [smul_eq_mul] at *; linarith

theorem Natural.rolle (h : Natural Ω p) {a : Λ → ℝ} (z : 0 ≤ a) (c : ℝ) :
    Natural Ω fun u => ∑ l, a l * (p (update u l 1) - p (update u l 0)) - c * p u := by
  set q := fun u => ∑ l, a l * (p (update u l 1) - p (update u l 0)) - c * p u
  by_cases! x : ∀ u, 0 = q u
  · exact (natural_const 0).congr x
  obtain ⟨o, x⟩ := x
  obtain ⟨o', y⟩ : ∃ u, p u ≠ 0 := by contrapose! x; simp [q, x]
  obtain ⟨K, deg, t⟩ := h
  obtain ⟨η, -, m, e⟩ := exists_seq_strictAnti_tendsto' (show 0 < 1 / (|c| + 1) by positivity)
  have l (u : Λ → ℝ) : Tendsto (fun k => u - η k • a) atTop (𝓝 u) := by simpa using (e.smul_const a).const_sub u
  have lim (u) : Tendsto (fun k => (p u - (1 + c * η k) * p (u - η k • a)) * (η k)⁻¹) atTop (𝓝 (q u)) := by
    obtain ⟨g, x, y, k⟩ := exists_slope t.affine u a
    exact (((x.tendsto' 0 _ y).comp e).sub (((t.affine.continuous.tendsto u).comp (l u)).const_mul c)).congr fun i => by
      have := (m i).1; simp only [comp, k]; field
  have A : MultiAffine q := fun u l s => tendsto_nhds_unique (lim _) <| ((lim _).add (((lim _).sub (lim _)).const_smul s)).congr fun k => by
    have := t.affine.translate (-(η k • a)) u l s
    simp only [← sub_eq_add_neg] at this; simp only [this, t.affine u l s, smul_eq_mul]; ring
  obtain ⟨D, d, d', n⟩ := t.affine.exists_grid y A x.symm
  choose K₁ w H using fun k => t.cone (r := 1 + c * η k) (smul_nonneg (m k).1.le z) (by obtain ⟨x, y⟩ := m k; field_simp at y; nlinarith [neg_abs_le c])
  choose K₂ w' H' using fun k => (w k).scale (inv_pos.2 (m k).1).le 0
  refine natural_of_limit w' A d d' fun u g => ?_
  obtain ⟨i, b, s⟩ : ∃ i ∈ ({deg u, deg u - 1} : Set ℤ), 0 < (-1) ^ i * q u := by
    simpa [zpow_sub_one₀, or_comm] using (mul_ne_zero (zpow_ne_zero (deg u) (neg_ne_zero.2 one_ne_zero)) (n u g).2).lt_or_gt
  refine ⟨i, _, s.le, (lim u).abs, ?_⟩
  have f (s : Finset Λ) : Continuous fun x => p (s.piecewise u x) * p x :=
    (t.affine.continuous.comp (continuous_pi fun l => by by_cases m : l ∈ s <;> simp [m] <;> fun_prop)).mul t.affine.continuous
  filter_upwards [((lim u).const_mul _).eventually_const_lt s, eventually_all.2 fun s => (((f s).tendsto u).comp (l u)).eventually_const_lt (u := 0)
    (by simpa [Finset.piecewise_same] using (n u g).1)] with k x y
  simpa [abs_of_pos (m k).1] using H' k (H k u y i b (nonneg_of_mul_nonneg_left (by linarith) (inv_pos.2 (m k).1)))

end SteinbergForms.Descent.Kernel.Seq
