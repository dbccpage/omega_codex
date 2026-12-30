import Gln.GaussianModel.SteinbergForms.Descent.Kernels.Degrees
import Gln.GaussianModel.SteinbergForms.Descent.Kernels.Relabelling

noncomputable section
namespace SteinbergForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset Real Kernel

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {I Λ : Type} [DecidableEq I] [DecidableEq Λ] [Fintype Λ] {T T' : Table Λ} {L : Set Λ}
  {K : Kernel Ω I Λ} {v : ℕ} {R ε : ℝ}

theorem Kernel.Near.map (h : K.Near T v R ε) (e : Emb Ω Ω') : (K.map e.toHom).Near T v R ε :=
  ⟨h.coins, fun m l => (h.exact m l).map _, fun m => by rw [Kernel.h_map]; exact h.near m⟩

theorem Table.Natural.only (h : T.Natural Ω) (o : T.Only L) {A : Set Site} (c : A.Countable) (R : ℝ) (e : 0 < ε) :
    ∀ᶠ v in atTop, ∃ K : Kernel Ω I Λ, K.Only L ∧ On Aᶜ K.sub ∧ K.Near T v R ε := by
  classical
  filter_upwards [h I A c R ε e] with v ⟨K, a, h⟩
  let f (l) := if l ∈ L then some l else none
  have k {j j' : Λ → ℤ} (e : ∀ l ∈ L, j l = j' l) : Kernel.subst f j = Kernel.subst f j' := by ext l; by_cases m : l ∈ L <;> simp [f, m, e]
  have r (j) : ‖pos v (0 + Kernel.subst f j)‖ ≤ ‖pos v j‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => le_trans (by by_cases m : l ∈ L <;> simp [f, m, pos]; positivity) (norm_le_pi_norm _ l)
  refine ⟨K.comap _ (subst_mono f) 0, ⟨fun e => by simp [k (j' := 0) e], fun e => by simp [k e]⟩, a, h.coins,
    fun m => exact_subst (by grind) (h.exact ((r _).trans m)), fun {j} m => ?_⟩
  have := h.near ((r _).trans m)
  simp only [Table.h, o (u := pos v (0 + Kernel.subst f j)) (u' := pos v j) (by simp +contextual [pos, f])] at this; exact this

theorem Table.eventually_deg_eq (T : Table Λ) {u} (n : T.p u ≠ 0) : ∀ᶠ x in 𝓝 u, T.deg x = T.deg u := by
  obtain ⟨a, b, m, H⟩ := Seq.exists_box (fun _ => dense_univ) (((T.affine.continuous.tendsto u).mul_const (T.p u)).eventually_const_lt (mul_self_pos.2 n))
  filter_upwards [eventually_all.2 fun l => ((continuous_apply l).tendsto u).eventually (Icc_mem_nhds (m l).2.2.1 (m l).2.2.2)] with g i
  exact path_induction (Q := (T.deg · = T.deg u)) u g rfl fun x l y y' => (T.same (pos_of_mul_pos_left
    (by linarith [mul_pos (H x (by grind)) (H (Function.update x l (g l)) (by grind))]) (mul_self_nonneg (T.p u)))).trans

namespace Kernel.Seq
variable {K : ℕ → Kernel Ω Empty Λ} {p : (Λ → ℝ) → ℝ} {deg : (Λ → ℝ) → ℤ}

theorem Tends.near (t : Tends K p deg) (R : ℝ) (e : 0 < ε) : ∀ᶠ v in atTop, (K v).Near t.table v R ε := by
  suffices ∀ᶠ v in atTop, ∀ j, ‖pos v j‖ ≤ R → (∀ l, (K v).Exact j l) ∧ ∑ᶠ n, |(K v).h n j - t.table.h n (pos v j)| ≤ ε from
    this.mono fun v h => ⟨Subsingleton.elim .., (h _ · |>.1), (h _ · |>.2)⟩
  by_contra h
  obtain ⟨φ, m, h⟩ := extraction_of_frequently_atTop (not_eventually.1 h)
  simp only [not_forall, exists_prop] at h
  choose j b h using h
  obtain ⟨u, -, ψ, m', l⟩ := (isCompact_closedBall 0 R).tendsto_subseq fun k => mem_closedBall_zero_iff.2 (b k)
  replace m := m.comp m'
  have a : KernelSequenceCondition (Function.extend (φ ∘ ψ) (j ∘ ψ) (fl u)) u := fun i U o => Filter.mem_map.2 <| by
    obtain ⟨N, x⟩ := eventually_atTop.1 (tendsto_pi_nhds.1 l i o)
    filter_upwards [Filter.mem_map.1 (kernelSequenceCondition_fl u i o), eventually_ge_atTop ((φ ∘ ψ) N)] with v y z
    by_cases c : ∃ k, (φ ∘ ψ) k = v
    · obtain ⟨k, rfl⟩ := c; simp only [Set.mem_preimage, m.injective.extend_apply]; exact x k (m.le_iff_le.1 z)
    · simp only [Set.mem_preimage, Function.extend_apply' _ _ _ c]; exact y
  have x := (t.sharp a).main.comp m.tendsto_atTop
  have y := (t.sharp a).size.comp m.tendsto_atTop
  have z := ((t.affine.continuous.tendsto u).comp l).abs
  obtain ⟨k, w, d, x, y, z⟩ := ((m.tendsto_atTop.eventually (t.windows a a)).and ((l.eventually (eventually_imp_distrib_left.2 t.table.eventually_deg_eq)).and
    ((Metric.tendsto_nhds.1 x (ε / 4) (by positivity)).and ((Metric.tendsto_nhds.1 y (ε / 4) (by positivity)).and (Metric.tendsto_nhds.1 z (ε / 4) (by positivity)))))).exists
  rw [Function.comp_apply, m.injective.extend_apply] at x y
  rw [m.injective.extend_apply] at w
  refine h (ψ k) ⟨w _ le_rfl le_rfl, ?_⟩
  simp only [Function.comp, Real.dist_eq, Table.h, Kernel.h, Tends.table] at d x y z ⊢
  generalize pos (φ (ψ k)) (j (ψ k)) = g at d z
  unfold cx at x y; generalize ((K (φ (ψ k))).spaces Unit).twist (j (ψ k)) = E at x y
  have s := ((hasSum_size E).update (deg g) |E.h (deg g) () - (|p g|)|).congr_fun (g := fun n => |E.h n () - if deg g = n then |p g| else 0|) fun n => by
    by_cases e : n = deg g <;> simp [e, eq_comm (b := n), Cx.h_nonneg]
  rw [← tsum_eq_finsum (L := .unconditional _) (((E.finite_h ()).insert (deg g)).subset fun n => by simp; grind)]
  refine s.tsum_eq.trans_le ?_
  have a := E.h_nonneg (deg g) ()
  clear * - a d x y z; grind

theorem Tends.shift [Complete Ω] [IsRich Ω] (t : Tends K p deg) (m : ℤ) : ∃ T : Table Λ, T.Natural Ω ∧ T.p = p ∧ ∀ u, T.deg u = deg u - 2 * m := by
  obtain ⟨K', w, h⟩ := t.windows.scale zero_le_one (-(2 * m))
  have t : Tends K' p (deg · - 2 * m) :=
    ⟨t.affine, fun u => by simpa [zpow_sub₀, (even_two_mul m).neg_one_zpow] using t.sign u, w, fun a => by simpa [sub_eq_add_neg] using h (t.sharp a)⟩
  refine ⟨t.table, fun I _ A c R ε e => (t.near R e).mono fun v h => ?_, rfl, fun _ => rfl⟩
  obtain ⟨g, o⟩ := exists_on_compl c (K' v).sub
  exact ⟨((K' v).bare I).map (perm g).toHom, o, .map (K := (K' v).bare I) ⟨rfl, fun m l => ⟨(h.exact m l).1, (h.exact m l).2⟩, h.near⟩ _⟩

end Kernel.Seq

variable (Ω) [Complete Ω] [IsRich Ω]

theorem Weight.IsStable.exists_table {w : Weight Λ} (s : w.IsStable) (J : Finset Λ) (θ : ℝ) :
    ∃ T : Table Λ, T.Natural Ω ∧ T.Only J ∧ ∀ S ⊆ J, T.p (vertex S) = (-1) ^ #(J \ S) * ((w S).1 * sin ((w S).2 - θ)) ∧
      (T.p (vertex S) ≠ 0 → T.deg (vertex S) = ⌊((w S).2 - θ) / π⌋ + #(J \ S)) := by
  obtain ⟨p, ⟨K, deg, t⟩, f⟩ := natural_fits Ω s J θ
  obtain ⟨m, d⟩ := s.exists_shift Ω (T := t.table) f
  obtain ⟨T, n, a, b⟩ := (t.subst (fun l => if l ∈ J then some l else none) (by grind) (J.piecewise 0 (-1))).shift m
  simp only [subst_piecewise] at a b
  refine ⟨T, n, fun u u' e => by simp only [a, b, J.piecewise_congr e fun _ _ => rfl, and_self], fun S s => ?_⟩
  simp only [a, b, piecewise_vertex s]
  exact ⟨f S s, fun n => sub_eq_of_eq_add (d S s n)⟩

theorem Weight.IsStable.exists_pencil {w : Weight Λ} (h : w.IsStable) (J : Finset Λ) (θ : ℝ) :
    ∃ T : Table (Option Λ), T.Natural Ω ∧ ∀ S ⊆ J, ∀ s,
      T.p (·.elim s (vertex S)) = (-1) ^ #(J \ S) * ((w S).1 * (sin ((w S).2 - θ) - s * cos ((w S).2 - θ))) ∧
      (T.p (·.elim s (vertex S)) ≠ 0 → T.deg (·.elim s (vertex S)) = ⌊((w S).2 - (θ + arctan s)) / π⌋ + #(J \ S)) := by
  obtain ⟨p, ⟨K, deg, t⟩, f⟩ := natural_pencil Ω h J θ
  have g (s S) (m : S ⊆ J) : p (·.elim s (vertex S)) = (-1) ^ #(J \ S) * (√(1 + s ^ 2) * (w S).1 * sin ((w S).2 - (θ + arctan s))) := by
    rw [f S m, ← sub_sub, sin_sub _ (arctan s), sin_arctan, cos_arctan]; field
  have e (s : ℝ) (u : Λ → ℝ) : (·.elim s 0) + subst id u = (·.elim s u) := by ext (_ | _) <;> simp
  choose m d using fun s : ℝ => (h.turn 0 (sqrt_nonneg (1 + s ^ 2))).exists_shift Ω (J := J) (θ := θ + arctan s)
    (T := t.table.subst id (by simp +contextual) (·.elim s 0)) fun S m => by simp [e, g s S m, Weight.turn]
  simp only [Table.subst_p, Table.subst_deg, e, Weight.turn, add_zero, Seq.Tends.table] at d
  obtain ⟨o, z⟩ : ∃ s, ∀ S, sin ((w S).2 - (θ + arctan s)) ≠ 0 := by
    obtain ⟨x, n, a, b⟩ := ((eventually_all.2 fun S => eventually_sin_ne ((w S).2 - θ)).and (Ioo_mem_nhdsGT pi_div_two_pos)).exists
    exact ⟨tan (-x), fun S => by rw [arctan_tan (by linarith) (by linarith), ← sub_sub, sub_neg_eq_add]; exact n S⟩
  obtain ⟨T, n, a, b⟩ := t.shift (m o)
  refine ⟨T, n, fun S i s => ⟨a ▸ f S i s, fun n => ?_⟩⟩
  have k {s s'} (o : s ≤ s') (n : p (·.elim s (vertex S)) ≠ 0) (n' : p (·.elim s' (vertex S)) ≠ 0) : m s = m s' := by
    have e : Function.update (fun l : Option Λ => l.elim s (vertex S)) none s' = (·.elim s' (vertex S)) := by ext (_ | _) <;> simp
    have := step t.table (u := (·.elim s (vertex S))) (l := none) (x := (w S).2 - (θ + arctan s)) (y := (w S).2 - (θ + arctan s')) o
      ⟨by linarith [arctan_mono o], by linarith [arctan_lt_pi_div_two s', neg_pi_div_two_lt_arctan s]⟩ <| by
        simp only [e, Seq.Tends.table_p, g _ S i, mul_ne_zero_iff] at n n' ⊢
        linarith [mul_pos (show 0 < √(1 + s ^ 2) * √(1 + s' ^ 2) by positivity) (mul_self_pos.2 (mul_ne_zero (mul_ne_zero n.1 n.2.1.2) (mul_ne_zero n.2.2 n'.2.2)))]
    simp only [e, Seq.Tends.table_deg, d s S i n, d s' S i n'] at this; omega
  rw [a] at n
  have n' : p (·.elim o (vertex S)) ≠ 0 := by simp only [g _ S i, mul_ne_zero_iff] at n ⊢; exact ⟨n.1, ⟨by positivity, n.2.1.2⟩, z S⟩
  rw [b, d s S i n, (le_total s o).elim (k · n n') (k · n' n |>.symm)]; ring

end SteinbergForms.Descent
