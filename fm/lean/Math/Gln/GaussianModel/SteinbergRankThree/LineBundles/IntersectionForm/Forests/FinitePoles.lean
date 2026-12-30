import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Finiteness.GradedInduction

noncomputable section
namespace SteinbergRankThree.Half.Domain
open Function Set Filter Rees IsUltrametricDist
open scoped NNReal

variable [Datum] {P : Type} [Leaf P] {𝕜 : Coef} {Y : Set P} {v μ : P → ℝ≥0} {f : P → Cl} (d : Domain 𝕜 Y) (n : NefOn 𝕜 Y v) (l : 1 ≤ v)
include d n l

private theorem exists_tame_model : ∃ B : Subalgebra 𝕜.int (P → Cl), IsModel {z ∈ Y | v z = 1} B ∧ ∀ a ∈ B, a ∈ tame 𝕜 v Y 1 := by
  obtain ⟨A, M⟩ := d.exists_isModel
  obtain ⟨s, k, e⟩ := n
  have b {g} (m : g ∈ s) : g ∈ Sec 𝕜 Y v := Sec_congr e ▸ span_le_Sec k (Submodule.subset_span m)
  let B := A ⊔ Algebra.adjoin _ (s : Set (P → Cl))
  have i : B ≤ Integral 𝕜 {z ∈ Y | v z = 1} :=
    sup_le (M.le.trans (Integral_anti (sep_subset ..))) (Algebra.adjoin_le fun g m => ⟨k g m, fun z w => ((b m).2 z w.1).trans w.2.le⟩)
  have o {a} (m : a ∈ A) : a ∈ tame 𝕜 v Y 1 := mem_tame l (n := 0) (by rw [pow_zero, mul_one]; exact M.le m)
  let T := (tame 𝕜 v Y 1).toSubalgebra (o A.one_mem) fun x y p q =>
    let ⟨n, p, q⟩ := (Eventually.and p q).exists
    mem_tame l (n := n + n) (by simpa [pow_add] using mul_mem_Sec p q)
  refine ⟨B, ?_, show B ≤ T from sup_le (fun _ => o) (Algebra.adjoin_le fun g m => mem_tame l (n := 1) (by simpa using b m))⟩
  convert M.extend (B := B) le_sup_left (M.fg.sup (Subalgebra.fg_adjoin_finset s)) fun f m => (i m).1 using 1
  exact Set.ext fun z => and_congr_right fun m => ⟨fun b f n => (i n).2 z ⟨m, b⟩, fun b =>
    le_antisymm (e m ▸ Finset.sup_le fun g n => b g (Algebra.mem_sup_right (Algebra.subset_adjoin n))) (l z)⟩

theorem mem_tame_of_le (h : f ∈ Sec 𝕜 {z ∈ Y | v z = 1} 1) : f ∈ tame 𝕜 v Y 1 := by
  obtain ⟨B, M, T⟩ := exists_tame_model d n l
  obtain ⟨t, k⟩ := M.noetherian_one (J := Empty) (s := fun _ => ∅) (κ := Unit) nofun 0 (fun (a : ℕ) _ => f ^ a) fun a _ => by simpa using pow_mem_Sec h a
  obtain ⟨N, b⟩ := t.exists_le
  obtain ⟨u, a, r, s, c, e, k⟩ := k (N + 1)
  have k (j) (m : j ∈ r) := T (c j) (by obtain ⟨o, -, m⟩ := k j m; simpa [Subsingleton.elim o 0] using m)
  obtain ⟨j, a, k⟩ := (Eventually.and (T u a) ((eventually_all_finset r).2 k)).exists
  obtain ⟨C, x⟩ := d.exists_le h.1.nefOn
  obtain ⟨m, y⟩ := pow_unbounded_of_one_lt C one_lt_ell
  refine mem_tame l (n := j * (m + 1)) ⟨h.1, fun z w => ?_⟩
  simp only [mul_one, Pi.pow_apply, pow_mul] at a k ⊢
  have o : 1 ≤ v z ^ j := one_le_pow₀ (l z)
  obtain p | p := le_or_gt (ℓ : ℝ≥0) (v z ^ j)
  · exact (x z w).trans (y.le.trans (pow_le_pow p o m.le_succ))
  refine le_trans ?_ (le_self_pow₀ o m.succ_ne_zero)
  obtain q | q := le_or_gt ‖f z‖₊ 1
  · exact q.trans o
  have p : ‖-(ℓ * u z)‖₊ < ‖(1 : Cl)‖₊ := by simpa [inv_mul_lt_iff₀ ell_pos] using (a.2 z w).trans_lt p
  have p : ‖1 - ℓ * u z‖₊ = 1 := by rw [sub_eq_add_neg, nnnorm_add_eq_max_of_nnnorm_ne_nnnorm p.ne', max_eq_left p.le, nnnorm_one]
  have : ‖((1 - ℓ * u) * f ^ (N + 1) : P → Cl) z‖₊ ≤ v z ^ j * ‖f z‖₊ ^ N := by
    rw [e (), Finset.sum_apply]
    exact nnnorm_sum_le_of_forall_le fun i m => by simpa using mul_le_mul' ((k i m).2 z w) (pow_le_pow_right₀ q.le (b i (s m)))
  exact le_of_mul_le_mul_right (by simpa [p, pow_succ'] using this) (pow_pos q.pos N)

theorem localise (k : NefOn 𝕜 Y μ) (h : f ∈ Sec 𝕜 {z ∈ Y | v z = 1} μ) {ε : ℝ≥0} (p : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, f ∈ Sec 𝕜 Y (μ * v ^ k) ⊔ Sec 𝕜 Y (ε • v ^ k) := by
  classical
  obtain ⟨B, M, T⟩ := exists_tame_model d n l
  obtain ⟨s, k, e⟩ := k
  obtain ⟨m, p⟩ := NNReal.exists_pow_lt_of_lt_one p (inv_lt_one_of_one_lt₀ one_lt_ell)
  obtain ⟨C, x⟩ := d.exists_le h.1.nefOn
  obtain ⟨δ, q, r⟩ := exists_pos_mul_lt one_pos (ℓ ^ m * C)
  obtain ⟨u, a, b⟩ := M.dense (H := Y.piecewise v fun z => ℓ * height z)
    (le_piecewise (fun z _ => l z) fun z _ => one_le_mul one_lt_ell.le (one_le_height z))
    (fun a m => (Eventually.and (T a m) (M.le m).1.tame).mono fun n ⟨x, y⟩ => ⟨x.1, fun z _ => by
      by_cases w : z ∈ Y
      exacts [by simpa [w] using x.2 z w, by simpa [w] using y.2 z trivial]⟩) k (Sec_mono subset_rfl (fun z w => (e w.1).ge) h) q
  have c := d.mem_tame_of_le n l (f := fun z => (ℓ : Cl)⁻¹ ^ m * f z * u z) ⟨by have := h.1; have := a.1; is_fn, fun z w => by
    simp only [nnnorm_mul]; grw [x z w.1, a.2 z w]; simpa using r.le⟩
  filter_upwards [b, c] with j b c
  refine Submodule.mem_sup.2 ⟨_, ⟨b.1, fun z w => (b.2 z trivial).trans (by simp [w, e w, mul_comm])⟩, u * f, ⟨a.1.mul h.1, fun z w => ?_⟩, by ring⟩
  refine le_trans (le_of_eq ?_) (mul_le_mul' p.le ((c.2 z w).trans (mul_one _).le))
  simp [field]

end SteinbergRankThree.Half.Domain
