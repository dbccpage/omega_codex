import Gln.GaussianModel.RankTwo.Descent.DirectImage.AuxiliarySystems.FlatProducts

namespace RankTwoForms.Diagonals
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Filter Topology Descent.Image

section
variable {Ω : Lin} [Tensor Ω] (V : Variety Ω (Fin 2)) {X : Sys Ω} {y c ε θ θ' : ℝ}

theorem pads_below (x : X.Over V.const V.field) (c0 : 0 < c) (t0 : 0 ≤ θ) (lt : θ < θ') :
    ∀ᶠ p in V.pads y, ∀ Λ ≥ c, V.hull X (fun _ => y) Λ ≤ θ * Λ → (p.1 * X).hull V.const (Λ * p.2) / p.2 ≤ θ' * Λ := by
  let s := {Λ | c ≤ Λ ∧ V.hull X (fun _ => y) Λ ≤ θ * Λ}
  obtain e | e := s.eq_empty_or_nonempty
  · exact .of_forall fun _ _ a b => (e.subset ⟨a, b⟩).elim
  have b : BddBelow s := ⟨c, fun _ h => h.1⟩
  have i0 := c0.trans_le (le_csInf e fun _ h => h.1)
  have t1 := t0.trans_lt lt
  obtain ⟨L, near, m⟩ := mem_closure_iff.1 (csInf_mem_closure e b) {L | θ * L < θ' * sInf s} (isOpen_lt (by fun_prop) continuous_const)
    (mul_lt_mul_of_pos_right lt i0)
  have L0 := c0.trans_le m.1
  filter_upwards [(V.tendsto_pads y x L0.le).eventually_le_const (m.2.trans_lt near), V.pads_over y] with p h ⟨_, k⟩ Λ l le
  have := c0.trans_le l
  obtain o | o := le_total Λ L
  · grw [Sys.hull_mono (Λ' := L * p.2) (by positivity) (by gcongr), h, csInf_le b ⟨l, le⟩]
  · grw [show Λ * p.2 = Λ / L * (L * p.2) by field, Sys.hull_mul_le (by positivity) ((one_le_div L0).2 o), mul_div_assoc, h, csInf_le b m]
    exact le_of_eq (by field)

theorem pads_uniform (x : X.Over V.const V.field) (y0 : 0 < y) (c0 : 0 < c) (e : 0 < ε) :
    ∀ᶠ p in V.pads y, ∀ Λ ≥ 0, (p.1 * X).hull V.const (Λ * p.2) / p.2 ≤ V.hull X (fun _ => y) Λ + 2 * ε * Λ + c := by
  filter_upwards [(Finset.Iic ⌈ε⁻¹⌉₊).eventually_all.2 fun j _ => pads_below V (y := y) x c0 (θ := j * ε) (by positivity) (lt_add_of_pos_right _ e),
    V.pads_over y] with p h ⟨o, k⟩ Λ l
  obtain ⟨lo, hi⟩ := hull_mem V x y0 l
  obtain s | s := le_total Λ c
  · linarith [(div_le_iff₀ k).2 ((o.mul x).hull_le (Λ := Λ * p.2) (by positivity)), mul_nonneg e.le l]
  have z : 0 < ε * Λ := mul_pos e (c0.trans_le s)
  have up := (Nat.ceil_lt_add_one (div_nonneg lo z.le)).le
  grw [h ⌈V.hull X (fun _ => y) Λ / (ε * Λ)⌉₊ (Finset.mem_Iic.2 (Nat.ceil_mono (by rwa [div_le_iff₀ z, inv_mul_cancel_left₀ e.ne']))) Λ s
    (by rw [mul_assoc, ← div_le_iff₀ z]; exact Nat.le_ceil _), up]
  linarith [div_mul_cancel₀ (V.hull X (fun _ => y) Λ) z.ne']

end

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {T P Z : ∀ n, Sys (Ω n)} {u v : I → ℝ} {ε : ℝ}

theorem hull_frame_le_hull_pad (h : Stable.CorankDominated 𝓕 T u P v ε) : ∀ᶠ n in 𝓕.𝒰, ∀ X : Sys (Ω n), X.Over (𝓕.const n) (𝓕.field n) → ∀ Λ ≥ 0,
    (P n * X).hull (𝓕.const n) (Λ * (v n / 𝓕.unit n ^ 2)) / (v n / 𝓕.unit n ^ 2) ≤
      (T n * X).hull (𝓕.const n) (Λ * (u n / 𝓕.unit n ^ 2)) / (u n / 𝓕.unit n ^ 2) + ε * Λ := by
  filter_upwards [h.le, h.first, h.second] with n le t s X x Λ l
  have := h.pos n; have := h.pos' n; have := (t.mul x).pos; have := 𝓕.unit_pos n
  obtain ⟨K, k, e, -⟩ := Sys.exists_minimiser (t.mul x).source (Λ := Λ * (u n / 𝓕.unit n ^ 2)) (by positivity)
  have := K.rank_nonneg
  rw [(t.mul x).raw_eq_rank_mul_hull] at e
  grw [le _ K x.top k _ (by positivity), Sys.hull_le (X := P n * K) (Sys.source_mem_mul s.source k.source) (by positivity), eq_sub_of_add_eq e.symm]
  exact le_of_eq (by field)

theorem exists_le_frame (z : 𝓕.Over Z) (e : 0 < ε) : ∃ y > 0, ∀ {T κ}, 𝓕.IsPad T κ 1 → ∀ᶠ n in 𝓕.𝒰, ∀ X : Sys (Ω n), X.Over (𝓕.const n) (𝓕.field n) → ∀ Λ ≥ 0,
    (𝓕.term n).hull X (fun _ => y * 𝓕.unit n) Λ ≤ (T n * Z n * X).hull (𝓕.const n) (Λ * (κ n / 𝓕.unit n ^ 2)) / (κ n / 𝓕.unit n ^ 2) + ε * Λ := by
  obtain ⟨δ, d, h⟩ := Stable.exists_corankDominated 𝓕 e
  refine ⟨δ, d, fun {T κ} t => ?_⟩
  have o := t.box.even.over
  have := eventually_pads (P := fun n p => ∀ X : Sys (Ω n), X.Over (𝓕.const n) (𝓕.field n) → ∀ Λ ≥ 0, (p.1 * X).hull (𝓕.const n) (Λ * p.2) / p.2 ≤
      (T n * X).hull (𝓕.const n) (Λ * (κ n / 𝓕.unit n ^ 2)) / (κ n / 𝓕.unit n ^ 2) + ε * Λ) (fun _ : Unit => o) d
    fun P v p ab _ => hull_frame_le_hull_pad (by simpa using h .univ t p .one (by simpa using ab ()) (by simp [d.le]) (by simp))
  filter_upwards [this, o, z] with n h o z X x Λ l
  have := t.unit_pos n; have := 𝓕.unit_pos n
  have := (𝓕.term n).pads_neBot (mul_pos d this)
  grw [mul_right_comm, ← Sys.hull_le_mul (𝓕.term n).rich (o.mul x).source z (by positivity)]
  exact le_of_tendsto ((𝓕.term n).tendsto_pads _ x l) (h.mono fun _ h => h X x Λ l)

theorem exists_frame_le (z : 𝓕.Rational Z) (e : 0 < ε) : ∃ y > 0, ∀ (t : ∀ n, Finset (Sys (Ω n))) (c : I → ℝ), (∀ n, 0 < c n) →
    ∃ P, 𝓕.Box P (fun _ => y) ∧ ∀ {T κ}, 𝓕.IsPad T κ 1 → 𝓕.Absorbed (T * P * Z) κ → ∀ᶠ n in 𝓕.𝒰, ∀ X ∈ t n, X.Over (𝓕.const n) (𝓕.field n) → ∀ Λ ≥ 0,
      (T n * Z n * X).hull (𝓕.const n) (Λ * (κ n / 𝓕.unit n ^ 2)) / (κ n / 𝓕.unit n ^ 2) ≤ (𝓕.term n).hull X (fun _ => y * 𝓕.unit n) Λ + 3 * ε * Λ + c n := by
  obtain ⟨δ, d, h⟩ := Stable.exists_corankDominated 𝓕 e
  have large (b : ℝ) : ∀ᶠ y in atTop, b ≤ δ * y := (tendsto_id.const_mul_atTop d).eventually_ge_atTop b
  obtain ⟨y, y0, y1, yz⟩ := ((eventually_gt_atTop 0).and ((large 1).and (eventually_all.2 fun i => large (𝓕.deg Z i)))).exists
  refine ⟨y, y0, fun t c c0 => ?_⟩
  obtain ⟨C, late, pad⟩ := exists_auxiliarySystem_of_terms (𝓕 := 𝓕) (X := fun _ : Empty => 1) nofun y0
  have pos (n) := mul_pos y0 (𝓕.unit_pos n)
  have ne (n) := (𝓕.term n).pads_neBot (pos n)
  choose p q le using fun n => ((late n).and ((t n).eventually_all.2 fun X _ => eventually_imp_distrib_left.2 fun x : X.Over _ _ =>
    pads_uniform (𝓕.term n) x (pos n) (c0 n) e)).exists
  have pad := (pad (fun n => (p n).1) (fun n => (p n).2) q).1
  refine ⟨_, pad.box, fun {T κ} k ab => ?_⟩
  filter_upwards [hull_frame_le_hull_pad (h .univ pad k z ab (fun i _ => ⟨y1, yz i⟩) (by simp))] with n h X m x Λ l
  have := h X x Λ l
  simp only [Finset.compl_univ, Finset.prod_empty, mul_one, Pi.mul_apply, mul_div_cancel_right₀ _ (pow_pos (𝓕.unit_pos n) 2).ne'] at this
  linarith [le n X m x Λ l]

end RankTwoForms.Diagonals
