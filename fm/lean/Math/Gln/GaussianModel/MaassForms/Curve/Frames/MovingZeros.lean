import Gln.GaussianModel.MaassForms.Curve.Frames.Castelnuovo

noncomputable section

namespace Maass.Frames

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function Divisor MeasureTheory

variable {k : Lin} [Tensor k] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P]
  {T T' : Frame k G P} {E F F' B B' : Divisor G P} {α : Profile G} {ε ρ : ℝ}

def bracket (T T' : Frame k G P) (α : Profile G) (A A' : Divisor G P) : k.Sub Unit := T.K A ⊓ T'.K A' ⊔ T.D T' α

def err (C : Curve k G P) (α : Profile G) : ℝ := α.mass ^ 2 + C.bound * ∫ g, α g ^ 2

theorem thin_err (C : Curve k G P) (p : 0 < ρ) : ∀ᶠ α in thin G, err C α ≤ ρ * α.mass := by
  have c := C.bound_nonneg
  obtain ⟨δ, q, rfl⟩ : ∃ δ > 0, ρ = (1 + C.bound) * δ := ⟨ρ / (1 + C.bound), by positivity, by field_simp⟩
  filter_upwards [thin_le q, tendsto_mass_thin.eventually_le_const q] with α a b
  have : ∫ g, α g ^ 2 ≤ δ * α.mass := by
    rw [mass_eq_integral, ← integral_const_mul]
    exact integral_mono_of_nonneg (.of_forall fun g => sq_nonneg _) ((α.continuous.integrable_of_hasCompactSupport α.hasCompactSupport).const_mul δ)
      (.of_forall fun g => by linear_combination mul_le_mul_of_nonneg_right (a g) (α.nonneg g))
  unfold err; linear_combination C.bound * this + mul_le_mul_of_nonneg_right b α.mass_nonneg

def Lowers (α : Profile G) (ρ : ℝ) (E : Divisor G P) : Prop :=
  ∃ A ≤ E, E.mass ≤ A.mass + ρ ∧ ∀ u x, 0 < α u → 0 < A x → α u + A x ≤ min (E (u • x)) (E x)

theorem thin_lowers {s : Set (Divisor G P)} (c : ∀ δ > 0, ∀ᶠ u : G in 𝓝 1, ∀ E ∈ s, ∀ x, |E (u • x) - E x| ≤ δ)
    (b : ∃ M, ∀ E ∈ s, ∃ B : Divisor G P, B.mass ≤ M ∧ ∀ x, 0 < E x → E x ≤ M ∧ 1 ≤ B x) (p : 0 < ρ) :
    ∀ᶠ α in thin G, ∀ E ∈ s, Lowers α ρ E := by
  obtain ⟨M, b⟩ := b
  obtain ⟨δ, p, l⟩ := exists_pos_mul_lt p M
  filter_upwards [thin_le (half_pos p), thin_support (c _ (half_pos p))] with α a o E m
  obtain ⟨B, w, b⟩ := b E m
  refine ⟨E.lower δ, fun x => by simp, ?_, fun u x h h' => ?_⟩
  · have := mass_mono (show E ≤ E.lower δ + δ • B from fun x => by
      simp only [Divisor.add_apply, lower_apply, Divisor.smul_apply, max_eq_left p.le]
      rcases le_or_gt (E x) 0 with h | h
      · exact h.trans (by have := B.nonneg x; positivity)
      · linear_combination le_max_left (E x - δ) 0 + δ * (b x h).2)
    rw [mass_add, mass_smul, max_eq_left p.le] at this; linear_combination this + δ * w + l
  · have := abs_le.1 (o (subset_tsupport α h.ne') E m x); have := a u
    simp only [lower_apply] at h' ⊢; grind

variable [Complete k]

section

variable (d : Disjoint T.sites T'.sites) {C : Curve k G P} (m : T ∈ C.frames) (m' : T' ∈ C.frames)
include d m m'

theorem excess_bracket_le (A A') (e : ε ∈ Set.Icc 0 α.mass) (h : B.mass + ε ≤ T.width) (h' : B'.mass + ε ≤ T'.width) :
    exc (bracket T T' α A A') (bracket T T' α B B') ≤
      T.unit * T'.unit * (α.mass * ((B - A).mass + (B' - A').mass) + (T.width + T'.width) * (α.mass - ε) + err C α) := by
  have w (A B : Divisor G P) : (B - A).mass = B.mass - (A ⊓ B).mass := by rw [← mass_sub inf_le_right]; congr 1; ext; simp; grind
  have a := excess_inf_diagonal_le d m m' α (E := A ⊓ B) (E' := A' ⊓ B') ((mass_mono inf_le_right).trans (by linarith [e.1]))
    ((mass_mono inf_le_right).trans (by linarith [e.1]))
  have b := le_excess_diagonal d e.1 e.2 h h'
  have l {A A' B B'} (l : A ≤ B) (l' : A' ≤ B') : bracket T T' α B B' ≤ bracket T T' α A A' :=
    sup_le_sup_right (inf_le_inf (K_anti T l) (K_anti T' l')) _
  refine (excess_mono₃ (l (inf_le_left (b := B)) (inf_le_left (b := B'))) le_rfl).trans ?_
  rw [excess_of_ge₂ (l inf_le_right inf_le_right), w, w]
  have := T.unit_pos; have := T'.unit_pos
  unfold exc at a b; unfold bracket err
  linear_combination a + b + T.unit * T'.unit * (pow_le_pow_left₀ e.1 e.2 2 + mul_le_mul_of_nonneg_left e.2 (add_nonneg B.mass_nonneg B'.mass_nonneg))

variable (p : 0 < α.mass) (v : tsupport α ⊆ C.nhd)
include p v

theorem excess_bracket_move_le (e : Lowers α ρ E) (h : F.mass + E.mass + α.mass ≤ T.width) (h' : F'.mass + E.mass + α.mass ≤ T'.width) :
    exc (bracket T T' α (F + E) F') (bracket T T' α F (F' + E)) ≤ T.unit * T'.unit * (ρ * α.mass + err C α) ∧
      exc (bracket T T' α F (F' + E)) (bracket T T' α (F + E) F') ≤ T.unit * T'.unit * (ρ * α.mass + err C α) := by
  obtain ⟨A, l, w, e⟩ := e
  have := E.mass_nonneg; have := F.mass_nonneg; have := F'.mass_nonneg; have := T.unit_pos; have := T'.unit_pos
  obtain ⟨D, r, i⟩ := exists_rules d m m' α (E := F) (E' := F') (by linarith) (by linarith)
  have a := (i _ ((box_le (T.sub F) (T'.sub F') E E).trans (inf_le_inf (K_le T (F + 0)) (K_le T' (F' + 0))))).trans
    (r.excess_box_le v (by simp; linarith) (by simp; linarith) l e)
  have b := le_excess_diagonal d p.le le_rfl (E := F + E) (E' := F') (by simpa) (by linarith)
  have c := le_excess_diagonal d p.le le_rfl (E := F) (E' := F' + E) (by linarith) (by simpa)
  simp only [exc, Frame.box, Frame.sub_K, Frame.sub_width, Frame.sub_unit, add_zero, mass_add] at a b c
  simp only [exc, bracket, err, ← sup_sup_distrib_right]
  constructor
  · linear_combination a + c + T.unit * T'.unit * α.mass * w
  · rw [sup_comm (T.K F ⊓ _)]; linear_combination a + b + T.unit * T'.unit * α.mass * w

theorem excess_bracket_nsmul_le {a a' b b' : Divisor G P} (l : b + b' ≤ a + a') (ha : Lowers α ρ a') (hb : Lowers α ρ b') {x x' : ℝ} {n : ℕ}
    (wa : a.mass ≤ x) (wb : b.mass ≤ x) (wa' : a'.mass ≤ x') (wb' : b'.mass ≤ x') (h : n * x + x' + α.mass ≤ T.width)
    (h' : n * x' + α.mass ≤ T'.width) : exc (bracket T T' α (n • a) (n • a')) (bracket T T' α (n • b) (n • b')) ≤
      2 * n * (T.unit * T'.unit * (ρ * α.mass + err C α)) := by
  suffices ∀ j i, i + j = n → exc (bracket T T' α (n • a) (n • a')) (bracket T T' α (i • a + j • b) (i • a' + j • b')) ≤
      2 * j * (T.unit * T'.unit * (ρ * α.mass + err C α)) by simpa using this n 0
  intro j; induction j with
  | zero => rintro i rfl; simp
  | succ j r =>
    intro i e
    replace r := r (i + 1) (by omega)
    simp only [succ_nsmul, add_right_comm _ _ (j • _)] at r
    simp only [succ_nsmul, ← add_assoc]
    rw [← e] at h h'; push_cast at h h' ⊢
    have w : (i • a + j • b).mass + x + x' + α.mass ≤ T.width := by simp only [mass_add, mass_nsmul]; linear_combination h + (i : ℝ) * wa + (j : ℝ) * wb
    have w' : (i • a' + j • b').mass + x' + α.mass ≤ T'.width := by simp only [mass_add, mass_nsmul]; linear_combination h' + (i : ℝ) * wa' + (j : ℝ) * wb'
    generalize i • a + j • b = F, i • a' + j • b' = F' at *
    have := mass_mono l; rw [mass_add, mass_add] at this
    have s := (excess_bracket_move_le d m m' p v ha (F := F + a) (F' := F') (by rw [mass_add]; linarith) (by linarith)).2
    have t := (excess_bracket_move_le d m m' p v hb (F := F + b) (F' := F') (by rw [mass_add]; linarith) (by linarith)).1
    have o : bracket T T' α (F + a + a') F' ≤ bracket T T' α (F + b + b') F' :=
      sup_le_sup_right (inf_le_inf_right _ (K_anti T (by simpa [add_assoc]))) _
    exact ((excess_triangle₄ ..).trans (add_le_add r ((excess_triangle₄ ..).trans (add_le_add s ((excess_mono₃ o le_rfl).trans t))))).trans_eq (by ring)

end

theorem excess_inf_sup_diagonal_le (C : Curve k G P) {s : Set (Divisor G P)} (u : ∀ t : ℝ, ∀ ρ > 0, ∀ᶠ α in thin G, ∀ E ∈ s, Lowers α ρ (t • E))
    (W : ℝ) {η : ℝ} (p : 0 < η) : ∀ᶠ α in thin G,
    ∀ T ∈ C.frames, ∀ T' ∈ C.frames, Disjoint T.sites T'.sites → T.width + T'.width ≤ W → ∀ A ∈ s, ∀ A' ∈ s, ∀ B ∈ s, ∀ B' ∈ s,
      B + B' ≤ A + A' → ∀ ε ∈ Set.Icc 0 α.mass, B.mass + ε ≤ T.width → B'.mass + ε ≤ T'.width →
        exc (T.K A ⊓ T'.K A') (T.K B ⊓ T'.K B' ⊔ T.D T' α) ≤ T.unit * T'.unit * (η * α.mass + W * (α.mass - ε)) := by
  obtain ⟨θ, θ₀, θ₁, θ₂⟩ : ∃ θ > 0, θ ≤ 1 ∧ max W 2 * θ ≤ η / 2 := by
    obtain ⟨θ, a, b⟩ := exists_pos_mul_lt (half_pos p) (max W 2)
    exact ⟨min θ 1, by positivity, by simp, le_trans (by gcongr; simp) b.le⟩
  obtain ⟨n, n₀, n₁⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat ((1 - θ) * W)).eventually_le_const
    (show 0 < θ ^ 2 / 2 by positivity))).exists
  obtain ⟨t, t₀, t₁, t₂⟩ : ∃ t ≥ 0, n * t = 1 - θ ∧ t * W ≤ θ ^ 2 / 2 :=
    ⟨(1 - θ) / n, div_nonneg (by linarith) n.cast_nonneg, by field_simp, by rwa [div_mul_eq_mul_div]⟩
  obtain ⟨ρ, ρ₀, ρ₁⟩ := exists_pos_mul_lt (half_pos p) (4 * n + 1)
  filter_upwards [u t ρ ρ₀, thin_err C ρ₀, thin_mass_pos, thin_support C.nhd_mem,
    tendsto_mass_thin.eventually_le_const (show 0 < θ ^ 2 / 2 by positivity)] with α u r μ₀ v μ₁ T m T' m' d w A _ A' sA B _ B' sB l ε e h h'
  have := T.unit_pos; have := T'.unit_pos; have := sub_nonneg.2 e.2
  have : 0 ≤ W := by linarith [e.1, B.mass_nonneg, B'.mass_nonneg]
  by_cases z : T.K A = ⊥ ∨ T'.K A' = ⊥
  · rw [excess_eq_zero₂.2 (by rcases z with z | z <;> simp [z])]; positivity
  simp only [K_eq_bot, not_or, not_le] at z
  have b : B.mass ≤ T.width := by linarith [e.1]
  have b' : B'.mass ≤ T'.width := by linarith [e.1]
  suffices ∃ F F', exc (bracket T T' α A A') (bracket T T' α F F') ≤ T.unit * T'.unit * (4 * n * ρ * α.mass) ∧
      (B - F).mass + (B' - F').mass ≤ max W 2 * θ by
    obtain ⟨F, F', a, b⟩ := this
    refine (excess_mono₃ (le_sup_left (b := T.D T' α)) le_rfl).trans ((excess_triangle₄ ..).trans ((add_le_add a (excess_bracket_le d m m' F F' e h h')).trans ?_))
    linear_combination T.unit * T'.unit * (α.mass * (b + θ₂ + ρ₁) + r + (α.mass - ε) * w)
  by_cases o : T.width ≤ θ ∨ T'.width ≤ θ
  ·
    refine ⟨A, A', by rw [excess_self₃]; positivity, le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) θ₀.le)⟩
    rcases o with o | o
    · linarith [mass_mono (tsub_le_self : B - A ≤ B), mass_mono (tsub_le_iff_right.2 (le_add_self.trans l))]
    · linarith [mass_mono (tsub_le_self : B' - A' ≤ B'), mass_mono (tsub_le_iff_left.2 (le_self_add.trans l))]
  simp only [not_or, not_le] at o
  have q (E : Divisor G P) : n • t • E ≤ E := fun x => by
    rw [nsmul_apply, Divisor.smul_apply, max_eq_left t₀, ← mul_assoc, t₁]; exact mul_le_of_le_one_left (E.nonneg x) (by linarith)
  have x {E : Divisor G P} {w} (h : E.mass ≤ w) : (t • E).mass ≤ t * w := by rw [mass_smul, max_eq_left t₀]; gcongr
  refine ⟨n • t • B, n • t • B', ?_, le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) θ₀.le)⟩
  · refine (excess_mono₃ (sup_le_sup_right (inf_le_inf (K_anti T (q A)) (K_anti T' (q A'))) _) le_rfl).trans
      ((excess_bracket_nsmul_le d m m' μ₀ v (fun y => ?_) (u _ sA) (u _ sB) (x z.1.le) (x b) (x z.2.le) (x b') ?_ ?_).trans ?_)
    · simpa [mul_add, t₀] using mul_le_mul_of_nonneg_left (l y) t₀
    · linear_combination T.width * t₁ + t₂ + μ₁ + θ * o.1 + t * (w + θ₀.trans o.1)
    · linear_combination T'.width * t₁ + μ₁ + θ * o.2 + θ / 2 * θ₀.le
    · linear_combination 2 * n * T.unit * T'.unit * r
  · simp only [mass_sub (q _), mass_nsmul, mass_smul, max_eq_left t₀, ← mul_assoc, t₁]; linear_combination θ * (b + b' + w)

end Maass.Frames
