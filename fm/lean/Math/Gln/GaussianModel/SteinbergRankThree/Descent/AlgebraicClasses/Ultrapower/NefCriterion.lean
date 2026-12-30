import Gln.GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.Ultrapower.SemicontinuityWitness

namespace SteinbergRankThree.Descent.Ultra
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hodge Variety Family Riemann

attribute [local irreducible] Family.vol Family.hull Family.inter

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {𝓕 : Family V} {W G Y S L : ℕ → Sys Ω} {X Z : Sys Ω} {u : ℕ → ℕ} {H ζ ξ : V.Cl} {σ a b : ℝ}

theorem inter_pow_pow (e : ∀ n, 𝓕.unit n = u n) (x : V.Finite X) (z : V.Finite Z) : 𝓕.inter (X ^ u ·) (Z ^ u ·) = V.cls X ⬝ V.cls Z := by
  have p {X} (x : V.Finite X) := pure_pow x (hasVolume x) (tendsto_unit e)
  have := vol_mul (p x).1.rational (p z).1.rational
  simp only [Pi.mul_def, ← mul_pow, (p x).2, (p z).2, (p (x.mul z)).2, cls_mul x z, dot_add, add_dot, dot_comm _ (V.cls X)] at this
  linarith

theorem exists_inter_le_mul (w : 𝓕.Rational W) (v : 0 < 𝓕.vol W) (g : 𝓕.Rational G) : ∃ C, ∀ P, 𝓕.Rational P → 𝓕.inter P G ≤ C * 𝓕.inter W P := by
  refine (exists_inter_le w v g).imp fun C ⟨_, h⟩ P p => not_lt.1 fun l => ?_
  obtain ⟨j, large⟩ := exists_lt_nsmul (sub_pos.2 l) C
  have := h _ (p.pow j)
  rw [inter_pow_left p g, inter_pow w p] at this
  linarith [nsmul_eq_mul j (𝓕.inter P G - C * 𝓕.inter W P)]

def Chain (H ζ : V.Cl) (X : Sys Ω) : Prop :=
  ∀ ⦃Q S L : Sys Ω⦄, Q.Over V.const V.const → Splits V.const (X * Q) S L → H ⬝ V.chern S + ζ ⬝ V.chern L ≤ H ⬝ V.chern (X * Q)

theorem chain_cuts (h : Cuts 𝓕 W Y S L σ) (k : Knife 𝓕 W G) (y : HasClass 𝓕 Y ξ) (p : 0 < σ) (nef : Nef H) (one : H ⬝ H = 1) (chain : ∀ n, Chain H ζ (Y n))
    (sub : a < √(𝓕.vol S)) (quot : ∀ᶠ n in 𝓕.𝒰, b ≤ ζ ⬝ (𝓕.unit n)⁻¹ • V.cls (L n)) : σ / 2 * a + (1 - σ / 2) * b ≤ H ⬝ ξ := by
  refine le_of_tendsto_of_tendsto ((h.share.share.mul_const a).add ((h.tendsto_quot y.rational.over k.left.over).mul_const b))
    (((form H).continuous.tendsto _).comp y.tendsto) ?_
  filter_upwards [quot, (h.tame k y p).le_sqrt sub, h.splits, y.finite, k.left.over] with n quot ⟨_, sub⟩ s y w
  have c := over_plain w V.const
  have := chain n c s
  have z := 𝓕.unit_pos n
  replace sub := sub.trans (by simpa only [one, Real.sqrt_one, one_mul] using nef.sqrt_mul_le (nef_cls (S n)))
  rw [dot_smul, le_inv_mul_iff₀ z] at quot
  simp only [Variety.chern, cls_mul y (.const c), cls_const c, add_zero, dot_smul] at this
  change (S n).rank / (Y n * plain (W n)).rank * a + _ ≤ H ⬝ _
  rw [dot_smul, le_inv_mul_iff₀ z, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, mul_div_assoc', div_le_iff₀ (y.mul (.const c)).over.pos]
  linarith [mul_le_mul_of_nonneg_left sub (S n).rank_nonneg, mul_le_mul_of_nonneg_left quot (L n).rank_nonneg]

variable {s : Submonoid (Sys Ω)} (often : ∀ η > 0, ∃ᶠ p in V.pads η, p.1 ∈ s) (nef : Nef H) (one : H ⬝ H = 1)
  (lim : ∀ η > 0, Tendsto (fun p => V.cls p.1) (V.pads η) (𝓝 (η • H))) (nef' : Nef ζ) (degree : H ⬝ ζ = 1) (chain : ∀ X ∈ s, Chain H ζ X)
include often nef one lim nef' degree chain

theorem dot_le_of_chain (x : V.Finite X) (big : 0 < V.cls X ⬝ V.cls X) : V.cls X ⬝ ζ ≤ V.cls X ⬝ H := by
  refine not_lt.1 fun lt => ?_
  obtain ⟨ε, e0, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) 5
  obtain ⟨𝓕, u, W, G, e, -, w, k⟩ := exists_knife x big
  have pow {Z} (z : V.Finite Z) := hasClass_pow z (tendsto_unit e)
  have deg {Z} (z : V.Finite Z) := (inter_pencil w (pow z).rational).trans (inter_pow_pow e x z)
  have v : 0 < 𝓕.vol W := by rwa [← inter_self k.left, inter_pencil w k.left, inter_comm w.right k.left, deg x]
  obtain ⟨C, serre⟩ := exists_inter_le_mul k.left v k.right
  obtain ⟨ρ, cut, wide, wider⟩ := ((k.eventually_cuts_mem (often := often) v (2 * (V.cls X ⬝ H) + 1) e0).and
    ((eventually_gt_atTop ε).and (eventually_ge_atTop (C * (V.cls X ⬝ ζ))))).exists
  have r0 := e0.trans wide
  have r2 := mul_pos two_pos r0
  have t (a : V.Cl) : Tendsto (fun p => a ⬝ V.cls p.1) (V.pads (2 * ρ)) (𝓝 (2 * ρ * (a ⬝ H))) :=
    dot_smul _ a H ▸ ((form a).continuous.tendsto _).comp (lim _ r2)
  have rad : Tendsto (fun p => radius V p.1) (V.pads (2 * ρ)) (𝓝 (2 * ρ)) :=
    ((by fun_prop : Continuous fun a : V.Cl => √(a ⬝ a)).tendsto' _ _ (by rw [dot_smul, smul_dot, one, mul_one, Real.sqrt_mul_self r2.le])).comp (lim _ r2)
  obtain ⟨⟨P, _⟩, mem, ⟨p, -⟩, ⟨lo, hi⟩, low, gap⟩ := ((often _ r2).and_eventually ((V.pad_width.choose_spec _ r2).and
    ((rad.eventually (Ioo_mem_nhds (a := ρ) (b := 3 * ρ) (by linarith) (by linarith))).and
    (((t (V.cls X)).eventually_le_const (u := (2 * (V.cls X ⬝ H) + 1) * ρ) (by linarith)).and
    (((rad.sub ((t (V.cls X)).div rad r2.ne')).add (t (ζ - H - H))).eventually_const_lt (u := 5 * ε - V.cls X ⬝ ζ)
      (by rw [mul_div_cancel_left₀ _ r2.ne', sub_dot, sub_dot, dot_comm ζ, degree, one]; linarith)))))).exists
  replace p : V.Finite P := .of_width p
  obtain ⟨pure, bound, vol, -⟩ := line_bundle (M := 1) (m := u) x p e (by simp) w
  rw [Nat.cast_one, div_one] at vol
  obtain ⟨O, S, L, σ, o, thin, h, share, sub⟩ := cut _ pure bound (vol ▸ lo.le) (deg p ▸ low)
  have y := thin.hasClass.mul (pow p)
  have s1 := sub_nonneg.2 (h.le_one k y.rational.over)
  have s0 : 0 < σ := by nlinarith only [share, wide, r0]
  have s2 : 0 < 2 - σ := by linarith
  obtain ⟨B, b⟩ := (h.tame_quot k y).2
  have := chain_cuts h k y s0 nef one (fun n => chain _ (mul_mem (o n) (pow_mem mem _))) sub <|
    eventually_le_dot (B := B) (form ((2 - σ)⁻¹ • (V.cls P + (1 - (1 - σ) * C) • V.cls X)))
    (b.mono fun n b => by rw [norm_smul_of_nonneg (inv_pos.2 (𝓕.unit_pos n)).le, inv_mul_le_iff₀' (𝓕.unit_pos n)]; exact b.2)
    (fun Z z big c lt => ((h.tame_quot k y).le_dot z big e (lt.trans_le (by
      have r := (pow z).rational
      have le := h.le_inter_quot (c := 0) k y.rational r le_rfl (hull_nonneg y.rational.over le_rfl) (by simp)
      grw [inter_mul r thin.null.rational pure.rational, thin.null.inter_eq r, inter_pow_pow e z p, inter_comm r k.left, serre _ r, deg z, dot_comm] at le
      change _ ⬝ _ ≤ _
      rw [smul_dot, inv_mul_le_iff₀ s2, add_dot, smul_dot]
      linarith only [le]))).mono fun n l => by rwa [dot_smul, le_inv_mul_iff₀' (𝓕.unit_pos n)])
    nef' ((2 - σ)⁻¹ * (ζ ⬝ V.cls P + V.cls X ⬝ ζ - ε)) (by
      change _ < _ ⬝ _
      rw [smul_dot, mul_lt_mul_iff_right₀ (inv_pos.2 s2), add_dot, smul_dot, dot_comm]
      linarith only [share, mul_le_mul_of_nonneg_left wider s1])
  rw [vol, deg p, ← mul_assoc, show (1 - σ / 2) * (2 - σ)⁻¹ = 2⁻¹ by field_simp, zero_add, one_smul] at this
  simp only [Pi.div_apply, sub_dot] at gap
  linarith only [this, gap, share, mul_le_mul_of_nonneg_left hi.le s1, mul_nonneg s1 e0.le,
    mul_nonneg s1 (div_nonneg (V.cls_dot_nonneg X P) (r0.trans lo).le)]

theorem le_of_chain : ζ ≤ H := fun X => le_of_forall_lt_imp_le_of_dense fun c lt => by
  simpa [dot_comm] using eventually_le_dot (l := (⊤ : Filter Unit)) (b := fun _ => H) (form ζ) (.of_forall fun _ => le_rfl)
    (fun Z z big c lt => .of_forall fun _ => lt.le.trans ((dot_comm ..).trans_le (dot_le_of_chain often nef one lim nef' degree chain z big))) (nef_cls X) c lt

end SteinbergRankThree.Descent.Ultra
