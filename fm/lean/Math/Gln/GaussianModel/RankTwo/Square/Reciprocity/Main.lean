import Gln.GaussianModel.RankTwo.Square.Reciprocity.Basic
import Gln.GaussianModel.RankTwo.Square.Reciprocity.FrobeniusCongruence

namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Topology Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {Θ : Integers.Theta L} {Q : Square Θ} {F : Q.Factor}
  {χ ψ : Posn → ℝ} {δ ε ℓ θ h : ℝ} {ξ : Posn} {N : ℕ} {U V : L.Sub ι} {A B : Posn → L.Sub ι}

namespace Factor

theorem jetsOver_tr (p : Profile χ) (q : 0 ≤ h) (t) (u : Θ.field U) (v : Θ.field V) :
    F.jetsOver (shift t χ) (strip (ξ + t) ℓ h) (Θ.tr t U) (Θ.tr t V) = F.jetsOver χ (strip ξ ℓ h) U V := by
  have k := F.K_mem (χ + strip ξ ℓ h)
  rw [jetsOver, ← shift_strip, ← shift_add, ← F.tr_K (by profile), ← (Θ.tr t).map_pow k, ← (Θ.tr t).map_sup v (by in_class),
    (Θ.tr t).exc_apply_apply u (by in_class), mass_shift, jetsOver]

protected theorem Scales.shift (s : F.Scales ε χ ℓ θ h N) (t) : F.Scales ε (shift t χ) ℓ θ h N :=
  { s with profile := s.profile.shift t, wide := by simpa using s.wide }

theorem Reads.scale (r : F.Reads δ χ ξ ℓ θ h U A) (u : Θ.field U) (m : ∀ t, Θ.field (A t)) (a) :
    F.Reads δ (shift a χ) (ξ + a) ℓ θ h (Θ.tr a U) (scale Θ a 0 A) := by
  obtain ⟨ε, N, s, l⟩ := r.scales
  refine ⟨⟨fun _ => Θ.on_tr _ (m _) (r.off _), ?_, ?_⟩, ⟨ε, N, s.shift a, l⟩, ?_⟩
  · rw [← F.tr_K s.profile, ← (Θ.tr a).map_pow (F.K_mem _)]; exact (Θ.tr a).mono u (Class.pow _ (F.K_mem _)) r.le
  · filter_upwards [(Posn.tendsto_add_cocompact (-a)).eventually r.near] with t k
    rwa [← jetsOver_tr s.profile s.pos.le a u (m _), neg_add_cancel_right, ← sub_eq_add_neg, ← add_zero t, ← Square.scale, add_zero] at k
  · filter_upwards [(Posn.tendsto_add_cocompact (-a)).eventually r.fills] with t k
    rw [← jetsOver_tr s.profile s.thick.le a u (Class.bot _)] at k
    simpa [Square.scale, m, sub_eq_add_neg] using k

end Factor
variable [Q.Crossings]

theorem IsFn₂.taylor_scale (f : Q.IsFn₂ A) (g : Q.IsFn₂ B) (a b ξ : Posn) (p : 0 < θ) :
    Q.taylor (exp a.1 * θ) ξ (scale Θ a b A) (scale Θ a b B) = Q.taylor θ (ξ + b - a) A B := by
  refine eq_of_forall_dist_le fun ε e => ?_
  obtain ⟨F, χ, ℓ, h, U, V, u, v, r, r'⟩ := f.exists_reads_at g.toIsFn le_rfl (δ := ε / 8) (by positivity) (div_pos p (exp_pos (ξ + b - a).1)) (ξ + b - a)
  obtain ⟨_, _, s, -⟩ := r.scales
  have h₁ := r.taylor r' f.toIsFn g.toIsFn
  have h₂ := (r.scale u f.mem a).taylor (r'.scale v g.mem a) (f.scale a 0).toIsFn (g.scale a 0).toIsFn
  rw [Factor.jetsOver_tr s.profile s.thick.le a u v, Prod.fst_add, exp_add _ a.1, ← mul_assoc, sub_add_cancel, ← taylor_add_const] at h₂
  rw [div_mul_cancel₀ _ (exp_ne_zero _)] at h₁ h₂
  unfold Square.scale at h₂ ⊢; simp only [add_zero, mul_comm θ] at h₂
  linarith [(dist_triangle_right _ _ _).trans (add_le_add h₂ h₁)]

variable [Q.Taylor]

theorem Factor.tendsto_layerLoss_tr (p : Profile χ) (q : Profile ψ) (u : Θ.field U) :
    Tendsto (fun y => F.layerLoss y.2 y.1 (shift y.2.1.frob χ) (shift y.2.1.frob ψ) N (Θ.tr y.2.1.frob U)) Q.shallow (𝓝 0) := by
  have k := F.K_mem
  have := (tendsto_finsetSum (.range N) fun j _ => Q.tendsto_loss_tr (X := U ⊓ (F.K (χ + (j / N : ℝ) • ψ)).pow ι)
    (Y := (F.K (χ + ((j + 1) / N : ℝ) • ψ)).pow ι) (by in_class) (by in_class)).const_mul (F.width / mass ψ)
  simp (disch := in_class) only [PHom.map_inf, PHom.map_pow] at this
  simp (disch := profile) only [F.tr_K, shift_add, shift_smul] at this
  simpa [layerLoss] using this

theorem IsFn₂.tendsto_first (f : Q.IsFn₂ A) (g : Q.IsFn₂ B) (p : 0 < θ) (ξ) :
    Tendsto (fun x => Q.reductionRankModulo x θ (Θ.tr x.1.frob (A (ξ - x.1.frob))) (Θ.tr x.1.frob (B (ξ - x.1.frob)))) Q.large (𝓝 (Q.taylor θ ξ A B)) := by
  refine (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun δ e => ?_).mono_left Q.large_le_field
  obtain ⟨F, χ, ℓ, h, U, V, u, v, r, r'⟩ := f.exists_reads_at g.toIsFn le_rfl (δ := δ / 9) (by positivity) (div_pos p (exp_pos ξ.1)) ξ
  obtain ⟨ε, N, s, l⟩ := r.scales
  have near := r.taylor r' f.toIsFn g.toIsFn
  have k : Θ.field ((F.K (χ + strip ξ ℓ (θ / exp ξ.1))).pow ι) := Class.pow _ (F.K_mem _)
  have q : Profile (strip ξ ℓ (θ / exp ξ.1)) := by profile
  have small {X Y Z : L.Sub ι} (x : Θ.field X) (y : Θ.field Y) (z : Θ.field Z) := eventually_curry_iff.1 <|
    (((Q.tendsto_loss_tr x y).const_mul (F.width / (ℓ * h))).add (F.tendsto_layerLoss_tr (N := N) s.profile q z)).eventually_le_const
      (show _ < δ / 9 by simpa)
  obtain ⟨τ, d, l₁, l₂⟩ := (((eventually_le_nhds (half_pos (mul_pos s.pos (exp_pos ξ.1)))).filter_mono nhdsWithin_le_nhds).and <|
    (small u v (Class.sup _ u v)).and (small v k (Class.inf _ u (Class.sup _ v k)))).exists
  have leg : Tendsto (fun x : PrimePlace L => ξ - x.1.frob) (Q.hugeFor Θ.field) (cocompact Posn) :=
    (Posn.tendsto_atBot.2 ((tendsto_atBot_add_const_left _ ξ.1 (tendsto_neg_atTop_atBot.comp Q.tendsto_log_large)).mono_left Q.hugeFor_le_large)).mono_right
      Posn.atBot_le_cocompact
  filter_upwards [l₁, l₂, Q.eventually_unit, leg.eventually r.near, leg.eventually r'.near, leg.eventually r.fills, leg.eventually r'.fills]
    with x l₁ l₂ pos n₁ n₂ f₁ f₂
  have m : min (ξ + x.1.frob).1 ξ.1 = ξ.1 := by simp [(log_prime_pos _).le]
  have d : 2 * τ ≤ h * exp (min (ξ + x.1.frob).1 ξ.1) := by rw [m]; linarith
  have t : ξ = ξ + x.1.frob + (-1 : ℤ) • x.1.frob := by simp
  have a := Θ.on_tr x.1.frob (f.mem _) (r.off (ξ - x.1.frob))
  have b := Θ.on_tr x.1.frob (g.mem _) (r'.off (ξ - x.1.frob))
  have h₁ := (s.shift x.1.frob).jets_le pos t (by simp) d (r.scale u f.mem _).le (r'.scale v g.mem _).le a b
  have h₂ := (s.shift x.1.frob).le_jets pos t (by simp) d (r.scale u f.mem _).le (r'.scale v g.mem _).le a b
  rw [← Factor.jetsOver_tr s.profile s.pos.le x.1.frob ‹_› (IsFn₂.mem ‹_› _), sub_add_cancel] at n₁ n₂
  rw [← Factor.jetsOver_tr s.profile s.thick.le x.1.frob ‹_› (by in_class)] at f₁ f₂ near
  rw [(Θ.tr _).map_inf u (Class.sup _ v k), (Θ.tr _).map_sup v k, (Θ.tr _).map_pow (F.K_mem _), F.tr_K (s.profile.add q), shift_add] at l₂
  rw [(Θ.tr _).rk_eq (IsFn₂.mem ‹_› _)] at h₁ h₂
  simp only [m, PHom.map_bot, (Θ.tr _).map_sup u v, shift_strip, div_mul_cancel₀ _ (exp_ne_zero _), Metric.mem_closedBall, dist_eq, abs_le] at *
  have := s.ε_pos
  have : 0 ≤ Nat.card ι * ε := by positivity
  constructor <;> linarith [near.1, near.2]

instance reciprocity : Q.Reciprocity where
  isFn_scale a b f := f.scale a b
  isFn_mirror := .mirror
  taylor_scale a b ξ _ f g := f.taylor_scale g a b ξ
  taylor_mirror {ι _ A B} ξ θ f g p := by
    have := (f.scale ξ 0).tendsto_first (g.scale ξ 0) (mul_pos (exp_pos ξ.1) p) 0
    rw [f.taylor_scale g _ _ _ p] at this
    refine Tendsto.limUnder_eq (.mono_left ?_ Q.hugeFor_le_large)
    simpa [scale, mirror, Θ.tr_tr, f.mem, g.mem, sub_eq_add_neg] using this

end RankTwoForms.Square
