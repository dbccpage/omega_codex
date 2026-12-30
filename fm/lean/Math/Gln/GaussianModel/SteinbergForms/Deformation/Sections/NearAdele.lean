import Gln.GaussianModel.SteinbergForms.Deformation.Sections.Isogeny
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.LocalComparison

noncomputable section
namespace SteinbergForms.Deform
open Abelian Sections SteinbergRankThree.Half Filter Topology
open Fintype (card)
open scoped ComplexOrder Classical Matrix.Norms.Operator

variable [Datum] {α : Type} [Finite α] {c : Col} (S : Setup c) {L : Matrix Ix Ix ℂ} {κ : ℝ}

theorem Sections.quad_nonneg (p : L.PosDef) (s a) : 0 ≤ quad s L a := re_herm_nonneg p _

theorem Sections.exists_quad_le (p : L.PosDef) (s H) (B : Mats) :
    ∃ C > 0, ∀ U : Mats, ‖U - B‖ ≤ 1 → ∀ a, |quad s H (a * U) - quad s H (a * B)| ≤ C * ‖U - B‖ * quad s L a := by
  obtain ⟨h, h0, hl⟩ := exists_norm_herm_le H
  obtain ⟨l, l0, ll⟩ := exists_le_re_herm p
  obtain ⟨k, k0, kl⟩ : ∃ k > 0, ∀ a, ‖coords s a‖ ≤ k * ‖a‖ := (coords s).toLinearMap.toContinuousLinearMap.bound
  obtain ⟨j, j0, jl⟩ : ∃ k > 0, ∀ a, ‖(coords s).symm a‖ ≤ k * ‖a‖ := (coords s).symm.toLinearMap.toContinuousLinearMap.bound
  have b (a X Y : Mats) : |(herm H (coords s (a * X)) (coords s (a * Y))).re| ≤ h * (k * j) ^ 2 / l * ‖X‖ * ‖Y‖ * quad s L a := by
    have := jl (coords s a)
    rw [LinearEquiv.symm_apply_apply] at this
    grw [Complex.abs_re_le_norm, hl, kl, kl, norm_mul_le, norm_mul_le, this, this, quad, ← ll]
    exact le_of_eq (by field_simp)
  refine ⟨h * (k * j) ^ 2 / l * (2 * ‖B‖ + 1) + 1, by positivity, fun U o a => ?_⟩
  obtain ⟨E, rfl⟩ := add_left_surjective B U
  have q := quad_nonneg p s a
  rw [add_sub_cancel_left] at o ⊢
  have e := b a E E
  nth_grw 1 [o] at e
  have x := b a E B
  have y := b a B E
  rw [quad, quad.eq_1 s H]
  simp only [mul_add a, map_add, herm_add_left, herm_add_right, Complex.add_re, abs_le] at e x y ⊢
  constructor <;> linarith [mul_nonneg (norm_nonneg E) q]

def Setup.act : Addr →+* Alg D Scal := (MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct S.special.twist⁻¹)).comp agree.symm

theorem Setup.act_apply (u) : S.act u = S.special.twist⁻¹.1 * agree.symm u * S.special.twist := rfl

@[simp] theorem Setup.act_addr (δ) : S.act (addr δ) = S.rep δ := by rw [act_apply, ← S.special.agree_rep, agree.symm_apply_apply]; simp [mul_assoc]

@[fun_prop] theorem Setup.continuous_act : Continuous S.act := (continuous_const.mul continuous_agree_symm).mul continuous_const

theorem Setup.exists_norm_le : ∃ C > 0, ∀ N, ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ u ∈ Addr.small N ε, ‖realMat (S.act u)‖ ≤ C * ε := by
  obtain ⟨C, o, l⟩ := ((Addr.isCompact_small (B := D') (S := lams) (N := 1) (r := 2)).image (continuous_realMat.comp S.continuous_act)).isBounded.exists_pos_norm_le
  refine ⟨C, o, fun N ε ⟨p, q⟩ u m => ?_⟩
  have := l _ ⟨⌈ε⁻¹⌉₊ • u, fun i => by
    rw [map_nsmul, Pi.smul_apply, map_nsmul]
    refine ⟨?_, nsmul_mem (GaussianFoundations.Ideles.small_mono (one_dvd N) le_rfl (m i)).2 _⟩
    grw [map_nsmul, norm_nsmul_le, (m i).1, Nat.ceil_lt_add_one (by positivity), add_mul, inv_mul_le_one]; linarith, rfl⟩
  grw [Function.comp_apply, map_nsmul, map_nsmul, RCLike.norm_nsmul ℝ, nsmul_eq_mul, ← Nat.le_ceil] at this
  exact (inv_mul_le_iff₀' p).1 this

namespace Member
variable {x x' : Member c α} {u : Alg D Scal}

theorem Close.refl (x : Member c α) : Close x x 1 1 := ⟨carries_iff.2 fun _ m => by simpa using toTame_of_mem m, by simp, by simp⟩

theorem Close.eventually_imp (h : Close x x' u 1) :
    ∀ᶠ v in 𝓝 u, ∀ κ, (∀ a, quad {c} x.ray.pol (a * realMat v) ≤ κ * quad {c} x'.ray.pol a) → Close x x' v κ := by
  have k (a : D) := ((continuous_const_mul (Alg.of Scal a)).tendsto u).eventually (toPoint_nhds x.Λ _)
  obtain ⟨s, e⟩ := Submodule.IsLattice.fg (A := ℚ) (M := x'.Λ)
  filter_upwards [s.eventually_all.2 fun a _ => k a, eventually_all.2 fun a => k (x'.site a)] with v l m κ
  refine .mk (carries_iff.2 (e.ge.trans ((Submodule.span_le (p := ((toPoint x.Λ).comp ((AddMonoidHom.mulRight v).comp
    (Alg.of Scal).toAddMonoidHom)).ker.toIntSubmodule)).2 fun a n => ?_))) fun a => (m a).trans (h.site a)
  exact (l a n).trans (carries_iff.1 h.carries a (e.le (Submodule.subset_span n)))

theorem Close.eventually (h : Close x x' u 1) (o : 1 < κ) : ∀ᶠ v in 𝓝 u, Close x x' v κ := by
  obtain ⟨C, -, l⟩ := exists_quad_le x'.ray.posDef {c} x.ray.pol (realMat u)
  have t := tendsto_iff_norm_sub_tendsto_zero.1 (continuous_realMat.tendsto u)
  filter_upwards [h.eventually_imp, t.eventually_le_const one_pos, (t.const_mul C).eventually_le_const (u := κ - 1) (by simpa)] with v i a b
  exact i κ fun z => by linarith [le_of_abs_le (l _ a z), h.le z, mul_le_mul_of_nonneg_right b (quad_nonneg x'.ray.posDef {c} z)]

theorem takes [Nonempty α] {u : G} (vol : x'.vol = x.vol) (h : Close x x' (S.act u.1.1) 1) (h' : Close x' x (S.act u⁻¹.1.1) 1) :
    Series.Takes S.q S.Lifts (x.series S) (x'.series S) u := fun ε o => by
  obtain ⟨κ, lt, small, err⟩ := (((continuousAt_pow (1 : ℝ) (card Ix)).eventually_lt_const (u := (ℓ : ℝ)) (by simpa using (Fact.out : ℓ.Prime).one_lt)).and
    ((by fun_prop : ContinuousAt (fun κ => 2 * (κ ^ card Ix - 1) * x.vol) 1).eventually_lt_const (u := ε) (by simpa))).exists_gt
  have := comap_neBot_iff_frequently.2 (mem_closure_iff_frequently.1 (Γ.denseRange_toG u))
  have k : Continuous fun g : G => S.act g.1.1 := S.continuous_act.comp (Units.continuous_val.comp continuous_subtype_val)
  exact ((((k.tendsto u).eventually (h.eventually lt)).and (((k.comp continuous_inv).tendsto u).eventually (h'.eventually lt))).comap Γ.toG).frequently.mono
    fun γ a => (moves S vol).mono fun 𝕜 m => m γ κ ε lt.le small err (S.act_addr _ ▸ a.1) (S.act_addr _ ▸ a.2)

theorem rules [Nonempty α] (x : Member c α) : (x.series S).Rules S.q (S.φ.map S.toCl) S.Lifts := by
  obtain ⟨A, a0, al⟩ := S.exists_norm_le
  obtain ⟨B, b0, bl⟩ := exists_quad_le x.ray.posDef {c} x.ray.pol 1
  obtain ⟨K, k⟩ := (by fun_prop : DifferentiableAt ℝ (fun ε : ℝ => 2 * ((1 + 2 * (B * (A * ε))) ^ card Ix - 1) * x.vol) 0).isBigO_sub.bound
  have lim {f : ℝ → ℝ} {u} (h : Continuous f) (l : f 0 < u) := (h.tendsto 0).eventually_lt_const l
  obtain ⟨δ, d0, d⟩ := Metric.eventually_nhds_iff.1 (k.and <| (lim continuous_id one_pos).and <| (lim (f := (A * ·)) (u := 1) (by fun_prop) (by simp)).and <|
    (lim (f := fun ε => 2 * (B * (A * ε))) (u := 1) (by fun_prop) (by simp)).and <|
    lim (f := fun ε => (1 + 2 * (B * (A * ε))) ^ card Ix) (u := ℓ) (by fun_prop) (by simpa using (Fact.out : ℓ.Prime).one_lt))
  obtain ⟨C, c0, ck, cd⟩ := ((eventually_gt_atTop 0).and ((eventually_gt_atTop K).and (tendsto_inv_atTop_zero.eventually_lt_const d0))).exists
  have near := (S.continuous_act.tendsto' 1 1 (map_one _)).eventually (Close.refl x).eventually_imp
  obtain ⟨N, n0, n⟩ := Addr.hasBasis_small.eventually_iff.1 (((continuous_add_const (1 : Addr)).tendsto' 0 1 (zero_add _)).eventually
    (near.and ((Alg.continuous_adj.tendsto' (1 : Addr) 1 (by simpa using Alg.adj_mul (1 : Addr))).eventually near)))
  refine ⟨NeZero.pos _, x.level S, N, by omega, max C N, by positivity, (moves S (rfl (a := x.vol))).mono fun 𝕜 m ε ⟨o, l⟩ γ s => ?_⟩
  obtain ⟨k, e₁, e₂, e₃, e₄⟩ := @d ε (by grw [dist_zero_right, Real.norm_of_nonneg o.le, l, ← le_max_left]; exact cd)
  obtain ⟨u, v⟩ := n fun i => GaussianFoundations.Ideles.small_mono dvd_rfl (by grw [l, ← le_max_right]) (s i)
  rw [sub_add_cancel] at u v
  rw [show (addr γ.1.1).adj = addr γ⁻¹.1.1 from Units.eq_inv_of_mul_eq_one_right (u := (Γ.toG γ).1)
    ((Alg.adj_mul _).trans ((congrArg _ (mem_G.1 (Γ.toG γ).2)).trans (map_one _)))] at v
  have r := al N ε ⟨o, e₁.le⟩ _ s
  simp only [map_sub, map_one, S.act_addr] at u v r
  have q := quad_nonneg x.ray.posDef {c}
  have b (a : Mats) := abs_le.1 ((bl _ (r.trans e₂.le) a).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r b0.le) (q a)))
  simp only [mul_one] at b
  have p : 0 < B * (A * ε) := by positivity
  refine m γ _ _ (by linarith) e₄ (lt_of_le_of_lt (b := K * ε) (le_of_abs_le (by simpa [abs_of_pos o] using k)) (by gcongr; simp [ck]))
    (u _ fun a => by linarith [(b a).2, mul_nonneg p.le (q a)]) (v _ fun a => ?_)
  have := (b (a * realMat (S.rep γ⁻¹.1.1))).1
  rw [mul_assoc a, ← map_mul, ← map_mul, show γ⁻¹.1.1 * γ.1.1 = 1 by simp, map_one, map_one, mul_one] at this
  nlinarith [mul_nonneg (mul_nonneg p.le (sub_pos.2 e₃).le) (q (a * realMat (S.rep γ⁻¹.1.1)))]

end Member
end SteinbergForms.Deform
