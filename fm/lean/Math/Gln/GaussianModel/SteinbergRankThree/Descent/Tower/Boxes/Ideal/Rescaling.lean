import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Boxes.Ideal.Semistability
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Boxes.FineLineBundles

namespace SteinbergRankThree.Descent.Base.Flow
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hodge Hodge.Variety
variable {G : HaarGroup} {B : Base G} (Φ : B.Flow) {ν : B.SurfaceClass} {γ w ε t Λ : ℝ}

theorem eventually_narrower {P : Sys B.Ω × ℝ → Prop} (p : 0 < t) (h : ∀ᶠ p in B.V.pads (w * t), P p) :
    ∀ᶠ p in B.V.pads w, P (Φ.sys (Real.log t) p.1, p.2 / t ^ 2) := by
  have := Φ.pads_le (Real.log t) w
  rw [pads, Real.exp_log p, mul_comm] at this
  exact this h

include Φ in
theorem eventually_absorbs (p : 0 < w) (e : 0 < ε) : ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ p in B.V.pads w, ∀ᶠ q in B.V.pads θ, ∀ X : Sys B.Ω, X.Over B.V.const B.V.field →
    ∀ Λ ≥ 0, (q.1 * X).hull B.V.const (q.2 * Λ) / q.2 ≤ (p.1 * X).hull B.V.const (p.2 * Λ) / p.2 + ε * Λ := by
  obtain ⟨δ, d, h⟩ := Variety.stable B.V e
  filter_upwards [Ioc_mem_nhdsGT (mul_pos d p)] with θ ⟨z, le⟩
  obtain ⟨t, t0, h⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.const_mul_atTop p).eventually (h (θ / w) ⟨div_pos z p, (div_le_iff₀ p).2 le⟩))).exists
  filter_upwards [Φ.eventually_narrower t0 (h 1 (B.V.width_mono B.V.width_one (by dsimp; positivity))), B.V.pad_over p] with a h ⟨oa, a0⟩
  rw [← mul_assoc, div_mul_cancel₀ _ p.ne'] at h
  filter_upwards [Φ.eventually_narrower t0 h, B.V.pad_over z] with b h ⟨ob, b0⟩ X x Λ l
  rw [mul_one] at h
  have := h.hull_le (Λ := t ^ 2 * Λ) ⟨Φ.over_sys oa _, by positivity⟩ ⟨Φ.over_sys ob _, by positivity⟩ (Φ.over_sys x (Real.log t)).source (by positivity) e.le
  simp only [← Φ.sys_mul oa x, ← Φ.sys_mul ob x, Φ.hull_sys (oa.mul x), Φ.hull_sys (ob.mul x), ← mul_assoc, div_mul_cancel₀ _ (pow_pos t0 2).ne'] at this
  linear_combination (norm := (apply le_of_eq; field)) this / t ^ 2

variable {Φ} in
theorem Scales.eventually_quotientsGe (h : Φ.Scales ν) (g : 0 < γ) (n : Nef (ν - γ • B.H)) (p : 0 < w) (e : 0 < ε) :
    ∀ᶠ p in B.V.pads w, QuotientsGe ν (w * (ν ⬝ B.H)) ε p.1 := by
  have H := B.v.tower.nef_H
  have nef : Nef ν := sub_add_cancel ν _ ▸ n.add (H.smul g.le)
  have pos : 0 < ν ⬝ ν := by
    have a := n.dot_nonneg H
    have b := nef.dot_nonneg n
    simp only [sub_dot, dot_sub, smul_dot, dot_smul, B.v.tower.H_dot_H] at a b
    nlinarith
  have deg := nef.dot_nonneg H
  obtain ⟨t, t0, rfl⟩ : ∃ t > 0, t * γ = w := ⟨w / γ, div_pos p g, div_mul_cancel₀ _ g.ne'⟩
  obtain ⟨δ, d, lt⟩ := exists_pos_mul_lt (mul_pos t0 e) (t * γ * (ν ⬝ B.H) + t * γ + 1)
  have := B.near_neBot (n.smul t0.le)
  have lim := (B.tendsto_near (t • (ν - γ • B.H))).const_add ((t * γ) • B.H)
  rw [mul_smul, ← smul_add, add_sub_cancel, ← mul_smul] at lim
  obtain ⟨X, x, lo, hi⟩ := ((B.near_finite _).and (lim.eventually
    ((((continuous_id.hodgeDot (continuous_const (y := B.H))).tendsto _).eventually_const_le (u := t * (ν ⬝ B.H) - δ) (by simpa)).and
      (((continuous_sub_left ((t + δ) • ν)).tendsto' _ _ (by module)).eventually ((nef.smul d.le).timelike (by simp [d, pos])).eventually)))).exists
  obtain ⟨m, k, m0⟩ := ((B.v.tower.isSharp.frequently_quotientsGe (B.v.tower.toPolarised_eq ▸ B.v.isAdditive B.v.tower.small) B.v.tower.H_dot_H
    (fun _ => B.v.tower.tendsto_pads) H x p rfl d).and_eventually (eventually_gt_atTop 0)).exists
  replace m0 : (0 : ℝ) < m := Nat.cast_pos.2 m0
  filter_upwards [Φ.eventually_narrower m0 k, B.V.eventually_finite_pad p] with q k ⟨f, _⟩ Z M A K z eq c le
  have r := exc_nonneg M A
  obtain q0 | q0 := (exc_nonneg M (A ⊔ K)).eq_or_lt'
  · simp only [chern, Sys.rank_sys, q0, mul_zero, zero_smul, dot_zero]; positivity
  have a := eq ▸ z.mul f
  have b := a.quot c le q0
  have ⟨cM, fA, _⟩ := Sys.over_sys.1 a.over
  have ⟨fM, fK⟩ := And.intro (B.V.le cM) (B.V.le c)
  let σ := (Φ.fn (Real.log m)).emb
  have := @k _ (σ M) (σ A) (σ K) (Φ.finite_sys z (Real.log m)) (by rw [← Φ.sys_mul z.over f.over, ← eq]; exact (Sys.map_sys σ.toPPoint fM fA).symm)
    ((Φ.fn _).const c) (σ.mono fK fM le)
  have cls : B.V.cls (Maass.sys (σ M) (σ (A ⊔ K))) = _ := (congrArg _ (Sys.map_sys σ.toPPoint fM (Class.sup _ fA fK)).symm).trans (Φ.cls_sys b)
  have up := sub_nonneg.1 hi.nonneg (Maass.sys (σ M) (σ (A ⊔ K)))
  have scale (a) : ν ⬝ Φ.cl (Real.log m) a = m * (ν ⬝ a) :=
    mul_left_cancel₀ (Real.exp_pos (Real.log m)).ne' (by rw [← smul_dot, ← h, Φ.dot_cl, Real.exp_log m0]; ring)
  rw [← σ.map_sup fA fK, chern, Sys.rank_sys, σ.exc_apply_apply fM fA, σ.exc_apply_apply fM (Class.sup _ fA fK), dot_smul] at this
  dsimp only [id] at lo
  grw [up, ← lo, smul_dot, cls, scale] at this
  rw [chern, Sys.rank_sys, dot_smul]
  have l := excess_mono₃ (le_refl M) (le_sup_left (a := A) (b := K))
  refine le_of_mul_le_mul_left ?_ (show 0 < m * (t + δ) by positivity)
  linear_combination this + m * δ * (t * γ * (ν ⬝ B.H) + t * γ) * l + m * exc M A * lt.le + m * δ * ε * r

end SteinbergRankThree.Descent.Base.Flow
