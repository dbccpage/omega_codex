import Gln.GaussianModel.QuaternionForms.Disc.Kernel.ThinJetValues
import Gln.GaussianModel.QuaternionForms.Disc.Kernel.ConstantReduction

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology DiscKernel
open PowerSeries (X C coeff)
open scoped ENNReal PowerSeries Pointwise

variable {F D : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {S : Scaling F D} (Δ : PreDisc S) {σ : D}
  {β : Profile D} {ε : ℝ}

theorem DiscKernel.near_const (h : ConstReduction (Δ.K β)) (m : β.mass ∈ Ioc 0 1) (o : 0 < ε) {a : 𝒪 F}
    (k : SRk ((atX Δ a - atY Δ σ a) • ⊤) (Δ.K β) ≤ .ofReal ε * .ofReal β.mass) : ∃ c, ‖red (a - 𝒪.ofConst F c)‖ ≤ 4 * ε := by
  obtain ⟨p, b, l, B⟩ : ∃ (p : Fin 1 → Const F) (b : _), Lies (range (Δ.frames 0)) (p, b) ∧ ConstBasis (Δ.K β) p b := by
    obtain ⟨f, n, p, b, e, r, d⟩ := (Δ.isKernel β).colattice.exists_division
    obtain rfl : n = 1 := by simpa [r, Δ.rk_K, Nat.ceil_eq_iff] using m
    obtain ⟨g, x, l⟩ := Δ.exists_lies_frames_zero (p, b)
    exact ⟨_, _, l, by simpa [e, (Δ.isKernel β).lies.fixed x, Pi.smul_def, ConstBasis] using d.1.smul (by simp) g⟩
  have r : β.mass = ‖p 0‖ := by simpa [Δ.rk_K] using congrArg ENNReal.toReal (rk_eq_sum B)
  obtain ⟨g, e⟩ := exists_fresh_eq (outer Δ) 0 a
  have f : (p, b) ⫫ S.int σ (g • a) := (l.of_frame (NHom.apart _ (Δ.apart_frames (e ▸ outer_apart Δ a) 0))).symm
  rw [prod_apart] at f
  obtain ⟨c, hc⟩ := exists_const_rem h B (Δ.act (g • a) * b 0) 0 (mul_pos o m.1) _ rfl
  have k := (rank_rem_le B (RIdeal.mul_mem_smul _ (I := ⊤) (b := (𝒪.ofConst F).series (b 0)) trivial) 0).trans k
  rw [← ENNReal.ofReal_mul o.le, ENNReal.ofReal_le_ofReal_iff (mul_pos o m.1).le, atX_apply, atY_apply, e, sub_mul, Δ.actOver_apply, ← map_mul,
    (Series.C_apart₁ ((𝒪.ofConst F).series.apart (f.2.apply 0)).symm).comm.eq, map_sub, Pi.sub_apply, B.rem_mul, B.rem_basis 0 0, ite_eq_left rfl] at k
  obtain ⟨d, h⟩ := exists_near_const (red.comp (𝒪.ofConst F)) (c := c) (ε := 2 * ε) (r ▸ m.1) (red.apart (f.1.apply 0).symm).symm (by
    have k := (rank_red _).trans_le ((rks_le_rank ..).trans k)
    rw [map_sub, norm_sub_rev, map_mul red] at k
    rw [map_sub] at hc
    exact (norm_sub_le_norm_sub_add_norm_sub ..).trans ((add_le_add k hc.le).trans_eq (by rw [r]; ring)))
  refine ⟨g⁻¹ • d, le_of_eq_of_le ?_ (h.trans_eq (by ring))⟩
  rw [NHom.comp_apply, ← map_sub, show S.int σ (g • a) - 𝒪.ofConst F d = g • S.int σ (a - 𝒪.ofConst F (g⁻¹ • d)) by simp [smul_sub], rank_red, rank_red,
    𝒪.coe_smul, rks_smul, S.coe_int, S.rks_apply, zero_div]

theorem PreDisc.constResidue (g : Δ.Generated) (h : ∃ᶠ β in Profile.thin σ, ConstReduction (Δ.K β)) : ConstResidue F := by
  intro a
  suffices red a ∈ consts (Res F) from let ⟨c, e⟩ := Res.mem_consts.1 this; ⟨c, c.mem, red_eq_red.1 e.symm⟩
  obtain ⟨L, d, t⟩ := thin_layers Δ σ
  refine CField.isClosed_const.closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_)
  obtain ⟨b, m, o⟩ := g L d a 0 (ε / 4) (by positivity)
  obtain ⟨b, m, n⟩ := exists_int_near a m
  obtain ⟨β, c, k, l⟩ := (h.and_eventually ((t b m (ε / 8) (by positivity)).and (Profile.tendsto_mass_thin σ (Ioc_mem_nhdsGT one_pos)))).exists
  obtain ⟨c, k⟩ := near_const Δ (σ := σ) (ε := ε / 8) (a := b) c l (by positivity) (by simpa using k 0)
  refine ⟨_, Res.mem_consts.2 ⟨c, rfl⟩, (dist_triangle _ (red b) _).trans_lt ?_⟩
  rw [map_sub, ← dist_eq_norm] at n k
  linarith

end QuaternionForms
