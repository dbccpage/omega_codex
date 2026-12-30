import Gln.GaussianModel.QuaternionForms.Cover.FixedField
import Gln.GaussianModel.QuaternionForms.Disc.ChangeOfGroup.Defs

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology

variable {F L N D D' : Type} [VField F] [VField L] [VField N] {φ : F →ᵥ L}
  [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D']
  {S : Scaling F D} {S' : Scaling L D'} {π : ScaledHom D' D}

theorem ValuedFieldHom.Spans.mem {j : F →ᵥ L} (h : j.Spans) (k : L →ᵥ N) {K : ConstSubfield N} (c : ∀ a ∈ consts L, k a ∈ K) (m : ∀ a, k (j a) ∈ K)
    (cl : ∀ (b : ℕ → N) x, (∀ n, b n ∈ K) → TendstoM b atTop x → x ∈ K) (x : L) : k x ∈ K :=
  let ⟨_, l⟩ := h.dense.exists_tendstoM x
  cl _ _ (fun _ => ConstSubfield.mem_preimage.1 (ConstSubfield.adjoin_le (K := K.preimage k.toOpHom c) |>.2 (range_subset_iff.2 (by simpa using m)) (ConstSubfield.incl_mem ..))) (l.map k)

theorem Covering.mem_of_int (j : F →ᵥ N) {K : ConstSubfield N} (h : ∀ a : 𝒪 F, j a ∈ K) (a : F) : j a ∈ K := by
  refine (K.isClosed.preimage j.toOpHom.continuous).closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_)
  obtain ⟨b, s, l, d⟩ := exists_bounded a p
  obtain ⟨u, w⟩ := exists_within F (lt_add_one |s|)
  refine ⟨b, ?_, by rwa [dist_eq_norm]⟩
  have k a (l : 0 ≤ v a) : j a ∈ K := h (.mk a l)
  simpa [Ring.inverse_mul_cancel_left _ _ (w.unit.map j)] using
    mul_mem (K.inverse_mem (k u (le_v_of_le (r := 0) w.le (abs_nonneg s)))) (k (u * b) (le_v_mul_of_le (r := 0) w.le l (by grind)))

namespace Scaling

theorem Covers.isQuot (c : S'.Covers S φ π) : S'.hat.IsQuot S.hat c.hatMap.int π :=
  ⟨⟨by simp, by simp, fun a => Hat.map_mem_consts _ _ _ a.mem, c.surjective, fun _ _ => 𝒪.ext (c.hat_map ..)⟩, fun {a} h =>
    let ⟨b, e⟩ := c.hat_fixed fun g z => congrArg 𝒪.val (h g z); ⟨.mk b (by rw [← c.hatMap.v_map, e]; simp), 𝒪.ext e⟩⟩

theorem Covers.nearQuot (c : S'.Covers S φ π) : S'.hat.NearQuot S ((Hat.of L).comp φ).int π :=
  ⟨⟨by simp, by simp, fun a => Hat.of_mem_consts.2 (c.map_const a.mem), c.surjective, fun _ _ => 𝒪.ext (by simp [c.apply_map])⟩, fun K a m cl h =>
    let ⟨b, e⟩ := c.hat_fixed fun g z => congrArg 𝒪.val (h g z)
    e ▸ (Hat.spans F).mem c.hatMap (fun _ m => K.const_mem (Hat.map_mem_consts _ _ _ m)) (by simpa using Covering.mem_of_int _ m) cl b⟩

theorem exists_nearQuot {S'' : Scaling N D'} {j : L →ₒ N} {t : ℝ} (p : Scales t j) (d : ∀ (x : N) s, ∀ ε > 0, ∃ a, rks s (x - j a) < ε)
    (c : ∀ x ∈ consts N, ∃ a ∈ consts L, j a = x) (e : ∀ σ a, S'' σ (j a) = j (S' σ a)) :
    ∃ (k : N →ₒ Hat L) (q : Scales t⁻¹ k), (∀ a, k (j a) = Hat.of L a) ∧ S'.hat.NearQuot S'' q.int (.id D') := by
  have h : p.fromRescale.Dense := ValuedFieldHom.dense_of_rks (by simpa [Rescale.surjective_of.exists] using d)
  obtain ⟨k, q, r⟩ := h.exists_scales ((Hat.of L).scales.comp (Rescale.scales_out L p.pos))
  replace r a : k (j a) = Hat.of L a := by simpa using r (Rescale.of t a)
  rw [one_mul] at q
  refine ⟨k, q, r, ⟨by simpa using p.pos, by simp, fun a => ?_, surjective_id, fun σ a => 𝒪.ext ?_⟩, fun K a m cl _ =>
    (Hat.spans L).mem (.id _) (fun _ => K.const_mem) (Covering.mem_of_int (Hat.of L) fun b => by simpa [r] using m (p.int b)) cl a⟩
  · obtain ⟨b, m, z⟩ := c _ a.mem
    simpa [← z, r] using m
  exact DFunLike.congr_fun (h.ext ((Covering.scales S'.hat σ).comp q) (q.comp (Covering.scales S'' σ)) (Rescale.surjective_of.forall.2 (by simp [e, r]))) a.val

end QuaternionForms.Scaling
