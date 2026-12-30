import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.GenericFibre
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.ToricVolumes
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.StructureModule
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Volume.Main

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Grand.Lower Filter Topology Powers FarHeightComposite 𝔸
open GaussianFoundations.Laurent (Op OpHom)
open Grand.Variety (late)
open Grand.Volume (Exact vol ofMap)
open Grand.Toric (points)
open scoped Pointwise Grand.Volume
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {g : GL (Fin n) 𝔸} {P Q : Val (Exponent n) → ℝ} {δ : ℝ}
open Blur.Volume (genericVol remote)

theorem genericVol_smul (p : IsPolytope P) (t : ℚ) : genericVol 𝓖 ((t : ℝ) • P) = t ^ (2 * frank n - 2) * genericVol 𝓖 P := by
  simp only [genericVol, Chow.of_ratCast_smul p.toric, smul_pow, mul_smul_comm, map_smul, smul_eq_mul, mul_div_assoc]

namespace Ground
variable {𝓔 : Ground L n} {R : Unit → 𝓖.factor.Ruler} (𝓢 : (𝓔.fibre 𝓖).smallness.Stable late ((𝓔.fibre 𝓖).ruler R)) (e : 𝓢.D = (2 * frank n - 2 : ℕ))

theorem volume_le_generic (p : IsPolytope P) (q : IsPolytope Q) (p0 : 0 ≤ P) (q0 : 0 ≤ Q) (big : 0 < genericVol 𝓖 P) :
    volume 𝓢 e Q ≤ volume 𝓢 e P * (genericVol 𝓖 (P + Q) / genericVol 𝓖 P) := by
  refine ge_of_tendsto (((Blur.Volume.tendsto_genericVol 𝓖 (p.add q)).div (Blur.Volume.tendsto_genericVol 𝓖 p) big.ne').const_mul _) ?_
  filter_upwards [eventually_gt_atTop 0, (Blur.Volume.tendsto_genericVol 𝓖 p).eventually_const_lt big] with t z l
  rw [div_pos_iff_of_pos_right (by positivity), ← Nat.cast_smul_eq_nsmul ℝ] at l
  have := volume_le 𝓢 e (p.add ((isPolytope_cube _).natCast_smul t)) q (add_nonneg p0 (smul_nonneg t.cast_nonneg (cube_nonneg _))) q0 l
  rw [volume_legs 𝓢 e (fun _ _ => by simp [Graph.JointVariety.two, map_ofNat]) p, add_right_comm, div_mul_eq_mul_div, mul_div_assoc, Nat.cast_smul_eq_nsmul] at this
  rwa [Pi.div_apply, div_div_div_cancel_right₀ (by positivity)]

theorem volume_mono [NeZero (2 * frank n - 2)] (p : IsPolytope P) (q : IsPolytope Q) (p0 : 0 ≤ P) (q0 : 0 ≤ Q) (le : ∀ᶠ c in remote n, P (-c.1.val) ≤ Q (-c.1.val)) : volume 𝓢 e P ≤ volume 𝓢 e Q := by
  obtain ⟨B, b, b0, big⟩ := Blur.Volume.exists_genericVol_pos 𝓖
  have lim := (Variety.tendsto_vol_add ((𝓔.fibre 𝓖).numbers 𝓢 e) (isPolytope_lift (j := ()) q) (isPolytope_lift (j := ()) b)).mul
    (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add_const 1).pow (2 * frank n - 2))
  rw [zero_add, one_pow, mul_one] at lim
  refine ge_of_tendsto' lim fun m => ?_
  rw [show 1 / ((m : ℝ) + 1) = (((m : ℚ) + 1)⁻¹ : ℚ) by simp]
  have z : 0 < ((m : ℚ) + 1)⁻¹ := by positivity
  generalize ((m : ℚ) + 1)⁻¹ = t at z
  change _ ≤ volume 𝓢 e (Q + t • B) * _
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  have t0 : (0 : ℝ) < t := Rat.cast_pos.2 z
  have w := q.add (b.ratCast_smul z.le)
  have qw := le_add_of_nonneg_right (a := Q) (smul_nonneg t0.le b0)
  have pos := (show 0 < genericVol 𝓖 ((t : ℝ) • B) by rw [genericVol_smul b]; positivity).trans_le
    (Blur.Volume.genericVol_mono 𝓖 (b.ratCast_smul z.le) w (.of_forall fun _ => le_add_of_nonneg_left (q0 _)))
  generalize Q + (t : ℝ) • B = W at w qw pos
  have tw := w.ratCast_smul z.le
  have scale : volume 𝓢 e ((t : ℝ) • W) = t ^ (2 * frank n - 2) * volume 𝓢 e W := Vol.vol_smul _ (isPolytope_lift (𝓕 := fun _ : Unit => 𝓖.factor) (j := ()) w) t
  have nonneg : 0 ≤ volume 𝓢 e W := le_trans (by simp [Grand.Volume.vol, show 2 * frank n - 2 ≠ 0 from NeZero.ne _]) (Lower.vol_mono _ .zero (isPolytope_lift w) fun _ => q0.trans qw _)
  have := volume_le_generic 𝓢 e tw p (smul_nonneg t0.le (q0.trans qw)) p0 (by rw [genericVol_smul w]; positivity)
  have up := Blur.Volume.genericVol_mono 𝓖 (tw.add p) (w.ratCast_smul (by positivity : 0 ≤ t + 1)) (le.mono fun c l => by
    simpa [add_mul] using l.trans (qw _))
  rw [scale, genericVol_smul w] at this
  grw [this, up, genericVol_smul w]; push_cast; exact le_of_eq (by field_simp)
end Ground

theorem Tower.IsToric.mem {K F E σ : Type} [Laurent.OpField K] [Laurent.OpField F] [Variety.Consts K F] [AddCommGroup E] [Module ℚ E] [Fintype σ] {D d : ℕ} [NeZero d] {Y : Numbers E D}
    {X : Tower K F late σ d} {H : Polar σ d Y} {x} (h : X.IsToric H x) {a c} (p : Pos a) (origin : ∀ k, ∀ φ ∈ points (H.body k a), c * x φ ∈ X.scalars a) {ψ : E}
    (le : ∀ t, Pos t → ∀ᶠ k in atTop, vol Y ((Toric.lin ψ ⊔ H.body k a) + H.body k t) ≤ vol Y (H.body k (a + t))) : Laurent.UltraPower.mk late (fun _ => c * x ψ) ∈ X.𝒜 (real a) := by
  classical
  have C : IsScalar c := by simpa using X.scalar (origin 0 0 fun G => (map_zero G).trans_le (H.body_nonneg p.le 0 G))
  refine X.mem_of_rat fun t q => X.mk_im_le fun ε z => .of_forall fun _ => ?_
  simp only [approx_add, approx_rat]
  have lim := H.tendsto (p.add q)
  have v0 := mul_pos H.v_pos ((p.add q).monomial d)
  generalize H.v * monomial d (a + t) = v at lim v0
  obtain ⟨η, e, lv, small⟩ : ∃ η > 0, η < v ∧ v + η + η - (v - η) * (1 - η) < ε :=
    ((eventually_lt_nhds v0).and ((Continuous.tendsto (by fun_prop) _).eventually_lt_const (by simpa))).exists_gt
  obtain ⟨k, big⟩ := (lim.eventually_const_lt (sub_lt_self v e)).exists
  obtain ⟨S, sub, f, cover⟩ := H.exists_cover p q k
  lift S to Finset E using f
  have poly (k) : IsPolytope (Toric.lin ψ ⊔ H.body k a) := .sup (isPolytope_iff.2 ⟨{ψ}, by simp, by simp⟩) (H.isPolytope p.le k)
  have u0 := sub_pos.2 lv
  obtain ⟨b, ub, near⟩ := ((eventually_ge_atTop (v - η)).and ((((tendsto_inv_atTop_zero.const_add 1).mul_const (v + η + η)).sub_const ((v - η) * (1 - η))).eventually_lt_const
    (u := ε) (by simpa using small))).exists
  have b0 := u0.trans_le ub
  filter_upwards [h.lower (H.isPolytope (p.add q).le k) cover q u0 big (sub_lt_self 1 e), S.eventually_all.2 fun φ m => X.smul q (origin k φ (sub m)),
    h.upper (S := S ∪ {ψ}) (w := v + η) (poly k) (by rw [Finset.coe_union]; exact Set.union_subset (fun φ m G => le_sup_of_le_right (sub m G)) fun φ m G => le_sup_of_le_left (congrArg G (Finset.mem_singleton.1 m)).le)
      q (by
      filter_upwards [eventually_ge_atTop k, le t q, lim.eventually_le_const (lt_add_of_pos_right v e)] with j l x y
      exact (Lower.vol_mono Y ((poly k).add (H.isPolytope q.le j)) ((poly j).add (H.isPolytope q.le j)) (add_le_add (sup_le_sup_left (H.body_mono p.le l) _) le_rfl)).trans (x.trans y))
      b b0 η e] with i low inc up
  have := Variety.excess_add_le (K := K) (Nat.cast_pos.2 (X.κ_pos i)) b0 (x '' {ψ} * X.pad t i) (x '' S * X.pad t i)
  rw [Finset.coe_union, Finset.coe_singleton, Set.image_union, Set.union_mul] at up
  replace up := mul_le_mul_of_nonneg_left up (by positivity : 0 ≤ 1 + b⁻¹)
  rw [← mul_assoc, add_mul, one_mul, inv_mul_cancel₀ b0.ne'] at up
  replace low := (mul_le_mul_of_nonneg_left low u0.le).trans (Variety.mul_excess_le u0 ub _)
  refine le_trans ?_ (show Variety.excess K (X.κ i) (x '' {ψ} * X.pad t i) (x '' S * X.pad t i) ≤ ε by linarith)
  rw [← C.excess_eq (x '' {ψ} * _), ← Variety.excess_image_oddEmbedding (((Set.toFinite (x '' {ψ})).mul (X.finite t i)).image (c * ·)) (((Set.toFinite (x '' S)).mul (X.finite t i)).image (c * ·))]
  refine Variety.excess_mono le_rfl (Variety.tens_subset.2 ?_) (Set.image_mono ?_)
  · rintro _ rfl s m
    exact ⟨_, ⟨_, ⟨_, ⟨ψ, rfl, rfl⟩, s, m, rfl⟩, rfl⟩, by dsimp only; rw [← mul_assoc, map_mul, (C.mul (h.scalar ψ)).odd_eq_self, (C.mul (h.scalar ψ)).ev_eq]⟩
  · rintro _ ⟨_, ⟨_, ⟨φ, j, rfl⟩, s, m, rfl⟩, rfl⟩; exact inc φ j ⟨s, m, mul_assoc ..⟩

end FormsAsCovers.Blur.True
