import Gln.GaussianModel.Foundations.Moduli.Regular.ThinDivisor
import Gln.GaussianModel.Foundations.Moduli.Regular.Sheaves

noncomputable section
namespace GaussianFoundations.Moduli.Regular
open Lin.Sub Sheaf Places Filter Topology Set MeasureTheory Rules GaussianFoundations.Flow GaussianFoundations.Cross

variable {L Ω : Lin} [World L] [Sheaves L] [Places L] [Tensor Ω] {c : SmoothCurve L} {G : Rules.Factor c.square} {x : c.Valued Ω}
  {s : L.Sheaf Unit → L.Sub Unit} {φ : line → ℝ} {B N : L.Sub Unit} {Y : L.Sheaf Unit} {w : ℝ}

theorem le_of_tame (G : Rules.Factor c.square) (f g : L.Sub Unit → ℝ → ℝ) (p : IsProfile φ)
    (h : ∀ φ, c.square.Fin φ → f (G.K φ) (mass φ) ≤ g (G.K φ) (mass φ)) (hf : Continuous fun p : _ × ℝ => f p.1 p.2 := by fun_prop)
    (hg : Continuous fun p : _ × ℝ => g p.1 p.2 := by fun_prop) : f (G.K φ) (mass φ) ≤ g (G.K φ) (mass φ) := by
  refine (isClosed_le hf hg).closure_subset (a := (G.K φ, mass φ)) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨ψ, ⟨t, _⟩, l⟩ := c.exists_tame_near p (lt_min (mul_pos G.width_pos hε) hε)
  rw [lt_min_iff] at l
  have q := Square.Fin.profile t
  exact ⟨(G.K ψ, mass ψ), h ψ t, max_lt (lt_of_mul_lt_mul_left ((G.dist_K_le p q).trans_lt l.1) G.width_pos.le)
    ((abs_integral_sub_le p.2 q.2).trans_lt l.2)⟩

theorem le_mul_excess_kernel (f : c.square.Fin φ) (m : c.square.Const N) {r : ℝ} (h : ∀ J, ∀ ε > 0, ∀ᶠ F in wide c.square,
    c.square.degree J * r - ε ≤ F.width * (G.width * exc (G.Γ (F.K (line.adj φ)) ⊓ G.T w) (N ⊔ F.van J))) (v) :
    r ≤ G.width * exc (val v (G.K φ ⊓ G.T w)) (val v N) := by
  have b := G.bundle_kernel_of_finite f
  have reg : c.square.Reg (G.K φ ⊓ G.T w) := by member
  refine (div_le_iff₀' G.width_pos).1 (le_excess_val c.toCurve reg (by member) m (fun J j => ?_) v)
  rw [div_mul_eq_mul_div, div_le_iff₀' G.width_pos, mul_comm r]
  refine le_of_forall_sub_le fun ε hε => ?_
  obtain ⟨F, h, d, o⟩ := ((h ⟨J, j⟩ ε hε).and ((wide_disjoint G.countable).and (wide_off N))).exists
  rw [← Factor.symm d f.1, ← F.Γ_eq (G.T w), ← F.Γ_inf, mul_left_comm] at h
  have := F.excess_le_length reg (by member) (by member) m o 0
  simp only [F.van_zero, inf_top_eq, zero_add] at this
  exact h.trans (mul_le_mul_of_nonneg_left (this ⟨J, j⟩) G.width_pos.le)

theorem rk_T_le (p : IsProfile φ) (v) : G.width * rk (val v (G.K φ) ⊓ val v (G.T w)) ≤ max (w - mass φ) 0 := by
  refine le_of_tame G (fun K _ => G.width * rk (val v K ⊓ val v (G.T w))) (fun _ m => max (w - m) 0) p fun φ f =>
    le_of_forall_gt_imp_ge_of_dense fun a l => ?_
  rw [max_lt_iff] at l
  have pos := G.width_pos; have m := mass_nonneg f.profile
  obtain big | small := le_total G.width (mass φ + a)
  · grw [inf_le_left, Spec.rk_eq, G.rk_K f.profile]; exact max_le (by linarith) l.2.le
  have := le_mul_excess_kernel (G := G) (w := G.width) (r := G.width - (mass φ + a)) f (G.const_T (mass φ + a)) (fun J ε hε => ?_) v
  · rw [G.T_width, inf_top_eq, excess_eq_rank_sub_rank_inf₂, mul_sub, Spec.rk_eq, G.rk_K f.profile, max_eq_left (by linarith)] at this
    grw [(val v).mono (G.T_mono (show w ≤ mass φ + a by linarith))]; linarith
  filter_upwards [(tendsto_h1_adj f (lt_add_of_pos_right _ l.2)).eventually_le_const hε, wide_disjoint G.countable,
    wide_gt (mass (line.adj φ) + c.square.degree J)] with F h d big
  have := G.lead (X := F.van J) (F.reg_K _) (F.bundle_kernel_of_finite f.adj) (by member) (by member) (by member) (by linarith) small le_rfl
  rw [sup_comm] at this
  linear_combination mul_le_mul_of_nonneg_left this F.width_pos.le + h - (G.width - (mass φ + a)) * width_mul_excess_K_van F f.profile.adj big.le

theorem val_K_T (p : IsProfile φ) (l : w ≤ G.width) (v) : val v (G.K φ ⊓ G.T w) = val v (G.K φ) ⊓ val v (G.T w) :=
  eq_of_le_of_rk_le ((val v).inf_le ..) (le_of_mul_le_mul_left (by rw [Spec.rk_eq, G.rk_K_T p l]; exact rk_T_le p v) G.width_pos)

theorem map_inf_K (r : c.IsRegular x) (l : c.IsLeg G) (m : c.square.Const N)
    (h : ∀ v φ, IsProfile φ → rk (val v N ⊓ val v (G.K φ)) ≤ rk (N ⊓ G.K φ)) (p : IsProfile φ) : x (N ⊓ G.K φ) = x N ⊓ x (G.K φ) := by
  obtain ⟨f, g, e⟩ := l
  have a : c.Alg N := c.alg_of_const m
  have m' := c.C.perm g⁻¹ m; have n := f.const
  have u := Class.unpack _ n m'
  set C := (unpack f.Φ (perm g⁻¹ N)).left Unit
  have k {Ω : Lin} [Tensor Ω] (x : c.Valued Ω) φ : rk (x C ⊓ (x (c.K f.k φ)).left Unit) = rk (x N ⊓ x (G.K φ)) := by
    have q := (x.isPacking n f.packing).packs
    have : x (unpack f.Φ (perm g⁻¹ N)) = unpack (x f.Φ) (perm g⁻¹ (x N)) := by
      rw [unpack, x.map_map _ (by in_class), x.map_inf n (by in_class), x.map_comap _ m', x.map_perm _ a]; rfl
    rw [x.map_left (x.le u), ← left_inf, rk_left, this, e.K, x.map_perm g (f.factor.alg_K φ), ← (perm g⁻¹).rk_eq (x N ⊓ _), Hom.map_inf, perm_inv_perm,
      show f.factor.K φ = pack f.Φ _ from rfl, x.map_pack n f.packing (c.alg_K _ _) (f.indep (f.off (c.on_K _ _))), ← q.rk_unpack, q.unpack_inf,
      q.unpack_pack, ← inf_assoc, inf_eq_left.2 (inf_le_of_left_le (q.unpack_le _))]
    simp
  have t : c.Transverse C := ⟨Class.left _ u, fun v φ p => (k _ φ).trans
    (((h v φ p).antisymm (((val v).rk_eq _).ge.trans (rk_mono ((val v).inf_le ..)))).trans (k c.self φ).symm)⟩
  exact eq_of_le_of_rk_le (x.inf_le a (G.alg_K φ)) (by rw [← k, r t φ p, x.rk_eq (Class.inf _ a (G.alg_K φ))]; exact (k c.self φ).le)

theorem map_K_T (r : c.IsRegular x) (l : c.IsLeg G) (p : IsProfile φ) (w) : x (G.K φ ⊓ G.T w) = x (G.K φ) ⊓ x (G.T w) := by
  obtain big | small := le_total G.width w
  · simp [top_le_iff.1 (G.T_width ▸ G.T_mono big)]
  simpa only [inf_comm] using map_inf_K r l (G.const_T w) (fun v φ p => by rw [inf_comm, ← val_K_T p small, Spec.rk_eq, inf_comm]) p

namespace IsSec
variable (h : IsSec G s) (y : c.C.sheavesOff c.A G.sites Y) (flat : ∀ v, share Y v = sheafCorank Y) (l : w ≤ G.width)
include h y flat l

theorem rk_le (f : c.square.Fin φ) (v) : G.width * rk (val v (s Y ⊓ G.T w) ⊓ val v (G.K φ)) ≤ H0 ⊥ Y (w - mass φ) := by
  have pos := G.width_pos
  have e := G.rk_K_T f.profile l
  have : val v (s Y ⊓ G.T w) ⊓ val v (G.K φ) ≤ val v (G.K φ ⊓ G.T w) ⊓ val v (s Y) := by
    rw [val_K_T f.profile l]; have := (val v).inf_le (s Y) (G.T w); order
  grw [this]
  obtain m | m := le_or_gt w (mass φ)
  · grw [inf_le_left (b := val v (s Y)), Spec.rk_eq, e, max_eq_right (by linarith)]; exact H0_nonneg bot_le _
  have := le_mul_excess_kernel (G := G) (w := w) (r := w - mass φ - H0 ⊥ Y (w - mass φ)) f (h.const Y) (fun J ε hε => ?_) v
  · rw [excess_eq_rank_sub_rank_inf₂, mul_sub, Spec.rk_eq, e, max_eq_left (by linarith)] at this; linarith
  filter_upwards [eventually_h0_le f J (half_pos hε), (tendsto_h0_sub f J m).eventually_const_le (sub_lt_self _ (half_pos hε)),
    wide_disjoint G.countable, wide_gt (mass (line.adj φ) + c.square.degree J), wide_disjoint (exists_lies Y).choose_spec.1] with F h₁ h₂ d big dY
  have h₃ := width_mul_excess_K_van F f.profile.adj big.le
  have b := F.bundle_kernel_of_finite f.adj
  have b' : Bdl (F.van J) := by member
  have bi := Bdl.inf b b'
  have o : G.Off (F.K (line.adj φ)) := by member
  have o' : G.Off (F.van J) := by member
  have k := Constants.sheavesOff_sheaf o.1 o.2
  have z := Class.sup _ y (Constants.sheavesOff_sheaf o'.1 o'.2)
  have h₄ := H0_inf_sup_le (lies_sheaf (F.on_K (line.adj φ))) (lies_sheaf (F.on_van J)) (Lies.compl (exists_lies Y).choose_spec.2 dY.symm) flat
    (by rw [← sheaf_inf b b', sat_sheaf bi]) (mass φ) w
  rw [← sheaf_inf b b', H0_bot_sheaf bi, H0_sheaf ⟨bi, b, inf_le_left⟩, sat_sheaf b, sat_sheaf b'] at h₄
  have p := F.width_pos
  grw [sup_le (h.mono y z le_sup_left) ((G.Γ_eq (F.van J)).ge.trans (h.Γ_le z le_sup_right))]
  rw [excess_eq_rank_sub_rank_inf₂, ← h.sheaf o b, inf_right_comm, ← h.inf k z, mul_sub G.width, h.rk_eq k l, h.rk_eq (Class.inf _ k z) l, H0_bot_sheaf b]
  linear_combination F.width * h₄ + h₁ + h₂ + H0 ⊥ Y (w - mass φ) * h₃

variable (p : IsProfile φ)
include p

theorem map_inf (r : c.IsRegular x) (g : c.IsLeg G) : x (s Y ⊓ G.T w ⊓ G.K φ) = x (s Y ⊓ G.T w) ⊓ x (G.K φ) :=
  map_inf_K r g (Class.inf _ (h.const Y) (G.const_T w)) (fun v _ p =>
    le_of_tame G (fun K _ => rk (val v (s Y ⊓ G.T w) ⊓ val v K)) (fun K _ => rk (s Y ⊓ G.T w ⊓ K)) p fun _ f =>
      le_of_mul_le_mul_left ((h.rk_le y flat l f v).trans (h.le_rk y f l)) G.width_pos) p

theorem rk_inf : G.width * rk (s Y ⊓ G.T w ⊓ G.K φ) = H0 ⊥ Y (w - mass φ) := by
  have := continuous_H0 (bot_le (a := Y))
  obtain ⟨y', n⟩ := c.normal.exists
  obtain ⟨v, -⟩ := n.exists_place (p := fun _ => True) (by simp)
  exact le_antisymm (le_of_tame G (fun K _ => G.width * rk (s Y ⊓ G.T w ⊓ K)) (fun _ m => H0 ⊥ Y (w - m)) p fun _ f =>
    (mul_le_mul_of_nonneg_left (((val v).rk_eq _).ge.trans (rk_mono ((val v).inf_le ..))) G.width_pos.le).trans (h.rk_le y flat l f v))
    (le_of_tame G (fun _ m => H0 ⊥ Y (w - m)) (fun K _ => G.width * rk (s Y ⊓ G.T w ⊓ K)) p fun _ f => h.le_rk y f l)

end IsSec

theorem map_Γ_K_T (r : c.IsRegular x) (g : c.IsLeg G) (o : G.Off B) (p : IsProfile φ) (w) :
    x (G.Γ B ⊓ G.K φ ⊓ G.T w) = x (G.Γ B) ⊓ x (G.K φ) ⊓ x (G.T w) := by
  obtain ⟨s, h⟩ := exists_isSec g
  have k : G.Off (peak B G.width) := by member
  have b := subbundle_peak B G.width
  have := h.map_inf (Constants.sheavesOff_sheaf k.1 k.2) (by simp [share, sheafCorank, b]) (min_le_right w _) p r g
  rwa [G.T_mono.map_inf, G.T_width, inf_top_eq, h.sheaf k b, G.Γ_peak B, x.map_inf (G.const_Γ B) (G.const_T w), inf_right_comm,
    inf_right_comm (x _)] at this

theorem share_K_sup_T (f : c.square.Fin φ) {w₀} (l₀ : w₀ ≤ w) (l : w ≤ G.width) (v) :
    share (sheaf (G.K φ ⊓ G.T w) ⊔ sheaf (G.T w₀)) v = sheafCorank (sheaf (G.K φ ⊓ G.T w) ⊔ sheaf (G.T w₀)) := by
  have b := (G.bundle_kernel_inf_truncation f l).1; have b' := (G.neutral_T w₀).1; have t := G.T_mono l₀
  rw [share, sheafCorank, image_sup, image_sheaf v b, image_sheaf v b', ← (val_sup_iff v).2, Spec.rk_eq, Hom.map_sup, sat_sheaf b, sat_sheaf b']
  rw [val_K_T f.profile l, inf_assoc, inf_assoc, inf_eq_right.2 t, inf_eq_right.2 ((val v).mono t), val_K_T f.profile (l₀.trans l)]

end GaussianFoundations.Moduli.Regular
