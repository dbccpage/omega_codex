import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.Tubes.Harnack
import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.Tubes.Polydisc
import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.Defs
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Potential.Bernstein

namespace SteinbergForms.Canonical.Graph
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Leaf Leaf.Roots Leaf.Curve Filter Topology Set
open SteinbergForms.Atom (Gaussian Sized)
open Filling (Filled Wall)
open scoped NNReal MatrixGroups

variable [SteinbergRankThree.Datum] {m r q j : ℕ} {I O : Type} {𝒰 : Ultrafilter I} {out : I → O} {c : ℝ≥0} {D : I → Set (Roots ℂ_[ℓ])} {s t : ℝ}
  {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[ℓ]} {u : I → ℂ_[ℓ]} {y z : I → Pt (m + 1)}

theorem max_dual {z : Pt (m + 1)} (o : log z.base ≠ 0) (k) : max ‖z.dual k‖₊ z.base.blur = max (z.second (Pi.single k 1)) z.base.blur := by
  simpa [Pi.single_apply] using Shtuka.max_dual o (u := Pi.single k 1) (by simp [Pi.norm_single])

theorem dual_le {z : Pt (m + 1)} (o : log z.base ≠ 0) (k) : ‖z.dual k‖₊ ≤ 1 := le_sup_left.trans ((max_dual o k).le.trans (max_le (coords_le o k).2 (blur_le_one _)))

theorem incidence_le {z : Pt (m + 1)} (o : log z.base ≠ 0) : ‖z.incidence 0‖₊ ≤ 1 :=
  NormedField.valuation.map_sum_le fun k _ => by simpa using mul_le_one' (z.nnnorm_period_le k) (dual_le o k)

theorem incidence_smul_le {z : Pt (m + 1)} (o : log z.base ≠ 0) (d : A.det = ℓ ^ j) (l : z.base.blur ≤ c) (k : (A • z).base.blur ≤ c) (one : c ≤ 1) (h : ‖z.incidence 0‖₊ ≤ c) :
    ‖(A • z).incidence j‖₊ ≤ c := by
  obtain ⟨Q, q⟩ := Shtuka.exists_isDual o
  obtain ⟨R, r, e⟩ := q.frob d
  rw [Shtuka.incidence_le_iff q (fun _ => untilt_flat _) _ l] at h
  rw [Shtuka.incidence_le_iff r (fun _ => untilt_flat _) _ k, e, z.period_smul (by simp [d, NeZero.ne])]
  exact (pow_le_pow_left' (by simpa using h) _).trans (pow_le_of_le_one zero_le one (by simp [NeZero.ne]))

theorem central_of (snug : ∀ᶠ i in 𝒰, IsNearStandardTorsion (z i)) (near : ∀ᶠ i in 𝒰, ((z i).base - unity).height ≤ pw 4) (base : Wee 𝒰 1 fun i => (u i)⁻¹ * log (z i).base - 1)
    (big : ∀ᶠ i in 𝒰, ‖log (z i).base‖₊ ≤ ‖(z i).log‖₊) (inc : Tendsto (fun i => ‖(z i).incidence 0‖₊) 𝒰 (𝓝 1)) (wall : ∀ k, Tendsto (z · |>.wall k (Pi.single 0 1)) 𝒰 (𝓝 1)) :
    Central 𝒰 u z := by
  have half := powNeg_lt_one_iff.2 (show (0 : ℝ) < 2⁻¹ by simp)
  have off : ∀ᶠ i in 𝒰, log (z i).base ≠ 0 := (base 2⁻¹ (by norm_num)).mono fun _ k e => half.not_ge (by simpa [e] using k)
  have unit : Tendsto (fun i => ‖toC ((z i).incidence 0)‖₊) 𝒰 (𝓝 1) := by simpa using inc
  choose p top using fun i => Finite.exists_max fun p : _ × _ => ‖(z i).log p.1 p.2‖₊
  have B : Bound 𝒰 (fun i => toC ((z i).log (p i).1 (p i).2)) z := ⟨snug, near,
    fun j k => .of_le (.of_forall fun i => by simpa [idem] using inv_mul_le_one_of_le₀ (top i (j, k)) zero_le),
    .of_le (big.mono fun i h => by simpa using inv_mul_le_one_of_le₀ (h.trans (pi_nnnorm_le_iff.2 fun j => pi_nnnorm_le_iff.2 fun k => top i (j, k))) zero_le)⟩
  replace B : Bound 𝒰 u z := ⟨snug, near, fun j k => .cancel unit <| .of_le <| by
    filter_upwards [eventually_all.2 fun p : _ × _ => B.dual off p.1 p.2 2⁻¹ (by norm_num), off, big, inc.eventually_const_lt half, base 2⁻¹ (by norm_num)] with i h o big inc e
    have pos := (nnnorm_pos.2 o).trans_le (big.trans (pi_nnnorm_le_iff.2 fun j => pi_nnnorm_le_iff.2 fun k => top i (j, k)))
    replace h := h (p i); replace e := Centre.norm_eq (e.trans_lt half)
    rw [idem, Matrix.of_apply, inv_mul_cancel₀ (by simpa using pos), mul_one] at h
    replace h := (Valuation.map_eq_of_sub_lt _ ((Valuation.map_sub_swap ..).trans_lt (h.trans_lt (by simpa using inc)))).ge
    simp only [idem, Matrix.of_apply, NormedField.valuation_apply, nnnorm_mul, nnnorm_inv, nnnorm_toC, ← e] at h ⊢
    grw [h, dual_le o, Shtuka.nnnorm_period_le, top i (j, k)]
    have := nnnorm_pos.2 o
    apply le_of_eq; field_simp; simp, (base.mono.add .one).congr⟩
  have dual : Tendsto (fun i => ‖(z i).dual 0‖₊) 𝒰 (𝓝 1) := (wall 1).congr' <| by
    filter_upwards [off, near, (wall 1).eventually_const_lt (powNeg_lt_one_iff.2 one_pos)] with i o n w using (of_max (max_dual o 0) (by simpa [blur, size_of_le n] using! w)).symm
  have period : Tendsto (fun i => ‖(z i).period 0‖₊) 𝒰 (𝓝 1) := by simpa [Shtuka.wall, Shtuka.first, Pi.single_apply] using wall 0
  refine ⟨⟨B, base⟩, (tendsto_mul_iff_of_ne_zero unit one_ne_zero).1 ?_⟩
  simpa [mul_comm] using (B.dual off 0 0).unit.2 (by simpa using ((Faint.unit (g := fun _ => 1) base).2 (by simp)).mul (dual.mul period))

theorem abs_eq_wall [NeZero q] (det : ‖A.det‖ = q) {z : Pt (m + 1)} (o : log (A • z).base ≠ 0) (l) :
    Wall.abs l z = (A • z).wall l.side l.form ^ if l.side = 0 then 1 else q := by
  have := coords_smul (z := z) det (fun e => o (by simp [log_base_smul, e])) l.form
  unfold Wall.abs Shtuka.wall; split <;> simp [this]

theorem tendsto_abs [NeZero q] (det : ‖A.det‖ = q) (o : ∀ᶠ i in 𝒰, log (A • z i).base ≠ 0) (l : Wall (m + 1)) :
    Tendsto (fun i => (l.abs (z i) : ℝ)) 𝒰 (𝓝 1) ↔ Tendsto (fun i => (A • z i).wall l.side l.form) 𝒰 (𝓝 1) := by
  rw [← NNReal.coe_one, NNReal.tendsto_coe, tendsto_congr' (o.mono fun _ o => abs_eq_wall det o l)]
  have ne : (if l.side = 0 then 1 else q) ≠ 0 := by split <;> simp [NeZero.ne]
  generalize (if l.side = 0 then 1 else q) = k at ne ⊢
  exact ⟨fun h => by simpa [NNReal.pow_rpow_inv_natCast _ ne] using h.nnrpow (tendsto_const_nhds (x := (k : ℝ)⁻¹)) (by simp), fun h => by simpa using h.pow k⟩

theorem Centre.ball_smul (C : Centre m r 𝒰 out c D) (l : s < t := by norm_num) (p : t ∈ Ioc 0 1 := by norm_num) :
    ∀ᶠ i in 𝒰, ∀ z ∈ C.ball i t, ∀ (k : SL(m + 1, ℚ_[ℓ])) g, IsCongruentToOne₂ 3 g → C.A * k.1 = g * C.A → k • z ∈ C.ball i s := by
  refine (uniformly (p := fun i (x : Pt (m + 1) × SL(m + 1, ℚ_[ℓ]) × _) => x.1 ∈ C.ball i t ∧ IsCongruentToOne₂ 3 x.2.2 ∧ C.A • x.2.1 • x.1 = x.2.2 • C.A • x.1)
    (q := fun i x => x.2.1 • x.1 ∈ C.ball i s) fun x h => ?_).mono fun i h z a k g b e => h (z, k, g) ⟨a, b, by rw [Shtuka.sl_smul, smul_smul, e, mul_smul]⟩
  have ball := h.mono fun _ => And.left
  refine C.mem_ball (h.mono fun i h => ⟨h.2.2 ▸ h.1.1.smul h.2.1, by simpa using h.1.2.1⟩) (fun j k => ?_) l
  refine (((Faint.sum fun n => ((C.of_ball ball p.1).le n k).times (.of_le (t := 3) (f := fun i => algebraMap _ _ (((x i).2.2 - 1) j n))
    (h.mono fun _ h => (nnnorm_algebraMap' ..).trans_le (h.2.1 j n)))).mono (by linarith [p.2])).add (C.like ball j k)).le (h.mono fun i h => le_of_eq (congrArg _ ?_))
  simp only [h.2.2]; generalize C.A • (x i).1 = z
  simp [mul_sub, Matrix.one_apply, apply_ite (algebraMap ℚ_[ℓ] ℂ_[ℓ])]
  simp only [idem, Matrix.of_apply, Shtuka.log_smul, Finset.sum_apply, map_sum, Finset.mul_sum, Pi.smul_apply, Local.toC_smul]
  exact Finset.sum_congr rfl fun _ _ => by rw [Algebra.smul_def]; ring

open GaussianFoundations Maass RankTwoForms
variable {K : Lin} [Tensor K] [ValuedField K] {G : Type} [Group G] [TopologicalSpace G] {Γ : Subgroup (G × SL(m + 1, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {b : O → Roots Cl}
  {Y : Filled Γ V out b} [Filling.IsScaled V] [NeZero m] [IsTopologicalGroup G] [LocallyCompactSpace (G × SL(m + 1, ℚ_[ℓ]))] [Unbounded (𝒰 : Filter I)]

theorem disc_height (d : ℚ_[ℓ]) (p : 0 < c) : ∀ᶠ i in 𝒰, ∀ x ∈ Y.disc i, ∀ y ∈ Y.disc i, (d • y - d • x).height < c := by
  obtain ⟨δ, p, H⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (eventually_height 0 d p)
  exact (Atom.disc_small (Y := Y) (r := fun _ => .mk δ p.le) fun _ => p).mono fun i h x a y b => by simpa [smul_sub] using H (mem_closedBall_zero_iff.2 (h x a y b))

variable (Y j r c) in
structure Setup : Prop where
  big : 3 ≤ r
  pos : 0 < c
  disc (i) : ∃ (c : _) (q : ℚ), Y.disc i = {y | ‖y - c‖₊ ≤ pw q}
  near : ∃ s ≥ 5, ∀ᶠ i in 𝒰, ∀ y ∈ Y.disc i, letI y := (ℓ : ℚ_[ℓ])⁻¹ ^ j • y; (y - unity).height ≤ pw 4 ∧ c ≤ ‖log y‖₊ ∧ Fit (m + 1) r s ‖log y‖₊

theorem IsNearGraph.setup [(m + 1).AtLeastTwo] {s U M} (h : IsNearGraph q r s Y A U) (d : A.det = (ℓ : ℚ_[ℓ])⁻¹ ^ j) (P : Atom.Potentials Y) (circle : Circle 𝒰 (fun i => (ℓ : ℚ_[ℓ])⁻¹ ^ j • b (out i)) M)
    (big : 3 ≤ r) (deep : 5 ≤ s) (large : 5 ≤ M) : ∃ c, Setup r j c Y := by
  refine ⟨_, big, negPower_pos (⌊M - 1⌋₊ + 4), P.disc, s, deep, ?_⟩
  filter_upwards [circle.bounds (m := ⌊M - 1⌋₊) ⟨by linarith [Nat.floor_le (show 0 ≤ M - 1 by linarith)], by linarith [Nat.lt_floor_add_one (M - 1)]⟩, h.fit,
    disc_height (Y := Y) ((ℓ : ℚ_[ℓ])⁻¹ ^ j) (negPower_pos (⌊M - 1⌋₊ + 4))] with i ⟨hi, lo⟩ fit near y k
  replace near := near _ (Y.mem_disc i) y k
  have e : ‖log ((ℓ : ℚ_[ℓ])⁻¹ ^ j • up (b (out i)))‖₊ = ‖log ((ℓ : ℚ_[ℓ])⁻¹ ^ j • b (out i))‖₊ := by rw [← map_smul, log_up, nnnorm_toC]
  rw [log_of_height (near.trans_le (lo.trans e.ge)), e]
  refine ⟨?_, lo, d ▸ fit⟩
  rw [← height_up, map_sub, map_smul, up_unity] at hi
  simpa using height_add_le (near.le.trans (negPower_anti (by simp))) (hi.trans (negPower_anti (show (4 : ℝ) ≤ _ from mod_cast Nat.le_floor (by push_cast; linarith))))

theorem norm_det (d : A.det = (ℓ : ℚ_[ℓ])⁻¹ ^ j) : ‖A.det‖ = (ℓ ^ j : ℕ) := by simp [d]

namespace Setup
variable (S : Setup r j c Y) (d : A.det = (ℓ : ℚ_[ℓ])⁻¹ ^ j) (gauss : Gaussian Y z) (inc : Tendsto (fun i => ‖(z i).incidence j‖) 𝒰 (𝓝 1)) (close : ∀ᶠ i in 𝒰, Close r (A • z i))
include S d gauss inc close

theorem central (base : ∀ᶠ i in 𝒰, ∀ b ∈ Y.disc i, ‖(u i)⁻¹ * log (A.det • b) - 1‖₊ ≤ pw 1) : Central 𝒰 u (A • z ·) := by
  obtain ⟨s, -, near⟩ := S.near
  replace near := gauss.base.mp (near.mono fun _ h => h _); replace base := gauss.base.mp (base.mono fun _ h => h _)
  simp only [← d, ← Shtuka.base_smul] at near base
  have off := near.mono fun _ h => nnnorm_pos.1 (S.pos.trans_le h.2.1)
  have ne := det_ne (norm_det d)
  refine central_of (close.mono fun _ h => h.isNearStandardTorsion_of_close S.big) (near.mono fun _ => And.left) (.of_le base) (close.mp (near.mono fun _ h c => h.2.2.le_log c rfl))
    (tendsto_order.2 ⟨fun a l => ?_, fun a l => off.mono fun _ o => (incidence_le o).trans_lt l⟩)
    fun k => (tendsto_abs (norm_det d) off (.coord k 0)).1 (by simpa [Y.gauss_height] using gauss.abs (.coord k 0))
  obtain ⟨q, o, blur⟩ := ((bounded_snug_and_le_norm_log S.pos).union (bounded_comap (bounded_snug_and_le_norm_log S.pos) ne)).blur_le
  filter_upwards [off, near, close, inc.eventually_const_lt (NNReal.coe_lt_one.2 (max_lt l o))] with i off near close big
  have mem := And.intro (close.isNearStandardTorsion_of_close S.big) near.2.1
  refine lt_of_not_ge fun h => big.not_ge ?_
  have := incidence_smul_le (A := A⁻¹) (j := j) off (by simp [d]) (le_sup_of_le_right (blur _ (.inl mem)))
    (by rw [inv_smul_smul' ne]; exact le_sup_of_le_right (blur _ (.inr mem))) (max_lt l o).le (le_sup_of_le_left h)
  rwa [inv_smul_smul' ne] at this

theorem exists_centre : ∃ C : Centre m r 𝒰 out c Y.disc, C.A = A ∧ C.y = (A • z ·) := by
  obtain ⟨s, l, near⟩ := S.near
  rw [← d] at near
  have own := gauss.base.mp (near.mono fun _ h => h _)
  have base : ∀ᶠ i in 𝒰, ∀ b ∈ Y.disc i, ‖(log (A.det • (z i).base))⁻¹ * log (A.det • b) - 1‖₊ ≤ pw 1 := by
    filter_upwards [own, gauss.base, disc_height (Y := Y) A.det (mul_pos (negPower_pos 1) S.pos)] with i own a h b k
    have p := S.pos.trans_le own.2.1
    rw [inv_mul_eq_div, div_sub_one (nnnorm_pos.1 p), nnnorm_div, div_le_iff₀ p, ← map_sub]
    exact (nnnorm_log_le _).trans ((h _ a b k).le.trans (mul_le_mul' le_rfl own.2.1))
  refine ⟨⟨A, _, _, det_ne (norm_det d), S.big, S.pos, S.disc, own.mono fun _ h => h.2.1, by filter_upwards [near, base] with i x y b k using ⟨(x b k).1, y b k⟩,
    fun {δ} p => ?_, ⟨s, l, own.mono fun _ h => h.2.2⟩, close, S.central d gauss inc close base⟩, rfl, rfl⟩
  choose ρ pos H using fun o => Metric.nhds_basis_closedBall.eventually_iff.1 (((continuous_const_smul A.det).nnnorm.tendsto' (0 : Roots ℂ_[ℓ]) 0 (by simp)).eventually_le_const (p o))
  filter_upwards [gauss.base, Atom.disc_small (Y := Y) (r := fun o => .mk _ (pos o).le) pos] with i a h b k
  simpa [Shtuka.base_smul, smul_sub] using H _ (mem_closedBall_zero_iff.2 (h _ a b k))

end Setup

theorem Centre.calm_ball_of_gaussian [NeZero q] (C : Centre m r 𝒰 out c Y.disc) (Z : Sized Y) (det : ‖C.A.det‖ = q) (gauss : Gaussian Y y) (e : C.y = (C.A • y ·)) : Atom.HasGaussianSequences Y (C.ball · 10⁻¹) := by
  obtain ⟨⟨B, ⟨R, l, _, _, bd⟩, inB⟩, F, unit, H⟩ := And.intro C.bounded Z.exists_net
  replace inB : ∀ᶠ i in 𝒰, ∀ z ∈ C.ball i 10⁻¹, ‖z.entry‖ ≤ R := inB.mono fun _ h z k => (bd z (h z k.1 k.2.1)).1
  refine ⟨⟨R, l, inB⟩, fun z h => H z ⟨R, l, h.mp (inB.mono fun _ h => h _)⟩ (h.mono fun _ h => h.2.1) fun l k => (tendsto_abs det (C.of_ball h).off l).2 <|
    C.central.wall_like (C.of_ball h) (C.like h) (by simp) (unit l k).le ?_⟩
  have := C.central.off
  rw [e] at this ⊢
  exact (tendsto_abs det this l).1 (by simpa [Z.height_eq (unit l k)] using gauss.abs l)

end SteinbergForms.Canonical.Graph
