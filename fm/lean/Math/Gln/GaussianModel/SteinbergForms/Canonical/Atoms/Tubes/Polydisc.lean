import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.Tubes.Regions
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Potential.TubeCovering
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Graph.GaussPositions

noncomputable section
namespace SteinbergForms.Canonical.Graph
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Leaf Leaf.Roots Leaf.Curve Filter Topology Matrix Set
open Filling.Cells (apart shell Touches)
open scoped NNReal MatrixGroups

variable [SteinbergRankThree.Datum] {m r : ℕ} {I O : Type} {𝒰 : Ultrafilter I} {out : I → O} {c : ℝ≥0} {D : I → Set (Roots ℂ_[ℓ])} {s t : ℝ} {k : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[ℓ]}

def IsCongruentToOne₂ (t : ℝ) (k : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[ℓ]) : Prop := ∀ i j, ‖(k - 1) i j‖₊ ≤ pw t

theorem IsCongruentToOne₂.le (h : IsCongruentToOne₂ 3 k) (i j) : ‖k i j‖₊ ≤ 1 := by
  simpa using nn_add_le ((h i j).trans (negPower_le_one.2 (by simp))) (show ‖(1 : Matrix _ _ ℚ_[ℓ]) i j‖₊ ≤ 1 by rw [Matrix.one_apply]; split <;> simp)

theorem IsNearStandardTorsion.smul {z : Pt (m + 1)} (h : IsNearStandardTorsion z) (s : IsCongruentToOne₂ 3 k) : IsNearStandardTorsion (k • z) := fun i j => by
  rw [gap_smul k 1, mul_one]
  exact height_add_le (height_sum_le fun x _ => (height_smul _).trans_le (mul_le_of_le_one_of_le (s.le i x) (h x j)))
    ((height_smul _).trans_le (mul_le_of_le_of_le_one (s i j) (height_unity.trans_le (base_mem.2.trans (negPower_le_one.2 zero_le_one)))))

theorem eventually_close (m r) : ∀ᶠ δ in 𝓝[>] 0, ∀ (z w : Pt (m + 1)) (k : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[ℓ]), apart z w ≤ δ → (∀ i j, ‖k i j‖₊ ≤ 1) →
    Close r (k • z) → Close r (k • w) := by
  obtain ⟨δ, p, H⟩ := exists_le_norm Cl (negPower_pos (r + 3 : ℕ))
  filter_upwards [Ioo_mem_nhdsGT p] with η o z w k d int h i j
  rw [show gap (k • w) i j = gap (k • z) i j + ∑ x, k i x • (w.entry - z.entry) x j by simp [gap, entry_smul, smul_sub]]
  exact (h i j).add (.of_height (height_sum_le fun x _ => (height_smul _).trans_le (mul_le_of_le_one_of_le (int i x) (le_of_not_ge fun l =>
    o.2.not_ge ((H _ l).trans ((norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ x).trans d)))))))

theorem shell_smul {B : Set (Pt (m + 1))} (h : Local.Tame B) (d : k.det ≠ 0) (l : ‖k.det‖ ≤ 1) :
    ∀ᶠ C in atTop, ∀ a, ∀ z ∈ B, ∀ s ≥ 0, ∀ w ∈ shell a z (s + C), k • w ∈ shell a (k • z) s := by
  filter_upwards [h.tube_smul d one_pos] with C H a z i s p w t j
  have e (z : Pt (m + 1)) : Filling.Cells.col (k • z) j = Local.act k (Filling.Cells.col z j) := by simp only [← Filling.Cells.columnCombination_single, Local.columnCombination_smul]
  have : Filling.Cells.gap a (k • z) (k • w) j ∈ Local.tube (k • z) ‖k.det‖ s := by simpa [Filling.Cells.gap, e] using H z i s p _ (t j)
  exact ⟨this.1, this.2.mono le_rfl (Real.rpow_le_rpow_of_exponent_le ell_gt.le (by gcongr))⟩

theorem leg_cross_zero (u) (y z : Pt (m + 1)) (p) : (z.side 0).leg (cross u 0 y z p 0) = ‖idem u z p 0 * idem u y 0 0 - idem u y p 0 * idem u z 0 0‖₊ := by
  simp [cross, scaled, scale, Shtuka.side, Shtuka.column, Shtuka.mat_apply, leg_unity_eq, idem, Shtuka.log]

theorem sum_scaled (u a) (y z : Pt (m + 1)) (l j) : ∑ p, scaled u 1 z p l * (a * y.mat p j) = scale m u 1 * a * (z.mat.adjugate * y.mat) l j := by
  simp only [scaled, Shtuka.column, one_ne_zero, ↓reduceIte, Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

namespace Centre
variable (C : Centre m r 𝒰 out c D) {z : I → Pt (m + 1)}

def period (i : I) (j : Fin 2 × Fin m) (z : Pt (m + 1)) : ℝ≥0 := ((C.A • z).side j.1).leg (cross (C.u i) j.1 (C.y i) (C.A • z) j.2.succ 0)

def tube (i : I) (k : SL(m + 1, ℚ_[ℓ])) (s : ℝ) : Set (Pt (m + 1)) := {z ∈ C.ball i 10⁻¹ | Close r (k⁻¹.1 • C.A • z) ∧ ∀ j, C.period i j z ≤ pw ((2 + s) / 10)}

theorem tube_anti {i k} (l : s ≤ t) : C.tube i k t ⊆ C.tube i k s := fun _ h => ⟨h.1, h.2.1, fun j => (h.2.2 j).trans (negPower_anti (by linarith))⟩

theorem region_tube : ∀ᶠ i in 𝒰, ∀ k : SL(m + 1, ℚ_[ℓ]), IsCongruentToOne₂ 3 k.1 → IsCongruentToOne₂ 3 k⁻¹.1 → Atom.Region (C.tube i k 0) ∅ (C.period i) (2 / 10) := by
  obtain ⟨B, bd, inB⟩ := C.bounded
  have strict : ∀ᶠ i in 𝒰, ∀ z, (z ∈ C.ball i 10⁻¹ ∧ ∀ j, C.period i j z ≤ pw ((2 + 0) / 10)) → z ∈ C.ball i (3 / 20) := uniformly fun _ k =>
    have h := k.mono fun _ => And.left
    C.mem_ball (t := (2 + 0) / 10) (h.mono fun _ h => ⟨h.1, h.2.1⟩) (C.central.like (C.of_ball h) (by norm_num) (.inr fun p q => .of_le (k.mono fun _ k => k.2 (p, q))))
  filter_upwards [inB, strict, C.log_ball] with i inB strict small k _ slim
  simpa using region (A := k⁻¹.1 * C.A) (r := r) (P := C.tube i k 0) (g := C.period i) (h := Empty.elim) (s := 2 / 10) (t := 10⁻¹) (d := 0) (C.disc i) (C.global_dist i) nofun
    (fun W b _ j => by
      simpa only [side_transpose, scaled_transpose] using! (global_pair (C.u i) j.1 j.2.succ (scaled (C.u i) j.1 (C.y i) 0 0) (scaled (C.u i) j.1 (C.y i) j.2.succ 0)).transpose.smul C.det b)
    (bd.subset fun z h => inB z h.1.1 h.1.2.1) (fun z => by
      push_cast; rw [mul_smul, ← add_zero (2 : ℝ)]
      exact ⟨fun h => ⟨h.2.1, h.1.2.2, nofun, h.1.2.1, h.2.2⟩, fun ⟨a, b, _, c, d⟩ => ⟨⟨by
        simpa only [← Shtuka.sl_smul, smul_inv_smul] using (a.isNearStandardTorsion_of_close C.big).smul (k := k.1) (by assumption), c, b⟩, a, d⟩⟩)
    fun z h => ⟨fun p q => by
      rw [mul_smul, Shtuka.log_smul, Finset.sum_apply]
      exact NormedField.valuation.map_sum_lt (by simp) fun x _ => (nnnorm_smul (k⁻¹.1 p x) ((C.A • z).log x q)).trans_lt ((mul_le_of_le_one_left' (slim.le p x)).trans_lt (small z h.1 x q)),
      fun p => ((strict z ⟨h.1, h.2.2⟩).2.2 p).trans_lt (powNeg_lt_powNeg_iff.2 (by norm_num))⟩

theorem touches (h : ∀ᶠ i in 𝒰, z i ∈ C.ball i 10⁻¹) (k : ∀ᶠ i in 𝒰, ∀ j, C.period i j (z i) ≤ pw t) (l : s < t) : ∀ᶠ i in 𝒰, Touches (C.A • z i) (C.y i) ((ℓ : ℝ) ^ (-s)) := by
  have X (q p) : Faint 𝒰 (fun i => ((C.A • z i).side q).leg) t fun i => cross (C.u i) q (C.y i) (C.A • z i) p 0 := by
    cases p using Fin.cases; exacts [Faint.zero.congr fun _ => by rw [cross]; ring, .of_le (k.mono fun _ k => k (q, _))]
  obtain ⟨⟨w, e⟩, g, near⟩ := And.intro (show ∃ w : I → _, ∀ i, C.A • z i = w i from ⟨_, fun _ => rfl⟩) (And.intro (C.of_ball h) (C.base_near h))
  simp only [e] at X g near ⊢; clear e h k
  have first (j a b l) : Wee 𝒰 t fun i => idem (C.u i) (w i) a l * idem (C.u i) (C.y i) b j - idem (C.u i) (w i) b l * idem (C.u i) (C.y i) a j :=
    have X (p) : Wee 𝒰 t fun i => idem (C.u i) (w i) p 0 * idem (C.u i) (C.y i) 0 0 - idem (C.u i) (C.y i) p 0 * idem (C.u i) (w i) 0 0 :=
      (X 0 p).le (.of_forall fun _ => (leg_cross_zero ..).ge)
    .cancel g.unit <| .cancel C.central.unit <| ((g.le 0 l).times (((C.central.le b j).times (X a)).sub ((C.central.le a j).times (X b)))).congr fun i => by
      obtain ⟨⟨_, a⟩, _, b⟩ := And.intro (exists_idem (C.u i) (w i)) (exists_idem (C.u i) (C.y i))
      simp only [a, b, vecMulVec_apply]; ring
  have M (p j) := (C.central.agree g.near g.base_le p j).left
  have det (j) : Faint 𝒰 (w · |>.base.leg) t fun i => ∑ p, scaled (C.u i) 1 (C.y i) p 0 * (teich (flat (C.u i)⁻¹) * (C.y i).mat p j) := .of_le <| by
    obtain ⟨δ, p, H⟩ := exists_le_norm ℂ_[ℓ] (mul_pos (pow_pos C.pos (m + 1)) (negPower_pos t))
    filter_upwards [near (.mk δ p.le / 2) (half_pos p), g.near, C.off] with i near one off
    replace one := size_of_le one
    have : (w i).base.leg (C.y i).mat.det ≤ c ^ (m + 1) * pw t := by
      rw [Shtuka.det_eq, map_mul, map_pow, ← sub_sub_cancel (w i).base (C.y i).base, map_sub]
      exact mul_le_of_le_one_of_le (pow_le_one' ((leg_le_one one _).trans (base_mem.2.trans (negPower_le_one.2 zero_le_one))) _)
        (Valuation.map_sub_le _ (by simp [leg_self]) ((leg_le_one one _).trans (le_of_not_ge fun l => (half_lt_self p).not_ge ((H _ l).trans near))))
    simp only [sum_scaled, adjugate_mul, Matrix.smul_apply, Matrix.one_apply]
    split; swap; · simp
    simp only [smul_eq_mul, mul_one, map_mul, leg_scale, one_ne_zero, ↓reduceIte, leg_teich, nnnorm_flat, nnnorm_inv]
    rw [← pow_succ, inv_pow, inv_mul_le_iff₀ (pow_pos (C.pos.trans_le off) _)]; grw [this, off]
  have second (j l) : Faint 𝒰 (w · |>.base.leg) t fun i => ∑ p, scaled (C.u i) 1 (w i) p l * (teich (flat (C.u i)⁻¹) * (C.y i).mat p j) := by
    have rank (p) : Faint 𝒰 (w · |>.base.leg) t fun i => scaled (C.u i) 1 (w i) 0 0 * scaled (C.u i) 1 (w i) p l - scaled (C.u i) 1 (w i) 0 l * scaled (C.u i) 1 (w i) p 0 :=
      .of_le <| g.off.mono fun i o => by
        have := Shtuka.leg_cross o (Shtuka.leg_mat_adjugate · 0) (Shtuka.leg_mat_adjugate · p) (Pi.single 0 1) (Pi.single l 1)
        simp only [single_dotProduct, one_mul] at this
        simp only [scaled, Shtuka.column, one_ne_zero, ↓reduceIte]
        rw [mul_mul_mul_comm, mul_mul_mul_comm _ ((w i).mat.adjugate l 0), ← mul_sub, map_mul, this]; simp
    have a := g.corner g.1 1; have b := C.central.corner g.1 1; have f := g.faint 1 0; replace X := X 1
    simp only [Shtuka.side, one_ne_zero, ↓reduceIte] at a b f X
    refine .cancel a <| .cancel b <| ((Faint.sum fun p => (M p j).times (((Faint.of_unit b).times (rank p)).add ((f l).times (X p)))).add (((f l).times (f 0)).times (det j))).congr fun i => ?_
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, cross]; exact Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨_, -, F⟩ := C.fit
  filter_upwards [eventually_all.2 fun p : _ × _ × _ × _ => first p.1 p.2.1 p.2.2.1 p.2.2.2 s l, eventually_all.2 fun p : _ × _ => second p.1 p.2 s l, C.off, F] with i x y o F j
  have one : 1 ≤ ‖C.u i‖₊⁻¹ := (one_le_inv₀ (C.pos.trans_le o)).2 (F.le.trans (negPower_le_one.2 (by simp)))
  rw [← Potential.coe_power₂]
  refine ⟨fun a b l => NNReal.coe_le_coe.2 ((le_mul_of_one_le_left' (a := ‖Local.wedge (w i) (Filling.Cells.col (C.y i) j) a b l‖₊) (one_le_mul one one)).trans (le_trans ?_ (x (j, a, b, l)))),
    fun l => NNReal.coe_le_coe.2 ((le_mul_of_one_le_left' (one_le_mul (one_le_pow₀ one (n := m)) one)).trans (le_trans ?_ (y (j, l))))⟩
  · rw [← nnnorm_inv, ← nnnorm_mul, ← nnnorm_mul]
    exact le_of_eq (congrArg nnnorm (by simp [Local.wedge, Filling.Cells.col, idem, Shtuka.log]; ring))
  simp only [sum_scaled, Filling.Cells.cofactorNumerator_col]; simp [leg_scale]

end Centre

open Filling.Cells in
theorem exists_cover (m r) (p : 0 < c) (a : ℕ) : ∃ S : Finset SL(m + 1, ℚ_[ℓ]), ∀ C : Centre m r 𝒰 out c D, 1 ≤ ‖C.A.det‖ → ∀ᶠ s in atTop, ∀ (k : SL(m + 1, ℚ_[ℓ])) (z : I → _), IsCongruentToOne₂ 3 k.1 → IsCongruentToOne₂ 3 k⁻¹.1 →
    (∀ᶠ i in 𝒰, z i ∈ C.tube i k (20 * s)) → ∃ u ∈ S, IsCongruentToOne₂ r (u * k⁻¹).1 ∧ ∀ᶠ i in 𝒰, z i ∈ shell a (C.A⁻¹ • (C.y i).translate u.1) s := by
  classical
  have b := leafBounded_region (m := m) p
  obtain ⟨⟨Λ, -, H⟩, η, thick, (η0 : 0 < η)⟩ := And.intro (exists_gap (r := r) (𝒰 := 𝒰) (out := out) (D := D) m p) ((tame_thick b.tame).and self_mem_nhdsWithin).exists
  obtain ⟨δ, near, close, δ0, δη⟩ := ((Atom.Tubular.near_gap 1 thick (by simp) a).and ((eventually_close m r).and (Ioo_mem_nhdsGT η0))).exists
  obtain ⟨ρ, ρ0, S, contact⟩ := Potential.eventually_contact b affine_one_region Λ (preimage_mem_comap (Metric.closedBall_mem_nhds _ δ0))
  obtain ⟨⟨d, dρ⟩, B, B0, symm⟩ := And.intro (exists_nat_negPower_le ρ0) (touches_symm thick)
  refine ⟨S.image (·.transpose), fun C det => ?_⟩
  obtain ⟨E, right, inside, pull, big⟩ := ((S.eventually_all.2 fun γ _ => Atom.Tubular.touches_right γ.1ᵀ b.tame).and ((shell_touches thick a).and
    ((Graph.shell_smul (k := C.A⁻¹) thick (by simpa using C.det) (by simpa using inv_le_one_of_one_le₀ det)).and (Local.exists_le_rpow B)))).exists
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (d : ℝ), eventually_ge_atTop (4 * E)] with s s0 sd sE k z k₁ k₂ tube
  have ball := tube.mono fun _ => And.left; have g := C.of_ball ball
  obtain ⟨x, H⟩ := H C.transpose ((2 + 20 * s) / 10)
  have small (j) := (H _ le_rfl _ g.transpose (by simpa [Centre.transpose] using C.base_near ball) j).2
    (.of_le (tube.mono fun i h => by simpa only [cross, Centre.period, Centre.transpose, side_transpose, scaled_transpose] using h.2.2 j)) d (by linarith)
  have same (j) := (H _ le_rfl _ C.transpose.central (by simp) j).2 (.of_le (by simp [cross])) d (by linarith)
  obtain ⟨τ, symm, (τ0 : 0 < τ)⟩ := ((symm _ (Local.p_rpow_pos (-(s + E + E + E)))).and self_mem_nhdsWithin).exists
  suffices ∀ᶠ i in 𝒰, ∃ γ : S, IsCongruentToOne₂ r (γ.1.transpose * k⁻¹).1 ∧ z i ∈ shell a (C.A⁻¹ • (C.y i).translate γ.1.1ᵀ) s from
    let ⟨γ, h⟩ := Ultrafilter.eventually_exists_iff.1 this; ⟨_, Finset.mem_image_of_mem _ γ.2, h.exists.choose_spec.1, h.mono fun _ => And.right⟩
  filter_upwards [tube, C.mem_baseRegion g, C.mem_baseRegion C.central, C.mem_baseRegion g.transpose, C.mem_baseRegion C.central.transpose, eventually_all.2 small, eventually_all.2 same, C.close,
    C.base_near ball ρ ρ0, C.base_near ball (.mk τ τ0.le) τ0, C.touches (s := s + E + E + E + E) ball (tube.mono fun _ h => h.2.2) (by linarith)]
    with i tube hz hy tz ty small same centre b₁ b₂ touch
  obtain ⟨γ, mem, o⟩ := contact _ ty _ tz (by simpa using b₁) (x i).1 fun j => ⟨(x i).2 j, (same j).trans dρ, (small j).trans dρ⟩
  replace o : apart (γ.1 • (C.y i).transpose) (C.A • z i).transpose ≤ δ := mem_closedBall_zero_iff.1 o
  refine ⟨⟨γ, mem⟩, fun p q => ?_, ?_⟩
  · have h := (tube.2.1.translate (b := k⁻¹.1) (c := k.1) (congrArg Subtype.val (mul_inv_cancel k)) fun p q => ⟨k₂.le p q, k₁.le p q⟩).transpose
    rw [Shtuka.translate_smul, ← Shtuka.sl_smul, ← Shtuka.sl_smul, smul_inv_smul, Shtuka.translate, Shtuka.transpose_transpose] at h
    replace h := close _ _ k⁻¹.1ᵀ ((apart_comm ..).trans_le o) (fun p q => k₂.le q p) h
    rw [smul_smul, centre.transpose.smul_iff C.big, show k⁻¹.1ᵀ * γ.1 - 1 = (γ.1ᵀ * k⁻¹.1 - 1)ᵀ by simp] at h
    exact h q p
  replace o : apart ((C.y i).translate γ.1ᵀ) (C.A • z i) ≤ δ := by rwa [← Grids.apart_transpose, Shtuka.translate, Shtuka.transpose_transpose, Matrix.transpose_transpose]
  have y : ∃ z ∈ home m c, apart z ((C.y i).translate γ.1ᵀ) ≤ η := ⟨_, hz, (apart_comm ..).trans_le (o.trans δη.le)⟩
  rw [← inv_smul_smul' C.det (z i)]
  exact pull a _ y s s0 _ ((inside _ y _ _).2 (by simpa using near _ y _ o)
    ((symm _ ⟨_, hz, by simpa using η0.le⟩ _ y (by simpa [Shtuka.base_translate, norm_sub_rev] using NNReal.coe_le_coe.2 b₂) _ le_rfl (right γ mem _ hz _ _ touch)).mono (big _)))

end SteinbergForms.Canonical.Graph
