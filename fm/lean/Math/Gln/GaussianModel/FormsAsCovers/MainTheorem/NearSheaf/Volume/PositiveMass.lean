import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Volume.LatticePairMeasure
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Volume.FibreNumbers

noncomputable section
namespace FormsAsCovers.Summit.Near.Volume
open Filter Topology FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Space NumberField Fibres
open Grand (HasField Fld frank)
open Grand.Limit (Divisors IsConvex majorant majorant_pos)
open FormsAsCovers.Graph (Pair graph step IsGauss IsDivisor IsChains deg)
open FormsAsCovers.Graph.Covered (CoverPlaces pair)
open FormsAsCovers.Infinity.True (IsFamily FiniteCharts)
open FormsAsCovers.Infinity.True.Finite (on)
open GaussianFoundations.Ideles (Place)
open Twin (π)

variable {n N m : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [IsGauss (Fld n)] {P Q β : Type} [CoverPlaces n P] [Divisors Q] {b : P → β}
  {ρ : Q → Twin b} {𝔭 : Place (Fld n)}

omit [NeZero n] in
theorem exists_leg (𝔭 : Place (Fld n)) : ∃ φ, ∀ {P : Type} (pr : P → Pair n), (fun p => (pr p).det.val φ) ⊔ 0 = leg pr 𝔭 := by
  obtain ⟨G, rfl⟩ := Period.exists_good (n := n) (N := 1) (𝔭 := 𝔭) (by simpa using 𝔭.isPrime.one_notMem)
  exact ⟨_, fun pr => funext fun p => (congrArg (max · 0) (Graph.val_anomalyExponent (pr p).det G.b)).trans (Period.Local.zeros_fieldAnomaly G (pr p).det_fixed).1.symm⟩

theorem isLeg {pr : Q → Pair n} (h : IsFamily pr) (𝔭) : IsLeg (sharp pr) (leg pr 𝔭) :=
  let ⟨_, e⟩ := exists_leg 𝔭; ⟨e pr ▸ (IsConvex.of_unit (h.dets.unit _)).max .zero, leg_nonneg, sharp_of_leg⟩

theorem of_generic {q : Pair n} (h : ∀ φ, q.det.val φ = 0) : q.chain.z = 0 ∧ ∀ σ, graph q.det σ ≤ 0 := by
  have fin : Graph.IsFinite q.det := by
    have k {c : Grand.Chain (Graph.base n)} (e : c.fieldAnomaly (.mk0 2 two_ne_zero) = 0) : c.z = 0 := by
      simp [Grand.Chain.z, (c.fieldAnomaly_rat (k := 2) (Rat.cast_ofNat 2).symm).symm.trans e]
    exact ⟨k ((Graph.val_anomalyExponent ..).symm.trans (h _)), q.det.fieldMirror_z ▸ k ((Graph.val_fmirror_anomalyExponent ..).symm.trans (h _))⟩
  obtain ⟨Φ, φ, _, -, pos, -, sum⟩ := Graph.exists_theta (n := Graph.base n)
  exact ⟨(Graph.z_eq_of_fieldAnomaly q.first).symm.trans fin.1, fun σ => nonpos_of_mul_nonpos_left
    ((le_hasSum (sum 0 _ q.det_fixed fin) σ fun _ _ => mul_nonneg (Graph.graph_nonneg ..) (pos _).1.le).trans (h _).le) (pos _).1⟩

variable (ρ) in
structure Above : Prop where
  det {p q : P} : b p = b q → (pair p).det = (pair q).det
  pulls : Exact.Pulls ρ
  family (i) : IsFamily fun q => pair (π i (ρ q))

namespace Above
set_option linter.unusedSectionVars false

theorem self (det : ∀ {p q}, b p = b q → (pair p).det = (pair q).det) (h : IsFamily (pair (P := P))) : Above fun x : Twin b => x := by
  refine ⟨det, fun _ => id, fun i => ?_⟩
  have k {j} [HasField j] {c : P → Grand.Chain j} (h : IsChains c) : IsChains fun x : Twin b => c (π i x) := ⟨fun _ => h.1 _, fun φ => Twin.unit (h.2 φ) i,
    h.3.imp fun k ⟨C, l⟩ => ⟨C, fun φ x => (l φ _).trans <| mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun i => majorant (π i x)) (fun _ _ => (majorant_pos _).le) (Finset.mem_univ i))
      (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (l φ (π i x))) (majorant_pos _))⟩⟩
  exact ⟨k h.1, k h.2, h.3.imp fun _ => .imp_right fun h _ => h _⟩

variable (h : Above ρ)
include h

theorem sharp_eq (i) : (sharp fun q => pair (π 0 (ρ q))) = sharp fun q => pair (π i (ρ q)) := Set.ext fun q => by
  simp only [Set.mem_ofPred_eq, ← Graph.z_eq_of_fieldAnomaly (Pair.first _), h.det (Twin.base (ρ q) 0 i)]

theorem maps (i) : MapsTo (sharp fun q => pair (π 0 (ρ q))) (sharp (pair (P := P))) fun q => π i (ρ q) :=
  ⟨fun _ c => h.pulls (Twin.convex c i), fun q => (h.sharp_eq i).le q.2⟩

def grid [NeZero N] (K : FiniteCharts N (pair (P := P))) (i) : Grid (sharp fun q => pair (π 0 (ρ q))) N fun q => pair (π i (ρ q)) :=
  .of K (h.maps i) (h.sharp_eq i) (h.family i)

end Above

variable (S : Square b m) (h : Above fun x : Twin b => x) {U : Set (P → ℝ)} (ind : S.Independent U) (base : ∀ φ, (fun p => (pair p).det.val φ) ∈ U)
include ind base

theorem exists_meet {D : sharp (pair (P := P)) → ℝ} (d : D ∈ (space _).Div) (nn : 0 ≤ D) (tube : ∀ p, 0 < D p → ∃ σ, 0 < graph (pair p.1).det σ)
    (pos : ∃ᶠ p in Graph.Covered.Seen.horizontal P, ∃ m, 0 < D ⟨p, m⟩) (𝔭) :
    letI ν := (isLeg (h.family 0) 𝔭).numbers S.toClosure
    ∃ K : P → ℝ, Graph.IsPoly K ∧ 0 < ν.deg (ν.cl (D ∘ (h.maps 0).map ⊓ D ∘ (h.maps 1).map) * ν.cl (on _ (K ∘ π 0) + on _ (K ∘ π 1)) ^ (4 * (frank n - 1))) := by
  have dim : 2 * (frank n - 1) = m := by have := S.dim; omega
  have du := mem_whole.1 (up_div D)
  have eq (p m) : up D p = D ⟨p, m⟩ := congrFun (on_up d) ⟨p, m⟩
  obtain ⟨⟨H, cH, pos⟩, φ, e⟩ := And.intro (exists_deg_pos du (up_nonneg nn) (pos.mono fun p ⟨m, q⟩ => eq p m ▸ q)) (exists_leg 𝔭)
  obtain ⟨K, poly, pos⟩ := ind du (up_nonneg nn) (fun p z => let ⟨m, k⟩ := of_generic fun φ => z _ (base φ)
      (eq p m).trans ((nn _).antisymm' (not_lt.1 fun q => let ⟨σ, l⟩ := tube _ q; (k σ).not_gt l))) (base φ) cH <| by
    rw [e pair, show leg (pair (P := P)) 𝔭 = Graph.Covered.leg 𝔭 from funext fun p => congrArg (· * _) ((pair p).zFin_det 𝔭), Graph.Covered.Seen.cl_leg,
      mul_smul_comm, smul_mul_assoc, map_smul]
    exact mul_pos (div_pos Graph.GraphBandOrders.step_pos (Nat.cast_pos.2 (Grand.fieldDegree_pos n))) (dim ▸ pos)
  refine ⟨K, poly, ?_⟩
  have z := isLeg (h.family 0) 𝔭
  have dK := Twin.divisor (b := b) poly.convex.isDivisor
  have nef (i) := (z.numbers S.toClosure).cl_nef (H := on _ (K ∘ π i)) ⟨_, Twin.convex poly.convex i, rfl⟩
  rw [show (fun p => (pair p).det.val φ) ∘ π (b := b) 0 ⊔ 0 = _ from e fun x => pair (π 0 x), mul_comm (S.cl _), mul_assoc, mul_assoc, ← mul_assoc (S.cl (_ ⊓ _))] at pos
  change 0 < (z.numbers S.toClosure).deg _ at pos
  rw [← z.deg_pow _ (dK 1), mul_right_comm, ← z.deg_pow _ (dK 0), mul_assoc, ← z.deg_on (u := _ ⊓ _) _ ((Twin.divisor du 0).min (Twin.divisor du 1)),
    show on _ (up D ∘ π 0 ⊓ up D ∘ π 1) = D ∘ (h.maps 0).map ⊓ D ∘ (h.maps 1).map from funext fun _ => congrArg₂ min (eq ..) (eq ..)] at pos
  rw [map_add, show 4 * (frank n - 1) = m + m by omega, pow_add]
  have nn' {x} := (z.numbers S.toClosure).nonneg (x := x) (inf_div ((h.maps 0).div d) ((h.maps 1).div d)) fun _ _ => le_min (nn _) (nn _)
  obtain ⟨⟨x, a, e₀⟩, y, a', e₁⟩ := And.intro (Numbers.exists_sub _ (add_mem (nef 0) (nef 1)) (nef 0) m) (Numbers.exists_sub _ (add_mem (nef 0) (nef 1)) (nef 1) m)
  rw [congrArg₂ (· * ·) e₁ e₀, add_sub_cancel_left, add_sub_cancel_right, add_mul, mul_add (_ ^ m), add_assoc, mul_add, map_add]
  exact add_pos_of_pos_of_nonneg pos (nn' (add_mem (mul_mem (pow_mem (nef 1) _) (mul_mem (nef 1) a)) (mul_mem (mul_mem (nef 0) a') (add_mem (pow_mem (nef 0) _) (mul_mem (nef 1) a)))))

theorem exists_mass_pos [NeZero N] (K : FiniteCharts N (pair (P := P))) (fam : IsFamily (pair (P := P))) (Y : Grand.Shtukas n)
    (num : Graph.Covered.Seen.HasNumbers P Y.numbers) (good : ↑N ∉ 𝔭.asIdeal) {f : Lattices n N → ℝ} (s : f ∈ K.atlas.smooth) (nf : 0 ≤ f) (lives : Lives f) {W c δ}
    (dW : W ∈ (space _).Div) (nW : 0 ≤ W) (c0 : 0 < c) (δ0 : 0 < δ)
    (low : ∀ (x : sharp fun x : Twin b => pair (π 0 x)) z, 0 < leg pair 𝔭 (π 0 x.1) → f z ≠ 0 → δ * graph (pair (π 0 x.1)).det (spot z) ≤ W x) :
    ∃ l, 0 < ((isLeg (h.family 0) 𝔭).numbers S.toClosure).mass (h.grid K 0) (h.grid K 1) W c l l f f := by
  obtain ⟨l, y, wy, often⟩ := exists_label K (fun _ => id) Y num s lives
  obtain ⟨⟨V, v, A, cA, eA⟩, V', v', aff⟩ := And.intro (exists_concave K (K.net.chart l) y) (exists_affine K (K.net.chart l) y)
  obtain ⟨ε, ε0, wy⟩ := exists_between wy
  obtain ⟨w, one, supp⟩ := Weight.exists_bump y (inter_mem (inter_mem v v') ((Weight.continuous _).continuousAt.eventually_const_lt wy))
  let ϖ := K.patch (K.net.chart l)
  have big {p} (e : 0 < ϖ.e p) (ne : w (ϖ.label p) ≠ 0) : ε < (K.net.part l * f) (K.point (K.net.chart l) p) :=
    lt_of_lt_of_eq ((supp _).2 ne).2 (Atlas.weight_eq (A := K.atlas) (K.net.part_smooth l s) e)
  have de := ϖ.isLabel.div
  have dw := ϖ.isLabel.weigh_div w de (.of_le ϖ.isLabel.nonneg le_rfl)
  obtain ⟨D, dD, nD, lD, pD⟩ : ∃ D ∈ (space _).Div, 0 ≤ D ∧ D ≤ ϖ.e ∧ ∀ p, 0 < D p ↔ 0 < ϖ.e p ∧ 1 < w (ϖ.label p) :=
    ⟨ϖ.e ⊓ ((weigh ϖ.label w ϖ.e - ϖ.e) ⊔ 0), by divisor, le_inf ϖ.isLabel.nonneg le_sup_right, inf_le_left, by simp +contextual [weigh]⟩
  obtain ⟨H, poly, pos⟩ := exists_meet S h ind base dD nD
    (fun p q => ⟨_, (Grand.Chain.fibreWeight_nonneg ..).trans_lt ((isSpecial fam ϖ.two_le good).fibre.lt_graph K ((pD p).1 q).1)⟩)
    ((often _ (w.continuous.continuousAt.eventually_const_lt one)).mono fun p => .imp fun _ => (pD _).2) 𝔭
  obtain ⟨_, ⟨_, B, -, cB, eB⟩, lB⟩ := aff.poly poly
  generalize (isLeg (h.family 0) 𝔭).numbers S.toClosure = ν at pos ⊢
  let G := h.grid K
  let u := ((G 0).patch l).e ⊓ ((G 1).patch l).e
  let ω (i) (x) := w.clip (((G i).patch l).label x)
  have du : u ∈ (space _).Div := inf_div ((G 0).patch l).isLabel.div ((G 1).patch l).isLabel.div
  have nu : 0 ≤ u := le_inf ((G 0).patch l).isLabel.nonneg ((G 1).patch l).isLabel.nonneg
  have nω (i x) : 0 ≤ ω i x := le_max_of_le_right (le_min zero_le_one (supp _).1)
  have mv : ν.Moves u (ω 0 * ω 1) := ((ν.moves ((G 0).patch l).isLabel _ w.abs_clip_apply_le_one).mono inf_le_left).mul ((ν.moves ((G 1).patch l).isLabel _ w.abs_clip_apply_le_one).mono inf_le_right)
  have dv := mv.div du (.of_le nu le_rfl)
  have at' {x} (ne : (ω 0 * ω 1 * u) x ≠ 0) : ∀ i, 0 < ϖ.e ((h.maps i).map x) ∧ w (ϖ.label ((h.maps i).map x)) ≠ 0 :=
    have k {y} : w.clip y ≠ 0 → w y ≠ 0 := mt (by simp [Weight.clip_apply, ·])
    have q := lt_min_iff.1 ((nu x).lt_of_ne' (right_ne_zero_of_mul ne)); have r := mul_ne_zero_iff.1 (left_ne_zero_of_mul ne)
    Fin.forall_fin_two.2 ⟨⟨q.1, k r.1⟩, q.2, k r.2⟩
  have cL := (space _).sup_mem ((h.maps 0).convex cA) ((h.maps 1).convex cA)
  have tent {x} (ne : (ω 0 * ω 1 * u) x ≠ 0) : u x = -(A ∘ (h.maps 0).map ⊔ A ∘ (h.maps 1).map) x :=
    have k (i) := neg_eq_iff_eq_neg.1 (eA ⟨K.net.part_core l f (ε0.trans (big (at' ne i).1 (at' ne i).2)).ne', (at' ne i).1, ((supp _).2 (at' ne i).2).1.1⟩)
    (congrArg₂ min (k 0) (k 1)).trans (min_neg_neg ..)
  have both {H : P → ℝ} (c : IsConvex H) : on _ (H ∘ π 0) + on _ (H ∘ π 1) ∈ (space (sharp fun x : Twin b => pair (π 0 x))).Convex :=
    ⟨_, (Twin.convex c 0).add (Twin.convex c 1), rfl⟩
  have vol : 0 < ν.vol (G 0) (G 1) l l (ω 0 * ω 1 * u) := by
    rw [ν.vol_eq _ _ l l dv cL fun _ _ => tent]
    refine mv.rees du nu (fun x => mul_nonneg (nω 0 x) (nω 1 x)) cL (both poly.convex) (both cB) (fun x _ a b => ⟨tent (mul_ne_zero a b.ne'), ?_⟩)
      (pos.trans_le (ν.mono (inf_div ((h.maps 0).div dD) ((h.maps 1).div dD)) dv (fun x _ => ?_) (pow_mem (ν.cl_nef (both poly.convex)) _)))
    · have k (i) : H (π i x.1) ≤ -B (π i x.1) :=
        have m : π i x.1 ∈ Subtype.val '' {p | 0 < ϖ.e p ∧ ϖ.label p ∈ V'} := ⟨_, (at' (mul_ne_zero a b.ne') i).imp_right fun ne => ((supp _).2 ne).1.2, rfl⟩
        (lB _ m).trans_eq (eB _ m).2
      change H (π 0 x.1) + H (π 1 x.1) + (B (π 0 x.1) + B (π 1 x.1)) ≤ 0
      linarith [k 0, k 1]
    obtain q | q := le_or_gt ((D ∘ (h.maps 0).map ⊓ D ∘ (h.maps 1).map) x) 0
    · exact q.trans (mul_nonneg (mul_nonneg (nω 0 x) (nω 1 x)) (nu x))
    have k {i} (q : 0 < D ((h.maps i).map x)) : ω i x = 1 := (congrArg (max (-1)) (min_eq_left ((pD _).1 q).2.le)).trans (by simp)
    rw [Pi.mul_apply, Pi.mul_apply, k (lt_min_iff.1 q).1, k (lt_min_iff.1 q).2, one_mul, one_mul]
    exact min_le_min (lD _) (lD _)
  have below {e} (l : u ≤ e) : Below ((ε * (ε * min δ c)) • (ω 0 * ω 1 * u)) e := 
    .trans ⟨|ε * (ε * min δ c)|, abs_nonneg _, fun _ => (abs_mul ..).le⟩ ((mv.below (.of_le nu l)).mono fun _ => (abs_abs _).le)
  refine ⟨l, lt_of_lt_of_le (by rw [map_smul, smul_eq_mul]; positivity) (ν.vol_le_mass (G 0) (G 1) l l dW nW c0.le (fun o => (s o).imp fun _ k _ => k _)
    (fun o => (s o).imp fun _ k _ => k _) (Submodule.smul_mem _ (ε * (ε * min δ c)) dv) (below inf_le_left) (below inf_le_right) fun x q => ?_)⟩
  have := nω 0 x; have := nω 1 x; have : 0 ≤ u x := nu x
  have nn (i) : 0 ≤ (G i).value l f x := mul_nonneg (part_nonneg ..) (nf _)
  refine ⟨by change 0 ≤ _ * (ω 0 x * ω 1 x * u x); positivity, ?_⟩
  by_cases ne : (ω 0 * ω 1 * u) x = 0
  · exact (mul_eq_zero_of_right _ ne).trans_le (mul_nonneg (nn 0) (mul_nonneg (nn 1)
      (le_min (le_min (nW x) (mul_nonneg c0.le (ϖ.isLabel.nonneg _))) (mul_nonneg c0.le (ϖ.isLabel.nonneg _)))))
  have k (i) : ε < (G i).value l f x := big (at' ne i).1 (at' ne i).2
  have s₀ : f ∈ (G 0).K.atlas.smooth := fun o => (s o).imp fun _ k _ => k _
  obtain ⟨-, main, z, fz, eq⟩ := (G 0).tube l good s₀ (p := x) q (at' ne 0).1 ((Atlas.weight_eq ((G 0).net.part_smooth l s₀) (p := x) (at' ne 0).1).trans_ne (ε0.trans (k 0)).ne')
  have le : min δ c * u x ≤ (W ⊓ c • ((G 0).patch l).e ⊓ c • ((G 1).patch l).e) x := le_min (le_min
    ((mul_le_mul (min_le_left ..) (inf_le_left.trans ((le_add_of_nonneg_right main).trans_eq eq)) this δ0.le).trans (low x z q fz))
      (mul_le_mul (min_le_right ..) inf_le_left this c0.le)) (mul_le_mul (min_le_right ..) inf_le_right this c0.le)
  refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left this (le_of_abs_le (mv.le x))) (by positivity)).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul (k 0).le (mul_le_mul (k 1).le le (by positivity) (nn 1)) (by positivity) (nn 0)

end FormsAsCovers.Summit.Near.Volume
