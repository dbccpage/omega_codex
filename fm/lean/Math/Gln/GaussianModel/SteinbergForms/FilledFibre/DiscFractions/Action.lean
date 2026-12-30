import Gln.GaussianModel.SteinbergForms.FilledFibre.DiscFractions.FrameProducts

noncomputable section
namespace SteinbergForms.Filling.Limit
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology MeasureTheory MulOpposite Set Stage
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep IsProj power)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt)
open Divisor (deg Ample)
open scoped Pointwise NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L L' : Setting K (m + 1) Γ G} {P : Outline} {D E : Divisor (m + 1)} {W : Finset (Wall (m + 1))}

theorem isRel_low {φ ψ : L.Fun} {T : Set Site} (l : L.sites ⊆ T) (o : φ.On T) (p : ψ.On T) (Z Y) : IsRel T fun t (a c : Bop K) => Cells.Low (op a • φ - op c • ψ) Z Y t := by
  refine ⟨fun _ => by simpa using .zero, fun h k => by simpa [add_smul, add_sub_add_comm] using h.add k,
    fun h d e => by simpa [mul_smul, smul_sub] using le_smul h d fun _ _ => e.trans_eq (add_comm ..), fun {_ _ _ _ _ c} h d k e => ?_⟩
  have := h.left (k.mono (compl_subset_compl.2 l))
  rw [← union_eq_left.2 l] at k
  simp only [_root_.map_sub, _root_.map_smul, o.left_eq k, p.left_eq k, smul_smul] at this
  exact this.mono inter_subset_left le_rfl fun _ _ => by grw [deep_iff_nnnorm_le_power.1 d, mul_comm, ← Leaf.pw_add, ← e]

theorem _root_.SteinbergForms.Filling.Stage.SectionFractionData.frac_power {b : Back L} {A S} {D : Cells.Discs S} {T Z g e Y ρ δ ε} (M : SectionFractionData b A D T Z g e Y ρ δ ε) (u x r φ) :
    M.frac u x (op (power K r).1 • φ) = M.frac u x φ * (power K r).1 := by
  rw [← φ.exists_on.choose_spec.2.left_eq (Bop.on_power ..), ← M.mul_frac (Bop.on_power ..), ((Bop.on_power ∅ r).central _).eq]

namespace Spec
variable (s : Spec m P) (b : Back L) (v : Norm m)

theorem eventually_acts (two : 2 ≤ m) (hG : L'.toG = L.toG) (hS : L'.toSL = L.toSL) (w : E.support ⊆ s.walls) (w' : s.walls ⊆ W) (w'' : D.support ⊆ W)
    (a : Ample (D + E)) (θ : ℝ) : ∀ᶠ d in s.designs G, ∀ᶠ q in atTop, ∀ᶠ X in lists L' (P.vertex v) {P.frameCircle q}, (∀ j, X.piece j ⊆ P.zone W s.size) →
      ∀ᶠ Q in atTop, ∀ {T Z e} (t : DiscFractionData b s d q Q T Z e) (R : Rig P X T e (D + E)) {φ : L.Fun} {S : L'.Fun} {u : Bop K}, L'.sites ⊆ R.sites →
        (T \ R.sites).Infinite → e.On R.sites → P.Sharp v q Q s.walls E 0 e φ → φ.On T → P.Sharp v q Q W D 0 e S → S.On T → u.On Tᶜ → Deep 0 u →
        ∀ Q', ∃ (S' : L'.Fun) (y : Bop K), P.Sharp v q Q' W (D + E) (-4) e S' ∧ Deep 0 y ∧ (1 - y).rank ≤ 2 * s.err * (∑ j, R.block j).rank ∧
          ∀ x : G × Pt (m + 1), x.2 ∈ P.zone W s.size → x.2.base ∈ P.disc q → ∃ c : Bop K, c.On Tᶜ ∧ Deep 0 c ∧ (1 - c).rank ≤ 3 * s.err ∧
            Cells.Low (op (c * (t.fractionData.frac u x φ * y)) • S - L'.left c S') (x.1 • d.leaves)
              {z | Cells.apart x.2 z ≤ d.modulus ∧ z.base ∈ P.disc q} θ := by
  wlog eq : s.walls = W generalizing s
  · refine (this { s with walls := W } (w.trans w') subset_rfl rfl).mono fun d h => h.mono fun q h => h.mono fun X h k => (h k).mono ?_
    intro Q h T Z e t R φ S u a b c n o p r i j Q'
    obtain ⟨S', y, a, b, c, h⟩ := h (t.restrict w' le_rfl) R a b c (n.mono w' le_rfl) o p r i j Q'
    exact ⟨S', y, a, b, c, fun x i => t.frac_restrict w' le_rfl i u φ ▸ h x i⟩
  subst eq
  have ps := P.slack_pos; have := s.le_loss; have := s.loss_le; have := s.err_le
  have wF : (D + E).support ⊆ s.walls := by classical exact Finsupp.support_add.trans (Finset.union_subset w'' w)
  obtain ⟨H, hD, hE⟩ := ((Outline.eventually_le (P.slow_weight v w'' s.size)).and (Outline.eventually_le (P.slow_weight v w s.size))).exists
  obtain ⟨B, nD, nF, nE⟩ := ((P.eventually_nice L' v D H).and ((P.eventually_nice L' v (D + E) (2 * H)).and (P.eventually_nice L v E H))).exists
  obtain ⟨_, pair, pos⟩ := ((s.eventually_pair v (Classical.ofNonempty : Back L') b two hG.symm hS.symm a (hasPoles wF)).and self_mem_nhdsWithin).exists
  filter_upwards [pair (hasPoles w'') (hasPoles w) (le_add_of_nonneg_right (Divisor.std_nonneg fun _ => le_of_lt pos)) B (θ + 2 * H + 1 + 3 * s.loss),
    s.eventually_small univ_mem one_pos, s.eventually_read b v w] with d pair ⟨_, _, nU, _, pρ, _⟩ read
  refine pair.mono fun q pair => ?_
  filter_upwards [pair, eventually_fine nU pρ, P.eventually_level L' v q D, P.eventually_level L' v q E, P.eventually_frame L' v two a q] with X pair fine eD eE frame sub
  obtain ⟨j₀, -⟩ := Finset.nonempty_of_sum_ne_zero ((X.sum_share 1).trans_ne (by simp))
  have mem (j) : X.piece j ⊆ s.set q := fun z i => ⟨sub j i, (eD j j z i).1⟩
  replace hD := abs_le.1 (hD _ (sub j₀ (X.point_mem j₀).2)); replace hE := abs_le.1 (hE _ (sub j₀ (X.point_mem j₀).2))
  filter_upwards [pair mem fine, read, eventually_ge_atTop s.size] with Q pair read big T Z e t R φ S u s₁ s₂ oe hφ oφ hs oS ou du Q'
  obtain ⟨χ, hχ, oχ, fills⟩ := frame R j₀ (max Q Q') s₁ .rfl R.subset t.fractionData.fractionConstruction.left s₂ oe
  replace eD := eD j₀; replace eE := eE j₀; rw [P.weight_add] at fills
  generalize P.weight v (X.point j₀).2 D = x at *; generalize P.weight v (X.point j₀).2 E = y at *
  have sT := s₁.trans R.subset; have dj := t.fractionData.fractionConstruction.disjoint
  have o₁ := oS.smul (Bop.on_power _ x); have o₂ := oφ.smul (Bop.on_power _ (y + P.slack))
  have o₃ := (oχ.smul (Bop.on_power _ x)).smul (Bop.on_power _ (y + P.slack))
  let M := R.nearPointReadingsOfPieces mem fine
  have on {φ : L'.Fun} (o : φ.On T) : (M.reading φ).jets.On T := .sum fun j _ => M.on_read j o
  obtain ⟨A, z, dA, dz, rz, h⟩ := t.fractionData.fractionConstruction.exists_action (θ := θ + 2 * H + 1) (m := (t.fractionData.cell · |>.core))
    (fun x => isRel_low sT o₁ o₃ (x.1 • d.leaves) {z | Cells.apart x.2 z ≤ d.modulus ∧ z.base ∈ P.disc q})
    (M.valid o₁ dj le_rfl fun j => R.deep j ((hs.smul (.power x) le_rfl).le.mono (subset_univ _) ((sub j).trans (P.zone_mono big)) fun z i => by
      simp [(eD j z i).2, P.rise_eq (eD j z i).1])) (on o₁)
    ⟨(on o₃).mono dj.subset_compl_right, M.sum_mul _, by
      have := (∑ j, R.block j).rank_nonneg
      dsimp only [M]; grw [← s.le_err, ← fills, ← R.read_apply]
      simp only [_root_.map_smul, op_smul_eq_mul, count_mul_power]; exact sub_le_sub_left (Bop.count_mono _ (by linarith)) _⟩
    s.err_pos.le ou du (fun x => t.fractionData.fractionConstruction.off (t.fractionData.on_read o₂ .rfl x)) (t.fractionData.jets_read (hφ.smul (.power _) le_rfl).cut)
    (fun j => (read t (hφ.smul (.power _) le_rfl).le _).mono (by simp [M, (eE j _ (X.point_mem j).2).2]))
    (fun x => t.fractionData.fractionConstruction.off ((t.fractionData.cell x).on_core.mono t.fractionData.subset.2)) t.fractionData.rank_margin fun u z du dz eq p =>
      (pair t R sT (nD (hs.smul (.power x) le_rfl) (by linarith)) (nF (((hχ.mono wF (le_max_left ..)).smul (.power x) le_rfl).smul (.power (y + P.slack)) le_rfl) (by linarith))
        (nE (hφ.smul (.power (y + P.slack)) le_rfl) (by linarith)) o₁ o₃ o₂ u z du dz eq p).1
  refine ⟨op A • χ, z, (hχ.mono wF (le_max_right ..)).smul dA, dz, rz, fun p i j => ?_⟩
  obtain ⟨c, oc, dc, rc, h⟩ := h (p.1, ⟨p.2, i, j⟩)
  refine ⟨c, oc, dc, rc, low_unscale (c := x) (low_unscale (c := y + P.slack) (t := θ + 2 * H + 1) ?_ le_rfl) (by linarith)⟩
  have cen (r) (a : Bop K) := (Bop.on_power ∅ r).central a
  rw [← t.fractionData.frac_eq (x := p) ⟨i, j⟩, SectionFractionData.frac_power] at h
  rw [_root_.map_smul, oχ.left_eq ((union_eq_left.2 sT).symm ▸ oc)]
  simpa only [smul_sub, smul_smul, ← op_mul, mul_assoc, (cen _ z).eq, (cen _ z).left_comm, (cen _ A).eq, (cen _ A).left_comm, (cen _ c).left_comm,
    (cen _ (t.fractionData.frac u p φ)).left_comm] using h

end Spec
end SteinbergForms.Filling.Limit
