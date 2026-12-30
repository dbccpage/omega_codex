import Gln.GaussianModel.SteinbergForms.FilledFibre.DiscFractions.FactorExchange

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

namespace Spec
variable (s : Spec m P) (b : Back L) (v : Norm m)

set_option maxHeartbeats 1000000 in
theorem eventually_bounds (two : 2 ≤ m) {α : Type} [Fintype α] {D E : α → Divisor (m + 1)} {θ : α → ℝ} {Θ : ℝ}
    (h : ∀ a, (D a).support ⊆ s.walls ∧ (E a).support ⊆ s.walls ∧ Ample (D a) ∧ Ample (E a) ∧ 0 < θ a ∧ θ a + 4 ≤ Θ) (pos : 1 ≤ Θ) {N : ℕ} (pN : 0 < N) :
    ∀ᶠ d in s.designs G, ∀ᶠ q in atTop, ∀ᶠ X in lists L (P.vertex v) {P.frameCircle q}, (∀ j, X.piece j ⊆ P.zone s.walls s.size) → ∀ᶠ Q in atTop,
      ∀ {T Z e} (t : DiscFractionData b s d q Q T Z e) (R : ∀ a, Rig P X T e (D a)) (R' : ∀ a, Rig P X T e (E a)) (R'' : ∀ a, Rig P X T e (D a + E a))
        (M : α → Probes L s d q T) {φ : α → L.Fun} {y : α → Bop K} {S U Ω : Set Site} {ρ : ℝ} (j₀ : X.J), L.sites ⊆ S → S ⊆ T → (T \ S).Infinite → e.On S →
        (∀ a, (R a).sites ⊆ S ∧ (R' a).sites ⊆ S ∧ (R'' a).sites ⊆ S) → U.Countable → T ∪ Z ⊆ U → (Ω \ U).Infinite → 0 < ρ →
        (∀ a, (∑ j, (R a).block j).rank ≤ ρ ∧ (∑ j, (R' a).block j).rank ≤ ρ ∧ (∑ j, (R'' a).block j).rank ≤ ρ ∧ (∑ j, (M a).block j).rank ≤ ρ) →
        (∀ a, P.Sharp v q Q s.walls (D a) 0 e (φ a) ∧ (φ a).On T ∧ (y a).On (U \ Z) ∧ Deep 0 (y a) ∧
          ∀ j, P.weight v ((M a).pt j).2 (D a) ≤ P.weight v (X.point j₀).2 (D a) + P.slack) →
        ∃ u : Bop K, (u.On Tᶜ ∧ u.On (U ∪ Ω) ∧ Deep 0 u) ∧ ∀ a,
          let τ := θ a - P.weight v (X.point j₀).2 (D a)
          let l := fun j => (t.fractionData.frac u (X.point j) (op (y a) • φ a)).len τ
          ((∑ j, (M a).read j (φ a)) * y a).len τ ≤ ∑ j, ((R a).block j).rank * l j + (3 * Fintype.card α / N + 18 * s.err) * Θ * ρ ∧
          ∃ (ψ : L.Fun) (r : Fin N → Bop K), P.Sharp v q Q s.walls (E a) 0 e ψ ∧ ψ.On T ∧ (∀ i, (r i).On (Z ∪ Ω \ U) ∧ Deep 0 (r i)) ∧
            ∑ j, ((R' a).block j).rank * l j ≤ len (Finset.univ.sup fun i =>
              (mix (R'' a).block (fun j => t.fractionData.frac (r i) (X.point j) ψ) * ((R'' a).read (φ a) * y a)).lattice)
              (ball (τ - P.weight v (X.point j₀).2 (E a))) + 18 * s.err * Θ * ρ := by
  classical
  choose wD wE aD aE pθ lθ using h
  have := s.loss_le; have := s.err_le; have := s.le_loss; have ps := P.slack_pos; have pe := s.err_pos
  have wF (a) : (D a + E a).support ⊆ s.walls := Finsupp.support_add.trans (Finset.union_subset (wD a) (wE a))
  have aF (a) : Ample (D a + E a) := fun k => by simpa using add_pos (aD a k) (aE a k)
  obtain ⟨H, hH⟩ := (eventually_all.2 fun a => (Outline.eventually_le (P.slow_weight v (wD a) s.size)).and (Outline.eventually_le (P.slow_weight v (wE a) s.size))).exists
  obtain ⟨w, pair, pw : 0 < w⟩ := ((eventually_all.2 fun a => (s.eventually_pair v b b two rfl rfl (aD a) (hasPoles (wD a))).and
    (s.eventually_pair v b b two rfl rfl (aF a) (hasPoles (wF a)))).and self_mem_nhdsWithin).exists
  obtain ⟨C, wide⟩ := P.exists_wider (L := L) pw
  obtain ⟨B, lB, nice⟩ := ((eventually_ge_atTop C).and (eventually_all.2 fun a =>
    (P.eventually_nice L v (D a) H).and ((P.eventually_nice L v (E a) H).and (P.eventually_nice L v (D a + E a) (2 * H))))).exists
  filter_upwards [eventually_all.2 fun a => (pair a).1 (hasPoles_std _) (hasPoles (wD a)) (add_comm ..).le B Θ,
    eventually_all.2 fun a => (pair a).2 (hasPoles (wD a)) (hasPoles (wE a)) (le_add_of_nonneg_right (Divisor.std_nonneg fun _ => pw.le)) B Θ,
    eventually_all.2 (s.eventually_integral b v <| wD ·), eventually_all.2 (s.eventually_integral b v <| wE ·), eventually_all.2 (s.eventually_read b v <| wD ·),
    eventually_all.2 (s.eventually_read b v <| wF ·), s.eventually_narrow b, s.of_width (Ioc_mem_nhdsGT pw), s.of_count (eventually_ge_atTop N),
    s.eventually_small univ_mem one_pos] with d lo hi iD iE rD rF nar width count ⟨_, _, nU, _, pm, _⟩
  clear pair
  filter_upwards [eventually_all.2 lo, eventually_all.2 hi] with q lo hi
  filter_upwards [eventually_all.2 lo, eventually_all.2 hi, eventually_fine nU pm, P.eventually_level L v q 0, eventually_all.2 (P.eventually_level L v q <| D ·),
    eventually_all.2 (P.eventually_level L v q <| E ·), eventually_all.2 fun a => P.eventually_frame L v two (aD a) q,
    eventually_all.2 fun a => P.eventually_frame L v two (aE a) q, eventually_all.2 fun a => P.eventually_frame L v two (aF a) q] with X lo hi fine base eD eE fD fE fF sub
  have mem (j) : X.piece j ⊆ s.set q := fun z i => ⟨sub j i, (base j j z i).1⟩
  filter_upwards [eventually_all.2 (lo · mem fine), eventually_all.2 (hi · mem fine), eventually_all.2 iD, eventually_all.2 iE, eventually_all.2 rD, eventually_all.2 rF, nar]
    with Q lo hi iD iE rD rF nar T Z e t R R' R'' M φ y S U Ω ρ j₀ s₁ s₂ s₃ oe sR cU sU room pρ rk h
  choose hφ oφ oy dy hM using h
  have cT := t.fractionData.fractionConstruction.left; have sT := s₁.trans s₂; have TU := subset_union_left.trans sU
  choose χ hχ oχ fχ using fun a => fD a (R a) j₀ Q s₁ (sR a).1 s₂ cT s₃ oe
  choose ψ hψ oψ fψ using fun a => fE a (R' a) j₀ Q s₁ (sR a).2.1 s₂ cT s₃ oe
  choose ξ hξ oξ fξ using fun a => fF a (R'' a) j₀ Q s₁ (sR a).2.2 s₂ cT s₃ oe
  replace hχ (a) := (hχ a).mono (wD a) le_rfl; replace hψ (a) := (hψ a).mono (wE a) le_rfl; replace hξ (a) := (hξ a).mono (wF a) le_rfl
  replace eD (a j) := (eD a j₀ j _ (X.point_mem j).2).2; replace eE (a j) := (eE a j₀ j _ (X.point_mem j).2).2
  replace hH (a) := And.intro (neg_le_of_abs_le ((hH a).1 _ (sub j₀ (X.point_mem j₀).2))) (neg_le_of_abs_le ((hH a).2 _ (sub j₀ (X.point_mem j₀).2)))
  simp only [P.weight_add] at fξ
  obtain ⟨x, ex⟩ : ∃ x : α → ℝ, ∀ a, P.weight v (X.point j₀).2 (D a) = x a - 2 * P.slack := ⟨fun _ => _, fun _ => (add_sub_cancel_right ..).symm⟩
  obtain ⟨z, ez⟩ : ∃ x : α → ℝ, ∀ a, P.weight v (X.point j₀).2 (E a) = x a - P.slack := ⟨fun _ => _, fun _ => (add_sub_cancel_right ..).symm⟩
  simp only [ex, ez] at fχ fψ fξ eD eE hH hM ⊢
  have ID (a) {F} (R : Rig P X T e F) := iD a t (R.nearPointReadingsOfPieces mem fine) (h := x a) (hφ a) (oφ a) fun j => by dsimp only; linarith [eD a j]
  have IE (a) {F} (R : Rig P X T e F) := iE a t (R.nearPointReadingsOfPieces mem fine) (h := z a) (hψ a) (oψ a) fun j => by dsimp only; linarith [eE a j]
  have IM (a) := iD a t (M a) (h := x a) (hφ a) (oφ a) fun j => by linarith [hM a j]
  have IN (M : Probes L s d q T) : t.Integral M (op (power K P.slack).1 • t.fractionData.narrow) := ⟨t.fractionData.on_narrow.smul (Bop.on_power ..), (t.narrow.smul (.power _)).cut,
    fun j => by simpa using (nar t M j).mul (θ := 0) (.power P.slack), fun j => by
      simpa [DiscFractionData.read] using ((t.fractionData.fractionConstruction.plain.deep_frame (M.pt j)).perm t.swap⁻¹).mul (θ := 0) (.power P.slack)⟩
  have LO (a) : t.Swaps (M a) ((R a).nearPointReadingsOfPieces mem fine) Θ ρ _ _ (op (power K (x a + P.slack)).1 • χ a) :=
    have n := (hχ a).smul (.power (x a + P.slack)) le_rfl; have o := (oχ a).smul (Bop.on_power _ (x a + P.slack))
    ⟨⟨(rk a).2.2.2, (rk a).1⟩, ⟨IN _, IN _⟩, ⟨IM a, ID a _⟩, o, (R a).fills s (rk a).1 (fχ a), fun j => ⟨(rD a t n.le _).mono (by linarith [hM a j]), nar t _ j⟩,
      fun u w i j k p => (lo a t (R a) sT (((wide _ width t.narrow).smul (.power _)).mono subset_rfl (by linarith) fun _ _ => by linarith) ((nice a).1 n (by linarith [(hH a).1]))
        ((nice a).1 ((hφ a).smul (.power _) le_rfl) (by linarith [(hH a).1])) (IN (M a)).on o (IM a).on u w i j k p).2 t⟩
  have HI (a) : t.Swaps ((R' a).nearPointReadingsOfPieces mem fine) ((R'' a).nearPointReadingsOfPieces mem fine) Θ ρ _ _ (op (power K (x a + z a)).1 • ξ a) :=
    have n := (hξ a).smul (.power (x a + z a)) le_rfl; have o := (oξ a).smul (Bop.on_power _ (x a + z a))
    ⟨⟨(rk a).2.1, (rk a).2.2.1⟩, ⟨ID a _, ID a _⟩, ⟨IE a _, IE a _⟩, o, (R'' a).fills s (rk a).2.2.1 (fξ a),
      fun j => ⟨(rF a t n.le _).mono (by dsimp only; linarith [eD a j, eE a j, P.weight_add v (X.point j).2 (D a) (E a)]), nar t _ j⟩,
      fun u w i j k p => (hi a t (R'' a) sT ((nice a).1 ((hφ a).smul (.power _) le_rfl) (by linarith [(hH a).1])) ((nice a).2.2 n (by linarith [(hH a).1, (hH a).2]))
        ((nice a).2.1 ((hψ a).smul (.power _) le_rfl) (by linarith [(hH a).2])) (IM a).on o (IE a (R a)).on u w i j k p).2 t⟩
  clear lo hi iD iE rD rF nar nice fD fE fF
  have off (a) : (y a).On Zᶜ := (oy a).mono fun _ => And.right
  have on (a p) := (t.fractionData.on_read ((IM a).on.mono (TU.trans subset_union_left)) TU p).mul ((oy a).mono sdiff_subset)
  have err : 0 ≤ e.rank * t.fractionData.rank * (s.err * Θ * ρ) := by have := t.fractionData.rank_pos; have := e.rank_nonneg; positivity
  obtain ⟨u, r, hu, hr, lo, hi⟩ := (t.fractionData.fractionConstruction.comap id (show s.err ≤ 4 / 3 * s.err by linarith)).exists_sample (Θ := Θ) (η := 3 * Fintype.card α / N + s.err)
    (θ := (θ · + 2 * P.slack)) (θ' := (θ · + 2 * P.slack)) (e := fun a => t.read (op (power K (z a)).1 • ψ a))
    (l := fun a => (((R'' a).nearPointReadingsOfPieces mem fine).reading (op (power K (x a)).1 • φ a)).mul (y a))
    (m := fun a => ((R' a).nearPointReadingsOfPieces mem fine).reading (op (power K (z a)).1 • ψ a)) (l' := fun a => ((R a).nearPointReadingsOfPieces mem fine).reading (op (power K (x a)).1 • φ a)) cU sU room
    (fun a => ⟨((Bop.On.sum fun j _ => ((R'' a).nearPointReadingsOfPieces mem fine).on_read j (IM a).on).mono TU).mul ((oy a).mono sdiff_subset),
      fun p => ⟨on a p, (t.fractionData.on_read (IE a (R a)).on .rfl p).mono TU⟩⟩) on
    (fun a => ⟨((ID a _).valid (rk a).2.2.1).mul (off a) (dy a), (IE a (R'' a)).cells 0, (IE a _).valid (rk a).2.1, ((ID a (R' a)).cells 0).mul_right (off a) (dy a),
      .sum fun j _ => ((R' a).nearPointReadingsOfPieces mem fine).on_read j (IE a (R a)).on, ((R' a).fills s (r := z a) (rk a).2.1 (fψ a)).trans (by nlinarith), fun c _ i => by
        have := (HI a).len_le (θ := θ a + 2 * P.slack) (by linarith [pθ a]) (by linarith [lθ a]) ((dy a).mul (θ := 0) i)
        simp only [BlockJetReading.times, smul_mul', ← mix_mul, mul_assoc, ((Bop.On.sum fun j _ => ((R' a).nearPointReadingsOfPieces mem fine).on_read j (IE a (R a)).on).commute
          (t.fractionData.fractionConstruction.off_copy (off a)) disjoint_compl_right).left_comm] at this ⊢
        exact this.trans (add_le_add le_rfl (by linarith))⟩)
    (fun a => ⟨(ID a _).valid (rk a).1, ((ID a (R a)).cells 0).mul_right (off a) (dy a), ((IM a).valid (rk a).2.2.2).int.mul (θ := 0) (dy a), fun c o i => by
      simpa only [mul_assoc] using ((LO a).le_total (θ := θ a + 2 * P.slack) (by linarith [pθ a]) (by linarith [lθ a]) ((off a).mul o) ((dy a).mul (θ := 0) i)).trans
        (add_le_add le_rfl (show _ ≤ e.rank * t.fractionData.rank * (6 * (4 / 3 * s.err) * Θ * ρ) by linarith))⟩)
    (fun a => ⟨by linarith [pθ a], by linarith [lθ a]⟩) (fun a => ⟨by linarith [pθ a], by linarith [lθ a]⟩)
    (by rw [mul_add (N : ℝ), mul_div_cancel₀ _ (by positivity)]; exact lt_add_of_le_of_pos (by rw [mul_comm]; gcongr; linarith) (by positivity)) (count.trans t.count_le)
    (by positivity) pρ (by positivity) (by nlinarith)
  have eq (u φ j) : (t.fractionData.fractionConstruction.comap id (show s.err ≤ 4 / 3 * s.err by linarith)).frac u ((X.point j).1, ⟨_, mem j (X.point_mem j).2⟩)
      ((t.fractionData.cell ((X.point j).1, ⟨_, mem j (X.point_mem j).2⟩)).read φ) = t.fractionData.frac u (X.point j) φ := (t.fractionData.frac_eq (mem j (X.point_mem j).2) u φ).symm
  have cen (r) (a : Bop K) := (Bop.on_power ∅ r).central a
  have mul (a p) : (t.fractionData.cell p).read (op (power K (x a)).1 • φ a) * y a = (t.fractionData.cell p).read (op (power K (x a)).1 • op (y a) • φ a) := by simp [(cen _ _).right_comm]
  have : 0 ≤ s.err * Θ * ρ := by positivity
  refine ⟨u, hu, fun a => ⟨?_, ψ a, r, hψ a, oψ a, hr, ?_⟩⟩
  · replace lo := lo a
    simp only [BlockJetReading.total, total, mul, eq, SectionFractionData.frac_power] at lo
    simp only [_root_.map_smul, op_smul_eq_mul, ← Finset.sum_mul, (cen _ (y a)).right_comm, len_mul_power, sub_sub_eq_add_sub] at lo ⊢
    linarith
  replace hi := hi a
  simp only [BlockJetReading.total, BlockJetReading.times, total, mul, eq, SectionFractionData.frac_power] at hi
  simp only [_root_.map_smul, op_smul_eq_mul, ← Finset.sum_mul, ← mix_mul, (cen _ (y a)).right_comm, len_mul_power, sub_sub_eq_add_sub, ← Rig.read_apply,
    (cen (z a) ((R'' a).read _)).right_comm, ← mul_assoc, lattice_mul_power, ← Hom.map_finsetSup] at hi ⊢
  refine hi.trans (add_le_add (len_twists_le ?_) ?_) <;> linarith

end Spec
end SteinbergForms.Filling.Limit
