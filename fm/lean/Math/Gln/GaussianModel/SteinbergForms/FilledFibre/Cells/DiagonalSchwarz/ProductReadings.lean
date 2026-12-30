import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.DiagonalSchwarz.LeafPairSchwarz

noncomputable section
namespace SteinbergForms.Filling.Cells
open GaussianFoundations Maass RankTwoForms ValuedField Filter Set Topology MeasureTheory MulOpposite SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergForms.Leaf.Potential (lg)
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop
open SteinbergRankThree.Half (Cl)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Local (p_pos p_rpow_pos p_rpow_le)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L L' : Setting K (m + 1) Γ G} {T Q : Set Site} {P : CellParameters G} {S : Shape} {D : Discs S}
  {B B₁ Y : Set (Pt (m + 1))} {F : Set Γ} {A : Leaf.Annulus} {y : Pt (m + 1) → Roots ℂ_[ℓ]} {Ψ : Pt (m + 1) → ℝ≥0} {r r₁ μ s δ τ a t : ℝ} {g : Equiv.Perm Site}

theorem transport_le {L''} (e : L'.Transport L'' g 1 1) {φ Z w} : (e.map φ).IsBoundedByPow Z Y w ↔ φ.IsBoundedByPow Z Y w := by simpa using e.le_iff (φ := φ) (Z := Z) (Y := Y) (w := w)

theorem transport_near {L''} (e : L'.Transport L'' g 1 1) {φ : L''.Fun} {w} (h : φ.Near Y w) : (e.map.symm φ).Near Y w :=
  let ⟨χ, a, l⟩ := h; ⟨e.map.symm χ, e.analytic_iff.1 (by simpa), (transport_le e).1 (by simpa)⟩

theorem Shape.tube_eq (z : Pt (m + 1)) : S.tube z t r = S.tubeAt z.base z t r := rfl

theorem fixed_ball (z : Pt (m + 1)) {V} (h : Affinoid V) (l : S.ball z r ⊆ V) (p : 0 < S.wide) (q : 0 < r) : Fixed (S.ball z r) := by
  convert (fixed_apart z p).inter (fixed_base h z.base q) using 1
  exact Set.ext fun _ => ⟨fun m => ⟨m.1, l m, m.2⟩, fun m => ⟨m.1, m.2.2⟩⟩

namespace Twin
variable (Φ : Twin L L' P D T B A y Ψ μ s) (sw : Stage.Swap T Q g)

abbrev pair : Pair L (L'.translate g 1 1) T (g '' T) :=
  ⟨Φ.κ, Φ.fst, fun k => (L'.transport g 1 1).map (Φ.snd k), Φ.coef, Φ.left.on, fun k => (Transport.on_iff _).2 (Φ.right.on k),
    sw.disjoint.mono_right (image_subset_iff.2 sw.maps), ⟨Φ.left.sites, sw.left⟩, (L'.transport g 1 1).sites_eq.trans_le (image_mono Φ.right.sites), sw.left.image g⟩

theorem slice_eq (q) : (Φ.pair sw).swap.slice q = (L'.transport g 1 1).map (∑ k, op (g • (q (Φ.fst k) * Φ.coef k)) • Φ.snd k) := by
  simp only [Pair.slice, map_sum, Transport.smul, sw.copy_copy]

theorem weighted : Weighted (g '' T) (above Φ.A' B) Φ.C Φ.θ (Φ.pair sw).snd Φ.w' := ⟨(Φ.pair sw).right.1, (Φ.pair sw).on_snd,
  fun k => by simpa using (L'.transport g 1 1).isSection_iff.2 (Φ.right.isSection k), fun k => (transport_le _).2 (Φ.right.le k), Φ.right.slow, Φ.right.bdd⟩

variable {Φ sw} (h : Scene (Φ.pair sw) S B B₁ F A y Ψ r μ s δ P.radius)
include h

theorem Listed.low {v : Leaf.Vertex m} {V} {X : L.Listing v V} {d e π} {R : X.Jets d T e π} {F₀} (k : Φ.Listed g F₀ r R)
    (f : Scene.IsFine (Φ.pair sw) S B F A y Ψ r X d e) (ls : P.loss ≤ s) (ls' : s ≤ P.depth) (lδ : δ ≤ P.loss) {j ξ} (i : (X.point j).2 ∈ B₁) (c : ξ ∈ F)
    (big : ∀ γ ∈ F₀, γ ∈ F ∧ ξ * γ⁻¹ ∈ F) : Low ((Φ.pair sw).swap.slice (R j).read) ((L.toG ξ * (X.point j).1) • P.leaves.supp)
      (S.tubeAt (y (X.point j).2) (L.toSL ξ • (X.point j).2) (s - P.loss + 2 * δ) r) (s - 5 * P.loss - lg (Ψ (X.point j).2)) := by
  obtain ⟨x, ⟨γ, o, x₁, x₂⟩, win, ce, _, -, _, _, _, cell, rd, zero⟩ := k.2 j
  obtain ⟨⟨o, o'⟩, _, _, -, wd⟩ := And.intro (big γ o) (And.intro h.tubes.pos (And.intro P.loss_pos h.tubes.wide))
  have z := f.subset j (X.point_mem j).2
  obtain ⟨V, v, aff, sub⟩ := h.exists_affinoid o i x₂ Φ.A'
  replace sub : P.ball x.2 S.wide ⊆ V := fun w m => sub w m.1 (Φ.centre.mem z.2 (by simpa using Local.add_le m.2 (ce.trans h.radius.2)))
  have norm {k c} (l : ∀ z ∈ X.piece j, Φ.w k z ≤ c) : ‖g • ((R j).read (Φ.fst k) * Φ.coef k)‖₊ ≤ c := by
    grw [← NNReal.coe_le_coe, coe_nnnorm, norm_perm, norm_mul_le, deep_zero_iff.1 (Φ.deep_coef k), mul_one]
    exact (R j).le ((Φ.left.le k).mono (subset_univ _) (fun _ m => f.subset j m.1) fun z m => l z m.1)
  have sec := Φ.right.sum fun k => deep_iff_power.2 (norm fun z m => Φ.left.bdd k z (f.subset j m))
  have deep : P.depth + 2 + -lg (Ψ (X.point j).2) ≤ Φ.θ - Φ.C := negPower_le_negPower.1 (by rw [pw_add _ (-_), pw_neg_lg_of_pos (h.pos _ z)]; exact Φ.deep _ z)
  have bound {ρ t} (l : ρ ∈ Icc r S.wide) (H : ∀ k, ∀ z ∈ above A B, ∀ w ∈ above Φ.A' B, apart (L.toSL γ • z) w ≤ P.radius → ‖w.base - y z‖ ≤ ρ →
      Φ.w k z * Φ.w' k w ≤ pw (-t) * Ψ z) :
      Low (∑ k, op (g • ((R j).read (Φ.fst k) * Φ.coef k)) • Φ.snd k) univ (P.ball x.2 ρ) (-lg (Ψ (X.point j).2) - t) := .sum fun k _ => by
    have s := (P.ball_mono x.2 l.2).trans (sub.trans v)
    refine ((Φ.right.le k).smul _).mono (subset_univ _) s fun w m => ?_
    obtain p | p := eq_zero_or_pos (Φ.w' k w); · simp [p]
    refine (le_div_iff₀ p).1 (norm fun u a => ?_)
    obtain ⟨b, c⟩ := f.near j u a
    rw [le_div_iff₀ p, sub_eq_neg_add, pw_add, pw_neg_lg_of_pos (h.pos _ z), ← (c 1 h.one).1, map_one, one_smul]
    exact H k u (f.subset j a) w (s m) (apart_le_of ((apart_le_of (apart_rev (c γ o).2) x₂).trans wd) m.1)
      (by simpa using Local.add_le m.2 ((Local.add_le ce b).trans l.1))
  rw [slice_eq, Low, transport_le]
  have T₁ : S.tube x.2 (s - P.loss) r ⊆ above Φ.A' B := fun w m => v (sub ⟨h.tubes.small _ (h.mem o i (x₂.trans wd)) _ w m.1, m.2.trans h.radius.2⟩)
  refine ((rd.taylor (t := -lg (Ψ (X.point j).2)) ⟨(sec.near V v aff).mono sub fun _ _ => negPower_anti (by linarith),
    by simpa only [sub_zero] using bound (t := 0) ⟨rd.radius.2, D.outer_le⟩ fun k z a w b c d => by simpa using ((Φ.le k _ z a w b c).2 d).1,
    bound ⟨h.radius.2, le_rfl⟩ fun k z a w b c => (Φ.le k _ z a w b c).1⟩ ?_).move (γ := ξ * γ⁻¹) sec (by linarith) win T₁
    (fun w m => ⟨h.mem c i (h.tubes.small _ (h.smul_mem c i) _ w m.1), Φ.centre.mem z.2 (m.2.trans h.radius.2)⟩)
    (by simp [Φ.toG_eq, x₁, smul_smul, mul_assoc]) ?_).of_le .rfl .rfl
  · simpa [Finset.smul_sum, sw.copy_copy, -op_mul] using congr(g • $zero)
  rw [Φ.toSL_eq]
  refine (h.tubes.down ⟨_, o', rfl⟩ (h.smul_mem o i) (by simpa [mul_smul] using h.tubes.wide.1.le) (s - P.loss + δ)).trans (smul_set_mono ?_)
  rw [Shape.tube_eq]
  simpa only [map_one, one_smul, S.tubeAt_congr ce] using
    h.tubes.up (t := s - P.loss + δ) (y := x.2.base) (r := r) (z' := x.2) ⟨1, h.one, rfl⟩ (h.smul_mem o i) (by simpa) (s - P.loss)

theorem lowAt {x x' : G × Pt (m + 1)} {γ} {U : Set G} (c : γ ∈ F) (x₁ : x'.1 = L.toG γ * x.1) (x₂ : apart (L.toSL γ • x.2) x'.2 ≤ S.wide) (i : x.2 ∈ B₁)
    (u : IsOpen U) (one : 1 ∈ U) (small : U ⊆ P.leaves.step) (q : r₁ ∈ Ioc 0 S.wide) (p : 0 ≤ τ) (o : τ + 4 * δ ≤ s) (pa : 0 ≤ a)
    (l : ∀ z ∈ P.ball x.2 r₁, z ∈ above A Y ∧ ‖x'.2.base - y z‖ ≤ r ∧ Ψ z ≤ pw t)
    (H : ∀ k ∈ x.1 • P.leaves.core, h.Holds γ (k • U) ((L.toG γ * k) • (P.leaves.core * P.leaves.step)) (above A Y) τ (s - a)) : Φ.LowAt g r U a x x' r₁ t := by
  obtain ⟨_, _, _, w₀, wd⟩ := And.intro L.topGroup (And.intro L.borel (And.intro h.tubes.pos h.tubes.wide))
  have n (k : G) := (u.smul k).measurableSet
  have n' (k : G) := ((P.leaves.isOpen_step.mul_left (s := P.leaves.core)).smul k).measurableSet
  replace l (z) (m : z ∈ P.ball x.2 r₁) : z ∈ above A Y ∧ ‖x'.2.base - y z‖ ≤ r ∧ t + s - a ≤ s - a - lg (Ψ z) := (l z m).imp_right (.imp_right fun k => by
    linarith [negPower_le_negPower.1 ((pw_neg_lg_of_pos (h.pos z ⟨h.mem h.one i (by simpa using m.1), (l z m).1.2⟩)).trans_le k)])
  have self : x.2 ∈ S.ball x.2 r₁ := ⟨h.refl, by simpa using q.1.le⟩
  have ball : S.ball x.2 r₁ ⊆ P.ball x.2 r₁ := fun _ m => ⟨m.1.trans wd, m.2⟩
  obtain ⟨⟨-, z⟩, ce, le⟩ := l _ (ball self)
  have deep : pw h.θ ≤ pw (t + s - a - -h.C) := negPower_anti (by linarith [h.deep _ ⟨h.subset i, z⟩])
  obtain ⟨V, v, aff, sub⟩ := h.exists_affinoid (z' := x.2) h.one i (by simpa using w₀.le) A
  obtain ⟨V', v', aff', sub'⟩ := h.exists_affinoid c i x₂ h.A'
  replace sub' : P.ball x'.2 S.wide ⊆ V' := fun w m => sub' w m.1 (h.centre.mem z (by simpa using Local.add_le m.2 (ce.trans h.radius.2)))
  have b : S.ball x.2 r₁ ⊆ V := fun w m => sub w (ball m).1 (l w (ball m)).1.2
  have b' : S.ball x'.2 r ⊆ V' := fun w m => sub' ⟨m.1.trans wd, m.2.trans h.radius.2⟩
  let E := L'.transport g 1 1
  refine ⟨fun {Z ρ e w} cell sites rd => ?_, fun {_ Z ρ e w} cell sites rd big => ?_⟩
  · have fx := fixed_ball _ aff b w₀ q.1
    obtain ⟨U', a₁, -, -, fx', k⟩ := (H x.1 ⟨1, P.leaves.one_mem_core, mul_one _⟩).hasValuationOnProduct_tube c (n _) (n' _) ⟨i, z⟩ self fx p (by linarith) (by linarith) fun w m =>
      let ⟨a, b, c⟩ := l w (ball m); ⟨a, a.2, m.1, by simpa using Local.sub_le b ce, c⟩
    let q : (L'.translate g 1 1).Fun →ₗ[(Bop K)ᵐᵒᵖ] Bop K := ⟨⟨fun φ => g • (w * cell.read (E.map.symm φ)), by simp [mul_add]⟩, fun b φ => by
      rw [show b • φ = E.map (op (g • b.unop) • E.map.symm φ) by rw [E.smul, sw.copy_copy]; simp]; simp [sw.copy_copy, mul_assoc]⟩
    simpa [Pair.slice, q, E] using k.low_of_rule (q' := q) (t' := t + e * s - a) fx (n _) fx' (n' _)
      (fun k => ((rd.on.mono sites).mul (cell.on_read sites (by simpa [E] using Φ.right.on k))).perm g) (h.left.low (b.trans v)) h.coef
      (fun k => ((h.right.isSection k).near V' v' aff').mono sub' fun _ _ => deep) fun φ a k => (rd.cauchy (transport_near E a) <| (transport_le E).1 <| by
        rw [E.map.apply_symm_apply, x₁]
        refine k.of_le (smul_set_mono (subset_mul_left _ P.leaves.one_mem_step)) (Set.Subset.trans ?_ a₁)
        rw [Shape.tube_eq]
        simpa only [map_one, one_smul, S.tubeAt_congr ce] using
          h.tubes.down (t := s) (y := x'.2.base) (r := r) (z' := x'.2) ⟨1, h.one, rfl⟩ (h.smul_mem c i) (by simpa) (τ + 3 * δ)).mono.perm g
  have fx' := fixed_ball _ aff' b' w₀ h.radius.1
  obtain ⟨I, m, cov⟩ := (P.leaves.isCompact_core.smul x.1).elim_nhds_subcover (· • U) fun g _ => by simpa using u.mem_nhds one
  have this : Low ((Φ.pair sw).swap.slice (w • cell.read)) (x'.1 • U) (S.ball x'.2 r) (t + e * s - a) := fx'.low (n _) (Φ.pair sw).right.1 fun q' pr => by
    rw [Pair.slice_swap (q := w • cell.read) _ (fun k => (rd.on.mono sites).mul (cell.on_read sites (Φ.left.on k))) (pr.on <| h.right.on ·)]
    refine (rd.cauchy (t := t + s - a) (((h.left.sum fun k => (pr.deep (h.right.low (b'.trans v') k)).mul (h.coef k)).near V v aff).mono
      (fun w m => sub w m.1 (big _ m.2)) fun _ _ => negPower_anti (by linarith [negPower_le_negPower.1 deep])) ((Low.biUnion I.finite_toSet fun k j => ?_).of_le cov .rfl le_rfl)).mono
    obtain ⟨W, a, fx, -, D⟩ := (H k (m k j)).vanishes_on_tube_neighbourhood c (n _) (n' _) i x₂ p o (by linarith) q big (fun w a b => l w ⟨a, b⟩) fx'
    refine (D.low fx (n _) (pr.mono (inter_subset_left.trans ?_) .rfl)).of_le .rfl a
    obtain ⟨c, i, rfl⟩ := m k j
    exact smul_set_subset_iff.2 fun u m => ⟨_, mul_mem_mul (P.leaves.inv_core.le (inv_mem_inv.2 i)) (small m), by simp [x₁, mul_assoc]⟩
  rwa [slice_eq, Low, transport_le] at this

end Twin
end SteinbergForms.Filling.Cells
