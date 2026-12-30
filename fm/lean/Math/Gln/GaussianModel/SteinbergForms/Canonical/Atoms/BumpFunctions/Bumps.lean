import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.Defs
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.SpanningForms

noncomputable section
namespace SteinbergForms.Canonical.Share
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology MeasureTheory Filling SteinbergForms.Atom Canonical.Graph
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open SteinbergRankThree.Datum (ℓ)
open Tame (wt)
open Cover.Points (step Spreads)
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {n j : ℕ} [n.AtLeastTwo] {G R : Type} [Group G] [TopologicalSpace G] {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} {φ : G × SL(n, ℚ_[ℓ]) → R} {D B : Set R}

section
variable {K : Lin} [Tensor K] [ValuedField K] {I O : Type} {𝒰 : Ultrafilter I} {V : ValuedPow 𝒰 1 K} {out : I → O} {y : O → Leaf.Roots SteinbergRankThree.Half.Cl}
  {Y : Filled Γ V out y} {M b c θ η : ℝ} {e f : Y.Pt → Bop V.K}

variable (j φ D B Y M b θ e) in
structure Bump : Prop where
  integral : Y.gauss.Integral (wt n b) e
  off : Off Y.sites e
  unit : ∀ᶠ x in Y.gauss.mean.ae, Spot (rung M) Y (.diagonal (step j)) x (position j Y M x) ∧ (φ (position j Y M x) ∈ D → (e x).lattice = ball 0)
  deep : ∀ᶠ x in Y.large, Flat x → ∀ w, Spot (rung M) Y (.diagonal (step j)) x w → φ w ∉ B → Deep θ (e x)

theorem Bump.mono (h : Bump j φ D B Y M b θ e) (l : η ≤ θ) : Bump j φ D B Y M b η e := ⟨h.1, h.2, h.3, h.4.mono fun _ h a w b c => (h a w b c).mono l⟩

theorem Bump.mul (h : Bump j φ D B Y M b θ e) (k : Bump j φ D B Y M c η f) : Bump j φ D B Y M (b + c) (θ + η) (e * f) where
  integral := ((Y.gauss.vanishes_iff_ae (t := 0) (map_add (wt n) b c ▸ Y.mul_mem h.1.1 k.1.1)).2 (by
    filter_upwards [ae_deep h.1, ae_deep k.1] with x a b using by simpa using Bop.deep_iff.1 (a.mul b (le_refl _)))).integral
  off := h.2.mul k.2
  unit := by filter_upwards [h.3, k.3] with x a b using ⟨a.1, fun m => by rw [Pi.mul_apply, Bop.lattice_mul, b.2 m]; exact a.2 m⟩
  deep := by filter_upwards [h.4, k.4] with x h k a w b c using (h a w b c).mul (k a w b c)

theorem Bump.pow (h : Bump j φ D B Y M b θ e) : ∀ k : ℕ, Bump j φ D B Y M ((k + 1) * b) ((k + 1) * θ) (e ^ (k + 1))
  | 0 => by simpa
  | k + 1 => by rw [add_one_mul, add_one_mul, Nat.cast_succ, pow_succ]; exact (h.pow k).mul h

end

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [TopologicalSpace R] (L : Embeds Γ) (cont : Continuous φ)
  (inv : ∀ γ ∈ Γ, ∀ w, φ (γ * w) = φ w) (closed : IsClosed D)
include L cont inv closed

theorem exists_between (o : IsOpen B) (sub : D ⊆ B) : ∃ A, IsOpenNullBoundary Γ A ∧ φ ⁻¹' D ⊆ A ∧ closure A ⊆ φ ⁻¹' B := by
  obtain ⟨Z, c, co⟩ := L.compact
  obtain ⟨A, neat, l, k⟩ : ∃ A, IsOpenNullBoundary Γ A ∧ Z ∩ φ ⁻¹' D ⊆ A ∧ closure A ⊆ φ ⁻¹' B := by
    refine (c.inter_right (closed.preimage cont)).induction_on (p := fun S => ∃ A, IsOpenNullBoundary Γ A ∧ S ⊆ A ∧ closure A ⊆ φ ⁻¹' B)
      ⟨∅, ⟨isOpen_empty, ⟨⊤, fun _ _ _ _ _ => id⟩, by simp⟩, by simp⟩ (fun _ _ l => .imp fun _ => .imp_right (.imp_left l.trans)) ?_ fun w m => ?_
    · rintro _ _ ⟨A, ⟨o, ⟨U, s⟩, z⟩, l, k⟩ ⟨A', ⟨o', ⟨U', s'⟩, z'⟩, l', k'⟩
      exact ⟨_, ⟨o.union o', ⟨U ⊓ U', fun γ m u i w => .imp (s γ m u i.1 w) (s' γ m u i.2 w)⟩, fun g => ((z g).and (z' g)).mono fun _ h m =>
        (frontier_union_subset _ _ m).elim (h.1 ·.1) (h.2 ·.2)⟩, Set.union_subset_union l l', by simpa using ⟨k, k'⟩⟩
    obtain ⟨A, neat, i, k⟩ := exists_isOpenNullBoundary L (fun γ m w => by simp [inv γ m]) ((o.preimage cont).mem_nhds (sub m.2))
    exact ⟨A, nhdsWithin_le_nhds (neat.1.mem_nhds i), A, neat, le_rfl, k⟩
  refine ⟨A, neat, fun w m => ?_, k⟩
  obtain ⟨⟨γ, a, b⟩, U, s⟩ := And.intro (co w) neat.2.1
  simpa [Prod.mk_one_one] using s _ (inv_mem a) 1 (one_mem _) _ (l ⟨b, by simpa [inv γ a]⟩)

variable (j) (big : (10 * n) ^ 6 ≤ ℓ)
include big

theorem nearby_bump (o : IsOpen B) (sub : D ⊆ B) : Nearby j Γ fun Y M => ∃ e, Bump j φ D B Y M (2 * ℓ ^ j) (M / 5) e := by
  obtain ⟨A, neat, mem, sub⟩ := exists_between L cont inv closed o sub
  obtain ⟨U, st⟩ := neat.2.1
  filter_upwards [eventually_isNearGraph big (det_step (j := j)) U.mem_nhds_one] with M ⟨s, U', le, c, deep, nigh⟩ I O 𝒰 _ K _ _ V _ out y Y bumps circle
  replace nigh := nigh bumps (by simpa [Cover.Points.step] using circle)
  have st' : Stable Γ U' A := fun γ m u h => st γ m u (le h)
  obtain ⟨e, int, unit, far⟩ := nigh.exists_cut L c neat st'
  obtain ⟨g, off⟩ := Y.exists_off Y.countable int.1
  refine ⟨g • e, .perm ((Y.gauss.vanishes_iff_ae (t := 0) (Y.forms_mono ?_ int.1)).2 ?_).integral g, off, unit.mono fun x h => ⟨Classical.epsilon_spec h.2.1, fun m => ?_⟩,
    far.mono fun x h flat w spot m => ((h fun _ k => nigh.mem_of_spot st'.closure.compl spot k (mt (sub ·) m)).perm g).mono (by rw [weight_term]; simpa [flat 0, flat 1])⟩
  · rw [show (2 * 1 : ℝ) • Divisor.term (ℓ ^ j) 0 = Divisor.std n ![2 * ℓ ^ j, 2] by simp [Divisor.term, Divisor.std_apply], wt_eq, ← sub_nonneg, ← map_sub]
    exact Divisor.std_nonneg (Fin.forall_fin_two.2 (by simpa using one_le_pow₀ Leaf.ell_gt.le))
  · filter_upwards [Y.gauss.ae_le int.lattice_le, unit] with x l u using by rw [weight_term] at l; simpa [u.1] using l
  simp [Bop.lattice_perm, h.2.2 _ (mem m) (Classical.epsilon_spec h.2.1)]

theorem nearby_prob [MeasurableSpace (G × SL(n, ℚ_[ℓ]))] [OpensMeasurableSpace (G × SL(n, ℚ_[ℓ]))] [MeasurableSpace R] [BorelSpace R] {μ} [IsFiniteMeasure μ]
    [(μ.map φ).OuterRegular] (spread : Spreads Γ μ) {δ} (small : (μ.map φ).real D < δ) : Nearby j Γ fun Y M => Y.gauss.mean.prob {x | φ (position j Y M x) ∈ D} ≤ δ := by
  obtain ⟨U, sub, o, small⟩ := D.exists_isOpen_lt_of_lt _ ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top (μ.map φ) D)).2 small)
  obtain ⟨Z, c, co⟩ := L.compact
  rw [Measure.map_apply cont.measurable o.measurableSet] at small
  filter_upwards [prob_position (j := j) big L spread (c.inter_right (closed.preimage cont)) (o.preimage cont) (fun γ m _ => by simp [inv γ m]) (fun _ h => sub h.2)
    (sub_pos.2 (ENNReal.toReal_lt_of_lt_ofReal small))] with M h I O 𝒰 _ K _ _ V _ out y Y bumps circle
  exact (Weight.prob_mono _ fun x m => (co _).imp fun γ k => ⟨k.1, k.2, by simpa [inv γ k.1]⟩).trans ((h Y bumps circle).trans_eq (add_sub_cancel ..))

end SteinbergForms.Canonical.Share
