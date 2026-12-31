import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.UnitsOnBand.Folner
import Gln.GaussianModel.FormsAsCovers.Cover.DivisorEquations.Units
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Rules GaussianFoundations.Integers GaussianFoundations.Laurent Lin.Sub Filter Topology MeasureTheory Powers Powers.Bands
open Grand (Arith thetaCode)
open Grand.Volume (Exact)
variable {L L₁ : Lin} [World L] [Arith L] [World L₁] [Sheaves L₁] [Places L₁] {Y Z : GaussianFoundations.Flow} {M : Integers.Cover (thetaCode L) Y} {S : Realisation M L₁} {θ φ : Y → ℝ} {ε γ : ℝ}

theorem exists_restriction (N : Integers.Cover (thetaCode L) Z) (le : M.field ≤ N.field) :
    ∃ q : Onto Z Y, ∀ u ⦃ι : Type⦄ [Finite ι] (X : L.Sub ι), M.field X → N.act u X = M.act (q u) X := by
  let P (u : Z) (y : Y) := ∀ ⦃ι : Type⦄ [Finite ι] (X : L.Sub ι), M.field X → N.act u X = M.act y X
  obtain ⟨π, -, onto, act⟩ := M.galExt.exists_onto N.galExt (.refl _) (fun _ _ _ _ => .rfl) ((PartialFieldEmb.range_le _).2 le)
  have ker (u : Z.ker) : P u (π u) := fun _ _ _ x => act u x
  have mul {u v y z} (a : P u y) (b : P v z) : P (u * v) (y * z) := fun _ _ X x => by rw [N.act.mul_apply _ _ (le x), a X x, b _ (M.act.mem y x), M.act.mul_apply _ _ x]
  have pos {u y} (a : P u y) : Y.pos y = Z.pos u := by
    simpa using (N.injective_theta ((N.act_theta u 0).symm.trans ((a _ (M.le ((thetaCode L).mem 0))).trans (M.act_theta y 0)))).symm
  have unique {u y z} (a : P u y) (b : P u z) : y = z := mul_inv_eq_one.1 <| M.faithful _ (by simp [pos a, pos b]) fun _ _ X x => by
    rw [M.act.mul_apply _ _ x, ← a X x, b X x, ← M.act.mul_apply _ _ x, mul_inv_cancel, M.act.one_apply x]
  choose _ z hz frob using Grand.exists_act_frob N; choose _ w hw frob' using Grand.exists_act_frob M
  have flow (t) : P (z t) (w t) := fun _ _ _ x => (frob t (le x)).trans (frob' t x).symm
  choose q h using fun u => show ∃ y, P u y from ⟨_, by simpa using mul (flow (Z.pos u)) (ker ⟨(z (Z.pos u))⁻¹ * u, by simp [hz]⟩)⟩
  refine ⟨⟨⟨.mk' q fun u v => unique (h _) (mul (h u) (h v)), continuous_iff_continuousAt.2 fun u => ?_⟩, fun y => ?_, (pos <| h ·)⟩, h⟩
  · refine (Y.isCompact_preimage_pos (isCompact_closedBall (Z.pos u) 1)).tendsto_nhds_of_unique_mapClusterPt (f := q)
      (((Z.continuous_pos.tendsto u).eventually_mem (Metric.closedBall_mem_nhds _ one_pos)).mono fun v m => by rwa [Set.mem_preimage, pos (h v)]) fun y _ c =>
      unique (fun _ _ X x => (eq_of_nhds_neBot ((c.continuousAt_comp (M.act.continuous x).continuousAt).clusterPt.mono
        (((N.act.continuous (le x)).tendsto u).congr (h · X x)))).symm) (h u)
  obtain ⟨u, e⟩ := onto ⟨(w (Y.pos y))⁻¹ * y, by simp [hw]⟩
  exact ⟨_, unique (h _) (by simpa [e] using mul (flow (Y.pos y)) (ker u))⟩

theorem exists_nice (c : Continuous θ) (i : Integrable θ) (e : 0 < ε) : ∃ ψ, Nice ψ ∧ ψ ≤ θ ⊔ 0 ∧ tsupport ψ ⊆ {σ | 0 < θ σ} ∧ mass (θ ⊔ 0) ≤ mass ψ + ε := by
  obtain ⟨f, s, near, k, j⟩ := i.pos_part.exists_hasCompactSupport_integral_sub_le (half_pos e)
  have s : HasCompactSupport ((f ⊔ 0) ⊓ (θ ⊔ 0)) := s.mono fun σ n z => n (by simp [z])
  have h : Nice ((f ⊔ 0) ⊓ (θ ⊔ 0)) := ⟨⟨by simp, j.pos_part.inf i.pos_part, s⟩, (k.max continuous_const).min (c.max continuous_const)⟩
  obtain ⟨ψ, w, heavy, -⟩ := h.isOpen.exists_within (half_pos e)
  have := (integral_sub' i.pos_part h.1.2).ge.trans (integral_mono (i.pos_part.sub h.1.2) (i.pos_part.sub j).norm fun σ => by simp; grind)
  exact ⟨ψ, ⟨w.profile, w.continuous⟩, (w.le h.isOpen).trans inf_le_right, fun σ m => by simpa using ((w.profile.1 σ).trans_lt (w.3 σ m)).trans_le inf_le_right,
    by linarith [show mass (θ ⊔ 0) - mass ((f ⊔ 0) ⊓ (θ ⊔ 0)) ≤ _ from this.trans near]⟩

theorem exists_difference (c : Continuous θ) (i : Integrable θ) (h : Nice φ) (w : φ ≤ θ ⊔ 0) (e : 0 < ε) :
    ∃ ψ ψ', Nice ψ ∧ Nice ψ' ∧ φ ≤ ψ ∧ 0 < mass ψ' ∧ Disjoint (tsupport ψ) (tsupport ψ') ∧ ∫ σ, |(ψ - ψ') σ - θ σ| ≤ 3 * ε := by
  obtain ⟨ψ, x, l, s, big, le⟩ : ∃ ψ, Nice ψ ∧ ψ ≤ θ ⊔ 0 ∧ tsupport ψ ⊆ {σ | 0 ≤ θ σ} ∧ mass (θ ⊔ 0) ≤ mass ψ + ε ∧ φ ≤ ψ := by
    obtain ⟨ψ, x, l, -, big⟩ := exists_nice c i e
    replace l := sup_le l w
    exact ⟨_, ⟨x.1.sup h.1, x.2.max h.2⟩, l, closure_minimal (fun σ n => le_of_lt (by simpa using (((x.1.sup h.1).1 σ).lt_of_ne' n).trans_le (l σ)))
      (isClosed_le continuous_const c), by linarith [mass_mono x.1 (x.1.sup h.1) le_sup_left], le_sup_right⟩
  obtain ⟨χ, y, l', s', big'⟩ := exists_nice (θ := -θ) c.neg i.neg e
  obtain ⟨u, out⟩ : ∃ u, u ∉ tsupport ψ := let ⟨r, h⟩ := (x.1.3.image Y.continuous_pos).bddAbove; ⟨Y.real (r + 1), fun m => by linarith [h ⟨_, m, Y.pos_real _⟩]⟩
  obtain ⟨f, compact, sub, one, b⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_singleton (isClosed_tsupport ψ).isOpen_compl (Set.singleton_subset_iff.2 out)
    |>.imp fun _ h => And.intro h.2.1 (And.intro h.2.2.1 (And.intro h.1 h.2.2.2))
  have n : Nice f := ⟨⟨(b · |>.1), f.continuous.integrable_of_hasCompactSupport compact, compact⟩, f.continuous⟩
  obtain ⟨t, z, small⟩ := exists_pos_mul_lt e (mass f)
  replace n := n.smul z.le
  have p := y.1.add n.1
  refine ⟨ψ, _, x, ⟨p, y.2.add n.2⟩, le, mass_pos (z := u) p (y.2.add n.2) (add_pos_of_nonneg_of_pos (y.1.1 u) (by simpa [one rfl])),
    Set.disjoint_left.2 fun σ m n => (tsupport_add _ _ n).elim (fun n => ((neg_pos (a := θ σ)).1 (s' n)).not_ge (s m))
      fun n => sub (tsupport_mul_subset_right (f := fun _ => t) n) m, ?_⟩
  have a := i.pos_part.sub x.1.2; have b := i.neg.pos_part.sub y.1.2
  refine (integral_mono ((x.1.2.sub p.2).sub i).abs ((a.add b).add n.1.2) fun σ => ?_).trans ?_
  · have := l σ; have := l' σ; have := n.1.1 σ
    dsimp at *; grind
  rw [integral_add' (a.add b) n.1.2, integral_add' a b, integral_sub' i.pos_part x.1.2, integral_sub' i.neg.pos_part y.1.2]
  change mass (θ ⊔ 0) - mass ψ + (mass (-θ ⊔ 0) - mass χ) + mass (t • ⇑f) ≤ _
  rw [mass_smul]; linarith

theorem alg_first {ι : Type} [Finite ι] (f : FormsAsCovers.Cover.Formula S.curve ι) (y) : S.curve.Alg (f.first y) := by
  induction f with
  | left _ a => exact a
  | right => exact S.curve.alg_of_const (y.const _)
  | inf _ _ a b => exact Class.inf _ a b
  | sup _ _ a b => exact Class.sup _ a b
  | map _ _ a => exact Class.map _ a
  | comap _ _ a => exact Class.comap _ a
  | perm _ _ a => exact S.curve.alg_perm.2 a
  | relComp _ _ a b => exact Class.relComp _ a b

theorem FactorDiagonalFamily.formula_vanishes (kit : FactorDiagonalFamily S.curve) (rich : (consts S.curve).Rich) (pos : 0 < γ) : ∃ ε > 0, ∀ {f : FormsAsCovers.Cover.Formula S.curve (Unit ⊕ Unit)} {D φ δ},
    f.Has D δ → δ ≤ ε → Continuous D.1 → Integrable D.1 → Nice φ → 0 < mass φ → φ ≤ D.1 ⊔ 0 →
    ∀ᶠ p in S.ext.copies, ∀ (s : Sight kit p) ⦃χ⦄, IsProfile χ → χ ≤ s.b.ψ → χ ≤ s.g.scale • φ ∘ s.g.q → exc ((s.φ (s.emb (f.copy p))).map .snd) (s.ideal χ) ≤ γ := by
  obtain ⟨ε, e, h⟩ := kit.vanishes rich pos
  refine ⟨ε / 4, by linarith, fun {f D φ δ} has small c i nice heavy w => ?_⟩
  obtain ⟨ψ, ψ', x, y, le, hyp397, apart, near⟩ := exists_difference c i nice w (show 0 < ε / 4 by linarith)
  refine (h (V := D.2.1) f.tied.choose_spec.1 x y (heavy.trans_le (mass_mono nice.1 x.1 le)) hyp397 apart ((Eventually.and has Curve.fine).mono fun p ⟨⟨a, div, _⟩, fine⟩ =>
    ⟨alg_first f p, a.mono (by linarith), ?_⟩)).mono fun p h s χ q top low => h s q top (low.trans fun _ => mul_le_mul_of_nonneg_left (le _) (s.g.scale_mem (s.g.bddAbove s.D)).1.le)
  have eq : p.graph ψ - p.graph ψ' + D.2.1 = D.slice p + p.graph (ψ - ψ' - D.1) := by ext; simp [FormsAsCovers.Cover.Triple.slice, Curve.Point.graph]; ring
  have j := (x.1.2.sub y.1.2).sub i
  refine eq ▸ (div.change (div.2.1.add (fine.integrable_graph j))).mono ?_
  have := (fine.integral_graph j.abs.1).trans_le near
  simp only [Pi.add_apply, add_sub_cancel_left, Curve.Point.graph, abs_mul, abs_of_nonneg (p.unit_nonneg _)] at this ⊢; linarith

theorem FactorDiagonalFamily.units_vanish (kit : FactorDiagonalFamily S.curve) (rich : (consts S.curve).Rich) {D u} (h : FormsAsCovers.Cover.AreEquations S D u) (v) (c : Continuous (D v).1) (i : Integrable (D v).1)
    (nice : Nice φ) (heavy : 0 < mass φ) (le : φ ≤ (D v).1 ⊔ 0) : ∀ᶠ p in S.ext.copies, ∀ γ > 0, ∀ᶠ i in atTop, ∃ a, Grand.matrixClass a = u p v i ∧
      ∀ (s : Sight kit p) ⦃χ⦄, IsProfile χ → χ ≤ s.b.ψ → χ ≤ s.g.scale • φ ∘ s.g.q → exc ((s.φ (s.emb a.1.graph)).map .snd) (s.ideal χ) ≤ γ := by
  obtain ⟨f, h⟩ := h
  choose j has comp using h v
  choose ε e van using fun n : ℕ => kit.formula_vanishes rich n.one_div_pos_of_nat
  filter_upwards [eventually_countable_forall.2 fun k => (f (j k)).tied.choose_spec.1.nearIso (Eventually.mono (has k) fun _ => And.left),
    eventually_countable_forall.2 fun n => eventually_countable_forall.2 fun k => eventually_countable_forall.2 (van n (has k) · c i nice heavy le)] with p iso van γ pos
  obtain ⟨n, l⟩ := (FactorDiagonalFamily.eventually_le (half_pos pos)).exists
  filter_upwards [FactorDiagonalFamily.eventually_le (e n), FactorDiagonalFamily.eventually_le (show 0 < γ / 10 by linarith)] with k x y
  obtain ⟨a, eq, near⟩ := (comp k p).near (iso k)
  refine ⟨a, eq, fun s χ q top low => ?_⟩
  grw [excess_triangle₄ _ ((s.φ (s.emb ((f (j k)).copy p))).map .snd), van n k x s q top low, excess_map_le₃, s.φ.excess_spec_le, Emb.excess_hom_eq, excess_le_dist₂, dist_comm]; linarith

theorem Doubled.exists_terms {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {c : GaussianFoundations.Curve L₁ Z} (D : Doubled Ω c) [Exact D.k] {G : Type} [Group G] [TopologicalSpace G]
    (z : Zone Z G) (x : Op Ω) : ∃ q g h : (D.residues z le_rfl).ring, x * g = h ∧ q * g - h = 1 ∧
      ∀ {m} (b : z.OddSiteBox c m), (Bound.Base.value (b.val D) h.1).range ≤ (b.val D x.graph).map .snd := by
  obtain ⟨q, k, g, mem, inv⟩ := Bound.Base.exists_const (E := .range (D.residues z le_rfl).pt) (Exact.rich D.k) le_top (Residues.swaps D.k) (x := x) trivial
  replace k : q ∈ (D.residues z le_rfl).ring := Bound.Base.const_mem le_top k
  have eq : x * g = q * g - 1 := by rw [← inv]; noncomm_ring
  have m := eq ▸ sub_mem (mul_mem k mem) (one_mem _)
  exact ⟨⟨q, k⟩, ⟨g, mem⟩, ⟨_, m⟩, rfl, Subtype.ext (by simp [eq]), fun b =>
    range_le_value _ (Bound.Base.has_value (b.integral D (D.integral le_rfl b ⟨g, mem⟩))) (Bound.Base.has_value (b.integral D (D.integral le_rfl b ⟨_, m⟩)))⟩

end FormsAsCovers.Summit.Prime
