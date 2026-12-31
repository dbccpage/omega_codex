import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.Main
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Graph.GaussPositions
import Gln.GaussianModel.SteinbergForms.Canonical.LimitComparison.Positions
import Gln.GaussianModel.SteinbergForms.FilledFibre.FibreMap.EmbeddingPoints
import Gln.GaussianModel.SteinbergForms.FilledFibre.FibreMap.GenericTranslates

noncomputable section
namespace SteinbergForms.Canonical.Types
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField Filter Topology MeasureTheory SteinbergForms.Filling SteinbergForms.Cover.Flags
open SteinbergForms.Local (Choice)
open SteinbergForms.Cover.Points (Pos leafLattice deep around)
open SteinbergRankThree.Datum (ℓ)
open scoped MatrixGroups Matrix

open Set in
theorem law_of_closed {Q : Type} [TopologicalSpace Q] [CompactSpace Q] [MeasurableSpace Q] [OpensMeasurableSpace Q] {μ : Measure Q} [IsProbabilityMeasure μ] {m : Weight Q}
    [m.IsMean] (h : ∀ C, IsClosed C → m.prob C ≤ μ.real C) (f : C(Q, ℝ)) : m f = ∫ q, f q ∂μ := by
  suffices ∀ {f : _ → ℝ}, Continuous f → m f ≤ ∫ w, f w ∂μ from (this f.continuous).antisymm (by simpa [integral_neg] using this (f := (-f ·)) f.continuous.neg)
  refine fun {f} c => le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨B, b⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  replace b (w) : |f w| ≤ B := b w trivial
  let C (k : ℕ) := {w | k ≤ (f w + B) / ε}
  have cl (k) : IsClosed (C k) := isClosed_le continuous_const (by fun_prop)
  have pos (w) : 0 ≤ (f w + B) / ε := div_nonneg (by linarith [abs_le.1 (b w)]) e.le
  have E (w) : ∑ k ∈ .Iic ⌊(B + B) / ε⌋₊, (C k).indicator (fun _ => ε) w = (⌊(f w + B) / ε⌋₊ + 1) * ε := by
    have : ⌊(f w + B) / ε⌋₊ ≤ ⌊(B + B) / ε⌋₊ := by grw [le_abs_self (f w), b]
    simp only [indicator_apply, C, mem_ofPred_eq, ← Nat.le_floor_iff (pos w), ← Finset.sum_filter]
    rw [show Finset.filter _ _ = .Iic ⌊(f w + B) / ε⌋₊ by grind]; simp
  have int (k) := (integrable_const (μ := μ) ε).indicator (cl k).measurableSet
  have If : Integrable f μ := .of_bound c.aestronglyMeasurable B (.of_forall b)
  have u := m.mono (f := (f · + B)) (fun w => ((div_le_iff₀ e).1 (Nat.lt_floor_add_one _).le).trans (E w).ge) (.add ⟨B, b⟩ (.const _))
  have v := integral_mono (integrable_finsetSum _ fun k _ => int k) (If.add (integrable_const (B + ε))) fun w => (E w).trans_le (by
    grw [Nat.floor_le (pos w), add_mul, div_mul_cancel₀ _ e.ne']; simp [add_assoc])
  simp only [Weight.map_add, Weight.map_sum, Weight.indicator_const, Weight.const, Weight.IsMean.mass_eq, Weight.prob_map] at u
  simp only [integral_finsetSum _ fun k _ => int k, integral_add' If (integrable_const _), integral_indicator_const _ (cl _).measurableSet, integral_const,
    probReal_univ, smul_eq_mul] at v
  linarith [Finset.sum_le_sum (s := .Iic ⌊(B + B) / ε⌋₊) fun k _ =>
    mul_le_mul_of_nonneg_right (h _ (cl k)) e.le]

theorem weight_translate [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {G : Type} [Group G] (T : Y.Toric G) (g) {b r}
    (m : b ∈ near n 1) (t : Toward r) (q) : ∀ᶠ y in (T.vertex 1 r).mean.ae, Y.weight (T.move (g, b) y) ((2 : ℝ) • Divisor.term q 0) ≤ 0 := by
  have top (k) : ht (T.vertex 1 r) (b • .coord k 0) ≤ 0 := not_lt.1 fun q => by
    obtain ⟨s, s0, l⟩ := exists_between (lt_min q (T.size_pos k))
    obtain ⟨x, y⟩ := le_min_iff.1 l.le
    have := ((above_iff (T.vertex 1 r) (k := k) (s := s) b 0).2 x).add T (above_mulVec T (f := (1 - Wall.mat k b) *ᵥ Pi.single 0 1) fun j _ =>
      ⟨1, by simpa [norm_sub_rev] using m k j 0, by simpa using y.trans (le_add_of_nonneg_left (t.1 k j))⟩)
    rw [map_one, Matrix.one_mulVec, ← Matrix.add_mulVec, add_sub_cancel, ← map_one (Wall.mat k), above_iff, ht_basis] at this
    linarith [t.2 k]
  have low := le_of_entries T (b' := 1) (r := 0) (r' := r) b (one_mul _) fun k u v _ => ⟨0, by simpa using norm_entry m k v u, by simpa using t.1 k v⟩
  filter_upwards [(T.vertex 1 r).ae_le (eventually_all.2 fun k => T.ord_move (g, b) (.coord k 0)),
    eventually_all.2 fun k => eventually_all.2 fun i => ae_ord (T.vertex 1 r) (b • .coord k i)] with y e h
  have k (k) : Y.ord (T.move (g, b) y) (.coord k 0) ≤ 0 := by
    have : (T.vertex b 0).metric k y ≤ (T.vertex 1 r).metric k y := (T.metric_eq ..).trans_le (ciSup_le fun i => sub_le_iff_le_add'.2 ((low k i).trans (h k i).ge))
    exact (e k).trans_le ((add_le_add_right this _).trans ((h k 0).trans_le (top k)))
  simpa [Divisor.term, Forms.weight, mul_assoc, -Finsupp.single_mul] using add_nonpos (mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ 2 * q by positivity) (k 0))
    (mul_nonpos_of_nonneg_of_nonpos two_pos.le (k 1))

variable [Datum] [SteinbergRankThree.Datum] (c : Choice)

theorem exists_conj (A : GL (Fin n) ℚ_[ℓ]) : ∃ κ : SL(n, ℚ_[ℓ]) ≃ₜ* SL(n, ℚ_[ℓ]), ∀ b, A.1 * (κ b).1 = b.1 * A.1 := by
  let f (A : GL (Fin n) ℚ_[ℓ]) (b : SL(n, ℚ_[ℓ])) : SL(n, ℚ_[ℓ]) := ⟨A⁻¹.1 * b.1 * A.1, (Matrix.det_units_conj' A _).trans b.2⟩
  have cont (A) : Continuous (f A) := .subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
  have inv (A b) : f A⁻¹ (f A b) = b := Subtype.ext (by simp only [f, inv_inv, mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left])
  exact ⟨⟨⟨⟨f A, f A⁻¹, inv A, inv A⁻¹⟩, fun a b => Subtype.ext (show A⁻¹.1 * (a.1 * b.1) * A.1 = A⁻¹.1 * a.1 * A.1 * (A⁻¹.1 * b.1 * A.1) by
    simp only [mul_assoc, Units.mul_inv_cancel_left])⟩, cont _, cont _⟩, fun b => (congrArg _ (mul_assoc ..)).trans (Units.mul_inv_cancel_left ..)⟩

def place (z : Pos c.𝔭) : Position := .of (c.lift z)

theorem lift_eq : ⇑c.lift = (unlift c).symm := funext ((unlift c).surjective.forall.2 fun _ => by simp)
theorem isOpenQuotientMap_place : IsOpenQuotientMap (place c) := Position.isOpenQuotientMap.comp (lift_eq c ▸ (unlift c).symm.toHomeomorph.isOpenQuotientMap)

theorem place_eq {z w} : place c z = place c w ↔ ∃ γ ∈ leafLattice c.𝔭, γ * w = z := by
  rw [place, place, Position.of_eq]
  refine (exists_congr fun γ => ?_).trans Set.exists_range_iff.symm
  rw [← (unlift c).injective.eq_iff, map_mul, unlift_of, lift_eq]; simp [Choice.rat]

theorem map_haar : (Cover.Points.haar c.𝔭).map (place c) = Position.haar := by
  have cont := (isOpenQuotientMap_place c).continuous
  rw [Cover.Points.haar, Measure.map_map cont.measurable (map_continuous _).measurable, Position.haar,
    show place c ∘ Cover.Points.flip = Position.of ∘ c.𝔭.sl.symm from funext (c.𝔭.sl.surjective.forall.2 fun g => by
      rw [Function.comp_apply, Function.comp_apply, c.𝔭.sl.symm_apply_apply]; exact by
        have := lift_unlift c g
        unfold unlift at this; exact congrArg Position.of this)]
  have m := (map_continuous c.𝔭.sl).measurable
  have spec := (IsLattice.exists_domain c.𝔭.diag).choose_spec
  have dom := IsLattice.isFundamentalDomain_of (NormOneGroup.of (B := D) FullAdeleRing) (m spec.1) fun x => (existsUnique_congr fun γ => by
    rw [Set.mem_preimage, map_mul, show c.𝔭.sl (NormOneGroup.of FullAdeleRing γ) = c.𝔭.diag γ by simp]).2 (spec.2.2 (c.𝔭.sl x))
  obtain ⟨k, pos, e⟩ : ∃ k : NNReal, 0 < k ∧ MeasureTheory.volume = k • MeasureTheory.volume.map c.𝔭.sl :=
    ⟨_, Measure.haarScalarFactor_pos_of_isHaarMeasure .., Measure.isMulLeftInvariant_eq_smul ..⟩
  have o := (Position.continuous_of.comp (map_continuous c.𝔭.sl.symm)).measurable
  have key {A} (h : MeasurableSet A) : MeasureTheory.volume (Position.of ∘ c.𝔭.sl.symm ⁻¹' A ∩ IsLattice.domain c.𝔭.diag) =
      k * MeasureTheory.volume (Position.of ⁻¹' A ∩ IsLattice.domain (NormOneGroup.of (B := D) FullAdeleRing)) := by
    rw [(IsLattice.isFundamentalDomain _).measure_set_eq dom (Position.continuous_of.measurable h) (by rintro ⟨_, γ, rfl⟩; ext; simp [Subgroup.smul_def])]
    refine congr($e _).trans (congrArg (k * · : ENNReal → ENNReal) ((Measure.map_apply m ((o h).inter spec.1)).trans (congrArg _ ?_)))
    ext; simp only [Set.mem_preimage, Set.mem_inter_iff, Function.comp_apply, c.𝔭.sl.symm_apply_apply]
  ext A h
  have all := key .univ
  simp only [Set.preimage_univ, Set.univ_inter] at all
  rw [Measure.map_apply o h, Measure.map_apply Position.continuous_of.measurable h, IsLattice.prob, IsLattice.prob, Measure.smul_apply, Measure.smul_apply,
    Measure.restrict_apply (o h), Measure.restrict_apply (Position.continuous_of.measurable h), key h, all]
  simp only [smul_eq_mul, ← ENNReal.div_eq_inv_mul]
  exact ENNReal.mul_div_mul_left _ _ (by simpa using pos.ne') (by simp)

variable {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [SteinbergForms.Legs.Claims O.W] {C : TrueCover O} [C.Large] {E E' Fn K : Lin} [Tensor E] [Complete E] [IsRich E]
  [Tensor E'] [Complete E'] [Tensor Fn] [Complete Fn] {𝔰 : Scope C E} {sp : CM.Special} {B : Change E' Fn 𝔰 sp} {σ : Scale} [Tensor K] [ValuedField K]
  [SteinbergRankThree.AdicField σ K] {𝒦 : Ultrafilter ℕ} {I : Type} {𝒰 : Ultrafilter I} {J R : I → Type} {𝒱 : ∀ i, Ultrafilter (J i)} [∀ i, Unbounded (𝒱 i : Filter (J i))]
  {V : ∀ i, ValuedPow (𝒱 i) 1 K} [∀ i, IsScaled (V i)] {out : ∀ i, J i → R i} {y : ∀ i, R i → Leaf.Roots SteinbergRankThree.Half.Cl} {c} {M : I → ℝ} {j : ℕ}
  {Y : ∀ i, Filled (leafLattice c.𝔭) (V i) (out i) (y i)} (prime : (10 * n) ^ 6 ≤ ℓ) (big : Tendsto M 𝒰 atTop) (bumps : ∀ i, (Y i).Bumps)
  (circle : ∀ i, Graph.Circle (𝒱 i) (fun m => (ℓ : ℚ_[ℓ])⁻¹ ^ j • y i (out i m)) (M i))
include prime big bumps circle

omit [SteinbergRankThree.AdicField σ K] in
theorem law {P : Type} {m : Weight P} {pt : P → ∀ i, (Y i).Pt} {pos : P → Position} (mean : m.map pt = .ulim 𝒰 fun i => (Y i).gauss.mean)
    (t : ∀ x, Tendsto (fun i => place c (Graph.position j (Y i) (M i) (pt x i))) 𝒰 (𝓝 (pos x))) (f : C(Position, ℝ)) : m (f <| pos ·) = ∫ q, f q ∂Position.haar := by
  have : (m.map pos).IsMean := ⟨(congrArg Weight.mass mean).trans Weight.IsMean.mass_eq⟩
  have cont := (isOpenQuotientMap_place c).continuous
  refine law_of_closed (m := m.map pos) (fun A closed => le_of_forall_pos_le_add fun ε e => ?_) f
  obtain ⟨U, sub, o, small⟩ := A.exists_isOpen_lt_add (measure_ne_top Position.haar A) (ENNReal.ofReal_pos.2 (half_pos e)).ne'
  obtain ⟨W, oW, a, b⟩ := normal_exists_closure_subset closed o sub
  obtain ⟨Z, compact, co⟩ := (Cover.Points.isLattice_leaf (P := c.𝔭)).cocompact
  have inv {γ} (m : γ ∈ leafLattice c.𝔭) (w) := (place_eq c).2 ⟨γ, m, refl (γ * w)⟩
  have key := Graph.prob_position (j := j) prime (.of Cover.Points.isLattice_leaf Cover.Points.faithful_leaf) Cover.Points.spreads
    (compact.inter_right (isClosed_closure (s := W) |>.preimage cont)) (o.preimage cont) (fun _ m _ => by simp [inv m]) (fun _ h => b h.2) (half_pos e)
  rw [← map_measureReal_apply cont.measurable o.measurableSet, map_haar] at key
  replace small := ENNReal.toReal_le_add small.le (by simp) (by simp)
  rw [ENNReal.toReal_ofReal (half_pos e).le] at small
  refine le_trans ?_ (le_of_tendsto (Weight.tendsto_prob_ulim_eventually (𝒰 := 𝒰) (fun i => (Y i).gauss.mean) fun i x => place c (Graph.position j (Y i) (M i) x) ∈ W)
    ((big.eventually key).mono fun i h => (Weight.prob_mono _ ?_).trans ((h (Y i) (bumps i) (circle i)).trans (by unfold Measure.real; linarith))))
  · rw [← mean]; exact m.prob_mono fun x h => t x (oW.mem_nhds (a h))
  · exact fun x h => let ⟨γ, m⟩ := co (Graph.position j (Y i) (M i) x); ⟨γ, γ.2, m, subset_closure (s := W) ((inv γ.2 _).symm ▸ h)⟩

set_option maxHeartbeats 500000 in
theorem located {o t} (𝓕 : Fixed B K 𝒦 (fun i => (V i).K) c o t) {φ} (ergodic size const chow) {a : (Full D)ˣ} {κ : SL(n, ℚ_[ℓ]) ≃ₜ* SL(n, ℚ_[ℓ])} (away : c.away a = 1)
    (mat : (c.mat a).1 = .diagonal (Cover.Points.step j)) (conj : ∀ b, (c.mat a).1 * (κ b).1 = b.1 * (c.mat a).1) (tubular : ∀ i, ∃ J, Cover.Points.Tubular (Y i) J)
    (fixed : ∀ i, ∀ᵐ z, Cover.Points.fixed (Y i) z ∈ Map.good (Y i) 𝓕.marks 𝓕.const ∧ ∀ q : 𝔰.Coord,
      Map.value (Y i) 𝓕.marks 𝓕.const (Cover.Points.fixed (Y i) z) q.1 (a * q.2.1, q.2.2) =
        𝓕.ext i (𝔰.values ((𝓕.circle i).P.diag.comp 𝓕.const) (c.fixed (𝓕.circle i).P.V o (𝓕.circle i).F.pt z) q))
    (lists : ∀ i (r : Fin 2 → ℕ), ∀ᶠ x in (deep (Y i).toric (r ·)).mean.ae, x ∈ Map.good (Y i) 𝓕.marks 𝓕.const ∧ ∀ g (q : 𝔰.Coord),
      (φ i ((Y i).toric.move g x) : SitedFieldEmbedding Fn (V i).K) (B.far (𝔰.coord q)) = Map.value (Y i) 𝓕.marks 𝓕.const ((Y i).toric.move g x) q.1 (a * q.2.1, q.2.2)) (w) :
    𝓕.Located κ (𝒰 := 𝒰) ⟨fun i => (Y i).toFibre, fun i => (Y i).toric, ergodic, size, φ, const, chow, fun i x => place c (Graph.position j (Y i) (M i) x)⟩ w (place c w) := by
  intro W mW
  have op := isOpenQuotientMap_place c
  have inv {γ} (m : γ ∈ leafLattice c.𝔭) (w) := (place_eq c).2 ⟨γ, m, refl (γ * w)⟩
  obtain ⟨N, mN, closed, sub⟩ := exists_mem_nhds_isClosed_subset (op.isOpenMap.image_mem_nhds mW)
  obtain ⟨A, ⟨oA, ⟨U, stable⟩, -⟩, mA, h⟩ := Graph.exists_label (j := j) (B := place c ⁻¹' N) prime (.of Cover.Points.isLattice_leaf Cover.Points.faithful_leaf)
    (fun _ m _ => by simp [inv m]) (op.continuous.tendsto w mN)
  refine ⟨_, op.isOpenMap.image_mem_nhds (oA.mem_nhds mA), 2 * ℓ ^ j, by positivity, fun D => ?_⟩
  filter_upwards [big.eventually h, big.eventually_ge_atTop (5 * D)] with i h far
  obtain ⟨e, int, unit, ρ, ρ0, small⟩ := h (Y i) (bumps i) (circle i)
  have : Local.Unbounded (𝒱 i) := ⟨_, tendsto_natCast_atTop_atTop.comp (Unbounded.out (l := (𝒱 i).1)).choose_spec⟩
  replace int := Fibre.integral_iff.2 int
  have eq : (2 : ℝ) • Divisor.term (n := n) (ℓ ^ j) 0 = .std n ![2 * ℓ ^ j, 2] := by simp [Divisor.term, Divisor.std_apply]
  refine ⟨e, (Y i).gauss.integral_iff.2 (((Y i).gauss.integral_iff.1 int).change ((Y i).forms_mono ?_ int.1) ?_), unit.mono fun x h ⟨z, m, e⟩ => h ?_,
    fun b mb S mS α _ l θ θ0 ε ε0 => ?_⟩
  · rw [eq, ← sub_nonneg, ← map_sub]; exact Divisor.std_nonneg (Fin.forall_fin_two.2 ⟨by simp, by simpa using one_le_pow₀ Leaf.ell_gt.le⟩)
  · rw [height_gauss (Y i).toric, eq, ← (Y i).toric.vertex_zero, height_std _ (one_mem _) le_rfl fun _ => rfl]
  · obtain ⟨γ, k, e⟩ := (place_eq c).1 e.symm
    simpa [Prod.mk_one_one, e] using stable γ k 1 (one_mem _) z m
  let v (x) := Lin.Sub.pi fun k => perm (l k).1 (Map.value (Y i) 𝓕.marks 𝓕.const x (l k).2.1 (a * ((c.lift (1, κ b⁻¹)).1 * (l k).2.2.1), (l k).2.2.2))
  let P (x) := ∃ z ∈ W, z.2 * κ b ∈ S ∧ distMod θ (v x) (.pi fun k => 𝓕.val (c.lift z) (z.2 * κ b) (l k) i) ≤ ε
  obtain ⟨_, tubular⟩ := tubular i
  have local' : ∀ᵐ z, {x | x ∈ Map.good (Y i) 𝓕.marks 𝓕.const → P x ∨ ∃ z, place c (z * (1, κ b⁻¹)) ∉ N ∧ Cover.Points.Near (Y i) ρ x z} ∈ around (Y i) z := by
    filter_upwards [ae_all_iff.2 fun γ : Gamma SteinbergForms.D => (measurePreserving_mul_left _ (c.rat γ)).quasiMeasurePreserving.ae
      ((fixed i).and (Measure.quasiMeasurePreserving_snd.ae mS))] with z h
    by_cases m : place c (z * (1, κ b⁻¹)) ∈ N
    swap
    · exact Cover.Points.mem_around.2 ⟨ρ, ρ0, (((op.continuous.comp (continuous_mul_const _)).tendsto z).eventually (closed.compl_mem_nhds m)).mono
        fun z m _ n _ => .inr ⟨z, m, n⟩⟩
    obtain ⟨w, mw, e⟩ := sub m
    obtain ⟨_, ⟨γ, rfl⟩, rfl⟩ := (place_eq c).1 e
    obtain ⟨⟨good, val⟩, s⟩ := h γ
    have t : Tendsto (fun x => distMod θ (v x) (v (Cover.Points.fixed (Y i) (c.rat γ * z)))) (around (Y i) (c.rat γ * z) ⊓ 𝓟 (Map.good (Y i) 𝓕.marks 𝓕.const)) (𝓝 (∑ _ : α, 2 * 0)) := by
      simp only [v, distMod_pi]
      refine tendsto_finsetSum _ fun k _ => ((Map.tendsto_value good (l k).2.1 (a * ((c.lift (1, κ b⁻¹)).1 * (l k).2.2.1), (l k).2.2.2) θ θ0).const_mul 2).congr'
        (mem_inf_of_right fun x g => ?_)
      rw [Set.mem_ofPred]; beta_reduce
      rw [distMod_comm, distMod_eq_two_excMod _ _ θ0]; simp [Map.rk_value_eq g, Map.rk_value_eq good]
    filter_upwards [(Cover.Points.tendsto_shift (c.rat γ) z).eventually (eventually_inf_principal.1 (t.eventually_le_const (u := ε) (by simpa)))] with x h g
    obtain ⟨g, e⟩ := Map.value_shift (γ := c.rat γ) g ⟨γ, rfl⟩
    refine .inl ⟨c.rat γ * z * (1, κ b⁻¹), by rw [mul_assoc]; exact mw, by simpa using! s, le_of_eq_of_le (congrArg₂ _ (by simp only [v, e]) (congrArg _ (funext fun k => ?_))) (h g)⟩
    have val := val ((l k).2.1, ⟨(c.lift (1, κ b⁻¹)).1, Scope.Sym.unit (𝔰.ofNormOne (c.lift (1, κ b⁻¹)))⟩ * (l k).2.2.1, (l k).2.2.2)
    simp only [Subgroup.coe_mul] at val
    simp only [val]
    simp only [Fixed.val, Scope.values, fixed_eq_line, shift, Prod.snd_mul, map_inv, inv_mul_cancel_right, map_mul c.lift, Subgroup.coe_mul, mul_assoc, inv_mul_cancel, mul_one]
  obtain ⟨r, thick⟩ := eventually_atTop.1 (tubular.thick local' ε0)
  obtain ⟨g, thick⟩ := thick (⌈r ·⌉₊) fun _ => Nat.le_ceil _
  have toward : Toward (n := n) fun k i => if i = 0 then 0 else ⌈r k⌉₊ := ⟨fun _ _ => by dsimp; positivity, by simp⟩
  refine ⟨g, _, toward, le_trans ?_ thick⟩
  rw [translate, Weight.prob_map]
  refine Weight.prob_mono_ae (deep (Y i).toric (⌈r ·⌉₊)).mean ?_
  specialize small b⁻¹ (κ b⁻¹) (fun u v => ⟨by simpa [Wall.mat] using! norm_entry (inv_mem_near mb) 0 u v, by simpa [Wall.mat] using! norm_entry mb 0 u v⟩)
    (by rw [← map_inv, inv_inv, ← mat, conj])
  filter_upwards [lists i (⌈r ·⌉₊), (deep (Y i).toric _).ae_le (((Y i).toric.tendsto_move (g, 1)).eventually small),
    weight_translate (Y i).toric g (inv_mem_near mb) toward (ℓ ^ j)] with x ⟨good, val⟩ small weight ⟨n₁, n₂⟩ γ m h
  have mv : (Y i).toric.move (g, b⁻¹) x = (Y i).toric.move (1, b⁻¹) ((Y i).toric.move (g, 1) x) := by rw [← (Y i).toric.move_mul]; simp
  obtain ⟨good, e⟩ := Map.value_shift (Map.good_move good (g, 1)) m
  obtain ⟨z, w, s, d⟩ | ⟨z, o, near⟩ := h good
  · have comm : (c.lift (1, b⁻¹)).1 * a = a * (c.lift (1, κ b⁻¹)).1 := c.adele_ext (by simp [away]) (Units.ext (by simpa only [map_mul, c.mat_lift] using! (conj b⁻¹).symm))
    refine n₂ ⟨z, w, s, le_of_eq_of_le (congrArg (distMod θ · _) ?_) d⟩
    simp only [v, e, Lax.map_pi, Change.coord, SitedFieldEmbedding.map_perm, val]
    simp only [mv, Map.value_move (1, b⁻¹), ← mul_assoc, comm]
  have back : Cover.Points.shift (Y i) γ⁻¹ (Cover.Points.shift (Y i) γ ((Y i).toric.move (g, 1) x)) = (Y i).toric.move (g, 1) x := by simp [Cover.Points.shift]
  specialize small (γ⁻¹ * z) (by rwa [Set.mem_preimage, mul_assoc, inv (inv_mem m)]) (back ▸ near.shift γ⁻¹)
  rw [← mv] at small
  exact n₁ (small.mono (by linarith))

end SteinbergForms.Canonical.Types
