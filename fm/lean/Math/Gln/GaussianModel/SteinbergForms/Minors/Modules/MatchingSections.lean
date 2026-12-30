import Gln.GaussianModel.SteinbergForms.Minors.Modules.ThickDiagonal
import Gln.GaussianModel.SteinbergForms.Minors.Nets.EdgeIdeal
import Gln.GaussianModel.SteinbergForms.Minors.Nets.RootsAndLeaves
import Gln.GaussianModel.SteinbergRankThree.Surface.Profile.Area

noncomputable section
namespace SteinbergForms.Minors.Modules
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass RankTwoForms Filter Topology MeasureTheory Finset SteinbergRankThree.Half SteinbergRankThree.Lam
open SteinbergRankThree (AdicField)
open SteinbergRankThree.Picard (Line)
open Cell (simplex)
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι J J' : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [Fintype J']
  {R : Roots K ι} {A : R.At} {W : ι → Width} {w η : ℝ} {μ ξ : Lines ι} {N : Set 𝔾} {e : J → Edge ι} {n : J → ℕ} {s t : J → ℝ}

theorem sub_le_sub {ρ τ : σ → (ι → LeafGroup) → (ι → Hs₂) → ℝ≥0} (C : ℝ≥0) (h : ∀ᶠ i in σ.𝒰, ∀ g z, ρ i g z ≤ C ^ expo w i * τ i g z) : A.sub ρ ≤ A.sub τ := by
  obtain ⟨t, c⟩ := ((IsWeight.const (σ := σ) (H := LeafGroup) (P := Cl) C).power (.expo w)).le 0 1
  refine Label.Source.sub_mono _ (inf_le_inf_left _ (Submodule.span_le.2 fun x (m : SteinbergRankThree.Lam.Cuts.Le ..) => SteinbergRankThree.Lam.Cuts.mem_span_le.2 ⟨t, m.mono fun _ => ?_⟩))
  filter_upwards [c, h] with i c h g _ z _
  grw [h, c 0 ⟨by simp [coord], fun _ => False.elim⟩]

theorem line_mono (h : μ.1.Below ξ.1) : A.line W w μ ≤ A.line W w ξ := h.le.elim fun C l => sub_le_sub (w := w) C <| .of_forall fun i g z => by
  simp only [Pi.mul_apply, Line.weight]; grw [l, mul_pow, mul_left_comm]

variable (A W w μ) in
structure Has : Prop where
  zero_le : 0 ≤ W
  nonneg : 0 ≤ w
  eq (a j) : A.w a j = W a j + degree μ a j * w

theorem Has.holds (h : Has A W w μ) : A.Holds W w μ := Roots.At.holds μ h.zero_le h.nonneg h.eq

theorem Has.metric (h : Has A W w μ) : ∀ᶠ i : σ in σ.𝒰, ∀ g z, A.framings.metric i g z = spare W i g z * (canonicalPowerProduct₂ ι (degree μ)).1.ω g z ^ expo w i := by
  filter_upwards [spare_eq h.zero_le h.holds.le, canons_weight (degree μ) w] with i a b g z
  rw [show A.w - W = fun a j => degree μ a j * w by ext; simp [h.eq]] at a
  exact (a g z).trans (congrArg _ congr($b g z).symm)

variable (e n μ) in
def Vanishes : Prop := ∀ g z, μ.1.ω g z = (canonicalPowerProduct₂ ι (degree μ)).1.ω g z * ∏ j, (e j).gap g z ^ n j

theorem weight_eq (e : J → Edge ι) (n : J → ℕ) (w : ℝ) :
    ∀ᶠ i : σ in σ.𝒰, ∀ g z, Edge.weight e (n · * w) i g z = (∏ j, (e j).gap g z ^ n j) ^ expo w i :=
  (eventually_all.2 fun j => eventually_exponent_nat_mul (n j) w).mono fun i h g z => by simp only [Edge.weight, h, pow_mul, prod_pow]

def Small (N : Set 𝔾) (e : Edge ι) : Prop := ∃ g : 𝔾, closure (LeafGroup.toTranslationGroup '' e.U) ⊆ interior ((g * ·) ⁻¹' N)

theorem isCompact_closure (e : Edge ι) : IsCompact (closure (LeafGroup.toTranslationGroup '' e.U)) :=
  (e.bounded.image LeafGroup.continuous_groupInclusion).closure_of_subset (Set.image_mono subset_closure)

theorem eventually_small (m : N ∈ 𝓝 1) : ∃ V ∈ 𝓝 (1 : LeafGroup), ∀ (e : Edge ι) u, (∀ g ∈ e.U, u⁻¹ * g ∈ V) → Small N e := by
  obtain ⟨V, v, c, l⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.2 m)
  exact ⟨_, LeafGroup.continuous_groupInclusion.tendsto' 1 1 (map_one _) v, fun e u h => ⟨LeafGroup.toTranslationGroup u⁻¹,
    (closure_minimal (Set.image_subset_iff.2 fun g k => by simpa using h g k) (c.preimage (continuous_const_mul (LeafGroup.toTranslationGroup u⁻¹)))).trans
      ((Set.preimage_mono l).trans (preimage_interior_subset_interior_preimage (continuous_const_mul _)))⟩⟩

theorem exists_edges (m : N ∈ 𝓝 1) (ξ : Lines ι) : ∃ (J : Type) (_ : Fintype J) (e : J → Edge ι) (C : ℝ≥0), (∀ j, Small N (e j)) ∧
    ∀ g z, (canonicalPowerProduct₂ ι (degree ξ)).1.ω g z * ∏ j, (e j).gap g z ≤ C * ξ.1.ω g z := by
  obtain ⟨ν, mem, f, C, l⟩ := ξ.2
  suffices ∃ (k : _) (J : Type) (_ : Fintype J) (e : J → Edge ι), ν.factor = (canonicalPowerProduct₂ ι k).1.factor ∧ (∀ j, Small N (e j)) ∧
      ∀ g z, (canonicalPowerProduct₂ ι k).1.ω g z * ∏ j, (e j).gap g z ≤ ν.ω g z from
    have ⟨k, J, i, e, a, b, c⟩ := this; ⟨J, i, e, C, b, fun g z => degree_eq (f.symm.trans a) ▸ (c g z).trans (l g z)⟩
  clear f l
  induction mem using AddSubmonoid.closure_induction with
  | zero => exact ⟨0, Empty, inferInstance, Empty.elim, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨k, J, _, e, a, s, l⟩ := a; obtain ⟨k', J', _, e', b, s', l'⟩ := b
    exact ⟨k + k', J ⊕ J', inferInstance, Sum.elim e e', by ext; simp [a, b], Sum.rec s s', fun g z => by
      simpa [mul_mul_mul_comm] using mul_le_mul' (l g z) (l' g z)⟩
  | mem _ h =>
    obtain ⟨⟨a, j⟩ | e, rfl⟩ := h
    · exact ⟨Pi.single a (Pi.single j 1), Empty, inferInstance, Empty.elim, by rw [canons_single]; simp [Pi.single_apply, basic, -Fin.sum_univ_two]⟩
    obtain ⟨V, v, small⟩ := eventually_small (ι := ι) m
    obtain ⟨S, -, cover⟩ := e.bounded.elim_nhds_subcover (fun u => interior ((u⁻¹ * ·) ⁻¹' V)) fun u _ =>
      interior_mem_nhds.2 ((continuous_const_mul _).tendsto' _ _ (inv_mul_cancel u) v)
    let part (u : S) : Edge ι := { e with
      U := e.U ∩ interior ((u.1⁻¹ * ·) ⁻¹' V), measurable := e.measurable.inter measurableSet_interior
      bounded := e.bounded.closure_of_subset (Set.inter_subset_left.trans subset_closure), sparse := e.sparse.mono le_rfl Set.inter_subset_left }
    refine ⟨_, S, inferInstance, part, (congrArg Line.factor e.twist_eq :), fun u => small _ u fun _ h => interior_subset (s := (u.1⁻¹ * ·) ⁻¹' V) h.2, fun g z => ?_⟩
    rw [← e.twist_eq]
    refine mul_le_mul_right ((eq_or_ne (e.gap g z) 1).elim (fun h => h ▸ prod_le_one fun _ _ => Edge.gap_le_one ..) fun h => ?_) _
    obtain ⟨γ, p, eq⟩ := e.exists_gap_eq h
    obtain ⟨u, k, i⟩ := Set.mem_iUnion₂.1 (cover (subset_closure p))
    exact (prod_le_prod_of_subset_of_le_one (subset_univ {⟨u, k⟩}) fun _ _ _ => Edge.gap_le_one ..).trans
      (by rw [prod_singleton, eq]; exact (part ⟨u, k⟩).gap_le ⟨p, i⟩)

@[simps] def tuple (A : R.At) : Tuple K 𝔾 Lam.Point ι := ⟨A.frame, A.framings.disjoint⟩

theorem tuple_space (A : R.At) : (tuple A).space = A.source.space := by rw [Tuple.space, inf_univ_eq_iInf]; exact A.framings.space_eq.symm

abbrev ideal (A : R.At) (e : Edge ι) (t : ℝ) : K.Sub Unit := thick (G := 𝔾) (LeafGroup.toTranslationGroup '' e.U) t (A.frame e.a) (A.frame e.b)

theorem Vanishes.line_le (v : Vanishes μ e n) (h : Has A W w (ξ + μ)) (j) : A.line W w (ξ + μ).1 ≤ ideal A (e j) (n j * w) := le_iInf fun ⟨s, f⟩ => by
  obtain ⟨C, l⟩ := (below_canons ξ).le
  refine (sub_le_sub (w := w) C ?_).trans (Edge.ideal_weight_le A.framings e (t := (n · * w)) j fun u p => ⟨f.support_smul s p.ne', ?_⟩)
  · filter_upwards [h.metric, weight_eq (σ := σ) e n w] with i a b g z
    simp only [a, b, Pi.mul_apply, Line.weight, map_add, AddSubmonoid.coe_add, Line.add_ω, v g z]
    grw [l]; exact le_of_eq (by ring)
  simpa using (mul_le_of_le_one_right le_sup_right (f.le_one u)).trans (sup_le s.2.le (mul_nonneg (n j).cast_nonneg h.nonneg))

variable (X : Variety K 𝔾 Lam.Point) (eq : X.frames = Lam.frames K)

variable (e) in
structure Matching : Prop where
  injective : Function.Injective (Sum.elim (e · |>.a) (e · |>.b))
  small (j) : Small X.nhd (e j)
  null (j) : volume (frontier (LeafGroup.toTranslationGroup '' (e j).U)) = 0

variable {X} in
theorem Matching.comp (m : Matching e X) {f : J' → J} (i : f.Injective) : Matching (e <| f ·) X :=
  ⟨by simpa only [Sum.elim_comp_map] using! m.injective.comp (i.sumMap i), fun _ => m.small _, fun _ => m.null _⟩

variable (t) in
structure Thin : Prop where
  bound (j) : X.bound * t j ≤ 1
  cost : Lam.unitThicknessEdgeWidthCost * ∑ j, t j < rate⁻¹
  twist : unitThicknessGraphCostWidth * ∑ j, t j < rate⁻¹

theorem eventually_thin : ∀ᶠ t : J → ℝ in 𝓝 0, Thin t X := by
  have k (c : ℝ) := (Continuous.tendsto' (f := fun t : J → ℝ => c * ∑ j, t j) (by fun_prop) 0 _ (by simp)).eventually_lt_const (inv_pos.2 rate_pos)
  filter_upwards [eventually_all.2 fun j => (Continuous.tendsto' (f := fun t : J → ℝ => X.bound * t j) (by fun_prop) 0 _ (by simp)).eventually_le_const one_pos,
    k Lam.unitThicknessEdgeWidthCost, k unitThicknessGraphCostWidth] with t using .mk

include eq

theorem exc_source_space_le_area (wide : ∀ a j, rate⁻¹ ≤ A.w a j) (e : Edge ι) {g : 𝔾} {U} (f : Bump U) (l : U ⊆ (g * ·) ⁻¹' X.nhd) (p : 0 ≤ w) (thin : X.bound * w ≤ 1) :
    exc A.source.space (e.D A.framings (w • f.1)) ≤ 3 ^ (2 * m) * (simplex (w • f.1)).area * rk A.source.space :=
  tuple_space A ▸ excess_space_le₂ (S := X) (T := tuple A) (fun _ => eq ▸ Lam.Framing.frame_mem _) (fun a j => (inv_le_iff_one_le_mul₀' rate_pos).1 (wide a j)) e.ne
    (supp_simplex (X.compact_nhd.isClosed.preimage (continuous_const_mul g)) ((f.support_smul w).trans l))
    ((smul_le_smul_of_nonneg_left (peak_simplex_le (f.smul_le p)) X.bound_pos.le).trans fun _ => thin)

theorem Matching.eventually_excess_le_mul_rank (sp : Lam.Sparse Lam.graphSpread X.nhd)
    (h : Matching e X) (thin : Thin t X) (l : ∀ j, s j ∈ Set.Ico 0 (t j)) {e' : J' → Edge ι} (small : ∀ j, Small X.nhd (e' j))
    (p : 0 < η) : ∀ᶠ w in 𝓝 0, 0 ≤ w → ∀ {R : Roots K ι} (A : R.At), (∀ a j, rate⁻¹ ≤ A.w a j) → exc (A.source.space ⊓ ⨅ j, ideal A (e j) (t j))
      (A.source.sub (A.framings.sectionsIn (Edge.weight e s * Edge.weight e' fun _ => w))) ≤ η * rk A.source.space := by
  obtain ⟨δ, d, total⟩ := exists_pos_mul_lt p (Fintype.card (J ⊕ J') * 3 ^ (2 * m))
  choose r lo hi using fun j => exists_between (l j).2
  have r0 (j) := (l j).1.trans_lt (lo j)
  choose c sub using h.small; choose c' sub' using small
  choose f g big area le using fun j => exists_above (Ω := K) (G := 𝔾) (P := Lam.Point) (isCompact_closure (e j)) (h.null j) (sub j) (r0 j) (hi j) d
  choose f' one using fun j => exists_bump (G := 𝔾) (isCompact_closure (e' j)) (sub' j)
  have near {f : ℝ → ℝ} {b} (c : Continuous f) (l : f 0 < b) : ∀ᶠ x in 𝓝 0, f x < b := (c.tendsto 0).eventually_lt_const l
  obtain ⟨x, x0, x1, room, thin', cost⟩ := ((near (f := (Fintype.card J' * ·)) (b := 1) (by fun_prop) (by simp)).and <|
    (eventually_all.2 fun j => near (f := fun x => s j - r j * (1 - Fintype.card J' * x)) (b := 0) (by fun_prop) (by simp [lo])).and <|
    (eventually_all.2 fun j => (near (f := (X.bound * ·)) (b := 1) (by fun_prop) (by simp)).and
      (near (f := (· ^ (2 * m) * (simplex (f' j).1).area)) (b := δ) (by fun_prop) (by simpa [NeZero.ne m]))).and <|
    near (f := fun x => Lam.unitThicknessEdgeWidthCost * (∑ j, t j + ∑ _ : J', x)) (b := rate⁻¹) (by fun_prop) (by simpa using thin.cost)).exists_gt
  filter_upwards [eventually_lt_nhds (mul_pos x0 x0),
    near (f := fun x => unitThicknessGraphCostWidth * (∑ j, t j + ∑ _ : J', x)) (b := rate⁻¹) (by fun_prop) (by simpa using thin.twist)] with w tiny twist w0 R A wide
  have sparse {g : 𝔾} (f : Bump ((g * ·) ⁻¹' X.nhd)) (s : ℝ) : Lam.Sparse Lam.graphSpread (simplex (s • f.1)).supp := fun a b =>
    (sp (g * a) b).mono fun _ k => by
      simpa [mul_assoc] using supp_simplex (X.compact_nhd.isClosed.preimage (continuous_const_mul g)) (f.support_smul s) k
  have above : Edge.Above A.framings (Sum.elim e e') (Sum.elim (fun j => r j • (f j).1) fun j => x • (f' j).1) (Sum.elim r fun _ => x) := by
    refine ⟨Sum.rec (fun j => sparse (f j) _) fun j => sparse (f' j) _, ?_,
      fun a i => lt_of_le_of_lt ?_ (cost.trans_le (wide a i))⟩
    · rintro (j | j) u k
      exacts [by simpa [(r0 j).le] using le_mul_of_one_le_right (r0 j).le (big j _ ⟨u, k, rfl⟩), by simp [one j _ (subset_closure ⟨u, k, rfl⟩)]]
    rw [Fintype.sum_sum_type]; gcongr with j
    exacts [(Divisor.peak_le.2 ((f j).smul_le (r0 j).le)).trans (hi j).le, Divisor.peak_le.2 (Bump.smul_le _ x0.le)]
  have key := above.le_ideal_mul (t := s) (t' := fun _ => w) ⟨h.injective.comp Sum.inr_injective, fun j k => h.injective.ne (Sum.inr_ne_inl (a := k) (b := j))⟩
    x0.le x1.le (fun j => ⟨(l j).1, sub_neg.1 (room j)⟩) (fun _ => ⟨w0, tiny⟩) fun a i => lt_of_le_of_lt (by gcongr; exact (l _).2.le) (twist.trans_le (wide a i))
  let D := Sum.elim (fun j => (e j).D A.framings (r j • (g j).1)) fun j => (e' j).D A.framings (x • (f' j).1)
  have each : ∀ j, exc A.source.space (D j) ≤ 3 ^ (2 * m) * δ * rk A.source.space := by
    have := rk_nonneg A.source.space
    rintro (j | j)
    · exact (exc_source_space_le_area X eq wide _ _ le_rfl (r0 j).le (by grw [← thin.bound j, ← hi j]; exact X.bound_pos.le)).trans (by grw [area])
    refine (exc_source_space_le_area X eq wide _ _ le_rfl x0.le (thin' j).1.le).trans ?_
    grw [simplex_smul x0, Cell.area_smul, max_eq_left x0.le, ← (thin' j).2]
  refine (excess_mono₃ le_rfl (le_trans (b := A.source.space ⊓ _) (a := (A.source.space ⊓ ⨅ j, ideal A (e j) (t j)) ⊓ ⨅ j, D j) ?_ key)).trans ?_
  · exact le_inf (inf_le_of_left_le inf_le_left) (le_inf (le_iInf fun j => le_trans (inf_le_inf (inf_le_of_right_le (iInf_le _ j))
      (iInf_le D (.inl j))) (le j _ _ (A.framings.disjoint (e j).ne))) (le_iInf fun j => inf_le_of_right_le (iInf_le D (.inr j))))
  grw [excess_inf_le₂, excess_self₃, excess_mono₃ inf_le_left le_rfl, excess_iInf_le_sum each (hasSum_fintype _)]
  simpa [mul_assoc] using mul_le_mul_of_nonneg_right total.le (rk_nonneg A.source.space)

end SteinbergForms.Minors.Modules
