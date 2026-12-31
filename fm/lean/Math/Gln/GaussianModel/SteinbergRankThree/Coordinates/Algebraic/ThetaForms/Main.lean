import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.ThetaForms.ThetaSection
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.ThetaForms.JetSurjectivity
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.ThetaForms.Slice.Main
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.UpperBound.Main
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.LowerBound.Main
import Gln.GaussianModel.SteinbergRankThree.Surface.GenericRank

namespace SteinbergRankThree.Coordinates
open Filter Topology GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass RankTwoForms Half Lam MeasureTheory Theta
open scoped Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

namespace Theta.Forms

theorem onThinCells_all {ι : Type} [Finite ι] {Q : ι → ℝ → G → Hs → Set G → ℝ → Lam.Label K AffineLeaf Aff AffineTransversal → Prop} (h : ∀ k, OnThinCells (Q k)) :
    OnThinCells fun s g z Z η L => ∀ k, Q k s g z Z η L := fun c ρ => by
  choose V v η p B b h using fun k => h k c ρ
  obtain ⟨e, q, l⟩ := (eventually_all.2 fun k => eventually_le_nhds (p k)).exists_gt
  exact ⟨_, iInter_mem.2 v, e, q, _, isCompact_iUnion b, fun s ps g x z y Z i m η' j L w k =>
    h k s ps g x z y Z (i.trans (Set.smul_set_mono (Set.iInter_subset V k))) m η' ⟨j.1, by grw [j.2, l k]⟩ L (Set.iUnion_subset_iff.1 w k)⟩

theorem onThinCells_and {Q Q' : ℝ → G → Hs → Set G → ℝ → Lam.Label K AffineLeaf Aff AffineTransversal → Prop} (h : OnThinCells Q) (k : OnThinCells Q') :
    OnThinCells fun s g z Z η L => Q s g z Z η L ∧ Q' s g z Z η L := fun c => by
  simpa using onThinCells_all (Q := ![Q, Q']) (Fin.forall_fin_two.2 ⟨h, k⟩) c

theorem eventually_excess_kernel_le_add {S : Surface K 𝔾 Lam.Point} {T ψ} (f : S.Fits T ψ) (X y) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ x in S.generic, exc X (T.K y ψ) ≤ exc X (T.K x ψ) + ε := by
  have t := S.tendsto_rk_inf (fun _ : Unit => f.toWide) (pi fun _ => X)
  simp only [Frame.block, ← Lin.Sub.pi_inf, rk_pi, Fintype.sum_unique] at t
  filter_upwards [t.eventually_le_const (lt_add_of_le_of_pos (ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => rk_nonneg _⟩ y) p)] with x l
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm X, inf_comm X]; linarith

theorem eventually_margin {A} (t : IsThickness A) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), δ * mass A < ε ∧ (1 + δ) * (mass A - ε) < (mass fun u => A u - |δ|) - δ :=
  have := ((t.family (X := ℝ)).sub continuous_abs abs_nonneg).continuous_mass
  .and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa))
    (ContinuousAt.eventually_lt (by fun_prop) (this.sub continuous_id).continuousAt (by simpa))

theorem Shape.le_area_lower {U δ} (P : Shape U δ) {ε : ℝ} (p : 0 < ε) (q : ε < 1 / 3) (l : δ ≤ ε ^ 2) :
    (1 - ε) * (ε ^ 2 • P.α).area ≤ ((ε ^ 2 • P.α).lower (ε ^ 4)).area := by
  have h := haarRatio_pos
  have a : P.α.area ≤ (1 + ε ^ 2) * volume.real (onLeaf 1 '' P.Z₀) :=
    le_of_mul_le_mul_left (by grw [P.area_le, l, volume_onLeaf 1]; linarith) h
  have : 0 ≤ 1 - ε := by linarith
  have : 0 ≤ 1 - ε ^ 2 := by nlinarith
  refine le_trans ?_ (Divisor.le_area (c := ε ^ 2 * (1 - ε ^ 2)) (V := onLeaf 1 '' P.Z₀) (by positivity) (Set.forall_mem_image.2 fun g m => ?_))
  · have k : (1 - ε) * (1 + ε ^ 2) ≤ (1 - ε ^ 2) ^ 2 := by nlinarith [pow_pos p 3, pow_pos p 4]
    grw [Divisor.area_smul, max_eq_left (sq_nonneg ε), a, mul_pow, ← k]; linarith
  · simp [P.eq_one g m, sq_nonneg, (pow_pos p 4).le]; left; linarith

end Theta.Forms

open Forms in
theorem presents_of_framings (S : Surface K 𝔾 Lam.Point) {O : Set G} (o : O ∈ 𝓝 1)
    (frames : ∀ w > 0, ∃ F : Framing K, F.frame ∈ S.frames ∧ F.w = w ∧ O ⊆ F.label.window)
    (labels : ∀ B, IsCompact B → ∃ L : Lam.Label K AffineLeaf Aff AffineTransversal, B ⊆ L.window) : Presents S := by
  intro V cV H
  obtain ⟨N, cN, nN, sq⟩ : ∃ N, IsCompact N ∧ N ∈ 𝓝 1 ∧ N * N ⊆ O :=
    let ⟨_, u, m⟩ := exists_nhds_one_split o; let ⟨N, n, l, c⟩ := local_compact_nhds u; ⟨N, c, n, Set.mul_subset_iff.2 fun _ a _ b => m _ (l a) _ (l b)⟩
  obtain ⟨ρ, cover⟩ := IsLamination.cocompact (P := Hs) (Γ := Γ) isOpen_interior ⟨1, mem_interior_iff_mem_nhds.2 nN⟩
  have cover (x) : ∃ g ∈ N, ∃ z ∈ region Hs ρ, place g z = x :=
    let ⟨g, z, e⟩ := exists_place x; let ⟨γ, a, b⟩ := cover g z; ⟨_, interior_subset a, _, b, (place_smul γ g z).trans e⟩
  obtain ⟨-, -, z₀, r₀, -⟩ := cover S.nonempty.some
  obtain ⟨V₀, n₀, C, pC, isolate⟩ := exists_isolates σ z₀
  obtain ⟨D, pD, slices⟩ := exists_slices K
  have := rate_pos
  obtain ⟨H', pH, lH⟩ : ∃ H' > 0, H ≤ H' := ⟨H ⊔ 1, by simp, by simp⟩
  refine ⟨rate * (C * (D * (1 + H'))), by positivity, fun J _ A t bound w ⟨pw, _⟩ => ?_⟩
  choose v pv large using fun a => exists_conditionsAt_eq K z₀ (t a)
  obtain ⟨w', lw, lv⟩ := ((eventually_ge_atTop w).and (eventually_all.2 fun a => eventually_ge_atTop (v a))).exists
  have st := (steep_div (c := 2 * Fintype.card J + 2) (by positivity)).comp steep_sq
  have narrow : ∀ᶠ η in 𝓝 0, η ≤ D * (1 + H') ∧ S.bound * η < rate * (C * (D * (1 + H'))) :=
    (eventually_le_nhds (by positivity)).and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by rw [mul_zero]; positivity))
  filter_upwards [Ioo_mem_nhdsGT (one_div_pos.2 three_pos), (tendsto_pow_nhdsGT two_ne_zero).eventually (narrow.filter_mono nhdsWithin_le_nhds),
    st.eventually ((steep_upper K t pw cN ρ).and (steep_lower K t pw cN ρ)),
    eventually_all.2 fun a => ((steep_div two_pos).comp st).eventually (steep_lower K (fun _ : Unit => t a) (pv a) cN ρ)]
    with ε ⟨pε, third⟩ ⟨l₁, l₂⟩ both each
  dsimp only [Function.comp] at both each
  have pe : 0 < ε / (2 * Fintype.card J + 2) := by positivity
  have le : (2 * Fintype.card J + 1) * (ε / (2 * Fintype.card J + 2)) < ε := by field_simp; linarith
  generalize ε / _ = e at pe le both each
  have pη := pow_pos pε 2
  obtain ⟨δ, pδ, lδ, margin⟩ := ((eventually_le_nhds pη).and (eventually_all.2 fun a => eventually_margin (t a) (half_pos pe))).exists_gt
  rw [abs_of_pos pδ] at margin
  have less (a) : (fun (_ : Unit) u => A a u - δ) ≤ fun _ => A a := fun _ _ => sub_le_self _ pδ.le
  obtain ⟨V₁, n₁, B, cB, thin⟩ := (both.1.and (both.2 A t le_rfl)).and (onCells_all fun a => each a _ (fun _ => (t a).sub_const pδ.le) (less a))
  clear both each
  obtain ⟨U, nU, lN, lV₀, lV₁, lS⟩ : ∃ U ∈ 𝓝 1, U ⊆ N ∧ U ⊆ V₀ ∧ U ⊆ V₁ ∧ U ⊆ onLeaf 1 ⁻¹' S.nhd := by
    simp only [← Set.subset_inter_iff, exists_mem_subset_iff, inter_mem_iff]
    exact ⟨nN, n₀, n₁, (continuous_onLeaf 1).tendsto' 1 1 (by simp [onLeaf]) S.nhd_mem⟩
  obtain ⟨P⟩ := nonempty_shape nU pδ
  obtain ⟨M₀, window⟩ := labels _ (cB.union ((cN.mul cN).prod cV.neg))
  refine ⟨_, P.le_area_lower pε third lδ, fun s ps => ?_⟩
  generalize ε ^ 2 = η at pη l₁ l₂ thin ⊢
  rw [show s • η • P.α = (s * η) • P.α by ext; simp [ps.le, pη.le, (mul_pos ps pη).le, mul_assoc]]
  obtain ⟨θ, iso⟩ := isolate (D * (s + s * H')) (by positivity)
  obtain ⟨F, mem, width, lO⟩ := frames (C * (D * (s + s * H'))) (by positivity)
  have lO := ((Set.mul_subset_mul_left lN).trans sq).trans lO
  obtain ⟨M, same, sites, slices⟩ := slices F.label.toCuts M₀ F.source.countable (Set.union_subset F.source.label_subset F.source.chart_subset)
    P.compact₀ ((P.le₀.trans (Set.subset_mul_right _ (mem_of_mem_nhds nN))).trans lO) P.pos₀ P.compact₁ (s * H') (by positivity)
  rw [← same, Set.union_subset_iff] at window
  have t' (a) : IsThickness ((s • A) a) := (t a).const_mul ps.le
  have Φ (a) : Form F.frame M.toCuts (thetas M s (s * w')) P N z₀ (s * η) ((s • A) a) fun u => s * (A a u - δ) := Classical.choice <| by
    obtain ⟨X⟩ := slices _ (t' a) (fun u => mul_le_mul_of_nonneg_left (by have := bound a u; grind) ps.le) (s * δ) (by positivity) s ps
    simp only [mul_sub]
    exact nonempty_form X (width ▸ iso) lV₀ (by positivity) (by grw [l₁]; linarith) (t' a).continuous.measurable sites lO
      ((Set.prod_mono (Set.mul_subset_mul_left lN) fun u k => (bound a (-u) (pos_of_mul_pos_right k ps.le)).2).trans window.2) _
  have width : F.frame.width = s * (rate * (C * (D * (1 + H')))) := by rw [F.frame_width, width]; ring
  have fits : S.Fits F.frame ((s * η) • P.α) := ⟨mem, ((Divisor.tsupport_smul_subset ..).trans P.support_le).trans
    (Set.image_subset_iff.2 (P.le.trans lS)), by
      have := S.one_le_bound
      grw [width, ← l₂, Divisor.peak_smul, Divisor.peak_le.2 P.le_one, max_eq_left (by positivity)]; linarith⟩
  have := M.unit_pos
  have := density_pos
  have pν : 0 < cellUnit M.toCuts P.Z₂ (s * η) := by have := P.pos₁.trans_le (measureReal_mono P.le₁ P.finite₂); unfold Theta.cellUnit; positivity
  have ν₁ : cellUnit M.toCuts P.Z₁ (s * η) ≤ cellUnit M.toCuts P.Z₂ (s * η) := by unfold Theta.cellUnit; grw [measureReal_mono P.le₁ P.finite₂]
  have ν₂ : cellUnit M.toCuts P.Z₂ (s * η) ≤ (1 + δ) * cellUnit M.toCuts P.Z₁ (s * η) := by unfold Theta.cellUnit; grw [P.near]; apply le_of_eq; ring
  have thin {g z Z} (x : g ∈ N) (y : z ∈ region Hs ρ) (l : Z ⊆ g • U) (m) :=
    thin s ps g x z y Z (l.trans (Set.smul_set_mono lV₁)) m (s * η) ⟨by positivity, le_rfl⟩ M window.1
  have scale (a) : mass ((s • A) a) = s ^ 3 * mass (A a) := mass_const_mul _ ps.le
  have low (a) : cellUnit M.toCuts P.Z₂ (s * η) * (s ^ 3 * (mass (A a) - e)) ≤ (Φ a).rankAt (point z₀) := by
    obtain n | n := le_total (mass (A a) - e) 0
    · grw [n, mul_zero, mul_zero]; exact exc_nonneg ..
    refine le_trans ?_ (((thin (mem_of_mem_nhds nN) r₀ (by simpa using P.le₁.trans P.le₂) P.compact₁.measurableSet).2 a (fun _ => ⊥)
      fun _ => (On _).bot).trans ((Φ a).le_rankAt (thetas_mono (by grw [lv a]))))
    have : 0 ≤ cellUnit M.toCuts P.Z₁ (s * η) := cellUnit_nonneg
    have k := Upper.conditionsAt_le_add (fun _ => (t a).sub_const pδ.le) (fun _ => t a) (less a) (pv a) le_rfl ps 1 z₀ fun _ => (⊥ : K.Sub Unit)
    rw [large a s ps, Fintype.sum_unique] at k
    grw [ν₂, mul_comm (1 + δ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ this
    have c := pow_pos ps 3
    linarith only [k, mul_lt_mul_of_pos_left (margin a).2 c, mul_pos c pδ, mul_pos c (mul_pos pδ pe)]
  refine ⟨F.frame, fits, width, fun a => (Φ a).const, joint (Φ · |>.code) ((thetas M s (s * w)).comap (Submodule.subtype _)), M.sites ∪ M.chart.sites,
    _, pν, M.countable.union (Finset.countable_toSet _), fun a => (Φ a).on_const, joint_le (fun a => (Φ a).range_le) _, fun a => ?_, ?_⟩
  · have x := (le_div_iff₀' pν).2 ((low a).trans ((Φ a).rankAt_le _))
    have y : _ ≤ s ^ 3 * (mass (A a) + e) := (div_le_iff₀' pν).2 ((Φ a).rk_le.trans (by
      have := mass_nonneg (A a); grw [scale, ν₁, ← (margin a).1.trans (half_lt_self pe)]; linarith))
    have : e * s ^ 3 ≤ ε * s ^ 3 := by gcongr; exact (le_mul_of_one_le_left pe.le (by simp)).trans le.le
    rw [abs_le]; constructor <;> linarith
  filter_upwards [eventually_all.2 fun a => eventually_excess_kernel_le_add fits (opSpan (Φ a).code.range) (point z₀) (mul_pos pν (mul_pos pe (pow_pos ps 3)))] with x h
  obtain ⟨g, x, z, y, rfl⟩ := cover x
  refine ⟨g, z, rfl, fun Y o => ?_⟩
  obtain ⟨⟨a, b⟩, -⟩ := thin x y (Set.smul_set_mono P.le₂) (P.isOpen₂.smul g).measurableSet
  have c := abs_le.1 ((abs_excess_sub_conditions_le Φ (fun a => (t' a).isRough) (thetas_mono (w := s * w) (by grw [lw])) x z o).trans
    (Finset.sum_le_card_nsmul _ _ (2 * (cellUnit M.toCuts P.Z₂ (s * η) * (e * s ^ 3))) fun a _ => by
      have : (Φ a).rankAt _ ≤ (Φ a).rankAt _ + _ := h a
      rw [scale]; linarith [low a]))
  rw [cellUnit_smul] at a b
  rw [nsmul_eq_mul, Finset.card_univ] at c
  have d := mul_lt_mul_of_pos_left le (mul_pos pν (pow_pos ps 3))
  rw [div_sub' pν.ne', abs_div, abs_of_pos pν, div_le_iff₀ pν, abs_le]
  constructor <;> linarith only [a Y o, b Y o, c.1, c.2, d]

theorem presents (S : Surface K 𝔾 Lam.Point) (h : Lam.frames K ⊆ S.frames) (L : Lam.Label K Hs Γ G) (m : 1 ∈ L.window)
    (labels : ∀ B, IsCompact B → ∃ L : Lam.Label K AffineLeaf Aff AffineTransversal, B ⊆ L.window) : Presents S :=
  presents_of_framings S (L.isOpen_window.mem_nhds m) (fun _ p => (L.exists_framing p).imp fun F e => ⟨h F.frame_mem, e.1, e.2.ge⟩) labels

end SteinbergRankThree.Coordinates
