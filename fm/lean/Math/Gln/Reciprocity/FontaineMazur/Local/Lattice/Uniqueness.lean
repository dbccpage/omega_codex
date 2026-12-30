import Gln.Reciprocity.FontaineMazur.Local.Lattice.Reciprocity
import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.AlmostHomomorphismAction

noncomputable section

open Real CatZeroCone EuclideanCone FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale FontaineMazurTheory.Traces
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Local.Lattice

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {T : Sites K Λ} {G : Ground Λ} [Registers G]
  {I J ι : Type} [Fintype ι] [DecidableEq ι] {Q : Classes K ι} {S : Scale I} {S' : Scale J} {R V V' : I → Type}
  [∀ i, CommRing (R i)] [∀ i, Finite (R i)] [∀ i, Fintype (V i)] [∀ i, Fintype (V' i)] {M : I → ℕ} [∀ i, NeZero (M i)]
  {X : ∀ i, Setting T G Q (R i) (M i)} {D D' : ∀ i, Set (Digit (R i) (M i))} {N N' : Bool → ∀ i, Ideal (R i)} {kind : Bool}
  {C : ∀ i, Probe T (V i)} {C' : ∀ i, Probe T (V' i)} {x y x' y' g g' : I → Pt K}
  {Z Z' : ∀ i, G.points.Point (Reg ι (R i) (M i))}

theorem IsSystem.exists_centred (s : IsSystem S X C x y) (far : S.Small fun i => (X i).far) :
    ∃ g, Tame Q S g ∧ IsCentred X C fun i => y i * g i := by
  obtain ⟨top, fits, small, le⟩ := s.fits
  exact ⟨_, tame_central (u := fun i => top i - (y i).u + (X i).far) ((small.add far).mono fun i => by have := (X i).two_le; grind),
    fun i => ⟨(fits i).mono_top (by simp only [Pt.mul_u, Pt.central_u]; linarith), by simp only [Pt.mul_u, Pt.central_u]; linarith [le i]⟩⟩

theorem IsSystem.mul (s : IsSystem S X C x y) (h : Tame Q S g) (k : Tame Q S g') : IsSystem S X C (fun i => x i * g i) fun i => y i * g' i :=
  s.move h k (fun _ => rfl) fun _ => rfl

theorem sum_pair_sub_le {V A : Type} [Fintype V] [Finite A] [Nonempty A] {d : V → Λ} (h : Depth.Apart Finset.univ d)
    (pos : 0 < totalSize d) {u w : G.points.Point A} (z : G.points.Point A) (hu : HtLE u.filt 0) (hw : HtLE w.filt (totalSize d)) :
    ∑ k, share d k * (G.pairingAt (d k)).pair u z - ⟪u, z⟫ ≤ 2 * (dist z w + 1) * ‖u‖ := by
  have a : ∑ k, (pairing (d k) u.filt w.filt - size (d k) * ⟪u, w⟫) ≤ 0 + ‖u‖ * √(totalSize d * (2 * totalSize d)) :=
    sum_pairing_sub_le_of_htLE h hu hw
  have root : √(totalSize d * (2 * totalSize d)) ≤ 2 * totalSize d := (sqrt_le_left (by positivity)).2 (by nlinarith)
  have each k : share d k * (G.pairingAt (d k)).pair u w = pairing (d k) u.filt w.filt / totalSize d := by
    obtain zero | lt := (h.nonneg k (Finset.mem_univ k)).eq_or_lt
    · simp [share, ← zero]
    · have := size_pos lt
      rw [Ground.pairingAt_pair lt, share]; field_simp
  have b : ∑ k, share d k * (G.pairingAt (d k)).pair u w ≤ ⟪u, w⟫ + 2 * ‖u‖ := by
    simp only [each, ← Finset.sum_div]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← totalSize] at a
    rw [div_le_iff₀ pos]
    nlinarith [EuclideanCone.norm_nonneg u]
  have c := sum_share_mul_le h (mul_nonneg (EuclideanCone.norm_nonneg u) dist_nonneg)
    fun k => le_of_abs_le ((G.pairingAt (d k)).abs_pair_sub_le_right u z w)
  have e := G.points.innerPairing.abs_pair_sub_le_right u z w
  simp only [mul_sub, Finset.sum_sub_distrib, Points.innerPairing_pair, abs_le] at c e
  linarith

variable [Nonempty ι]

namespace Admits

variable (h : Admits S X D N)
include h

theorem exists_isMarking (kind : Bool) : ∃ κ, IsMarking S X D kind κ := (h.exists_gradedMarking kind).imp fun _ k => k.isGauge

theorem exists_isBox (kind : Bool) (le : S.Small fun i => (y i).u - (x i).u) : ∃ Z, IsBox S X D kind x y Z := by
  obtain ⟨C, s, -⟩ := exists_isSystem (a := fun i => (x i).u) (b := fun i => (y i).u) h.far le (small_of_nonpos (by simp)) (small_of_nonpos (by simp))
  exact (h.exists_isBar s kind).imp fun _ b => b.isBox s

theorem short_of_centred (s : IsSystem S X C x y) (s' : IsSystem S X C' x y) (hy : Tame Q S y') (c : IsCentred X C fun i => y i * y' i)
    (c' : IsCentred X C' fun i => y i * y' i) (b : IsBar S X D kind C x y Z) (b' : IsBar S X D kind C' x y Z') :
    S.Short fun i => dist (Z i) (Z' i) := by
  obtain ⟨κ, m⟩ := h.exists_gradedMarking !kind
  obtain ⟨g, g', W, t, t', norm, f, f', -⟩ := m.exists_fibre h.far s s' (small_of_nonpos (by simp)) hy (fun _ => rfl) c c'
  exact (b.carries (f.isBar h (s.mul t t') m norm).1 h s t t' (fun _ => rfl) fun _ => rfl).short_dist
    (b'.carries (f'.isBar h (s'.mul t t') m norm).1 h s' t t' (fun _ => rfl) fun _ => rfl) (short_of_eq fun _ => rfl)

theorem short (b : IsBox S X D kind x y Z) (b' : IsBox S X D kind x y Z') : S.Short fun i => dist (Z i) (Z' i) := by
  obtain ⟨V, _, C, s, b⟩ := b
  obtain ⟨V', _, C', s', b'⟩ := b'
  obtain ⟨g, t, c⟩ := s.exists_centred h.far
  obtain ⟨g', t', c'⟩ := s'.exists_centred h.far
  obtain ⟨C₃, s₃, fits, total⟩ := exists_isSystem (a := fun i => max (log (totalSize (C i).depth)) (log (totalSize (C' i).depth)))
    (b := fun i => min (y i * g i).u (y i * g' i).u - (X i).far) h.far s.small ((s.total.add s'.total).mono fun _ => by grind)
    (((t.small.add t'.small).add h.far).mono fun _ => by simp only [Pt.mul_u]; grind)
  obtain ⟨W, b₃⟩ := h.exists_isBar s₃ kind
  exact (h.short_of_centred s s₃ t c (fun i => ⟨(fits i).mono_top (sub_le_sub_right (min_le_left ..) _),
      (c i).2.trans (le_of_max_le_left (total i).1)⟩) b b₃).dist_trans
    (h.short_of_centred s₃ s' t' (fun i => ⟨(fits i).mono_top (sub_le_sub_right (min_le_right ..) _),
      (c' i).2.trans (le_of_max_le_right (total i).1)⟩) c' b₃ b')

theorem isBar (b : IsBox S X D kind x y Z) (s : IsSystem S X C x y) : IsBar S X D kind C x y Z :=
  let ⟨_, k⟩ := h.exists_isBar s kind; k.near (h.short b (k.isBox s))

theorem carries (b : IsBox S X D kind x y Z) (t : Tame Q S g) (t' : Tame Q S g') (b' : IsBox S X D kind (fun i => x i * g i) (fun i => y i * g' i) Z') :
    Carries S G.points (fun i => (X i).move kind (g i) (g' i)) (fun i => (X i).move kind (g i)⁻¹ (g' i)⁻¹) Z Z' :=
  let ⟨_, _, _, s, b⟩ := b; b.carries (h.isBar b' (s.mul t t')) h s t t' (fun _ => rfl) fun _ => rfl

theorem exists_fibre (b : IsBox S X D kind x y Z) : ∃ (g g' : I → Pt K) (W : _), Tame Q S g ∧ Tame Q S g' ∧
    IsBox S X D kind (fun i => x i * g i) (fun i => y i * g' i) W ∧
    (S.Short fun i => dist (W i ∔ G.points.infoMod (tails ι (M i) kind (N kind i))) 0) ∧
    (S.Small fun i => Fintype.card (ι × ι) * log (D i).ncard - ‖W i‖ ^ 2) ∧
    ((S.Small fun i => (x i).u - (y i).u) → IsBox S X D (!kind) (fun i => y i * g' i) (fun i => x i * g i) W) := by
  obtain ⟨V, _, C, s, -⟩ := b
  obtain ⟨y', hy, c⟩ := s.exists_centred h.far
  obtain ⟨κ, m⟩ := h.exists_gradedMarking !kind
  obtain ⟨g, g', W, t, t', norm, f, -, dual⟩ := m.exists_fibre h.far s s (small_of_nonpos (by simp)) hy (fun _ => rfl) c c
  obtain ⟨b, tight, large⟩ := f.isBar h (s.mul t t') m norm
  exact ⟨g, g', W, t, t', b.isBox (s.mul t t'), tight, large, dual⟩

theorem short_dual (b : IsBox S X D kind x y Z) (b' : IsBox S X D (!kind) y x Z') : S.Short fun i => dist (Z i) (Z' i) := by
  obtain ⟨g, g', W, t, t', k, -, -, dual⟩ := h.exists_fibre b
  have := h.carries b' t' t (dual b'.small)
  cases kind <;> exact (h.carries b t t' k).short_dist this (short_of_eq fun _ => rfl)

theorem tight (b : IsBox S X D kind x y Z) : S.Short fun i => ‖Z i ∔ G.points.infoMod (tails ι (M i) kind (N kind i))‖ := by
  obtain ⟨g, g', W, t, t', k, tight, -⟩ := h.exists_fibre b
  have := (t.carries_tails t' h.far kind kind (N kind)).coneAdd (t.inverse t' h.far kind).carries_whole
  simp only [Points.subgroupPointNoise, G.points.coneAdd_neg_whole] at this
  simpa [Short, EuclideanCone.dist_sq_eq] using ((h.carries b t t' k).coneAdd this).short_dist carries_zero tight

theorem exists_low (b : IsBox S X D kind x y Z) {c : I → ℝ} (hc : S.Small c) :
    ∃ Z' : ∀ i, G.points.Point (Reg ι (R i) (M i)), (S.Short fun i => dist (Z i) (Z' i)) ∧ ∀ i, HtLE (Z' i).filt (exp ((x i).u - c i)) := by
  obtain ⟨e, he, pos, le⟩ := ((hc.add (h.far.const_mul 3)).add (S.small_const ((2 * Fintype.card (ι × ι)) ^ 2))).exists_nonneg
  obtain ⟨C, s, -, total⟩ := exists_isSystem (a := fun i => (x i).u - e i) (b := fun i => (y i).u) h.far b.small
    (he.mono fun i => by simp [abs_of_nonneg (pos i)]) (small_of_nonpos (by simp))
  obtain ⟨cls, κ, -, -, k⟩ := h.exists_gradedSystem s kind
  refine ⟨_, h.short b (k.isBox s), fun i => (htLE_filt_barycentre _ (s.pos i) (e := exp ((2 * Fintype.card (ι × ι)) ^ 2) * exp (X i).far) (by positivity)
    fun _ => (norm_datum_sq_le _ _ _ Fintype.card_pos _).trans (mul_le_mul (by linarith [add_one_le_exp ((2 * Fintype.card (ι × ι) : ℝ) ^ 2)])
      (X i).card_le (log_natCast_nonneg _) (by positivity))).mono ?_⟩
  rw [← exp_log (s.pos i), ← exp_add, ← exp_add, exp_le_exp]
  linarith [le i, total i]

theorem arrow_move (b : IsBox S X D kind x y Z) (hg : Tame Q S g) (hg' : Tame Q S g')
    (b' : IsBox S X D kind (fun i => x i * g i) (fun i => y i * g' i) Z') :
    S.Arrow (P := fun _ => G.points) (fun i => (X i).move kind (g i) (g' i)) Z Z' := by
  obtain ⟨V, _, C, s, b⟩ := b
  exact b.arrow (h.isBar b' (s.mul hg hg')) (hg.inverse hg' h.far kind).fst
    ((hg.comap _).maps_figure (X := fun j : Σ i, V i => X j.1) (hg'.comap _) (h.far.comap _) (h.digits.approx.comap _) s.tame (by simp [mul_assoc]) kind)

theorem arrow_scale (b : IsBox S X D kind x y Z) (b' : IsBox S X D' kind x y Z') (approx : S.IsApprox D') {e : ∀ i, R i × ℂ}
    (he : Mild S fun i => ‖(e i).2‖) (maps : S.Maps (fun i => scale (e i)) D D') :
    S.Arrow (P := fun _ => G.points) (fun i => act (e i • 1) 1) Z Z' := by
  obtain ⟨V, _, C, s, b'⟩ := b'
  refine (h.isBar b s).arrow b' (isAlmostHom_act (mildMat_one.smul he) mildMat_one) ?_
  have mild := s.tame.mild (X := fun j : Σ i, V i => X j.1) (h.far.comap _)
  have he' := he.pull (·.comap (Sigma.fst (β := V)))
  cases kind
  · exact maps_hyperplanes (h.digits.approx.comap _) (approx.comap _) (mildMat_one.smul he') mildMat_one mild mild he'
      (Within.comap maps Sigma.fst) (by simp)
  · exact maps_lines (mildMat_one.smul he') mildMat_one mild mild he' (Within.comap maps Sigma.fst) (by simp)

theorem isCrudeSubgroup (b : IsBox S X D kind x y Z) : S.IsCrudeSubgroup₂ (P := fun _ => G.points) Z := by
  obtain ⟨V, _, C, -, k⟩ := id b
  exact (k.arrow k isAlmostHom_id maps_id).isCrudeSubgroup_of_short _ (h.tight b)

variable [S.Moderate fun i => Reg ι (R i) (M i)]

theorem mass (b : IsBox S X D kind x y Z) :
    S.Small fun i => |G.points.mass (Z i) + Fintype.card (ι × ι) * log (D i).ncard| := by
  obtain ⟨V, _, C, s, b⟩ := b
  obtain ⟨cls, κ, k, -, b'⟩ := h.exists_gradedSystem s kind
  obtain ⟨e, small, le⟩ := k.mass
  refine ((Short.small_mass (P := fun _ => G.points) (b.short b')).add small).mono fun i => ?_
  replace le k := le ⟨i, k⟩
  dsimp only at le
  have := abs_mass_bary_le (G := G) (z := fun k => datum G.points (Fintype.card (ι × ι)) kind (G.points.noise (κ i k))) (C i).apart (s.pos i) le
  grw [← this, ← abs_add_le]
  exact (congrArg abs (by ring)).le

theorem isSharp (b : IsBox S X D kind x y Z) : S.IsSharp (P := fun _ => G.points) Z := by
  obtain ⟨g, g', W, t, t', k, -, large, -⟩ := h.exists_fibre b
  have c := h.carries b t t' k
  refine ⟨h.isCrudeSubgroup b, (((c.small_pair c (fun _ => G.points.innerPairing) (h.isCrudeSubgroup k).bounded_norm_sq (h.isCrudeSubgroup b).bounded_norm_sq).add
    (h.mass b)).add large).mono fun i => ?_⟩
  simp only [Points.Pairing.pair_self]
  grw [← neg_le_abs, ← neg_le_abs]; linarith

theorem le_inner (h' : Admits S X D' N') {q : I → ℝ} (hq : S.Small fun i => -q i) (traces : TracesMap S X q D D')
    (b : IsBox S X D true (fun i => x i * .central (q i)) y Z) (b' : IsBox S X D' true x y Z') :
    S.Small fun i => -G.points.mass (Z i) - ⟪Z' i, Z i⟫ := by
  obtain ⟨V', _, C', s', -⟩ := id b'
  obtain ⟨y', hy, c'⟩ := s'.exists_centred h.far
  obtain ⟨C, s, fits, total⟩ := exists_isSystem (a := fun i => max (log (totalSize (C' i).depth)) ((x i).u + q i))
    (b := fun i => (y i * y' i).u - (X i).far) h.far b.small (((s'.total.add hq).max (S.small_const 0)).mono fun _ => by
      simp only [Pt.mul_u, Pt.central_u]; grind) ((hy.small.add h.far).mono fun _ => by simp only [Pt.mul_u]; grind)
  obtain ⟨κ', m⟩ := h'.exists_gradedMarking false
  obtain ⟨g, g', W, t, t', norm, f, f', -⟩ := m.exists_fibre h.far s s' (by simpa using hq) hy (fun _ => rfl)
    (fun i => ⟨fits i, (c' i).2.trans (le_of_max_le_left (total i).1)⟩) c'
  have k' := (Serves.isBar (kind := true) f' h' (s'.mul t t') m norm).1.isBox (s'.mul t t')
  obtain ⟨cls, κ, graded, -, k⟩ := h.exists_gradedSystem (s.mul t t') true
  have inner := Serves.small_inner (kind := true) (Ds := fun k => bif k then D else D') (N := N) (N' := N') f h.far h'.digits.approx traces
    (s.mul t t') (fun i => by rw [mul_assoc, Pt.central_mul_comm, mul_assoc]) graded m
  refine ((((h'.carries b' t t' k').small_pair (h.carries b t t' (k.isBox (s.mul t t'))) (fun _ => G.points.innerPairing)
    (h'.isCrudeSubgroup k').bounded_norm_sq (h.isCrudeSubgroup b).bounded_norm_sq).add (h.mass b)).add inner).mono fun i => ?_
  simp only [Points.innerPairing_pair, cond_true]
  grw [← neg_le_abs, ← neg_le_abs]; linarith

theorem group_le (h' : Admits S X D' N') {q : I → ℝ} (hq : S.Small fun i => -q i) (traces : TracesMap S X q D D')
    (b : IsBox S X D true (fun i => x i * .central (q i)) y Z) (b' : IsBox S X D' true x y Z')
    {β : I → G.points.Pairing} [∀ i, (β i).IsLocal] (E : Elements S (P := fun _ => G.points) β) : E.group Z ≤ E.group Z' := by
  have := h.isCrudeSubgroup b
  have := h'.isCrudeSubgroup b'
  refine inf_eq_right.1 (E.eq_of_le_of_dim_le inf_le_right ?_)
  rw [(h'.isSharp b').dim_inf E Z, E.dim_group, ← E.value_neg]
  exact E.value_le ((h.le_inner h' hq traces b b').mono fun i => by linarith [(β i).inner_le_pair (Z' i) (Z i)])

theorem pair_sub_inner (b : IsBox S X D kind x y Z) {δ : I → Λ} (deep : S.Small fun i => (x i).u - log (size (δ i)))
    {u : ∀ i, G.points.Point (Reg ι (R i) (M i))} (ht : ∀ i, HtLE (u i).filt 0) (hu : S.Bounded fun i => ‖u i‖ ^ 2) :
    S.Small fun i => (G.pairingAt (δ i)).pair (u i) (Z i) - ⟪u i, Z i⟫ := by
  obtain ⟨W, short, low⟩ := h.exists_low b deep
  refine (((short.add (S.short_const 1)).const_mul 2).mul hu).mono fun i => ?_
  by_cases pos : 0 < δ i
  · have p := size_pos pos
    simpa [share, totalSize, p.ne'] using sum_pair_sub_le (d := fun _ : Unit => δ i) (w := W i) ⟨fun _ _ => pos.le, by simp⟩
      (by simpa [totalSize]) (Z i) (ht i) (by simpa [totalSize, exp_log p] using low i)
  · rw [Ground.pairingAt, dif_neg pos, Points.innerPairing_pair, sub_self]
    exact mul_nonneg (by positivity) (EuclideanCone.norm_nonneg _)

theorem inner_tails_self (b : IsBox S X D kind x y Z) :
    S.Small fun i => ⟪G.points.subgroupPointNoise (tails ι (M i) kind (N kind i)), Z i⟫ := by
  refine ((h.tight b).mul (represents_subgroupPointNoise (P := fun _ => G.points) fun i => tails ι (M i) kind (N kind i)).bounded).mono fun i => ?_
  generalize tails ι (M i) kind (N kind i) = A
  have zero : ⟪G.points.subgroupPointNoise A, G.points.infoMod A⟫ = 0 := by
    rw [Points.subgroupPointNoise, G.points.coneAdd_neg_inner, EuclideanCone.inner_self, G.points.norm_infoMod_sq, G.points.mass_infoMod, sub_self]
  have a := G.points.innerPairing.le_pair_coneAdd (u := G.points.infoMod A) (x := Z i) (by simp) (G.points.subgroupPointNoise A)
  have b := G.points.innerPairing.pair_le (G.points.subgroupPointNoise A) (Z i ∔ G.points.infoMod A)
  simp only [Points.innerPairing_pair] at a b
  linarith

end Admits

end FontaineMazurTheory.Local.Lattice
