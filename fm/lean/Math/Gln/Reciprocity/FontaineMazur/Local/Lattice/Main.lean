import Gln.Reciprocity.FontaineMazur.Local.Lattice.Uniqueness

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

section Pull

variable {p : J → I} (hp : ∀ {f}, S.Small f → S'.Small fun j => f (p j))
include hp

omit [∀ i, Fintype (V i)] in
theorem small_pull {f : (Σ i, V i) → ℝ} :
    (S.comap Sigma.fst).Small f → (S'.comap Sigma.fst).Small fun j : Σ j, V (p j) => f ⟨p j.1, j.2⟩ | ⟨_, h, le⟩ => ⟨_, hp h, fun j => le ⟨p j.1, j.2⟩⟩

theorem TracesMap.pull {q : I → ℝ} (h : TracesMap S X q D D') : TracesMap S' (fun j => X (p j)) (fun j => q (p j)) (fun j => D (p j)) fun j => D' (p j) :=
  fun J' S'' p' hp' => h J' S'' (fun j => p (p' j)) fun k => hp' (hp k)

theorem Admits.pull (h : Admits S X D N) : Admits S' (fun j => X (p j)) (fun j => D (p j)) fun k j => N k (p j) :=
  ⟨hp h.far, h.digits.pull hp, h.traces.pull hp⟩

theorem IsSystem.pull (s : IsSystem S X C x y) : IsSystem S' (fun j => X (p j)) (fun j => C (p j)) (fun j => x (p j)) fun j => y (p j) :=
  let ⟨top, fits, small, le⟩ := s.fits
  ⟨s.tame.pull (p := fun j : Σ j, V (p j) => (⟨p j.1, j.2⟩ : Σ i, V i)) (small_pull hp), hp s.total,
    ⟨fun j => top (p j), fun _ => fits _, hp small, fun _ => le _⟩, fun _ => s.spans _⟩

theorem IsBox.pull : IsBox S X D kind x y Z → IsBox S' (fun j => X (p j)) (fun j => D (p j)) kind (fun j => x (p j)) (fun j => y (p j)) fun j => Z (p j)
  | ⟨V, _, _, s, z, r, n⟩ => ⟨_, _, _, s.pull hp, fun j => z (p j),
    r.pull (p := fun j : Σ j, V (p j) => (⟨p j.1, j.2⟩ : Σ i, V i)) (small_pull hp), hp n⟩

theorem IsMarking.pull {κ} (m : IsMarking S X D kind κ) : IsMarking S' (fun j => X (p j)) (fun j => D (p j)) kind fun j => κ (p j) :=
  IsGauge.pull m (p := fun j : Σ j, (X (p j)).Cell => (⟨p j.1, j.2⟩ : Σ i, (X i).Cell)) (small_pull hp)

end Pull

theorem IsBar.of_dist_lt (b : IsBar S X D kind C x y Z) (h : Admits S X D N) (s : IsSystem S X C x y)
    (lt : ∀ i k, (X i).gauge.dist ((x i)⁻¹ * (C i).rep k * y i) ((x' i)⁻¹ * (C i).rep k * y' i) < 1) : IsBar S X D kind C x' y' Z := by
  obtain ⟨z, r, n⟩ := b
  have k := h.pull (·.comap (Sigma.fst (β := V)))
  have t := s.tame.near (X := fun j : Σ i, V i => X j.1) fun j => lt j.1 j.2
  exact ⟨z, r.congr (maps_figure_of_tiny k.digits.approx (s.tame.mild k.far) (t.mild k.far) (s.tame.tiny k.far fun j => lt j.1 j.2) kind)
    (maps_figure_of_tiny k.digits.approx (t.mild k.far) (s.tame.mild k.far)
      (t.tiny k.far fun j => (gauge_dist_symm ..).trans_lt (lt j.1 j.2)) kind), n⟩

theorem tame_of_dist_lt (lt : ∀ i, (X i).gauge.dist (x i) (x' i) < 1) : Tame Q S fun i => (x i)⁻¹ * x' i :=
  tame_one.near (X := X) fun i => by simpa [Gauge.dist] using lt i

theorem IsBox.near_left (b : IsBox S X D kind x y Z) (h : Admits S X D N) (lt : ∀ i, (X i).gauge.dist (x i) (x' i) < 1) : IsBox S X D kind x' y Z := by
  obtain ⟨V, _, C, s, b⟩ := b
  refine (b.of_dist_lt h s fun i k => ?_).isBox (s.move (tame_of_dist_lt lt) tame_one (by simp) (by simp))
  have := lt i
  rw [gauge_dist_symm, ← gauge_dist_conj _ (x i)⁻¹ ((x' i)⁻¹ * (C i).rep k * y i)] at this
  simpa [mul_assoc] using this

theorem IsBox.near_right (b : IsBox S X D kind x y Z) (h : Admits S X D N) (lt : ∀ i, (X i).gauge.dist (y i) (y' i) < 1) : IsBox S X D kind x y' Z := by
  obtain ⟨V, _, C, s, b⟩ := b
  exact (b.of_dist_lt h s fun i k => by simpa [Gauge.dist, mul_assoc] using lt i).isBox (s.move tame_one (tame_of_dist_lt lt) (by simp) (by simp))

variable [Nonempty ι]

theorem IsMarking.exists_dist_le {κ} (m : IsMarking S X D kind κ) (h : Admits S X D N) {x : ∀ i, V i → Pt K}
    (le : ∀ i k, (y i).u + 3 * (X i).far + 1 ≤ (x i k).u) : ∃ e, S.Short e ∧ (∀ i, 0 ≤ e i) ∧
      ∀ i k w, (X i).gauge.dist (x i k) w < 1 → dist ((X i).eta kind (κ i) (x i k) (y i)) ((X i).eta kind (κ i) w (y i)) ≤ e i := by
  let U i := (k : V i) × {w // (X i).gauge.dist (x i k) w < 1}
  have k := h.pull (·.comap (Sigma.fst (β := U)))
  have m' := m.pull (·.comap (Sigma.fst (β := U)))
  have one := m'.isBox (x := fun j : Σ i, U i => x j.1 j.2.1) (y := fun j : Σ i, U i => y j.1) k.far fun j => by linarith [le j.1 j.2.1]
  have two := m'.isBox (x := fun j : Σ i, U i => j.2.2.1) (y := fun j : Σ i, U i => y j.1) k.far fun j => by
    linarith [le j.1 j.2.1, abs_lt.1 ((abs_u_sub_le ..).trans_lt j.2.2.2)]
  obtain ⟨e, short, pos, bound⟩ := exists_short_bound (k.short (one.near_left (x' := fun j : Σ i, U i => j.2.2.1) k fun j => j.2.2.2) two)
  exact ⟨e, short, pos, fun i k w lt => bound i ⟨k, w, lt⟩⟩

variable [mod : S.Moderate fun i => Reg ι (R i) (M i)]

theorem Admits.inner_tails (h : Admits S X D N) (b : IsBox S X D kind x y Z) (k : Bool) :
    S.Small fun i => ⟪G.points.subgroupPointNoise (tails ι (M i) k (N k i)), Z i⟫ := by
  obtain rfl | rfl := k.eq_or_eq_not kind
  · exact h.inner_tails_self b
  obtain ⟨V, _, C, s₀, -⟩ := id b
  obtain ⟨y', hy, c⟩ := s₀.exists_centred h.far
  obtain ⟨κ, m⟩ := h.exists_gradedMarking !kind
  obtain ⟨g, g', W, t, t', norm, f, -⟩ := m.exists_fibre h.far s₀ s₀ (small_of_nonpos (by simp)) hy (fun _ => rfl) c c
  have s := s₀.mul t t'
  have hu := (represents_subgroupPointNoise (S := S) (P := fun _ => G.points) fun i => tails ι (M i) (!kind) (N (!kind) i)).bounded
  have first := (t.carries_tails t' h.far kind (!kind) (N !kind)).small_pair (h.carries b t t' ((f.isBar h s m norm).1.isBox s))
    (fun _ => G.points.innerPairing) hu (h.isCrudeSubgroup b).bounded_norm_sq
  obtain ⟨Y, diag⟩ := h.exists_isBox (x := fun i => x i * g i) (y := fun i => x i * g i) (!kind) (small_of_nonpos (by simp))
  obtain ⟨Y', short, low⟩ := h.exists_low diag (c := fun i => (x i * g i).u - log (totalSize (C i).depth)) (s.total.mono fun _ => by grind)
  obtain ⟨e, he, pos, near⟩ := IsMarking.exists_dist_le m.isGauge h (x := fun i k => (C i).rep k * (y i * g' i)) f.far
  have h' := h.pull (·.comap (Sigma.fst (β := V)))
  have each := (IsMarking.pull (·.comap (Sigma.fst (β := V))) m.isGauge).isBox (x := fun j => (C j.1).rep j.2 * (y j.1 * g' j.1))
    (y := fun j => x j.1 * g j.1) h'.far fun j => (le_add_of_nonneg_right zero_le_one).trans (f.far j.1 j.2)
  have moved := h'.carries (Z' := fun j => (X j.1).eta (!kind) (κ j.1) ((C j.1).rep j.2 * (y j.1 * g' j.1)) (x j.1 * g j.1))
    (diag.pull (·.comap (Sigma.fst (β := V)))) s.tame tame_one (by convert each using 2 <;> group)
  obtain ⟨a, ha, le⟩ := (s.tame.carries_tails tame_one h'.far (!kind) (!kind) fun j => N (!kind) j.1).small_pair moved
    (fun j => G.pairingAt ((C j.1).depth j.2)) (hu.comap _) ((h.isCrudeSubgroup diag).bounded_norm_sq.comap _)
  refine (((((first.add (h.inner_tails_self diag)).add ha).add (he.mul hu)).add (S.small_const 1)).add
    (((short.add (S.short_const 1)).const_mul 2).mul hu)).mono fun i => ?_
  replace le k := le ⟨i, k⟩
  dsimp only at le
  set A := tails ι (M i) (!kind) (N (!kind) i)
  have good := sum_pair_sub_le (C i).apart (s.pos i) (u := G.points.subgroupPointNoise A) (w := Y' i) (Y i) (noise_htLE_infoSubWhole _)
    ((low i).mono (by rw [sub_sub_cancel, exp_log (s.pos i)]))
  have agree := (f.fibre i).agree (fun _ => G.points.subgroupPointNoise A) (fun k => (X i).eta (!kind) (κ i) ((C i).rep k * (y i * g' i)) (x i * g i))
    (‖G.points.subgroupPointNoise A‖ * e i) (mul_nonneg (EuclideanCone.norm_nonneg _) (pos i)) (fun _ => by
      have : (1 : ℝ) ≤ Fintype.card (ι × ι) := by exact_mod_cast Fintype.card_pos
      rw [G.points.norm_subgroupPointNoise_sq]
      exact (log_natCast_mono A.card_le_card_addGroup).trans (le_mul_of_one_le_left (log_natCast_nonneg _) (by nlinarith)))
    fun k v ne => mul_le_mul_of_nonneg_left (near i k _ (by
      simpa only [one_mul] using (gauge_dist_conj _ 1 (y i * g' i) _ _).trans_lt (s.dist_lt ne))) (EuclideanCone.norm_nonneg _)
  have sum := (add_le_add_left (Finset.sum_le_sum (s := .univ) fun k _ => mul_le_mul_of_nonneg_left
    (b := ⟪G.points.subgroupPointNoise A, W i⟫ - a i - (G.pairingAt ((C i).depth k)).pair (G.points.subgroupPointNoise A) (Y i))
    (c := |(G.pairingAt ((C i).depth k)).pair (G.points.subgroupPointNoise A) (W i) -
      (G.pairingAt ((C i).depth k)).pair (G.points.subgroupPointNoise A) ((X i).eta (!kind) (κ i) ((C i).rep k * (y i * g' i)) (x i * g i))|)
    (le_abs.2 (.inl (by linarith [abs_le.1 (le k), (G.pairingAt ((C i).depth k)).inner_le_pair (G.points.subgroupPointNoise A) (W i)])))
    (share_nonneg (C i).apart k)) 0)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_share (s.pos i), Points.innerPairing_pair] at sum ⊢
  grw [← le_abs_self]
  linarith

end FontaineMazurTheory.Local.Lattice
