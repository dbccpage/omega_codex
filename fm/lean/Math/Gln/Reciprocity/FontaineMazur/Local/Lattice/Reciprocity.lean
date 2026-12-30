import Gln.Reciprocity.FontaineMazur.Local.Lattice.System
import Gln.Reciprocity.FontaineMazur.Local.Lattice.Grading.Main
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Chart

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

def Classes.points (Q : Classes K ι) : Subgroup (Pt K) := Q.sub.comap ⟨⟨Pt.sheet, rfl⟩, fun _ _ => rfl⟩

def Setting.adicHom {R : Type} [CommRing R] [Finite R] {M : ℕ} [NeZero M] (X : Setting T G Q R M) : Q.points →* Matrix ι ι R where
  toFun g := (X.ρ g).map Prod.fst
  map_one' := by simp [X.map_one]
  map_mul' g k := by rw [← map_fst_mul, ← X.map_mul g.2 k.2]; rfl

variable [Nonempty ι]

theorem exists_graded (far : S.Small fun i => (X i).far) (h : IsDigitSet S D N) (kind : Bool) {el : ∀ i, V i → Pt K}
    (tame : Tame Q (S.comap Sigma.fst) fun j : Σ i, V i => el j.1 j.2) {a b : I → K} (ha : ∀ i, a i ∈ Q.sub) (hb : ∀ i, b i ∈ Q.sub)
    {cls : ∀ i, V i → ι × ι} (mem : ∀ i k, (Q.base (cls i k))⁻¹ * (a i * (el i k).sheet * b i) ∈ Q.coarse) :
    ∃ κ, IsGraded G S kind D (N kind) (fun i k => (X i).ρ (el i k)) cls κ := by
  let A i : Q.points := ⟨⟨0, a i⟩, ha i⟩
  let B i : Q.points := ⟨⟨0, b i⟩, hb i⟩
  let base j : Q.points := ⟨⟨0, Q.base j⟩, Q.base_mem j⟩
  refine h.exists_isGraded G kind (fun i => (X i).nil) (far.mono fun i => (X i).index_le)
    (b := fun i j => (X i).adicHom (A i)⁻¹ * (X i).adicHom (base j) * (X i).adicHom (B i)⁻¹) (fun i m => ?_)
    (tame.mild (X := fun j : Σ i, V i => X j.1) (far.comap _)) fun i k => ?_
  · obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((X i).spans ((X i).adicHom (A i) * m * (X i).adicHom (B i)))
    change ∑ j, c j • (X i).adicHom (base j) = _ at e
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨c, ?_⟩
    have := congrArg (fun m => (X i).adicHom (A i)⁻¹ * m * (X i).adicHom (B i)⁻¹) e
    simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul] at this
    rw [this, ← mul_assoc, ← mul_assoc, ← map_mul, mul_assoc, ← map_mul]; simp
  · let E : Q.points := ⟨el i k, tame.mem ⟨i, k⟩⟩
    obtain ⟨m, e⟩ := (X i).coarse_eq (g := ((base (cls i k))⁻¹ * (A i * E * B i) : Q.points)) (mem i k)
    change (X i).adicHom ((base (cls i k))⁻¹ * (A i * E * B i)) = _ at e
    refine ⟨(X i).adicHom (A i)⁻¹ * (X i).adicHom (base (cls i k)) * m * (X i).adicHom (B i)⁻¹, ?_⟩
    change (X i).adicHom E = _
    rw [show E = (A i)⁻¹ * base (cls i k) * ((base (cls i k))⁻¹ * (A i * E * B i)) * (B i)⁻¹ by group, map_mul, map_mul, e, map_mul]
    simp only [mul_add, add_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul]

variable (S X D N kind) in
abbrev IsGradedMarking (κ : ∀ i, (X i).Cell → Reg ι (R i) (M i) → ℕ) : Prop :=
  IsGraded G S kind D (N kind) (fun i k => (X i).ρ ((X i).pt k)) (fun i => (X i).cls) κ

theorem Admits.exists_gradedMarking (h : Admits S X D N) (kind : Bool) : ∃ κ, IsGradedMarking S X D N kind κ :=
  exists_graded h.far h.digits kind tame_pt (fun _ => one_mem _) (fun _ => one_mem _) fun i k => by simpa using (X i).cls_mem k

theorem Admits.exists_gradedSystem (h : Admits S X D N) (s : IsSystem S X C x y) (kind : Bool) :
    ∃ cls κ, IsGraded G S kind D (N kind) (fun i k => (X i).ρ ((x i)⁻¹ * (C i).rep k * y i)) cls κ ∧
      (∀ i, IsBalanced (C i).depth (cls i) (1 + log (Nat.card (Reg ι (R i) (M i))))⁻¹) ∧
      IsBar S X D kind C x y fun i => bary (C i).apart fun k => datum G.points (Fintype.card (ι × ι)) kind (G.points.noise (κ i k)) := by
  choose a ha b hb cls mem bal using s.spans
  obtain ⟨κ, k⟩ := exists_graded (el := fun i k => (x i)⁻¹ * (C i).rep k * y i) h.far h.digits kind s.tame ha hb mem
  exact ⟨cls, κ, k, bal, fun i k => G.points.noise (κ i k), k.isGauge.represents, short_of_eq fun _ => rfl⟩

theorem Admits.exists_isBar (h : Admits S X D N) (s : IsSystem S X C x y) (kind : Bool) : ∃ Z, IsBar S X D kind C x y Z :=
  let ⟨_, _, _, _, b⟩ := h.exists_gradedSystem s kind; ⟨_, b⟩

omit [∀ i, Fintype (V i)] in
theorem small_cell {p : J → I} (hp : ∀ {f}, S.Small f → S'.Small fun j => f (p j)) (k : ∀ j, V (p j)) {f : (Σ i, V i) → ℝ} :
    (S.comap Sigma.fst).Small f → S'.Small fun j => f ⟨p j, k j⟩ | ⟨_, h, le⟩ => (hp h).mono fun j => le ⟨p j, k j⟩

theorem IsGraded.small_inner {Ds : Bool → ∀ i, Set (Digit (R i) (M i))} (approx : S.IsApprox (Ds false)) {N N' cls cls' κ κ'}
    {a : ∀ i, V i → Mat ι (R i)} {a' : ∀ i, V' i → Mat ι (R i)} (h : IsGraded G S kind (Ds kind) N a cls κ)
    (h' : IsGraded G S (!kind) (Ds (!kind)) N' a' cls' κ') {p : J → I} (hp : ∀ {f}, S.Small f → S'.Small fun j => f (p j))
    (k : ∀ j, V (p j)) (k' : ∀ j, V' (p j)) (m : MildMat S' fun j => a (p j) (k j)) (m' : MildMat S' fun j => a' (p j) (k' j))
    (maps : S'.Maps (fun j => scale (a (p j) (k j) * a' (p j) (k' j)).trace) (fun j => Ds true (p j)) fun j => Ds false (p j)) :
    S'.Small fun j => Fintype.card (ι × ι) * log (Ds true (p j)).ncard -
      ⟪datum G.points (Fintype.card (ι × ι)) kind (G.points.noise (κ (p j) (k j))),
        datum G.points (Fintype.card (ι × ι)) (!kind) (G.points.noise (κ' (p j) (k' j)))⟫ := by
  wlog line : kind = true generalizing kind V V' N N'
  · obtain rfl : kind = false := by simpa using line
    exact (this h' h k' k m' m (Within.of_eq maps fun _ _ => by dsimp only; rw [Matrix.trace_mul_comm]) rfl).mono fun j => by
      rw [EuclideanCone.inner_comm]; rfl
  subst line
  have sharp := Maps.trans (θ := fun _ x => x) (K := fun j => almostKer (κ (p j) (k j)))
    (Within.pull (p := fun j => (⟨p j, k j⟩ : Σ i, V i)) (h.sharp rfl) (small_cell hp k)) isAlmostHom_id
    (maps_line_hyperplane (approx.pull hp) m m' maps)
  refine (((IsSharp.small_inner G.points sharp (fun j => h.isGauge.uniform ⟨_, k j⟩)
    (h'.isGauge.pull (p := fun j => (⟨p j, k' j⟩ : Σ i, V' i)) (small_cell hp k'))).const_mul (Fintype.card (ι × ι) ^ 2)).add
    (small_cell hp k h.mass)).mono fun j => ?_
  grw [Bool.not_true, inner_datum, ← le_abs_self]
  linarith

variable (X kind C x y Z) in
structure Serves (κ : ∀ i, (X i).Cell → Reg ι (R i) (M i) → ℕ) : Prop where
  far : ∀ i k, (x i).u + 3 * (X i).far + 1 ≤ ((C i).rep k).u + (y i).u
  fibre : ∀ i, (C i).IsFibre ((2 * Fintype.card (ι × ι)) ^ 2 * log (Nat.card (Reg ι (R i) (M i)))) (Z i)
    fun v => (X i).eta kind (κ i) (T.frob v * y i) (x i)

omit [Nonempty ι] in
theorem IsSystem.dist_lt (s : IsSystem S X C x y) {i k v} (ne : (C i).fn k v ≠ 0) : (X i).gauge.dist ((C i).rep k) (T.frob v) < 1 := by
  obtain ⟨_, fits, -⟩ := s.fits
  simpa using (fits i k v ne).2.2.2

theorem Serves.le {κ} (f : Serves X kind C x y Z κ) (s : IsSystem S X C x' y') {i k v} (ne : (C i).fn k v ≠ 0) :
    (x i).u + 3 * (X i).far ≤ (T.frob v * y i).u := by
  rw [Pt.mul_u]; linarith [f.far i k, abs_lt.1 ((abs_u_sub_le ..).trans_lt (s.dist_lt ne))]

theorem Probe.exists_fn_ne {V : Type} [Fintype V] {C : Probe T V} {k} (h : C.depth k ≠ 0) : ∃ v, C.fn k v ≠ 0 := by
  contrapose! h
  rw [Probe.depth, show C.fn k = 0 from funext h]; exact T.chart.map_zero

theorem Serves.small_inner {Ds : Bool → ∀ i, Set (Digit (R i) (M i))} {q : I → ℝ} {cls κ κ'} (f : Serves X (!kind) C x y Z κ')
    (far : S.Small fun i => (X i).far) (approx : S.IsApprox (Ds false)) (traces : TracesMap S X q (Ds true) (Ds false))
    (s : IsSystem S X C x' y) (ex : ∀ i, x' i = x i * .central (q i))
    (h : IsGraded G S kind (Ds kind) (N kind) (fun i k => (X i).ρ ((x' i)⁻¹ * (C i).rep k * y i)) cls κ)
    (h' : IsGradedMarking S X (Ds (!kind)) N' (!kind) κ') : S.Small fun i => Fintype.card (ι × ι) * log (Ds true i).ncard -
      ⟪Z i, bary (C i).apart fun k => datum G.points (Fintype.card (ι × ι)) kind (G.points.noise (κ i k))⟫ := by
  let J := Σ i, (k : V i) × (k' : (X i).Cell) × (v : T.Place) × {v' // (C i).fn k v ≠ 0 ∧ ((X i).cells (T.frob v * y i) (x i)).fn k' v' ≠ 0}
  have hp {f} (h : S.Small f) : (S.comap fun j : J => j.1).Small fun j => f j.1 := h.comap _
  have one := s.tame.pull (p := fun j : J => (⟨j.1, j.2.1⟩ : Σ i, V i)) (small_cell hp fun j => j.2.1)
  have two := (tame_pt (S := S) (X := X)).pull (p := fun j : J => (⟨j.1, j.2.2.1⟩ : Σ i, (X i).Cell)) (small_cell (V := fun i => (X i).Cell) hp fun j => j.2.2.1)
  have fits (j : J) := (X j.1).fits _ _ _ _ j.2.2.2.2.2.2
  have lt₁ (j : J) : (X j.1).gauge.dist ((x' j.1)⁻¹ * (C j.1).rep j.2.1 * y j.1 * (X j.1).pt j.2.2.1)
      ((x' j.1)⁻¹ * T.frob j.2.2.2.1 * (y j.1 * (X j.1).pt j.2.2.1)) < 1 := by
    rw [mul_assoc _ (y j.1), gauge_dist_conj]; exact s.dist_lt j.2.2.2.2.2.1
  have lt₂ (j : J) : (X j.1).gauge.dist ((x' j.1)⁻¹ * T.frob j.2.2.2.1 * (y j.1 * (X j.1).pt j.2.2.1)) ((x' j.1)⁻¹ * T.frob j.2.2.2.2.1 * x j.1) < 1 := by
    have := (fits j).2.2.2
    rw [← gauge_dist_conj _ (x' j.1)⁻¹ (x j.1), (X j.1).rep_eq] at this
    simpa [mul_assoc] using this
  have t₁ := (one.mul two).near (X := fun j : J => X j.1) lt₁
  have t₂ := t₁.near (X := fun j : J => X j.1) lt₂
  have maps := (one.mul two).maps_trace (X := fun j : J => X j.1) (hp far) lt₁ <| t₁.maps_trace (X := fun j : J => X j.1) (hp far) lt₂ <|
    traces J _ _ hp (fun j => j.2.2.2.2.1) (fun j => x j.1) _ (fun j => ⟨(fits j).1, (fits j).2.1⟩) (fun j => by rw [← ex]) t₂.mem t₂.small
  obtain ⟨e, small, le⟩ := h.small_inner approx h' hp (fun j => j.2.1) (fun j => j.2.2.1) (one.mild (X := fun j : J => X j.1) (hp far))
    (two.mild (X := fun j : J => X j.1) (hp far)) (Within.of_eq maps fun j _ => by dsimp only; rw [(X j.1).map_mul (one.mem j) (two.mem j)])
  refine (small.add (S.small_const 1)).mono fun i => ?_
  have := (f.fibre i).test (fun k => datum G.points (Fintype.card (ι × ι)) kind (G.points.noise (κ i k)))
    (Fintype.card (ι × ι) * log (Ds true i).ncard - e i) (fun _ => norm_datum_sq_le _ _ _ Fintype.card_pos _) fun k v ne =>
    le_inner_bary _ ((X i).balanced (by linarith [f.le s ne, (X i).two_le])).1 (htLE_datum (noise_htLE_infoSubWhole _) _ _) fun k' ne' =>
      let ⟨v', ne'⟩ := Probe.exists_fn_ne ne'; sub_le_comm.1 (le ⟨i, k, k', v, v', ne, ne'⟩)
  linarith

theorem Serves.isBar {κ'} (f : Serves X (!kind) C x y Z κ') (h : Admits S X D N) (s : IsSystem S X C x y)
    (h' : IsGradedMarking S X D N (!kind) κ') (norm : S.Small fun i => ‖Z i‖ ^ 2 - Fintype.card (ι × ι) * log (D i).ncard) :
    IsBar S X D kind C x y Z ∧ (S.Short fun i => dist (Z i ∔ G.points.infoMod (tails ι (M i) kind (N kind i))) 0) ∧
      S.Small fun i => Fintype.card (ι × ι) * log (D i).ncard - ‖Z i‖ ^ 2 := by
  obtain ⟨cls, κ, k, bal, b⟩ := h.exists_gradedSystem s kind
  have inner := f.small_inner (Ds := fun _ => D) (N := N) h.far h.digits.approx h.traces s (fun _ => (mul_one _).symm) k h'
  obtain ⟨e, small, le⟩ := k.graded
  replace le i := le i _ (C i).apart (bal i) _ rfl
  obtain ⟨η, hη⟩ : ∃ η : ∀ i, G.points.Point (Reg ι (R i) (M i)),
    ∀ i, (bary (C i).apart fun k => datum G.points (Fintype.card (ι × ι)) kind (G.points.noise (κ i k))) = η i := ⟨_, fun _ => rfl⟩
  simp only [hη] at inner le b
  have sq i := EuclideanCone.dist_sq_eq (Z i) (η i)
  have p i := sq_nonneg (dist (Z i) (η i))
  have p' i := sq_nonneg ‖η i ∔ G.points.infoMod (tails ι (M i) kind (N kind i))‖
  have all := (inner.const_mul 2).add small
  have near : S.Short fun i => dist (Z i) (η i) := (all.add norm).mono fun i => by linarith [le i, sq i, p' i]
  have tight : S.Short fun i => ‖η i ∔ G.points.infoMod (tails ι (M i) kind (N kind i))‖ :=
    ((all.add norm).const_mul 2).mono fun i => by linarith [le i, sq i, p i]
  exact ⟨b.near near, .dist_trans (y := fun i => η i ∔ G.points.infoMod (tails ι (M i) kind (N kind i)))
    (near.of_dist_le fun i => (dist_coneAdd_coneAdd_le ..).trans (by simp)) (by simpa [Short, EuclideanCone.dist_sq_eq] using tight),
    all.mono fun i => by linarith [le i, sq i, p i, p' i]⟩

variable (X C y) in
def IsCentred : Prop := ∀ i, (C i).Fits (X i).bad (X i).gauge 1 ((y i).u - (X i).far) ∧ (X i).far + (y i).u ≤ log (totalSize (C i).depth)

theorem IsGradedMarking.exists_fibre {κ} (m : IsGradedMarking S X D N kind κ) (far : S.Small fun i => (X i).far) {y₁ : I → Pt K}
    (s : IsSystem S X C x' y₁) (s' : IsSystem S X C' x y₁) (hx : S.Small fun i => (x i).u - (x' i).u) (hy : Tame Q S y')
    (ey : ∀ i, y i = y₁ i * y' i) (c : IsCentred X C y) (c' : IsCentred X C' y) :
    ∃ (g g' : I → Pt K) (Z : _), Tame Q S g ∧ Tame Q S g' ∧ (S.Small fun i => ‖Z i‖ ^ 2 - Fintype.card (ι × ι) * log (D i).ncard) ∧
      Serves X kind C (fun i => x i * g i) (fun i => y₁ i * g' i) Z κ ∧ Serves X kind C' (fun i => x i * g i) (fun i => y₁ i * g' i) Z κ ∧
      ((S.Small fun i => (x i).u - (y₁ i).u) → IsBox S X D kind (fun i => y₁ i * g' i) (fun i => x i * g i) Z) := by
  obtain ⟨a, ha, le⟩ := (s.move tame_one hy (fun _ => (mul_one _).symm) ey).tame.small
  obtain ⟨a', ha', le'⟩ := (s'.move tame_one hy (fun _ => (mul_one _).symm) ey).tame.small
  obtain ⟨b, hb, gap⟩ : ∃ b, S.Small b ∧ ((S.Small fun i => (x i).u - (y₁ i).u) → ∀ i, (x i).u - (y i).u ≤ b i) := by
    by_cases h : S.Small fun i => (x i).u - (y₁ i).u
    · exact ⟨_, h.add hy.small, fun _ i => by rw [ey, Pt.mul_u]; grind⟩
    · exact ⟨_, far, fun k => (h k).elim⟩
  obtain ⟨e, he, pos, ge⟩ := ((ha.add hx).max (ha'.max ((s.total.add hx).max (s'.total.max hb)))).exists_nonneg
  simp only [max_le_iff] at ge
  have two i := (X i).two_le
  let g i : Pt K := .central (-(e i + 4 * (X i).far))
  have u i : (x i * g i).u = (x i).u + -(e i + 4 * (X i).far) := rfl
  have r i k : (x i * g i).u + 3 * (X i).far + 1 ≤ ((C i).rep k).u + (y i).u := by
    have := abs_le.1 (le ⟨i, k⟩); simp only [Pt.mul_u, Pt.inv_u] at this; linarith [u i, ge i, two i]
  have r' i k : (x i * g i).u + 3 * (X i).far + 1 ≤ ((C' i).rep k).u + (y i).u := by
    have := abs_le.1 (le' ⟨i, k⟩); simp only [Pt.mul_u, Pt.inv_u] at this; linarith [u i, ge i, two i]
  have each i := (X i).fibre kind (κ i) (y i) (x i * g i) (fun w => (X i).eta kind (κ i) w (x i * g i)) (fun _ => rfl) (C i) (C' i)
    (c i).1 (fun k => by linarith [r i k, two i]) ((le_log_iff_exp_le (s.pos i)).1 (by
      rw [add_max]; exact max_le (c i).2 (by linarith [u i, ge i, two i, neg_abs_le (log (totalSize (C i).depth) - (x' i).u)])))
    (c' i).1 (fun k => by linarith [r' i k, two i]) ((le_log_iff_exp_le (s'.pos i)).1 (by
      rw [add_max]; exact max_le (c' i).2 (by linarith [u i, ge i, two i, neg_abs_le (log (totalSize (C' i).depth) - (x i).u)])))
  choose w Z mem hw norm near f f' using each
  obtain ⟨n, hn, bound⟩ := m.graded
  refine ⟨g, fun i => (y₁ i)⁻¹ * w i, Z, tame_central ((he.add (far.const_mul 4)).mono fun i => abs_le.2 (by constructor <;> linarith [pos i, two i])),
    (hy.mul (g' := fun i => (y i)⁻¹ * w i) ⟨mem, (S.small_const 1).mono fun i => abs_le.2 (by
      rw [Pt.mul_u, Pt.inv_u]; constructor <;> linarith [(hw i).1, (hw i).2])⟩).of_eq (by simp [ey, mul_assoc]),
    (hn.add (S.small_const 1)).mono fun i => ?_, ?_⟩
  · linarith [norm i _ fun _ le => (le_add_of_nonneg_right (by positivity)).trans (bound i _ _ ((X i).balanced le) _ rfl)]
  simp only [mul_inv_cancel_left]
  refine ⟨⟨fun i k => by linarith [r i k, (hw i).1], f⟩, ⟨fun i k => by linarith [r' i k, (hw i).1], f'⟩, fun h => ?_⟩
  exact (IsMarking.isBox m.isGauge far fun i => by linarith [gap h i, ge i, u i, two i, (hw i).1]).near
    ((S.short_const 1).of_dist_le fun i => near i (by linarith [gap h i, ge i, u i, two i]))

end FontaineMazurTheory.Local.Lattice
