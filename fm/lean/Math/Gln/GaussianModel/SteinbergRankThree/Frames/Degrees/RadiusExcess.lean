import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.SingleScaleInequalities
import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.Radius
import Gln.GaussianModel.SteinbergRankThree.Frames.Inclusions.Basic

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Hodge

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k F : SubField Ω} {X Y M : Sys Ω} {e ε Λ Λ' : ℝ}

theorem Including.Goes.unnormalisedHull_sub_le (h : Including.Goes k e X Y) (x : k X.source) (y : k Y.source) (p : 0 ≤ Λ) (l : Λ ≤ Λ') :
    X.raw k Λ' - X.raw k Λ ≤ Y.raw k Λ' - Y.raw k Λ + Λ' * e := by
  obtain ⟨N, A, N', A', rfl, rfl, f, c, le, d⟩ := h
  simp only [Sys.raw_sys_eq_unnormalisedHull, Sys.source_mem_sys] at x y ⊢
  have p' := p.trans l
  have a : rawHull k Λ' N (f.preimage A') ≤ rawHull k Λ' (f.image N) A' := le_rawHull fun K m =>
    (rawHull_le p' (Class.HasMap.preimage c m)).trans
      (add_le_add (Including.excess_preimage_le₆ le_rfl K) (mul_le_mul_of_nonneg_left (f.excess_preimage_le₄ ..) p'))
  have b : rawHull k Λ (f.image N) A' ≤ rawHull k Λ N (f.preimage A') := le_rawHull fun K m =>
    (rawHull_le p (Class.HasMap.image c m)).trans (add_le_add (f.excess_image_le₄ ..) (by rw [Including.excess_image_eq_excess_preimage₄]))
  rw [Hulls.dist_inf_eq] at d
  linarith [unnormalisedHull_sub_le_of_le (Class.HasMap.image c x) y p l le A', unnormalisedHull_le_add_inf x p' A (f.preimage A'),
    unnormalisedHull_le_add_inf x p (f.preimage A') A, mul_le_mul_of_nonneg_left d p', mul_le_mul_of_nonneg_right l (exc_nonneg (N ⊓ A) (f.preimage A'))]

theorem Into.hull_sub_le (h : Into k ε X Y) (r : k.Rich) (x : X.Over k F) (y : Y.Over k F) (p : 0 ≤ Λ) (l : Λ ≤ Λ') :
    X.hull k Λ' - X.hull k Λ ≤ Y.hull k Λ' - Y.hull k Λ + ε * Λ' := by
  obtain ⟨Q, Q', q, q', z, z', e, h⟩ := Including.into_iff.1 h
  have o := x.top.mul (Sys.over_const q z)
  have o' := y.top.mul (Sys.over_const q' z')
  have a := h.unnormalisedHull_sub_le o.source o'.source p l
  simp only [o.raw_eq_rank_mul_hull, o'.raw_eq_rank_mul_hull, Sys.hull_mul_const r x.source (Sys.over_const q z), Sys.hull_mul_const r y.source (Sys.over_const q' z'), p,
    p.trans l, Sys.rank_mul, Sys.rank_sys, excess_bot₂, ← e] at a
  exact le_of_mul_le_mul_left (by linarith) (mul_pos x.pos (Copying.rk_pos.2 z))

namespace Surface.Var
variable [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {T L : Frame Ω G P} {E α : Profile G} {r x κ : ℝ}

variable (v) in
def meanSq (α : Profile G) (Λ : ℝ) (X : Sys Ω) : ℝ := α.area * X.hull v.const (Λ / α.area)

theorem meanSq_chord {a : ℝ} (o : X.Over v.const v.field) (z : α ≠ 0) (p : 0 < a) (l : a ≤ r) :
    v.meanSq α (r ^ 2) X + r / a * v.meanSq α (a ^ 2) X ≤ (r + a) * v.rad α r X := by
  refine le_of_eq_of_le ?_ (o.chord (one_div_pos.2 (Divisor.area_pos.2 z)) p l)
  simp only [meanSq, one_div, div_inv_eq_mul, inv_mul_eq_div]; ring

theorem rad_sq_le_meanSq (o : X.Over v.const v.field) (z : α ≠ 0) (p : 0 < r) : v.rad α r X ^ 2 ≤ v.meanSq α (r ^ 2) X :=
  (o.sq_rad_le (one_div_pos.2 (Divisor.area_pos.2 z)) p.le).trans_eq (by simp only [meanSq, one_div, div_inv_eq_mul, inv_mul_eq_div]; ring)

theorem meanSq_mul_le (h : Into v.const ε X Y) (x : X.Over v.const v.field) (y : Y.Over v.const v.field) (m : M.Over v.const v.field) (z : α ≠ 0)
    (p : 0 ≤ Λ) : v.meanSq α Λ (X * M) ≤ v.meanSq α Λ (Y * M) + ε * Λ := by
  have a := Divisor.area_pos.2 z
  refine (mul_le_mul_of_nonneg_left (h.covers v.rich x y M m.top _ (div_nonneg p a.le)) a.le).trans_eq ?_
  rw [meanSq]; field_simp

theorem thin_over_pad (m : T ∈ v.frames) : ∀ᶠ α in thin G, (v.pad T α).Over v.const v.field :=
  (S.thin_fits (v.subset m)).mp (thin_ne_zero.mono fun _ z f => v.over_pad m f z)

namespace JetSlopeBounds
variable (𝓢 : v.JetSlopeBounds)

structure Carries (T : Frame Ω G P) (E : Profile G) : Prop where
  mem : T ∈ 𝓢.frames
  ne_zero : E ≠ 0
  small : tsupport E ⊆ 𝓢.V
  wide : 𝓢.C * E.peak ≤ T.width

def Exceeds (E : Profile G) (x : ℝ) : Prop := ∃ T, 𝓢.Carries T E ∧ ∀ W, ∃ L, 𝓢.Carries L E ∧ W ≤ L.width ∧ ∃ r > 0,
  ∃ᶠ α in thin G, L.width + T.width + x ≤ v.rad α r (v.pad T α * v.pad L E)

theorem thin_peak (p : 0 < ε) : ∀ᶠ α : Profile G in thin G, 𝓢.C * α.peak ≤ ε :=
  Level.thin_bot (G := G) ▸ ((⊥ : Level G).tendsto_peak.const_mul 𝓢.C).eventually_le_const (by simpa using p)

theorem thin_carries (m : T ∈ 𝓢.frames) : ∀ᶠ α in thin G, 𝓢.Carries T α := by
  filter_upwards [thin_ne_zero, thin_support 𝓢.V_mem, 𝓢.thin_peak T.width_pos] with α z s w using ⟨m, z, s, w⟩

theorem merge {T'} (m : T ∈ 𝓢.frames) (n : L ∈ 𝓢.frames) (m' : T' ∈ 𝓢.frames) (l : T.width + L.width < T'.width) : ∀ᶠ γ in thin G,
    ∀ {M : Sys Ω} {Λ}, M.Over v.const v.field → 0 ≤ Λ → ∀ᶠ α in thin G,
      v.meanSq α Λ (v.pad T α * v.pad L γ * M) ≤ v.meanSq α Λ (v.pad T' α * M) + 1 := by
  filter_upwards [𝓢.thin_carries n, 𝓢.thin_peak T.width_pos, 𝓢.thin_peak (sub_pos.2 l), thin_over_pad (𝓢.subset n)] with γ c w w' o M Λ x p
  filter_upwards [𝓢.upper m n m' c.ne_zero c.small w c.wide (by linarith) (ε := (Λ + 1)⁻¹) (by positivity), thin_over_pad (𝓢.subset m),
    thin_over_pad (𝓢.subset m'), thin_ne_zero] with α i a b z
  exact (meanSq_mul_le i (a.mul o) b x z p).trans (add_le_add le_rfl ((inv_mul_le_one₀ (by positivity)).2 (by linarith)))

variable {𝓢}

namespace Carries

theorem fits (c : 𝓢.Carries T E) : S.Fits T E :=
  ⟨v.subset (𝓢.subset c.mem), c.small.trans 𝓢.V_subset, (mul_le_mul_of_nonneg_right 𝓢.bound_le E.peak_nonneg).trans c.wide⟩

theorem «over» (c : 𝓢.Carries T E) : (v.pad T E).Over v.const v.field := v.over_pad (𝓢.subset c.mem) c.fits c.ne_zero

theorem wider (c : 𝓢.Carries T E) (m : L ∈ 𝓢.frames) (l : T.width ≤ L.width) : 𝓢.Carries L E := ⟨m, c.ne_zero, c.small, c.wide.trans l⟩

theorem le_meanSq (c : 𝓢.Carries T E) (d : 𝓢.Carries L E) (p : 0 < ε) :
    ∀ᶠ α in thin G, L.width ^ 2 - ε ≤ v.meanSq α (L.width ^ 2) (v.pad T α * v.pad L E) := by
  have := L.width_pos
  filter_upwards [𝓢.lower c.mem d.mem d.mem c.ne_zero c.small c.wide d.wide (by linarith [T.width_pos]) (ε := ε / 2 / L.width ^ 2) (by positivity),
    Level.thin_bot (G := G) ▸ v.le_hull_pad v.tower.small (𝓢.subset d.mem) (half_pos p), thin_over_pad (𝓢.subset c.mem),
    thin_over_pad (𝓢.subset d.mem), thin_ne_zero] with α i (h : _ ≤ v.meanSq ..) a b z
  have := meanSq_mul_le i b (a.mul d.over) .one z (sq_nonneg L.width)
  rw [mul_one, mul_one, div_mul_cancel₀ _ (by positivity)] at this
  linarith

theorem meanSq_le (c : 𝓢.Carries T E) (d : 𝓢.Carries L E) (l : T.width + L.width + 𝓢.C * E.peak ≤ r) (r0 : 0 < r) (p : 0 ≤ Λ) :
    ∀ᶠ α in thin G, v.meanSq α Λ (v.pad T α * v.pad L E) ≤ v.meanSq α (r ^ 2) (v.pad T α * v.pad L E) + 2 := by
  obtain ⟨T', m, rfl⟩ := 𝓢.exists_frame r0
  filter_upwards [𝓢.upper c.mem d.mem m c.ne_zero c.small c.wide d.wide l (ε := (Λ + T'.width ^ 2)⁻¹) (by positivity),
    Level.thin_bot (G := G) ▸ v.le_hull_pad v.tower.small (𝓢.subset m) one_pos, thin_over_pad (𝓢.subset c.mem), 𝓢.thin_carries m] with α i h a b
  have α0 := Divisor.area_pos.2 b.ne_zero
  have := T'.unit_pos
  have k := i.hull_sub_le v.rich (a.mul d.over) b.over (Λ := T'.width ^ 2 / α.area) (Λ' := (Λ + T'.width ^ 2) / α.area) (by positivity)
    (by gcongr; linarith)
  have s := Sys.hull_le_size (X := v.pad T' α) (k := v.const) (Λ := (Λ + T'.width ^ 2) / α.area) (by positivity)
  rw [v.size_pad, v.rank_pad b.fits, mul_div_mul_left _ _ this.ne'] at s
  rw [← mul_div_assoc, inv_mul_cancel₀ (by positivity)] at k
  have mono := Sys.hull_mono (X := v.pad T α * v.pad L E) (k := v.const) (Λ := Λ / α.area) (Λ' := (Λ + T'.width ^ 2) / α.area) (by positivity)
    (by gcongr; linarith [sq_nonneg T'.width])
  have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add k s) mono) α0.le
  simp only [mul_add, mul_sub, mul_div_cancel₀ _ α0.ne'] at this
  simp only [meanSq]
  linarith

theorem exists_meanSq_le (c : 𝓢.Carries T E) (h : ¬𝓢.Exceeds E x) : ∃ B W, ∀ L, 𝓢.Carries L E → W ≤ L.width → ∀ Λ ≥ 0,
    ∀ᶠ α in thin G, v.meanSq α Λ (v.pad T α * v.pad L E) ≤ L.width ^ 2 + 2 * L.width * (T.width + x) + B := by
  simp only [Exceeds, not_exists, not_and, not_forall, not_frequently, not_le] at h
  obtain ⟨W, h⟩ := h T c
  obtain ⟨D, D0, eq⟩ : ∃ D > 0, T.width + 𝓢.C * E.peak = D :=
    ⟨_, add_pos_of_pos_of_nonneg T.width_pos (mul_nonneg (by linarith [S.one_le_bound, 𝓢.bound_le]) E.peak_nonneg), rfl⟩
  refine ⟨D * (T.width + x) + 3, W, fun L d w Λ p => ?_⟩
  have a := L.width_pos
  filter_upwards [h L d w (L.width + D) (by positivity), c.le_meanSq d (ε := L.width / (L.width + D)) (by positivity),
    c.meanSq_le d (r := L.width + D) (by linarith) (by positivity) p, 𝓢.thin_carries c.mem] with α h low up b
  have k := meanSq_chord (b.over.mul d.over) b.ne_zero a (le_add_of_nonneg_right D0.le)
  have e : (L.width + D) / L.width * (L.width ^ 2 - L.width / (L.width + D)) = (L.width + D) * L.width - 1 := by field_simp
  linarith [mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ (L.width + D) / L.width),
    mul_le_mul_of_nonneg_left h.le (by positivity : 0 ≤ L.width + D + L.width)]

theorem leaf_le (c : 𝓢.Carries T E) (h : ¬𝓢.Exceeds E x) {B} (b : B ∈ 𝓢.frames) (p : 0 < ε) : ∀ᶠ γ in thin G, ∃ W, ∀ L, 𝓢.Carries L E →
    W ≤ L.width → ∀ Λ ≥ 0, ∀ᶠ α in thin G,
      v.meanSq α Λ (v.pad T α * (v.pad L E * v.pad B γ)) ≤ L.width ^ 2 + 2 * L.width * (T.width + B.width + x + 2 * ε) := by
  obtain ⟨T', m, w⟩ := 𝓢.exists_frame (add_pos (add_pos T.width_pos B.width_pos) p)
  obtain ⟨K, W, h⟩ := (c.wider m (by linarith [B.width_pos])).exists_meanSq_le h
  filter_upwards [𝓢.merge c.mem b m (by linarith)] with γ g
  refine ⟨max W ((K + 1) / (2 * ε)), fun L d l Λ q => ?_⟩
  rw [max_le_iff, div_le_iff₀ (by positivity)] at l
  filter_upwards [h L d l.1 Λ q, g d.over q] with α h g
  rw [mul_comm (v.pad L E), ← mul_assoc]
  rw [w] at h
  linarith [l.2]

end Carries

variable (𝓢) in
theorem exists_carries (z : E ≠ 0) (s : tsupport E ⊆ 𝓢.V) (W : ℝ) : ∃ T, 𝓢.Carries T E ∧ W ≤ T.width := by
  obtain ⟨T, m, w⟩ := 𝓢.exists_frame (w := max 1 (max W (𝓢.C * E.peak))) (by positivity)
  exact ⟨T, ⟨m, z, s, by simp [w]⟩, by simp [w]⟩

variable [v.Pointed]

theorem Exceeds.le (h : 𝓢.Exceeds E x) (k : v.HasPadDegrees κ) : x ≤ κ * E.peak := le_of_forall_pos_le_add fun ε p => by
  obtain ⟨T, c, h⟩ := h
  obtain ⟨L, d, -, r, r0, h⟩ := h 0
  have f : v.tower.Fits L E := ⟨𝓢.subset d.mem, d.fits, by simp [Level.Fixes], d.ne_zero⟩
  obtain ⟨α, a, b⟩ := (h.and_eventually ((v.bogomolov f.finite).rad_le (𝓢.subset c.mem) r0 p)).exists
  linarith [k f.mem d.fits d.ne_zero]

variable (𝓢) in
theorem exists_exceeds (z : E ≠ 0) (s : tsupport E ⊆ 𝓢.V) (k : v.HasPadDegrees κ) (p : 0 < ε) : ∃ x, 𝓢.Exceeds E x ∧ ¬𝓢.Exceeds E (x + ε) := by
  obtain ⟨T, c, -⟩ := 𝓢.exists_carries z s 0
  have n : 𝓢.Exceeds E (-T.width - 1) := ⟨T, c, fun W => (𝓢.exists_carries z s W).imp fun L ⟨d, w⟩ => ⟨d, w, _, L.width_pos, Eventually.frequently (by
    filter_upwards [c.le_meanSq d L.width_pos, 𝓢.thin_carries c.mem] with α h b
    have k := meanSq_chord (b.over.mul d.over) b.ne_zero L.width_pos le_rfl
    rw [div_self L.width_pos.ne'] at k
    exact le_of_mul_le_mul_left (by linarith) L.width_pos)⟩⟩
  obtain ⟨x, h, l⟩ := exists_lt_of_lt_csSup (s := {x | 𝓢.Exceeds E x}) ⟨_, n⟩ (sub_lt_self _ p)
  exact ⟨x, h, fun h => by linarith [le_csSup (s := {x | 𝓢.Exceeds E x}) ⟨_, fun _ h => Exceeds.le h k⟩ h]⟩

theorem Exceeds.exists_le_meanSq (h : 𝓢.Exceeds E x) (p : 0 < ε) : ∃ T, 𝓢.Carries T E ∧ ∃ T₂ ∈ v.frames, ∀ {Y : Sys Ω} {r ρ}, Y.Over v.const v.field →
    0 < r → (∀ᶠ β in thin G, ρ ≤ v.rad β r (v.pad T₂ β * Y)) → ∀ W, ∃ L, 𝓢.Carries L E ∧ W ≤ L.width ∧ ∃ Λ ≥ 0, ∀ᶠ α in thin G,
      L.width ^ 2 + 2 * L.width * (T.width + ρ + x - 6 * ε) ≤ v.meanSq α Λ (v.pad T α * (v.pad L E * Y)) := by
  obtain ⟨T₁, c, h⟩ := h
  have := T₁.width_pos
  obtain ⟨T₂, m₂, w₂⟩ := 𝓢.exists_frame p
  obtain ⟨T₃, m₃, w₃⟩ := 𝓢.exists_frame (w := T₁.width + 2 * ε) (by positivity)
  obtain ⟨T, m, w⟩ := 𝓢.exists_frame (w := T₁.width + 4 * ε) (by positivity)
  refine ⟨T, c.wider m (by linarith), T₂, 𝓢.subset m₂, fun {Y r ρ} y r0 k W => ?_⟩
  obtain ⟨L, d, l, r₁, p₁, h⟩ := h (max W (1 / ε))
  rw [max_le_iff, div_le_iff₀ p] at l
  obtain ⟨s, thin, add⟩ := v.radiiAdd d.over y (𝓢.subset m₂) (𝓢.subset c.mem) (𝓢.subset m₂) p₁ r0 (lt_min p one_pos)
  obtain ⟨α₁, h, s₁, o₁, g₁⟩ := (h.and_eventually (Eventually.and thin ((thin_over_pad (𝓢.subset c.mem)).and (𝓢.merge m₂ c.mem m₃ (by linarith))))).exists
  obtain ⟨α₂, k, s₂, o₂, g₂⟩ := (k.and (Eventually.and thin ((thin_over_pad (𝓢.subset m₂)).and (𝓢.merge m₃ m₂ m (by linarith))))).exists
  refine ⟨L, d, l.1, (r₁ + r) ^ 2, sq_nonneg _, ?_⟩
  filter_upwards [add α₁ s₁ α₂ s₂ _ (.refl (o₂.mul y).source) (mul_le_of_le_one_left (Sys.rank_nonneg _) (min_le_right ..)) _ (.inl ⟨rfl, rfl⟩),
    g₁ (o₂.mul (d.over.mul y)) (sq_nonneg (r₁ + r)), g₂ (d.over.mul y) (sq_nonneg (r₁ + r)), 𝓢.thin_carries m₂] with α add g₁ g₂ b
  have sq := rad_sq_le_meanSq (b.over.mul ((o₁.mul d.over).mul (o₂.mul y))) b.ne_zero (add_pos p₁ r0)
  generalize v.rad α _ _ = ρ' at add sq
  simp only [mul_assoc, mul_left_comm (v.pad T₂ α₂)] at sq g₁ g₂
  have : L.width + T₁.width + x + ρ - ε ≤ ρ' := by linarith [min_le_left ε 1]
  rw [w]
  linarith [sq_nonneg (ρ' - L.width), mul_le_mul_of_nonneg_left this L.width_pos.le, l.2]

theorem Exceeds.exists_sub (h : 𝓢.Exceeds E x) (p : 0 < ε) : ∃ T, 𝓢.Carries T E ∧ ∀ B ∈ v.frames, ∀ {Y : Sys Ω}, Y.Over v.const v.field →
    ∀ᶠ γ in thin G, ∀ Z : Sys Ω, Z.Over v.const v.field → Z.IsSub v.const (v.pad B γ * Y) → ε * (v.pad B γ * Y).rank ≤ Z.rank →
      ∀ W, ∃ L, 𝓢.Carries L E ∧ W ≤ L.width ∧ ∃ Λ ≥ 0, ∀ᶠ α in thin G,
        L.width ^ 2 + 2 * L.width * (T.width + v.rad γ B.width Z + x - 10 * ε) ≤ v.meanSq α Λ (v.pad T α * (v.pad L E * Z)) := by
  obtain ⟨T₁, c, T₂, m₂, h⟩ := h.exists_le_meanSq p
  have := T₁.width_pos
  obtain ⟨T₃, m₃, w₃⟩ := 𝓢.exists_frame p
  obtain ⟨T, m, w⟩ := 𝓢.exists_frame (w := T₁.width + 2 * ε) (by positivity)
  refine ⟨T, c.wider m (by linarith), fun B b Y y => ?_⟩
  obtain ⟨s, thin, add⟩ := v.radiiAdd .one y m₂ (𝓢.subset m₃) b one_pos B.width_pos p
  obtain ⟨α₁, s₁, c₁, g⟩ := (Eventually.and thin ((𝓢.thin_carries m₃).and (𝓢.merge c.mem m₃ m (by linarith)))).exists
  have o := c₁.over
  filter_upwards [thin] with γ s₂ Z z sub share W
  obtain ⟨L, d, l, Λ, q, h⟩ := h (r := 1 + (B.width + B.width ^ 2 / ε)) (ρ := v.rad γ B.width Z - ε) (o.mul z) (by have := B.width_pos; positivity)
    ((add α₁ s₁ γ s₂ Z sub share _ (.inr rfl)).mono fun β h => by
    have : 0 ≤ v.rad α₁ 1 (v.pad T₃ α₁) := Sys.rad_nonneg (one_div_pos.2 (Divisor.area_pos.2 c₁.ne_zero)) zero_le_one
    rw [mul_one] at h; linarith) (max W (1 / ε))
  rw [max_le_iff, div_le_iff₀ p] at l
  refine ⟨L, d, l.1, Λ, q, ?_⟩
  filter_upwards [h, g (d.over.mul z) q] with α h g
  rw [mul_assoc, mul_left_comm (v.pad T₃ α₁)] at g
  rw [w]
  linarith [l.2]

end JetSlopeBounds
end Surface.Var
end SteinbergRankThree
