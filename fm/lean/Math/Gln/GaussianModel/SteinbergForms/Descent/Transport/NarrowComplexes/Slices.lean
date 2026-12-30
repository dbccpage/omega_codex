import Gln.GaussianModel.SteinbergForms.Descent.Transport.NarrowComplexes.Degeneration
import Gln.GaussianModel.SteinbergForms.Descent.Transport.NarrowComplexes.TameMeans

noncomputable section

namespace SteinbergForms.Descent.Transport
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Cx Filter Topology Finset SteinbergRankThree.Picard.Slices Triangles Real

variable {k K F : Lin} [Tensor k] [Tensor K] [Tensor F] {J α : Type} [Preorder J] [Fintype J] [Finite α] {i : SitedFieldEmbedding k K} {e : SitedFieldEmbedding K F} {B : K.Sub Unit}
  {S R : Set Site} (m : Mixing i e B S R) {P : J → Class K} {P' Q : J → Class F} (σ : Angles (QuasiIsoClass P)) (σ' : Angles (QuasiIsoClass P')) (τ : Angles (QuasiIsoClass Q))

structure Mixing.Sees (ρ : ℤ → ∀ {A E : Cx K J}, A.Hom E → ℝ) (ν : ℤ → ∀ {A E : Cx F J}, A.Hom E → ℝ) : Prop where
  exact : IsExact ν
  cut : ∀ᶠ Y in shared R, ∀ {X : K.Sub Unit} {A E : Cx K J} (f : A.Hom E), On Yᶜ X → A.In (fun _ => Apart X) → E.In (fun _ => Apart X) →
    ∀ n, ρ n (f.cut X) = rk X * ρ n f
  limit {G : Cx F J} {M : m.W → Like K G} : m.track.Follows M → ∀ ε > 0, ∀ᶠ w in m.l, ∀ n, ν n (ofCut G (e B)) ≤ ρ n (ofCut (M w).cx (m.stage w).value) + ε

structure Mixing.Suits (Z : Set Site) (M : ℝ) (C : K.Sub Unit) : Prop where
  apt : StabilityHypotheses σ Z M
  splitter : Splitter (fun j => P j ⊓ On Sᶜ) B C σ
  mono : Monotone P
  on_B : On S B
  countable : (Z ∪ S).Countable
  disjoint : Disjoint S Z
  shared : Disjoint (Z ∪ S) R
  cuts : τ.HasCuts
  tame (j) : Q j ≤ plain (e.comp i) ((P j ⊓ On Sᶜ).preimage i.toHom ⊓ On Rᶜ) R
  le (j) : Q j ≤ P' j
  mem (j) : P' j (e B)
  same {G : Cx F J} : G.In Q → Scaled σ' (cl P' G) 1 τ (cl Q G)
  cut {G : Cx F J} : G.In Q → Scaled σ' (cl P' (G.cut (e B))) (rk B) τ (cl Q G)
  limit {G : Cx F J} {M : m.W → Like K G} : m.track.Follows M → G.In P' → (∀ᶠ w in m.l, (M w).cx.In P) → Approaches σ' σ m.l (fun w => cl P (M w).cx) (cl P' G)

variable (ρ : α → ℤ → ∀ {A E : Cx K J}, A.Hom E → ℝ) (ν : α → ℤ → ∀ {A E : Cx F J}, A.Hom E → ℝ) (D : α → ℝ)

def Mixing.Reaches (G : Cx F J) (ε : ℝ) : Prop := ∀ᶠ w in m.l, ∃ V : Cx K J, (V.In fun j => P j ⊓ On Sᶜ) ∧
  wide σ 0 (cl P V) ≤ rk (m.stage w).cell * (wide τ 0 (cl Q G) + ε) ∧ ∀ a n, rk (m.stage w).cell * (ν a n (ofCut G (e B)) - (D a + 1) * ε) ≤ ρ a n (ofCut V B)

namespace Mixing.Suits
variable {m σ σ' τ ρ ν D} {Z : Set Site} {M : ℝ} {C : K.Sub Unit} (h : m.Suits σ σ' τ Z M C) {G : Cx F J} {ε : ℝ}
include h

theorem exists_ready (g : G.In Q) {r K' ψ u δ} (r1 : r ≤ 1) (K0 : 0 < K') (gap : ∀ θ E, σ.mass E ≤ K' * (σ.above θ E + σ.below (θ + r) E))
    (mass : τ.mass (cl Q G) < u) (narrow : wide τ (ψ + r) (cl Q G) < δ) (top : wide τ ψ (cl Q G) < δ / (3 * K')) :
    ∃ A E : m.W → Like K G, (m.track.Follows fun w => (A w).sup (E w)) ∧ ∀ᶠ w in m.l, Ready σ B S Z M (ψ + r) (m.stage w) ((A w).incl (E w)) u δ := by
  choose N f mem using m.exists_follows (Q := fun j => P j ⊓ On Sᶜ) (h.mono.inf monotone_const) h.countable h.shared
    (fun j _ _ _ o => ⟨h.apt.mem j (On.mono o (by simp)), On.mono o (by simp)⟩) (g.mono h.tame)
  have lo := (f true).inf (f false); have hi := (f true).sup (f false)
  refine ⟨_, _, hi, ?_⟩
  have own (b w n j) : (P j ⊓ On ((m.stage w).sites ∪ S)ᶜ) ((N b w).sub n j) := ⟨(mem b w n j).1.1, Set.compl_union .. ▸ On.inter (mem b w n j).2.1 (mem b w n j).1.2⟩
  have a (w n j) := Class.inf _ (own true w n j) (own false w n j)
  have b (w n j) := Class.sup _ (own true w n j) (own false w n j)
  have big := m.large.eventually (p := (Z ∪ S ⊆ ·)) ⟨_, h.shared.subset_compl_right, h.countable, fun _ => id⟩
  have l₀ := h.limit lo (g.mono h.le) (.of_forall fun w n j => (a w n j).1)
  have l₁ := h.limit hi (g.mono h.le) (.of_forall fun w n j => (b w n j).1)
  have l₂ := h.limit (hi.cut m.value) (isIn_cut (g.mono h.le) h.mem) (big.mono fun w l n j => Class.inf _ (b w n j).1
    (Class.pow _ (h.apt.mem j (On.mono (m.stage w).on_value (by have := h.disjoint; clear * - this l; sites)))))
  have pos := (wide_nonneg ..).trans_lt narrow
  have fin := eventually_cofinite.1 hi.confined
  obtain ⟨c, c0, small⟩ := exists_pos_mul_lt pos (M * #fin.toFinset)
  filter_upwards [big, l₀.wide (θ := ψ) (b := δ / (3 * K')) (by rwa [(h.same g).wide, one_mul]), l₁.wide (θ := ψ + r) (b := δ) (by rwa [(h.same g).wide, one_mul]),
    l₁.mass (b := u) (by rwa [(h.same g).mass, one_mul]),
    l₂.wide (((h.cut g).wide _).trans_lt ((mul_le_of_le_one_left (wide_nonneg ..) (rk_le_one B)).trans_lt narrow)), l₁.lin (half_pos pos), l₂.lin (half_pos pos),
    (m.err.const_mul (Nat.card G.ι : ℝ)).eventually_le_const (u := c) (by simpa), eventually_all.2 fun j => fin.toFinset.eventually_all.2 fun n _ =>
      ((m.track.rk (hi.rel n j)).sub (m.track.rk (lo.rel n j))).eventually_le_const (u := c) (by simpa)] with w big w₀ w₁ mass w₂ z₁ z₂ err near
  refine ⟨big, a w, b w, by simp, fun {n j x} k => ?_, ⟨_, c, fun n k => not_not.1 (mt fin.mem_toFinset.2 k) w, err, near, small.le⟩, fun η η0 => ?_, mass, w₁, w₂,
    fun t => ?_⟩
  · exact Lin.Sub.mem_sup.2 ⟨_, (mem true w n j).2.2 x k.1, _, neg_mem ((mem false w n j).2.2 x k.2), by ext; simp [Stage.diff, sub_eq_add_neg]⟩
  · obtain ⟨A, f, k, p, q⟩ := h.apt.cuts ((m.stage w).countable.union (h.countable.mono Set.subset_union_right)) ((N true w).inf (N false w)).cx (a w) (ψ + r)
      (min η (δ / (3 * K'))) (by positivity)
    rw [le_min_iff] at p q
    refine ⟨A, f, k, p.1, ?_⟩
    grw [gap ψ, q.2, above_cone ψ (tri f (k.mono fun _ => inf_le_left) fun n j => (a w n j).1) p.2 ((above_le_wide ..).trans w₀)]; field_simp; norm_num
  · have p := neg_le_of_abs_le (z₁ t); have q := le_of_abs_le (z₂ t); have := rk_nonneg B
    rw [(h.same g).lin] at p; rw [(h.cut g).lin] at q
    linear_combination rk B * p + q + δ / 2 * rk_le_one B

variable (probe : ∀ a, IsTruncatedEulerChar (fun j => P j ⊓ On Sᶜ) σ (ρ a) (D a)) (sees : ∀ a, m.Sees (ρ a) (ν a))
include probe sees

theorem narrow (Θ : ℝ) (pos : 0 < ε) :
    ∃ δ > 0, ∀ {G : Cx F J} {ψ u}, G.In Q → |ψ| ≤ Θ → τ.mass (cl Q G) < u → wide τ ψ (cl Q G) ≤ δ * u → m.Reaches σ τ ρ ν D G (ε * u) := by
  obtain ⟨δ₁, p₁, tails⟩ := exists_wide_le (Θ + 1) pos
  obtain ⟨η, η0, a₁, a₂⟩ : ∃ η > 0, η ≤ δ₁ / 2 ∧ η ≤ ε / 2 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  obtain ⟨δ₂, p₂, main⟩ := exists_of_ready η0
  obtain ⟨r, r0, r₁, r₂, r₃⟩ : ∃ r > 0, r ≤ 1 ∧ r ≤ δ₁ / 2 ∧ r ≤ δ₂ / 3 := ⟨min 1 (min (δ₁ / 2) (δ₂ / 3)), by positivity, by simp⟩
  obtain ⟨K', K0, gap⟩ := exists_gap.{1} r0
  obtain ⟨δ, δ0, d₁, d₂⟩ : ∃ δ > 0, δ ≤ r ∧ δ ≤ δ₂ / (6 * K') := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  refine ⟨δ, δ0, fun {G ψ u} g near mass narrow => ?_⟩
  have u0 := (τ.mass_nonneg _).trans_lt mass
  have moved : wide τ (ψ + r) (cl Q G) ≤ 2 * r * u := by grw [wide_add_le τ ψ _ r0.le, narrow, mass, d₁]; linarith
  obtain ⟨A, E, f, ready⟩ := h.exists_ready (δ := δ₂ * u) g r₁ K0 (gap σ) mass (by grw [moved, r₃]; linarith [mul_pos p₂ u0])
    (by grw [narrow, d₂]; field_simp; norm_num)
  have lim := h.limit f (g.mono h.le) (ready.mono fun _ r => r.target.mono fun _ => inf_le_left)
  filter_upwards [ready, lim.lin (mul_pos η0 u0), eventually_all.2 fun a => (sees a).limit f _ (mul_pos η0 u0),
    m.large.eventually (eventually_all.2 fun a => (sees a).cut)] with w ready lin limit cut
  obtain ⟨V, v⟩ := main h.apt h.splitter h.on_B (h.countable.mono Set.subset_union_right) h.disjoint u0 ready
  have m0 := (m.stage w).pos; have d := (m.stage w).disjoint; have sub := ready.subset; have o := (m.stage w).on_cell
  have ind : ((A w).sup (E w)).cx.In fun _ => Apart (m.stage w).cell := fun n j => (On.indep_compl (On.inl o) (ready.target n j).2).symm
  refine ⟨V, v.isIn, tails (ψ := ψ + r) (by grw [abs_add_le, abs_of_pos r0, near, r₁]) m0 mass.le (by grw [moved, r₂]; linarith)
    (by linear_combination v.wide_le + rk (m.stage w).cell * u * (a₁ + p₁.le / 2)) fun t => ?_, fun a n => ?_⟩
  · have p := v.lin_le t; have q := le_of_abs_le (lin t)
    rw [(h.apt.cut (ready.target.mono fun _ => inf_le_left) (On.mono o (by clear * - d sub; sites)) ind).lin] at p; rw [(h.same g).lin] at q
    linear_combination p + rk (m.stage w).cell * (q + 2 * u * a₁)
  · have p := v.probe (probe a) n; have := (probe a).pos
    rw [cut a _ (On.mono o d.subset_compl_right) (isIn_cut ind fun _ => On.indep (m.stage w).on_value o (by clear * - d sub; sites)) ind] at p
    linear_combination p + rk (m.stage w).cell * (limit a n + (D a + 1) * u * (a₂ + pos.le / 2))

omit h sees [Fintype J] [Finite α] in
theorem _root_.SteinbergForms.Descent.Transport.Mixing.Reaches.weaken {δ} (r : m.Reaches σ τ ρ ν D G δ) (l : δ ≤ ε) : m.Reaches σ τ ρ ν D G ε :=
  Eventually.mono r fun w ⟨V, v, p, q⟩ => have := (m.stage w).pos
    ⟨V, v, by grw [p, l], fun a n => by have := (probe a).pos; grw [← q, l]⟩

omit [Fintype J] [Finite α] in
theorem add {A : Cx F J} {δ} (f : A.Hom G) (p : m.Reaches σ τ ρ ν D A δ) (q : m.Reaches σ τ ρ ν D f.cone ε) {η} (pos : 0 ≤ η)
    (l : wide τ 0 (cl Q A) + wide τ 0 (cl Q f.cone) ≤ wide τ 0 (cl Q G) + η) : m.Reaches σ τ ρ ν D G (δ + ε + η) := by
  filter_upwards [p, q] with w ⟨U, u, p, p'⟩ ⟨V, v, q, q'⟩
  obtain ⟨X, x, t, k⟩ := exists_add h.splitter u v
  have := (m.stage w).pos
  refine ⟨X, x, by linear_combination wide_le σ t 0 + p + q + rk (m.stage w).cell * l, fun a n => ?_⟩
  have s := ((sees a).exact (ofCut A (e B)) (ofCut G (e B)) (f.cut _) f (by simp) n).2.1
  have := (probe a).pos
  simp only [coneMap_ofCut (ν a n)] at s
  rw [k (probe a)]; linear_combination p' a n + q' a n + rk (m.stage w).cell * (s + (D a + 1) * pos)

theorem reaches (g : G.In Q) (pos : 0 < ε) : m.Reaches σ τ ρ ν D G ε := by
  obtain ⟨Θ, t0, top, bot⟩ := ((eventually_gt_atTop 0).and ((τ.above_atTop (cl Q G)).and (tendsto_neg_atTop_atBot.eventually (τ.below_atBot (cl Q G))))).exists
  obtain ⟨c, c0, small⟩ := exists_pos_mul_lt pos (2 * τ.mass (cl Q G) + 1)
  obtain ⟨δ, δ0, narrow⟩ := h.narrow probe sees Θ c0
  replace narrow {G : Cx F J} {ψ η} (g : G.In Q) (near : |ψ| ≤ Θ) (pos : 0 < η) : m.Reaches σ τ ρ ν D G (c * (τ.mass (cl Q G) + wide τ ψ (cl Q G) / δ + η)) :=
    narrow g near (by linarith [div_nonneg (wide_nonneg τ ψ (cl Q G)) δ0.le]) ((div_le_iff₀' δ0).1 (by linarith [τ.mass_nonneg (cl Q G)]))
  obtain ⟨N, N0, fine⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (2 * Θ)).eventually_le_const δ0)).exists
  obtain ⟨Δ, Δ0, fine, all⟩ : ∃ Δ > 0, Δ / δ ≤ 1 ∧ -Θ + N * Δ = Θ := ⟨_, by positivity, (div_le_one δ0).2 fine, by field_simp; norm_num⟩
  suffices ∀ (n : ℕ) (θ), -Θ ≤ θ → θ + n * Δ = Θ → ∀ G : Cx F J, G.In Q → ∀ η > 0,
      m.Reaches σ τ ρ ν D G (c * (2 * τ.mass (cl Q G) + (τ.above Θ (cl Q G) + τ.below θ (cl Q G)) / δ + η)) from
    (this N _ le_rfl all G g 1 one_pos).weaken probe (by simpa [top, bot, mul_comm c] using small.le)
  intro n
  induction n with
  | zero =>
    intro θ lo e G g η pos
    obtain rfl : θ = Θ := by simpa using e
    exact (narrow g (abs_of_pos t0).le pos).weaken probe (by unfold wide; gcongr; linarith [τ.mass_nonneg (cl Q G)])
  | succ n ih =>
    intro θ lo e G g η pos
    obtain ⟨κ, κ0, small⟩ := exists_pos_mul_lt (mul_pos c0 pos) (c * (4 + 4 / δ) + 2)
    obtain ⟨_, _, cut⟩ := h.cuts.exists_isCut (cl Q G) (θ + Δ) κ0
    obtain ⟨A, f, a, rfl, rfl⟩ := (tri_iff g).1 cut.tri
    refine (h.add probe sees f (narrow (ψ := θ) a (abs_le.2 ⟨lo, e ▸ le_add_of_nonneg_right (by positivity)⟩) κ0)
      (ih (θ + Δ) (by linarith) (by push_cast at e; linarith) _ (a.cone g f) κ κ0) (η := 2 * κ) (by positivity)
      (by unfold wide; linarith only [cut.above_add 0, cut.below_add 0])).weaken probe ?_
    have := τ.mass_nonneg (cl Q A)
    unfold wide
    linear_combination small.le + c * (2 * cut.mass_add + τ.mass (cl Q A) * fine + (τ.above_le_add (cl Q A) (le_add_of_nonneg_right (a := θ) Δ0.le) +
      cut.above_le + cut.below_le + cut.above_add Θ + cut.below_add θ + τ.above_nonneg Θ (cl Q A) + τ.below_nonneg θ (cl Q f.cone)) / δ)

end Mixing.Suits
end SteinbergForms.Descent.Transport
