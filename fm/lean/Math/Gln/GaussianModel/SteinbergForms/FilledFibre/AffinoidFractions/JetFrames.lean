import Gln.GaussianModel.SteinbergForms.FilledFibre.AffinoidFractions.LeafFractions
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.ProjectorEmbedding
import Gln.GaussianModel.SteinbergForms.Leaf.Lists.Main

noncomputable section
namespace SteinbergForms.Filling.Stokes.Make
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small IsProj)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Filling.Stage (Back SectionFractionData Blocks mix)
open Cells (apart above)
open SteinbergForms.Leaf.Potential (lg)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {A : Leaf.Annulus} {W : Walls m} {Y : Set (Pt (m + 1))}
  {V : Finset Rim} {X : L.Listing (gauss m) V} {d : Leaf.Side → ℝ} {S T U : Set Site} {e : Bop K} {φ : L.Fun} {t : ℝ}

omit [SteinbergRankThree.Datum] in
theorem exists_middle (l : S ⊆ T) (i : (T \ S).Infinite) : ∃ U, S ⊆ U ∧ U ⊆ T ∧ (U \ S).Infinite ∧ (T \ U).Infinite := by
  obtain ⟨A, B, e, d, q⟩ := i.exists_union_disjoint_cardinal_eq_of_infinite
  have : A.Infinite ↔ B.Infinite := by simp only [← infinite_coe_iff, Cardinal.infinite_iff, q]
  obtain ⟨a, b⟩ : A.Infinite ∧ B.Infinite := by simpa [← e, this] using i
  rw [disjoint_left] at d; simp only [Set.ext_iff, mem_union, Set.mem_sdiff] at e
  exact ⟨S ∪ A, by simp, by grind, a.mono (by grind), b.mono (by grind)⟩

variable (L V) in
def lists : Filter (L.Listing (gauss m) V) where
  sets := {s | ∃ U ∈ 𝓝 1, ∃ r > 0, ∀ᶠ X in L.long (gauss m) V, Fine X univ (U, r) → X ∈ s}
  univ_sets := ⟨_, univ_mem, 1, one_pos, by simp⟩
  sets_of_superset := fun ⟨U, u, r, p, h⟩ l => ⟨U, u, r, p, h.mono fun _ h k => l (h k)⟩
  inter_sets := fun ⟨_, u, _, p, h⟩ ⟨_, v, _, q, k⟩ => ⟨_, inter_mem u v, _, lt_min p q, by
    filter_upwards [h, k] with X h k f
    exact ⟨h fun j => ⟨(f j).1.trans (by gcongr; simp), fun _ i => (le_min_iff.1 ((f j).2 i).out).1⟩,
      k fun j => ⟨(f j).1.trans (by gcongr; simp), fun _ i => (le_min_iff.1 ((f j).2 i).out).2⟩⟩⟩

theorem lists_le : lists L V ≤ L.long (gauss m) V := fun _ h => ⟨_, univ_mem, 1, one_pos, Eventually.mono h fun _ h _ => h⟩

theorem eventually_fine {U : Set G} (u : U ∈ 𝓝 1) (p : 0 < t) : ∀ᶠ X in lists L V, Fine X univ (U, t) := ⟨U, u, t, p, .of_forall fun _ => id⟩

variable (L) in
structure Stock (O : Set G) where
  unit : ℝ
  pos : 0 < unit
  reach : Finset Rim → Set (Pt (m + 1))
  bounded (V : Finset Rim) : Leaf.Bounded (reach V)
  out {V : Finset Rim} : (V : Set Rim).Pairwise Rim.Apart → ∃ᶠ X in lists L V, X.unit = unit ∧ ∀ j, X.leaves j ⊆ O ∧ X.piece j ⊆ reach V

theorem nonempty_stock (two : 2 ≤ m) (b : Back L) : Nonempty (Stock L b.home) := by
  obtain ⟨κ, p, h⟩ := L.exists_listing two
  choose Y y h using fun V a => h (gauss m) V a _ b.subset b.isOpen b.nonempty
  refine ⟨κ, p, fun V => ⋃ a, Y V a, fun V => ?_, fun a ⟨U, u, r, p, k⟩ => h _ a U u r p (k.mono fun X k h => k
    (fun j => ⟨(h.2 j).1.trans (by simp), fun z i => ((h.2 j).2 z i).2⟩) ⟨h.1, fun j => ⟨(h.2 j).1.trans (by simp), fun z i => mem_iUnion_of_mem a ((h.2 j).2 z i).1⟩⟩)⟩
  by_cases a : (V : Set Rim).Pairwise Rim.Apart
  exacts [(y V a).subset (by simp), (y ∅ (by simp)).subset (by simp [a])]

variable (X d T e) in
structure Rack where
  sites : Set Site
  subset : L.sites ⊆ sites ∧ sites ⊆ T
  spare : (T \ sites).Infinite
  on_cut : e.On sites
  block : X.J → Bop K
  jets : X.Jets d sites e block
  blocks : Blocks T block
  rank (j) : (block j).rank = X.unit * e.rank * (X.share (X.leaves j) * (X.rim j).volume m d)

theorem volume_pos (p : ∀ k, 0 < d k) (c : Rim) : 0 < c.volume m d := mul_pos (pow_pos (mul_pos (p _) (p _)) _) (p _)

theorem eventually_rack (p : ∀ k, 0 < d k) {κ : ℝ} (o : 0 < κ) : ∀ᶠ X in lists L V, X.unit = κ → ∀ S T (e : Bop K), L.sites ⊆ S → S ⊆ T → T.Countable →
    (T \ S).Infinite → IsProj e → e.On (S \ L.sites) → κ * e.rank * ∑ c ∈ V, c.volume m d ≤ 1 → Nonempty (Rack X d T e) := by
  obtain ⟨ε, q, l⟩ := exists_pos_mul_lt one_pos (κ * ∑ c ∈ V, c.volume m d)
  filter_upwards [lists_le (eventually_share q)] with X s u S T e a c n i pe oe r
  obtain ⟨U, x, y, i, j⟩ := exists_middle c i
  obtain ⟨U', x', y', j, k⟩ := exists_middle y j
  have v := volume_pos (m := m) p; have := e.rank_nonneg; subst u
  obtain ⟨π, b, h⟩ := Limit.exists_blocks_le (K := K) (m := fun j => X.unit * e.rank * (X.share (X.leaves j) * (X.rim j).volume m d)) (i.mono sdiff_subset)
    (fun j => mul_nonneg (by positivity) (mul_nonneg (s j).1 (v _).le)) (by rwa [← Finset.mul_sum, X.sum_share (·.volume m d)])
  refine ⟨U', ⟨(a.trans x).trans x', y'⟩, k, oe.mono ((sdiff_subset.trans x).trans x'), π, fun i => (X.nonempty_jet p i 1 (X.measurable i) (X.leaves_subset i)
    (n.mono y) (a.trans x) x' j pe (b.proj i) (oe.mono (sdiff_subset_sdiff_left x)) (b.on i) (by rw [h]; ring) (l.trans_le' ?_)).some, ⟨b.1, (b.on · |>.mono y)⟩, h⟩
  have := v (X.rim i)
  grw [(s i).2, mul_right_comm, Finset.single_le_sum (a := X.rim i) (fun c _ => (v c).le) (X.node i).1.2]

namespace Rack
variable (J : Rack X d T e)

def read : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] Bop K := ∑ j, (J.jets j).read

abbrev mono (l : T ⊆ U) : Rack X d U e :=
  { J with subset := ⟨J.subset.1, J.subset.2.trans l⟩, spare := J.spare.mono (sdiff_subset_sdiff_left l), blocks := ⟨J.blocks.1, (J.blocks.on · |>.mono l)⟩ }

def wide : X.Jets d T e J.block := fun j =>
  { J.jets j with
    on_read := fun l => (J.jets j).on_read (J.subset.2.trans l)
    read_left := fun φ o => (J.jets j).read_left φ (o.mono (compl_subset_compl.2 J.subset.2))
    read_copy := fun h φ f => (J.jets j).read_copy h φ (f · <| J.subset.2 ·) }

theorem read_apply (φ) : J.read φ = ∑ j, (J.jets j).read φ := by simp [read]

theorem block_read (j φ) : J.block j * J.read φ = (J.jets j).read φ := by simpa [Jet.mul_read, read_apply] using J.blocks.mul_sum j (J.jets · |>.read φ)

theorem sum_read (φ) : (∑ j, J.block j) * J.read φ = J.read φ := by simp only [Finset.sum_mul, block_read, ← read_apply]
theorem on_read (o : φ.On U) (l : T ⊆ U) : (J.read φ).On U := J.read_apply φ ▸ .sum fun j _ => (J.wide j).on_read l o

theorem rank_sum : (∑ j, J.block j).rank = X.unit * e.rank * ∑ c ∈ V, c.volume m d := by
  simp only [J.blocks.rank_sum, J.rank, ← Finset.mul_sum, X.sum_share (·.volume m d)]

theorem deep (j) (h : Cells.Low φ (X.leaves j) (X.piece j) t) : Deep t ((J.jets j).read φ) := deep_iff_nnnorm_le_power.2 ((J.jets j).le (h.of_le .rfl (fun _ => And.left) le_rfl))

theorem deep_read {ψ : Pt (m + 1) → ℝ} (h : φ.IsBoundedByPow univ Y fun z => Leaf.pw (ψ z)) (l : ∀ j, ∀ z ∈ X.piece j, z ∈ Y ∧ t ≤ ψ z) : Deep t (J.read φ) :=
  J.read_apply φ ▸ .sum fun j _ => J.deep j ((h.onto (l j · · |>.1)).weaken fun z i => Leaf.negPower_le_negPower.2 (l j z i).2)

abbrev reading (h : ∀ j, X.piece j ⊆ Y) (φ : L.Fun) : SteinbergForms.Filling.Stage.BlockJetReading K (G × Y) :=
  ⟨X.J, fun j => ((X.point j).1, ⟨_, h j (X.point_mem j).2⟩), J.block, J.read φ⟩

theorem block_mix {z : X.J → Bop K} (o : ∀ j, (z j).On Tᶜ) (j φ u) : J.block j * (mix J.block z * J.read φ * u) = z j * ((J.jets j).read φ * u) := by
  rw [← mul_assoc, ← mul_assoc, mix, J.blocks.mul_sum, ((J.blocks.on j).commute (o j) disjoint_compl_right).eq, mul_assoc (z j), block_read, mul_assoc]

end Rack

theorem volume_smul (c : Rim) (s : ℝ) : c.volume m (s • d) = s ^ (2 * m + 1) * c.volume m d := by simp [Rim.volume]; ring

theorem eventually_frame (two : 2 ≤ m) [Fence W] {μ η : ℝ} {D} {d' : Leaf.Side → ℝ} {β : Rim →₀ ℝ} (q : 0 < μ) (hV : ∀ c ∈ V, A.Holds μ c) (hD : D ∈ poles W)
    (nef : ∀ c, β c < 0 → A.Misses c) (p : ∀ k, d' k ∈ Ioo 0 (d k)) (le : ∀ k ∈ sides V, d' k < Sum.elim (Divisor.deg D) β k) (o : 0 < η) (a : ℝ) :
    ∀ᶠ X in lists L V, ∀ {T e} (J : Rack X d T e) Y θ, ∀ δ > 0, T.Countable → A.Inner μ W Y →
      (∀ j, (X.point j).2 ∈ Y ∧ low (X.point j).2 D + baseWeightValuation (X.point j).2.base β + a ≤ 0) → ∃ φ : L.Fun, φ.On T ∧ L.left e φ = φ ∧ φ.IsSection Y θ ∧
        (φ.IsBoundedByPow univ Y fun z => Leaf.pw (low z D + baseWeightValuation z.base β + a - η)) ∧ X.unit * e.rank * ∑ c ∈ V, c.volume m d' ≤ (J.read φ).count 0 + δ := by
  filter_upwards [lists_le (eventually_onto two q hV (hasPoles hD) nef p le o)] with X H T e J Y θ δ pδ c y low
  rw [← X.sum_share (·.volume m d')]
  obtain z | ⟨⟨j⟩⟩ := isEmpty_or_nonempty X.J
  · exact ⟨0, .zero, by simp, .zero, .zero, by simpa using add_nonneg (Bop.count_nonneg ..) pδ.le⟩
  obtain ⟨π, hπ, H⟩ := H J.jets J.blocks.toOrth
  obtain ⟨ε, pε, small⟩ := exists_pos_mul_lt pδ (Fintype.card X.J : ℝ)
  obtain ⟨φ, cut, sec, bd, near⟩ := H Y y (θ - a) ε pε
  obtain ⟨U, cU, oU⟩ := φ.exists_on
  obtain ⟨g, fix, into⟩ := Cells.exists_perm_into cU J.subset.2 c J.spare
  have f (x) (k : x ∈ L.sites) := fix x (J.subset.1 k)
  refine ⟨(L.copy g f).map (op (Bop.power K a).1 • φ), (((L.copy g f).on_iff).2 (oU.smul (Bop.on_power ..))).mono (into.trans subset_union_left),
    by rw [← J.on_cut.fixed fix, ← (L.copy g f).left _ (J.jets j).scale.2, map_smul, cut],
    (isSection_copy f).2 (sec.smul (deep_iff_nnnorm_le_power.1 (Deep.power a).mono)), (le_copy f).2 ((bd.smul _).weaken fun z i => ?_), ?_⟩
  · grw [deep_iff_nnnorm_le_power.1 (Deep.power a), bound_eq_pw ⟨μ, q, y⟩ i hD]; simp [← Leaf.pw_add]; linarith
  have orth : Bop.Orth π := ⟨fun j => (hπ j).1, fun i j n => by beta_reduce; rw [← (hπ i).2.2.1, ← (hπ j).2.1, mul_assoc, ← mul_assoc (J.block i), J.blocks.mul n]; simp⟩
  have k : ∑ j, (π j).rank ≤ (J.read (op (Bop.power K a).1 • φ)).count 0 + Fintype.card X.J * ε := by
    let h (j) := Stokes.low (X.point j).2 D + baseWeightValuation (X.point j).2.base β
    have d : Deep 0 (∑ j, (Bop.power K (h j))⁻¹.1 * (Bop.power K a)⁻¹.1 * π j) :=
      .sum fun j _ => ((Deep.power_inv _).mul (.power_inv _) le_rfl).mul (hπ j).1.deep (by linarith [(low j).2])
    rw [← (show Blocks univ π from ⟨orth, fun _ => by sites⟩).rank_sum, ← orth.proj_sum.count le_rfl]
    refine (Bop.count_le_add ..).trans (add_le_add (d.count_mul_left _) ?_)
    grw [Bop.count_le_rank, Bop.rank_sub_comm, Finset.sum_mul, ← Finset.sum_sub_distrib, Bop.rank_sum_le]
    refine (Finset.sum_le_card_nsmul _ _ ε fun j _ => le_trans (le_of_eq ?_) ((Bop.rank_mul_le_right (Bop.power K (h j))⁻¹.1 _).trans
      (near j (h j) (bound_eq_pw ⟨μ, q, y⟩ (low j).1 hD β)))).trans (by simp)
    have x (φ) : π j * J.read φ = π j * (J.jets j).read φ := by rw [← J.block_read, ← mul_assoc, (hπ j).2.2.1]
    rw [mul_assoc, x, map_smul, op_smul_eq_mul, ← mul_assoc (π j), ← (commute_power a _).eq]
    simp [mul_sub, mul_assoc]
  have r (j) : (π j).rank = X.unit * e.rank * (X.share (X.leaves j) * (X.rim j).volume m d') :=
    mul_right_cancel₀ (volume_pos (m := m) (fun k => (p k).1.trans (p k).2) (X.rim j)).ne' ((hπ j).2.2.2.trans (by rw [J.rank]; ring))
  simp only [r, ← Finset.mul_sum] at k
  rw [show ∀ φ, J.read ((L.copy g f).map φ) = g • J.read φ from fun φ => by simp [J.read_apply, fun j => (J.jets j).read_copy f φ fix, Finset.smul_sum], Bop.count_perm]
  linarith

end SteinbergForms.Filling.Stokes.Make
