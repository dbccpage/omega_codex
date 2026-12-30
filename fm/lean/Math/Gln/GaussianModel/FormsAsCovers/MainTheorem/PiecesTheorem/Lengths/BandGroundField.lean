import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lengths.GradedLayers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Product.DiffuseExistence
noncomputable section
namespace FormsAsCovers.Summit.Prime.Banded
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Bound.Base Residues Lin.Sub MeasureTheory Filter Topology Finset
open GaussianFoundations.TestsBoundedBy (even odd spare)
open GaussianFoundations.Galois (SubField)
open Grand.Volume (Exact)
open scoped NNReal
variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [Products Ω] [Tensor L] [Complete L] [Products L] {k : SubField Ω} [Exact k] [W : Wild k] {Z G : Type} [MetricSpace Z] [CompactSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [Group G] [TopologicalSpace G] [MulAction G Z] [ContinuousSMul G Z] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (B : Banded k Z G)
  {rows shared : Set Site} (count : (rows ∪ shared).Countable) (apart : Disjoint rows shared) {I : Type} {𝒰 : Ultrafilter I} {r : ℝ}

open Classical in
abbrev ground : Ground where
  E := Op Ω
  G := G
  act := B.act
  act_one := B.act_one
  act_mul := B.act_mul
  continuous := B.continuous_act
  consts := (Grand.Variety.emb W.C (Op Ω)).toRingHom.range
  ring := B.ring
  le _ m := const_mem le_top (W.of_mem m)
  matrix := ⟨_, _, Grand.Variety.emb W.C (Op Ω), fun x => ⟨x, rfl⟩⟩
  smul_mem g x m := (g • (⟨x, m⟩ : B.ring)).2
  act_mem g x m := B.act_mem g ⟨x, m⟩
  act_const g _ m := B.act_const g (W.of_mem m)
  depth m x := if h : x ∈ B.ring then B.depth m ⟨x, h⟩ else 0
  depth_mem m x := by split; exacts [⟨norm_nonneg _, (B.box m).norm_le _⟩, by simp]
  depth_act m g x h := by rw [dite_eq_left h, dite_eq_left (B.act_mem g ⟨x, h⟩)]; exact depth_conj m g ⟨x, h⟩
  countable := count
  disjoint := apart
  rows := rows
  shared := shared

local notation "𝔅" => B.ground count apart

theorem splits : Ground.Splits 𝔅 := fun (x : Op Ω) ε p => by
  obtain ⟨⟨e, a, i, u, -⟩, f, b, j, v, -⟩ := And.intro (B.exists_proj x.ker) (B.exists_proj x.range)
  have y : x * e = 0 := Op.ext fun w => Op.mem_ker.1 (u.le (x := fun _ => e w) (by simp))
  have z : f * x = x := Op.ext fun w => (Op.mem_range_idem j).1 (v.ge (x := fun _ => x w) (by simp))
  exact ⟨⟨e, a, by simp [y, p.le], by simp [rank_one_sub i, ← Op.rk_range (x := e), u, p.le]⟩, 1 - f, sub_mem (one_mem _) b, by simp [sub_mul, z, p.le],
    by simp [← Op.rk_range (x := f), v, p.le]⟩

theorem ground_depth (m) (x : B.ring) : Ground.depth 𝔅 m x = B.depth m x := dite_eq_left x.2

def standard (m : ℕ) : B.Rep Ω := ⟨(B.box m).ρ, fun g _ => (B.box m).smul g rfl⟩

theorem _root_.FormsAsCovers.Summit.Prime.Ground.Cell.exists_termwise [Countable I] {B : Ground} (c : B.Cell 𝒰) : ∃ c' : B.Cell 𝒰, c'.IsPower ∧ c'.slow = c.slow := by
  have := c.exists_power 𝒰 fun j _ => j
  rw [show (𝒰.bind fun j => 𝒰.map fun _ => j) = 𝒰 from Ultrafilter.ext fun s =>
    (eventually_congr (.of_forall fun j => eventually_const (f := 𝒰.toFilter) (p := j ∈ s)) : (∀ᶠ j in 𝒰.toFilter, _) ↔ _)] at this
  exact this.imp fun c' h => ⟨⟨I, ‹_›, 𝒰, id, c, 𝒰.map_id, h⟩, funext₂ fun m x => let ⟨f, e⟩ := h m
    (congrArg norm (e _)).trans ((f.rank_map _).trans (tendsto_nhds_unique (UltraPower.tendsto_rank 𝒰 _) (tendsto_const_nhds (x := c.slow m x))))⟩

variable (𝒰) in
theorem exists_cell [Countable I] {V : ℕ → Values} (M : ∀ m, B.Rep (V m).L) (h : ∀ m, B.Below r m (‖(M m).ρ ·‖))
    (const : ∀ m (x : B.ring), x.1 ∈ Ground.consts 𝔅 → Lies (.range even) ((M m).ρ x)) (cov : ∃ n, ∀ m, Ground.IsCovered 𝔅 𝒰 n m
      ((UltraPower.mk 𝒰).comp (RingHom.pi fun i => (M m).ρ.comp (Ground.term 𝔅 i)))) :
    ∃ c : Ground.Cell 𝔅 𝒰, c.IsPower ∧ ∀ m, c.slow m = (‖(M m).ρ ·‖) := by
  suffices ∃ c : Ground.Cell 𝔅 𝒰, ∀ m, c.slow m = (‖(M m).ρ ·‖) from 
    let ⟨c, h⟩ := this; let ⟨c', p, e⟩ := c.exists_termwise; ⟨c', p, fun m => (congrFun e m).trans (h m)⟩
  let π (i) : Ground.seqs 𝔅 I →+* B.ring := (Pi.evalRingHom _ i).restrict _ _ fun _ h => (Ground.mem_seqs _).1 h i
  let ρ m := (toOp _).toRingHom.comp ((UltraPower.mk 𝒰).comp (RingHom.pi fun i => (M m).ρ.comp (π i)))
  have e m a : ρ m a = toOp _ (UltraPower.mk 𝒰 fun i => (M m).ρ (π i a)) := rfl
  have t m a : Tendsto (fun i => ‖(M m).ρ (π i a)‖) 𝒰 (𝓝 ‖ρ m a‖) := by simpa [e] using UltraPower.tendsto_rank ..
  have slow (m) (x : B.ring) := tendsto_nhds_unique (t m ⟨fun _ => x, (Ground.mem_seqs _).2 fun _ => x.2⟩) (tendsto_const_nhds (x := ‖(M m).ρ x‖))
  refine ⟨⟨fun m => ⟨lin (UltraPower (Op (V m).L) 𝒰)⟩, ρ, fun m g a b h => ?_, fun m a h => ?_, ⟨r, fun m a => ?_⟩, cov.imp fun _ h m => (h m).map (Ground.isCopy _)⟩,
    fun m => funext (slow m)⟩
  · rw [e, e, ← map_smul, UltraPower.smul_mk]; congr 2 with i : 1
    exact (congrArg _ (Subtype.ext (congrFun h i))).trans ((M m).smul g (π i a))
  · exact (toOp _).lies_iff.2 (UltraPower.lies_mk 𝒰 fun i => const m _ (h i))
  have lim := (Ground.tendsto_depth (B := 𝔅) (𝒰 := 𝒰) m a.1).congr fun i => B.ground_depth count apart m (π i a)
  exact ⟨le_of_tendsto_of_tendsto' (t m a) (lim.const_mul r) fun _ => (h ..).1, le_of_tendsto_of_tendsto' ((t m a).const_sub 1) ((lim.const_sub 1).const_mul r) fun _ => (h ..).2⟩

variable (𝒰) in
theorem exists_standard [Countable I] : ∃ c : Ground.Cell 𝔅 𝒰, c.IsPower ∧ ∀ m, c.slow m = B.depth m ∧ B.length (c.slow m) = B.μ :=
  have ⟨V, ρ, smul, rank, dif⟩ := Ground.exists_diffuse 𝔅 (Grand.Variety.emb W.C (Op Ω)) rfl (fun m => (B.standard m).ρ) (fun m g _ _ => (B.box m).smul g)
    (fun m x c e => ((B.box m).const (W.of_mem ⟨c, e.symm⟩)).trans (congrArg _ e)) fun m x => (B.ground_depth count apart m x).symm
  have same m : (‖ρ m ·‖) = B.depth m := funext fun x => (rank m x).trans (B.ground_depth count apart m x)
  (B.exists_cell count apart 𝒰 (V := fun _ => V) (r := 1) (fun m => ⟨ρ m, fun g _ => smul m g rfl⟩) (fun m => (congrArg (B.Below 1 m) (same m)).mpr (B.below_box m))
    (fun m x h => (dif m ()).const (a := ⟨fun _ => x, (Ground.mem_seqs _).2 fun _ => x.2⟩) fun _ => h)
    ⟨1, fun m => (Ground.IsDiffuse.power 𝒰 (dif m)).isCovered⟩).imp fun _ => .imp_right fun h m => have h := (h m).trans (same m)
    ⟨h, (congrArg B.length h).trans ((Below.isLength (M := B.standard m) (B.below_box m)).unique (B.below_box m) (isLength_box m))⟩

abbrev tame [Countable I] (ι : Op L →ₒ UltraPower (Op Ω) 𝒰) (const : ∀ c : I → Op Ω, (∀ i, k (c i).graph) → ∃ y, ι y = UltraPower.mk 𝒰 c)
    (deep : ∀ {a x}, a ∈ Ground.seqs 𝔅 I → ι x = UltraPower.mk 𝒰 a → Tendsto (Ground.rank 𝔅 𝒰 · a) (hyperfilter ℕ) (𝓝 ‖x‖)) : Ground.Tame 𝔅 𝒰 :=
  ⟨⟨L⟩, ι, deep, fun x ε p => by
    choose q c z m e using fun x => Bound.Base.exists_const (E := .range B.pt) (Exact.rich k) le_top (swaps k) (x := x) trivial
    obtain ⟨a, eq⟩ := UltraPower.mk_surjective 𝒰 (ι x)
    obtain ⟨y, h⟩ := const (q ∘ a) fun _ => c _
    have one : ι (y - x) * UltraPower.mk 𝒰 (z ∘ a) = 1 := by rw [map_sub, h, ← eq, ← map_sub, ← map_mul]; exact (congrArg _ (funext fun _ => e _)).trans (map_one _)
    obtain ⟨u, val⟩ : IsUnit (y - x) := isUnit_iff_rank.2 ((Laurent.rank_le_one _).antisymm (by grw [← ι.rank_map, ← rank_mul_le_left _ (UltraPower.mk 𝒰 (z ∘ a)), one, norm_one]))
    let S := ((Ground.seqs 𝔅 I).map (UltraPower.mk 𝒰)).comap ι.toRingHom
    have s : y ∈ S := ⟨_, (Ground.mem_seqs _).2 fun _ => const_mem le_top (c _), h.symm⟩
    have t : u⁻¹.1 ∈ S := ⟨z ∘ a, (Ground.mem_seqs _).2 fun _ => m _, (left_inv_eq_right_inv (by rw [← val]; exact (map_mul ι ..).symm.trans (by simp)) one).symm⟩
    refine ⟨y * u⁻¹ - 1, u⁻¹ * y - 1, u⁻¹.1, fun w m => ?_, by simp [isUnit_iff_rank.1 u⁻¹.isUnit, p.le], by simp [← sub_sub_cancel y x ▸ congrArg (y - ·) val, sub_mul, mul_sub, p.le]⟩
    obtain ⟨b, m, e⟩ : w ∈ S := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      obtain rfl | rfl | rfl := m; exacts [sub_mem (mul_mem s t) (one_mem _), sub_mem (mul_mem t s) (one_mem _), t]
    exact ⟨b, m, e.symm⟩⟩

variable {B count apart} (c : (B.ground count apart).Cell 𝒰)

def term (m : ℕ) : B.Rep (c.Λ m).L :=
  ⟨(c.ρ m).comp ((Pi.constRingHom I _).restrict _ _ fun _ h => (Ground.mem_seqs 𝔅).2 fun _ => h), fun g _ => c.smul m g rfl⟩

theorem exists_below : ∃ r, ∀ m, B.Below r m (‖(term c m).ρ ·‖) := c.below.imp fun _ h m x => by
  rw [← B.ground_depth count apart, tendsto_nhds_unique (tendsto_const_nhds (x := Ground.depth 𝔅 m x)) (Ground.tendsto_depth (B := 𝔅) (𝒰 := 𝒰) m fun _ => x)]
  exact h m ⟨fun _ => x, (Ground.mem_seqs _).2 fun _ => x.2⟩

end FormsAsCovers.Summit.Prime.Banded
