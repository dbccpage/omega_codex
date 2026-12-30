import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.FrameAbsorption02
import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.TwoEdgeParameters

noncomputable section
namespace SteinbergForms.Crossing.Diagonal
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Filling
open Filling.Divisor (deg std hodge volume poles)
open Sections (Mapping Acting)

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] [HasRationals K] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {G : DimGroup} {S : Bool → Set Site} {q : Bool → ℕ}
  [∀ c, NeZero (q c)] {Z : Bool → Y.Pt → Bool} (A : ∀ c, Acting (S c) (q c) Y (Z c)) (μ : Mapping G Y)

variable (q) in
def crossing : ℝ := (-1) ^ (n - 1) * (n - 1).factorial ^ 2 * (Y.unit * μ.framed.degree) * ∑ j ∈ Finset.range n, (q true : ℝ) ^ j * q false ^ (n - 1 - j)

set_option maxHeartbeats 1000000 in
theorem eventually_crossing (three : 2 < n) (pure : Pure μ) (all : μ.V.frames ⊆ μ.var.frames) {θ} (deep : 0 < θ) (labels : ∀ i, HasLabel Y μ.V μ.φ.pt {y | Z false y = i} θ)
    (sides : ∀ c, Labelled Y (Z c) θ) {π : Equiv.Perm Site} {W U : Set Site} (count : (W ∪ U).Countable) (le : Y.sites ⊆ W) (sub : ∀ c, W ⊆ S c) (fix : ∀ s ∉ W, π s = s) (away : Disjoint Y.sites (π '' Y.sites))
    (apart : Disjoint (S true)ᶜ (S false)ᶜ) : ∀ᶠ V in atTop, ∀ {D : Bool → Filling.Divisor n} {M g u} (v), (∀ c, D c ∈ Cover.Points.toric n ∧ μ.Wide (D c)) → M ∈ μ.var.frames → 1 ≤ M.width →
    M.sites ⊆ (U ∩ ⋂ c, S c) \ W → Turns μ (Z false) g u → ∀ ε > 0, ∃ B : ScaledJetEmbedding A,
    (∀ c, (B.E c).π = cond c 1 π ∧ (B.E c).home ⊆ W ∧ Disjoint (B.E c).spare (W ∪ U) ∧ B.Bears μ c V (D c) v) ∧ ∀ᶠ ψ : Cell G in G.thin, ∀ᶠ α : Cell G in G.thin,
    letI r := B.k ^ (2 * (n - 1)) * (rk (B.E true).Q * rk (B.E false).Q) * (M.unit * α.area * ψ.area)
    B.Holds V (B.whole true (D true) (D false) M.space) (B.null μ true (D true) (D false) M.space ⊥ M (M.translate g) α ψ)
      (r * (crossing q μ * Y.gauss.mean.prob {y | Z true y ∧ Z false (μ.T.move u y)})) (r * ε) := by
  filter_upwards [eventually_edge A pure all, eventually_last A μ] with V ⟨c, c₀, edge⟩ ⟨b, b₁, last⟩ D M g u v wide mem one inside turn ε pos
  let N : Deg := fun _ => V + n + 2
  let L := N + (N + N + (1 + 1))
  have nn (a) : 0 ≤ hodge n a := Divisor.std_nonneg fun _ => Nat.cast_nonneg _
  have amp (c) : (D c).Ample := (wide c).2.ample
  have unit := mul_pos Y.unit_pos μ.framed.degree_pos
  obtain ⟨C, C₀, eq⟩ : ∃ C > 0, C = volume (hodge n L) + 1 := ⟨_, add_pos_of_nonneg_of_pos (Divisor.volume_nonneg _) one_pos, rfl⟩
  obtain ⟨e, e₀, e₁, fine⟩ := ((eventually_le_nhds one_pos).and
    ((Continuous.tendsto' (f := (b * (c + 3) * (Y.unit * μ.framed.degree) * C * ·)) (by fun_prop) 0 0 (mul_zero _)).eventually_le_const pos)).exists_gt
  obtain ⟨ϑ, φ, σ, η, depth, σe, small⟩ := exists_small_parameters e₀ e₁ deep (fun c => (A c).gauge.pos) (Finset.Iic N).card
  obtain ⟨-, -, σ₀, η₀, -⟩ := (small 1 one_pos).pos
  obtain ⟨w, marks⟩ := exists_marks turn deep η₀ labels sides
  obtain ⟨v', top⟩ := Finite.exists_le (μ.framed.width (deg (D false)))
  obtain ⟨h, bears, cuts, h₀, h₁⟩ := ((eventually_thick μ three v).and ((eventually_thick μ three v').and ((eventually_ge_atTop 0).and
    (eventually_ge_atTop (deg (D false)))))).exists
  have gain : 0 ≤ poles n (μ.Φ M.width) := by rw [poles, LinearMap.sum_apply]; exact Finset.sum_nonneg fun i _ => by simpa using μ.nonneg (M.width_pos · |>.le) i
  have toric : poles n (μ.Φ M.width) ∈ Cover.Points.toric n := by rw [poles, LinearMap.sum_apply]; exact sum_mem fun i _ => Finsupp.single_mem_supported _ _ ⟨i, _, rfl⟩
  let D₁ (c) := D c + poles n (μ.Φ M.width)
  have more (c) : D c ≤ D₁ c := le_add_of_nonneg_right gain
  have large (X) := eventually_large (n := n) X L (mul_pos σ₀ C₀)
  obtain ⟨k, k₀, wk, size, vol, vol₁⟩ := ((eventually_ne_atTop 0).and ((eventually_ge_atTop w).and ((eventually_large (D₁ true + std n h) L one_pos).and ((large (D₁ true + D false)).and
    (large (D₁ true + D false + (hodge n (w • 1) + hodge n (w • 1)))))))).exists
  have : NeZero k := ⟨k₀⟩
  have p : 0 < (k : ℝ) ^ (2 * (n - 1)) * C := by positivity
  simp only [mul_left_comm _ σ] at vol vol₁
  let X (c) := D₁ c + hodge n (k • L)
  have ample (c) {h} (p : 0 ≤ h) : (X c + std n h).Ample := fun i => (amp c i).trans_le (Divisor.deg_le (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (more c) (nn _)) (Divisor.std_nonneg p)) i)
  have nonneg (c) : 0 ≤ deg (X c) := by simpa using (ample c le_rfl).nonneg
  obtain ⟨J, rows⟩ := Finite.exists_le (k • (N + N))
  obtain ⟨ζ, ζ₀, slide⟩ := exists_pos_mul_lt (mul_pos σ₀ p) ((3 * Fintype.card (Fin 2 → Fin n → Fin (J + 1)) + 3) * volume (X true + std n h))
  obtain ⟨F, F₀, ore⟩ := exists_wide (hodge n (k • (N + N)) + std n 1) (half_pos ζ₀)
  obtain ⟨h', bears', h₃, h₄⟩ := ((eventually_thick μ three v).and ((eventually_ge_atTop 0).and (eventually_ge_atTop (deg (X true + std n h + F) - deg (X false))))).exists
  have used := count.union (Set.countable_iUnion (A · |>.countable))
  obtain ⟨E, still, home, off⟩ := exists_end (π := 1) (ample true h₀) le (by simp) used (le_sup_of_le_left le_sup_left)
  obtain ⟨E', moved, hyp461, off'⟩ := exists_end (ample false h₃) le fix (used.union (E.countable.mono le_sup_right)) (le_sup_of_le_left (le_sup_of_le_left le_sup_left))
  have avoid (c) {T} (d : Disjoint (W ∪ U ∪ ⋃ c, (S c)ᶜ) T) : W ∪ T ⊆ S c :=
    Set.union_subset (sub c) (Set.disjoint_compl_left_iff_subset.1 (Set.disjoint_iUnion_left.1 (d.mono_left le_sup_right) c))
  have room (c) : E.room E' ⊆ S c := Set.union_subset (home ▸ avoid c off) (hyp461 ▸ avoid c (off'.mono_left le_sup_left))
  have faces : E.Faces E' := ⟨still, (Disjoint.union_right (by simpa [End.own, still, moved]) (off'.mono_left fun _ m => .inl (.inl (.inl (home ▸ E.auxiliary_le m))))).union_left
    ((off.mono_left fun _ m => .inl (.inl (hyp461 ▸ E'.auxiliary_le m))).symm.union_right (off'.mono_left le_sup_right))⟩
  let B : ScaledJetEmbedding A := ⟨k, Bool.rec _ _, Bool.rec E' E, Bool.rec (le_sup_right.trans (room _)) (le_sup_left.trans (room _)),
    (faces.2.union_right (disjoint_compl_right.mono_left (E.sites_le.trans (le_sup_left.trans (room _))))).union_left
      ((disjoint_compl_left.mono_right (E'.sites_le.trans (le_sup_right.trans (room _)))).union_right apart)⟩
  have under (c) : B.div c (D₁ c) (fun _ => V + n) ≤ X c := add_le_add le_rfl (std_mono fun _ => Nat.cast_le.2 (Nat.mul_le_mul_left k (by simp [L, N]; omega)))
  have below (c) : B.div c (D c) (fun _ => V + n) ≤ X c := (add_le_add (more c) le_rfl).trans (under c)
  have thick (c) {h} (p : 0 ≤ h) (t : Thick μ (X c) (X c + std n h) v) : deg _ ≤ deg (X c + std n h) ∧ Thick μ (B.div c (D c) fun _ => V + n) (X c + std n h) v :=
    ⟨Divisor.deg_le (le_add_of_le_of_nonneg (below c) (Divisor.std_nonneg p)), fun T m w d ψ s _ l => t T m w d ψ s _ (l.trans (below c))⟩
  refine ⟨B, Bool.rec ⟨moved, hyp461.le, (off'.mono_left (le_sup_of_le_left le_sup_left)).symm, thick _ h₃ (bears' _ (nonneg _))⟩
    ⟨still, home.le, (off.mono_left le_sup_left).symm, thick _ h₀ (bears _ (nonneg _))⟩, ?_⟩
  have apart : Disjoint B.sites M.sites := Set.disjoint_iUnion_left.2 fun c => Set.disjoint_right.2 fun s m => by
    obtain ⟨⟨a, b⟩, d⟩ := inside m
    refine not_or.2 ⟨?_, (· (Set.mem_iInter.1 b c))⟩
    cases c; exacts [not_or.2 ⟨(d <| hyp461.le ·), Set.disjoint_left.1 off' (.inl (.inl (.inr a)))⟩, not_or.2 ⟨(d <| home.le ·), Set.disjoint_left.1 off (.inl (.inr a))⟩]
  have two : N + N ≤ L := le_add_left le_self_add
  filter_upwards [Cell.tendsto_star_thin.eventually ((edge B (D := D₁ true) (D' := D false) faces room turn rows ⟨⟨mul_pos σ₀ p, ζ₀, F₀⟩, ⟨height_toric (add_mem (wide _).1 toric), height_toric (wide _).1⟩,
      fun i => ⟨((wide _).2.le i).trans (Divisor.deg_le (more _) i), (wide _).2.le i⟩, show _ ≤ deg (X true + std n h) by rw [add_right_comm, map_add, map_add _ (X true), Divisor.deg_std]; exact add_le_add le_rfl h₁,
      show _ ≤ deg (X false + std n h') by rw [map_add _ (X false), Divisor.deg_std]; exact sub_le_iff_le_add'.1 h₄,
      fun T m w d ψ s _ l => cuts _ (nonneg true) T m w d ψ s _ (le_add_of_le_of_nonneg l (nn _)), fun i => ⟨one_lt_width (wide _).2 i, top i⟩,
      fun c l => vol c (l.trans ((add_assoc ..).trans_le (add_le_add le_rfl le_self_add))), ore, by rw [mul_comm ζ, ← mul_assoc]; exact slide.le⟩
    (marks _ B.countable).some le_rfl wk (small _ p) depth ((size L le_rfl).trans_eq' (congrArg _ (add_right_comm ..)) |>.trans_eq (by rw [eq, volume_hodge k, ← mul_add]))
    fun c l => (vol₁ c (l.trans two)).trans_eq' (congrArg _ (add_right_comm ..))).and
    (last B (D := D true) (D' := D false) faces (wide _).2.le (amp _) (Divisor.deg_le (le_add_of_le_of_nonneg (under true) (Divisor.std_nonneg h₀)))
      (thick _ h₃ (bears' _ (nonneg _))).1 mem apart (mul_pos p e₀) (fun d m => (vol _ (two.trans' fun i =>
        add_le_add (le_add_right (Lifting.Nets.mem_window.1 m _)) (le_add_right (Lifting.Nets.mem_window.1 m _)))).trans
        (add_le_add le_rfl ((mul_comm ..).trans_le (mul_le_mul_of_nonneg_left σe p.le)))) c₀.le g))] with ψ ⟨⟨holds, ranks⟩, last⟩
  filter_upwards [last _ holds ranks] with α h
  rw [Cell.star_star, beta_volume, End.mass, Cell.area_star, End.unit] at h
  refine h.mono ?_ fun _ _ => ⟨rfl, rfl⟩
  rw [sub_eq_zero_of_eq (by rw [crossing]; ring), abs_zero, add_zero]
  have : 0 ≤ (k : ℝ) ^ (2 * (n - 1)) * (rk (B.E true).Q * rk (B.E false).Q) * (M.unit * α.area * ψ.area) :=
    mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (rk_nonneg _) (rk_nonneg _))) (mul_nonneg (mul_nonneg M.unit_pos.le α.area_nonneg) ψ.area_nonneg)
  exact (mul_le_mul_of_nonneg_left fine this).trans_eq' (by ring)

end SteinbergForms.Crossing.Diagonal
