import Gln.GaussianModel.SteinbergForms.FilledFibre.Discs.Comparison.ConcentricSchwarz

noncomputable section
namespace SteinbergForms.Filling.Stokes.DiscJoinLifting
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField MeasureTheory MulOpposite Filter Topology Set
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep IsProj power)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt Roots Rim)
open SteinbergForms.Leaf.Potential (lg Slow)
open Stage (Back SectionFractionData Blocks Swap mix)
open Cells (apart CellParameters Shape)
open Limit (Common Outline Level)
open scoped Pointwise NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {A : Leaf.Annulus} {W : Walls m} {D : Divisor (m + 1)} {Y : Set (Pt (m + 1))}
  {T Z : Set Site} {e u : Bop K} {φ : L.Fun} {c : Rim} {z : Pt (m + 1)} {x r t δ ε μ : ℝ} {Q : ℕ}
  {b : Back L} {P : CellParameters G} {S : Shape}

variable (A W Y b P S) in
def Makes (κ δ ε w : ℝ) (c : Rim) (x : ℝ) : Prop := ∃ E : Cells.Discs S, Sits E c x ∧ E.order P ∈ Icc x ((1 + P.err) * x) ∧ ∀ (Q) {T Z R g} {e : Bop K}, Swap T Z g →
  L.sites ⊆ R → R ⊆ T → (R \ L.sites).Infinite → IsProj e → e.On (T \ R) → 0 < e.rank → ∃ M : SectionFractionData b P E T Z g e {z ∈ Y | ‖z.base - c.centre‖ ≤ Leaf.pw c.depth} 0 δ ε,
    M.rank = κ * E.order P ∧ CircleMassSection A W T e S.wide Q (.std _ fun _ => w) c x 0 M.narrow

variable (b) in
theorem eventually_makes [F : Fence W] (two : 2 ≤ m) (pμ : 0 < μ) (inner : A.Inner (μ / 2) W Y) {w : ℝ} (hδ : δ ∈ Ioc 0 1) (hε : ε ∈ Ioc 0 1) (pw : 0 < w) :
    ∀ᶠ r in 𝓝[>] 0, ∃ O ∈ 𝓝 (1 : G), ∀ P : CellParameters G, P.radius = r → P.leaves.supp ⊆ O → 100 * (m + 1) * P.err ≤ ε → 100 * P.loss ≤ δ * ε → ∀ᶠ S : Shape in Cells.thin,
      ∃ κ, ∀ᶠ i in 𝓝[>] 0, ∀ (c : Rim), Leaf.pw c.depth = (i : ℝ) → c.centre ∈ A.set μ → ∀ x ∈ Icc 0 1, P.depth ≤ P.err * (x * Real.logb ℓ (S.wide / i)) →
        Makes A W Y b P S κ δ ε w c x := by
  refine (Stage.eventually_fractionData_mass two b (ν := μ / 4) (by positivity) (by linarith) (F.subset <| coord_mem · 0) inner).mono fun r ⟨O, o, H⟩ => ⟨O, o, fun P a c d e => ?_⟩
  filter_upwards [H δ hδ ε hε w pw P a c d e, thin_wide (eventually_inside A μ), thin_wide eventually_mem_nhdsWithin] with S ⟨κ, _, _, H⟩ inside pS
  use κ; filter_upwards [H, Ioo_mem_nhdsGT pS]
  rintro _ ⟨_, pρ, H⟩ ⟨p, l⟩ c rfl cen x ⟨x₀, x₁⟩ big
  have pos := Real.logb_pos Leaf.ell_gt ((one_lt_div p).2 l)
  let E : Cells.Discs S := ⟨_, _, _, p, le_rfl, l.le, l, mul_nonneg x₀ pos.le⟩
  refine ⟨E, ⟨rfl, rfl, rfl⟩, ⟨(le_div_iff₀ pos).2 (le_add_of_nonneg_right P.depth_pos.le), (div_le_iff₀ pos).2 (by dsimp only [E]; linarith)⟩,
    fun Q T Z R g e sw r s t u v y => ?_⟩
  have i := interior_region (A := A) (W := W) Q
  obtain ⟨M, rank, -, -, sec, le⟩ := H E rfl {z ∈ Y | ‖z.base - c.centre‖ ≤ Leaf.pw c.depth} (sep_subset ..) _ (.tiny c.centre x rfl ⟨x₁, rfl, .inr big⟩ fun _ => And.right) 0
    (.inl pρ.le) {z ∈ region A W Q | ‖z.base - c.centre‖ ≤ S.wide}
    ⟨i.bounded.subset (sep_subset ..), 1 / (Q + 1), by positivity, fun z h => ⟨set_anti A (by linarith) (inside _ cen _ h.2), h.1.1.2⟩⟩ Q 0 T Z g sw R e r s t u v y
  refine ⟨M, rank rfl, M.cut_narrow, M.on_narrow, sec, le.weaken fun z h => le_of_eq ?_⟩
  have a (k) : z.wall k (Pi.single 0 1) = Leaf.pw (-lg (z.wall (Wall.coord k (0 : Fin (m + 1))).side (Wall.coord k 0).form)) :=
    (Limit.pw_neg_logb_of_pos (lt_of_lt_of_le (by positivity) (h.1.1.2 _ (F.subset (coord_mem k 0))))).symm
  have k : max 1 (‖z.base - c.centre‖₊ / Leaf.pw c.depth) = Leaf.pw (-rise c z) := by
    rw [← div_self (a := Leaf.pw c.depth) (by simp), max_div_div_right zero_le, max_comm, div_eq_iff (by simp), ← Leaf.pw_add, neg_add_eq_sub]
    exact size_eq c z
  simp only [E, Real.toNNReal_coe, a, k, ← Leaf.pw_add, Leaf.negPower_rpow]
  congr 1; simp [low, Divisor.std_apply]; ring

section
variable {α : Type} [Fintype α] {π q y : α → Bop K} (o : Blocks T π) (h : ∀ j, (y j).On Tᶜ) (k : ∀ j, π j * q j = q j)
include o k

theorem block_sum (j) : π j * ∑ i, q i = q j := by
  rw [Finset.mul_sum, Fintype.sum_eq_single j fun i n => by rw [← k, ← mul_assoc, o.mul n.symm, zero_mul], k]

include h

theorem mix_sum : mix π y * ∑ j, q j = ∑ j, y j * q j := (Finset.sum_mul ..).trans <| Finset.sum_congr rfl fun j _ => by
  rw [((o.on j).commute (h j) disjoint_compl_right).eq, mul_assoc, block_sum o k]

theorem block_mix (j) : π j * (mix π y * ∑ j, q j) = y j * q j :=
  mix_sum o h k ▸ block_sum o (fun j => by rw [((o.on j).commute (h j) disjoint_compl_right).left_comm, k]) j

end

theorem exists_solve {E : Cells.Discs S} {g} (M : SectionFractionData b P E T Z g e Y r δ ε) {α : Type} [Fintype α] {π p q : α → Bop K} (o : Blocks T π) (pt : α → G × Y)
    (hq : ∀ j, π j * q j = q j) (dq : ∀ j, Deep (-(2 * δ)) (q j)) (hp : ∀ j, π j * p j = p j) (op : ∀ j, (p j).On T) (oφ : φ.On T) (cut : L.left e φ = φ)
    (deep : ∀ j, Deep (-(2 * δ)) ((M.cell (pt j)).read φ)) (pε : 0 ≤ ε) (rank : (∑ j, π j).rank ≤ 2 * t) (fills : (∑ j, π j).rank - (∑ j, p j).count δ ≤ ε * t) :
    ∃ y f : Bop K, Deep (-(6 * δ)) y ∧ IsProj f ∧ f.rank ≤ 3 * ε * (M.fractionConstruction.unit.rank * t) ∧
      ∀ j, g • (M.cell (pt j)).read φ * (q j * (1 - f)) = g • (M.cell (pt j)).read M.narrow * (p j * (M.fractionConstruction.plain.gen * y)) := by
  have off {φ : L.Fun} (o : φ.On T) (j) := M.fractionConstruction.off_copy (M.fractionConstruction.off (M.on_read o .rfl (pt j)))
  have dj := M.fractionConstruction.disjoint.mono_right M.fractionConstruction.subset
  obtain ⟨y, f, dy, pf, rf, eq⟩ := (M.fractionConstruction.plain.comap pt).exists_relation o dj (M.fractionConstruction.right.mono M.fractionConstruction.subset)
    ⟨(Bop.On.sum fun j _ => op j).mono dj.subset_compl_right, by simp only [Finset.sum_mul, block_sum o hp], fills⟩ (off oφ)
    (fun j => by rw [← smul_mul', M.jets_read cut]) (∑ j, q j)
  refine ⟨_, f, (dy.mul ((o.deep fun j => (deep j).perm g).mul (.sum (F := .univ) fun j _ => dq j) le_rfl) le_rfl).mul (Deep.one.sub pf.deep), pf, ?_, fun j => ?_⟩
  · have := M.fractionConstruction.unit.rank_nonneg; grw [rf, rank]; linarith
  · rw [← mul_assoc, ← block_mix o (off oφ) hq, mul_assoc (π j), eq, ← mul_assoc (π j), block_mix o (off M.on_narrow) hp, mul_assoc _ (p j)]; rfl

theorem CircleMassSection.low {V} (h : CircleMassSection A W T e r Q D c x δ φ) (l : Leaf.pw c.depth ≤ r) {U}
    (k : ∀ z ∈ V, (z ∈ region A W Q ∧ -δ ≤ low z D) ∧ ‖z.base - c.centre‖ ≤ Leaf.pw c.depth) : Cells.Low φ U V (-(2 * δ)) :=
  (h.le.onto fun z i => ⟨(k z i).1.1, (k z i).2.trans l⟩).weaken fun z i => Leaf.negPower_anti (by rw [rise_eq (k z i).2]; linarith [(k z i).1.2])

theorem eventually_circleMassSection [Fence W] (C : Common L) (O : Outline) (d : D ∈ poles W) (ball : Metric.closedBall O.area.centre r ⊆ O.area.set 1) (Q) :
    ∀ᶠ q in atTop, ∀ N : Level C O, N.quality = q → CircleMassSection A W (C.room 3) N.cut r Q D (O.frameCircle N.depth) 1 O.slack (N.frame D) := by
  have i := interior_region (A := A) (W := W) Q
  filter_upwards [O.eventually_zone (W := D.support) (Y := {z ∈ region A W Q | ‖z.base - O.area.centre‖ ≤ r}) ⟨i.bounded.subset (sep_subset ..), 1 / (Q + 1), by positivity,
    fun z h => ⟨ball (mem_closedBall_iff_norm.2 h.2), fun l k => h.1.1.2 l (fence_subset d k)⟩⟩, eventually_ge_atTop Q]
  rintro _ s l N rfl
  refine ⟨(N.sec ..).cut, (N.sec ..).on_fn, (N.sec ..).isSection.mono s (mod_cast l), ((N.sec ..).le.onto s).weaken fun z h => Leaf.negPower_anti ?_⟩
  rw [weight_gauss O (i.log_ne h.1), show O.rise N.depth z = rise (O.frameCircle N.depth) z from rfl]; linarith

theorem exists_ratio {a b x κ : ℝ} (ha : a ∈ Icc 1 ((1 + ε) * 1)) (hb : b ∈ Icc x ((1 + ε) * x)) (px : 0 ≤ x) (pκ : 0 < κ * a) (pr : 0 ≤ r) (pt : 0 ≤ t) (l : ε ≤ δ) :
    |r * (κ * b) * t - x * r * (t * (κ * a))| ≤ δ * (x * r * (t * (κ * a))) := by
  obtain ⟨⟨a₁, a₂⟩, b₁, b₂⟩ := And.intro ha hb
  have := pos_of_mul_pos_left pκ (by linarith); have e : 0 ≤ ε := by linarith
  have k : |b - x * a| ≤ δ * (x * a) := by grw [← l]; exact abs_le.2 ⟨by nlinarith [mul_nonneg e px], by nlinarith [mul_nonneg e px]⟩
  have := mul_le_mul_of_nonneg_left k (abs_nonneg (r * κ * t))
  rw [← abs_mul, abs_of_nonneg (a := r * κ * t) (by positivity)] at this
  convert this using 1 <;> ring_nf

end SteinbergForms.Filling.Stokes.DiscJoinLifting
