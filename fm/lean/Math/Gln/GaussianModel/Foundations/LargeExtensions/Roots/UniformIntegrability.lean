import Gln.GaussianModel.Foundations.LargeExtensions.Roots.ConstantSummands
import Gln.GaussianModel.Foundations.Limit.TameProducts

noncomputable section
namespace GaussianFoundations.Roots
open Lin.Sub Topology Limit
open Filter hiding map comap
variable {L : Lin} [Ranked L] [Degrees L] {ι I : Type} [Finite ι] {A A' B B' X X' Y Z : L.Sub ι} {D : ι → L.Div} {a m s : ℝ}
  {c : I → Cut L} {l : Filter I}

theorem eventually_ht_lt {X : I → L.Sub ι} (t : Tendsto X l (𝓝 A)) (b : ∀ i, Bdl (X i)) (p : 0 < m) : ∀ᶠ i in l, ht A - m < ht (X i) := by
  by_contra h
  linarith [(bdl_and_height_le_of_tendsto t tendsto_const_nhds ((not_eventually.1 h).mono fun i k => ⟨b i, not_lt.1 k⟩)).2]

structure Cut.HasProportionalRankAndDegree (c : Cut L) (D : ι → L.Div) (X : L.Sub ι) : Prop extends c.Even X where
  deg_eq : deg D (c.part X) = rk c.E * deg D X

structure Uniform (c : I → Cut L) (D : ι → L.Div) (A : L.Sub ι) : Prop where
  bdl : Bdl A
  fair (i) : (c i).HasProportionalRankAndDegree D A
  stable : ∀ m > 0, ∀ᶠ a in atTop, ∀ i, Stable (2 * a) (rk (c i).E * m) ((c i).part A)

def Near (c : I → Cut L) (l : Filter I) (A B : L.Sub ι) : Prop := ∀ ε > 0, ∀ᶠ i in l, dist ((c i).part A) ((c i).part B) ≤ rk (c i).E * ε

theorem Near.symm (h : Near c l A B) : Near c l B A := by simpa only [Near, dist_comm] using h

theorem Uniform.compare (u' : Uniform c D B') (u : Uniform c D B) (le : B' ≤ B) (pos : ∃ᶠ i in l, 0 < rk (c i).E) (n' : Near c l A' B')
    (n : Near c l A B) (H : SlopesLe D B' B s) (z : Bdl Z) (f : ∀ i, (c i).HasProportionalRankAndDegree D Z) (lo : A' ≤ Z) (hi : Z ≤ A) :
    deg D Z - deg D B' ≤ s * (rk Z - rk B') := by
  obtain ⟨V, v0, v⟩ := exists_abs_le D
  replace v0 := divisor_degree_nonneg v0
  refine le_of_forall_pos_le_add fun m m0 => ?_
  have m3 : 0 < m / 3 := by positivity
  obtain ⟨a, a0, k', k⟩ := ((eventually_ge_atTop 0).and ((u'.stable _ m3).and (u.stable _ m3))).exists
  obtain ⟨ε, ε0, small⟩ := exists_pos_mul_lt m3 (2 * (2 * a + ddeg V + |s|))
  obtain ⟨i, e, d', d⟩ := (pos.and_eventually ((n'.symm ε ε0).and (n ε ε0))).exists
  have q := (c i).isSubbundlePair_part ⟨u'.bdl, u.bdl, le⟩
  have z1 := (c i).bundle_part z; have z2 := Bdl.inf z1 q.right
  have h := (c i).slopesLe H ⟨u'.bdl, u.bdl, le⟩ _ (Bdl.sup z2 q.left) le_sup_right (sup_le inf_le_right q.le)
  have h1 := ((k i).high q.right).2 _ z1; have h2 := ((k' i).low q.left).2 _ z2
  replace d := ((excess_mono₃ ((c i).mono hi) le_rfl).trans (excess_le_dist₂ ..)).trans d
  replace d' := ((excess_mono₃ le_rfl ((c i).mono lo)).trans (excess_le_dist₂ ..)).trans d'
  have d2 := excess_inf_le₂ ((c i).part B') ((c i).part Z) ((c i).part B)
  rw [excess_eq_zero₂.2 q.le, exc, sup_comm] at d2; rw [excess_eq_rank_sub_rank_inf₂] at d
  have fd := (f i).deg_eq; have fr := (f i).rk_eq
  rw [(u'.fair i).deg_eq, (u'.fair i).rk_eq, deg] at h; rw [deg] at fd
  generalize (c i).part Z = Z1 at *
  have t := dist_triangle_left (Z1 ⊓ (c i).part B ⊔ (c i).part B') Z1 (Z1 ⊓ (c i).part B)
  rw [dist_of_le le_sup_left, dist_of_le inf_le_left] at t
  generalize Z1 ⊓ (c i).part B ⊔ (c i).part B' = Z3 at *
  have t' : dist Z3 Z1 ≤ 2 * (rk (c i).E * ε) := by linarith
  have w := neg_le_of_abs_le (abs_vol_sub_le v Z3 Z1)
  have r : s * (rk Z3 - rk Z1) ≤ |s| * dist Z3 Z1 := (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact abs_rk_sub_le ..)
  rw [fr] at r
  refine le_of_mul_le_mul_left ?_ e
  linarith [mul_le_mul_of_nonneg_left t' (add_nonneg v0 (abs_nonneg s)), mul_le_mul_of_nonneg_left d a0,
    mul_le_mul_of_nonneg_left d2 a0, mul_le_mul_of_nonneg_left d' a0, mul_lt_mul_of_pos_left small e]

theorem Uniform.of_approx {B : ℝ → L.Sub ι} {δ : ℝ → ℝ} (b : Bdl A) (g : ∀ i, (c i).HasProportionalRankAndDegree D A) (f : ∀ i, (c i).HasProportionalRankAndDegree 0 A)
    (b' : ∀ a, Bdl (B a)) (f' : ∀ a i, (c i).HasProportionalRankAndDegree 0 (B a)) (t : Tendsto B atTop (𝓝 A)) (s : ∀ a ≥ 0, Stable (2 * a) 0 (B a))
    (d : ∀ a i, dist ((c i).part (B a)) ((c i).part A) ≤ rk (c i).E * δ a) (t' : Tendsto (fun a => a * δ a) atTop (𝓝 0)) : Uniform c D A := by
  refine ⟨b, g, fun m m0 => ?_⟩
  filter_upwards [eventually_ge_atTop 0, eventually_ht_lt t b' (half_pos m0), t'.eventually_le_const (half_pos (half_pos m0))] with a a0 h k i Z z
  have e := (f i).deg_eq; have e' := (f' a i).deg_eq
  simp only [deg_zero] at e e'
  linarith [(f' a i).splits.stable (b' a) (by positivity) (s a a0) Z z, mul_le_mul_of_nonneg_left (d a i) a0,
    mul_le_mul_of_nonneg_left (dist_triangle_right Z ((c i).part (B a)) ((c i).part A)) a0,
    mul_le_mul_of_nonneg_left h.le (rk_nonneg (c i).E), mul_le_mul_of_nonneg_left k (rk_nonneg (c i).E)]

def trim (a : ℝ) (X : L.Sub ι) : L.Sub ι := step ⊥ (step X ⊤ a) (-a)

structure Evenly (c : I → Cut L) (Q : L.Sub ι → Prop) : Prop where
  bot : Q ⊥
  top : Q ⊤
  bdl {X : L.Sub ι} : Q X → Bdl X
  inf {X Y : L.Sub ι} : Q X → Q Y → Q (X ⊓ Y)
  step {X Y : L.Sub ι} (D : ι → L.Div) (t) : Q X → Q Y → X ≤ Y → Q ((hn D).step X Y t)
  even {X : L.Sub ι} : Q X → ∀ i, (c i).Even X

theorem Evenly.trim {Q} (h : Evenly c Q) (x : Q X) (a) : Q (trim a X) := h.step 0 _ h.bot (h.step 0 _ x h.top le_top) bot_le

theorem Evenly.isSubbundlePair_of_evenly {Q} (h : Evenly c Q) (x : HarderNarasimhanLattice.Pair Q X' X) : IsSubbundlePair X' X := ⟨h.bdl x.1, h.bdl x.2, x.le⟩

variable [Complete L]

section
variable (b : Bdl X)
include b

theorem finiteHeight_trim (a) : Bdl (trim a X) := bundle_step (isSubbundlePair_bot (bundle_step (isSubbundlePair_top b) a)) _

theorem trim_mono (b' : Bdl Y) (l : X ≤ Y) (a) : trim a X ≤ trim a Y :=
  step_mono (isSubbundlePair_bot (bundle_step (isSubbundlePair_top b) a)) (isSubbundlePair_bot (bundle_step (isSubbundlePair_top b') a)) le_rfl (step_mono (isSubbundlePair_top b) (isSubbundlePair_top b') l le_rfl a) _

theorem stable_trim (a0 : 0 ≤ a) : Stable a 0 (trim a X) := fun Z z => by
  have p := isSubbundlePair_top b; have q := isSubbundlePair_bot (bundle_step p a); have y := finiteHeight_trim b a
  have h := slopesGe_zero.1 (slopesGe_step q (-a)) _ (Bdl.inf z y) bot_le inf_le_right
  have k := slopesLe_zero.1 (((slopesLe_step q (-a)).mono (neg_le_self a0)).trans (slopesLe_step p a) (subquotient_step_right q _) (subquotient_step_right p a))
    _ (Bdl.sup z y) le_sup_right le_top
  rw [← trim] at h k
  rw [dist_eq_rk]; linarith [ht_sup_add_inf z y]

theorem ht_trim (a0 : 0 ≤ a) : ht (trim a X) + a * dist (trim a X) X ≤ ht X := by
  have p := isSubbundlePair_top b; have q := isSubbundlePair_bot (bundle_step p a)
  have t := mul_le_mul_of_nonneg_left (dist_triangle_right (trim a X) X (step X ⊤ a)) a0
  unfold trim at *
  rw [dist_of_le (step_le q _), dist_of_le (le_step p a)] at t
  linarith [ht_step_le_left p a, ht_step_le_right q (-a)]

theorem tendsto_trim : Tendsto (trim · X) atTop (𝓝 X) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero' (by simp) ((eventually_gt_atTop 0).mono fun a p =>
    (le_div_iff₀' p).2 (by linarith [ht_trim b p.le, ht_nonneg (finiteHeight_trim b a)])) (tendsto_id.const_div_atTop (ht X))

theorem tendsto_mul_dist_trim : Tendsto (fun a => a * dist (trim a X) X) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun m p => (eventually_ge_atTop 0).mono fun a _ => p.trans_le (by positivity), fun m p => ?_⟩
  filter_upwards [eventually_ge_atTop 0, eventually_ht_lt (tendsto_trim b) (finiteHeight_trim b) p] with a a0 _
  linarith [ht_trim b a0]

end

variable {Q : L.Sub ι → Prop} (h : Evenly c Q) (x : Q X)
include h x

omit [Complete L] in
theorem Evenly.dist_eq (y : Q Y) (i) : dist ((c i).part X) ((c i).part Y) = rk (c i).E * dist X Y :=
  (h.even x i).dist_eq (h.even y i) (h.even (h.inf x y) i)

theorem Evenly.hasProportionalRankAndDegree_cut (i) : (c i).HasProportionalRankAndDegree D X := ⟨h.even x i, (h.even x i).deg_eq (h.bdl x) fun t => h.even (h.step D t h.bot x bot_le) i⟩

theorem Evenly.uniform : Uniform c D X :=
  have b := h.bdl x
  .of_approx b (h.hasProportionalRankAndDegree_cut x) (h.hasProportionalRankAndDegree_cut x) (finiteHeight_trim b) (fun a => h.hasProportionalRankAndDegree_cut (h.trim x a)) (tendsto_trim b)
    (fun a p Z z => (stable_trim b p Z z).trans (by gcongr; linarith)) (fun a i => (h.dist_eq (h.trim x a) x i).le) (tendsto_mul_dist_trim b)

omit x in
theorem Evenly.pair_trim (x : HarderNarasimhanLattice.Pair Q X' X) (a) : HarderNarasimhanLattice.Pair Q (Roots.trim a X') (Roots.trim a X) :=
  ⟨h.trim x.1 a, h.trim x.2 a, trim_mono (h.bdl x.1) (h.bdl x.2) x.le a⟩

end GaussianFoundations.Roots
