import Gln.Reciprocity.FontaineMazur.Registers.PointAxioms
import Gln.Reciprocity.FontaineMazur.Traces.Information

noncomputable section

open Filter Discrete CatZeroCone EuclideanCone RealFiltration FontaineMazurTheory.Registers
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Fine

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {K Ω A B : Type} [Group K] [Finite Ω] [Nonempty Ω]
  [Finite A] [Nonempty A] [Finite B] [Nonempty B]

theorem abs_inner_sub_inner_le {X : Type*} [CatZeroCone X] (x y z : X) : |⟪x, y⟫ - ⟪x, z⟫| ≤ ‖x‖ * dist y z :=
  abs_sub_le_iff.2 ⟨inner_sub_inner_le x y z, dist_comm y z ▸ inner_sub_inner_le x z y⟩

structure IsSteady (S : Set (K → RealFiltration G.Sub)) : Prop where
  coneAdd : ∀ {y z}, y ∈ S → z ∈ S → (fun k => y k ∔ z k) ∈ S
  smul : ∀ {y} (a : ℝ≥0), y ∈ S → (fun k => a • y k) ∈ S
  perm : ∀ {y} (g : LocalPerm), y ∈ S → (fun k => g • y k) ∈ S
  rename : ∀ {y} f, y ∈ S → (fun k => (G.rename f).filt (y k)) ∈ S
  const : ∀ {x : RealFiltration G.Sub}, (∀ a, (x.step a).DegGE 0) → (fun _ => x) ∈ S
  translate : ∀ {y} (κ : K), y ∈ S → (fun k => y (κ * k)) ∈ S
  dist_eq : ∀ {y z}, y ∈ S → z ∈ S → ∀ k, dist (y k) (z k) = dist (y 1) (z 1)

def NearSteady (S : Set (K → RealFiltration G.Sub)) (ε : ℝ) (x : K → Point G Ω) : Prop :=
  ∃ y ∈ S, ∀ k, dist (y k) (x k).filt ≤ ε

variable {S : Set (K → RealFiltration G.Sub)} {y z : K → RealFiltration G.Sub} {ε ε' : ℝ}

namespace IsSteady

variable (h : IsSteady S)
include h

theorem scalar (c : ℝ) : (fun _ => RealFiltration.const c) ∈ S := h.const fun a => by
  rw [step_const]; split_ifs <;> exact ⟨by simp, by simp⟩

theorem zero : (fun _ => 0) ∈ S := by simpa only [RealFiltration.const_zero] using h.scalar 0

theorem point (p) : (fun _ => Registers.point p) ∈ S := h.const (degGE_step p)

theorem inner_eq (hy : y ∈ S) (hz : z ∈ S) (k : K) : ⟪y k, z k⟫ = ⟪y 1, z 1⟫ := by
  have a := congrArg (· ^ 2) (h.dist_eq hy hz k)
  have b := congrArg (· ^ 2) (h.dist_eq hy h.zero k)
  have c := congrArg (· ^ 2) (h.dist_eq hz h.zero k)
  simp only [EuclideanCone.dist_sq_eq, EuclideanCone.inner_zero_right] at a b c
  linarith

theorem mean_eq (hy : y ∈ S) (k : K) : (y k).mean = (y 1).mean := by
  simpa only [inner_const_right, one_mul] using h.inner_eq hy (h.scalar 1) k

theorem exists_point_of_mean_eq (hy : y ∈ S) (mean : (y 1).mean = 0) (x : Point G Ω)
    (near : dist (y 1) x.filt ≤ ε) (k : K) : ∃ x' : Point G Ω, dist (y k) x'.filt ≤ 2 * ε := by
  let C := {p | ∃ z ∈ S, (z 1).mean = 0 ∧ dist (z 1) x.filt ≤ ε ∧ z k = p}
  have convex : IsConvex (closure C) := fun p hp q hq a b sum => by
    refine map_mem_closure₂ (f := fun p q : RealFiltration G.Sub => a • p ∔ b • q)
      ((continuous_fst.const_smul a).coneAdd (continuous_snd.const_smul b)) hp hq ?_
    rintro _ ⟨z, hz, mz, dz, rfl⟩ _ ⟨w, hw, mw, dw, rfl⟩
    have cone := isSubcone_mean_eq_zero (G := G)
    refine ⟨_, h.coneAdd (h.smul a hz) (h.smul b hw),
      cone.coneAdd_mem _ (cone.smul_mem a _ mz) _ (cone.smul_mem b _ mw), ?_, rfl⟩
    have := dist_coneAdd_coneAdd_le (a • z 1) (b • w 1) (a • x.filt) (b • x.filt)
    rw [smul_coneAdd_smul, sum, one_smul, dist_smul_smul, dist_smul_smul] at this
    grw [this, dz, dw, ← add_mul, ← NNReal.coe_add, sum, NNReal.coe_one, one_mul]
  obtain ⟨p, mem, least⟩ := convex.exists_nearest isClosed_closure ⟨_, subset_closure ⟨y, hy, mean, near, rfl⟩⟩ 0
  have fixed (T : RealFiltration G.Sub → RealFiltration G.Sub) (lip : ∀ a b, dist (T a) (T b) ≤ dist a b)
      (point : ∀ x : Point G Ω, T x.filt = x.filt) (mean : ∀ a, a.mean = 0 → (T a).mean = 0)
      (keeps : ∀ z ∈ S, (fun k => T (z k)) ∈ S) : T p = p := by
    have le := least (T p) <| map_mem_closure (LipschitzWith.mk_one lip).continuous mem <| by
      rintro _ ⟨z, hz, mz, dz, rfl⟩
      exact ⟨_, keeps z hz, mean _ mz, by grw [← point x, lip, dz], rfl⟩
    have := lip 0 p
    rw [show T 0 = 0 from point 0] at this
    grw [this] at le
    exact (dist_le_zero.1 (by nlinarith [dist_nonneg (x := p) (y := T p)])).symm
  refine ⟨.mk p ⟨Ground.onSites_of_eventually fun f => ?_, fun g hg => ?_, ?_, ?_⟩, ?_⟩
  · filter_upwards [Placement.eventually_smul_std Ω f 0] with g hg
    refine (inv_smul_eq_iff.1 (fixed (fun a => g⁻¹ • (G.rename f).filt a) (fun a b => by simp) (fun x => ?_)
      (fun a => by simp) fun z hz => h.perm _ (h.rename f hz))).symm
    rw [x.rename_filt, x.smul_read, ← hg, inv_smul_smul, x.read_std]
  · exact fixed (g • ·) (fun a b => by simp) (fun x => x.isPoint.fixed g hg) (fun a => by simp) fun z => h.perm g
  · refine closure_minimal ?_ isClosed_mean_eq_zero mem
    rintro _ ⟨z, hz, mz, -, rfl⟩
    exact (h.mean_eq hz k).trans mz
  · have opp := isOpposite_placement (G := G) (Placement.std Ω 0)
    have cone := isSubcone_mean_eq_zero (G := G)
    have := fixed (fun a => a ∔ _ ∔ _) (fun a b => (dist_coneAdd_right_le ..).trans (dist_coneAdd_right_le ..))
      (fun x => x.isPoint.splits.coneAdd_coneAdd_eq_self opp)
      (fun a ha => cone.coneAdd_mem _ (cone.coneAdd_mem _ ha _ (mean_point _)) _ (mean_point _))
      fun z hz => h.coneAdd (h.coneAdd hz (h.point _)) (h.point _)
    refine opp.splits_of_dist_le ?_
    conv_lhs => rw [← this, dist_coneAdd_self]
  · refine closure_minimal (t := {p | dist (y k) p ≤ 2 * ε}) ?_ (isClosed_le (by fun_prop) continuous_const) mem
    rintro _ ⟨z, hz, -, dz, rfl⟩
    exact (h.dist_eq hy hz k).trans_le (by linarith [dist_triangle_right (y 1) (z 1) x.filt])

theorem exists_point (hy : y ∈ S) (x : Point G Ω) (near : dist (y 1) x.filt ≤ ε) (k : K) :
    ∃ x' : Point G Ω, dist (y k) x'.filt ≤ 5 * ε := by
  have mass : CompleteMetricLattice.mass G.Sub = 1 := G.dim_eq
  have small (a : RealFiltration G.Sub) : dist a (a ∔ .const (-(y 1).mean)) ≤ ε := by
    have := abs_inner_sub_inner_le (RealFiltration.const 1) (y 1) x.filt
    simp only [EuclideanCone.inner_comm (RealFiltration.const 1), inner_const_right, norm_const, mass] at this
    rw [dist_self_coneAdd, norm_const, mass]
    exact le_trans (by simpa using this) near
  obtain ⟨x', hx⟩ := h.exists_point_of_mean_eq (ε := 2 * ε) (h.coneAdd hy (h.scalar (-(y 1).mean)))
    (by simp [mean_coneAdd, RealFiltration.const, mean_translate, mass]) x (by grw [dist_triangle_left _ _ (y 1), small, near, two_mul]) k
  exact ⟨x', by grw [dist_triangle _ (y k ∔ .const (-(y 1).mean)), small, hx]; linarith⟩

end IsSteady

namespace NearSteady

variable {x x' : K → Point G Ω} (h : IsSteady S)

theorem mono (hx : NearSteady S ε x) (le : ε ≤ ε') : NearSteady S ε' x :=
  hx.imp fun _ hy => ⟨hy.1, fun k => (hy.2 k).trans le⟩

theorem nonneg (hx : NearSteady S ε x) : 0 ≤ ε := dist_nonneg.trans (hx.choose_spec.2 1)

include h

theorem relabel (hx : NearSteady S ε x) (e : Ω ≃ A) : NearSteady S ε fun k => Point.relabel e (x k) := by
  obtain ⟨y, hy, le⟩ := hx
  simp only [NearSteady, Point.filt_relabel]
  exact ⟨_, h.perm _ hy, fun k => (Embedding.dist_filt ..).trans_le (le k)⟩

theorem coneAdd (hx : NearSteady S ε x) (hx' : NearSteady S ε' x') : NearSteady S (ε + ε') fun k => x k ∔ x' k := by
  obtain ⟨y, hy, le⟩ := hx
  obtain ⟨z, hz, le'⟩ := hx'
  exact ⟨_, h.coneAdd hy hz, fun k => (dist_coneAdd_coneAdd_le ..).trans (add_le_add (le k) (le' k))⟩

theorem translate (hx : NearSteady S ε x) (κ : K) : NearSteady S ε fun k => x (κ * k) :=
  have ⟨_, hy, le⟩ := hx
  ⟨_, h.translate κ hy, fun _ => le _⟩

omit h in
theorem _root_.FontaineMazurTheory.Fine.exists_filt_sum_eq (A B : Type) [Finite A] [Nonempty A] [Finite B] [Nonempty B] :
    ∃ g : LocalPerm, ∀ {Λ : DepthSpace} {G : Ground Λ} [Registers G] (x : Point G A) (y : Point G B),
      (Point.sum x y).filt = g • (G.rename IndexRelabelling.even).filt x.filt ∔ g • (G.rename IndexRelabelling.odd).filt y.filt :=
  ⟨Placement.mover (Placement.apart_std A B zero_ne_one).prod (.std _ 0), fun x y => by
    rw [Point.filt_sum, ← Ground.inl_eq_rename_even, ← Ground.inr_eq_rename_odd]; rfl⟩

theorem sum {x' : K → Point G A} (hx : NearSteady S ε x) (hx' : NearSteady S ε' x') :
    NearSteady S (ε + ε') fun k => Point.sum (x k) (x' k) := by
  obtain ⟨y, hy, le⟩ := hx
  obtain ⟨z, hz, le'⟩ := hx'
  obtain ⟨g, hg⟩ := exists_filt_sum_eq Ω A
  refine ⟨_, h.coneAdd (h.perm g (h.rename IndexRelabelling.even hy)) (h.perm g (h.rename IndexRelabelling.odd hz)), fun k => ?_⟩
  grw [hg, dist_coneAdd_coneAdd_le]
  simpa using add_le_add (le k) (le' k)

theorem zero : NearSteady S 0 fun _ => (0 : Point G Ω) := ⟨_, h.zero, by simp⟩

theorem block (c : ℝ) : NearSteady S 0 fun _ => Point.block G Ω c := ⟨_, h.point _, fun _ => (dist_self _).le⟩

theorem info {α : Type} (Z : Ω → α) : NearSteady S 0 fun _ => G.points.info Z := by
  by_cases u : Traces.IsUniform Z
  · obtain ⟨n, e, -, -, eq⟩ := G.points.exists_info_eq u
    rw [eq]
    exact (((block h 1).sum h (zero h)).relabel h e).mono (add_zero _).le
  · rw [G.points.info_of_not_isUniform u]; exact zero h

theorem noise_nearSteady_fibrePoint {α : Type} (Z : Ω → α) : NearSteady S 0 fun _ => G.points.noise Z :=
  ((info h Z).coneAdd h (block h (-1))).mono (add_zero _).le

theorem dist_le (hx : NearSteady S ε x) (hx' : NearSteady S ε' x') (k κ : K) :
    dist (x k) (x' k) ≤ dist (x κ) (x' κ) + 2 * (ε + ε') := by
  obtain ⟨y, hy, le⟩ := hx
  obtain ⟨z, hz, le'⟩ := hx'
  have near (k) : |dist (y 1) (z 1) - dist (x k) (x' k)| ≤ ε + ε' := by
    rw [← h.dist_eq hy hz k]
    exact (dist_dist_dist_le _ _ (x k).filt (x' k).filt).trans (add_le_add (le k) (le' k))
  linarith [abs_le.1 (near k), abs_le.1 (near κ)]

theorem inner_le {c : Point G Ω} (hc : NearSteady S 0 fun _ => c) (hx : NearSteady S ε x) (k κ : K) :
    ⟪c, x k⟫ ≤ ⟪c, x κ⟫ + 2 * (‖c‖ * ε) := by
  obtain ⟨y, hy, le⟩ := hx
  obtain ⟨z, hz, eq⟩ := hc
  obtain rfl : z = fun _ => c.filt := funext fun k => dist_le_zero.1 (eq k)
  have near (k) : |⟪c.filt, y 1⟫ - ⟪c, x k⟫| ≤ ‖c‖ * ε := by
    rw [← h.inner_eq hz hy k]
    exact (abs_inner_sub_inner_le c.filt (y k) (x k).filt).trans
      (mul_le_mul_of_nonneg_left (le k) (EuclideanCone.norm_nonneg c))
  linarith [abs_le.1 (near k), abs_le.1 (near κ)]

end NearSteady

end FontaineMazurTheory.Fine
