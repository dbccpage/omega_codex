import Gln.Reciprocity.FontaineMazur.Model.Points.Defs

noncomputable section

open Filter Topology Set MetricLattice CompleteMetricLattice CatZeroCone EuclideanCone
  EuclideanCone.Ultralimit RealFiltration ParabolicBundle
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Model.ReceivesFamilies

local notation "𝒰" => hyperfilter ℕ

theorem tendsto_inv_smul {X : Type*} [CatZeroCone X] {x : X} {z : ℕ → X} {C : ℝ}
    (near : ∀ n : ℕ, dist ((n : ℝ≥0) • x) (z n) ≤ C) :
    Tendsto (fun n : ℕ => (n : ℝ≥0)⁻¹ • z n) atTop (𝓝 x) := by
  refine tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (tendsto_const_div_atTop_nhds_zero_nat C)
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 hn : (n : ℝ≥0) ≠ 0) x, dist_smul_smul, dist_comm]
  grw [near]
  simp [inv_mul_eq_div]

variable {Λ : DepthSpace} {P : PrimeDepths Λ} {F : Type} [Field F] [NumberField F] {E : Bundle Λ}
  {V : FieldDepths P F} {X : AdelicModel F} (π : ReceivesFamilies E V X)
  {S T : ℕ → X.M.Sub Unit} {S' T' : E.Sub}

theorem lim_le (hS : π.Lim S S') (hT : π.Lim T T') (le : ∀ k, S k ≤ T k) : S' ≤ T' :=
  inf_eq_left.1 <| eq_of_le_of_val_le inf_le_left <| le_of_tendsto_of_tendsto' (π.tendsto_val hS)
    (π.tendsto_val (π.inf hS hT)) fun k => val_mono (le_inf le_rfl (le k))

theorem lim_unique (hS : π.Lim S S') (hT : π.Lim T T') (eq : ∀ k, S k = T k) : S' = T' :=
  (π.lim_le hS hT (eq · |>.le)).antisymm (π.lim_le hT hS (eq · |>.ge))

def Stepwise (z : ℕ → X.M.Filtration) (Z : RealFiltration E.Sub) : Prop :=
  ∀ a, π.Lim (fun k => (z k).step a) (Z.step a)

structure IsGrid (R : ℕ) (z : ℕ → X.M.Filtration) (Z : RealFiltration E.Sub) : Prop where
  jumps : ∀ k, (z k).HasIntegerJumps R
  limit : Z.HasIntegerJumps R
  step : π.Stepwise z Z

def Converges (ξ : FiltrationUltralimit X.M) (x : RealFiltration E.Sub) : Prop :=
  (ξ, x) ∈ closure {p | ∃ (t : ℝ≥0) (R z Z : _), π.IsGrid R z Z ∧ (t • ofFamily 𝒰 z, t • Z) = p}

def point (ξ : FiltrationUltralimit X.M) : RealFiltration E.Sub := Classical.epsilon (π.Converges ξ)

theorem isClosed_converges {α : Type*} [TopologicalSpace α] {f : α → FiltrationUltralimit X.M}
    {g : α → RealFiltration E.Sub} (hf : Continuous f) (hg : Continuous g) :
    IsClosed {a | π.Converges (f a) (g a)} :=
  isClosed_closure.preimage (hf.prodMk hg)

theorem stepwise_const (c : ℝ) : π.Stepwise (fun _ => const c) (const c) := fun a => by
  simp only [step_const]; split_ifs; exacts [π.top, π.bot]

variable {π} {R R' : ℕ} {z z' : ℕ → X.M.Filtration} {Z Z' x y : RealFiltration E.Sub}
  {ξ η : FiltrationUltralimit X.M}

theorem Converges.of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → FiltrationUltralimit X.M}
    {v : ι → RealFiltration E.Sub} (hu : Tendsto u l (𝓝 ξ)) (hv : Tendsto v l (𝓝 x))
    (h : ∀ i, π.Converges (u i) (v i)) : π.Converges ξ x :=
  isClosed_closure.mem_of_tendsto (hu.prodMk_nhds hv) (.of_forall h)

namespace IsGrid

variable (h : π.IsGrid R z Z)
include h

theorem represents : Represents z (ofFamily 𝒰 z) :=
  ⟨⟨_, .of_forall fun i => (h.jumps i).isBounded.norm_le R.cast_nonneg⟩, rfl⟩

theorem tendsto_lovasz {χ : ℕ → X.M.Sub Unit → ℝ} {ψ : E.Sub → ℝ} (bot : ∀ k, χ k ⊥ = 0)
    (lim : ∀ S S', π.Lim S S' → Tendsto (fun k => χ k (S k)) 𝒰 (𝓝 (ψ S'))) :
    Tendsto (fun k => lovasz (χ k) (z k)) 𝒰 (𝓝 (lovasz ψ Z)) := by
  have bot' : ψ ⊥ = 0 := tendsto_nhds_unique (lim _ _ π.bot) (by simp [bot])
  simp only [(h.jumps _).lovasz_eq_sum (bot _), h.limit.lovasz_eq_sum bot']
  exact (tendsto_finsetSum _ fun _ _ => lim _ _ (h.step _)).sub ((lim _ _ π.top).const_mul _)

theorem inner_eq (h' : π.IsGrid R' z' Z') : ⟪Z, Z'⟫ = ⟪ofFamily 𝒰 z, ofFamily 𝒰 z'⟫ := by
  refine tendsto_nhds_unique ?_ (h.represents.tendsto_inner h'.represents)
  simp only [inner_eq_lovasz (z _), inner_eq_lovasz Z]
  refine h.tendsto_lovasz (fun _ => inner_indicator_bot _) fun S S' hS => ?_
  simp only [inner_indicator_eq_lovasz_val_inf]
  exact h'.tendsto_lovasz (by simp [val_bot]) fun _ _ hT => π.tendsto_val (π.inf hS hT)

theorem converges (t : ℝ≥0) : π.Converges (t • ofFamily 𝒰 z) (t • Z) :=
  subset_closure ⟨t, R, z, Z, h, rfl⟩

end IsGrid

namespace Stepwise

theorem smul (h : π.Stepwise z Z) (t : ℝ≥0) : π.Stepwise (fun k => t • z k) (t • Z) := fun a => by
  obtain rfl | ne := eq_or_ne t 0
  · simp only [EuclideanCone.zero_smul, step_zero]; split_ifs; exacts [π.top, π.bot]
  · simp only [step_smul ne]; exact h _

theorem truncate (h : π.Stepwise z Z) (r : ℝ≥0) :
    π.Stepwise (fun k => (z k).truncate r) (Z.truncate r) := fun a => by
  simp only [step_truncate]; split_ifs; exacts [π.top, h a, π.bot]

theorem converges (h : π.Stepwise z Z) {r : ℝ} (hz : ∀ k, (z k).IsBounded r) (hZ : Z.IsBounded r)
    (rep : Represents z ξ) : π.Converges ξ Z := by
  have b (n k : ℕ) : ((n : ℝ≥0) • z k).IsBounded ⌈(n : ℝ≥0) * r⌉₊ := ((hz k).smul n).mono (Nat.le_ceil _)
  have B (n : ℕ) : ((n : ℝ≥0) • Z).IsBounded ⌈(n : ℝ≥0) * r⌉₊ := (hZ.smul n).mono (Nat.le_ceil _)
  have grid (n) : π.IsGrid _ (fun k => (b n k).roundDown) (B n).roundDown :=
    ⟨fun k => (b n k).hasIntegerJumps_roundAt _, (B n).hasIntegerJumps_roundAt _, fun _ => h.smul n _⟩
  refine .of_tendsto (tendsto_inv_smul (C := √(mass (X.M.Sub Unit))) fun n => ?_)
    (tendsto_inv_smul fun n => (B n).dist_roundAt_le _) fun n => (grid n).converges _
  rw [← (rep.smul n).ofFamily_eq]
  exact dist_ofFamily_le (.of_forall fun k => (b n k).dist_roundAt_le _)

theorem converges_ofConst {y : X.M.Filtration} (h : π.Stepwise (fun _ => y) Z) :
    π.Converges (ofConst 𝒰 y) Z :=
  .of_tendsto ((isConeEmbedding_ofConst.isometry.continuous.tendsto y).comp y.tendsto_truncate)
    Z.tendsto_truncate fun r =>
      (h.truncate r).converges (fun _ => y.isBounded_truncate r) (Z.isBounded_truncate r) (.const _)

end Stepwise

namespace Converges

@[elab_as_elim] theorem induction {p : FiltrationUltralimit X.M → RealFiltration E.Sub → Prop}
    (ξ x) (h : π.Converges ξ x) (closed : IsClosed {q : _ × _ | p q.1 q.2})
    (grid : ∀ (t : ℝ≥0) R z Z, π.IsGrid R z Z → p (t • ofFamily 𝒰 z) (t • Z)) : p ξ x :=
  closure_minimal (by rintro _ ⟨t, R, z, Z, h, rfl⟩; exact grid t R z Z h) closed h

variable (hx : π.Converges ξ x)
include hx

theorem inner_eq (hy : π.Converges η y) : ⟪x, y⟫ = ⟪ξ, η⟫ := by
  refine induction ξ x hx (isClosed_eq (by fun_prop) (by fun_prop)) fun t _ _ _ h => ?_
  refine induction η y hy (isClosed_eq (by fun_prop) (by fun_prop)) fun t' _ _ _ h' => ?_
  rw [inner_smul_smul, inner_smul_smul, h.inner_eq h']

theorem dist_eq (hy : π.Converges η y) : dist x y = dist ξ η := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  simp only [dist_sq_eq, ← inner_self, hx.inner_eq hx, hx.inner_eq hy, hy.inner_eq hy]

theorem unique (hy : π.Converges ξ y) : x = y := by simpa using hx.dist_eq hy

theorem point_eq : π.point ξ = x := unique (Classical.epsilon_spec ⟨x, hx⟩) hx

theorem mean_eq : x.mean = ξ.mean := by
  rw [Ultralimit.mean, ← hx.inner_eq (π.stepwise_const 1).converges_ofConst, inner_const_right, one_mul]

theorem truncate (r : ℝ≥0) : π.Converges (ξ.truncate r) (x.truncate r) := by
  refine induction ξ x hx (π.isClosed_converges ?_ ?_) fun t _ _ _ h =>
    ((h.step.smul t).truncate r).converges (fun _ => isBounded_truncate _ r) (isBounded_truncate _ r)
      ((h.represents.smul t).truncate r)
  · exact (LipschitzWith.mk_one fun ξ η => Ultralimit.dist_truncate_le ξ η r).continuous.comp continuous_fst
  · unfold RealFiltration.truncate; fun_prop

theorem map {g : ℕ → MetricLatticeHom (X.M.Sub Unit) (X.M.Sub Unit)} {f : MetricLatticeHom E.Sub E.Sub}
    (lim : ∀ S S', π.Lim S S' → π.Lim (fun k => g k (S k)) (f S')) :
    π.Converges (ξ.map fun k => RealFiltration.map (g k)) (x.map f) := by
  have lip (k) := RealFiltration.lipschitzWith_map (g k)
  have zero (k) := RealFiltration.map_zero (g k)
  refine induction ξ x hx (π.isClosed_converges
    ((Ultralimit.lipschitzWith_map lip zero).continuous.comp continuous_fst)
    ((RealFiltration.lipschitzWith_map f).continuous.comp continuous_snd)) fun t R z Z h => ?_
  exact Stepwise.converges (z := fun k => (t • z k).map (g k)) (fun a => lim _ _ (h.step.smul t a))
    (fun k => ((h.jumps k).isBounded.smul t).map _) ((h.limit.isBounded.smul t).map _)
    ((h.represents.smul t).map lip zero)

end Converges

theorem tendsto_point {u : ℕ → FiltrationUltralimit X.M} {v : ℕ → RealFiltration E.Sub}
    (h : ∀ n, π.Converges (u n) (v n)) (lim : Tendsto u atTop (𝓝 ξ)) :
    π.Converges ξ (π.point ξ) ∧ Tendsto v atTop (𝓝 (π.point ξ)) := by
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (u := v) <| by
    simpa only [Metric.cauchySeq_iff, (h _).dist_eq (h _)] using lim.cauchySeq
  have := Converges.of_tendsto lim hx h
  exact this.point_eq ▸ ⟨this, hx⟩

variable (π) in
theorem isClosed_converges_point : IsClosed {ξ | π.Converges ξ (π.point ξ)} :=
  IsSeqClosed.isClosed fun _ _ h lim => (tendsto_point h lim).1

end FontaineMazurTheory.Model.ReceivesFamilies
