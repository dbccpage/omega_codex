import Gln.Reciprocity.FontaineMazur.Ground.Limit.Ultraproduct

noncomputable section

open Filter Topology

namespace FontaineMazurTheory.Scales.UltraDepth

open Ultra

theorem dist_eq_size {Λ : DepthSpace} (a b : Λ) : dist a b = size (a ⊔ b) - size (a ⊓ b) := by
  rw [← size_sub, sup_sub_inf_eq_abs_sub, ← norm_eq_size_abs, dist_eq_norm']

scoped instance metricLattice (Λ : DepthSpace) : MetricLattice Λ where
  toMetricSpace := NormedAddCommGroup.toMetricSpace
  val := size
  val_sup_add_val_inf := size_sup_add_size_inf
  dist_eq := dist_eq_size

variable {ι : Type} {c : Scales ι} {Λ : ι → DepthSpace}

variable (c Λ) in
abbrev Carrier : Type := c.Ultra (X := fun i => Λ i) fun _ => 0

variable {x y : ∀ i, Λ i} {ξ η : Carrier c Λ}

scoped instance : Zero (Carrier c Λ) := ⟨base _ _⟩

scoped instance : Add (Carrier c Λ) := ⟨fun ξ η => of _ _ fun i => ξ.out i + η.out i⟩

scoped instance : SMul ℝ (Carrier c Λ) := ⟨fun a ξ => of _ _ fun i => a • ξ.out i⟩

scoped instance : Neg (Carrier c Λ) := ⟨fun ξ => (-1 : ℝ) • ξ⟩

theorem zero : Rep (fun _ => 0) (0 : Carrier c Λ) := rep_base _ _

theorem add (h : Rep x ξ) (k : Rep y η) : Rep (fun i => x i + y i) (ξ + η) :=
  h.map₂ k (fun _ a b => a + b) (fun _ => add_zero _) fun _ _ _ _ _ => dist_add_add_le _ _ _ _

theorem smul (a : ℝ) (h : Rep x ξ) : Rep (fun i => a • x i) (a • ξ) :=
  (zero.bounded (y := fun i => a • ξ.out i) ((ξ.rep.tendsto_dist zero).const_mul ‖a‖)
    (.of_forall fun i => by simp [norm_smul, mul_div_assoc])).near
    ((h.tendsto_zero ξ.rep).const_mul ‖a‖) (mul_zero _)
    (.of_forall fun i => by rw [dist_smul₀, mul_div_assoc])

theorem neg (h : Rep x ξ) : Rep (fun i => -x i) (-ξ) := by
  have := smul (-1) h
  simp only [neg_one_smul] at this
  exact this

scoped instance addCommGroup : AddCommGroup (Carrier c Λ) where
  add_assoc a b e := (add (add a.rep b.rep) e.rep).eq (add a.rep (add b.rep e.rep)) fun _ => add_assoc _ _ _
  zero_add a := (add zero a.rep).eq a.rep fun _ => zero_add _
  add_zero a := (add a.rep zero).eq a.rep fun _ => add_zero _
  neg_add_cancel a := (add (neg a.rep) a.rep).eq zero fun _ => neg_add_cancel _
  add_comm a b := (add a.rep b.rep).eq (add b.rep a.rep) fun _ => add_comm _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

scoped instance module : Module ℝ (Carrier c Λ) := .ofMinimalAxioms
  (fun r a b => (smul r (add a.rep b.rep)).eq (add (smul r a.rep) (smul r b.rep)) fun _ => smul_add _ _ _)
  (fun r s a => (smul (r + s) a.rep).eq (add (smul r a.rep) (smul s a.rep)) fun _ => add_smul _ _ _)
  (fun r s a => (smul (r * s) a.rep).eq (smul r (smul s a.rep)) fun _ => mul_smul _ _ _)
  (fun a => (smul 1 a.rep).eq a.rep fun _ => one_smul _ _)

scoped instance : NormedAddCommGroup (Carrier c Λ) where
  toMetricSpace := Ultra.metricSpace _ _
  toAddCommGroup := addCommGroup
  norm ξ := dist ξ 0
  dist_eq a b := tendsto_nhds_unique (a.rep.tendsto_dist b.rep) <|
    ((add (neg a.rep) b.rep).tendsto_dist zero).congr fun i => by
      rw [dist_zero_right, neg_add_eq_sub, dist_eq_norm']

theorem tendsto_norm (h : Rep x ξ) : Tendsto (fun i => ‖x i‖ / c.factor i) c.filter (𝓝 ‖ξ‖) := by
  simpa only [dist_zero_right] using h.tendsto_dist zero

theorem tendsto_size (h : Rep x ξ) : Tendsto (fun i => size (x i) / c.factor i) c.filter (𝓝 (val ξ)) :=
  h.tendsto_val fun _ => size_zero

scoped instance : NormedSpace ℝ (Carrier c Λ) where
  toModule := module
  norm_smul_le r a := le_of_tendsto_of_tendsto' (tendsto_norm (smul r a.rep))
    ((tendsto_norm a.rep).const_mul ‖r‖) fun i => by rw [norm_smul, mul_div_assoc]

scoped instance : IsOrderedAddMonoid (Carrier c Λ) where
  add_le_add_left a b le e := (add a.rep e.rep).le (add (b.rep.sup_of_le a.rep le) e.rep) fun _ =>
    add_le_add le_sup_right le_rfl

scoped instance : IsOrderedModule ℝ (Carrier c Λ) := .of_smul_nonneg fun r hr a ha =>
  zero.le (smul r (a.rep.sup_of_le zero ha)) fun _ => smul_nonneg hr le_sup_right

theorem exists_rep_of_norm_le {C : ℝ} (h : ∀ᶠ i in c.filter, ‖x i‖ ≤ C * c.factor i) :
    ∃ ξ : Carrier c Λ, Rep x ξ :=
  ⟨_, zero.bounded (tendsto_const_nhds (x := C)) (h.mono fun i h => by
    rwa [dist_zero_right, div_le_iff₀ (c.factor_pos i)])⟩

scoped instance : Nontrivial (Carrier c Λ) := by
  choose x nonneg eq using fun i => exists_size_eq (Λ i) (c.factor_pos i).le
  have one (i) : ‖x i‖ = 1 * c.factor i := by rw [norm_eq_size (nonneg i), eq, one_mul]
  obtain ⟨ξ, h⟩ := exists_rep_of_norm_le (c := c) (.of_forall fun i => (one i).le)
  exact ⟨ξ, 0, norm_ne_zero_iff.1 ((eq_of_tendsto_div (tendsto_norm h) (.of_forall one)).trans_ne one_ne_zero)⟩

variable (c Λ)

def space : DepthSpace where
  carrier := Carrier c Λ
  size' :=
    { toFun := val
      map_add' a b := tendsto_nhds_unique (tendsto_size (add a.rep b.rep)) <|
        ((tendsto_size a.rep).add (tendsto_size b.rep)).congr fun i => by rw [size_add, add_div]
      map_smul' r a := tendsto_nhds_unique (tendsto_size (smul r a.rep)) <|
        ((tendsto_size a.rep).const_mul r).congr fun i => by rw [size_smul, mul_div_assoc] }
  norm_eq' a := tendsto_nhds_unique (tendsto_norm a.rep) <|
    (tendsto_size (a.rep.sup (neg a.rep))).congr fun i => by rw [norm_eq_size_abs, abs]

def limit : c.DepthLimit Λ (space c Λ) where
  Lim x (ξ : Carrier c Λ) := Rep x ξ
  exists_lim := exists_rep_of_norm_le
  exists_family (ξ : Carrier c Λ) := ξ.exists_rep
  add := add
  smul := smul
  inf h k := Rep.inf h k
  tendsto_size := tendsto_size

end FontaineMazurTheory.Scales.UltraDepth
