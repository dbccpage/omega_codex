import Gln.Reciprocity.FontaineMazur.Ground.Limit.Scales

noncomputable section

open Filter Topology MetricLattice

namespace FontaineMazurTheory.Scales

variable {ι : Type} {X : ι → Type}

section Metric

variable [∀ i, PseudoMetricSpace (X i)] (c : Scales ι) (o : ∀ i, X i)

structure BoundedFamily where
  toFun : ∀ i, X i
  bounded : ∃ C, ∀ᶠ i in c.filter, dist (toFun i) (o i) / c.factor i ≤ C

theorem div_le_div_add_div {a b e : ℝ} (i : ι) (h : a ≤ b + e) :
    a / c.factor i ≤ b / c.factor i + e / c.factor i := by
  rw [← add_div]; exact div_le_div_of_nonneg_right h (c.factor_pos i).le

variable {c o} in
theorem BoundedFamily.exists_tendsto (x y : c.BoundedFamily o) :
    ∃ a, Tendsto (fun i => dist (x.1 i) (y.1 i) / c.factor i) c.filter (𝓝 a) := by
  obtain ⟨A, hA⟩ := x.2
  obtain ⟨B, hB⟩ := y.2
  refine c.exists_tendsto_of_abs_le (C := A + B) ?_
  filter_upwards [hA, hB] with i hA hB
  rw [abs_of_nonneg (div_nonneg dist_nonneg (c.factor_pos i).le)]
  exact (c.div_le_div_add_div i (dist_triangle_right _ _ _)).trans (add_le_add hA hB)

instance : PseudoMetricSpace (c.BoundedFamily o) where
  dist x y := (x.exists_tendsto y).choose
  dist_self x := tendsto_nhds_unique (x.exists_tendsto x).choose_spec (by simp)
  dist_comm x y := tendsto_nhds_unique (x.exists_tendsto y).choose_spec
    ((y.exists_tendsto x).choose_spec.congr fun i => by rw [dist_comm])
  dist_triangle x y z := le_of_tendsto_of_tendsto' (x.exists_tendsto z).choose_spec
    ((x.exists_tendsto y).choose_spec.add (y.exists_tendsto z).choose_spec)
    fun i => c.div_le_div_add_div i (dist_triangle _ _ _)

def Ultra : Type := SeparationQuotient (c.BoundedFamily o)

namespace Ultra

instance metricSpace : MetricSpace (c.Ultra o) :=
  inferInstanceAs (MetricSpace (SeparationQuotient (c.BoundedFamily o)))

def base : c.Ultra o := SeparationQuotient.mk (⟨o, 0, by simp⟩ : c.BoundedFamily o)

variable {c o} in
def Rep (x : ∀ i, X i) (ξ : c.Ultra o) : Prop :=
  ∃ h, ξ = SeparationQuotient.mk (⟨x, h⟩ : c.BoundedFamily o)

theorem rep_base : Rep o (base c o) := ⟨_, rfl⟩

def of (x : ∀ i, X i) : c.Ultra o := @Classical.epsilon _ ⟨base c o⟩ (Rep x)

variable {c o} {x y : ∀ i, X i} {ξ η : c.Ultra o}

theorem exists_rep (ξ : c.Ultra o) : ∃ x, Rep x ξ :=
  have ⟨x, h⟩ := SeparationQuotient.surjective_mk (X := c.BoundedFamily o) ξ
  ⟨x.1, x.2, h.symm⟩

def out (ξ : c.Ultra o) : ∀ i, X i := ξ.exists_rep.choose

theorem rep (ξ : c.Ultra o) : Rep ξ.out ξ := ξ.exists_rep.choose_spec

namespace Rep

theorem tendsto_dist (h : Rep x ξ) (k : Rep y η) :
    Tendsto (fun i => dist (x i) (y i) / c.factor i) c.filter (𝓝 (dist ξ η)) := by
  obtain ⟨hx, rfl⟩ := h
  obtain ⟨hy, rfl⟩ := k
  exact (BoundedFamily.exists_tendsto ⟨x, hx⟩ ⟨y, hy⟩).choose_spec

theorem tendsto_zero (h : Rep x ξ) (k : Rep y ξ) :
    Tendsto (fun i => dist (x i) (y i) / c.factor i) c.filter (𝓝 0) :=
  dist_self ξ ▸ h.tendsto_dist k

theorem eq_of_eventually (h : Rep x ξ) (k : Rep y η) (eq : ∀ᶠ i in c.filter, x i = y i) : ξ = η :=
  dist_eq_zero.1 (eq_of_tendsto_div (h.tendsto_dist k) (eq.mono fun i eq => by simp [eq]))

protected theorem eq (h : Rep x ξ) (k : Rep y η) (eq : ∀ i, x i = y i) : ξ = η :=
  h.eq_of_eventually k (.of_forall eq)

theorem bounded (h : Rep x ξ) {e : ι → ℝ} {a : ℝ} (he : Tendsto e c.filter (𝓝 a))
    (le : ∀ᶠ i in c.filter, dist (y i) (x i) / c.factor i ≤ e i) : Rep y (of c o y) := by
  obtain ⟨⟨C, hC⟩, -⟩ := h
  refine Classical.epsilon_spec (p := Rep y) ⟨_, ⟨a + 1 + C, ?_⟩, rfl⟩
  filter_upwards [hC, le, he.eventually_le_const (lt_add_one a)] with i h₁ h₂ h₃
  exact (c.div_le_div_add_div i (dist_triangle _ _ _)).trans (add_le_add (h₂.trans h₃) h₁)

theorem near (h : Rep x ξ) {e : ι → ℝ} {a : ℝ} (he : Tendsto e c.filter (𝓝 a)) (zero : a = 0)
    (le : ∀ᶠ i in c.filter, dist (y i) (x i) / c.factor i ≤ e i) : Rep y ξ := by
  have k := h.bounded he le
  rwa [dist_le_zero.1 ((le_of_tendsto_of_tendsto (k.tendsto_dist h) he le).trans zero.le)] at k

theorem map₂ (h : Rep x ξ) (k : Rep y η) (F : ∀ i, X i → X i → X i) (fix : ∀ i, F i (o i) (o i) = o i)
    (le : ∀ i a b a' b', dist (F i a a') (F i b b') ≤ dist a b + dist a' b') :
    Rep (fun i => F i (x i) (y i)) (of c o fun i => F i (ξ.out i) (η.out i)) := by
  have b := rep_base c o
  refine (b.bounded ((ξ.rep.tendsto_dist b).add (η.rep.tendsto_dist b)) (.of_forall fun i => ?_)).near
    ((h.tendsto_zero ξ.rep).add (k.tendsto_zero η.rep)) (add_zero 0)
    (.of_forall fun i => c.div_le_div_add_div i (le ..))
  exact c.div_le_div_add_div i (by simpa only [fix] using le i (ξ.out i) (o i) (η.out i) (o i))

end Rep

instance instCompleteSpace : CompleteSpace (c.Ultra o) := by
  refine Metric.complete_of_convergent_controlled_sequences (fun n => 1 / (n + 1))
    (fun _ => by positivity) fun u hu => ?_
  obtain ⟨N, large, hN⟩ := c.exists_diagonal fun n => (eventually_all_finset (Finset.Iic n)).2
    fun m hm => ((u n).rep.tendsto_dist (u m).rep).eventually_le_const
      (hu m n m (Finset.mem_Iic.1 hm) le_rfl)
  have near (m : ℕ) : ∀ᶠ i in c.filter,
      dist ((u (N i)).out i) ((u m).out i) / c.factor i ≤ 1 / (m + 1) := by
    filter_upwards [hN, large.eventually_ge_atTop m] with i h le using h m (Finset.mem_Iic.2 le)
  have h := (u 0).rep.bounded tendsto_const_nhds (near 0)
  exact ⟨_, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun m => (dist_comm _ _).trans_le (le_of_tendsto (h.tendsto_dist (u m).rep) (near m)))
    tendsto_one_div_add_atTop_nhds_zero_nat)⟩

end Ultra

end Metric

namespace Ultra

variable [∀ i, Lattice (X i)] [∀ i, MetricLattice (X i)] {c : Scales ι} {o x y : ∀ i, X i}
  {ξ η : c.Ultra o}

theorem exists_lattice (c : Scales ι) (o : ∀ i, X i) : ∃ _ : Lattice (c.Ultra o),
    ∀ {x y} {ξ η : c.Ultra o}, Rep x ξ → Rep y η →
      Rep (fun i => x i ⊔ y i) (ξ ⊔ η) ∧ Rep (fun i => x i ⊓ y i) (ξ ⊓ η) := by
  let : Max (c.Ultra o) := ⟨fun ξ η => of c o fun i => ξ.out i ⊔ η.out i⟩
  let : Min (c.Ultra o) := ⟨fun ξ η => of c o fun i => ξ.out i ⊓ η.out i⟩
  have sup {x y} {ξ η : c.Ultra o} (h : Rep x ξ) (k : Rep y η) : Rep (fun i => x i ⊔ y i) (ξ ⊔ η) :=
    h.map₂ k (fun _ => max) (fun _ => sup_idem _) fun _ => dist_sup_sup_le_add
  have inf {x y} {ξ η : c.Ultra o} (h : Rep x ξ) (k : Rep y η) : Rep (fun i => x i ⊓ y i) (ξ ⊓ η) :=
    h.map₂ k (fun _ => min) (fun _ => inf_idem _) fun _ => dist_inf_inf_le_add
  exact ⟨Lattice.mk'
    (fun a b => (sup a.rep b.rep).eq (sup b.rep a.rep) fun _ => sup_comm _ _)
    (fun a b e => (sup (sup a.rep b.rep) e.rep).eq (sup a.rep (sup b.rep e.rep)) fun _ => sup_assoc _ _ _)
    (fun a b => (inf a.rep b.rep).eq (inf b.rep a.rep) fun _ => inf_comm _ _)
    (fun a b e => (inf (inf a.rep b.rep) e.rep).eq (inf a.rep (inf b.rep e.rep)) fun _ => inf_assoc _ _ _)
    (fun a b => (sup a.rep (inf a.rep b.rep)).eq a.rep fun _ => sup_inf_self)
    (fun a b => (inf a.rep (sup a.rep b.rep)).eq a.rep fun _ => inf_sup_self),
    fun h k => ⟨sup h k, inf h k⟩⟩

instance : Lattice (c.Ultra o) := (exists_lattice c o).choose

protected theorem Rep.sup (h : Rep x ξ) (k : Rep y η) : Rep (fun i => x i ⊔ y i) (ξ ⊔ η) :=
  ((exists_lattice c o).choose_spec h k).1

protected theorem Rep.inf (h : Rep x ξ) (k : Rep y η) : Rep (fun i => x i ⊓ y i) (ξ ⊓ η) :=
  ((exists_lattice c o).choose_spec h k).2

theorem Rep.sup_of_le (h : Rep x ξ) (k : Rep y η) (le : η ≤ ξ) : Rep (fun i => x i ⊔ y i) ξ :=
  sup_eq_left.2 le ▸ h.sup k

theorem Rep.inf_of_le (h : Rep x ξ) (k : Rep y η) (le : ξ ≤ η) : Rep (fun i => x i ⊓ y i) ξ :=
  inf_eq_left.2 le ▸ h.inf k

theorem Rep.le_of_eventually (h : Rep x ξ) (k : Rep y η) (le : ∀ᶠ i in c.filter, x i ≤ y i) : ξ ≤ η :=
  inf_eq_left.1 ((h.inf k).eq_of_eventually h (le.mono fun _ => inf_eq_left.2))

protected theorem Rep.le (h : Rep x ξ) (k : Rep y η) (le : ∀ i, x i ≤ y i) : ξ ≤ η :=
  h.le_of_eventually k (.of_forall le)

def value (ξ : c.Ultra o) : ℝ := dist (base c o) (ξ ⊔ base c o) - dist (ξ ⊓ base c o) (base c o)

theorem Rep.tendsto_value (h : Rep x ξ) :
    Tendsto (fun i => (val (x i) - val (o i)) / c.factor i) c.filter (𝓝 ξ.value) := by
  have b := rep_base c o
  refine ((b.tendsto_dist (h.sup b)).sub ((h.inf b).tendsto_dist b)).congr fun i => ?_
  rw [dist_of_le le_sup_right, dist_of_le inf_le_right]
  linear_combination val_sup_add_val_inf (x i) (o i) / c.factor i

theorem dist_eq_value (a b : c.Ultra o) : dist a b = (a ⊔ b).value - (a ⊓ b).value :=
  tendsto_nhds_unique (a.rep.tendsto_dist b.rep) <|
    ((a.rep.sup b.rep).tendsto_value.sub (a.rep.inf b.rep).tendsto_value).congr fun i => by
      rw [MetricLattice.dist_eq]; ring

instance : MetricLattice (c.Ultra o) where
  toMetricSpace := metricSpace c o
  val := value
  val_sup_add_val_inf a b :=
    tendsto_nhds_unique ((a.rep.sup b.rep).tendsto_value.add (a.rep.inf b.rep).tendsto_value) <|
      (a.rep.tendsto_value.add b.rep.tendsto_value).congr fun i => by
        linear_combination -val_sup_add_val_inf (a.out i) (b.out i) / c.factor i
  dist_eq := dist_eq_value

theorem Rep.tendsto_val (h : Rep x ξ) (zero : ∀ i, val (o i) = 0) :
    Tendsto (fun i => val (x i) / c.factor i) c.filter (𝓝 (val ξ)) :=
  h.tendsto_value.congr fun i => by rw [zero, sub_zero]

theorem Rep.tendsto_relVal (h : Rep x ξ) (k : Rep y η) :
    Tendsto (fun i => relVal (x i) (y i) / c.factor i) c.filter (𝓝 (relVal ξ η)) := by
  simpa only [relVal_eq_dist] using (h.inf k).tendsto_dist h

@[simp] theorem val_base : val (base c o) = 0 := show value _ = 0 by simp [value]

end Ultra

end FontaineMazurTheory.Scales
