import Gln.GaussianModel.Ramanujan.Automorphic.BoundedForms.Convolution

noncomputable section
namespace RamanujanBound.Cusp.Bounded
open NumberField MeasureTheory Measure GaussianFoundations.Ideles RamanujanBound.Statement Matrix Topology Filter Function
open scoped Pointwise Classical Nat
variable {n N : ℕ} {E : Type} [Field E] [NumberField E] {f : GA n E → ℝ} {r : ℝ}

theorem exists_scale {Z : Set (Adele E)} (c : IsCompact Z) (ne : N ≠ 0) :
    ∃ M ≠ 0, ∃ B > 0, ∀ z ∈ Z, ∀ r, ∀ x ∈ small E M r, z * x ∈ small E N (B * r) := by
  obtain ⟨D, h⟩ := c.elim_directed_cover (fun D : ℕ+ => {z : Adele E | (D : ℕ) * z ∈ GaussianFoundations.Ideles.integral E})
    (fun _ => isOpen_integral.preimage (by fun_prop))
    (fun z _ => have ⟨D, n, m⟩ := exists_nat_mul_integral z; Set.mem_iUnion.2 ⟨⟨D, n.bot_lt⟩, m⟩)
    fun a b => ⟨a * b, fun _ h => by simpa [mul_assoc, mul_comm a b] using mul_mem (natCast_mem (GaussianFoundations.Ideles.integral E) b) h,
      fun _ h => by simpa [mul_assoc] using mul_mem (natCast_mem (GaussianFoundations.Ideles.integral E) a) h⟩
  obtain ⟨B, p, l⟩ := (c.image continuous_arch).isBounded.exists_pos_norm_le
  refine ⟨D * N, by positivity, B, p, fun z m r x s => ⟨?_, fun v => ?_⟩⟩
  · rw [map_mul]; exact norm_mul_le_of_le (l _ ⟨z, m, rfl⟩) s.1
  · have := mem_integral.1 (h m) v
    rw [map_mul, map_natCast, norm_mul, mul_comm] at this
    grw [map_mul, norm_mul, mem_multiples.1 s.2 v, Nat.cast_mul, norm_mul, ← mul_assoc, this, one_mul]

def size (N : ℕ) : AddGroupSeminorm (Adele E) where
  toFun z := if z ∈ multiples E N then min 1 ‖arch z‖ else 1
  map_zero' := by simp
  neg' := by simp
  add_le' x y := by
    have := norm_add_le (arch x) (arch y)
    have := norm_nonneg (arch x)
    have := norm_nonneg (arch y)
    have := (multiples E N).add_mem (x := x) (y := y)
    rw [map_add]
    generalize ‖arch x + arch y‖ = a, ‖arch x‖ = b, ‖arch y‖ = c, x + y = z at *
    grind

theorem size_apply (z : Adele E) : size N z = if z ∈ multiples E N then min 1 ‖arch z‖ else 1 := rfl

theorem size_le {z : Adele E} (m : z ∈ small E N r) : size N z ≤ r := by simp [size_apply, m.1, m.2]

theorem mem_small_of_size {z : Adele E} (l : size N z < (N : ℝ)⁻¹) : z ∈ small E N (N : ℝ)⁻¹ := by
  have := (N.cast_inv_le_one (α := ℝ)).not_gt
  rw [size_apply] at l
  split_ifs at l with m
  exacts [⟨((min_lt_iff.1 l).resolve_left this).le, m⟩, (this l).elim]

def matrixSize (N : ℕ) : AddGroupSeminorm (Matrix (Fin n) (Fin n) (Adele E)) where
  toFun X := ∑ p : Fin n × Fin n, size N (X p.1 p.2)
  map_zero' := by simp
  neg' := by simp
  add_le' _ _ := (Finset.sum_le_sum fun _ _ => map_add_le_add ..).trans_eq Finset.sum_add_distrib

theorem continuous_matrixSize (ne : N ≠ 0) : Continuous (matrixSize (n := n) (E := E) N) := by
  have : Continuous (size (E := E) N) :=
    .if (fun z m => (((IsClopen.frontier_eq ⟨isClosed_multiples, isOpen_multiples ne⟩).subset m)).elim) (by fun_prop) continuous_const
  exact continuous_finsetSum _ fun p _ => this.comp (continuous_id.matrix_elem p.1 p.2)

theorem matrixSize_mul_le {S : Set (GA n E)} (c : IsCompact S) (ne : N ≠ 0) : ∃ M ≠ 0, ∃ L ≥ 0, ∀ a ∈ S, ∀ b ∈ S, ∀ r,
    ∀ X : Matrix (Fin n) (Fin n) (Adele E), (∀ i j, X i j ∈ small E M r) → matrixSize N (a.1 * X * b.1) ≤ L * r := by
  obtain ⟨M, ne, B, p, h⟩ := exists_scale (isCompact_iUnion fun p : (Fin n × Fin n) × Fin n × Fin n =>
    (c.image (Units.continuous_val.matrix_elem p.1.1 p.2.2)).mul (c.image (Units.continuous_val.matrix_elem p.2.1 p.1.2))) ne
  refine ⟨M, ne, n ^ 4 * B, by positivity, fun a k b l r X m => ?_⟩
  refine (Finset.sum_le_sum (g := fun _ => ∑ _ : Fin n × Fin n, B * r) fun p _ => ?_).trans_eq (by simp; ring)
  simp only [mul_apply, Finset.sum_mul, ← Fintype.sum_prod_type']
  refine (Finset.le_sum_of_subadditive (size N) (map_zero _).le (map_add_le_add _) _ _).trans (Finset.sum_le_sum fun q _ => size_le ?_)
  rw [mul_right_comm]
  exact h _ (Set.mem_iUnion.2 ⟨(p, q), Set.mul_mem_mul ⟨a, k, rfl⟩ ⟨b, l, rfl⟩⟩) r _ (m ..)

def gauge (N : ℕ) (g : GA n E) : ℝ := matrixSize N (g.1 - 1) + matrixSize N (g⁻¹.1 - 1)

theorem size_le_matrixSize (X : Matrix (Fin n) (Fin n) (Adele E)) (p : Fin n × Fin n) : size N (X p.1 p.2) ≤ matrixSize N X := by
  change _ ≤ ∑ p : Fin n × Fin n, size N (X p.1 p.2)
  generalize size (E := E) N = s
  exact Finset.single_le_sum (f := fun p : Fin n × Fin n => s (X p.1 p.2)) (fun _ _ => apply_nonneg s _) (Finset.mem_univ p)

theorem tendsto_one {X : ℕ → Matrix (Fin n) (Fin n) (Adele E)} (l : ∀ k, matrixSize k ! (X k - 1) < (k ! : ℝ)⁻¹) : Tendsto X atTop (𝓝 1) := by
  refine tendsto_sub_nhds_zero_iff.1 (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_)
  rw [Matrix.zero_apply, hasBasis_small.tendsto_right_iff]
  intro N ne
  filter_upwards [eventually_ge_atTop N] with k le
  have := mem_small_of_size ((size_le_matrixSize (X k - 1) (i, j)).trans_lt (l k))
  exact small_mono (Nat.dvd_factorial ne.bot_lt le) (by gcongr; exact le.trans k.self_le_factorial) this

theorem exists_gauge {V : Set (GA n E)} (m : V ∈ 𝓝 1) : ∃ N : ℕ, N ≠ 0 ∧ ∀ g, gauge N g < (N : ℝ)⁻¹ → g ∈ V := by
  by_contra! h
  choose g l o using fun k : ℕ => h k ! k.factorial_ne_zero
  have a := tendsto_one fun k => (le_add_of_nonneg_right (apply_nonneg ..)).trans_lt (l k)
  have b := tendsto_one fun k => (le_add_of_nonneg_left (apply_nonneg ..)).trans_lt (l k)
  have : Tendsto g atTop (𝓝 1) := Units.isInducing_embedProduct.tendsto_nhds_iff.2 (a.prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp b))
  exact (this.eventually_mem m).exists.elim o

def IsLip (f : GA n E → ℝ) : Prop := ∀ C, IsCompact C → ∃ M ≠ 0, ∃ L, ∀ r ≥ 0, ∀ k (x : Fin n → Fin n → Adele E), (∀ i j, x i j ∈ small E M r) →
  ∀ c ∈ C, ∀ h, f (c⁻¹ * h) - f (c⁻¹ * (unipotent k x * h)) ≤ L * r

theorem unipotent_inv {k} (x : Fin n → Fin n → Adele E) : (unipotent k x)⁻¹ = unipotent k (-x) :=
  inv_eq_of_mul_eq_one_right (by rw [← unipotent_add, add_neg_cancel, unipotent_zero])

theorem exists_lip {V : Set (GA n E)} (m : V ∈ 𝓝 1) : ∃ f, IsBump V f ∧ IsLip f := by
  obtain ⟨W, m, sub, w⟩ := local_compact_nhds m
  obtain ⟨N, ne, mem⟩ := exists_gauge m
  let f (g : GA n E) := max ((N : ℝ)⁻¹ - gauge N g) 0
  have supp (g) (h : f g ≠ 0) : g ∈ W := mem g (by simpa [f] using h)
  have := continuous_matrixSize (n := n) (E := E) ne
  have k : IsKernel f := ⟨by unfold f gauge; fun_prop, .intro w fun g => not_imp_comm.1 (supp g)⟩
  have pos : 0 ≤ f := fun _ => le_max_right ..
  refine ⟨_, k.isBump pos (by simpa [f, gauge]) fun g h => sub (supp g h), fun C c => ?_⟩
  obtain ⟨M, ne, L, p, l⟩ := matrixSize_mul_le ((c.union (c.mul w)).union (c.union (c.mul w)).inv) ne
  refine ⟨M, ne, (∫ h, f h ∂haar)⁻¹ * (2 * L), fun r q k x s c m h => ?_⟩
  rw [← mul_sub, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (integral_nonneg pos))
  by_cases z : f (c⁻¹ * h) = 0
  · exact (sub_nonpos.2 (z.trans_le (pos _))).trans (by positivity)
  have o : h ∈ C * W := ⟨c, m, _, supp _ z, mul_inv_cancel_left ..⟩
  have t (x : Fin n → Fin n → Adele E) (s : ∀ i j, x i j ∈ small E M r) (i j) : ((unipotent k x).1 - 1) i j ∈ small E M r := by
    rw [Matrix.sub_apply, unipotent_apply, one_apply, add_sub_cancel_left]
    split_ifs
    exacts [s i j, ⟨by simpa, zero_mem _⟩]
  have a : matrixSize N ((c⁻¹ * (unipotent k x * h)).1 - 1) ≤ matrixSize N ((c⁻¹ * h).1 - 1) + L * r := by
    grw [← l c⁻¹ (by simp [m]) h (.inl (.inr o)) r _ (t x s), ← map_add_le_add]
    exact (congrArg _ (by simp only [Units.val_mul]; noncomm_ring)).le
  have b : matrixSize N ((c⁻¹ * (unipotent k x * h))⁻¹.1 - 1) ≤ matrixSize N ((c⁻¹ * h)⁻¹.1 - 1) + L * r := by
    grw [← l h⁻¹ (.inr (Set.inv_mem_inv.2 (.inr o))) c (.inl (.inl m)) r _ (t (-x) (by simpa)), ← map_add_le_add]
    exact (congrArg _ (by simp only [_root_.mul_inv_rev, inv_inv, unipotent_inv, Units.val_mul]; noncomm_ring)).le
  refine (max_sub_max_le_max ..).trans (max_le ?_ (by rw [sub_self]; positivity))
  unfold gauge; linarith

end RamanujanBound.Cusp.Bounded
