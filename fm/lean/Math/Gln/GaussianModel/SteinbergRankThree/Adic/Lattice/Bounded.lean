import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.Defs
import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.Length
import Gln.GaussianModel.SteinbergRankThree.Adic.Ordinary

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass Half Half.Coef Filter Matrix

variable [Datum] {𝕜 : Coef} {σ : Scale} {l m n : σ → Type} {X Y Z : ∀ i, Submodule 𝕜.int (n i → Cl)} {a b : ∀ i, Matrix (m i) (n i) Cl} {c : σ → Cl}

theorem Half.Coef.exists_norm_le (𝕜 : Coef) {ε : ℝ} (p : 0 < ε) : ∃ c ∈ 𝕜, c ≠ 0 ∧ ‖c‖ ≤ ε :=
  let ⟨c, z, h⟩ := NormedField.exists_norm_lt ℚ_[ℓ] p
  ⟨_, 𝕜.algebraMap_mem c, by simpa using z, (norm_algebraMap' Cl c).trans_le h.le⟩

theorem Half.Coef.exists_le_norm (𝕜 : Coef) (r : ℝ) : ∃ c ∈ 𝕜, c ≠ 0 ∧ r ≤ ‖c‖ :=
  let ⟨c, h⟩ := NormedField.exists_lt_norm ℚ_[ℓ] (max r 0)
  ⟨_, 𝕜.algebraMap_mem c, by simpa using (max_lt_iff.1 h).2, (max_lt_iff.1 h).1.le.trans (norm_algebraMap' Cl c).ge⟩

@[fun_prop] theorem OrdScalar.pow_N (c : Cl) : OrdScalar fun i : σ => c ^ σ.N i := by
  simpa using OrdScalar.zpow c (n := fun i => σ.N i) 1 (by simp)

omit [Datum] in
private theorem exp_mul_N (C : ℝ) (i : σ) : Real.exp (C * σ.N i) = Real.exp C ^ σ.N i := by rw [mul_comm, Real.exp_nat_mul]

variable (𝕜) in
structure OrdOver (a : ∀ i, Matrix (m i) (n i) Cl) : Prop where
  bounded : Adic.Bounded a
  coef : ∀ᶠ i in σ.𝒰, ∀ u v, a i u v ∈ 𝕜

namespace OrdOver

theorem ordinary (h : OrdOver 𝕜 a) : Ordinary a := ⟨h.1, 𝕜, h.2⟩

theorem _root_.SteinbergRankThree.Ordinary.eventually_over (h : Ordinary a) : ∀ᶠ 𝕜 : Coef in atTop, OrdOver 𝕜 a := h.eventually_coef.mono fun _ k => ⟨h.1, k⟩

theorem of_int (h : ∀ᶠ i in σ.𝒰, Entries 𝕜.int (a i)) : OrdOver 𝕜 a :=
  ⟨⟨0, h.mono fun _ h => by simpa using h.norm_le⟩, h.mono fun _ => Entries.coef⟩

theorem one [∀ i, DecidableEq (n i)] : OrdOver 𝕜 fun i => (1 : Matrix (n i) (n i) Cl) := of_int (.of_forall fun _ => .one)

theorem add (h : OrdOver 𝕜 a) (k : OrdOver 𝕜 b) : OrdOver 𝕜 fun i => a i + b i := ⟨h.1.add k.1, k.2.mp (h.2.mono fun _ => Entries.add)⟩

theorem sub (h : OrdOver 𝕜 a) (k : OrdOver 𝕜 b) : OrdOver 𝕜 fun i => a i - b i := ⟨h.1.sub k.1, k.2.mp (h.2.mono fun _ => Entries.sub)⟩

theorem mul [∀ i, Fintype (n i)] {b : ∀ i, Matrix (n i) (l i) Cl} (h : OrdOver 𝕜 a) (k : OrdOver 𝕜 b) : OrdOver 𝕜 fun i => a i * b i :=
  ⟨h.1.mul k.1, k.2.mp (h.2.mono fun _ => Entries.mul)⟩

theorem transpose (h : OrdOver 𝕜 a) : OrdOver 𝕜 fun i => (a i)ᵀ := ⟨h.1.transpose, h.2.mono fun _ => Entries.transpose⟩

theorem smul (h : OrdOver 𝕜 a) (o : OrdScalar c) (k : ∀ i, c i ∈ 𝕜) : OrdOver 𝕜 fun i => c i • a i :=
  ⟨(h.ordinary.smul o).1, h.2.mono fun i h => Entries.smul h (k i)⟩

open scoped Kronecker in
theorem kronecker {l' : σ → Type} {b : ∀ i, Matrix (l i) (l' i) Cl} (h : OrdOver 𝕜 a) (k : OrdOver 𝕜 b) : OrdOver 𝕜 fun i => a i ⊗ₖ b i :=
  ⟨h.1.kronecker k.1, k.2.mp (h.2.mono fun _ h k _ _ => mul_mem (h ..) (k ..))⟩

end OrdOver

theorem IsOrdLat.mono (h : IsOrdLat Y) (l : ∀ᶠ i in σ.𝒰, Z i ≤ Y i) : IsOrdLat Z :=
  ⟨h.1.imp fun _ h => l.mp (h.mono fun _ h l v m => h v (l m)), l.mp (h.2.mono fun _ h l v m => h v (l m))⟩

theorem IsOrdLat.inf (h : IsOrdLat Y) (Z : ∀ i, Submodule 𝕜.int (n i → Cl)) : IsOrdLat fun i => Y i ⊓ Z i := h.mono (by simp)

theorem isOrdLat_cube (h : OrdScalar c := by fun_prop) : IsOrdLat fun i => 𝕜.cube (n i) (c i) :=
  ⟨h.1.imp fun _ h => h.mono fun _ h _ m u => (m u).2.trans h, .of_forall fun _ _ m u => (m u).1⟩

theorem IsOrdLat.exists_cube (h : IsOrdLat Y) (B : ℝ := 0) : ∃ r ∈ 𝕜, r ≠ 0 ∧ B ≤ ‖r‖ ∧ ∀ᶠ i in σ.𝒰, Y i ≤ 𝕜.cube _ (r ^ σ.N i) := by
  obtain ⟨C, b⟩ := h.1
  obtain ⟨r, k, z, l⟩ := 𝕜.exists_le_norm (max B (Real.exp C))
  refine ⟨r, k, z, le_of_max_le_left l, b.mp (h.2.mono fun i h b v m u => ⟨h v m u, ?_⟩)⟩
  grw [b v m u, exp_mul_N, norm_pow, le_of_max_le_right l]

theorem isOrdLat_columns : (IsOrdLat fun i => 𝕜.columns (a i)) ↔ OrdOver 𝕜 a := by
  refine ⟨fun h => ⟨h.1.imp fun _ h => h.mono fun _ h u v => h _ (col_mem _ v) u, h.2.mono fun _ h u v => h _ (col_mem _ v) u⟩, fun ⟨⟨C, b⟩, h⟩ => ?_⟩
  obtain ⟨r, -, -, l⟩ := 𝕜.exists_le_norm (Real.exp C)
  refine (isOrdLat_cube (.pow_N r)).mono (b.mp (h.mono fun i h b => columns_le_cube.2 fun u v => ⟨h u v, ?_⟩))
  grw [b, exp_mul_N, norm_pow, l]

theorem IsOrdLat.over {a : ∀ i, Matrix (n i) (m i) Cl} (y : IsOrdLat Y) (l : ∀ᶠ i in σ.𝒰, 𝕜.columns (a i) ≤ Y i) : OrdOver 𝕜 a :=
  isOrdLat_columns.1 (y.mono l)

theorem IsFull.mono (h : IsFull Z) (l : ∀ᶠ i in σ.𝒰, Z i ≤ Y i) : IsFull Y := h.imp fun _ h => l.mp (h.mono fun _ h l v k b => l (h v k b))

theorem isFull_cube (z : ∀ i, c i ≠ 0) (h : OrdScalar fun i => (c i)⁻¹ := by fun_prop) : IsFull fun i => 𝕜.cube (n i) (c i) :=
  let ⟨C, b⟩ := h.1
  ⟨-C, b.mono fun i b v k l u => ⟨k u, (l u).trans (by rwa [neg_mul, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (norm_pos_iff.2 (z i)), ← norm_inv])⟩⟩

theorem isFull_pow {δ : Cl} (z : δ ≠ 0) : IsFull fun i => 𝕜.cube (n i) (δ ^ σ.N i) :=
  isFull_cube (by simp [z]) (by simpa using OrdScalar.pow_N δ⁻¹)

theorem IsFull.exists_cube (h : IsFull Z) : ∃ δ ∈ 𝕜, δ ≠ 0 ∧ ∀ᶠ i in σ.𝒰, 𝕜.cube _ (δ ^ σ.N i) ≤ Z i := by
  obtain ⟨C, h⟩ := h
  obtain ⟨δ, k, z, l⟩ := 𝕜.exists_norm_le (Real.exp_pos C)
  exact ⟨δ, k, z, h.mono fun i h v m => h v (fun u => (m u).1) fun u => by grw [(m u).2, exp_mul_N, norm_pow, l]⟩

theorem IsFull.inf : IsFull Y → IsFull Z → IsFull fun i => Y i ⊓ Z i
  | ⟨C, y⟩, ⟨D, z⟩ => ⟨min C D, z.mp (y.mono fun i y z v k b =>
    ⟨y v k fun u => by grw [b, min_le_left], z v k fun u => by grw [b, min_le_right]⟩)⟩

theorem DiscreteMod.mono (d : DiscreteMod Y Z) (l : ∀ᶠ i in σ.𝒰, X i ≤ Y i ⊔ Z i) : DiscreteMod X Z :=
  d.imp fun _ d => l.mp (d.mono fun _ d l v m => d v (sup_le l le_sup_right m))

theorem DiscreteMod.exists_cube (d : DiscreteMod Y Z) :
    ∃ δ ∈ 𝕜.int, δ ≠ 0 ∧ ∀ᶠ i in σ.𝒰, Y i ⊓ (Z i ⊔ 𝕜.cube _ (δ ^ σ.N i)) ≤ Z i := by
  obtain ⟨C, h⟩ := d
  obtain ⟨δ, k, z, l⟩ := 𝕜.exists_norm_le (lt_min one_pos (Real.exp_pos C))
  rw [le_min_iff] at l
  refine ⟨δ, ⟨k, l.1⟩, z, h.mono fun i h => ?_⟩
  grw [le_sup_left (a := Y i) (b := Z i), inf_comm, sup_inf_assoc_of_le _ le_sup_right]
  exact sup_le le_rfl fun v m => h v m.2 fun u => by grw [(m.1 u).2, exp_mul_N, norm_pow, l.2]

theorem DiscreteMod.exists_smul (d : DiscreteMod Y Z) (y : IsOrdLat Y) : ∃ C : ℕ, ∀ᶠ i in σ.𝒰, ∀ v ∈ Y i, (ℓ : 𝕜.int) ^ (C * σ.N i) • v ∈ Z i := by
  obtain ⟨δ, -, z, h⟩ := d.exists_cube
  obtain ⟨r, -, z', -, b⟩ := y.exists_cube
  obtain ⟨C, l⟩ := exists_pow_lt_of_lt_one (x := ‖δ‖ / ‖r‖) (y := ‖(ℓ : Cl)‖) (by positivity)
    (norm_ell ▸ inv_lt_one_of_one_lt₀ (by exact_mod_cast one_lt_ell))
  refine ⟨C, b.mp (h.mono fun i h b v m => h ⟨(Y i).smul_mem _ m, Submodule.mem_sup_right fun u => ⟨mul_mem (_ : 𝕜.int).2.1 (b m u).1, ?_⟩⟩)⟩
  change ‖(ℓ : Cl) ^ (C * σ.N i) * v u‖ ≤ _
  grw [norm_mul, (b m u).2, norm_pow, norm_pow, norm_pow, pow_mul, l, ← mul_pow, div_mul_cancel₀ _ (by simpa)]

variable [∀ i, Fintype (n i)]

theorem DiscreteMod.finite (d : DiscreteMod Y Z) (y : IsOrdLat Y) : ∀ᶠ i in σ.𝒰, FiniteMod (Y i) (Z i) :=
  let ⟨_, h⟩ := d.exists_smul y
  let ⟨_, k, _, _, b⟩ := y.exists_cube
  h.mp (b.mono fun _ b => .of_smul b (pow_mem k _) (by simp [(Fact.out : ℓ.Prime).ne_zero]))

theorem IsOrdLat.exists_columns (y : IsOrdLat Y) : ∃ a : ∀ i, Matrix (n i) (n i) Cl, OrdOver 𝕜 a ∧ ∀ᶠ i in σ.𝒰, 𝕜.columns (a i) = Y i := by
  obtain ⟨r, k, -, -, b⟩ := y.exists_cube
  obtain ⟨a, e⟩ := skolem.1 (b.mono fun _ b => Coef.exists_columns b (pow_mem k _))
  exact ⟨a, y.over (e.mono fun _ => le_of_eq), e⟩

theorem IsOrdLat.sup (y : IsOrdLat Y) (z : IsOrdLat Z) : IsOrdLat fun i => Y i ⊔ Z i := by
  obtain ⟨r, -, -, -, y⟩ := y.exists_cube
  obtain ⟨s, -, -, l, z⟩ := z.exists_cube ‖r‖
  exact (isOrdLat_cube (.pow_N s)).mono (z.mp (y.mono fun _ y => sup_le (y.trans (cube_mono (by grw [norm_pow, norm_pow, l])))))

theorem IsOrdLat.map (y : IsOrdLat Y) (h : OrdOver 𝕜 a) : IsOrdLat fun i => (Y i).map (𝕜.lin (a i)) :=
  let ⟨_, o, e⟩ := y.exists_columns
  (isOrdLat_columns.2 (h.mul o)).mono (e.mono fun _ e => by simp [← e])

theorem IsOrdLat.exists_basis [∀ i, DecidableEq (n i)] (y : IsOrdLat Y) (f : IsFull Y) : ∃ a b : ∀ i, Matrix (n i) (n i) Cl, OrdOver 𝕜 a ∧ OrdOver 𝕜 b ∧
    ∀ᶠ i in σ.𝒰, 𝕜.columns (a i) = Y i ∧ a i * b i = 1 := by
  obtain ⟨a, o, e⟩ := y.exists_columns
  obtain ⟨δ, k, z, f⟩ := f.exists_cube
  obtain ⟨b, h⟩ := skolem.1 (f.mp (e.mono fun _ e f => exists_inverse (f.trans e.ge) (pow_mem k _) (pow_ne_zero _ z)))
  exact ⟨a, b, o, (isOrdLat_cube (.pow_N δ⁻¹)).over (h.mono fun _ h => by simpa using h.1), e.and (h.mono fun _ h => h.2)⟩

theorem IsFull.discreteMod (f : IsFull Z) (y : IsOrdLat Y) (z : IsOrdLat Z) : DiscreteMod Y Z :=
  f.imp fun _ f => (y.sup z).2.mp (f.mono fun _ f k v m => f v (k v m))

theorem IsOrdLat.exists_lift {W : ∀ i, Submodule 𝕜.int (m i → Cl)} {V : σ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module 𝕜.int (V i)]
    (y : IsOrdLat Y) (f : IsFull Y) (w : IsOrdLat W) (φ : ∀ i, Y i →ₗ[𝕜.int] V i) (ψ : ∀ i, W i →ₗ[𝕜.int] V i)
    (h : ∀ᶠ i in σ.𝒰, LinearMap.range (φ i) ≤ LinearMap.range (ψ i)) :
    ∃ a : ∀ i, Matrix (m i) (n i) Cl, OrdOver 𝕜 a ∧ ∀ᶠ i in σ.𝒰, ∀ v : Y i, ∃ x : W i, a i *ᵥ v = x ∧ ψ i x = φ i v := by
  classical
  obtain ⟨a, b, -, o, e⟩ := y.exists_basis f
  have : ∀ᶠ i in σ.𝒰, ∃ c : Matrix (m i) (n i) Cl, 𝕜.columns c ≤ W i ∧ ∀ v : Y i, ∃ x : W i, (c * b i) *ᵥ v = x ∧ ψ i x = φ i v := by
    filter_upwards [h, e] with i h ⟨e, one⟩
    choose c k using fun u => h ⟨⟨_, e ▸ col_mem (a i) u⟩, rfl⟩
    refine ⟨of fun u v => (c v).1 u, columns_le.2 fun u => (c u).2, fun v => ?_⟩
    obtain ⟨x, s⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (e.ge v.2)
    refine ⟨∑ u, x u • c u, ?_, ?_⟩
    · rw [← s, sum_smul_col, mulVec_mulVec, Matrix.mul_assoc, mul_eq_one_comm.1 one, Matrix.mul_one, ← sum_smul_col, Submodule.coe_sum]; rfl
    · simp only [map_sum, map_smul, k]; simp only [← map_smul, ← map_sum]; exact congrArg _ (Subtype.ext (by simpa using s))
  obtain ⟨c, k⟩ := skolem.1 this
  exact ⟨_, (w.over (k.mono fun _ k => k.1)).mul o, k.mono fun _ k => k.2⟩

end SteinbergRankThree
