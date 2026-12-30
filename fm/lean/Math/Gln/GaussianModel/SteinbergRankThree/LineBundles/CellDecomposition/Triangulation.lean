import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.FineSets

noncomputable section

namespace SteinbergRankThree.Bundles

open Half Lam Set Filter MeasureTheory Function

variable [Datum] {P Γ H : Type} [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Γ H]
  {P' Γ' : Type} [Leaf P'] [Group Γ'] [MulAction Γ' P']

variable (P Γ) in
structure Mesh (V : Type) [MulAction Γ V] where
  depth : ℕ
  depth_pos : 0 < depth
  hat : V → P → ℝ
  nonneg (v z) : 0 ≤ hat v z
  hat_smul (γ : Γ) (v z) : hat (γ • v) (γ • z) = hat v z
  finite (R) : {v | ∃ z ∈ region P R, 0 < hat v z}.Finite
  bounded (v) : ∃ R, ∀ z, 0 < hat v z → z ∈ region P R
  sum (z) : ∑ᶠ v, hat v z = depth
  exists_pos (v) : ∃ z, 0 < hat v z
  trop (v) : IsTrop (hat v)

namespace Mesh

attribute [simp] hat_smul

variable {V V' : Type} [MulAction Γ V] [MulAction Γ' V'] (M : Mesh P Γ V) {a b : V → ℝ} {u v w : V} {z : P} {A B : Set P}

theorem pos_iff : 0 < M.hat v z ↔ M.hat v z ≠ 0 := (M.nonneg v z).lt_iff_ne'

def verts (R : ℕ) : Finset V := (M.finite R).toFinset

theorem mem_verts {R} : v ∈ M.verts R ↔ ∃ z ∈ region P R, 0 < M.hat v z := Finite.mem_toFinset _

def face (z : P) : Finset V := (M.verts (exists_region z).choose).filter (0 < M.hat · z)

@[simp] theorem mem_face : v ∈ M.face z ↔ 0 < M.hat v z :=
  Finset.mem_filter.trans (and_iff_right_of_imp fun h => M.mem_verts.2 ⟨z, (exists_region z).choose_spec, h⟩)

def interp : (V → ℝ) →ₗ[ℝ] P → ℝ where
  toFun a z := ∑ v ∈ M.face z, a v * M.hat v z
  map_add' _ _ := by ext; simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [mul_assoc, Finset.mul_sum]

theorem interp_eq {s : Finset V} (h : ∀ v, a v ≠ 0 → 0 < M.hat v z → v ∈ s) : M.interp a z = ∑ v ∈ s, a v * M.hat v z :=
  (finsum_eq_sum_of_support_subset _ fun _ m => by simp_all [pos_iff]).symm.trans (finsum_eq_sum_of_support_subset _ fun _ m => by simp_all [pos_iff])

theorem interp_eq_finsum (a z) : M.interp a z = ∑ᶠ v, a v * M.hat v z := (finsum_eq_sum_of_support_subset _ fun _ m => by simp_all [pos_iff]).symm

theorem interp_region {R} (m : z ∈ region P R) (a) : M.interp a z = ∑ v ∈ M.verts R, a v * M.hat v z := M.interp_eq fun _ _ h => M.mem_verts.2 ⟨z, m, h⟩

theorem interp_le (h : ∀ v, 0 < M.hat v z → a v ≤ b v) : M.interp a z ≤ M.interp b z :=
  Finset.sum_le_sum fun v m => mul_le_mul_of_nonneg_right (h v (M.mem_face.1 m)) (M.nonneg v z)

theorem interp_congr (h : ∀ v, 0 < M.hat v z → a v = b v) : M.interp a z = M.interp b z := Finset.sum_congr rfl fun v m => by rw [h v (M.mem_face.1 m)]

@[simp] theorem interp_const (c z) : M.interp (fun _ => c) z = c * M.depth := by rw [interp_eq_finsum, ← mul_finsum, M.sum]

theorem interp_nonneg (h : ∀ v, 0 ≤ a v) (z) : 0 ≤ M.interp a z := by simpa using M.interp_le (z := z) fun v _ => h v

theorem interp_pos (h : ∀ v, 0 ≤ a v) : 0 < M.interp a z ↔ ∃ v, 0 < a v ∧ 0 < M.hat v z :=
  (Finset.sum_pos_iff_of_nonneg fun v _ => mul_nonneg (h v) (M.nonneg v z)).trans (exists_congr fun _ => by rw [and_comm]; simp +contextual)

theorem exists_hat_pos (z) : ∃ v, 0 < M.hat v z := by simpa [M.depth_pos] using M.interp_pos (a := fun _ => 1) (z := z) (by simp)

theorem interp_smul (γ : Γ) (a z) : M.interp a (γ • z) = M.interp (fun v => a (γ • v)) z := by
  simp only [interp_eq_finsum]; rw [← finsum_comp_equiv (MulAction.toPerm γ)]; simp

theorem interp_single [DecidableEq V] (v z) : M.interp (fun w => if w = v then 1 else 0) z = M.hat v z := by rw [M.interp_eq (s := {v})] <;> simp +contextual

theorem isTrop_interp (n : V → ℤ) : IsTrop (M.interp (n ·)) :=
  .of_locally fun R => ⟨_, .sum (s := M.verts R) fun v _ => (M.trop v).int_mul (n v), fun _ m => M.interp_region m _⟩

theorem isVertical {n : H → V → ℤ} (i : ∀ (γ : Γ) g v, n (γ • g) (γ • v) = n g v) (s : ∀ v, IsStep (n · v)) : IsVertical Γ fun g => M.interp (n g ·) :=
  ⟨by simp [interp_smul, i], fun R => (IsStep.pi fun v : M.verts R => s v).mono fun _ _ e => funext fun z =>
    M.interp_congr fun v h => congrArg _ (congrFun e ⟨v, M.mem_verts.2 ⟨z, z.2, h⟩⟩), fun _ => M.isTrop_interp _⟩

def Adj (u v : V) : Prop := ∃ z, 0 < M.hat u z ∧ 0 < M.hat v z

@[simp] theorem adj_self (v) : M.Adj v v := by simpa [Adj] using M.exists_pos v

theorem adj_comm : M.Adj u v ↔ M.Adj v u := by simp only [Adj, and_comm]

@[simp] theorem adj_smul {γ : Γ} : M.Adj (γ • u) (γ • v) ↔ M.Adj u v := (MulAction.surjective γ).exists.trans (by simp [Adj])

theorem finite_adj (v) : {w | M.Adj v w}.Finite := let ⟨R, h⟩ := M.bounded v; (M.finite R).subset fun _ ⟨z, a, b⟩ => ⟨z, h z a, b⟩

def star (v : V) : Finset V := (M.finite_adj v).toFinset

@[simp] theorem mem_star : w ∈ M.star v ↔ M.Adj v w := Finite.mem_toFinset _

def units : Set (V → ℤ) := {n | M.interp (n ·) ∈ unitLogs P}

theorem const_mem_units (n : ℤ) : (fun _ => n) ∈ M.units := by
  change _ ∈ unitLogs P; convert intCast_mem_unitLogs (P := P) (n * M.depth); simp

def affine (A : Set P) : Submodule ℝ (V → ℝ) where
  carrier := {a | ∃ l ∈ Submodule.span ℝ ((fun n v => (n v : ℝ)) '' M.units), ∀ z ∈ A, ∀ v, 0 < M.hat v z → a v = l v}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨x, a, e⟩ ⟨y, b, f⟩ => ⟨x + y, add_mem a b, fun z m v h => by simp [e z m v h, f z m v h]⟩
  smul_mem' c _ := fun ⟨x, a, e⟩ => ⟨c • x, Submodule.smul_mem _ c a, fun z m v h => by simp [e z m v h]⟩

variable {M}

theorem mem_affine {n} (h : n ∈ M.units) : (fun v => (n v : ℝ)) ∈ M.affine A := ⟨_, Submodule.subset_span ⟨n, h, rfl⟩, by simp⟩

theorem affine_congr (h : a ∈ M.affine A) (s : B ⊆ A) (e : ∀ z ∈ B, ∀ v, 0 < M.hat v z → b v = a v) : b ∈ M.affine B :=
  h.imp fun _ k => ⟨k.1, fun z m v p => (e z m v p).trans (k.2 z (s m) v p)⟩

theorem affine_mul (h : a ∈ M.affine A) (c : ℝ) : (fun v => c * a v) ∈ M.affine A := Submodule.smul_mem _ c h

theorem affine_const (c : ℝ) : (fun _ => c) ∈ M.affine A := by simpa using affine_mul (mem_affine (A := A) (M.const_mem_units 1)) c

variable (M) in
structure IsCochain (f : V → V → V → ℝ) : Prop where
  swap (u a b : V) : f u b a = -f u a b
  cocycle {z : P} {u v a b : V} : 0 < M.hat u z → 0 < M.hat v z → 0 < M.hat a z → 0 < M.hat b z → f u a b - f v a b = f u v b - f u v a
  affine (u v : V) : f u v ∈ M.affine {z | 0 < M.hat u z ∧ 0 < M.hat v z}

variable (M) in
structure Covers (M' : Mesh P' Γ' V') (k : ℕ) (φ : P → P') (f : V → V') : Prop where
  isFn : IsFn ⊥ φ
  degree_pos : 0 < k
  interp (a : V' → ℝ) (z) : M.interp (fun v => a (f v)) z = k * M'.interp a (φ z)

namespace Covers

variable {M' : Mesh P' Γ' V'} {d : ℕ} {φ : P → P'} {f : V → V'} (h : M.Covers M' d φ f)
include h

theorem pos_iff {v} : 0 < M'.hat v (φ z) ↔ ∃ u, f u = v ∧ 0 < M.hat u z := by
  classical
  rw [← interp_single, ← mul_pos_iff_of_pos_left (Nat.cast_pos.2 h.degree_pos), ← h.interp, M.interp_pos fun _ => by positivity]; simp [apply_ite]

theorem pos (p : 0 < M.hat v z) : 0 < M'.hat (f v) (φ z) := h.pos_iff.2 ⟨v, rfl, p⟩

theorem units {n} (m : n ∈ M'.units) : (fun v => n (f v)) ∈ M.units := by
  change _ ∈ unitLogs P; convert nsmul_mem (comp_mem_unitLogs m h.isFn) d; ext z; simpa using h.interp (n ·) z

theorem affine {a B} (m : a ∈ M'.affine B) (s : MapsTo φ A B) : (fun v => a (f v)) ∈ M.affine A := by
  obtain ⟨l, m, e⟩ := m
  refine ⟨_, Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span (LinearMap.funLeft ℝ ℝ f) m), fun z k v p => e _ (s k) _ (h.pos p)⟩
  rintro _ ⟨_, ⟨n, k, rfl⟩, rfl⟩; exact ⟨_, h.units k, rfl⟩

theorem isCochain {c} (k : M'.IsCochain c) : M.IsCochain fun u a b => c (f u) (f a) (f b) :=
  ⟨fun _ _ _ => k.swap .., fun u v a b => k.cocycle (h.pos u) (h.pos v) (h.pos a) (h.pos b), fun _ _ => h.affine (k.affine _ _) fun _ => And.imp h.pos h.pos⟩

end Covers

variable {ι : Type} [Fintype ι] [Nonempty ι] (N : ι → Mesh P Γ V)

omit [Nonempty ι] in
theorem sum_hat_pos : 0 < ∑ k, (N k).hat v z ↔ ∃ k, 0 < (N k).hat v z := by simp [Finset.sum_pos_iff_of_nonneg fun k _ => (N k).nonneg v z]

@[simps] def total : Mesh P Γ V where
  depth := ∑ k, (N k).depth
  depth_pos := Finset.sum_pos (fun k _ => (N k).depth_pos) Finset.univ_nonempty
  hat v z := ∑ k, (N k).hat v z
  nonneg v z := Finset.sum_nonneg fun k _ => (N k).nonneg v z
  hat_smul := by simp
  finite R := (finite_iUnion fun k => (N k).finite R).subset fun _ ⟨z, m, p⟩ => mem_iUnion.2 (((sum_hat_pos N).1 p).imp fun _ p => ⟨z, m, p⟩)
  bounded v := by
    choose R h using fun k => (N k).bounded v
    exact ⟨Finset.univ.sup R, fun z p => let ⟨k, p⟩ := (sum_hat_pos N).1 p; region_mono (Finset.le_sup (by simp)) (h k z p)⟩
  sum z := by rw [finsum_sum_comm _ _ fun k _ => ((N k).face z).finite_toSet.subset fun _ => by simp [pos_iff]]; simp [Mesh.sum]
  exists_pos v := ((N (Classical.arbitrary ι)).exists_pos v).imp fun _ p => (sum_hat_pos N).2 ⟨_, p⟩
  trop v := .sum fun k _ => (N k).trop v

theorem interp_total (a z) : (total N).interp a z = ∑ k, (N k).interp a z := by
  rw [Finset.sum_congr rfl fun k _ => (N k).interp_eq fun _ _ p => (total N).mem_face.2 ((sum_hat_pos N).2 ⟨k, p⟩), Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..

end Mesh

end SteinbergRankThree.Bundles
