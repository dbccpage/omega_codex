import Gln.GaussianModel.Varieties.Heart.Toric.Graded

noncomputable section
namespace GaussianVarieties.Heart
open CategoryTheory RamanujanBound GaussianCohomology Jets Function Submodule GaussianVarieties.Heart.Graded TensorProduct
variable {R ι κ : Type} [Ring R] [Algebra Qbar R] {r : ℕ} {a b : ℤ} {m n : Fin (r + 1) →₀ ℕ} {f : Toric R r} {M : Graded R r}

variable (R) in
def mono : Module.Basis (Fin (r + 1) →₀ ℕ) R (Toric R r) := Algebra.TensorProduct.basis R (MvPolynomial.basisMonomials _ Qbar)

theorem mono_eq : mono R m = 1 ⊗ₜ .monomial m 1 := by simp [mono]

theorem axis_pow_mul (j) (c : ℕ) : (toric R r).axis j ^ c * mono R m = mono R (.single j c + m) := by simp [mono_eq, MvPolynomial.monomial_single_add]

theorem axis_mul (j) : (toric R r).axis j * mono R m = mono R (.single j 1 + m) := by rw [← axis_pow_mul, pow_one]

theorem coord_mul (f) : (mono R).repr (f * mono R n) (n + m) = (mono R).repr f m := by
  have e l : mono R l * mono R n = mono R (n + l) := by simp [mono_eq, add_comm]
  have : (mono R).coord (n + m) ∘ₗ LinearMap.mulRight R (mono R n) = (mono R).coord m := (mono R).ext fun l => by simp [e, Finsupp.single_apply]
  simpa using LinearMap.congr_fun this f

variable (R r) in
def freeRankOneAxial : Axial (Fin (r + 1)) R (Toric R r) := ⟨fun a => (MvPolynomial.weightedHomogeneousSubmodule Qbar (fun _ => 1) a).baseChange R, fun j => .mulRight R ((toric R r).axis j),
  fun j _ _ h => (toric R r).mul_mem h ((toric R r).axis_mem j), fun _ j => LinearMap.ext fun _ => ((toric R r).central j _).right_comm _⟩

variable (R r) in
abbrev line : Graded R r := ⟨freeRankOneAxial R r⟩

theorem freeRankOneAxial_axis (j f) : (freeRankOneAxial R r).axis j f = f * (toric R r).axis j := rfl

theorem line_pow (j) (c : ℕ) (f) : ((line R r).P.axis j ^ c) f = (toric R r).axis j ^ c * f :=
  (LinearMap.congr_fun (LinearMap.pow_mulRight ..) f).trans (((toric R r).central j f).pow_left c).symm

theorem line_axis (j) : (freeRankOneAxial R r).axis j (mono R m) = mono R (.single j 1 + m) := ((toric R r).central j _).symm.eq.trans (axis_mul j)

theorem weight_one (m : Fin (r + 1) →₀ ℕ) : Finsupp.weight (fun _ => (1 : ℤ)) m = m.degree := by simp [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree_apply]

theorem line_deg (a) : (freeRankOneAxial R r).deg a = span R (mono R '' {m | m.degree = a}) := by
  have : MvPolynomial.weightedHomogeneousSubmodule Qbar (fun _ : Fin (r + 1) => (1 : ℤ)) a = MvPolynomial.restrictSupport Qbar {m | m.degree = a} := by
    ext p; simp [MvPolynomial.mem_restrictSupport_iff, Set.subset_def, MvPolynomial.IsWeightedHomogeneous, weight_one]
  simp only [freeRankOneAxial, this, MvPolynomial.restrictSupport_eq_span, baseChange_span, Set.image_image, mono_eq, mk_apply]

theorem mem_line : f ∈ (line R r).P.deg a ↔ ∀ m, (mono R).repr f m ≠ 0 → m.degree = a := by rw [line_deg, Module.Basis.mem_span_image]; simp [Set.subset_def]

theorem mono_mem (h : m.degree = a) : mono R m ∈ (line R r).P.deg a := line_deg (R := R) a ▸ subset_span ⟨m, h, rfl⟩

theorem line_neg (h : f ∈ (line R r).P.deg a) (l : a < 0) : f = 0 := (mono R).ext_elem fun m => by_contra fun n => by have := mem_line.1 h m (by simpa using n); omega

theorem line_zero (h : f ∈ (line R r).P.deg 0) : ∃ c : R, c ⊗ₜ 1 = f := by
  rw [line_deg] at h
  simpa [Finsupp.degree_eq_zero_iff, mem_span_singleton, mono_eq, smul_tmul'] using h

instance (a) : Module.Finite R ((line R r).P.deg a) := by
  rw [line_deg]
  exact .span_of_finite _ (.image _ ((Finsupp.finite_of_degree_le a.toNat).subset fun m (h : (m.degree : ℤ) = a) => show m.degree ≤ a.toNat by omega))

def box (R : Type) [Ring R] [Algebra Qbar R] (r c i : ℕ) : Submodule R (Toric R r) := span R (mono R '' {m | ∃ j : Fin (r + 1), j < i ∧ c ≤ m j})

theorem box_regular {c} {i : Fin (r + 1)} (h : ((line R r).P.axis i ^ c) f ∈ box R r c i) : f ∈ box R r c i := by
  rw [box, Module.Basis.mem_span_image] at h ⊢
  rw [line_pow, ((toric R r).central i f).pow_left c, show (toric R r).axis i ^ c = mono R (.single i c) by simp [mono_eq, MvPolynomial.X_pow_eq_monomial]] at h
  intro m k
  obtain ⟨j, l, e⟩ := h (a := .single i c + m) (by simpa [coord_mul] using k)
  exact ⟨j, l, by simpa [Fin.ne_of_lt l] using e⟩

theorem box_axis {c i} (j) : box R r c i ≤ (box R r c i).comap ((line R r).P.axis j) :=
  span_le.2 fun _ ⟨m, ⟨l, p, q⟩, e⟩ => e ▸ subset_span ⟨_, ⟨l, p, le_add_left q⟩, (line_axis j).symm⟩

theorem exists_pow_mono {j c} (h : c ≤ m j) : ∃ n, ((line R r).P.axis j ^ c) (mono R n) = mono R m ∧ c + n.degree = m.degree := by
  obtain ⟨n, rfl⟩ := exists_add_of_le (Finsupp.single_le_iff.2 h)
  exact ⟨n, by rw [line_pow, axis_pow_mul], by simp⟩

theorem box_eq (c i) : box R r c i = ⨆ (j : Fin (r + 1)) (_ : j < i), ((freeRankOneAxial R r).axis j ^ c).range := by
  refine le_antisymm (span_le.2 fun _ ⟨m, ⟨j, l, p⟩, e⟩ => mem_iSup_of_mem j (mem_iSup_of_mem l (have ⟨_, h, _⟩ := exists_pow_mono (R := R) p; ⟨_, h.trans e⟩))) (iSup₂_le fun j l => ?_)
  rw [LinearMap.range_eq_map, ← (mono R).span_eq, map_span_le]
  rintro _ ⟨m, rfl⟩
  exact subset_span ⟨_, ⟨j, l, by simp⟩, ((line_pow ..).trans (axis_pow_mul ..)).symm⟩

omit [Algebra Qbar R] in
theorem exists_kos (B : ℕ → Submodule R M.V) (hB : ∀ i, B i = ⨆ (j : Fin (r + 1)) (_ : j < i), (M.P.axis j).range)
    (h : ∀ (i : Fin (r + 1)) v, M.P.axis i v ∈ B i → v ∈ B i) {c} (z : kos M.P.axis c = 0) (top : c .univ ∈ B (r + 1)) : ∃ w, kos M.P.axis w = c := by
  let A := MvPolynomial (Fin (r + 1)) ℤ
  let : Module A M.V := .compHom _ M.poly.toRingHom
  have act (j) (v : M.V) : (.X j : A) • v = M.P.axis j v := congr($(poly_X M j) v)
  have e c : Koszul.d (R := A) .X c = kos M.P.axis c := funext fun _ => by simp only [kos_apply, Koszul.d_apply, act]
  have ideal (i : ℕ) (v) : v ∈ Ideal.span (α := A) (.X '' {j | j < i}) • (⊤ : Submodule A M.V) ↔ v ∈ B i := by
    rw [hB, Set.image_eq_iUnion, ← mem_toAddSubmonoid, ← mem_toAddSubmonoid (R := R)]
    simp only [Ideal.span_iUnion, iSup_smul, iSup_toAddSubmonoid]
    refine iff_of_eq (congrArg (v ∈ ·) (iSup_congr fun j => iSup_congr fun _ => ?_))
    rw [ideal_span_singleton_smul (R := A)]; ext; simp [mem_smul_pointwise_iff_exists, act, -pointwise_smul_toAddSubmonoid]
  simpa only [e] using Koszul.exists_d_eq_of_regular (R := A) .X (fun i v k => (ideal i v).2 (h i v (act i v ▸ (ideal i _).1 k))) ((e c).trans z)
    (smul_mono_left (Ideal.span_mono (Set.image_subset_range ..)) ((ideal _ _).2 top))

theorem exists_part : ∃ π : ℤ → Module.End R (Toric R r), (∀ a f, π a f ∈ (freeRankOneAxial R r).deg a) ∧ (∀ a, ∀ f ∈ (freeRankOneAxial R r).deg a, π a f = f) ∧
    ∀ a j, (freeRankOneAxial R r).axis j ∘ₗ π a = π (a + 1) ∘ₗ (freeRankOneAxial R r).axis j := by
  obtain ⟨π, e⟩ : ∃ π : ℤ → Module.End R (Toric R r), ∀ a m, π a (mono R m) = if m.degree = a then mono R m else 0 := ⟨_, fun _ => (mono R).constr_basis ℕ _⟩
  refine ⟨π, fun a f => span_le (p := ((freeRankOneAxial R r).deg a).comap (π a)) |>.2 (Set.range_subset_iff.2 fun m => ?_) ((mono R).mem_span f),
    fun a f h => LinearMap.eqOn_span (g := .id) (by rintro _ ⟨m, k : _ = _, rfl⟩; simp [e, k]) ((line_deg a).le h), fun a j => (mono R).ext fun m => ?_⟩
  · rw [SetLike.mem_coe, mem_comap, e]; split_ifs with k; exacts [mono_mem k, zero_mem _]
  · simp [line_axis, e, apply_ite ((freeRankOneAxial R r).axis j), add_comm a]

theorem exact_line (h : a ≠ -1) : Exact (freeRankOneAxial R r) a := fun c ⟨m, z⟩ => by
  obtain ⟨w, k⟩ := exists_kos (M := line R r) (box R r 1) (by simp [box_eq]) (fun i f h => box_regular (by rwa [pow_one])) z <| by
    refine (mono R).mem_span_image.2 fun n k => ?_
    obtain ⟨j, p⟩ := Finsupp.ne_iff (f := n) (g := 0) |>.1 fun e => by have := mem_line.1 (m _ trivial) n (by simpa using k); simp [e] at this; omega
    exact ⟨j, j.2, Nat.pos_of_ne_zero p⟩
  obtain ⟨π, mem, fix, comm⟩ := exists_part (R := R) (r := r)
  refine ⟨π a ∘ w, fun T _ => mem .., funext fun T => .trans ?_ (fix _ _ (m T trivial))⟩
  simp only [← k, kos_apply, map_sum, map_zsmul]
  exact Finset.sum_congr rfl fun j _ => congrArg _ (LinearMap.congr_fun (comm a j) _)

variable (R r) in
abbrev free (ι : Type) (a : ℤ) : Graded R r := .pi fun _ : ι => (line R r).twist a

theorem regular_line : (line R r).Regular 0 := ⟨inferInstance, inferInstance, fun _ _ => exact_line (by omega)⟩

variable [Fintype ι]

theorem regular_free (l : 0 ≤ b + a) : (free R r ι a).Regular b := .pi fun _ => regular_line.twist a l

def times' (v : M.V) : Toric R r →ₗ[R] M.V := (mono R).constr ℕ fun m => M.poly (.monomial m 1) v

@[simp] theorem times'_mono (v : M.V) : times' v (mono R m) = M.poly (.monomial m 1) v := by simp [times']

@[simp] theorem times'_const (v : M.V) (c : R) : times' v (c ⊗ₜ 1) = c • v := by
  rw [show c ⊗ₜ 1 = c • mono R (0 : Fin (r + 1) →₀ ℕ) by simp [mono_eq, smul_tmul'], map_smul, times'_mono]; simp

theorem times'_axis (v : M.V) (j f) : times' v ((line R r).P.axis j f) = M.P.axis j (times' v f) :=
  congr($((mono R).ext (f₁ := times' v ∘ₗ (line R r).P.axis j) (f₂ := M.P.axis j ∘ₗ times' v) fun m => by
    simp only [LinearMap.comp_apply, line_axis]; simp [MvPolynomial.monomial_single_add]) f)

def fromFree (v : ι → M.V) (h : ∀ i, v i ∈ M.P.deg (-a)) : free R r ι a ⟶ M := homMk (∑ i, times' (v i) ∘ₗ .proj i)
  (fun {b w} k => by
    rw [LinearMap.sum_apply]
    refine sum_mem fun i _ => span_le (p := (M.P.deg b).comap (times' (v i))) |>.2 ?_ ((line_deg _).le (k i trivial))
    rintro _ ⟨m, e : _ = _, rfl⟩
    simpa using M.poly_mem (MvPolynomial.isWeightedHomogeneous_monomial _ m 1 (by rw [weight_one, e, sub_neg_eq_add])) (h i))
  fun j w => by simp only [LinearMap.sum_apply, map_sum]; exact Finset.sum_congr rfl fun i _ => times'_axis ..

theorem fromFree_const (v : ι → M.V) (h) (c : ι → R) : lin (fromFree (a := a) v h) (c · ⊗ₜ 1) = ∑ i, c i • v i := by simp [fromFree]

theorem const_mem (c : ι → R) : (c · ⊗ₜ 1) ∈ (free R r ι a).P.deg (-a) := fun _ _ =>
  tmul_mem_baseChange_of_mem _ (by simpa using MvPolynomial.isWeightedHomogeneous_one ..)

theorem single_mem [DecidableEq ι] (i : ι) (e : b + a = 0 := by omega) : Pi.single i 1 ∈ (free R r ι a).P.deg b := fun j _ => by
  change _ ∈ (freeRankOneAxial R r).deg (b + a)
  rw [e, Pi.single_apply]; split; exacts [(toric R r).one_mem, zero_mem _]

@[simp] theorem fromFree_single [DecidableEq ι] (v : ι → M.V) (h i) : lin (fromFree (a := a) v h) (Pi.single i 1) = v i := by
  simpa [fromFree, Pi.single_apply, apply_ite, ← Algebra.TensorProduct.one_def] using times'_const (v i) 1

theorem line_poly : (line R r).poly (.monomial m 1) 1 = mono R m := by
  induction m using Finsupp.induction with
  | zero => simp [mono_eq]; rfl
  | single_add j c m _ _ h => rw [MvPolynomial.monomial_single_add, map_mul, Module.End.mul_apply, h, map_pow, poly_X, line_pow, axis_pow_mul]

theorem free_ext [DecidableEq ι] {f g : free R r ι a ⟶ M} (h : ∀ i, lin f (Pi.single i 1) = lin g (Pi.single i 1)) : f = g := by
  have e (f : free R r ι a ⟶ M) (i m) : lin f (Pi.single i (mono R m)) = M.poly (.monomial m 1) (lin f (Pi.single i 1)) := by
    rw [← line_poly]
    refine poly_comm (M := line R r) (f := lin f ∘ₗ .single R (fun _ => Toric R r) i) (fun j v => .trans (congrArg (lin f) ?_) (lin_axis f j _)) _ _
    ext; simp [Pi.single_apply, apply_ite ((freeRankOneAxial R r).axis j)]
  exact Subtype.ext (LinearMap.pi_ext' fun i => (mono R).ext fun m => (e f i m).trans (h i ▸ (e g i m).symm))

def ofMatrix (m : Matrix ι κ (Toric R r)) (h : (toric R r).Maps a b m) : free R r ι a ⟶ free R r κ b := homMk (m.vecMulLinear.restrictScalars R)
  (fun {c v} k j _ => sum_mem fun i _ => show _ ∈ (toric R r).deg (c + b) by simpa using (toric R r).mul_mem (k i trivial) (h i j)) fun j v => funext fun l => by
    simp [freeRankOneAxial_axis, Matrix.vecMul, dotProduct, Finset.sum_mul, ((toric R r).central j _).right_comm, -toric_axis]

@[simp] theorem lin_ofMatrix (m : Matrix ι κ (Toric R r)) (h : (toric R r).Maps a b m) (v) : lin (ofMatrix m h) v = Matrix.vecMul v m := rfl

theorem exists_matrix (f : free R r ι a ⟶ free R r κ b) : ∃ m h, ofMatrix m h = f := by
  classical
  exact ⟨fun i => lin f (Pi.single i 1), fun i j => neg_add_eq_sub a b ▸ lin_mem f (single_mem (b := -a) i) j trivial, free_ext fun i => Matrix.single_one_vecMul ..⟩

theorem onto_of_exact {L : Graded R r} (f : L ⟶ M) (h : M.P.deg a ≤ (L.P.deg a).map (lin f)) (l : a ≤ b) (e : ∀ g, a ≤ g → g < b → Exact M.P g) :
    M.P.deg b ≤ (L.P.deg b).map (lin f) := by
  induction b, l using Int.leInduction with
  | base => exact h
  | succ b l ih =>
    refine (e b l (by omega)).generated.trans (iSup_le fun j => map_le_iff_le_comap.2 ((ih fun g p _ => e g p (by omega)).trans ?_))
    exact map_le_iff_le_comap.2 fun v m => ⟨_, L.P.axis_mem j m, lin_axis f j v⟩

theorem Graded.Regular.exists_cover [RegularRing R] (h : M.Regular b) : ∃ (n : ℕ) (p : free R r (Fin n) (-b) ⟶ M), Short b (fromKer p) p ∧ (Graded.ker p).Regular (b + 1) := by
  have := h.1
  obtain ⟨n, v, e⟩ := fg_iff_exists_fin_generating_family.1 (Module.Finite.iff_fg.1 (h.2 b))
  let p := fromFree (a := -b) v fun i => by rw [neg_neg, ← e]; exact subset_span ⟨i, rfl⟩
  have onto a (l : b ≤ a) := onto_of_exact p (e.ge.trans (span_le.2 (Set.range_subset_iff.2 fun i => ⟨_, single_mem i, fromFree_single ..⟩)))
    l fun g l _ => h.3 g l
  have f := regular_free (R := R) (r := r) (ι := Fin n) (add_neg_cancel b).ge
  refine ⟨n, p, ⟨fun _ _ => And.right, fun _ _ _ _ => id, fun _ _ v m => ⟨v, m, rfl⟩, onto⟩, f.1, fun a => have := f.2 a; finite_inf_ker _ (lin p), fun a l => ?_⟩
  simpa using Exact.ker (g := a - 1) (isHom p) (f.3 _ (by omega)) (h.3 _ (by omega)) (onto _ (by omega))

end GaussianVarieties.Heart
