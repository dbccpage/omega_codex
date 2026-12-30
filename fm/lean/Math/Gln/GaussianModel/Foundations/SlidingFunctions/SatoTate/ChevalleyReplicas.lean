import Gln.GaussianModel.Foundations.SlidingFunctions.SatoTate.Zariski

noncomputable section
namespace GaussianFoundations.SlidingFunctions.SatoTate
open Set Module Matrix
variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] {g h x : A} {a b : ℂ} {φ : ℂ → ℂ}

theorem exists_linear {V : Type*} [AddCommGroup V] [Module ℂ V] (T : End ℂ V) (φ : ℂ → ℂ) :
    ∃ Φ : End ℂ V, ∀ (a : ℂ) (x) (m : ℕ), ((T - a • 1) ^ m) x = 0 → Φ x = φ a • x := by
  classical
  obtain ⟨r, e⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 T.independent_maxGenEigenspace.dfinsupp_lsum_injective)
  refine ⟨DFinsupp.lsum ℕ (fun a => φ a • (T.maxGenEigenspace a).subtype) ∘ₗ r, fun a x m h => ?_⟩
  have := congr($e (.single a ⟨x, (T.mem_maxGenEigenspace ..).2 ⟨m, h⟩⟩))
  simp at this
  simp [this]

def shift : End ℂ (ℕ → ℂ) := LinearMap.funLeft ℂ ℂ .succ

theorem shift_mul {m n : ℕ} {u v : ℕ → ℂ} (p : ((shift - a • 1) ^ m) u = 0) (q : ((shift - b • 1) ^ n) v = 0) :
    ((shift - (a * b) • 1) ^ (m + n)) (u * v) = 0 := by
  induction m generalizing n u v with
  | zero => simp_all
  | succ m i =>
  induction n generalizing v with
  | zero => simp_all
  | succ n j =>
  have : (shift - (a * b) • 1) (u * v) = (shift - a • 1) u * shift v + a • (u * (shift - b • 1) v) := by
    ext; simp [shift]; ring
  have c : Commute ((shift - b • 1) ^ (n + 1)) shift := .pow_left (.sub_left rfl (by simp [commute_iff_eq])) _
  rw [← add_assoc, pow_succ, End.mul_apply, this, map_add, map_smul, j q, show m + 1 + n = m + (n + 1) by omega, i p, smul_zero, add_zero]
  rw [← End.mul_apply, c, End.mul_apply, q, map_zero]

def Eigen (g : A) (a : ℂ) (x : A) : Prop := ∃ m : ℕ, (g - a • 1) ^ m * x = 0

def IsChevalleyReplica (φ : ℂ → ℂ) (g h : A) : Prop := ∀ ⦃a x⦄, Eigen g a x → h * x = φ a • x

theorem mulLeft_pow (m : ℕ) : ((Algebra.lmul ℂ A g - a • 1) ^ m) x = (g - a • 1) ^ m * x := by
  rw [← map_one (Algebra.lmul ℂ A), ← map_smul, ← map_sub, ← map_pow]; rfl

theorem Eigen.mul (e : Eigen g a x) (y) : Eigen g a (x * y) := e.imp fun m e => by rw [← mul_assoc, e, zero_mul]

theorem Eigen.commute (e : Eigen g a x) (c : Commute g h) : Eigen g a (h * x) := e.imp fun m e => by
  rw [((c.sub_left ((Commute.one_left h).smul_left a)).pow_left m).left_comm, e, mul_zero]

theorem Eigen.mem_spectrum (e : Eigen g a x) (n : x ≠ 0) : a ∈ spectrum ℂ g := fun u => by
  obtain ⟨m, e⟩ := e
  have : IsUnit (g - a • 1) := by simpa [Algebra.algebraMap_eq_smul_one] using IsUnit.neg u
  exact n ((this.pow m).mul_right_eq_zero.1 e)

theorem IsChevalleyReplica.scalar (e : ∀ a ∈ spectrum ℂ g, φ a = b) : IsChevalleyReplica φ g (b • 1) := fun a x m => by
  by_cases n : x = 0
  · simp [n]
  · simp [e a (m.mem_spectrum n)]

theorem IsChevalleyReplica.prod {g' h' : B} (r : IsChevalleyReplica φ g h) (s : IsChevalleyReplica φ g' h') : IsChevalleyReplica φ (g, g') (h, h') := fun _ _ ⟨m, e⟩ =>
  Prod.ext (r ⟨m, congr($e.1)⟩) (s ⟨m, congr($e.2)⟩)

theorem IsChevalleyReplica.pi {ι : Type*} (φ) (g : ι → ℂ) : IsChevalleyReplica φ g (φ ∘ g) := fun a x ⟨m, e⟩ => funext fun i => by
  obtain ⟨e, -⟩ | e : g i = a ∧ m ≠ 0 ∨ x i = 0 := by simpa [sub_eq_zero] using congr($e i)
  all_goals simp [e]

variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]

@[elab_as_elim] theorem Eigen.induction (g : A) {P : A → Prop} (x) (eigen : ∀ a x, Eigen g a x → P x) (add : ∀ x y, P x → P y → P (x + y)) : P x :=
  Submodule.iSup_induction (motive := P) _ ((End.iSup_maxGenEigenspace_eq_top (Algebra.lmul ℂ A g)).ge trivial)
    (fun a x m => eigen a x (by simpa only [End.mem_maxGenEigenspace, mulLeft_pow, Eigen] using m)) (eigen 0 0 ⟨0, mul_zero _⟩) add

theorem exists_replica (φ) (g : A) : ∃ h, IsChevalleyReplica φ g h := by
  obtain ⟨Φ, e⟩ := exists_linear (Algebra.lmul ℂ A g) φ
  replace e {a x} : Eigen g a x → Φ x = φ a • x := fun ⟨m, z⟩ => e a x m ((mulLeft_pow m).trans z)
  refine ⟨Φ 1, fun a x m => ?_⟩
  suffices ∀ y, Φ y * x = Φ (y * x) by rw [this, one_mul, e m]
  intro y
  induction y using Eigen.induction g with
  | eigen b y n => rw [e n, e (n.mul x), smul_mul_assoc]
  | add y z p q => simp only [map_add, add_mul, p, q]

namespace IsChevalleyReplica

theorem mem_zariski (r : IsChevalleyReplica φ g h) (one : φ 1 = 1) (mul : ∀ a b, φ (a * b) = φ a * φ b) : h ∈ zariski (range (g ^ · : ℕ → A)) := by
  let M : Submonoid ((ℕ → ℂ) × ℂ) :=
    { carrier := {u | ∃ (a : ℂ) (m : ℕ), ((shift - a • 1) ^ m) u.1 = 0 ∧ u.2 = φ a * u.1 0}
      one_mem' := ⟨1, 1, by ext; simp [shift], by simp [one]⟩
      mul_mem' := fun ⟨a, m, p, e⟩ ⟨b, n, q, f⟩ => ⟨_, _, shift_mul p q, by simp [e, f, mul]; ring⟩ }
  intro f p z
  suffices ((fun n => f (g ^ n)), f h) ∈ Algebra.adjoin ℂ (M : Set ((ℕ → ℂ) × ℂ)) by
    obtain ⟨Φ, e⟩ := exists_linear shift φ
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, M.closure_eq, show (fun n : ℕ => f (g ^ n)) = 0 from funext fun n => z _ ⟨n, rfl⟩] at this
    simpa using LinearMap.eqOn_span (s := (M : Set ((ℕ → ℂ) × ℂ))) (f := .snd ..) (g := .proj 0 ∘ₗ Φ ∘ₗ .fst ..) (fun u ⟨a, m, p, q⟩ => by simp [e a _ m p, q]) this
  clear z
  induction p using polynomials.induction with
  | const c => exact Subalgebra.algebraMap_mem _ c
  | add _ _ _ _ a b => exact add_mem a b
  | mul _ _ _ _ a b => exact mul_mem a b
  | dual L =>
  suffices ∀ x, ((fun n => L (g ^ n * x)), L (h * x)) ∈ Algebra.adjoin ℂ (M : Set ((ℕ → ℂ) × ℂ)) by simpa using this 1
  intro x
  induction x using Eigen.induction g with
  | add x y a b => simp only [mul_add, map_add]; exact add_mem a b
  | eigen a x e =>
  have (m : ℕ) (x) : ((shift - a • 1) ^ m) (fun n => L (g ^ n * x)) = fun n => L (g ^ n * ((g - a • 1) ^ m * x)) := by
    induction m generalizing x with
    | zero => simp
    | succ m i =>
      simp only [pow_succ, End.mul_apply, mul_assoc, ← i]
      congr 1; ext; simp [shift, pow_succ, sub_mul, mul_sub, mul_assoc]
  exact Algebra.subset_adjoin ⟨a, e.choose, by ext; simp only [this, e.choose_spec]; simp, by simp [r e]⟩

theorem map (r : IsChevalleyReplica φ g h) (one : φ 1 = 1) (mul : ∀ a b, φ (a * b) = φ a * φ b) {R : A → B} (p : IsPoly R)
    (e : ∀ n : ℕ, R (g ^ n) = R g ^ n) : IsChevalleyReplica φ (R g) (R h) := by
  obtain ⟨y, s⟩ := exists_replica φ (R g)
  rwa [zariski.eq ((r.prod s).mem_zariski one mul) (fun x => R x.1) (·.2) (forall_mem_range.2 e)]

theorem commute (r : IsChevalleyReplica φ g h) : Commute h g := by
  suffices ∀ x, h * (g * x) = g * (h * x) by simpa [commute_iff_eq] using this 1
  intro x
  induction x using Eigen.induction g with
  | eigen a x e => rw [r e, r (e.commute rfl), mul_smul_comm]
  | add x y a b => simp only [mul_add, a, b]

theorem isNilpotent (r : IsChevalleyReplica id g h) : IsNilpotent (g - h) := by
  suffices ∀ x, ∀ᶠ m : ℕ in .atTop, (g - h) ^ m * x = 0 by simpa [IsNilpotent] using (this 1).exists
  intro x
  induction x using Eigen.induction g with
  | add x y a b => filter_upwards [a, b] with m a b; rw [mul_add, a, b, add_zero]
  | eigen a x e =>
  have (m : ℕ) : (g - h) ^ m * x = (g - a • 1) ^ m * x := by
    induction m with
    | zero => simp
    | succ m i => simp [pow_succ', mul_assoc, ← i, sub_mul, r (e.commute ((Commute.sub_right rfl r.commute.symm).pow_right m))]
  obtain ⟨m, e⟩ := e
  filter_upwards [Filter.eventually_ge_atTop m] with n l
  rw [this, ← pow_sub_mul_pow _ l, mul_assoc, e, mul_zero]

theorem bounded [TopologicalSpace A] [ContinuousAdd A] [ContinuousSMul ℂ A] (r : IsChevalleyReplica id g h) (u : ∀ a ∈ spectrum ℂ g, ‖a‖ = 1) :
    ∃ K : Set A, IsCompact K ∧ ∀ n : ℕ, h ^ n ∈ K := by
  suffices ∀ x, ∃ K : Set A, IsCompact K ∧ ∀ n : ℕ, h ^ n * x ∈ K by simpa using this 1
  intro x
  induction x using Eigen.induction g with
  | add x y a b =>
    obtain ⟨⟨K, c, a⟩, L, d, b⟩ := And.intro a b
    exact ⟨_, c.add d, fun n => mul_add _ x y ▸ add_mem_add (a n) (b n)⟩
  | eigen a x e =>
  by_cases z : x = 0
  · exact ⟨{0}, by simp [z]⟩
  refine ⟨(· • x) '' Metric.sphere (0 : ℂ) 1, (isCompact_sphere ..).image (by fun_prop), fun n => ⟨a ^ n, by simp [u a (e.mem_spectrum z)], ?_⟩⟩
  induction n with
  | zero => simp
  | succ n i => simp [pow_succ', mul_assoc, ← i, r e, smul_smul, mul_comm]

end IsChevalleyReplica

variable {n : ℕ} {s g : Mat n}

theorem charpoly_eq_of_nilpotent (c : Commute s g) (z : IsNilpotent (g - s)) : g.charpoly = s.charpoly := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ ((Matrix.finite_spectrum s).infinite_compl.mono fun a u => ?_)
  obtain ⟨u, e⟩ := spectrum.notMem_iff.1 u
  have c : Commute u.1 (g - s) := e ▸ .sub_left (Algebra.commute_algebraMap_left ..) (c.sub_right rfl)
  have := sub_eq_zero.1 (isNilpotent_charpoly_sub_pow_of_isNilpotent (c.units_inv_left.isNilpotent_mul_left z)).eq_zero
  replace := congr(u.1.det * Polynomial.eval 1 $this)
  rw [eval_charpoly, ← det_mul, map_one, mul_one_sub, u.mul_inv_cancel_left, e] at this
  simp only [mem_ofPred_eq, eval_charpoly]
  simpa [algebraMap_eq_diagonal, Pi.algebraMap_def] using this

theorem IsChevalleyReplica.charpoly (r : IsChevalleyReplica id g s) : g.charpoly = s.charpoly := charpoly_eq_of_nilpotent r.commute r.isNilpotent

theorem exists_semisimplePart (g : Mat n) : ∃ s, IsSemisimplePart s g := by
  obtain ⟨x, -, s, m, z, t, e⟩ := End.exists_isNilpotent_isSemisimple (f := toLinAlgEquiv' g)
  obtain ⟨s, rfl⟩ := toLinAlgEquiv'.surjective s
  refine ⟨s, t, .of_map toLinAlgEquiv'.injective (Algebra.commute_of_mem_adjoin_self m).symm, ?_⟩
  rwa [← IsNilpotent.map_iff toLinAlgEquiv'.injective, map_sub, e, add_sub_cancel_right]

theorem IsSemisimplePart.replica (h : IsSemisimplePart s g) : IsChevalleyReplica id g s := fun a x ⟨m, e⟩ => by
  refine toLinAlgEquiv'.injective (LinearMap.ext fun v => ?_)
  rw [map_mul, map_smul]
  refine End.apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil (k := m) (End.mem_genEigenspace_nat.2 ?_) (h.2.1.symm.map toLinAlgEquiv')
    h.1.isFinitelySemisimple (by simpa only [map_sub] using h.2.2.map toLinAlgEquiv')
  simpa using congr(toLinAlgEquiv' $e v)

end GaussianFoundations.SlidingFunctions.SatoTate
