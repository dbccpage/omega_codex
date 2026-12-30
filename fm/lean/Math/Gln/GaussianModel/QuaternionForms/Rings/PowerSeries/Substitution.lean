import Mathlib

noncomputable section
namespace QuaternionForms.Series
open Function MvPowerSeries Finsupp

variable {σ τ υ A B : Type} [Ring A] [Ring B] {a : A}

section
open WithPiTopology
variable [TopologicalSpace A] {M : Type} [TopologicalSpace M] [T2Space M]

theorem ext_continuous [AddCommMonoid M] {F G : MvPowerSeries σ A →+ M} (c : Continuous F) (d : Continuous G)
    (h : ∀ n a, F (monomial n a) = G (monomial n a)) (f) : F f = G f :=
  ((hasSum_of_monomials_self f).map F c).unique (by simpa [comp_def, h] using (hasSum_of_monomials_self f).map G d)

theorem mul_of_monomials [IsTopologicalRing A] [Ring M] [IsTopologicalRing M] (F : MvPowerSeries σ A →+ M) (c : Continuous F)
    (h : ∀ m n a b, F (monomial (m + n) (a * b)) = F (monomial m a) * F (monomial n b)) (f g) : F (f * g) = F f * F g :=
  ext_continuous (F := F.comp (.mulRight g)) (G := .comp (.mulRight (F g)) F) (c.comp (continuous_mul_const g)) (c.mul_const _) (fun m a =>
    ext_continuous (F := F.comp (.mulLeft (monomial m a))) (G := .comp (.mulLeft (F (monomial m a))) F) (c.comp (continuous_const_mul _))
      (c.const_mul _) (fun n b => by simp [monomial_mul_monomial, h]) g) f

end

theorem commute_monomial_one (f : MvPowerSeries σ A) (n) : Commute f (monomial n 1) := (commute_monomial f).2 fun _ => .one_right _

section
variable (φ : A →ₙ+* MvPowerSeries τ B) (e : σ ↪ τ)

open Classical in
def substAdd : MvPowerSeries σ A →+ MvPowerSeries τ B := .mk'
  (fun f n => ∑ m ∈ (Finset.Iic n).preimage (embDomain e) (embDomain_injective e).injOn, coeff n (φ (coeff m f) * monomial (embDomain e m) 1))
  fun f g => funext fun n => by simp only [map_add, add_mul]; exact Finset.sum_add_distrib

open Classical in
theorem coeff_substAdd (f n) : coeff n (substAdd φ e f) =
    ∑ m ∈ (Finset.Iic n).preimage (embDomain e) (embDomain_injective e).injOn, coeff n (φ (coeff m f) * monomial (embDomain e m) 1) := rfl

theorem substAdd_monomial (m a) : substAdd φ e (monomial m a) = φ a * monomial (embDomain e m) 1 := by
  ext n
  rw [coeff_substAdd, Finset.sum_eq_single m (fun _ _ h => by simp [coeff_monomial_ne h]) (by simp +contextual [coeff_mul_monomial]),
    coeff_monomial_same]

open WithPiTopology in
theorem continuous_substAdd [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace B] [IsTopologicalRing B] : Continuous (substAdd φ e) :=
  continuous_pi fun n => continuous_finsetSum _ fun m _ =>
    (continuous_of_discreteTopology (f := fun a => coeff n (φ a * monomial (embDomain e m) 1))).comp (continuous_coeff A m)

open WithPiTopology in
def subst : MvPowerSeries σ A →ₙ+* MvPowerSeries τ B where
  __ := substAdd φ e
  map_mul' := by
    let _ : TopologicalSpace A := ⊥; let _ : TopologicalSpace B := ⊥
    have : DiscreteTopology A := ⟨rfl⟩; have : DiscreteTopology B := ⟨rfl⟩
    refine mul_of_monomials (substAdd φ e) (continuous_substAdd φ e) fun m n a b => ?_
    simp only [substAdd_monomial]
    rw [(commute_monomial_one _ _).symm.mul_mul_mul_comm]; simp [monomial_mul_monomial]

theorem subst_monomial (m a) : subst φ e (monomial m a) = φ a * monomial (embDomain e m) 1 := substAdd_monomial ..
@[simp] theorem subst_C : subst φ e (C a) = φ a := by simpa using subst_monomial φ e 0 a
@[simp] theorem subst_X (i) : subst φ e (X i) = φ 1 * X (e i) := by simp [X_def, subst_monomial]
theorem subst_one : subst φ e 1 = φ 1 := by rw [← map_one C, subst_C]

open Classical in
theorem coeff_subst (f n) : coeff n (subst φ e f) =
    ∑ m ∈ (Finset.Iic n).preimage (embDomain e) (embDomain_injective e).injOn, coeff (n - embDomain e m) (φ (coeff m f)) :=
  (coeff_substAdd ..).trans (Finset.sum_congr rfl (by simp +contextual [coeff_mul_monomial]))

end

def rename (e : σ ↪ τ) : MvPowerSeries σ A →+* MvPowerSeries τ A where
  __ := subst C.toNonUnitalRingHom e
  map_one' := (subst_one ..).trans (map_one C)

variable (e : σ ↪ τ) (f : MvPowerSeries σ A)

@[simp] theorem rename_monomial (m) : rename e (monomial m a) = monomial (embDomain e m) a :=
  (subst_monomial ..).trans ((monomial_mul_monomial 0 _ a 1).trans (by simp))

@[simp] theorem rename_C : rename e (C a) = C a := subst_C ..
@[simp] theorem rename_X (i) : rename e (X i : MvPowerSeries σ A) = X (e i) := by simp [X_def]

open WithPiTopology in
@[simp] theorem coeff_rename (m) : coeff (embDomain e m) (rename e f) = coeff m f := by
  let _ : TopologicalSpace A := ⊥; have : DiscreteTopology A := ⟨rfl⟩
  classical
  exact ext_continuous (F := (coeff (embDomain e m)).toAddMonoidHom.comp (rename e).toAddMonoidHom) (G := (coeff m).toAddMonoidHom)
    ((continuous_coeff A _).comp (continuous_substAdd _ e)) (continuous_coeff A m) (by simp [coeff_monomial]) f

open WithPiTopology in
theorem coeff_rename_eq_zero {n} (h : ∀ m, n ≠ embDomain e m) : coeff n (rename e f) = 0 := by
  let _ : TopologicalSpace A := ⊥; have : DiscreteTopology A := ⟨rfl⟩
  classical
  exact ext_continuous (F := (coeff n).toAddMonoidHom.comp (rename e).toAddMonoidHom) (G := 0)
    ((continuous_coeff A _).comp (continuous_substAdd _ e)) continuous_const (by simp [coeff_monomial, h]) f

theorem rename_injective : Injective (rename e : MvPowerSeries σ A → _) := fun f g h => by ext m; simpa using congrArg (coeff (embDomain e m)) h

theorem coeff_rename_of {g : MvPowerSeries σ B} (F : A → B) (z : F 0 = 0) (h : ∀ m, coeff m g = F (coeff m f)) (n) :
    coeff n (rename e g) = F (coeff n (rename e f)) := by
  by_cases! k : ∃ m, n = embDomain e m
  · obtain ⟨m, rfl⟩ := k; simp [h]
  · simp [coeff_rename_eq_zero e _ k, z]

@[simp] theorem map_rename (φ : A →+* B) : map φ (rename e f) = rename e (map φ f) := by
  ext n; exact (coeff_rename_of e f φ (map_zero φ) (by simp) n).symm

def inVar (i : σ) : PowerSeries A →+* MvPowerSeries σ A := rename (.punit i)

@[simp] theorem inVar_C (i : σ) : inVar i (PowerSeries.C a) = C a := rename_C _
@[simp] theorem inVar_X (i : σ) : inVar i (PowerSeries.X : PowerSeries A) = X i := rename_X _ _
@[simp] theorem inVar_monomial (i : σ) (n) : inVar i (PowerSeries.monomial n a) = monomial (single i n) a := (rename_monomial _ _).trans (by simp; rfl)
@[simp] theorem map_inVar (φ : A →+* B) (i : σ) (f) : map φ (inVar i f) = inVar i (PowerSeries.map φ f) := map_rename ..

@[simp] theorem coeff_inVar (i : σ) (n) (f : PowerSeries A) : coeff (single i n) (inVar i f) = PowerSeries.coeff n f := by
  have := coeff_rename (.punit i) f (single () n); rwa [embDomain_single] at this

theorem coeff_inVar_eq_zero {i j : σ} {n : σ →₀ ℕ} (h : j ≠ i) (k : n j ≠ 0) (f : PowerSeries A) : coeff n (inVar i f) = 0 :=
  coeff_rename_eq_zero _ _ fun m e => k (e ▸ embDomain_of_notMem_range _ _ _ fun ⟨_, e⟩ => h e.symm)

theorem exists_eq_sum [Fintype σ] : ∃ q : σ → MvPowerSeries σ A, f = C (constantCoeff f) + ∑ i, X i * q i := by
  classical
  choose j e using fun (m : σ →₀ ℕ) (n : m ≠ 0) => DFunLike.ne_iff.1 n
  have k (i) : ∃ q : MvPowerSeries σ A, ∀ m, coeff m (X i * q) = if ∃ n, j m n = i then coeff m f else 0 := by
    let p : MvPowerSeries σ A := fun m => if ∃ n, j m n = i then coeff m f else 0
    obtain ⟨q, h⟩ := (X_dvd_iff (s := i) (φ := p)).2 fun m z => ite_eq_right fun ⟨n, h⟩ => e m n (h ▸ z)
    exact ⟨q, fun m => h ▸ rfl⟩
  choose q k using k
  exact ⟨q, ext fun m => by by_cases n : m = 0 <;> simp [-coeff_zero_eq_constantCoeff, k, n, coeff_C]; rfl⟩

theorem hom_ext [Finite σ] {H K : Type*} [FunLike H (MvPowerSeries σ A) (MvPowerSeries τ B)] [NonUnitalRingHomClass H _ _]
    [FunLike K (MvPowerSeries σ A) (MvPowerSeries τ B)] [NonUnitalRingHomClass K _ _] (F : H) (G : K) (c : ∀ a, F (C a) = G (C a))
    (x : ∀ i, F (X i) = G (X i)) (z : ∀ i, constantCoeff (G (X i)) = 0) (f) : F f = G f := by
  classical
  have := Fintype.ofFinite σ
  ext n
  induction n using WellFoundedLT.induction generalizing f with | ind n h
  obtain ⟨q, e⟩ := exists_eq_sum f
  rw [e]; simp only [map_add, map_sum, map_mul, c, x, coeff_mul]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p m => ?_)
  obtain k | k := eq_zero_or_pos p.1
  · simp [k, z]
  · rw [h p.2 (Finset.HasAntidiagonal.mem_antidiagonal.1 m ▸ lt_add_of_pos_left _ k)]

@[simp] theorem rename_rename [Finite σ] (d : τ ↪ υ) : rename d (rename e f) = rename (e.trans d) f :=
  hom_ext ((rename d).comp (rename e)) (rename (e.trans d)) (by simp) (by simp) (by simp) f

@[simp] theorem rename_refl : rename (.refl σ) f = f := by ext m; simpa using coeff_rename (.refl σ) f m
@[simp] theorem rename_inVar (i) (f : PowerSeries A) : rename e (inVar i f) = inVar (e i) f := rename_rename ..

def uncurry : MvPowerSeries σ (MvPowerSeries τ A) →+* MvPowerSeries (σ ⊕ τ) A where
  __ := subst (rename .inr).toNonUnitalRingHom .inl
  map_one' := (subst_one ..).trans (map_one (rename _))

theorem uncurry_monomial (m : σ →₀ ℕ) (f : MvPowerSeries τ A) : uncurry (monomial m f) = rename .inr f * monomial (embDomain .inl m) 1 := subst_monomial ..
@[simp] theorem uncurry_C (f : MvPowerSeries τ A) : uncurry (σ := σ) (C f) = rename .inr f := subst_C ..
@[simp] theorem uncurry_X (i : σ) : uncurry (τ := τ) (A := A) (X i) = X (.inl i) := by simp [X_def, uncurry_monomial]

theorem sumElim_eq (m : σ →₀ ℕ) (n : τ →₀ ℕ) : sumElim m n = embDomain .inr n + embDomain .inl m := by ext (i | i) <;> simp [embDomain_apply]

@[simp] theorem coeff_uncurry (f : MvPowerSeries σ (MvPowerSeries τ A)) (m n) : coeff (sumElim m n) (uncurry f) = coeff n (coeff m f) := by
  refine (coeff_subst ..).trans ((Finset.sum_eq_single m (fun p l h => coeff_rename_eq_zero _ _ fun q k => h ?_) ?_).trans ?_)
  · simp only [Finset.mem_preimage, Finset.mem_Iic] at l
    ext i; have u := l (.inl i); have w := congrArg (· (.inl i)) k; simp [embDomain_apply] at u w; omega
  · simp only [Finset.mem_preimage, Finset.mem_Iic, sumElim_eq m n, le_add_self, not_true, false_imp_iff]
  · rw [sumElim_eq, add_tsub_cancel_right]; exact coeff_rename ..

def curry : MvPowerSeries (σ ⊕ τ) A ≃+* MvPowerSeries σ (MvPowerSeries τ A) := .symm
  { uncurry with
    invFun := fun f m n => coeff (sumElim m n) f
    left_inv := fun f => funext fun m => funext fun n => coeff_uncurry f m n
    right_inv := fun f => ext fun n => by obtain ⟨n, rfl⟩ := sumFinsuppEquivProdFinsupp.symm.surjective n; exact coeff_uncurry _ n.1 n.2 }

@[simp] theorem coeff_curry (f : MvPowerSeries (σ ⊕ τ) A) (m n) : coeff n (coeff m (curry f)) = coeff (sumElim m n) f := rfl
@[simp] theorem curry_symm_apply (f : MvPowerSeries σ (MvPowerSeries τ A)) : curry.symm f = uncurry f := rfl
@[simp] theorem curry_uncurry (f : MvPowerSeries σ (MvPowerSeries τ A)) : curry (uncurry f) = f := curry.apply_symm_apply f
@[simp] theorem uncurry_curry (f : MvPowerSeries (σ ⊕ τ) A) : uncurry (curry f) = f := curry.symm_apply_apply f
@[simp] theorem curry_rename_inr (f : MvPowerSeries τ A) : curry (σ := σ) (rename .inr f) = C f := by rw [← uncurry_C, curry_uncurry]
@[simp] theorem curry_C : curry (σ := σ) (τ := τ) (C a) = C (C a) := by rw [← curry_rename_inr, rename_C]
@[simp] theorem curry_X_inl (i : σ) : curry (τ := τ) (A := A) (X (.inl i)) = X i := by rw [← uncurry_X, curry_uncurry]
@[simp] theorem curry_X_inr (i : τ) : curry (σ := σ) (A := A) (X (.inr i)) = C (X i) := by rw [← curry_rename_inr, rename_X]; rfl

@[simp] theorem uncurry_map_C [Finite σ] : uncurry (τ := τ) (map C f) = rename .inl f :=
  hom_ext (uncurry.comp (map C)) (rename .inl) (by simp) (by simp) (by simp) f

@[simp] theorem curry_rename_inl [Finite σ] : curry (τ := τ) (rename .inl f) = map C f := by rw [← uncurry_map_C, curry_uncurry]

end QuaternionForms.Series
