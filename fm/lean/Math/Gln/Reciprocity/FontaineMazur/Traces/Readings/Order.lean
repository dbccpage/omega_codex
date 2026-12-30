import Gln.Reciprocity.FontaineMazur.Traces.Representation

noncomputable section

open Finset

namespace FontaineMazurTheory.Traces.Rep

variable (R : Rep)

def tr (g : R.Γ) : ℤ_[R.ℓ] := (R.ρ g).trace

theorem tr_mul_comm (g h : R.Γ) : R.tr (g * h) = R.tr (h * g) := by
  simp only [tr, map_mul]
  exact Matrix.trace_mul_comm ..

@[simp] theorem tr_one : R.tr 1 = R.r := by simp [tr]

def trMod (n : ℕ) (g : R.Γ) : ZMod (R.ℓ ^ n) := PadicInt.toZModPow n (R.tr g)

theorem trMod_mul_comm (n : ℕ) (g h : R.Γ) : R.trMod n (g * h) = R.trMod n (h * g) := by
  rw [trMod, tr_mul_comm, trMod]

@[simp] theorem trMod_one (n : ℕ) : R.trMod n 1 = R.r := by simp [trMod]

theorem trMod_eq_trace (n : ℕ) (g : R.Γ) : R.trMod n g = (matrixMod R.ρ n g).trace := by
  simp [trMod, tr, Matrix.trace]

theorem trMod_of_isConj (n : ℕ) {p : ℕ} {g : R.Γ} (h : IsConj (R.frob p) g) :
    R.trMod n g = PadicInt.toZModPow n (R.trace p 1) :=
  congrArg (PadicInt.toZModPow n) (R.trace_of_isConj h)

theorem trMod_pow_of_isConj (n : ℕ) {p : ℕ} {g : R.Γ} (h : IsConj (R.frob p) g) (j : ℕ) :
    R.trMod n (g ^ j) = PadicInt.toZModPow n (R.trace p j) :=
  congrArg (PadicInt.toZModPow n) (R.trace_pow_of_isConj h j)

@[simp] theorem inv_r_mul (n : ℕ) : (R.r : ZMod (R.ℓ ^ n))⁻¹ * R.r = 1 := by
  rw [mul_comm]
  exact ZMod.coe_mul_inv_eq_one _ ((R.prime.1.coprime_iff_not_dvd.2 R.not_dvd).symm.pow_right n)

theorem level_le_level {m n : ℕ} (le : m ≤ n) : R.level n ≤ R.level m := fun g hg => by
  have : matrixMod R.ρ m g = (ZMod.castHom (pow_dvd_pow R.ℓ le) _).mapMatrix (matrixMod R.ρ n g) := by
    ext i j
    simp [PadicInt.cast_toZModPow _ _ le]
  rw [MonoidHom.mem_ker] at hg ⊢
  rw [this, hg, map_one]

structure OrderBasis where
  Index : Type
  [fintype : Fintype Index]
  [decidableEq : DecidableEq Index]
  basis : Index → R.Γ
  coord : R.Γ → Index → ℤ_[R.ℓ]
  tr_mul : ∀ g x, R.tr (g * x) = ∑ i, coord g i * R.tr (basis i * x)
  κ : ℕ
  dual : Index → Index → ℤ_[R.ℓ]
  sum_dual : ∀ i j, ∑ k, dual i k * R.tr (basis k * basis j) = if i = j then (R.ℓ : ℤ_[R.ℓ]) ^ κ else 0

attribute [instance] OrderBasis.fintype OrderBasis.decidableEq

theorem nonempty_orderBasis : Nonempty R.OrderBasis := by
  classical
  let f (g : R.Γ) : R.Γ → ℤ_[R.ℓ] := fun x => R.tr (g * x)
  let A := Submodule.span ℤ_[R.ℓ] (Set.range f)
  let T : Matrix (Fin R.r) (Fin R.r) ℤ_[R.ℓ] →ₗ[ℤ_[R.ℓ]] R.Γ → ℤ_[R.ℓ] :=
    LinearMap.pi fun x => Matrix.traceLinearMap _ _ _ ∘ₗ LinearMap.mulRight _ (R.ρ x)
  have le : A ≤ LinearMap.range T :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun g => ⟨R.ρ g, by funext x; simp [T, f, tr]⟩)
  have : Module.Finite ℤ_[R.ℓ] A :=
    .of_injective (Submodule.inclusion le) (Submodule.inclusion_injective le)
  have := Module.finitePresentation_of_finite ℤ_[R.ℓ] A
  let e (g : R.Γ) : A := ⟨f g, Submodule.subset_span ⟨g, rfl⟩⟩
  obtain ⟨ι, a, b, hb⟩ := Module.exists_basis_of_span_of_flat (R := ℤ_[R.ℓ]) e
    ((Submodule.span_range_subtype_eq_top_iff _ _).2 rfl)
  have := Module.Finite.finite_basis b
  have := Fintype.ofFinite ι
  have expand (g x) : R.tr (g * x) = ∑ i, b.repr (e g) i * R.tr (a i * x) := by
    have := congrArg (fun v : A => v.1 x) (b.sum_repr (e g)).symm
    simpa only [Submodule.coe_sum, Finset.sum_apply, hb] using! this
  let G : Matrix ι ι ℤ_[R.ℓ] := .of fun i j => R.tr (a i * a j)
  have det : G.det ≠ 0 := fun h => by
    obtain ⟨c, ne, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    refine ne (funext (Fintype.linearIndependent_iff.1 b.linearIndependent c (Subtype.ext ?_)))
    funext x
    simp only [Submodule.coe_sum, Finset.sum_apply, hb]
    change ∑ j, c j * R.tr (a j * x) = 0
    simp only [R.tr_mul_comm _ x, expand x, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun i _ => ?_
    have : ∑ j, R.tr (a i * a j) * c j = 0 := congrFun hc i
    rw [← mul_zero (b.repr (e x) i), ← this, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  refine ⟨⟨ι, a, fun g => b.repr (e g), expand, G.det.valuation,
    fun i k => ↑(PadicInt.unitCoeff det)⁻¹ * G.adjugate i k, fun i j => ?_⟩⟩
  have : ∑ k, G.adjugate i k * R.tr (a k * a j) = G.det * if i = j then 1 else 0 :=
    congrFun₂ G.adjugate_mul i j
  simp only [mul_assoc, ← mul_sum, this]
  split_ifs
  · rw [mul_one, Units.inv_mul_eq_iff_eq_mul]
    exact PadicInt.unitCoeff_spec det
  · simp

@[irreducible] def order : R.OrderBasis := R.nonempty_orderBasis.some

abbrev Index : Type := R.order.Index

instance : Nonempty R.Index := by
  by_contra! h
  simpa [R.r_pos.ne'] using R.order.tr_mul 1 1

def copyLevel : ℕ := R.order.κ + 1

def Copy : Type := R.Γ ⧸ R.level R.copyLevel

instance : Group R.Copy := inferInstanceAs (Group (R.Γ ⧸ R.level R.copyLevel))

def copy : R.Γ →* R.Copy := QuotientGroup.mk' (R.level R.copyLevel)

theorem copy_surjective : Function.Surjective R.copy := QuotientGroup.mk'_surjective _

theorem copy_eq_copy {g h : R.Γ} : R.copy g = R.copy h ↔ g⁻¹ * h ∈ R.level R.copyLevel :=
  QuotientGroup.eq

theorem copy_eq_one {g : R.Γ} : R.copy g = 1 ↔ g ∈ R.level R.copyLevel := QuotientGroup.eq_one_iff g

theorem copy_eq_copy_iff_matrixMod {g h : R.Γ} :
    R.copy g = R.copy h ↔ matrixMod R.ρ R.copyLevel g = matrixMod R.ρ R.copyLevel h := by
  rw [copy_eq_copy, ← MonoidHom.eq_iff, eq_comm]

def liftCopy (c : R.Copy) : R.Γ := (R.copy_surjective c).choose

@[simp] theorem copy_liftCopy (c : R.Copy) : R.copy (R.liftCopy c) = c :=
  (R.copy_surjective c).choose_spec

instance : Fintype R.Copy :=
  .ofInjective (fun c => matrixMod R.ρ R.copyLevel (R.liftCopy c)) fun c c' h => by
    simpa using R.copy_eq_copy_iff_matrixMod.2 h

instance : DecidableEq R.Copy := Classical.decEq _

theorem index_level_copyLevel : (R.level R.copyLevel).index = Fintype.card R.Copy :=
  Nat.card_eq_fintype_card (α := R.Copy)

theorem pow_mul_coord (g : R.Γ) (i : R.Index) : (R.ℓ : ℤ_[R.ℓ]) ^ R.order.κ * R.order.coord g i =
    ∑ k, R.order.dual i k * R.tr (R.order.basis k * g) := by
  simp only [R.tr_mul_comm _ g, R.order.tr_mul g, mul_sum]
  rw [sum_comm]
  have (j : R.Index) : ∑ k, R.order.dual i k * (R.order.coord g j * R.tr (R.order.basis j * R.order.basis k)) =
      R.order.coord g j * if i = j then (R.ℓ : ℤ_[R.ℓ]) ^ R.order.κ else 0 := by
    rw [← R.order.sum_dual, mul_sum]
    exact sum_congr rfl fun k _ => by rw [R.tr_mul_comm]; ring
  simp only [this]
  simp [mul_comm]

theorem dvd_coord_sub {g : R.Γ} {j : R.Index} (h : R.copy g = R.copy (R.order.basis j))
    (i : R.Index) : (R.ℓ : ℤ_[R.ℓ]) ∣ R.order.coord g i - if i = j then 1 else 0 := by
  have ne : (R.ℓ : ℤ_[R.ℓ]) ^ R.order.κ ≠ 0 := pow_ne_zero _ (mod_cast R.prime.1.ne_zero)
  rw [← mul_dvd_mul_iff_left ne, mul_sub, pow_mul_coord, mul_boole, ← R.order.sum_dual,
    ← sum_sub_distrib, ← pow_succ]
  refine dvd_sum fun k _ => ?_
  rw [← mul_sub]
  refine Dvd.dvd.mul_left ?_ _
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff]
  change R.trMod R.copyLevel _ = R.trMod R.copyLevel _
  simp only [trMod_eq_trace, map_mul, R.copy_eq_copy_iff_matrixMod.1 h]

def base (i : R.Index) : R.Copy := R.copy (R.order.basis i)

theorem base_injective : Function.Injective R.base := fun i j h => by
  by_contra ne
  have := (R.dvd_coord_sub h i).sub (R.dvd_coord_sub (j := i) rfl i)
  exact PadicInt.prime_p.not_dvd_one (by simpa [ne] using this)

theorem exists_trMod_mul_eq (n : ℕ) {g : R.Γ} {j : R.Index} (h : R.copy g = R.base j) :
    ∃ μ : R.Index → ZMod (R.ℓ ^ n), ∀ x, R.trMod n (g * x) =
      R.trMod n (R.order.basis j * x) + R.ℓ * ∑ i, μ i * R.trMod n (R.order.basis i * x) := by
  choose μ hμ using R.dvd_coord_sub h
  refine ⟨fun i => PadicInt.toZModPow n (μ i), fun x => ?_⟩
  have : R.tr (g * x) = R.tr (R.order.basis j * x) + R.ℓ * ∑ i, μ i * R.tr (R.order.basis i * x) := by
    simp [R.order.tr_mul g, mul_sum, ← mul_assoc, ← hμ, sub_mul]
  simp [trMod, this]

theorem trMod_mul (n : ℕ) (g x : R.Γ) : R.trMod n (g * x) =
    ∑ i, PadicInt.toZModPow n (R.order.coord g i) * R.trMod n (R.order.basis i * x) := by
  simp [trMod, R.order.tr_mul g]

theorem sum_dual_mul_trMod (n : ℕ) (i j : R.Index) :
    ∑ k, PadicInt.toZModPow n (R.order.dual i k) * R.trMod n (R.order.basis k * R.order.basis j) =
      if i = j then (R.ℓ : ZMod (R.ℓ ^ n)) ^ R.order.κ else 0 := by
  simpa [trMod, apply_ite] using congrArg (PadicInt.toZModPow n) (R.order.sum_dual i j)

end FontaineMazurTheory.Traces.Rep
