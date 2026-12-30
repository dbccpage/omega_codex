import Gln.GaussianModel.QuaternionForms.Rings.PowerSeries.Main
import Gln.GaussianModel.QuaternionForms.Rings.Main
import Gln.GaussianModel.QuaternionForms.Length.Theorems

noncomputable section
namespace QuaternionForms.DiscComparison
open GaussianFoundations.Laurent Function Filter Finset MulOpposite
open PowerSeries (X C coeff)
open scoped PowerSeries

variable {R R' R'' : Type} [Ring R] [Ring R'] [Ring R''] {φ ψ : ℕ → R} {m n N : ℕ}

def tail (N : ℕ) : Submodule Rᵐᵒᵖ (ℕ → R) := .pi (Set.Iio N) fun _ => ⊥

theorem mem_tail : φ ∈ tail N ↔ ∀ m < N, φ m = 0 := .rfl
theorem tail_anti : Antitone (tail (R := R)) := fun _ _ l _ h m k => mem_tail.1 h m (lt_of_lt_of_le k l)

def unit (n : ℕ) : ℕ → R := Pi.single n 1

theorem unit_apply : (unit n m : R) = if m = n then 1 else 0 := Pi.single_apply ..
theorem unit_mem (h : N ≤ n) : (unit n : ℕ → R) ∈ tail N := mem_tail.2 fun m l => by simp [unit_apply, (l.trans_le h).ne]

theorem sub_mem_tail (φ : ℕ → R) (N) : φ - ∑ n ∈ range N, op (φ n) • unit n ∈ tail N := mem_tail.2 fun m l => by simp [unit_apply, l]

variable (R) in
def rows : Subring (Module.End Rᵐᵒᵖ (ℕ → R)) where
  carrier := {f | ∀ m, ∀ᶠ N in atTop, ∀ φ ∈ tail N, f φ ∈ tail m}
  zero_mem' := by simp
  one_mem' m := (eventually_ge_atTop m).mono fun _ l _ h => tail_anti l h
  add_mem' h k m := ((h m).and (k m)).mono fun _ l φ t => add_mem (l.1 φ t) (l.2 φ t)
  neg_mem' h := by simpa using h
  mul_mem' h k m := let ⟨n, h⟩ := (h m).exists; (k n).mono fun _ l φ t => h _ (l φ t)

variable (R) in
def Row : Type := rows R

namespace Row

instance instRing : Ring (Row R) := inferInstanceAs (Ring (rows R))
def lin (f : Row R) : Module.End Rᵐᵒᵖ (ℕ → R) := f.1
instance : FunLike (Row R) (ℕ → R) (ℕ → R) := ⟨fun f => f.lin, fun _ _ h => Subtype.ext (DFunLike.coe_injective h)⟩

instance : LinearMapClass (Row R) Rᵐᵒᵖ (ℕ → R) (ℕ → R) where
  map_add f := f.lin.map_add
  map_smulₛₗ f := f.lin.map_smul

variable (f g : Row R)

@[simp] theorem lin_apply : f.lin φ = f φ := rfl
@[simp] theorem mul_apply : (f * g) φ = f (g φ) := rfl
@[simp] theorem add_apply : (f + g) φ = f φ + g φ := rfl
@[simp] theorem one_apply : (1 : Row R) φ = φ := rfl
@[simp] theorem zero_apply : (0 : Row R) φ = 0 := rfl

@[simp] theorem sum_apply {ι} (s : Finset ι) (f : ι → Row R) : (∑ i ∈ s, f i) φ = ∑ i ∈ s, f i φ :=
  map_sum (AddMonoidHom.mk' (fun f : Row R => f φ) fun _ _ => rfl) f s

theorem eventually (m) : ∀ᶠ N in atTop, ∀ φ ∈ tail N, f φ ∈ tail m := f.2 m

def entry (m n : ℕ) : R := f (unit n) m

theorem eventually_sum (m) : ∀ᶠ N in atTop, ∀ φ, f φ m = ∑ n ∈ range N, f.entry m n * φ n :=
  (f.eventually (m + 1)).mono fun N h φ => by simpa [sub_eq_zero, entry] using mem_tail.1 (h _ (sub_mem_tail φ N)) m (by simp)

theorem eventually_entry (m) : ∀ᶠ n in atTop, f.entry m n = 0 :=
  (f.eventually (m + 1)).mono fun _ h => mem_tail.1 (h _ (unit_mem le_rfl)) m (by simp)

variable {f g} in
@[ext] theorem ext (h : ∀ m n, f.entry m n = g.entry m n) : f = g := DFunLike.ext _ _ fun φ => funext fun m => by
  obtain ⟨N, a, b⟩ := ((f.eventually_sum m).and (g.eventually_sum m)).exists
  simp [a, b, h]

theorem exists_entry (M : ℕ → ℕ → R) (h : ∀ m, ∀ᶠ n in atTop, M m n = 0) : ∃ f : Row R, f.entry = M := by
  choose b h using fun m => eventually_atTop.1 (h m)
  refine ⟨⟨⟨⟨fun φ m => ∑ n ∈ range (b m), M m n * φ n, fun _ _ => ?_⟩, fun _ _ => ?_⟩, fun m => ?_⟩, funext₂ fun m n => ?_⟩
  · ext; simp [mul_add, sum_add_distrib]
  · ext; simp [sum_mul, mul_assoc]
  · filter_upwards [(Set.finite_Iio m).eventually_all.2 fun i _ => eventually_ge_atTop (b i)] with N l φ t
    exact mem_tail.2 fun i k => sum_eq_zero (f := fun n => M i n * φ n) fun n r => by rw [mem_tail.1 t n ((mem_range.1 r).trans_le (l i k)), mul_zero]
  · change ∑ l ∈ range (b m), M m l * unit n l = _
    simp +contextual [unit_apply, h]

def mapFun (c : R →+* R') : Row R' := (exists_entry (fun m n => c (f.entry m n)) fun m => (f.eventually_entry m).mono (by simp +contextual)).choose

@[simp] theorem entry_mapFun (c : R →+* R') : (f.mapFun c).entry m n = c (f.entry m n) := by
  unfold mapFun; generalize_proofs h; rw [h.choose_spec]

theorem mapFun_apply (c : R →+* R') : f.mapFun c (c ∘ φ) = c ∘ f φ := funext fun m => by
  obtain ⟨N, a, b⟩ := ((f.eventually_sum m).and ((f.mapFun c).eventually_sum m)).exists
  simp [a, b]

def map (c : R →+* R') : Row R →+* Row R' := .mk' ⟨⟨(·.mapFun c), ext fun m n => by rw [entry_mapFun]; simp [entry, unit_apply]⟩,
    fun f g => ext fun m n => by
      have : g.mapFun c (unit n) = c ∘ g (unit n) := funext fun _ => g.entry_mapFun c
      simp only [entry_mapFun]; simp [entry, this, mapFun_apply]⟩
  fun f g => ext fun m n => ((f + g).entry_mapFun c).trans ((map_add c _ _).trans (congrArg₂ _ (f.entry_mapFun c) (g.entry_mapFun c)).symm)

variable (c : R →+* R')

@[simp] theorem entry_map : (map c f).entry m n = c (f.entry m n) := f.entry_mapFun c
theorem map_apply : map c f (c ∘ φ) = c ∘ f φ := f.mapFun_apply c
theorem map_unit : map c f (unit n) = c ∘ f (unit n) := funext fun _ => f.entry_map c
theorem map_map (d : R' →+* R'') : map d (map c f) = map (d.comp c) f := by ext; simp

end Row

def ser : (ℕ → R) ≃+ R⟦X⟧ := ⟨⟨PowerSeries.mk, fun f n => coeff n f, fun _ => by simp, fun _ => by ext; simp⟩, fun _ _ => by ext; simp⟩

variable {f g : R⟦X⟧} {a : R} {I J : RIdeal R⟦X⟧}

@[simp] theorem coeff_ser : coeff n (ser φ) = φ n := PowerSeries.coeff_mk ..
theorem ser_symm_apply : ser.symm f n = coeff n f := rfl
@[simp] theorem ser_smul (a : Rᵐᵒᵖ) : ser (a • φ) = ser φ * C a.unop := by ext; simp
@[simp] theorem ser_unit : ser (unit n : ℕ → R) = X ^ n := by ext; simp [unit_apply, PowerSeries.coeff_X_pow]
theorem mem_tail_iff_dvd : φ ∈ tail N ↔ X ^ N ∣ ser φ := by simp [mem_tail, PowerSeries.X_pow_dvd_iff]

def toeplitzFun (f : R⟦X⟧) : Row R := ⟨⟨⟨fun φ => ser.symm (f * ser φ), by simp [mul_add]⟩, fun _ _ => ser.injective (by simp [mul_assoc])⟩,
  fun m => (eventually_ge_atTop m).mono fun N l φ h => by
    obtain ⟨q, e⟩ := mem_tail_iff_dvd.1 (tail_anti l h)
    exact mem_tail_iff_dvd.2 ⟨f * q, by simpa [e] using (PowerSeries.commute_X_pow f m).left_comm q⟩⟩

def toeplitzHom : R⟦X⟧ →+* Row R :=
  have h (f : R⟦X⟧) (φ) : toeplitzFun f φ = ser.symm (f * ser φ) := rfl
  .mk' ⟨⟨toeplitzFun, DFunLike.ext _ _ (by simp [h])⟩, fun _ _ => DFunLike.ext _ _ (by simp [h, mul_assoc])⟩ fun _ _ => DFunLike.ext _ _ (by simp [h, add_mul])

@[simp] theorem ser_toeplitz : ser (toeplitzHom f φ) = f * ser φ := ser.apply_symm_apply (f * ser φ)
theorem toeplitzHom_apply : toeplitzHom f φ m = coeff m (f * ser φ) := rfl
@[simp] theorem toeplitz_C : toeplitzHom (C a) φ m = a * φ m := by simp [toeplitzHom_apply]
theorem entry_toeplitz : (toeplitzHom f).entry m n = if n ≤ m then coeff (m - n) f else 0 := by simp [Row.entry, toeplitzHom_apply, PowerSeries.coeff_mul_X_pow']
theorem toeplitz_injective : Injective (toeplitzHom (R := R)) := fun f g h => by simpa using congrArg (fun F : Row R => ser (F (unit 0))) h
@[simp] theorem map_toeplitz (c : R →+* R') : Row.map c (toeplitzHom f) = toeplitzHom (PowerSeries.map c f) := by ext; simp [entry_toeplitz, apply_ite c]

theorem eq_toeplitz_of_commute_X {M : Row R} (h : Commute M (toeplitzHom X)) : M = toeplitzHom (ser (M (unit 0))) := Row.ext fun m n => by
  have e : unit n = toeplitzHom (X ^ n : R⟦X⟧) (unit 0) := ser.injective (by rw [ser_toeplitz]; simp)
  refine congrFun (ser.injective ?_) m
  rw [ser_toeplitz, ser_unit, e, ← Row.mul_apply, map_pow, h.pow_right n, Row.mul_apply, ← map_pow, ser_toeplitz, PowerSeries.commute_X_pow]

def serMap : (ℕ → R) →ₛₗ[(C : R →+* R⟦X⟧).op] R⟦X⟧ := ⟨ser.toAddHom, fun a _ => ser_smul a⟩

def vecs (I : RIdeal R⟦X⟧) : Submodule Rᵐᵒᵖ (ℕ → R) := I.comap serMap

@[simp] theorem mem_vecs : φ ∈ vecs I ↔ ser φ ∈ I := .rfl

theorem along_eq (G : Gauge Rᵐᵒᵖ) (I J : RIdeal R⟦X⟧) : G.along MvPowerSeries.C I J = G (vecs I) (vecs J) :=
  G.comap_apply serMap (fun _ m => Submodule.mem_sup_left (S := I) m) fun f m => ⟨ser.symm f, by simpa, by simp [serMap]⟩

namespace Row
variable [MulSemiringAction 𝔖 R] {g : 𝔖} (f : Row R) {γ : Type*} [MulAction 𝔖 γ] {z : γ}

instance : SMul 𝔖 (Row R) := ⟨fun g => map (MulSemiringAction.toRingHom 𝔖 R g)⟩

@[simp] theorem entry_smul : (g • f).entry m n = g • f.entry m n := entry_map ..

instance : MulSemiringAction 𝔖 (Row R) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_smul]
  smul_zero _ := map_zero (map _)
  smul_add _ := map_add (map _)
  smul_one _ := map_one (map _)
  smul_mul _ := map_mul (map _)

@[simp] theorem smul_apply_smul : (g • f) (g • φ) = g • f φ := f.map_apply (MulSemiringAction.toRingHom 𝔖 R g)
theorem smul_apply : (g • f) φ = g • f (g⁻¹ • φ) := by rw [← smul_apply_smul, smul_inv_smul]

instance [Nominal R] : Nominal (Row R) := ⟨fun f => (Nominal.lies f.entry).of fun _ e => ext fun m n => by simpa using congrFun₂ e m n⟩

variable {f}

theorem entry_apart (h : f ⫫ z) : f.entry m n ⫫ z := h.of fun g e => by rw [← entry_smul, e]
theorem apply_apart (h : f ⫫ z) (k : φ ⫫ z) : f φ ⫫ z := h.of₂ k fun g a b => by rw [← smul_apply_smul, a, b]

@[simp] theorem smul_map [MulSemiringAction 𝔖 R'] (c : R →ᵣ R') : g • map c.toRingHom f = map c.toRingHom (g • f) := by ext; simp
@[simp] theorem smul_toeplitz (f : R⟦X⟧) : g • toeplitzHom f = toeplitzHom (g • f) := map_toeplitz _
@[simp] theorem smul_ser : g • ser φ = ser (g • φ) := by ext; simp
@[simp] theorem smul_unit : g • (unit n : ℕ → R) = unit n := by ext; simp [unit_apply]

end Row
end QuaternionForms.DiscComparison
