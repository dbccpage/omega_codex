import Gln.GaussianModel.QuaternionForms.Rings.Main
import Gln.GaussianModel.QuaternionForms.Rings.PowerSeries.Substitution

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Function MvPowerSeries

variable {σ τ A B D : Type} [Ring A] [Ring B] [Ring D] [MulSemiringAction 𝔖 A] [MulSemiringAction 𝔖 B] [MulSemiringAction 𝔖 D]
  {γ : Type*} [MulAction 𝔖 γ] {z : γ} {a : A} {g : 𝔖} {f : MvPowerSeries σ A} {p : PowerSeries A} {S : Set Site}

namespace Series

instance instSMulSymMvPowerSeries : SMul 𝔖 (MvPowerSeries σ A) := ⟨fun g => map (MulSemiringAction.toRingHom 𝔖 A g)⟩

theorem copy_def : g • f = map (MulSemiringAction.toRingHom 𝔖 A g) f := rfl
@[simp] theorem coeff_copy (n) : coeff n (g • f) = g • coeff n f := rfl
@[simp] theorem coeff_copy₁ (n) : PowerSeries.coeff n (g • p) = g • PowerSeries.coeff n p := rfl
@[simp] theorem constantCoeff_copy : constantCoeff (g • f) = g • constantCoeff f := rfl
@[simp] theorem constantCoeff_copy₁ : PowerSeries.constantCoeff (g • p) = g • PowerSeries.constantCoeff p := rfl

instance instMulSemiringActionSymMvPowerSeries : MulSemiringAction 𝔖 (MvPowerSeries σ A) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_smul]
  smul_zero _ := by simp [copy_def]
  smul_add _ _ _ := by simp [copy_def]
  smul_one _ := by simp [copy_def]
  smul_mul _ _ _ := by simp [copy_def]

@[simp] theorem copy_C : g • (C a : MvPowerSeries σ A) = C (g • a) := map_C ..
@[simp] theorem copy_X (i : σ) : g • (X i : MvPowerSeries σ A) = X i := map_X ..
@[simp] theorem copy_monomial (n : σ →₀ ℕ) : g • monomial n a = monomial n (g • a) := map_monomial ..
@[simp] theorem copy_C₁ : g • PowerSeries.C a = PowerSeries.C (g • a) := copy_C
@[simp] theorem copy_X₁ : g • (PowerSeries.X : PowerSeries A) = PowerSeries.X := copy_X _
@[simp] theorem copy_monomial₁ (n) : g • PowerSeries.monomial n a = PowerSeries.monomial n (g • a) := copy_monomial _
@[simp] theorem copy_rename (e : σ ↪ τ) : g • Series.rename e f = Series.rename e (g • f) := Series.map_rename ..
@[simp] theorem copy_inVar (i : σ) : g • inVar i p = inVar i (g • p) := copy_rename _
@[simp] theorem copy_curry (f : MvPowerSeries (σ ⊕ τ) A) : g • Series.curry f = Series.curry (g • f) := rfl

@[simp] theorem copy_uncurry (f : MvPowerSeries σ (MvPowerSeries τ A)) : g • Series.uncurry f = Series.uncurry (g • f) :=
  Series.curry.injective (by rw [← copy_curry]; simp)

theorem lies_coeff (l : Lies S f) (n) : Lies S (coeff n f) := l.of fun g e => by rw [← coeff_copy, e]
theorem lies_iff [Countable σ] : Lies S f ↔ ∀ n, Lies S (coeff n f) := lies_pi (x := fun n => coeff n f)

theorem lies_iff₁ : Lies S p ↔ ∀ n, Lies S (PowerSeries.coeff n p) :=
  ⟨fun l _ => lies_coeff l _, fun l => lies_iff.2 fun n => PowerSeries.coeff_def (R := A) (s := n) rfl ▸ l _⟩

instance instNominalMvPowerSeriesOfCountable [Countable σ] [Nominal A] : Nominal (MvPowerSeries σ A) := ⟨fun _ => lies_iff.2 fun _ => Nominal.lies _⟩

theorem coeff_apart {n} (h : f ⫫ z) : coeff n f ⫫ z := h.of fun g e => by rw [← coeff_copy, e]
theorem coeff_apart₁ {n} (h : p ⫫ z) : PowerSeries.coeff n p ⫫ z := coeff_apart h
theorem constantCoeff_apart (h : f ⫫ z) : constantCoeff f ⫫ z := coeff_apart h
theorem constantCoeff_apart₁ (h : p ⫫ z) : PowerSeries.constantCoeff p ⫫ z := coeff_apart h
theorem C_apart (h : a ⫫ z) : (C a : MvPowerSeries σ A) ⫫ z := h.of (by simp +contextual)
theorem C_apart₁ (h : a ⫫ z) : PowerSeries.C a ⫫ z := C_apart h
theorem monomial_apart {n : σ →₀ ℕ} (h : a ⫫ z) : monomial n a ⫫ z := h.of (by simp +contextual)
theorem monomial_apart₁ {n} (h : a ⫫ z) : PowerSeries.monomial n a ⫫ z := monomial_apart h
@[simp] theorem X_apart [Nominal γ] {i : σ} : (X i : MvPowerSeries σ A) ⫫ z := .of_fixed (by simp)
@[simp] theorem X_apart₁ [Nominal γ] : (PowerSeries.X : PowerSeries A) ⫫ z := X_apart
theorem rename_apart {e : σ ↪ τ} (h : f ⫫ z) : Series.rename e f ⫫ z := h.of (by simp +contextual)
theorem inVar_apart {i : σ} (h : p ⫫ z) : inVar i p ⫫ z := rename_apart h
theorem curry_apart {f : MvPowerSeries (σ ⊕ τ) A} (h : f ⫫ z) : Series.curry f ⫫ z := h.of (by simp +contextual)
theorem uncurry_apart {f : MvPowerSeries σ (MvPowerSeries τ A)} (h : f ⫫ z) : Series.uncurry f ⫫ z := h.of (by simp +contextual)

theorem commute_of_coeff {A : Type} [Ring A] {f h : MvPowerSeries σ A} (c : ∀ m n, Commute (coeff m f) (coeff n h)) : Commute f h := by
  classical
  ext n; rw [coeff_mul, coeff_mul, ← Finsupp.sum_antidiagonal_swap n fun p q => coeff q h * coeff p f]
  exact Finset.sum_congr rfl fun _ _ => c _ _

instance {R : Type} [NRing R] [Countable σ] : NRing (MvPowerSeries σ R) where
  lies := Nominal.lies
  commute h := commute_of_coeff fun _ _ => (coeff_apart (coeff_apart h.symm).symm).comm

variable (σ A) in
def constHom : A →ᵣ MvPowerSeries σ A := ⟨C, by simp⟩

variable (σ A) in
def constantCoeffHom : MvPowerSeries σ A →ᵣ A := ⟨constantCoeff, by simp⟩

def renameHom (e : σ ↪ τ) : MvPowerSeries σ A →ᵣ MvPowerSeries τ A := ⟨Series.rename e, by simp⟩
def inVarHom (i : σ) : PowerSeries A →ᵣ MvPowerSeries σ A := ⟨inVar i, by simp⟩
def curryHom : MvPowerSeries (σ ⊕ τ) A →ᵣ MvPowerSeries σ (MvPowerSeries τ A) := ⟨Series.curry.toRingHom, by simp⟩
def uncurryHom : MvPowerSeries σ (MvPowerSeries τ A) →ᵣ MvPowerSeries (σ ⊕ τ) A := ⟨Series.uncurry, by simp⟩

@[simp] theorem constHom_apply : constHom σ A a = C a := rfl
@[simp] theorem constantCoeffHom_apply : constantCoeffHom σ A f = constantCoeff f := rfl
@[simp] theorem renameHom_apply (e : σ ↪ τ) : renameHom e f = Series.rename e f := rfl
@[simp] theorem inVarHom_apply (i : σ) : inVarHom i p = inVar i p := rfl
@[simp] theorem curryHom_apply (f : MvPowerSeries (σ ⊕ τ) A) : curryHom f = Series.curry f := rfl
@[simp] theorem uncurryHom_apply (f : MvPowerSeries σ (MvPowerSeries τ A)) : uncurryHom f = Series.uncurry f := rfl

theorem _root_.QuaternionForms.NHom.Serves.series [Countable σ] {φ : A →ᵣ B} (h : φ.Serves) : ((constHom σ B).comp φ).Serves := fun g T x c k => by
  obtain ⟨j, s⟩ := exists_surjective_nat (ℕ × (σ →₀ ℕ))
  obtain ⟨θ, u, l, e⟩ := h g T (fun n => coeff (j n).2 (x (j n).1)) c k
  exact ⟨θ, u, l, fun n => ext fun m => let ⟨i, r⟩ := s (n, m); by simpa [r] using e i⟩

instance {R : Type} [NRing R] [h : HasConst R] [Countable σ] : HasConst (MvPowerSeries σ R) := let ⟨k, _, _, s⟩ := h.out; ⟨k, _, _, s.series⟩

end Series

open Series

def NHom.series (φ : A →ᵣ B) : MvPowerSeries σ A →ᵣ MvPowerSeries σ B := ⟨map φ.toRingHom, fun _ _ => by ext; simp⟩

namespace NHom
variable (φ : A →ᵣ B)

theorem series_apply : φ.series f = map φ.toRingHom f := rfl
theorem series_apply₁ : φ.series p = PowerSeries.map φ.toRingHom p := rfl
@[simp] theorem coeff_series (n) : coeff n (φ.series f) = φ (coeff n f) := rfl
@[simp] theorem coeff_series₁ (n) : PowerSeries.coeff n (φ.series p) = φ (PowerSeries.coeff n p) := rfl
@[simp] theorem constantCoeff_series : constantCoeff (φ.series f) = φ (constantCoeff f) := rfl
@[simp] theorem series_C : φ.series (σ := σ) (C a) = C (φ a) := map_C ..
@[simp] theorem series_X (i : σ) : φ.series (X i) = X i := map_X ..
@[simp] theorem series_monomial (n : σ →₀ ℕ) : φ.series (monomial n a) = monomial n (φ a) := map_monomial ..
@[simp] theorem series_C₁ : φ.series (PowerSeries.C a) = PowerSeries.C (φ a) := series_C _
@[simp] theorem series_X₁ : φ.series PowerSeries.X = PowerSeries.X := series_X _ _
@[simp] theorem series_monomial₁ (n) : φ.series (PowerSeries.monomial n a) = PowerSeries.monomial n (φ a) := series_monomial _ _
@[simp] theorem series_rename (e : σ ↪ τ) : φ.series (Series.rename e f) = Series.rename e (φ.series f) := Series.map_rename ..
@[simp] theorem series_inVar (i : σ) : φ.series (inVar i p) = inVar i (φ.series p) := series_rename _ _
@[simp] theorem series_id : (NHom.id A).series f = f := rfl
@[simp] theorem series_series (ψ : B →ᵣ D) : ψ.series (φ.series f) = (ψ.comp φ).series f := rfl

end NHom

namespace Act

def subst (ρ : Act A (MvPowerSeries τ B)) (e : σ ↪ τ) : Act (MvPowerSeries σ A) (MvPowerSeries τ B) :=
  ⟨Series.subst ρ.toNonUnitalRingHom e, ρ.exists_sites.imp fun _ h => ⟨h.1, fun g k f => by
    ext n; simp only [coeff_copy, Series.coeff_subst, h.2 g k, Finset.smul_sum]⟩⟩

abbrev bind (ρ : Act A (MvPowerSeries σ B)) : Act (MvPowerSeries σ A) (MvPowerSeries σ B) := ρ.subst (.refl σ)

section
variable (ρ : Act A (MvPowerSeries τ B)) (e : σ ↪ τ)

theorem subst_apply : ρ.subst e f = Series.subst ρ.toNonUnitalRingHom e f := rfl
@[simp] theorem subst_C : ρ.subst e (C a) = ρ a := Series.subst_C ..
@[simp] theorem subst_X (i) : ρ.subst e (X i) = ρ 1 * X (e i) := Series.subst_X ..
@[simp] theorem subst_C₁ (e : Unit ↪ τ) : ρ.subst e (PowerSeries.C a) = ρ a := subst_C ..
@[simp] theorem subst_X₁ (e : Unit ↪ τ) : ρ.subst e PowerSeries.X = ρ 1 * X (e ()) := subst_X ..
theorem subst_one : ρ.subst e 1 = ρ 1 := Series.subst_one ..
instance [ρ.Unital] : (ρ.subst e).Unital := ⟨by simp [subst_one]⟩
@[simp] theorem smul_subst : g • ρ.subst e = (g • ρ).subst e := by ext f n; simp [smul_apply, subst_apply, Series.coeff_subst, Finset.smul_sum]
theorem subst_apart (h : ρ ⫫ z) : ρ.subst e ⫫ z := h.of (by simp +contextual)

theorem subst_rename {υ : Type} [Finite υ] (d : υ ↪ σ) (f : MvPowerSeries υ A) : ρ.subst e (Series.rename d f) = ρ.subst (d.trans e) f :=
  Series.hom_ext ((ρ.subst e).comp (renameHom d).toAct) (ρ.subst (d.trans e)) (by simp) (by simp) (by simp) f

end

def series (ρ : Act A B) : Act (MvPowerSeries σ A) (MvPowerSeries σ B) where
  toFun f n := ρ (coeff n f)
  map_zero' := funext fun _ => map_zero ρ
  map_add' _ _ := funext fun _ => map_add ρ ..
  map_mul' f h := MvPowerSeries.ext fun n => by
    classical
    change ρ (coeff n (f * h)) = _; simp only [coeff_mul, map_sum, map_mul]; rfl
  exists_sites := ρ.exists_sites.imp fun _ h => ⟨h.1, fun g k _ => funext fun _ => h.2 g k _⟩

variable (ρ : Act A B)

@[simp] theorem coeff_series (n) : coeff n (ρ.series f) = ρ (coeff n f) := rfl
@[simp] theorem coeff_series₁ (n) : PowerSeries.coeff n (ρ.series p) = ρ (PowerSeries.coeff n p) := rfl
@[simp] theorem series_monomial (n : σ →₀ ℕ) : ρ.series (monomial n a) = monomial n (ρ a) := by classical ext; simp [coeff_monomial, apply_ite ρ]
@[simp] theorem series_C : ρ.series (σ := σ) (C a) = C (ρ a) := ρ.series_monomial 0
@[simp] theorem series_X [ρ.Unital] (i : σ) : ρ.series (X i) = X i := by simp [X_def]
@[simp] theorem series_C₁ : ρ.series (PowerSeries.C a) = PowerSeries.C (ρ a) := series_C _
@[simp] theorem series_X₁ [ρ.Unital] : ρ.series PowerSeries.X = PowerSeries.X := series_X _ _
theorem series_one : ρ.series (σ := σ) 1 = C (ρ 1) := ρ.series_C (a := 1)
instance [ρ.Unital] : (ρ.series (σ := σ)).Unital := ⟨by simp [series_one]⟩
theorem series_apply [ρ.Unital] : ρ.series f = map ρ.toRingHom f := rfl
@[simp] theorem smul_series : g • ρ.series (σ := σ) = (g • ρ).series := rfl
theorem series_apart (h : ρ ⫫ z) : ρ.series (σ := σ) ⫫ z := h.of (by simp +contextual)

@[simp] theorem series_rename (e : σ ↪ τ) : ρ.series (Series.rename e f) = Series.rename e (ρ.series f) := by
  ext n; exact (coeff_rename_of e f ρ (map_zero ρ) (by simp) n).symm

@[simp] theorem series_inVar (i : σ) : ρ.series (inVar i p) = inVar i (ρ.series p) := series_rename _ _

end Act

macro_rules | `(tactic| apart_step) => `(tactic| with_reducible first
  | exact X_apart | exact X_apart₁ | apply C_apart | apply C_apart₁ | apply coeff_apart | apply coeff_apart₁ | apply constantCoeff_apart
  | apply constantCoeff_apart₁ | apply monomial_apart | apply monomial_apart₁ | apply rename_apart | apply inVar_apart | apply curry_apart
  | apply uncurry_apart | apply Act.subst_apart | apply Act.series_apart)

end QuaternionForms
