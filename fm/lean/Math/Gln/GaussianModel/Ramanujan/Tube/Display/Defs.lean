import Gln.GaussianModel.Ramanujan.Tube.WittVectors.Parahoric
import Gln.GaussianModel.Ramanujan.Tube.WittVectors.Perfect

noncomputable section
namespace RamanujanBound.Tube
open RamanujanBound.Witt Matrix

structure Setup where
  F : Local
  k : Type
  [field : Field k]
  [closed : IsAlgClosed k]
  [algebra : Algebra F.𝔽 k]
  m : ℕ
  two_le : 2 ≤ F.f

namespace Setup
attribute [instance] field closed algebra
variable (𝔖 : Setup) (S : Type) [CommRing S] [Algebra 𝔖.k S] {S' S'' : Type} [CommRing S'] [Algebra 𝔖.k S'] [CommRing S''] [Algebra 𝔖.k S'']

instance : CharP 𝔖.k 𝔖.F.p := charP_of_injective_algebraMap' 𝔖.F.𝔽 _

abbrev N : Type := Fin (𝔖.m + 1)
abbrev first : Finset 𝔖.N := {0}
abbrev Dir : Type := Fin 𝔖.m ⊕ Fin 𝔖.m
abbrev L : Type := FractionRing (𝔖.F.W 𝔖.k)

def ι₀ : 𝔖.F.𝔽 →+* S := (algebraMap 𝔖.k S).comp (algebraMap _ _)
def ι₁ : 𝔖.F.𝔽 →+* S := (frob (𝔖.ι₀ S) 1).comp (𝔖.ι₀ S)
abbrev W₀ : Type := Witt (𝔖.ι₀ S)
abbrev W₁ : Type := Witt (𝔖.ι₁ S)

theorem step₀ : Step (𝔖.ι₀ S) (𝔖.ι₁ S) 0 := fun _ => rfl

theorem step₁ : Step (𝔖.ι₁ S) (𝔖.ι₀ S) (𝔖.F.f - 2) := fun c => by
  have := 𝔖.two_le
  rw [ι₁, RingHom.comp_apply, frob_apply, frob_apply, ← pow_mul, ← pow_add, ← map_pow, 𝔖.F.pow_p_pow (Eq.dvd (by omega))]

abbrev Gauge : Type := (ParahoricSubring (𝔖.ι₀ S) 𝔖.firstᶜ)ˣ × (ParahoricSubring (𝔖.ι₁ S) 𝔖.first)ˣ

def σL : 𝔖.L →+* 𝔖.L := IsFractionRing.map (A := 𝔖.F.W 𝔖.k) (j := σ.toRingHom) σ_bijective.1
def ϖL : 𝔖.L := algebraMap 𝔖.F.O _ 𝔖.F.ϖ

variable {S}

theorem map_ι₀ (a : S →ₐ[𝔖.k] S') (c : 𝔖.F.𝔽) : a.toRingHom (𝔖.ι₀ S c) = 𝔖.ι₀ S' c := a.commutes _
theorem map_ι₁ (a : S →ₐ[𝔖.k] S') (c : 𝔖.F.𝔽) : a.toRingHom (𝔖.ι₁ S c) = 𝔖.ι₁ S' c := by simp [ι₁, ι₀]

def point (s : S →ₐ[𝔖.k] 𝔖.k) : 𝔖.W₀ S →ₐ[𝔖.F.O] 𝔖.F.W 𝔖.k := Witt.map s.toRingHom (by simp [ι₀])
def map₀ (a : S →ₐ[𝔖.k] S') : 𝔖.W₀ S →ₐ[𝔖.F.O] 𝔖.W₀ S' := Witt.map a.toRingHom (𝔖.map_ι₀ a)
def map₁ (a : S →ₐ[𝔖.k] S') : 𝔖.W₁ S →ₐ[𝔖.F.O] 𝔖.W₁ S' := Witt.map a.toRingHom (𝔖.map_ι₁ a)

def val (s : S →ₐ[𝔖.k] 𝔖.k) : 𝔖.W₀ S →ₐ[𝔖.F.O] 𝔖.L :=
  (IsScalarTower.toAlgHom _ (𝔖.F.W 𝔖.k) _).comp (𝔖.point s)

variable {𝔖} (a : S →ₐ[𝔖.k] S') (b : S' →ₐ[𝔖.k] S'')

@[simp] theorem coeff_map₀ (x : 𝔖.W₀ S) (i : ℕ) : (𝔖.map₀ a x).coeff i = a (x.coeff i) := rfl
@[simp] theorem coeff_map₁ (x : 𝔖.W₁ S) (i : ℕ) : (𝔖.map₁ a x).coeff i = a (x.coeff i) := rfl
@[simp] theorem res_map₀ (x : 𝔖.W₀ S) : res (𝔖.map₀ a x) = a (res x) := rfl
@[simp] theorem res_map₁ (x : 𝔖.W₁ S) : res (𝔖.map₁ a x) = a (res x) := rfl
@[simp] theorem map₀_teich (x : S) : 𝔖.map₀ a (teich _ x) = teich _ (a x) := map_teich ..
@[simp] theorem map₁_teich (x : S) : 𝔖.map₁ a (teich _ x) = teich _ (a x) := map_teich ..
@[simp] theorem val_map₀ (s : S' →ₐ[𝔖.k] 𝔖.k) (x : 𝔖.W₀ S) : 𝔖.val s (𝔖.map₀ a x) = 𝔖.val (s.comp a) x := rfl
@[simp] theorem val_ϖ (s : S →ₐ[𝔖.k] 𝔖.k) : 𝔖.val s (ϖ _) = 𝔖.ϖL := AlgHom.commutes ..
theorem val_σ (s : S →ₐ[𝔖.k] 𝔖.k) (x : 𝔖.W₀ S) : 𝔖.val s (σ x) = 𝔖.σL (𝔖.val s x) := by
  simp only [val, σL, IsFractionRing.map, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, IsLocalization.map_eq]
  exact congrArg _ (map_σ ..)
theorem ϖL_ne_zero : 𝔖.ϖL ≠ 0 := (IsFractionRing.injective (𝔖.F.W 𝔖.k) 𝔖.L).ne isRegular_ϖ.ne_zero |>.trans_eq (map_zero _)
theorem map₁_φ (x : 𝔖.W₀ S) : 𝔖.map₁ a ((𝔖.step₀ S).φ x) = (𝔖.step₀ S').φ (𝔖.map₀ a x) := by ext; simp
theorem map₀_φ (x : 𝔖.W₁ S) : 𝔖.map₀ a ((𝔖.step₁ S).φ x) = (𝔖.step₁ S').φ (𝔖.map₁ a x) := by ext; simp

theorem φ_φ (x : 𝔖.W₀ S) : (𝔖.step₁ S).φ ((𝔖.step₀ S).φ x) = σ x := by
  have := 𝔖.two_le
  ext; rw [Step.coeff_φ, Step.coeff_φ, coeff_σ, 𝔖.F.q_eq, ← pow_mul, ← pow_add]; congr 2; omega

namespace Gauge
def lin₀ : 𝔖.Gauge S →* GL 𝔖.N (𝔖.W₀ S) := (Units.map (Subring.subtype _).toMonoidHom).comp (.fst ..)
def lin₁ : 𝔖.Gauge S →* GL 𝔖.N (𝔖.W₁ S) := (Units.map (Subring.subtype _).toMonoidHom).comp (.snd ..)
def Φ₀ : 𝔖.Gauge S →* GL 𝔖.N (𝔖.W₁ S) := (Units.map (𝔖.step₀ S).Φ.toMonoidHom).comp (.fst ..)
def Φ₁ : 𝔖.Gauge S →* GL 𝔖.N (𝔖.W₀ S) := (Units.map (𝔖.step₁ S).Φ.toMonoidHom).comp (.snd ..)

def map : 𝔖.Gauge S →* 𝔖.Gauge S' :=
  (Units.map (ParahoricSubring.map a.toRingHom (𝔖.map_ι₀ a)).toMonoidHom).prodMap (Units.map (ParahoricSubring.map a.toRingHom (𝔖.map_ι₁ a)).toMonoidHom)

variable (h : 𝔖.Gauge S)

@[simp] theorem res_lin₀ (i : Fin 𝔖.m) : res (lin₀ h i.succ 0) = 0 := h.1.1.2 _ (by simp) _ (by simp)
@[simp] theorem res_lin₁ (i : Fin 𝔖.m) : res (lin₁ h 0 i.succ) = 0 := h.2.1.2 _ (by simp) _ (by simp)
theorem coe_Φ₀ : (Φ₀ h).1 = (𝔖.step₀ S).conj 𝔖.firstᶜ (lin₀ h) := rfl
theorem coe_Φ₁ : (Φ₁ h).1 = (𝔖.step₁ S).conj 𝔖.first (lin₁ h) := rfl
theorem lin₀_map : lin₀ (map a h) = .map (𝔖.map₀ a).toRingHom (lin₀ h) := rfl
theorem lin₁_map : lin₁ (map a h) = .map (𝔖.map₁ a).toRingHom (lin₁ h) := rfl
theorem Φ₀_map : Φ₀ (map a h) = .map (𝔖.map₁ a).toRingHom (Φ₀ h) := Units.ext (Step.map_conj _ _ _ (𝔖.map_ι₀ a) (𝔖.map_ι₁ a) _).symm
theorem Φ₁_map : Φ₁ (map a h) = .map (𝔖.map₀ a).toRingHom (Φ₁ h) := Units.ext (Step.map_conj _ _ _ (𝔖.map_ι₁ a) (𝔖.map_ι₀ a) _).symm

def tangent : 𝔖.Gauge S →* Matrix 𝔖.Dir 𝔖.Dir S where
  toFun h := fromBlocks (.of fun i j => res (lin₀ h i.succ j.succ) * res (lin₀ h⁻¹ 0 0)) 0 0
    (.of fun i j => res (lin₁ h 0 0) * res (lin₁ h⁻¹ j.succ i.succ))
  map_one' := by ext (i | i) (j | j) <;> simp [one_apply, eq_comm]
  map_mul' g h := by
    ext (i | i) (j | j) <;> simp [-map_inv, mul_apply, Fin.sum_univ_succ, Finset.sum_mul, Finset.mul_sum] <;>
      exact Finset.sum_congr rfl fun _ _ => by ring

def char : 𝔖.Gauge S →* Sˣ := (detMonoidHom.comp tangent).toHomUnits⁻¹

end Gauge

def slope (U : Matrix 𝔖.N 𝔖.N (𝔖.W₁ S)) (V : Matrix 𝔖.N 𝔖.N (𝔖.W₀ S)) : Matrix 𝔖.N 𝔖.N (𝔖.W₀ S) :=
  V * wt (𝔖.ι₀ S) 𝔖.firstᶜ * U.map (𝔖.step₁ S).φ * wt (𝔖.ι₀ S) 𝔖.first

theorem map_slope (U : Matrix 𝔖.N 𝔖.N (𝔖.W₁ S)) (V : Matrix 𝔖.N 𝔖.N (𝔖.W₀ S)) :
    (slope U V).map (𝔖.map₀ a) = slope (U.map (𝔖.map₁ a)) (V.map (𝔖.map₀ a)) := by
  simp [slope, Matrix.map_mul, Function.comp_def, map₀_φ]

open Gauge in
theorem slope_gauge (h : 𝔖.Gauge S) (U : Matrix 𝔖.N 𝔖.N (𝔖.W₁ S)) (V : Matrix 𝔖.N 𝔖.N (𝔖.W₀ S)) :
    slope ((lin₁ h).1 * U * (Φ₀ h⁻¹).1) ((lin₀ h).1 * V * (Φ₁ h⁻¹).1) = (lin₀ h).1 * slope U V * (lin₀ h⁻¹).1.map σ := by
  have a (h : 𝔖.Gauge S) : (Φ₁ h).1 * wt (𝔖.ι₀ S) 𝔖.firstᶜ = wt (𝔖.ι₀ S) 𝔖.firstᶜ * (lin₁ h).1.map (𝔖.step₁ S).φ := (𝔖.step₁ S).Φ_mul_wt h.2.1
  have b (h : 𝔖.Gauge S) : (Φ₀ h).1.map (𝔖.step₁ S).φ * wt (𝔖.ι₀ S) 𝔖.first = wt (𝔖.ι₀ S) 𝔖.first * (lin₀ h).1.map σ := by
    have := congr($((𝔖.step₀ S).Φ_mul_wt h.1.1).map (𝔖.step₁ S).φ)
    simp only [Matrix.map_mul, map_wt, compl_compl, Matrix.map_map, Function.comp_def, φ_φ] at this; exact this
  have c (M : Matrix 𝔖.N 𝔖.N _) : (lin₁ h⁻¹).1.map (𝔖.step₁ S).φ * ((lin₁ h).1.map (𝔖.step₁ S).φ * M) = M := by
    rw [← mul_assoc, ← Matrix.map_mul, map_inv, Units.inv_mul]; simp
  rw [slope, mul_assoc (_ * V), a]; simp only [slope, Matrix.map_mul, mul_assoc, b, c]

variable (𝔖 S) in
@[ext] structure Display where
  U : GL 𝔖.N (𝔖.W₁ S)
  V : GL 𝔖.N (𝔖.W₀ S)
  g : (S →ₐ[𝔖.k] 𝔖.k) → Matrix 𝔖.N 𝔖.N 𝔖.L
  eq (s) : 𝔖.ϖL • (g s).map 𝔖.σL = g s * (slope U.1 V.1).map (𝔖.val s)
  det_g (s) : ∃ u : 𝔖.F.W 𝔖.k, IsUnit u ∧ (g s).det = algebraMap _ _ u
  regular : ∃ (n : ℕ) (G : Matrix 𝔖.N 𝔖.N (𝔖.W₀ S)), ∀ s, G.map (𝔖.val s) = 𝔖.ϖL ^ n • g s

namespace Display
open Gauge
variable (x : 𝔖.Display S)

@[simps] def map (x : 𝔖.Display S) : 𝔖.Display S' where
  U := .map (𝔖.map₁ a).toRingHom x.U
  V := .map (𝔖.map₀ a).toRingHom x.V
  g s := x.g (s.comp a)
  eq s := (x.eq _).trans congr(_ * $(map_slope a x.U x.V).map (𝔖.val s))
  det_g _ := x.det_g _
  regular := let ⟨n, G, e⟩ := x.regular; ⟨n, G.map (𝔖.map₀ a), fun s => e (s.comp a)⟩

@[simp] theorem map_id : x.map (.id _ _) = x := rfl
@[simp] theorem map_map : (x.map a).map b = x.map (b.comp a) := rfl

instance : SMul (𝔖.Gauge S) (𝔖.Display S) where
  smul h x :=
    { U := lin₁ h * x.U * Φ₀ h⁻¹
      V := lin₀ h * x.V * Φ₁ h⁻¹
      g s := x.g s * (lin₀ h⁻¹).1.map (𝔖.val s)
      eq s := by
        simp only [Units.val_mul]
        rw [slope_gauge, Matrix.map_mul, ← smul_mul_assoc, x.eq, mul_assoc (x.g s), mul_assoc (x.g s), ← Matrix.map_mul, mul_assoc,
          map_inv, Units.inv_mul_cancel_left, Matrix.map_mul]
        simp only [Matrix.map_map, Function.comp_def, val_σ]
      det_g s := by
        obtain ⟨u, i, e⟩ := x.det_g s
        refine ⟨_, i.mul ((isUnits_det_units (lin₀ h⁻¹)).map (𝔖.point s)), ?_⟩
        rw [det_mul, e, map_mul]; exact congrArg _ (AlgHom.map_det (𝔖.val s) _).symm
      regular := let ⟨n, G, e⟩ := x.regular; ⟨n, G * (lin₀ h⁻¹).1, fun s => by rw [Matrix.map_mul, e, smul_mul_assoc]⟩ }

theorem smul_U (h : 𝔖.Gauge S) : (h • x).U = lin₁ h * x.U * Φ₀ h⁻¹ := rfl
theorem smul_V (h : 𝔖.Gauge S) : (h • x).V = lin₀ h * x.V * Φ₁ h⁻¹ := rfl
theorem smul_g (h : 𝔖.Gauge S) (s) : (h • x).g s = x.g s * (lin₀ h⁻¹).1.map (𝔖.val s) := rfl

instance : MulAction (𝔖.Gauge S) (𝔖.Display S) where
  one_smul x := by ext1 <;> simp [smul_U, smul_V, funext_iff, smul_g]
  mul_smul g h x := by ext1 <;> simp [-map_inv, smul_U, smul_V, funext_iff, smul_g, mul_assoc, Matrix.map_mul]

theorem map_smul (h : 𝔖.Gauge S) : (h • x).map a = Gauge.map a h • x.map a := by
  ext1 <;> simp only [map_U, map_V, map_g, smul_U, smul_V, funext_iff, smul_g, ← map_inv (Gauge.map a), lin₀_map, lin₁_map, Φ₀_map, Φ₁_map, map_mul]
  exact fun _ => rfl

end Display

def lower {R : Type} [CommRing R] {m : ℕ} (v : Fin m → R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R := vecMulVec (Fin.cons 0 v) (Pi.single 0 1)

theorem lower_mul_lower {R : Type} [CommRing R] {m : ℕ} (v w : Fin m → R) : lower v * lower w = 0 := by simp [lower, vecMulVec_mul_vecMulVec]

@[simps] def unip {A : Type} [Ring A] (x : A) (h : x * x = 0) : Aˣ := ⟨1 + x, 1 - x, by simp [add_mul, mul_sub, h], by simp [mul_add, sub_mul, h]⟩

theorem apply_nil (s : S →ₐ[𝔖.k] 𝔖.k) {v : S} (h : IsNilpotent v) : s v = 0 := (h.map s).eq_zero

theorem map_lower {R R' φ : Type} [CommRing R] [CommRing R'] [FunLike φ R R'] [RingHomClass φ R R'] (f : φ) {m : ℕ} (v : Fin m → R) :
    (lower v).map f = lower fun i => f (v i) := by
  ext i j; cases i using Fin.cases <;> simp [lower, vecMulVec_apply, Pi.single_apply, apply_ite f]

@[simp] theorem lower_zero {R : Type} [CommRing R] {m : ℕ} : (lower fun _ : Fin m => (0 : R)) = 0 := by
  ext i j; cases i using Fin.cases <;> simp [lower, vecMulVec_apply]

def move₀ (v : 𝔖.Dir → S) : GL 𝔖.N (𝔖.W₀ S) := unip (lower fun i => teich _ (v (.inl i))) (lower_mul_lower ..)
def move₁ (v : 𝔖.Dir → S) : GL 𝔖.N (𝔖.W₁ S) := unip (lower fun i => teich _ (v (.inr i)))ᵀ (by rw [← transpose_mul, lower_mul_lower]; rfl)

@[simp] theorem move₀_zero : (𝔖.move₀ fun _ => (0 : S)) = 1 := by ext1; simp [move₀]
@[simp] theorem move₁_zero : (𝔖.move₁ fun _ => (0 : S)) = 1 := by ext1; simp [move₁]

theorem map_move₀ (v : 𝔖.Dir → S) : (move₀ v).1.map (𝔖.map₀ a) = (move₀ fun i => a (v i)).1 := by simp [move₀, Matrix.map_add, map_lower]
theorem map_move₁ (v : 𝔖.Dir → S) : (move₁ v).1.map (𝔖.map₁ a) = (move₁ fun i => a (v i)).1 := by
  simp [move₁, Matrix.map_add, transpose_map, map_lower]

namespace Display
variable (x : 𝔖.Display S) (v : 𝔖.Dir → S) (h : ∀ i, IsNilpotent (v i))

@[simps] def shift : 𝔖.Display S where
  __ := x
  U := move₁ v * x.U
  V := move₀ v * x.V
  eq s := by
    have : (slope x.U.1 x.V.1).map (𝔖.map₀ s) = (slope (move₁ v * x.U).1 (move₀ v * x.V).1).map (𝔖.map₀ s) := by
      simp [map_slope, Matrix.map_mul, map_move₀, map_move₁, apply_nil s (h _)]
    exact (x.eq s).trans congr(_ * ($this).map (𝔖.val (.id _ _)))

theorem map_shift : (x.shift v h).map a = (x.map a).shift (fun i => a (v i)) fun i => (h i).map a := by
  refine Display.ext (Units.ext ?_) (Units.ext ?_) rfl
  exacts [Matrix.map_mul.trans congr($(map_move₁ a v) * _), Matrix.map_mul.trans congr($(map_move₀ a v) * _)]

theorem shift_eq_self (z : ∀ i, v i = 0) : x.shift v h = x := by obtain rfl := funext z; ext1 <;> simp [shift]

end Display
end Setup
end RamanujanBound.Tube
