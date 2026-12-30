import Gln.GaussianModel.MaassForms.AdicConstants.Defs
import Gln.GaussianModel.Foundations.ChargedBits.LargeMatrices

noncomputable section
namespace Maass
open Filter Topology GaussianFoundations NumberField

namespace Scale

@[reducible] def factorial : Scale where
  I := ℕ
  𝒰 := hyperfilter ℕ
  N := Nat.factorial
  tendsto_N := factorial_tendsto_atTop.mono_left Nat.hyperfilter_le_atTop
  base := Nat.factorial
  base_pos := Nat.factorial_pos
  base_le _ := le_rfl
  le_base := ⟨1, by simp⟩

variable (τ : Scale) (𝒱 : Ultrafilter ℕ)

@[reducible] def outer : Scale where
  I := ℕ × τ
  𝒰 := 𝒱.bind fun m => τ.𝒰.map (m, ·)
  N i := τ.N i.2
  tendsto_N _ h := Eventually.of_forall (f := (𝒱 : Filter ℕ)) fun _ => τ.tendsto_N h
  base i := τ.base i.2
  base_pos _ := τ.base_pos _
  base_le _ := τ.base_le _
  le_base := τ.le_base.imp fun _ h => Eventually.of_forall (f := (𝒱 : Filter ℕ)) fun _ => h

variable {τ 𝒱} in
theorem eventually_outer {p : ℕ × τ → Prop} : (∀ᶠ i in (τ.outer 𝒱).𝒰, p i) ↔ ∀ᶠ m in 𝒱, ∀ᶠ i in τ.𝒰, p (m, i) := .rfl

theorem poly_outer (f : ℕ → ℕ) : (τ.outer 𝒱).Poly fun i => f i.1 :=
  Poly.N.mono (eventually_outer.2 (.of_forall fun m => τ.tendsto_N.eventually_ge_atTop (f m)))

@[reducible] def stretch (c : ℕ → ℕ+) : Scale :=
  { τ.outer 𝒱 with
    N i := c i.1 * τ.N i.2
    tendsto_N := tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ (c i.1).2) (τ.outer 𝒱).tendsto_N
    base_le i := (τ.base_le _).trans (Nat.le_mul_of_pos_left _ (c i.1).2)
    le_base := let ⟨j, h⟩ := τ.le_base
      ⟨j + j, eventually_outer.2 (.of_forall fun m => by
        filter_upwards [h, τ.tendsto_N.eventually_ge_atTop (c m)] with i a b
        rw [pow_add]; exact Nat.mul_le_mul (b.trans a) a)⟩ }

end Scale

variable {τ : Scale} {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] {ι κ : τ → Type}

@[simps sites] def Chart.slice {𝒱} {ι : τ.outer 𝒱 → Type} (R : Chart ι) (m : ℕ) : Chart fun i : τ => ι (m, i) :=
  ⟨R.sites, fun i => R.Copy (m, i), fun i => R.emb (m, i), R.inj⟩

variable (τ) in
@[simps sites] def Chart.site (s : Site) : Chart fun i : τ => Fin (τ.base i) := ⟨{s}, fun _ => Unit, fun _ u _ _ => u, fun h => ⟨@h s (by simp), rfl⟩⟩

def Adic.Admissible (a : ∀ i, Matrix (ι i) (κ i) K) : Prop :=
  ∃ D : Spot K →₀ ℝ, ∀ᶠ i in τ.𝒰, ∀ v u u', Spot.abs v (a i u u') ≤ Real.exp (D v * τ.N i)

def Adic.SizeLe (a : ∀ i, Matrix (ι i) (κ i) K) (D : Spot K →₀ ℝ) : Prop :=
  ∀ v, ∀ c > D v, ∀ᶠ i in τ.𝒰, ∀ u u', Spot.abs v (a i u u') ≤ Real.exp (c * τ.N i)

variable (τ K) in
structure Wide (L : Lin) [World L] extends Matrices τ K Adic.Admissible L where
  div : Spot K → L.Div
  div_nonneg (v) : 0 ≤ div v
  unit : ℝ
  unit_pos : 0 < unit
  divisorDegree_div (v) : ddeg (div v) = unit
  div_inf {v w} : v ≠ w → div v ⊓ div w = 0
  bdl_graph {ι : τ → Type} (R : Chart ι) {a} : Adic.Admissible a → Bdl (act (R.kernel a)).graph
  deg_graph {ι : τ → Type} (R : Chart ι) {a D} : Adic.Admissible a → Adic.SizeLe a D →
    deg (Sum.elim (fun _ => 0) fun _ => Finsupp.linearCombination ℝ div D) (act (R.kernel a)).graph = 0

def Matrices.Extends {L : Lin} [Sited L] (𝓜 : Matrices τ F Adic.Admissible L) (𝓦 : Matrices τ K Adic.Admissible L) (f : K →+* F) : Prop :=
  ∀ {ι : τ → Type} (R : Chart ι) {a}, Adic.Admissible a → 𝓜.act (R.kernel fun i => (a i).map f) = 𝓦.act (R.kernel a)

end Maass
