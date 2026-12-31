import Gln.GaussianModel.QuaternionForms.Rings.QuotientBasis
import Gln.GaussianModel.QuaternionForms.Rings.PowerSeries.Main

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Function
open scoped PowerSeries

variable {B Z κ σ τ : Type} [Ring B] [Ring Z] [Fintype κ]

def Contracts {M : Type*} [AddCommGroup M] (T : M → M) : Prop := ∀ f : ℕ → M, ∃! q : ℕ → M, ∀ n, q n = f n + T (q (n + 1))

structure Division (a : B⟦X⟧) (e : κ → B) (ι : κ → B⟦X⟧) : Prop extends IsBasisMod PowerSeries.C (img a) e ι where
  regular {f} : a * f = 0 → f = 0

structure MvDivision [Fintype σ] (C : B →+* Z) (a : σ → Z) (e : κ → B) (ι : κ → Z) : Prop extends IsBasisMod C (⨆ i, img (a i)) e ι where
  comm (i j) : Commute (a i) (a j)
  koszul (q : σ → Z) : ∑ i, a i * q i = 0 → ∃ h : σ → σ → Z, ∀ i, q i = ∑ j, a j * (h i j - h j i)

def IsWeierstrass [Fintype σ] (ξ : σ → MvPowerSeries τ B) (e : κ → B) (ι : κ → MvPowerSeries τ B) : Prop :=
  ∀ (B' : Type) [Ring B'] (φ : B →+* B'), MvDivision MvPowerSeries.C (fun i => (ξ i).map φ) (fun j => φ (e j)) fun j => (ι j).map φ

def RIdeal.HasSums (I : RIdeal B⟦X⟧) : Prop := ∀ q : ℕ → B⟦X⟧, (∀ n, q n - .X * q (n + 1) ∈ I) → q 0 ∈ I

def NestedIdempotents {m : ℕ} (e : Fin m → B) : Prop := ∀ i j, e i * e j = e (max i j)

variable (B) in
structure RingFiltration where
  toFun : ℕ → AddSubgroup B
  zero (a) : a ∈ toFun 0
  anti : Antitone toFun
  mul {m n a b} : a ∈ toFun m → b ∈ toFun n → a * b ∈ toFun (m + n)

namespace RingFiltration

instance : CoeFun (RingFiltration B) fun _ => ℕ → AddSubgroup B := ⟨toFun⟩

structure Complete (F : RingFiltration B) : Prop where
  eq_zero {a} : (∀ n, a ∈ F n) → a = 0
  exists_limit (a : ℕ → B) : (∀ n, a (n + 1) - a n ∈ F n) → ∃ b, ∀ n, b - a n ∈ F n

def series (F : RingFiltration B) (σ : Type) : RingFiltration (MvPowerSeries σ B) where
  toFun n := ⨅ m, (F n).comap (MvPowerSeries.coeff m).toAddMonoidHom
  zero _ := by simp [F.zero]
  anti _ _ l := iInf_mono fun _ => AddSubgroup.comap_mono (F.anti l)
  mul h k := AddSubgroup.mem_iInf.2 fun _ => by
    classical
    simp only [AddSubgroup.mem_iInf, AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe, MvPowerSeries.coeff_mul] at *
    exact sum_mem fun _ _ => F.mul (h _) (k _)

theorem mem_series {F : RingFiltration B} {f : MvPowerSeries σ B} {n} : f ∈ F.series σ n ↔ ∀ m, MvPowerSeries.coeff m f ∈ F n := AddSubgroup.mem_iInf

end RingFiltration

def orderedProd₂ {M : Type*} [Monoid M] [Fintype σ] (f : σ → M) : M := (Finset.univ.toList.map f).prod

section
variable {M N F : Type*} [Monoid M] [Monoid N] [Fintype σ] {γ : Type*} [MulAction 𝔖 γ] {z : γ}

theorem map_lprod [FunLike F M N] [MonoidHomClass F M N] (φ : F) (f : σ → M) : φ (orderedProd₂ f) = orderedProd₂ fun i => φ (f i) := by
  simp [orderedProd₂, map_list_prod, comp_def]

theorem orderedProd₂_eq_noncommProd (f : σ → M) (c) : orderedProd₂ f = Finset.univ.noncommProd f c := by
  classical
  simpa [orderedProd₂] using (Finset.noncommProd_toFinset Finset.univ.toList f (by simpa using c) (Finset.nodup_toList _)).symm

theorem orderedProd₂_apart [MulSemiringAction 𝔖 B] [Nominal γ] {f : σ → B} (h : ∀ i, f i ⫫ z) : orderedProd₂ f ⫫ z := list_prod_apart (by simpa)

end

macro_rules | `(tactic| apart_step) => `(tactic| with_reducible (apply orderedProd₂_apart; intro _))

end QuaternionForms
