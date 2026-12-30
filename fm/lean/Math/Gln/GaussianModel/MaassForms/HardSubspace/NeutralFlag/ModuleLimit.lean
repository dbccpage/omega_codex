import Gln.GaussianModel.Foundations.Cube.Centre.Layer
import Gln.GaussianModel.Foundations.Cube.Volumes.RiemannSums

noncomputable section
namespace Maass.HardSubspace₂.View
open GaussianFoundations GaussianFoundations.Cube Lin.Sub Filter Topology

theorem tendsto_integral {I : Type} {l : Filter I} {f : I → ℝ → ℝ} {g : ℝ → ℝ} (hf : ∀ i, Antitone (f i)) (hg : Antitone g)
    (h : ∀ x, Tendsto (f · x) l (𝓝 (g x))) {a b : ℝ} (le : a ≤ b) : Tendsto (fun i => ∫ x in a..b, f i x) l (𝓝 (∫ x in a..b, g x)) := by
  refine Metric.tendsto_nhds.2 fun ε e => ?_
  obtain ⟨N, n, s⟩ := ((eventually_gt_atTop 0).and (((tendsto_const_div_atTop_nhds_zero_nat (b - a)).mul_const (g a - g b)).eventually_lt_const
    (u := ε / 3) (by linarith))).exists
  have r {g : ℝ → ℝ} (hg : Antitone g) := CubeVolumes.riemann_interval (g := fun x => g (a + x)) (fun _ _ _ => hg (by linarith))
    (div_nonneg (sub_nonneg.2 le) N.cast_nonneg) N
  simp only [intervalIntegral.integral_comp_add_left, mul_div_cancel₀ _ (by positivity : (N : ℝ) ≠ 0), add_sub_cancel, add_zero] at r
  filter_upwards [(((h a).sub (h b)).const_mul _).eventually_lt_const s, Metric.tendsto_nhds.1
    ((tendsto_finsetSum (.range N) fun k _ => h (a + k * ((b - a) / N))).const_mul ((b - a) / N)) (ε / 3) (by positivity)] with i h1 h2
  rw [Real.dist_eq, abs_lt] at h2 ⊢; constructor <;> linarith [abs_le.1 (r hg), abs_le.1 (r (hf i))]

variable {I : Type} (R : Type) [Ring R] (𝒰 : Ultrafilter I) {L : I → Lin} [∀ i, Module R (L i).M] [∀ i, Acts R (L i)] (r : ∀ i, Prerank (L i))

structure Limit where
  K : Lin
  [ranked : Ranked K]
  [module : Module R K.M]
  [acts : Acts R K]
  lim {ι : Type} [Finite ι] : (∀ i, (L i).Sub ι) → K.Sub ι
  top {ι : Type} [Finite ι] : lim (ι := ι) (fun _ => ⊤) = ⊤
  bot {ι : Type} [Finite ι] : lim (ι := ι) (fun _ => ⊥) = ⊥
  inf {ι : Type} [Finite ι] (X Y : ∀ i, (L i).Sub ι) : lim (fun i => X i ⊓ Y i) = lim X ⊓ lim Y
  sup {ι : Type} [Finite ι] (X Y : ∀ i, (L i).Sub ι) : lim (fun i => X i ⊔ Y i) = lim X ⊔ lim Y
  map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : ∀ i, (L i).Sub ι) : lim (fun i => (X i).map f) = (lim X).map f
  comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat κ ι) (X : ∀ i, (L i).Sub ι) : lim (fun i => (X i).comap f) = (lim X).comap f
  lim_const {κ : Type} [Fintype κ] (X : κ → ∀ i, (L i).Sub Unit) : lim (fun i => const (X · i)) = const fun k => lim (X k)
  lim_image {ι κ : Type} [Fintype ι] [Fintype κ] (f : Matrix ι κ R) (X : ∀ i, (L i).Sub κ) : lim (fun i => image f (X i)) = image f (lim X)
  tendsto {ι : Type} [Finite ι] (X : ∀ i, (L i).Sub ι) : Tendsto (fun i => (r i).rank (X i)) 𝒰 (𝓝 (rk (lim X)))

attribute [instance] Limit.ranked Limit.module Limit.acts

theorem nonempty_limit : Nonempty (Limit R 𝒰 r) := by
  let _ : Module R (Lin.product L).M := Pi.module I (fun i => (L i).M) R
  have : Acts R (.product L) := ⟨fun a => by
    choose G h using fun i => Acts.graph (L := L i) a
    exact ⟨family G, fun x => by simp only [mem_family, h]; exact (funext_iff (f := a • x (.inl ()))).symm⟩⟩
  let Λ := ultra 𝒰 fun i => (r i).Quot
  let φ := Λ.limHom (fun i => (r i).proj.comp (term i)) fun _ => trivial
  obtain ⟨m, a, h⟩ := exists_action (R := R) φ
  have t {ι : Type} [Finite ι] (X : ∀ i, (L i).Sub ι) : Tendsto (fun i => (r i).rank (X i)) 𝒰 (𝓝 (rk (φ (family X)))) := by
    simpa [φ] using Λ.tendsto_rk fun i => (r i).proj (X i)
  have im {ι κ : Type} [Fintype ι] [Fintype κ] (f : Matrix ι κ R) (X : ∀ i, (L i).Sub κ) : image f (family X) = family fun i => image f (X i) := by
    have e (x : κ → (Lin.product L).M) i j : act f x j i = act f (fun k => x k i) j := Finset.sum_apply (M := fun i => (L i).M) ..
    ext y; simp only [mem_image, mem_family]; constructor
    · rintro ⟨x, h, rfl⟩ i; exact ⟨_, h i, by simp [e]⟩
    · intro h; choose x h g using h
      exact ⟨fun k i => x i k, h, funext fun j => funext fun i => (e ..).trans (congrFun (g i) j)⟩
  refine ⟨_, fun X => φ (family X), by simp [φ], by simp [φ], by simp [φ], by simp [φ], by simp [φ], by simp [φ], fun X => ?_, fun f X => by rw [← im, h], t⟩
  rw [show (family fun i => const fun k => X k i) = const fun k => family (X k) by ext; simp only [mem_const, mem_family]; exact forall_comm]
  simp only [const, Hom.map_inter, Hom.map_comap]

namespace Limit
variable {R 𝒰 r} (Λ : Limit R 𝒰 r)

theorem maps {a : R} {X Y : ∀ i, (L i).Sub Unit} (h : ∀ i, ∀ x ∈ X i, a • x ∈ Y i) : ∀ x ∈ Λ.lim X, a • x ∈ Λ.lim Y := by
  suffices l : image (.of fun _ _ : Unit => a) (Λ.lim X) ≤ Λ.lim Y from fun x hx => l ⟨x, hx, by ext; simp [act_apply]⟩
  rw [← Λ.lim_image, ← sup_eq_right, ← Λ.sup]; congr 1; funext i
  rw [sup_eq_right]; rintro _ ⟨x, hx, rfl⟩; convert h i x hx; ext; simp [act_apply]

def cls (P : ∀ i, Class (L i)) : Class Λ.K where
  Mem Y := ∃ X : ∀ i, (L i).Sub _, (∀ i, P i (X i)) ∧ Λ.lim X = Y
  top := ⟨_, fun i => (P i).top, Λ.top⟩
  inf := by rintro _ _ _ _ ⟨X, p, rfl⟩ ⟨Y, q, rfl⟩; exact ⟨_, fun i => (P i).inf (p i) (q i), Λ.inf ..⟩
  map := by rintro _ _ _ _ f _ ⟨X, p, rfl⟩; exact ⟨_, fun i => (P i).map (p i), Λ.map ..⟩
  comap := by rintro _ _ _ _ f _ ⟨X, p, rfl⟩; exact ⟨_, fun i => (P i).comap (p i), Λ.comap ..⟩

end Limit
end Maass.HardSubspace₂.View
