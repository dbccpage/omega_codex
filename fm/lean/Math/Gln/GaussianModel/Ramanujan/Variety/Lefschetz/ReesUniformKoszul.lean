import Mathlib.RingTheory.Filtration
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Module

namespace RamanujanBound.Variety.Lefschetz₂
open Filter Submodule
variable {R N ι : Type*} [CommRing R] [IsNoetherianRing R] [AddCommGroup N] [Module R N] [Module.Finite R N] [Fintype ι] (I : Ideal R)

theorem artinRees_uniform (Y : Ideal R) (Z : Submodule R N) :
    ∀ᶠ b : ℕ in atTop, ∀ n : ℕ, Y ^ (b + 1) • I ^ n • ⊤ ⊓ Z ≤ Y • (Y ^ b • I ^ n • ⊤ ⊓ Z) := by
  let F := I.stableFiltration (⊤ : Submodule R N)
  have : Module.Finite (reesAlgebra I) F.submodule :=
    Module.Finite.iff_fg.2 ((F.submodule_fg_iff_stable fun _ => IsNoetherian.noetherian _).2 (I.stableFiltration_stable ⊤))
  let Y' := Y.map (algebraMap R (reesAlgebra I))
  let Z' := (I.trivialFiltration Z).submodule.comap F.submodule.subtype
  refine (eventually_atTop.2 ((Y'.stableFiltration_stable ⊤).inter_right (Y'.trivialFiltration (M := F.submodule) Z'))).mono fun b e n z ⟨hz, zZ⟩ => ?_
  replace e : Y • (Y ^ b • ⊤ ⊓ Z'.restrictScalars R) = Y ^ (b + 1) • ⊤ ⊓ Z'.restrictScalars R := by
    simpa [Y', ← Ideal.map_pow, Ideal.smul_restrictScalars] using congrArg (restrictScalars R) e
  have single (G : I.Filtration N) {m} (h : m ∈ G.N n) : PolynomialModule.lsingle R n m ∈ G.submodule :=
    G.submodule_span_single.le (subset_span (Set.mem_iUnion.2 ⟨n, m, h, rfl⟩))
  let i : F.N n →ₗ[R] F.submodule := (PolynomialModule.lsingle R n).restrict (q := F.submodule.restrictScalars R) fun _ => single F
  let p : F.submodule →ₗ[R] N := ⟨⟨fun m => m.1.coeff n, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have zF : z ∈ F.N n := smul_le_right hz
  have := mem_map_of_mem (f := p) (e.ge (x := i ⟨z, zF⟩)
    ⟨smul_top_le_comap_smul_top _ i ((mem_smul_top_iff ..).2 hz), single (I.trivialFiltration Z) zZ⟩)
  rw [map_smul'', show p (i ⟨z, zF⟩) = z from Finsupp.single_eq_same] at this
  refine Submodule.smul_mono le_rfl ((Submodule.map_inf_le _).trans (inf_le_inf ?_ ?_)) this
  · rw [map_smul'']
    exact Submodule.smul_mono le_rfl (Submodule.map_le_iff_le_comap.2 fun m _ => m.2 n)
  · exact Submodule.map_le_iff_le_comap.2 fun m (h : m.1 ∈ (I.trivialFiltration Z).submodule) => h n

variable (y : ι → R)

variable (N) in
def level (b n : ℕ) : Submodule R N := Ideal.span (.range y) ^ b • I ^ n • ⊤

theorem eventually_sum {σ : Type*} [Fintype σ] (Z : Submodule R (σ → N)) : ∀ᶠ b : ℕ in atTop, ∀ n, ∀ z ∈ Z, (∀ i, z i ∈ level N I y (b + 1) n) →
    ∃ w : ι → σ → N, (∀ l, w l ∈ Z) ∧ (∀ l i, w l i ∈ level N I y b n) ∧ ∑ l, y l • w l = z := by
  classical
  filter_upwards [artinRees_uniform I (.span (.range y)) Z] with b e n z zZ hz
  simp only [level, ← Submodule.mul_smul] at e hz ⊢
  have := e n ⟨Finset.univ_sum_single z ▸ Submodule.sum_mem _ fun i _ => smul_top_le_comap_smul_top _ (.single R (fun _ => N) i) (hz i), zZ⟩
  obtain ⟨w, a, e⟩ : ∃ w : ι → σ → N, (∀ l, w l ∈ (Ideal.span (.range y) ^ b * I ^ n) • ⊤ ⊓ Z) ∧ ∑ l, y l • w l = z := by
    refine smul_induction_on this (fun a ha m hm => ?_) fun _ _ ⟨v, a, e⟩ ⟨w, b, e'⟩ =>
      ⟨v + w, fun l => add_mem (a l) (b l), by simp [Finset.sum_add_distrib, e, e']⟩
    obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun R).1 ha
    exact ⟨fun l => c l • m, fun l => smul_mem _ _ hm, by simp [Finset.sum_smul, smul_smul, mul_comm]⟩
  exact ⟨w, fun l => (a l).2, fun l i => smul_top_le_comap_smul_top _ (.proj i) (a l).1, e⟩

variable (N) in
@[simps] def wedge : (ι → N) →ₗ[R] ι × ι → N where
  toFun m p := y p.1 • m p.2 - y p.2 • m p.1
  map_add' _ _ := by ext; dsimp; module
  map_smul' _ _ := by ext; dsimp; module

theorem eventually_cocycle : ∀ᶠ b : ℕ in atTop, ∀ n (m : ι → N), (∀ i j, y i • m j = y j • m i) → (∀ i, m i ∈ level N I y (b + 1) n) →
    ∃ v ∈ level N I y b n, ∀ i, y i • v = m i := by
  filter_upwards [eventually_sum I y (wedge N y).ker] with b e n m c hm
  obtain ⟨w, k, a, rfl⟩ := e n m (funext fun p => sub_eq_zero.2 (c ..)) hm
  refine ⟨∑ l, w l l, sum_mem fun _ _ => a _ _, fun i => ?_⟩
  rw [Finset.smul_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ => sub_eq_zero.1 (congrFun (k l) (i, l))

theorem eventually_near_cocycle : ∀ᶠ b : ℕ in atTop, ∀ n (m : ι → N), (∀ i j, y i • m j - y j • m i ∈ level N I y (b + 2) n) →
    (∀ i, m i ∈ level N I y (b + 1) 0) → ∃ v, ∀ i, m i - y i • v ∈ (I ^ n • ⊤ : Submodule R N) := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (eventually_sum I y (wedge N y).range), eventually_cocycle (N := N) I y] with b e e' n m c hm
  obtain ⟨w, k, a, s⟩ := e n _ ⟨m, rfl⟩ fun p => c _ _
  choose v k using k
  have small (i) : ∑ l, w l (l, i) ∈ level N I y (b + 1) n := sum_mem fun _ _ => a _ _
  refine (e' 0 (fun i => m i - ∑ l, w l (l, i)) (fun i j => ?_) fun i => sub_mem (hm i) (Submodule.smul_mono le_rfl (by simp) (small i))).imp
    fun v e i => by simpa [e.2] using smul_le_right (small i)
  rw [smul_sub, smul_sub, sub_eq_sub_iff_sub_eq_sub, ← wedge_apply N y m (i, j), ← s]
  simp only [Finset.sum_apply, Finset.smul_sum, ← Finset.sum_sub_distrib, ← k]
  exact Finset.sum_congr rfl fun l _ => by simp only [Pi.smul_apply, wedge_apply]; module

end RamanujanBound.Variety.Lefschetz₂
