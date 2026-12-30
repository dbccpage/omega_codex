import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Rays.SubquotientRules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Fractions.ExactSections

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Sums

open CategoryTheory GaussianFoundations QuaternionForms RamanujanBound Ram Grand.Variety Matrix
open GaussianFoundations.Laurent hiding reach
open GaussianFoundations.TestsBoundedBy (spare)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Rate.Fast (HasRows)
open Summit.Generic (Shadow)
open Robustness.Values (Bed Hall)
open Robustness.Compare (LiesOn hit sectionAction_sectionAction)

variable {P K : Type} [Divisors P] [OpField K] {d : ℕ} {𝕏 : Summit.Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {𝕋 : Summit.Near.EvenSiteBaseChange 𝕐} {S : Set (Deg H)} {a t u : Deg H}

theorem spare_move {m n} (γ) (A : Matrix (Fin m) (Fin n) K) (v : Fin n → K) : spare γ • (A *ᵥ v) = (spare γ • A) *ᵥ (spare γ • v) :=
  funext fun i => (Finset.smul_sum (s := .univ) (r := spare γ) (f := fun j => A i j * v j)).trans (Finset.sum_congr rfl fun _ _ => smul_mul' ..)

section

variable {M W : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}

theorem keeps_of_deg {U V : Submodule _ _} (k : ∀ x ∈ 𝕐.all.deg H (t - a), U ≤ V.comap (M.act a t x).hom) (x) : U ≤ V.comap (M.act a t x).hom := fun v m => by
  rw [Submodule.mem_comap]
  induction x using DirectSum.Decomposition.inductionOn (𝕐.all.deg H) with
  | zero => rw [map_zero]; exact zero_mem V
  | add _ _ p q => rw [map_add]; exact add_mem p q
  | @homogeneous g x =>
    obtain rfl | ne := eq_or_ne g (t - a); · exact k _ x.2 m
    rw [M.act_of_ne x.2 (mt eq_sub_of_add_eq ne)]; exact zero_mem V

noncomputable def eventualKernel (g : M ⟶ W) (t u : Deg H) : Products.GradedSubmodules M :=
  ⟨fun a => ⨅ (s ∈ 𝕐.all.sec ↑(t - a)) (r ∈ 𝕐.all.sec ↑(u - t)), (Rk.closure (g.app u).hom.ker).comap (hit M a u (r * s)), fun a b => keeps_of_deg fun x deg v m => by
    obtain ⟨y, k, rfl⟩ := Tests.Filtration.exists_of deg
    simp only [Submodule.mem_comap, Submodule.mem_iInf] at m ⊢
    exact fun s i r j => Set.mem_of_eq_of_mem (s := Rk.closure (g.app u).hom.ker) ((sectionAction_sectionAction k (𝕐.all.mul_mem_sub i j) v).trans (by rw [_root_.mul_assoc])) (m _ (𝕐.all.mul_mem_sub k i) r j)⟩

theorem mem_eventualKernel {g : M ⟶ W} {v} : v ∈ (eventualKernel g t u).1 a ↔ ∀ s ∈ 𝕐.all.sec ↑(t - a), ∀ r ∈ 𝕐.all.sec ↑(u - t), hit M a u (r * s) v ∈ Rk.closure (g.app u).hom.ker := by
  simp only [eventualKernel, Submodule.mem_comap, Submodule.mem_iInf]

theorem eventualKernel_iff {g : M ⟶ W} {v} : v ∈ (eventualKernel g t u).1 a ↔
    ∀ s ∈ 𝕐.all.sec ↑(t - a), ∀ r ∈ 𝕐.all.sec ↑(u - t), hit W t u r (hit W a t s ((g.app a).hom v)) ∈ Rk.closure (⊥ : Submodule Kᵐᵒᵖ (W.obj u)) :=
  mem_eventualKernel.trans (forall₄_congr fun s i r j => by rw [sectionAction_sectionAction i j, LinearMap.ker, Rk.closure_comap, Submodule.mem_comap, Products.Rough.hom_act])

theorem ker_le_eventualKernel (g : M ⟶ W) : (g.app a).hom.ker ≤ (eventualKernel g t u).1 a := fun v (z : _ = _) => eventualKernel_iff.2 fun _ _ _ _ => by simp [z]

theorem eventualKernel_le (g : M ⟶ W) {η} (x : Prime.Rays.Clear W a t η) (y : Prime.Rays.Clear W t u η) : Rk ((eventualKernel g t u).1 a) (g.app a).hom.ker ≤ (d + 1) * .ofReal η + .ofReal η := by
  refine (Rk.map_left ..).ge.trans (x.le fun _ i => (y.le (ε := 0) fun _ j => ?_).trans (by simp))
  obtain ⟨⟨s, p, rfl⟩, r, q, rfl⟩ := And.intro (Tests.Filtration.exists_of i) (Tests.Filtration.exists_of j)
  exact (Rk.le_closure_iff.1 (by rintro _ ⟨_, ⟨_, ⟨v, m, rfl⟩, rfl⟩, rfl⟩; exact eventualKernel_iff.1 m s p r q)).le

end

end FormsAsCovers.Summit.Robustness.Sums
