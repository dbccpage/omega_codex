import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.AmbientModules

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Values

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Matrix
open Summit.Near (EvenSiteBaseChange)
open Weak (Degrees Rows ample)
open Products.Rough (ex dm Finite' ex_map ex_eq ex_of_le ex_mono dim_submodule_mono dim_map_eq_sub_dim_inf_ker ex_triangle ex_nonneg ex_map_le ex_comap_le)
open CategoryTheory
open RamanujanBound (GrMod)
open GaussianFoundations.TestsBoundedBy (odd spare)
open Summit.Model.Over (mem_step)

variable {P K L : Type} [Divisors P] [OpField K] [OpField L] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y} {a b c e h : Deg H}

local notation "𝐡" => Tests.Space.polar H

set_option maxHeartbeats 400000 in
theorem Bed.exists_chart (Γ : Bed H 𝕋) {M M' : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {ι} (of : Γ.R.IsRowMatrixModel M ι) (f : M' ⟶ M)
    (each : ∀ a, ∃ Q : Matrix _ (Fin (Γ.n a)) 𝕋.base.C, Γ.G a → Summit.Model.Shows (ι a ∘ₗ (f.app a).hom) (Q.map od)) :
    ∃ (Γ' : Bed H 𝕋) (ι' : ∀ a, M'.obj a →ₗ[𝕋.base.Cᵐᵒᵖ] Fin (Γ'.n a) → 𝕋.base.C),
      (Γ'.G = Γ.G ∧ ∀ {a} (p : ∀ n, (M'.obj a →ₗ[𝕋.base.Cᵐᵒᵖ] Fin n → 𝕋.base.C) → Prop), p _ (ι a ∘ₗ (f.app a).hom) → p _ (ι' a)) ∧
      Γ'.R.IsRowMatrixModel M' ι' ∧ ∀ a, Γ'.R.dim a ≤ Γ.R.dim a ∧ ∀ v ω, Hall Γ.R a v ω → Hall Γ'.R a v ω := by
  choose Q shows using each
  have st {a b : Deg H} {s} (m : s ∈ Y.all.sec ↑(b - a)) : (Q b).map od * Γ.R.act a b s * (Q a).map od = Γ.R.act a b s * (Q a).map od := by
    by_cases g : Γ.G a ∧ Γ.G b; swap; simp [Γ.R.off s g]
    refine (shows a g.1).ext fun v => ?_
    rw [← mulVec_mulVec, LinearMap.comp_apply, of.comm g.1 g.2 m, ← Products.Rough.hom_act]; exact (shows b g.2).fix _
  let R : Rows 𝕋.base.C Γ.G Γ.n Y.all.sec := ⟨fun a b s => Γ.R.act a b s * (Q a).map od, fun m l => by rw [Γ.R.add m l, Matrix.add_mul],
    fun g m l => by rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((Q _).map od), st m, ← Matrix.mul_assoc, Γ.R.mul g m l], fun s h => by simp [Γ.R.off s h], Γ.R.one⟩
  have hall a v ω (k : Hall Γ.R a v ω) : Hall R a v ω := by
    refine ⟨fun s m u => ?_, k.large.mono fun _ k I _ s fixed Ξ Z Λ ρ m p l => (k fixed (Q a * Ξ) m p l).imp fun c => .imp_right fun l => ?_⟩
    · have := Summit.Model.rk_frobenius (Γ.R.act a (a + v) s) (Γ.R.act a a 1) ((Q a).map od)
      rw [Γ.R.mul_one (mem_step m _)] at this
      change Mx.rk (_ * _) ≤ Mx.rk (_ * _) + _
      linarith only [this, show Mx.rk _ ≤ _ from k.unit s m u]
    rw [Matrix.map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at l
    refine l.trans_eq (congrArg (fun x => Mx.rk (x * Ξ.map od) + ω) ?_)
    rw [Matrix.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Matrix.ext fun j k => by simp [R, mul_apply, Finset.sum_mul, mul_assoc, (commute_evenEmbedding_oddEmbedding _ _).eq]
  refine ⟨⟨R, fun γ m => ?_, fun a c => (congrArg (· * _) (Γ.const a c)).trans (Matrix.smul_mul ..), fun a g ω p => (Γ.hall g ω p).imp fun _ => .imp_right fun k x m θ i => hall _ _ _ (k x m θ i), Γ.good⟩,
    fun a => ι a ∘ₗ (f.app a).hom, ⟨rfl, fun _ => id⟩, ⟨fun {a} g => ?_, fun p q m v => ?_⟩, fun a => ⟨Mx.rk_mul_le_left .., hall a⟩⟩
  · ext i j; simp [R, Γ.smul γ m, mul_apply, Finset.smul_sum, fun x : 𝕋.base.C => (lies_range_odd_oddEmbedding x).fixed (g := spare γ) (by simp)]
  · convert shows a g; exact ((shows a g).ext fun v => ((of.shows g).fix _).trans (one_mulVec _).symm).trans (Matrix.one_mul _)
  exact (mulVec_mulVec ..).symm.trans ((congrArg _ ((shows _ p).fix v)).trans ((of.comm p q m _).trans (congrArg _ (Products.Rough.hom_act ..).symm)))

theorem Bed.exists_shown (Γ : Bed H 𝕋) {M M' : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {ι} (of : Γ.R.IsRowMatrixModel M ι) (f : M' ⟶ M)
    (each : ∀ a, ∃ Q : Matrix _ (Fin (Γ.n a)) 𝕋.base.C, Γ.G a → Summit.Model.Shows (ι a ∘ₗ (f.app a).hom) (Q.map od)) :
    ∃ (Γ' : Bed H 𝕋) (ι' : _), Γ'.G = Γ.G ∧ Γ'.R.IsRowMatrixModel M' ι' ∧ ∀ a, Γ'.R.dim a ≤ Γ.R.dim a ∧ ∀ v ω, Hall Γ.R a v ω → Hall Γ'.R a v ω :=
  (Γ.exists_chart of f each).imp fun _ => .imp fun _ => .imp_left And.left

theorem Bed.exists_sub (Γ : Bed H 𝕋) {M M' : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {ι} (of : Γ.R.IsRowMatrixModel M ι) (f : M' ⟶ M) (inj : ∀ a, Function.Injective (f.app a))
    (stable : ∀ a, Γ.G a → ∀ (c : 𝕋.base.C) v, ∃ w, ι a (f.app a w) = ev c • ι a (f.app a v)) :
    ∃ (Γ' : Bed H 𝕋) (ι' : _), Γ'.G = Γ.G ∧ Γ'.R.IsRowMatrixModel M' ι' ∧ ∀ a, Γ'.R.dim a ≤ Γ.R.dim a ∧ ∀ v ω, Hall Γ.R a v ω → Hall Γ'.R a v ω := by
  have each a : ∃ Q : Matrix _ (Fin (Γ.n a)) 𝕋.base.C, Γ.G a → Summit.Model.Shows (ι a ∘ₗ (f.app a).hom) (Q.map od) := by
    by_cases g : Γ.G a; swap; exact ⟨0, (absurd · g)⟩
    obtain ⟨Q, o, k⟩ := (Summit.Model.exists_shows (ι := ι a ∘ₗ (f.app a).hom) (le_zero_iff.1 (by
      rw [← (of.shows g).ker, ← LinearMap.ker_eq_bot.2 (inj a)]; exact Rk.comap_le (f.app a).hom (ι a).ker ⊥))).choose_spec.exists_odd (stable a g)
    choose W e using fun i j => exists_oddEmbedding_eq ((o.apply i).apply j)
    exact ⟨W, fun _ => (Matrix.ext e : Matrix.map W od = Q) ▸ k⟩
  exact Γ.exists_shown of f each

end FormsAsCovers.Summit.Robustness.Values
