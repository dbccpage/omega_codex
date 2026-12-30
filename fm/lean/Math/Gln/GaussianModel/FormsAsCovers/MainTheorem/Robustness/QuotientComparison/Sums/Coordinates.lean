import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Sums.EventualRowKernel

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Sums

open CategoryTheory GaussianFoundations QuaternionForms RamanujanBound Ram Grand.Variety Matrix
open GaussianFoundations.Laurent hiding reach
open GaussianFoundations.TestsBoundedBy (spare)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Rate.Fast (HasRows)
open Summit.Generic (Shadow)
open Robustness.Values (Bed Hall)
open Robustness.Compare (hit sectionAction_sectionAction)

variable {P K : Type} [Divisors P] [OpField K] {d : ℕ} {𝕏 : Summit.Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {𝕋 : Summit.Near.EvenSiteBaseChange 𝕐} {S : Set (Deg H)} {a t u : Deg H}

theorem exists_spanned (Γ : Bed H 𝕋) {V M ι} (of : Γ.R.IsRowMatrixModel V ι) (i : M ⟶ V) (good : ∀ a ∈ S, Γ.G a) (inj : ∀ a, Function.Injective (i.app a).hom)
    (onto : ∀ a ∈ S, Function.Surjective (i.app a).hom) (span : ∀ b, (i.app b).hom.range ≤ ⨆ (a : S) (s : 𝕐.all.sec ↑(b - a.1)), (hit V a b s).range) :
    ∃ (Δ : Bed H 𝕋) (ι' : ∀ a, M.obj a →ₗ[𝕋.base.Cᵐᵒᵖ] Fin (Δ.n a) → 𝕋.base.C), (∀ ⦃a T U⦄, Compare.LiesOn T (Submodule.map (ι a ∘ₗ (i.app a).hom) U) → Compare.LiesOn T (Submodule.map (ι' a) U)) ∧
    Δ.R.IsRowMatrixModel M ι' ∧ ∀ a, Δ.R.dim a ≤ Γ.R.dim a ∧ ∀ v ω, Hall Γ.R a v ω → Hall Δ.R a v ω := by
  refine (Γ.exists_chart of i fun b => ?_).imp fun _ => .imp fun _ => .imp_left fun k a T U => k.2 fun _ f => Compare.LiesOn T (U.map f)
  by_cases g : Γ.G b; swap; exact ⟨0, (absurd · g)⟩
  obtain ⟨Z, eq⟩ : ∃ Z, ⨆ (a : S) (s : 𝕐.all.sec ↑(b - a.1)), Mx.img (Γ.R.act a b s) = Z := ⟨_, rfl⟩
  have le (a : S) {s} (m : s ∈ 𝕐.all.sec ↑(b - a.1)) : Mx.img (Γ.R.act a b s) ≤ Z := eq ▸ le_iSup₂_of_le a ⟨s, m⟩ le_rfl
  have inv : Weak.Invariant Z := fun t w m => by
    let U : Submodule 𝕋.base.Cᵐᵒᵖ (Fin (Γ.n b) → 𝕋.base.C) := ⟨Z.toAddSubmonoid.comap (DistribSMul.toAddMonoidHom _ (spare t)), fun c v k => show spare t • (c • v) ∈ Z by
      rw [show spare t • (c • v) = MulOpposite.op (spare t • c.unop) • (spare t • v) from funext fun i => smul_mul' (spare t) (v i) c.unop]; exact Z.smul_mem _ k⟩
    refine (eq.ge.trans (iSup₂_le ?_) : Z ≤ U) m
    rintro a ⟨s, m⟩ _ ⟨w, rfl⟩
    exact le a (𝕐.hasSwaps.copy t m) ⟨spare t • w, by rw [Γ.smul t m]; exact (spare_move t _ w).symm⟩
  have inside : (i.app b).hom.range ≤ Z.comap (ι b) := (span b).trans (iSup₂_le fun a s => by rintro _ ⟨v, rfl⟩; exact le a s.2 ⟨_, of.comm (good a a.2) g s.2 v⟩)
  have dense : Z ≤ Rk.closure (ι b ∘ₗ (i.app b).hom).range := eq.ge.trans <| iSup₂_le fun a s => Rk.le_closure_iff.2 <| by
    rw [← Γ.R.mul_one s.2, Mx.img_mul]
    refine le_zero_iff.1 ((Rk.anti_right ?_).trans ((Rk.map_le ..).trans (of.shows (good a a.2)).dense.le))
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; obtain ⟨v, rfl⟩ := onto a a.2 v
    exact ⟨_, (congrArg (ι b) (Products.Rough.hom_act i _ v)).trans (of.comm (good a a.2) g s.2 _).symm⟩
  obtain ⟨Q, e⟩ := Weak.exists_odd_img (Rk.closed_closure _) inv.closure
  obtain ⟨B, reg, -⟩ := Mx.regular Q
  refine ⟨Q * B, fun _ => ⟨le_zero_iff.1 ((Rk.anti_right (LinearMap.ker_eq_bot.2 (inj b)).le).trans ((Rk.comap_le (i.app b).hom (ι b).ker ⊥).trans (of.shows g).ker.le)), fun w => ?_,
    le_zero_iff.1 ((Rk.mono_left (le_trans (by rw [Matrix.map_mul]; exact Mx.img_mul_le ..) e.le)).trans ((Rk.closure_left ..).trans (Rk.le_closure_iff.1 dense)).le)⟩⟩
  obtain ⟨x, l⟩ := e.ge (Rk.le_closure _ (inside ⟨w, rfl⟩))
  exact (congrArg _ l.symm).trans (.trans (by rw [Mx.lin_apply, mulVec_mulVec, ← Matrix.map_mul, reg]) l)

theorem exists_twisted (Γ : Bed H 𝕋) {c : Deg H} (cv : IsConvex c.1) : ∃ Δ : Bed H 𝕋, (∀ {M ι}, Γ.R.IsRowMatrixModel M ι →
    ∃ ι' : ∀ a, M.obj (a + c) →ₗ[𝕋.base.Cᵐᵒᵖ] Fin (Δ.n a) → 𝕋.base.C, (∀ ⦃a T U⦄, Compare.LiesOn T (Submodule.map (ι (a + c)) U) → Compare.LiesOn T (Submodule.map (ι' a) U)) ∧ Δ.R.IsRowMatrixModel (M.twist c) ι') ∧
    ∀ a, Δ.R.dim a = Γ.R.dim (a + c) ∧ ∀ ⦃v ω⦄, Hall Γ.R (a + c) v ω → Hall Δ.R a v ω := by
  let G : Weak.Degrees H := ⟨fun a => Γ.G (a + c), fun {a v} g p => add_right_comm a c v ▸ Γ.G.add g p,
    fun g => (Γ.G.down g).mono fun _ => (congrArg Γ.G.Mem (add_sub_right_comm ..)).mp⟩
  have mem {a b : Deg H} {s} (m : s ∈ 𝕐.all.sec ↑(b - a)) : s ∈ 𝕐.all.sec ↑(b + c - (a + c)) := by rwa [add_sub_add_right_eq_sub]
  let R : Weak.Rows 𝕋.base.C G (fun a => Γ.n (a + c)) 𝕐.all.sec :=
    ⟨fun a b => Γ.R.act (a + c) (b + c), fun m n => Γ.R.add (mem m) (mem n), fun g m n => Γ.R.mul g (mem m) (mem n), fun _ => Γ.R.off _, 𝕐.all.one_mem_sub⟩
  have hall a ⦃v ω⦄ (h : Hall Γ.R (a + c) v ω) : Hall R a v ω := by
    have x := h.unit; have y := h.large
    unfold Weak.Rows.Kernels at x
    rw [add_right_comm a c v] at x y; exact ⟨x, y⟩
  refine ⟨⟨R, fun g m => Γ.smul g (mem m), fun _ => Γ.const _, fun a g ω p => (Γ.hall (g.add cv) ω p).imp fun _ => .imp_right fun k x i θ j => hall _ (add_right_comm a c _ ▸ k x i θ j),
    fun g => Γ.good ((Weak.ample H).add g cv)⟩, fun {M ι} of => ⟨fun a => ι (a + c), fun _ _ _ => id, fun g => of.shows g, fun p q m v => ?_⟩, fun a => ⟨rfl, hall a⟩⟩
  have := of.comm p q (mem m) v
  rwa [add_sub_add_right_eq_sub] at this

end FormsAsCovers.Summit.Robustness.Sums
