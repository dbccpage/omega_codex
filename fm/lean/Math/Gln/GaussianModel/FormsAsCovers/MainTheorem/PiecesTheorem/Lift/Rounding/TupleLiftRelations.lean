import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Quotients.ConvexRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Rounding.MapToRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.DirectImageCommutes

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes GenericFibreTheory.Rational Matrix Generic
open GaussianFoundations.Laurent (OpField Op)
open QuaternionForms (Mx.lin Mx.rk)
open Grand.Limit (Divisors)
open FormsAsCovers.Summit.Diagonal.PartialClassEmbedding (ground_mem groundMap)
open Language.Thick (coh)
open Transport.Frame (rowModuleFunctor)

local notation "Cvx" => Grand.Limit.IsConvex
local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

theorem _root_.FormsAsCovers.Summit.Generic.Shadow.rank_le {G B S R α β : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
    [Ring R] [BigLength R] [Fintype α] [Fintype β] {V M : GrMod 𝒜 (ModuleCat.{0} R)} {W} (u : Shadow V M W) (a : α → W) (b : β → W) {s : α → β → B} (m : ∀ i j, s i j ∈ 𝒜 (b j - a i)) :
    letI r (V : GrMod 𝒜 (ModuleCat.{0} R)) := 𝔤 (Generic.matrix V (a · |>.1) (b · |>.1) s).range ⊥
    r V ≤ r M + ∑ j, 𝔤 (u.app (b j)).hom.ker ⊥ ∧ r M ≤ ∑ i, 𝔤 ⊤ (u.app (a i)).hom.range + r V := by
  let f := LinearMap.piMap fun i => (u.app (a i)).hom
  let g := LinearMap.piMap fun j => (u.app (b j)).hom
  have comm : (Generic.matrix V (a · |>.1) (b · |>.1) s).range.map g = f.range.map (Generic.matrix M (a · |>.1) (b · |>.1) s) := by
    rw [← LinearMap.range_comp, ← LinearMap.range_comp]
    refine congrArg _ (LinearMap.ext fun v => funext fun j => ?_)
    simpa [f, g, Generic.matrix] using Finset.sum_congr (s₁ := .univ) rfl fun i _ => congr($(u.comm (a i) (b j) (m i j)) (v i))
  rw [← QuaternionForms.Gauge.pi, ← QuaternionForms.Gauge.pi, Submodule.pi_top, Submodule.pi_univ_bot,
    show Submodule.pi .univ (fun j => (u.app (b j)).hom.ker) = g.ker by ext; simp [g, funext_iff],
    show Submodule.pi .univ (fun i => (u.app (a i)).hom.range) = f.range by ext; simp [f, funext_iff, Classical.skolem]]
  beta_reduce
  generalize Generic.matrix V _ _ s = x, Generic.matrix M _ _ s = y at comm ⊢
  constructor
  · refine (QuaternionForms.Gauge.triangle _ _ g.ker _).trans (add_le_add_left ?_ _)
    rw [← bot_sup_eq g.ker, ← QuaternionForms.Gauge.map_map, comm]; exact QuaternionForms.Gauge.mono _ LinearMap.map_le_range bot_le
  refine (QuaternionForms.Gauge.triangle _ _ (f.range.map y) _).trans (add_le_add ?_ ?_)
  · rw [← Submodule.map_top y, QuaternionForms.Gauge.map_map]; exact QuaternionForms.Gauge.anti_right _ le_sup_left
  rw [← comm, ← Submodule.map_bot g, QuaternionForms.Gauge.map_map]; exact QuaternionForms.Gauge.anti_right _ bot_le

variable {P K : Type} [Divisors P] [OpField K] [Algebra ℚ K] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {n : Deg H → ℕ}

variable (Y) in
def groundProper : Robustness.Link.Proper X.self Y id :=
  have e : (Robustness.Link.Proper.ground (ρ := id) (Summit.Model.Hom.refl X) Y).ring = Diagonal.PartialClassEmbedding.ground Y := RingHom.ext fun _ => funext fun _ =>
    congr($(GaussianFoundations.Laurent.UltraPower.map_id (F := Y.F)) _)
  ⟨(Robustness.Link.Proper.ground (ρ := id) (Summit.Model.Hom.refl X) Y).isPull, Diagonal.PartialClassEmbedding.ground Y, ground_mem Y, fun m => by
    have k := (Robustness.Link.Proper.ground (ρ := id) (Summit.Model.Hom.refl X) Y).proper m; simp only [e] at k; exact k⟩

set_option maxHeartbeats 800000 in
theorem exists_falls {Γ : Weak.Cone K Y n} {Δ : Weak.Cone K X.self n} {f : K →+* K} (same : ∀ a b s, (Δ.act a b s).map f = Γ.act a b (Diagonal.PartialClassEmbedding.ground Y s))
    {Q : (Y.all.axes H).Mod Kᵐᵒᵖ} {top : Deg H} (g : Shadow Γ.module ((rowModuleFunctor _ _).obj (coh 0 Q)) {c | Cvx c.1 ∧ Cvx (top - c).1}) :
    ∃ F : Falls Δ f (coh 0 ((groundProper Y).cx (Tests.Space.polar H).2 Q)) top, ∀ a m, Cvx a.1 → RamanujanBound.rank (F.down a) = (erank (g.app ⟨a, m⟩)).toReal := by
  obtain ⟨i⟩ : Nonempty (coh 0 ((groundProper Y).cx (Tests.Space.polar H).2 Q) ≅ (groundMap Y H).res (coh 0 Q)) :=
    Far.Line.coh_direct ((groundProper Y).proper (Tests.Space.polar H).2).axes 0 Q
  generalize coh 0 ((groundProper Y).cx (Tests.Space.polar H).2 Q) = N at i ⊢
  have j := pointRowsModuleIso (coh 0 Q)
  generalize hasRows_rowModule (coh 0 Q) = fin at j
  generalize (rowModuleFunctor _ _).obj (coh 0 Q) = V at g fin j
  generalize coh 0 Q = M at i j
  let O (a) : FiniteLengthCat Kᵐᵒᵖ := ⟨V.obj a, (fin a).lt_top⟩
  have each (a) : ∃ x : (⟨.of _ (Fin (n a) → K), tuples_fin.lt_top⟩ : FiniteLengthCat Kᵐᵒᵖ) ⟶ O a, ∀ p m v w, Γ.val p w = Γ.act a a 1 *ᵥ v → x.hom v = g.app ⟨a, m⟩ w := by
    by_cases p : Cvx a.1 ∧ Cvx (top - a).1; swap; exact ⟨0, fun _ y => (p y).elim⟩
    exact ⟨ObjectProperty.homMk (ModuleCat.ofHom ((g.app ⟨a, p⟩).hom ∘ₗ (LinearEquiv.ofInjective _ (Γ.val_injective p.1)).symm.toLinearMap ∘ₗ
      (Mx.lin (Γ.act a a 1)).codRestrict _ fun v => (Γ.range_val p.1).ge ⟨v, rfl⟩)), fun _ m _ _ e => congrArg (g.app ⟨a, m⟩) ((LinearEquiv.symm_apply_eq _).2 (Subtype.ext e.symm))⟩
  choose x eq using each
  refine ⟨⟨fun a => (blur _).map (x a) ≫ j.inv.app a ≫ i.inv.app a, ?_⟩, fun a m p => ?_⟩
  · rintro a b _ s p q rfl m
    have one := (i.inv.comm a b (X.self.all.of (b - a) s)).symm.trans ((groundMap Y H).res_act M m =≫ _)
    have two : (blur _).map (x a) ≫ (spaces fin).act a b (Y.all.of (b - a) (Diagonal.PartialClassEmbedding.ground Y s)) = onTuples ((Δ.act a b s).map f) ≫ (blur _).map (x b) := by
      refine ((blur _).map_comp (x a) (ObjectProperty.homMk (Y := O b) (V.act a b _))).symm.trans (.trans ((blur _).congr_map (ObjectProperty.hom_ext _ (ModuleCat.hom_ext
        (LinearMap.ext fun (v : _ → K) => ?_)))) ((blur _).map_comp ..))
      obtain ⟨w, (e : _ = _ *ᵥ v)⟩ := (Γ.range_val p.1).ge ⟨v, rfl⟩
      replace m := ground_mem Y m
      refine (congrArg (V.act a b _) (eq a p.1 p v w e)).trans (congr($(g.comm ⟨a, p⟩ ⟨b, q⟩ (Tests.Filtration.of_mem ..)) w).symm.trans (eq b q.1 q (_ *ᵥ v) _ ?_).symm)
      refine (congrArg (Γ.val q.1) congr($(Γ.mul_eq m) w)).trans ((Γ.val_step p.1 q.1 m w).trans ?_)
      rw [e, same, mulVec_mulVec, mulVec_mulVec, Γ.mul p.1 p.1 q.1 (Y.all.one_mem_sub a) m, Γ.mul p.1 q.1 q.1 m (Y.all.one_mem_sub b), mul_one, one_mul]
    simp only [Category.assoc, ← reassoc_of% two]
    exact _ ≫= (_ ≫= one).trans (j.inv.comm_assoc a b _ _).symm
  have := (GrMod.isIso_iff j.inv).1 inferInstance a; have := (GrMod.isIso_iff i.inv).1 inferInstance a
  have := IsIso.comp_isIso' ‹IsIso (j.inv.app a)› this
  refine (rank_comp_mono _ (j.inv.app a ≫ i.inv.app a)).trans ((rank_blur _).trans (congrArg _ ?_))
  rw [erank_gauge, show (x a).hom.hom.range = (g.app ⟨a, m⟩).hom.range from le_antisymm (fun _ ⟨v, e⟩ => ((Γ.range_val p).ge ⟨v, rfl⟩).imp fun w k => (eq a p m v w k).symm.trans e)
    fun _ ⟨w, e⟩ => ⟨_, (eq a p m _ w ((Weak.Cone.val_eq ..).symm.trans (Γ.val_step p p (Y.all.one_mem_sub a) w))).trans e⟩]
  simp; rfl

end FormsAsCovers.Summit.Prime.Lift
