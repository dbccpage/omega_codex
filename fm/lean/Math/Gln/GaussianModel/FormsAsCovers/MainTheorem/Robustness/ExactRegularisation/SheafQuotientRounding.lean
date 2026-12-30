import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.RealRowRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.ComparableProducts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.RoundingOnRay

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Exact
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Finset Filter Topology Transport Transport.Frame Products
open GenericFibreTheory.Rational hiding pre
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw)
open Language.Thick (coh)
open Products.Rough (HasLengths ex dm constants sharp isSharp_sharp)
open Rate.Fast (toSpaces)
open Values (Framing kind spaces onSpaces rank_onSpaces len_spaces flaw_spaces_le_flaw_top)

section
variable {P K : Type} [Divisors P] [GaussianFoundations.Laurent.OpField K] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}
  {M M' : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths M] [HasLengths M'] {N : GrMod (Y.all.deg H) (Spaces Kᵐᵒᵖ)}

def toPointRowsMap (f : spaces M ⟶ N) : M ⟶ (rowModuleFunctor _ _).obj N :=
  (⟨fun _ => (toPoints _).app _, fun _ _ _ => (toPoints _).naturality _⟩ : M ⟶ (rowModuleFunctor _ _).obj (spaces M)) ≫ (rowModuleFunctor _ _).map f

theorem length_range_toPointRowsMap (f : spaces M ⟶ N) (a) : dm ((toPointRowsMap f).app a).hom.range = rank (f.app a) := by
  rw [← Rough.length_range_rowModule_map]
  have z := (add_eq_zero.1 (off_null ((toPoints Kᵐᵒᵖ).app (M.obj a)))).2
  exact congrArg ENNReal.toReal ((QuaternionForms.Rk.mono_left (LinearMap.range_comp_le_range ..)).antisymm ((QuaternionForms.Rk.triangle _ ((toPointRowsMap f).app a).hom.range _).trans
    (add_le_of_nonpos_left ((QuaternionForms.Rk.range_left ..).trans_le (z ▸ QuaternionForms.Rk.anti_right fun _ ⟨v, e⟩ => ⟨v, congrArg (((rowModuleFunctor _ _).map f).app a) e⟩)))))

theorem length_comp_toPointRowsMap (i : M' ⟶ M) (f : spaces M ⟶ N) (a) : dm ((i.app a).hom.range.map ((toPointRowsMap f).app a).hom) = rank ((onSpaces i ≫ f).app a) := by
  rw [← length_range_toPointRowsMap, ← LinearMap.range_comp, toPointRowsMap, toPointRowsMap, Functor.map_comp]
  exact congrArg (fun f => dm (ModuleCat.Hom.hom f).range) ((toPoints _).naturality_assoc (i.app a) (((rowModuleFunctor _ _).map f).app a))
end

variable {d : ℕ} [NeZero d]

def IsNearAt {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {M : Y.Mod H} {Q : Y.Cx H} (S : Products.GradedSubmodules M) (π : M ⟶ rowsOf Q) (ε : ℝ) (a : Deg H) : Prop :=
  irreg Q a ≤ ε ∧ ex ⊤ (π.app a).hom.range ≤ ε ∧ ex (S.1 a) (π.app a).hom.ker ≤ ε ∧ ex (π.app a).hom.ker (S.1 a) ≤ ε

set_option maxHeartbeats 1600000 in
theorem eventually_near {C₀} (k : Framing d C₀) (K : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃Y : X.Over⦄ ⦃H h z⦄ ⦃σ : Stability (Y.Cx H)⦄
    (f : IsSharp (Y.all.rich H) h C₀ z σ) (E : Y.Sheaf H) (S : Products.GradedSubmodules E.M) ⦃D η⦄, IsThick E.cx → AreSmall Y D ((N : ℝ)⁻¹ • h) → 0 < η →
    ∀ Γ : AddSubgroup ℝ, (∀ n : ℕ, ↑n ∈ Γ) → (∀ x ∈ Set.Icc (1 : ℝ) N, x ∈ Γ → Rough.submoduleKoszulLength f.ample.axes.cen h (⊤ : Products.GradedSubmodules (GradedSubmodules.quot S)) (x • h) ≤ η) →
    (∀ n ∈ Set.Icc 1 N, ∀ g : Deg H, g.1 ∈ D → ∀ v, E.M.act (n • h) (n • h + g) (Y.all.of g 1) v ∈ S.1 _) →
    ∃ (Q : Y.Cx H) (π : E.M ⟶ rowsOf Q), (kind Y H D).Has h Q ∧ IsQuotient σ ((tw _ _ (k.o • h)).obj E.cx) ((tw _ _ (k.o • h)).obj Q) ∧ Below (Y.all.rich H) h N 1 Q E.cx ∧
      ∀ u : Deg H, IsConvex u.1 → IsConvex (h - u).1 → (∀ x ∈ Set.Icc (1 : ℝ) N, x ∈ Γ → Rough.submoduleKoszulLength f.ample.axes.cen h (⊤ : Products.GradedSubmodules (GradedSubmodules.quot S)) (x • h + u) ≤ η) →
        ∀ x ∈ Set.Icc (1 : ℝ) K, x ∈ Γ → IsNearAt S π (N * η) (x • h + u) := by
  have := k.one
  obtain ⟨N₁, round⟩ := (exists_real d k.N K k.one).exists
  filter_upwards [eventually_ge_atTop (3 * d + 2), tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * k.C), tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * N₁ : ℝ)]
    with N l₀ l₁ l₂ P _ X Y H h z σ f E S D η thick small pos Γ whole reg kills
  have am := f.ample
  let π : E.M ⟶ GradedSubmodules.quot S := ⟨fun a => ModuleCat.ofHom (S.1 a).mkQ, fun _ _ _ => rfl⟩
  let i : GradedSubmodules.mod S ⟶ E.M := ⟨fun a => ModuleCat.ofHom (S.1 a).subtype, fun _ _ _ => rfl⟩
  have onto a : Function.Surjective (π.app a) := (S.1 a).mkQ_surjective
  obtain ⟨w, bij⟩ : ∃ w : spaces E.M ⟶ coh 0 E.cx, ∀ a, IsConvex a.1 → IsIso (w.app a) := by
    let u := (GrMod.mapCoefficientsFunctor _ (toQuot Y.Cᵐᵒᵖ)).map ((HomologicalComplex.homologyFunctorSingleIso _ (.up ℤ) 0).inv.app E.M) ≫ (Rate.Roof.toRows (Y.all.axes H) _ 0).app _
    let w : spaces E.M ⟶ coh 0 E.cx := ⟨fun a => ObjectProperty.homMk (u.app a), fun a b x => ObjectProperty.hom_ext _ (u.comm a b x)⟩
    refine ⟨w, fun a c => ?_⟩
    have : IsIso ((isFinite _).ι.map (w.app a)) := IsIso.comp_isIso' ((GrMod.eval _ _ a ⋙ toQuot _).mapIso
      ((HomologicalComplex.homologyFunctorSingleIso _ (.up ℤ) 0).app E.M)).isIso_inv (Rate.Roof.isIso_toRows (E.regular _ c) 0)
    exact isIso_of_reflects_iso (w.app a) (isFinite _).ι
  have square a := (IsPushout.of_hasPushout (onSpaces π) w).map (GrMod.eval _ _ a)
  have iso a c : IsIso ((pushout.inl (onSpaces π) w).app a) := (square a).isIso_inl_of_isIso (inst := bij a c)
  have epi a : Epi ((pushout.inr (onSpaces π) w).app a) := (square a).epi_inr_of_epi (inst := (epi_iff_rank ((onSpaces π).app a)).2 (by
    rw [rank_onSpaces, len_spaces, LinearMap.range_eq_top.2 (onto a)]))
  have convex {x : ℝ} (l : 1 ≤ x) : IsConvex (x • h).1 := Divisors.smul_mem (zero_le_one.trans l) am.nef
  have flaw {c : Deg H} (cv : IsConvex c.1) (l : Rough.submoduleKoszulLength f.ample.axes.cen h (⊤ : Products.GradedSubmodules (GradedSubmodules.quot S)) c ≤ η) : Ranks.koszulHomologyLength₃ am.axes (pushout (onSpaces π) w) c ≤ η :=
    (Ranks.defect_le_add_of_isoError_le (η := 0) (pushout.inl (onSpaces π) w) fun k _ => by
      have := iso (c + k • h) (Divisors.add_mem cv (Rough.convex_nsmul am.nef k))
      rw [am.axes_h]; exact (isoError_of_isIso _).le).2.trans (by simpa using (flaw_spaces_le_flaw_top am.axes _).trans l)
  have sub {x} (m : x ∈ Set.Icc (1 : ℝ) N₁) : x ∈ Set.Icc (1 : ℝ) N := ⟨m.1, by linarith only [m.1, m.2, l₂]⟩
  obtain ⟨A, Q, g, t, low, band, kill, near⟩ := round am.axes (pushout.inr (onSpaces π) w) (k.window f) epi (fun _ => Rough.irregularity_sheafComplex_eq_zero E)
    Γ whole fun x m g => flaw (convex m.1) (reg x (sub m) g)
  have below : Below (Y.all.rich H) h N 1 Q E.cx := (((k.window f).cut t low.2.mono band.1).third t).mono (by linarith only [l₁, this])
  have := Real.pi_gt_three
  refine ⟨Q, toPointRowsMap (w ≫ Ranks.cohMap g),
    ⟨Ranks.Kind.Has.thick_below (κ := kind Y H ∅) ⟨(isThick_iff am).1 thick, fun _ m => m.1.elim, nofun⟩ am.nef below, fun y ⟨m, e⟩ =>
      kill y ((small.dom m).of_le am.nef (inv_anti₀ (by positivity) l₁)) ?_, nofun⟩,
    ⟨⟨_, t.map (tw _ _ (k.o • h)), low.1, low.2.mono (θ := Real.pi / 6)⟩, band.1.mono (θ := -(2 * Real.pi / 3)), band.2.mono (θ := Real.pi / 6)⟩, below, fun e ce cv late x m grid => ?_⟩
  · have l : (GradedSubmodules.quot S).act ((3 * d + 2) • h) ((3 * d + 2) • h + y.g) (Y.all.of y.g 1) = 0 :=
      ModuleCat.hom_ext (LinearMap.ext ((onto _).forall.2 fun v => (Submodule.Quotient.mk_eq_zero _).2 (kills _ ⟨by omega, l₀⟩ _ m v)))
    have z : (spaces (GradedSubmodules.quot S)).act ((3 * d + 2) • h) ((3 * d + 2) • h + y.g) y.x = 0 := ObjectProperty.hom_ext _
      (((toQuot _).congr_map ((congrArg _ (congrArg Subtype.val e)).trans l)).trans (Functor.map_zero ..))
    have := iso _ (Rough.convex_nsmul am.nef (3 * d + 2))
    exact zero_of_epi_comp ((pushout.inl (onSpaces π) w).app ((3 * d + 2) • h)) ((GrMod.Hom.comm ..).symm.trans ((z =≫ _).trans zero_comp))
  obtain ⟨a₁, a₂, a₃, a₄⟩ := near e ce cv (fun x m g => flaw (c := x • h + e) (Divisors.add_mem (convex m.1) ce) (late x (sub m) g)) x m grid
  replace a₄ := a₄ (onSpaces i ≫ w) (by
    rw [Category.assoc, ← pushout.condition, ← Category.assoc, show onSpaces i ≫ onSpaces π = 0 from GrMod.hom_ext fun a => ObjectProperty.hom_ext _
      (((toQuot _).map_comp (i.app a) (π.app a)).symm.trans (((toQuot _).congr_map (ModuleCat.hom_ext (LinearMap.ext fun v => (Submodule.Quotient.mk_eq_zero _).2 v.2) :
        i.app a ≫ π.app a = 0)).trans (Functor.map_zero ..))), zero_comp])
  rw [am.axes_h] at a₁ a₂ a₃ a₄
  have u := bij (x • h + e) (Divisors.add_mem (convex m.1) ce); have v := iso (x • h + e) (Divisors.add_mem (convex m.1) ce)
  generalize x • h + e = c at a₁ a₂ a₃ a₄ u v ⊢
  have b₁ := (length_range_toPointRowsMap (w ≫ Ranks.cohMap g) c).trans (rank_epi_comp (w.app c) _)
  rw [Category.assoc, ← length_comp_toPointRowsMap, show (i.app c).hom.range = S.1 c from (S.1 c).range_subtype] at a₄
  rw [← len_congr (asIso ((pushout.inl (onSpaces π) w).app c)), len_spaces, ← LinearMap.range_eq_top.2 (onto c), ← Submodule.map_top, Rough.dim_map_eq_sub_dim_inf_ker,
    show (π.app c).hom.ker = S.1 c from (S.1 c).ker_mkQ, top_inf_eq] at a₃
  rw [← Rough.length_top_rowModule] at a₂
  unfold IsNearAt
  generalize ((toPointRowsMap (w ≫ Ranks.cohMap g)).app c).hom = φ at a₄ b₁ ⊢
  have b₂ := Rough.dim_map_eq_sub_dim_inf_ker φ ⊤
  rw [Submodule.map_top, top_inf_eq] at b₂; rw [Rough.dim_map_eq_sub_dim_inf_ker] at a₄
  rw [Rough.ex_of_le le_top, Rough.ex_eq (S.1 c) φ.ker, Rough.ex_eq φ.ker (S.1 c), inf_comm φ.ker]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [a₁, a₂, a₃, a₄, b₁, b₂, mul_le_mul_of_nonneg_right l₂ pos.le, mul_nonneg N₁.cast_nonneg pos.le]

theorem eventually_rounds {C₀} (k : Framing d C₀) (K : ℕ) : ∀ᶠ N in atTop, Compare.Rounds k K N := by
  filter_upwards [eventually_near k K] with N near P _ X Y H h z σ f E S D η thick small pos reg kills
  obtain ⟨Q, π, a, b, c, near⟩ := near f E S thick small pos ⊤ (fun _ => trivial) (fun x m _ => reg x m) kills
  exact ⟨Q, π, a, b, c, fun x m => (congrArg (IsNearAt S π (N * η)) (add_zero (x • h))).mp
    (near 0 (zero_mem (Y.all.rich H).nef) (by rw [sub_zero]; exact f.ample.nef) (fun x m _ => by simpa only [add_zero] using reg x m) x m trivial)⟩

end FormsAsCovers.Summit.Robustness.Exact
