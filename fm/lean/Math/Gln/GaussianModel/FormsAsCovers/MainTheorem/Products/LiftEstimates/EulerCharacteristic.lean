import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.NearlyRegularImageRank
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.TwistedMapCopies
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.NearbyThickComplexes

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory Limits GaussianFoundations.Laurent QuaternionForms RamanujanBound RamanujanBound.Axes Finset Filter Topology FormsAsCovers.Summit.Transport
open Transport.Frame (rowsOf irreg IsSharp)
open FormsAsCovers.Shear (tw)
open Grand (PolyFun)
open Grand.Limit (Divisors IsConvex)

section

variable {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] [Algebra ℚ Kᵐᵒᵖ] {r : ℕ}
  {𝔹 : Axes 𝒜 r} {A : Language.Rich 𝔹} {σ : Stability (𝔹.Mod Kᵐᵒᵖ)} {O F : 𝔹.Mod Kᵐᵒᵖ} {M N N' : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths M] [HasLengths N] [HasLengths N']

theorem Fibre.coker_le_ex {f : M ⟶ N} {g : N' ⟶ N} (T : Fibre f g) (a) : cokerLen T.q a ≤ ex (g.app a).hom.range (f.app a).hom.range := by
  rw [← Submodule.map_top (g.app a).hom, ex_map]; exact ex_mono le_rfl fun _ ⟨_, e⟩ => (T.lift e).imp fun _ => And.right

set_option maxHeartbeats 800000 in
theorem exists_joins {o} {U Z : GradedSubmodules (rowsOf F)} (y : Spanned σ o U) (z : Spanned σ o Z) (i : M ⟶ rowsOf F) (φ : M ⟶ rowsOf O) (top : ∀ a, Z.1 a = (i.app a).hom.range)
    (bot : ∀ a, U.1 a = (φ.app a).hom.ker.map (i.app a).hom) : ∃ (W : Bool → 𝔹.Mod Kᵐᵒᵖ) (N : _) (_ : HasLengths N) (f : ∀ b, N ⟶ rowsOf (W b)), W false = O ∧
      IsExt y.T.A z.T.A (W true) ∧ ∀ ⦃c η⦄, y.Near c η → z.Near c η → kerLen i c ≤ η → cokerLen φ c ≤ η → irreg O c ≤ η → First.Joins f c (8 * η) := by
  obtain ⟨m, e⟩ := y.exists_hom z (𝟙 F) (by rw [CategoryTheory.Functor.map_id]; exact fun a => (bot a).trans_le (LinearMap.map_le_range.trans (top a).ge))
  replace e := ((rows K 𝔹).map_comp ..).symm.trans ((rows K 𝔹).congr_map (e.trans (Category.comp_id _)))
  obtain ⟨T, -⟩ := exists_fibre (𝔸 := 𝔹) (β := ⟨fun _ => ∅, 0, antitone_const, le_rfl⟩) (n := 0) (f := i) (fun _ => nofun) ((rows K 𝔹).map z.T.i) nofun nofun nofun nofun
  obtain ⟨W, k, t⟩ : ∃ (W : _) (k : _ ⟶ W), IsTri m k := ⟨_, _, Descent.tri_cone m⟩
  have := T.fin
  refine ⟨(cond · W O), T.X, T.fin, Bool.rec (T.p ≫ φ) (T.q ≫ (rows K 𝔹).map k), rfl, t.isExt, fun c η u v ker coker reg => ?_⟩
  obtain ⟨z₀, z₁, z₂, -⟩ := rows_tri z.T.tri c; obtain ⟨-, y₁, y₂, -⟩ := rows_tri y.T.tri c; obtain ⟨t₀, -, -, t₁⟩ := rows_tri t c
  have η0 := (Transport.Frame.irreg_nonneg ..).trans reg
  have left : cokerLen T.p c ≤ 0 := (T.symm.coker_le_ex c).trans (top c ▸ (ex_triangle ..).trans (add_nonpos v.escape.le z₂.le))
  have right : cokerLen T.q c ≤ η := (T.coker_le_ex c).trans ((ex_mono (by rintro _ ⟨x, rfl⟩; exact z₀ x) (top c).le).trans v.fill)
  have inj : kerLen ((rows K 𝔹).map m) c ≤ η := (dim_submodule_mono (by rw [← e]; exact LinearMap.ker_le_ker_comp ..)).trans (y₁.trans u.quot)
  have near : irreg W c ≤ 3 * η := by linarith only [(irreg_cone t c).1, u.sub, v.sub, inj]
  have same : ex ((T.p ≫ φ).app c).hom.ker ((T.q ≫ (rows K 𝔹).map k).app c).hom.ker ≤ η := by
    refine (ex_map (T.q.app c).hom _ (((rows K 𝔹).map k).app c).hom.ker).ge.trans ((ex_mono le_rfl (A' := (((rows K 𝔹).map m).app c).hom.range) ?_).trans
      ((ex_le_map (((rows K 𝔹).map z.T.i).app c).hom ..).trans ((add_le_add ((ex_mono ?_ ?_).trans ((ex_triangle ..).trans (add_nonpos u.escape.le y₂.le)))
        (z₁.trans v.quot)).trans (zero_add η).le)))
    · rintro _ ⟨x, rfl⟩; exact t₀ x
    · rintro _ ⟨_, ⟨x, m, rfl⟩, rfl⟩; exact (bot c).ge ⟨_, m, T.comm c x⟩
    · rw [← e]; exact (LinearMap.range_comp ..).le
  have size : rowLen (rowsOf O) c ≤ rowLen (rowsOf W) c + 7 * η := by
    have a := abs_le.1 u.chi; have b := abs_le.1 v.chi
    rw [top, dim_range_eq_sub_dim_ker] at b; rw [bot, dim_map_eq_sub_dim_inf_ker] at a
    linarith only [a, b, additive_chi c t.isExt, abs_le.1 (Transport.Frame.abs_chi_le W c), length_top_rowModule (Language.Thick.coh 0 W) c, near, rowLen_eq φ c, ker, coker,
      ex_nonneg ((φ.app c).hom.ker ⊓ (i.app c).hom.ker) ⊥]
  have joint {f : Bool → Submodule Kᵐᵒᵖ (T.X.obj c)} (a : f false = ((T.p ≫ φ).app c).hom.ker) (b : ex (f false) (f true) ≤ η) : ex ⊤ (⨅ j, f j) ≤ rowLen (rowsOf O) c + η :=
    (ex_triangle _ (f false) _).trans (add_le_add (a ▸ (ex_map _ ⊤ ⊥).ge.trans (dim_submodule_mono le_top)) ((ex_iInf_le ..).trans (by simpa using b)))
  rintro (_ | _)
  · exact ⟨reg.trans (by linarith only [η0]), (cokerLen_comp T.p φ c).trans (by linarith only [left, coker, η0]), (joint rfl same).trans (add_le_add le_rfl (by linarith only [η0]))⟩
  · exact ⟨near.trans (by linarith only [η0]), (cokerLen_comp T.q ((rows K 𝔹).map k) c).trans (by linarith only [right, t₁, u.sub, η0]),
      (joint rfl same).trans (show _ ≤ rowLen (rowsOf W) c + _ by linarith only [size])⟩

theorem exists_twisted (𝔸) [NeZero r] [Same 𝔹 𝔸] {F : 𝔸.Mod Kᵐᵒᵖ} {a c : G} (i : M ⟶ N.twist c) (φ : M ⟶ rowsOf O) (u : N.twist (a + c) ⟶ rowsOf F) :
    ∃ (j : M.twist a ⟶ rowsOf F) (ψ : M.twist a ⟶ rowsOf ((switch 𝔸).obj ((tw _ _ a).obj O))), ∀ b,
      (GradedSubmodules.map u (twist (untwist (GradedSubmodules.map i ⊤)) (a + c))).1 b = (j.app b).hom.range ∧
      (GradedSubmodules.map u (twist (untwist (GradedSubmodules.map i (pre φ ⊥))) (a + c))).1 b = (ψ.app b).hom.ker.map (j.app b).hom ∧
      kerLen j b ≤ kerLen u b + kerLen i (b + a) ∧ cokerLen ψ b ≤ cokerLen φ (b + a) := by
  have comm {a a' b b'} (e : a = a') (f : b = b') (x) : N.act a b x ≫ N.act b b' 1 = N.act a a' 1 ≫ N.act a' b' x := by subst e f; simp
  let f : M.twist a ⟶ N.twist (a + c) := (GrMod.twistF _ _ a).map i ≫ ⟨fun _ => N.act _ _ 1, fun _ _ => comm (add_assoc ..) (add_assoc ..)⟩
  obtain ⟨e⟩ : Nonempty ((rowsOf O).twist a ≅ rowsOf ((switch 𝔸).obj ((tw _ _ a).obj O))) :=
    ⟨(Transport.Frame.rowModuleFunctor _ _).mapIso ((coh_switch (𝔸' := 𝔸) 0 ((tw _ _ a).obj O)).some ≪≫ (Rate.Fast.rows_tw 0 a O).some).symm⟩
  let ψ : M.twist a ⟶ (rowsOf O).twist a := (GrMod.twistF _ _ a).map φ
  refine ⟨f ≫ u, ψ ≫ e.hom, fun b => ?_⟩
  have key (x) (p : b + a + c = x) : (∀ V, (untwist (GradedSubmodules.map i V)).1 x = (V.1 (b + a)).map (i.app (b + a) ≫ N.act _ x 1).hom) ∧
      dm (i.app (b + a) ≫ N.act _ x 1).hom.ker = kerLen i (b + a) := by subst p; simp only [GrMod.act_one, untwist_apply]; exact ⟨fun _ => rfl, rfl⟩
  obtain ⟨rows, ker⟩ := key _ (add_assoc ..)
  have all (V) : (GradedSubmodules.map u (twist (untwist (GradedSubmodules.map i V)) (a + c))).1 b = (V.1 (b + a)).map ((f ≫ u).app b).hom := (congrArg _ (rows V)).trans (Submodule.map_comp ..).symm
  exact ⟨(all ⊤).trans (Submodule.map_top _), (all _).trans (congrArg _ (lens_iso ψ e b).2.symm), (kerLen_comp f u b).trans (add_le_add le_rfl ker.le), (lens_iso ψ e b).1⟩

end

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {c : Deg H} {𝔹 : Axes (Y.all.deg H) d}
  [Same 𝔹 (Y.all.axes H)] {O : 𝔹.Mod Y.Cᵐᵒᵖ}

structure Span.Tight (S : Span (M.twist c) (rowsOf O)) (h : Deg H) (R : ℕ) (η : ℝ) : Prop where
  pos : 0 < η
  thick : IsThick ((switch (Y.all.axes H)).obj O)
  top : IsNear (GradedSubmodules.mod (untwist (M := power M S.κ) S.top)) h (ball h c R) η
  bot : IsNear (GradedSubmodules.mod (untwist (M := power M S.κ) S.bot)) h (ball h c R) η
  rows : ∀ a ∈ ball h 0 R, kerLen S.i a ≤ η ∧ cokerLen S.φ a ≤ η ∧ irreg O a ≤ η

theorem isThick_zero {E : Y.Cx H} (z : IsZero E) : IsThick E := tendsto_const_nhds.congr fun _ => (thin_nonneg ..).antisymm <| thin_le_of le_rfl fun _ _ _ =>
  (loss_eq_sum ..).trans_le (sum_nonpos fun _ _ => lossAt_le.trans (by simp [Tests.Mods.row_zero z]))

theorem isKept_thick : First.IsKept (Y.all.rich H) (IsThick (Y := Y) (H := H)) := ⟨⟨isThick_zero, fun n t => t.shift n, .ext₂⟩, isThick_of_below⟩

set_option maxHeartbeats 1600000 in
variable (d) in
theorem exists_tight (C : ℕ) : ∃ q : ℕ, ∃ Γ : ℝ, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {M : Y.Mod H} {a c h s : Deg H} {𝔹} [Same 𝔹 (Y.all.axes H)]
    {O : 𝔹.Mod Y.Cᵐᵒᵖ} {S : Span (M.twist c) (rowsOf O)} {n R η ν} {ρ : Hall.Angles.RankFn (Y.Cx H)}, S.Tight h R η → IsSheaf M → IsAmple (Y.all.rich H) h →
    Near.Second.IsHeart C s ν ρ → IsConvex s.1 → IsConvex (h - (C + d + 1) • s).1 → IsConvex (a + c).1 → a ∈ ball h 0 n → n + q ≤ R →
    |expectedLiftLength ν h (untwist (M := power M S.κ) S.top) (a + c) - expectedLiftLength ν h (untwist (M := power M S.κ) S.bot) (a + c) - extend ν (shift a O.obj.chi)| ≤ Γ * η := by
  obtain ⟨q, Γ, one, near⟩ := exists_near_span d
  obtain ⟨k, k0, D, close⟩ := First.exists_close d
  obtain ⟨B, B0, large⟩ := ((eventually_gt_atTop (0 : ℝ)).and (eventually_ge_atTop (C * (C + d + 1) * (cost d k * (d + 1))))).exists
  refine ⟨q + 1, D * 8 * Γ * B, fun {P _ X Y H M a c h s 𝔹 _ O S n R η ν ρ} t sheaf am heart nef wide p mem l => ?_⟩
  have := sheaf.lengths; have := S.fin
  obtain ⟨𝔸, _, rfl⟩ : ∃ 𝔸, Same (Y.all.axes H) 𝔸 ∧ 𝔸.h = h := ⟨am.axes, inferInstance, rfl⟩
  rw [expectedLiftLength, expectedLiftLength, shift_hilbert am (sheaf.pow S.κ) p, shift_hilbert am (sheaf.pow S.κ) p]
  let E := (sheaf.pow S.κ).toSheaf.twist _ p
  replace near {Z : GradedSubmodules (power M S.κ)} (r : IsNear (GradedSubmodules.mod Z) 𝔸.h (ball 𝔸.h c R) η) := near 𝔸 am E (Z := twist Z (a + c)) (δ := η) fun b x y =>
    submoduleKoszulLength_twist.trans_le (isNear_iff.1 r 𝔸 rfl _ (ball_trans (a := a + c) (n := q) am.cv (ball_congr mem) (ball_above am.cv (convex_of x) (convex_of y))))
  obtain ⟨j, ψ, all⟩ := exists_twisted (N := power M S.κ) (a := a) (Y.all.axes H) S.i S.φ (unit E)
  obtain ⟨W, N, _, f, e, ext, joins⟩ := exists_joins (span am E (twist (untwist (M := power M S.κ) S.bot) (a + c))) (span am E (twist (untwist (M := power M S.κ) S.top) (a + c))) j ψ
    (all · |>.1) (all · |>.2.1)
  have fine := am.smul (inv_pos.2 (Nat.cast_pos.2 k0))
  have eq : 𝔸.h = (k : ℝ) • (k : ℝ)⁻¹ • 𝔸.h := (smul_inv_smul₀ (by positivity) _).symm
  generalize (k : ℝ)⁻¹ • 𝔸.h = g at fine eq
  have more := le_mul_of_one_le_left t.pos.le one
  have main := close (η := 8 * (Γ * η)) f (t := fun E => ν (Grand.GradedComplexes.hilbert E) / B) (Transport.Frame.moves Y H) fine isKept_thick
    (Bool.rec (e ▸ (t.thick.twist a).iso (switchTw ..)) (.ext₃ ext (isThick_span ..) (isThick_span ..))) (fun i m => by
      have x := convex_nsmul fine.cv i
      have y : IsConvex (𝔸.h - i • g).1 := convex_of (convex_smul fine.cv (t := k - i) (by simpa using (mem_Icc.1 m).2)) (by rw [eq]; module)
      obtain ⟨u, v, w⟩ := t.rows (i • g + a) (ball_trans (n := 1) am.cv mem (ball_above am.cv (convex_of x) (convex_of y)))
      exact joins (near t.bot _ x y) (near t.top _ x y) ((all _).2.2.1.trans (by rw [(lens_unit E x).1, zero_add]; exact u.trans more)) ((all _).2.2.2.trans (v.trans more))
        (by rw [irreg_switch, irreg_twist]; exact w.trans more))
    (fun _ _ _ t => by simp only [Grand.GradedComplexes.hilbert_additive t, map_add, add_div]) fun E x t small => by
      have x0 := Tests.Mods.row_nonneg.trans (small 1 (by simp))
      have sum : size g ((tw _ _ g).obj E) ≤ (d + 1) * x := (size_eq_sum ..).trans_le ((sum_le_card_nsmul _ _ x fun i m =>
        (Tests.Mods.row_tw ..).trans_le (succ_nsmul g i ▸ small _ (by simpa using m))).trans (by simp))
      rw [abs_div, abs_of_pos B0, div_le_iff₀ B0]
      refine (heart_le heart nef t (x := cost d k * ((d + 1) * x)) fun i _ => ?_).trans (by grw [← large]; linarith only)
      have := (row_le (A := Y.all.rich H) (K := k) (a := (i + 1) • s - g) fine.nef ⟨convex_add (g := (k : ℝ) • g + ((i + 1) • s - g)) (convex_nsmul nef (i + 1))
        (convex_smul fine.cv (t := k - 1) (by simpa)), convex_add (g := (k : ℝ) • g - ((i + 1) • s - g)) (convex_wide (n := i + 1) nef wide) fine.cv (by rw [← eq]; module)⟩ _).trans
          (mul_le_mul_of_nonneg_left sum (cost_twist_constant_pos ..).le)
      rwa [show Tests.Mods.row ((tw _ _ g).obj E) _ = _ from Tests.Mods.row_tw .., sub_add_cancel] at this
  rw [← sub_div, abs_div, abs_of_pos B0, div_le_iff₀ B0, e, ← extend_chi ((switch _).obj _), chi_switch, show ((tw _ _ a).obj O).obj.chi = shift a O.obj.chi from
    funext Grand.GradedComplexes.chi_twist] at main
  rw [extend_chi, extend_chi, Grand.GradedComplexes.hilbert_additive ext, map_add, add_sub_cancel_left]; exact main.trans_eq (by ring)

end FormsAsCovers.Summit.Products.Rough
