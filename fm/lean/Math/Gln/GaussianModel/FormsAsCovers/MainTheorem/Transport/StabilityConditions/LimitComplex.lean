import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.SubquotientDefect
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.FreeResolution
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.RoundingRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Flat.Main

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Transport.Frame
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes GenericFibreTheory.Rational Finset Filter Topology FormsAsCovers.Language
open FormsAsCovers.Sheaf (kos kos_apply KoszulIndex defect)
open FormsAsCovers.Summit.Model (IsExactAt block blockRank dim)
open QuaternionForms (Rk IsLat)
open FormsAsCovers.Language.Thick (coh)

section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 𝔸' : Axes 𝒜 r} {R : Type} [Ring R] {M N : GrMod 𝒜 (ModuleCat.{0} R)} {a g k : G} {Δ : Set G}

theorem kos_eq (a b) : kos 𝔸 M a b = block M (fun _ => a) (fun _ => b) fun U T => (Koszul.coef 𝔸.cen U T).1 := by
  refine LinearMap.ext fun v => funext fun U => Eq.symm ?_
  simp only [kos_apply, Model.block_apply, Koszul.coef, AddSubmonoidClass.coe_finsetSum, map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
  refine sum_comm.trans (sum_congr rfl fun i _ => (Fintype.sum_eq_single (U.erase i) fun T n => by simp [n.symm]).trans ?_)
  rw [ite_eq_left rfl, AddSubgroupClass.coe_zsmul, map_zsmul]; rfl

theorem isExactAt_of_kos (h : ∀ n ≤ r + 1, ∃ a, a + 𝔸.h = g + n • 𝔸.h ∧ (kos 𝔸 M (a + 𝔸.h) (a + 𝔸.h + 𝔸.h)).ker ≤ (kos 𝔸 M a (a + 𝔸.h)).range) :
    IsExactAt 𝔸 M g := fun v => ⟨fun z => by
  have pre {a b} (e : a = b) (c x v) : M.act b c x (M.act a b 1 v) = M.act a c x v := by subst e; rw [M.act_one]; rfl
  have post {b c} (e : b = c) (a x v) : M.act b c 1 (M.act a b x v) = M.act a c x v := by subst e; rw [M.act_one]; rfl
  have one (n) (l : n ≤ r + 1) : ∃ u, kos 𝔸 M (g + n • 𝔸.h - 𝔸.h) (g + n • 𝔸.h) u = fun T => if #T = n then M.act _ _ 1 (v T) else 0 := by
    obtain ⟨a, e, h⟩ := h n l
    rw [e] at h; rw [← eq_sub_of_add_eq e]
    refine h (funext fun U => ?_)
    rw [kos_apply]
    by_cases c : #U = n + 1
    · refine .trans ?_ ((congrArg (M.act _ (g + n • 𝔸.h + 𝔸.h) 1).hom (congrFun z U)).trans (map_zero _))
      rw [Model.koszul_apply, map_sum]
      exact sum_congr rfl fun i m => by
        have k : #(U.erase i) = n := by simp [m, c]
        rw [ite_eq_left k, map_zsmul, pre (by rw [k]), post (by rw [c]; module)]
    · exact sum_eq_zero fun i m => by rw [ite_eq_right fun k : #(U.erase i) = n => c (k ▸ (card_erase_add_one m).symm), map_zero, smul_zero]
  choose! u e using one
  refine ⟨fun T => M.act _ _ 1 (u (#T + 1) T), funext fun U => ?_⟩
  have := congrFun (e #U (by simpa using card_le_univ U)) U
  rw [ite_eq_left rfl, M.act_one, kos_apply] at this
  rw [Model.koszul_apply]
  exact .trans (sum_congr rfl fun i m => by rw [pre (by module), card_erase_add_one m]) this, fun ⟨u, e⟩ => e ▸ Model.koszul_koszul u⟩

variable [BigLength R]

open GenericFibreTheory.Test in
theorem defect_congr (u : M.map (toQuot R) ⟶ N.map (toQuot R)) (h : ∀ p : ℤ, |p| ≤ r + 5 → IsIso (u.app (p • 𝔸.h + a))) :
    defect 𝔸 M a (a + 𝔸.h) (a + 𝔸.h + 𝔸.h) = defect 𝔸 N a (a + 𝔸.h) (a + 𝔸.h + 𝔸.h) := by
  have := serreQuotientLength_congr ((koszulMap (𝔸 := 𝔸) (g := a) (a := 0) (toQuot R) M).symm ≪≫ ShortComplex.homologyMapIso (koszulIso u fun p m => h p (by grind)) ≪≫ koszulMap (toQuot R) N)
  rwa [serreQuotientLength_obj, serreQuotientLength_obj, elength_koszul_homology_eq_defect, elength_koszul_homology_eq_defect, ← deg_succ 𝔸 a (0 + 1), ← deg_succ, show deg 𝔸 a 0 = a by simp [deg]] at this

def toCoh (L : Rounding 𝔸 Δ M) : (L.K.homology 0).map (toQuot R) ⟶ (coh 0 L.cx).map (isFinite R).ι := (Rate.Roof.toRows 𝔸 R 0).app L.K

theorem defect_eq_zero [Same 𝔸 𝔸'] (L : Rounding 𝔸 Δ M) (h : ∀ p : ℤ, |p| ≤ r + 5 → p • 𝔸'.h + a ∈ Δ) : defect 𝔸' M a (a + 𝔸'.h) (a + 𝔸'.h + 𝔸'.h) = 0 := by
  let u : (coh 0 L.cx).map (isFinite R).ι ⟶ (rowsOf L.cx).map (toQuot R) := ⟨fun _ => (pointsIso R).hom.app _, fun _ _ _ => (pointsIso R).hom.naturality _⟩
  rw [← defect_congr ((GrMod.mapCoefficientsFunctor 𝒜 (toQuot R)).map L.π) fun p l => have := L.iso _ (h p l); (toQuot R).map_isIso (L.π.app _),
    defect_congr (toCoh L ≫ u) fun p l => IsIso.comp_isIso' (Rate.Roof.isIso_toRows (L.saturated _ (h p l)) 0) ((pointsIso R).app _).isIso_hom]
  simpa using defect_le (𝔸' := 𝔸') (X := L.cx) (x := 0) fun p l => by rw [irreg, L.row_eq (h p l), L.len_eq (h p l), sub_self]

variable [Module ℝ G] {A : Rich 𝔸}

theorem dom_window (u : Dom A k a) (v : Dom A k (a + (r + 1) • g)) {n : ℕ} (l : n ≤ r + 1) (p : ℤ) (m : |p| ≤ r + 5) : Dom A ((13 : ℝ) • k) (p • g + (a + n • g - g)) := by
  have d {x : ℝ} (z : 0 ≤ x) (l : x ≤ 6) := (((v.sub u).smul z).congr (a := (2 * x) • k) (b := (x * (r + 1)) • g)).of_le u.nef (y := 12) (by linarith)
  have b : |(p + n - 1 : ℝ) / (r + 1)| ≤ 6 := by rw [abs_div, abs_of_pos (r.cast_add_one_pos (α := ℝ)), div_le_iff₀ r.cast_add_one_pos]; norm_cast; grind
  have : Dom A ((12 : ℝ) • k) (((p + n - 1 : ℝ) / (r + 1) * (r + 1)) • g) := (_root_.le_total 0 _).elim (d · (le_of_abs_le b)) fun z =>
    (d (neg_nonneg.2 z) ((neg_le_abs _).trans b)).neg.congr
  rw [div_mul_cancel₀ _ r.cast_add_one_ne_zero] at this
  exact (this.add u).congr

theorem _root_.FormsAsCovers.Summit.Transport.IsExact.defect [Algebra ℚ R] [Same 𝔸 𝔸'] (e : IsExact A ((2 : ℝ) • k) M) (am : IsAmple A k) (fin : ∀ a, elen (M.obj a) ≠ ⊤)
    (h : ∀ p : ℤ, |p| ≤ r + 5 → Dom A k (p • 𝔸'.h + a)) : defect 𝔸' M a (a + 𝔸'.h) (a + 𝔸'.h + 𝔸'.h) = 0 := defect_eq_zero (e.rounding am fun a _ => fin a).some h

variable {K : Type} [GaussianFoundations.Laurent.OpField K] {M : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)}

theorem gauge_eq {V : Type} [AddCommGroup V] [Module Kᵐᵒᵖ V] (U W : Submodule Kᵐᵒᵖ V) : Grand.ParametrisedFamilies.gauge Kᵐᵒᵖ U W = Rk U W :=
  (Rk.top_bot_subtype (U.map W.mkQ)).trans (by rw [Rk.map_bot, Submodule.ker_mkQ])

theorem isExactAt_of_defect [∀ a, IsLat K (M.obj a)] (u : Dom A k a) (v : Dom A k (a + (r + 1) • 𝔸'.h))
    (h : ∀ a, (∀ p : ℤ, |p| ≤ r + 5 → Dom A ((13 : ℝ) • k) (p • 𝔸'.h + a)) → defect 𝔸' M a (a + 𝔸'.h) (a + 𝔸'.h + 𝔸'.h) = 0) : IsExactAt 𝔸' M a :=
  isExactAt_of_kos fun _ l => ⟨_, sub_add_cancel .., Model.saturated_range _ ((gauge_eq ..).symm.trans (h _ (dom_window u v l)))⟩

theorem _root_.FormsAsCovers.Summit.Transport.Rounding.isExactAt [∀ a, IsLat K (M.obj a)] [Same 𝔸 𝔸'] (L : Rounding 𝔸 {a | Dom A ((13 : ℝ) • k) a} M) (u : Dom A k a)
    (v : Dom A k (a + (r + 1) • 𝔸'.h)) : IsExactAt 𝔸' M a := isExactAt_of_defect u v fun _ => defect_eq_zero L

end

open Tests.Filtration

section
variable {P A K : Type} [Ring A] [GaussianFoundations.Laurent.OpField K] {S : Tests.Space P} {d : ℕ} {F : Tests.Filtration S d A} {H : S.Convex} (𝔸 : Axes (F.deg H) d)
  {M : GrMod (F.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}

variable (M) in
def gap (a : S.under H) : ℝ := letI f a := blockRank M (fun _ => a) (fun _ => a + 𝔸.h) fun U T => (Koszul.coef 𝔸.cen U T).1
  Fintype.card (KoszulIndex d) * dim M (a + 𝔸.h) - f a - f (a + 𝔸.h)

theorem gap_eq (fin : ∀ a, elen (M.obj a) ≠ ⊤) (a) : defect 𝔸 M a (a + 𝔸.h) (a + 𝔸.h + 𝔸.h) = .ofReal (gap 𝔸 M a) ∧ 0 ≤ gap 𝔸 M a := by
  have z := GenericFibreTheory.Test.kos_kos (𝔸 := 𝔸) (g := a) M 0 (a + 𝔸.h + 𝔸.h)
  rw [← GenericFibreTheory.Test.deg_succ, show GenericFibreTheory.Test.deg 𝔸 a 0 = a by simp [GenericFibreTheory.Test.deg]] at z
  have e := Rk.pi (fun _ : KoszulIndex d => (⊤ : Submodule Kᵐᵒᵖ (M.obj (a + 𝔸.h)))) fun _ => ⊥
  rw [Submodule.pi_top, Submodule.pi_univ_bot, ← Rk.range_add_ker (kos 𝔸 M _ (a + 𝔸.h + 𝔸.h)),
    ← Rk.add_of_le (X := LinearMap.ker _) (LinearMap.range_le_ker_iff.2 (LinearMap.ext z)) bot_le] at e
  have f := e.trans_ne (ENNReal.sum_ne_top.2 fun _ _ => fin _)
  simp only [ENNReal.add_ne_top] at f
  apply_fun ENNReal.toReal at e
  rw [ENNReal.toReal_add f.1 (ENNReal.add_ne_top.2 f.2), ENNReal.toReal_add f.2.1 f.2.2, sum_const, ENNReal.toReal_nsmul, nsmul_eq_mul] at e
  suffices gap 𝔸 M a = (Rk (kos 𝔸 M _ (a + 𝔸.h + 𝔸.h)).ker (kos 𝔸 M a (a + 𝔸.h)).range).toReal by
    rw [this, defect, gauge_eq, ENNReal.ofReal_toReal f.2.1]; exact ⟨rfl, ENNReal.toReal_nonneg⟩
  simp only [gap, blockRank, ← kos_eq]; erw [← e]; ring

theorem rounding_res {A' : Type} [Ring A'] {F' : Tests.Filtration S d A'} [F'.IsWhole] {φ : A' →+* A} {m} {k} (p : (⟨.id _, φ, m⟩ : F'.Map F H H).IsProper) (am : IsAmple (F'.rich H) k)
    (L : Rounding (F.axes H) {a | Dom (F.rich H) k a} M) : Nonempty (Rounding (F'.axes H) {a | Dom (F'.rich H) k a} ((⟨.id _, φ, m⟩ : F'.Map F H H).res M)) := by
  let f := p.axes
  have affine : f.Affine := fun j => (F.rich H).irrelevant 1 one_pos _ (by rw [one_smul]; exact f.mem _ _ ((F'.axes H).mem j))
  have e j : ((f.restrictComplex₂ _).obj L.K).homology j ≅ (f.res _).obj (L.K.homology j) := (L.K.sc j).mapHomologyIso (f.res _)
  have sat a m := (affine.saturated_iff (a := a)).2 (L.saturated a m)
  exact ⟨(f.restrictComplex₂ _).obj L.K, isFin_of_range am fun a m => lt_of_eq_of_lt (congrArg _ (funext fun j => (homologyLength_of_saturated (sat a m) j).trans
      ((objectLength_congr ((GrMod.eval _ _ a).mapIso (e j))).trans (homologyLength_of_saturated (L.saturated a m) j).symm))) (Large.esum_cohomologyLength_lt_top L.fin a), sat,
    fun a m j n => (L.acyclic a m j n).of_iso ((GrMod.eval _ _ a).mapIso (e j)), (e 0).hom ≫ (f.res _).map L.π,
    fun a m => IsIso.comp_isIso' ((GrMod.eval _ _ a).mapIso (e 0)).isIso_hom (L.iso a m)⟩

end

variable {P : Type} [Grand.Limit.Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {k a : Deg H}

theorem value_central {x : Y.all.Alg H} (c : ∀ y, Commute x y) : Y.all.value x ∈ Subring.center Y.Ring := Subring.mem_center_iff.2 fun y =>
  (Thick.commute_tower Y.tower (GaussianFoundations.Laurent.Nominal.lies y) (.of_fixed fun γ => by
    obtain ⟨θ, a, θ', -, i, e⟩ := Y.hasSwaps γ (Y.all.value x)
    have := (c (Y.all.of 0 θ)).map Y.all.value
    rw [value_of (g := 0) a] at this
    rw [← e, ← this.eq, mul_assoc, i, mul_one])).eq

open Summit.Model.Over (Flat)

theorem _root_.FormsAsCovers.Summit.Model.Over.Flat.rounding {M : _ → Y.Mod H} (L : Flat M) (am : IsAmple (Y.all.rich H) k)
    (h : ∀ (𝔸 : Axes (Y.all.deg H) d) (_ : Same (Y.all.axes H) 𝔸) a, (∀ p : ℤ, |p| ≤ d + 5 → Dom (Y.all.rich H) ((26 : ℝ) • k) (p • 𝔸.h + a)) →
      Tendsto (fun q => gap 𝔸 (M q) a) tripleUltrafilter (𝓝 0)) : Nonempty (Rounding (Y.flat.all.axes H) {a | Dom (Y.flat.all.rich H) k a} L.mod) := by
  have fin a : elen (L.wide.obj a) ≠ ⊤ := QuaternionForms.Rk_ne_top Module.Finite.fg_top _
  refine rounding_res (Y.isProper_flat H) am (IsExact.rounding (A := Y.wide.rich H) (M := L.wide) (fun g wide => ?_) am fun a _ => fin a).some
  have ample : IsAmple (Y.all.rich H) g := wide
  obtain ⟨𝔸, s, rfl⟩ : ∃ 𝔸, Same (Y.all.axes H) 𝔸 ∧ 𝔸.h = g := ⟨ample.axes, inferInstance, rfl⟩
  have p := Y.isProper_constantSectionMap H
  refine ⟨wide.axesOf (fun i => (Y.constantSectionMap H).alg (𝔸.x i)) (fun i => (Y.constantSectionMap H).alg_mem _ _ (𝔸.mem i))
    (fun i => of_value (𝔸.mem i) ▸ p.commute (x := ⟨_, value_central (𝔸.central i)⟩) (value_mem (𝔸.mem i))), rfl, fun j => ?_, fun a u v => ?_⟩
  · refine Model.pow_mem_trans p.commute_x ((Y.wide.axes H).central j) (p.axes.noZero j) fun i => (s.1 i).imp fun n m => ?_
    simpa only [map_pow, Ideal.map_span, ← Set.range_comp] using! Ideal.mem_map_of_mem (Y.constantSectionMap H).alg m
  have : IsExactAt 𝔸 L.old a := isExactAt_of_defect (A := Y.all.rich H) u v fun a w => by
    rw [(gap_eq 𝔸 (M := L.old) fin a).1, show gap 𝔸 L.old a = 0 from tendsto_nhds_unique ((((L.tendsto_dim _).const_mul _).sub (L.tendsto_blockRank ..)).sub
      (L.tendsto_blockRank ..)) (h 𝔸 s a fun p l => (w p l).congr (by module) rfl), ENNReal.ofReal_zero]
  refine (congrArg (fun f => Function.Exact f f) (funext₂ fun v U => ?_)).mp this
  rw [Model.koszul_apply]; erw [Model.koszul_apply]
  exact sum_congr rfl fun i m => congr(Koszul.sign i U • $(L.wide.restrict_act (Y.constantSectionMap H).deg _ (Y.constantSectionMap H).alg_mem
    (show 𝔸.x i ∈ Y.all.deg H (a + #U • 𝔸.h - (a + #(U.erase i) • 𝔸.h)) by convert 𝔸.mem i using 2; rw [← card_erase_add_one m]; module)) (v (U.erase i)))

theorem _root_.FormsAsCovers.Summit.Model.Over.Flat.isExactAt {M : Y.Mod H} (L : Flat fun _ => M) (am : IsAmple (Y.all.rich H) k) (e : IsExact (Y.all.rich H) ((676 : ℝ) • k) M)
    {𝔸} [Same (Y.flat.all.axes H) 𝔸] (u : Dom (Y.flat.all.rich H) k a) (v : Dom (Y.flat.all.rich H) k (a + (d + 1) • 𝔸.h)) : IsExactAt 𝔸 L.mod a := by
  rw [show (676 : ℝ) • k = (2 : ℝ) • (26 : ℝ) • (13 : ℝ) • k by module] at e
  have big := am.smul (x := 13) (by simp)
  refine (L.rounding big fun 𝔸 _ a w => ?_).some.isExactAt u v
  obtain ⟨p, q⟩ := gap_eq 𝔸 (L.finite default) a
  rw [(ENNReal.ofReal_eq_zero.1 (p ▸ e.defect (big.smul (by simp)) (L.finite default) w)).antisymm q]; exact tendsto_const_nhds

end FormsAsCovers.Summit.Transport.Frame
