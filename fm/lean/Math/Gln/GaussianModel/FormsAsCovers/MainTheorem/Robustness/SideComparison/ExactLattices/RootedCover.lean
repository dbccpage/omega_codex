import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ExactLattices.TorsionFreeSheaf

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost)
open scoped ENNReal
open Diagonal (flatGroundFieldEmbedding)
open Summit.Products.Rough (HasLengths hom_act)
open Summit.Transport.Frame (rowModuleFunctor)
variable {P V : Type} [Divisors P] {d n : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {h z : Deg H} [AddCommGroup V] {J : Site ↪ Site} {γ : 𝔖} {B : ℝ}

section
variable {K : Type} [OpField K] [Module Kᵐᵒᵖ V]

theorem subquotient_act_eq_zero {y : X.self.Fn →+* Module.End Kᵐᵒᵖ V} {A C : Sub (X.self.all.deg H) (y.comp (X.self.fn.comp X.self.all.value))} (fin : A.IsFinite)
    (pos : 0 ≤ z.1) (le : ∀ a, A.row a ≤ C.row (a + z)) (a b) : (A.sp C).act a b (X.self.all.of z 1) = 0 := by
  have : HasLengths (A.mod C) := fun a => ⟨fin.hasRows C a⟩
  rw [fin.sp_eq]
  refine Values.kills_spaces (M := A.mod C) ?_
  obtain rfl | ne := eq_or_ne (a + z) b; swap; · exact GrMod.act_of_ne _ (of_mem z 1) (by rwa [add_comm])
  refine ModuleCat.hom_ext (LinearMap.ext (Quotient.ind fun v => (hom_act (A.toMod C) _ v).symm.trans ((Submodule.Quotient.mk_eq_zero _).2 ?_)))
  refine Set.mem_of_eq_of_mem (s := C.row _) ((A.val_act (b := a + z) (x := X.self.all.of z 1) ((add_sub_cancel_left a z).symm ▸ of_mem z 1) v).trans ?_) (le a v.2)
  rw [RingHom.comp_apply, RingHom.comp_apply, value_of (X.self.all.one pos), map_one, map_one]; rfl

theorem exists_onto {φ : X.self.all.Alg H →+* Module.End Kᵐᵒᵖ V} {A : Sub (X.self.all.deg H) φ} (C) (fin : A.IsFinite) :
    ∃ p : A.itself ⟶ (rowModuleFunctor _ _).obj (A.sp C), ∀ a, Rk ⊤ (p.app a).hom.range = 0 := by
  have : HasLengths (A.mod C) := fun a => ⟨fin.hasRows C a⟩
  obtain ⟨u, k⟩ := Values.exists_unit (A.mod C)
  rw [fin.sp_eq]
  exact ⟨A.toMod C ≫ u, fun a => Values.dense_comp (Rk.eq_zero fun v _ => Sub.cls_surjective a v) (k a)⟩
end

section
variable {K : Type} [OpField K] {M M' : GrMod (X.self.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (j : ∀ a, M'.obj a ≃+ M.obj a) (smul : ∀ a (c : K) v, j a (op c • v) = op (γ • c) • j a v)
  (act : ∀ ⦃a b x⦄, x ∈ X.self.all.deg H (b - a) → ∀ v, j b (M'.act a b x v) = M.act a b x (j a v))
include smul act

theorem exists_hom_renumber_rank_eq {N} (u : M ⟶ N) : ∃ f : M' ⟶ (Values.renumber X γ).obj N,
    ∀ a, Rk (f.app a).hom.ker ⊥ = Rk (u.app a).hom.ker ⊥ ∧ Rk ⊤ (f.app a).hom.range = Rk ⊤ (u.app a).hom.range := by
  let v a : M'.obj a →ₗ[Kᵐᵒᵖ] ((Values.renumber X γ).obj N).obj a := ⟨(u.app a).hom.toAddHom.comp (j a).toAddHom, fun c x =>
    (congrArg (u.app a) (smul a c.unop x)).trans (((u.app a).hom.map_smul ..).trans (congrArg (fun δ : 𝔖 => op (δ • c.unop) • u.app a (j a x)) (inv_inv γ).symm))⟩
  refine ⟨GrMod.homMk (fun a => ConcreteCategory.ofHom (C := ModuleCat Kᵐᵒᵖ) (X := M'.obj a) (Y := ((Values.renumber X γ).obj N).obj a) (v a)) fun a b x m => ?_,
    fun a => ⟨(Free.Rk_transport (MulSemiringAction.toRingEquiv 𝔖 K γ) (j a) (smul a) (X := (v a).ker) (Y := ⊥) (X' := (u.app a).hom.ker) (Y' := ⊥) (fun _ => .rfl)
      fun _ => (j a).map_eq_zero_iff).symm, (Values.renumber X γ).rk_eq (U := ⊤) (W := (u.app a).hom.range) (fun _ => .rfl) fun y => ((j a).surjective.exists (p := (u.app a · = y))).symm⟩⟩
  obtain ⟨s, k, rfl⟩ := exists_of m
  rw [(Values.renumber X γ).act_obj k]
  exact ModuleCat.hom_ext (LinearMap.ext fun y => (congrArg (u.app b) (act m y)).trans (hom_act u ..))

theorem exists_renumbered [HasLengths M'] {T} (u : M ⟶ (rowModuleFunctor _ _).obj T) (null : ∀ a, Rk (u.app a).hom.ker ⊥ = 0 ∧ Rk ⊤ (u.app a).hom.range = 0) :
    ∃ f : Values.spaces M' ⟶ (Values.renumber X γ).moved.obj T, ∀ a, isoError (f.app a) ≤ 0 :=
  let ⟨f, k⟩ := exists_hom_renumber_rank_eq j smul act u; ⟨Values.onSpaces f, fun a => Values.isoError_null f ((k a).1.trans (null a).1) ((k a).2.trans (null a).2)⟩
end

theorem Part.exists_renumbered [Module Y.Cᵐᵒᵖ V] {ρ : Y.Fn →+* Module.End Y.Cᵐᵒᵖ V} (N Z : Part H ρ) (J γ) :
    ∃ f : (N.read J γ).sp (Z.read J γ) ⟶ (Values.renumber X γ).moved.obj ((N.ground J).sp (Z.ground J)), ∀ a, isoError (f.app a) ≤ 0 := by
  have fin : (N.ground J).IsFinite := fun _ => N.ne_top _ ⊥
  have : HasLengths ((N.ground J).mod (Z.ground J)) := fun a => ⟨fin.hasRows _ a⟩
  have : HasLengths ((N.read J γ).mod (Z.read J γ)) := fun a => ⟨N.isFinite.hasRows _ a⟩
  obtain ⟨u, null⟩ := Values.exists_null ((N.ground J).mod (Z.ground J))
  rw [fin.sp_eq, N.isFinite.sp_eq]
  refine Covers.exists_renumbered (M := (N.ground J).mod (Z.ground J)) (M' := (N.read J γ).mod (Z.read J γ)) (fun _ => .refl _) (fun _ _ => Quotient.ind fun _ => rfl)
    (fun a b x m => Quotient.ind fun y => ?_) u null
  have same : ((N.read J γ).itself.act a b x y : (N.ground J).row b) = (N.ground J).itself.act a b x y :=
    Subtype.ext (((N.read J γ).val_act m y).trans ((LinearMap.congr_fun (reading_fn_eq_siteEnd J γ _) _).trans ((N.ground J).val_act m y).symm))
  exact (hom_act ((N.read J γ).toMod (Z.read J γ)) x y).symm.trans ((congrArg (Sub.cls (A := N.ground J) (C := Z.ground J) b) same).trans (hom_act ((N.ground J).toMod (Z.ground J)) x y))

theorem rooted_of {𝕋 : Summit.Near.EvenSiteBaseChange X.self} [Module 𝕋.base.Cᵐᵒᵖ V] {φ : X.self.all.Alg H →+* Module.End 𝕋.base.Cᵐᵒᵖ V} {A₀ A : Sub (X.self.all.deg H) φ} (C) {v : Deg H}
    {Γ : Values.Bed H 𝕋} {ι} (fin : A.IsFinite) (eq : ∀ a, A₀.row a = A.row (a + -(2 • v))) (all : Γ.G = ⊤) (free : Γ.IsFree) (of : Γ.R.IsRowMatrixModel A₀.itself ι)
    (dim : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, Γ.R.dim (x • v) ≤ B)
    (gens : ∀ a : Deg H, Cvx (a - 2 • v) → Rk (A₀.row a) (⨆ s ∈ X.self.all.sec a, (A₀.row 0).map (φ (X.self.all.of (a - 0) s))) = 0) :
    Values.Rooted (𝕋 := 𝕋) v B ((rowModuleFunctor _ _).obj (A.sp C)) := by
  obtain ⟨p, onto⟩ := exists_onto C fin
  let f : A₀.itself ⟶ A.itself.twist (-(2 • v)) := GrMod.homMk (fun a => ModuleCat.ofHom (Submodule.inclusion (eq a).le)) fun a b x m =>
    ModuleCat.hom_ext (LinearMap.ext fun ξ => Subtype.ext ((A₀.val_act m ξ).trans
      (A.val_act (a := a + -(2 • v)) (b := b + -(2 • v)) (by rwa [add_sub_add_right_eq_sub]) (Submodule.inclusion (eq a).le ξ)).symm))
  refine Values.Rooted.map p onto ⟨Γ, _, ι, f, by rw [all]; trivial, free, of, dim, fun a far => ?_⟩
  rw [← Rk.map_eq (A.row _).injective_subtype, Submodule.map_subtype_top]
  refine bot_unique ((Rk.mono (eq a).ge (iSup₂_le fun s _ => ?_)).trans (gens a far).le)
  rintro _ ⟨ξ, i, rfl⟩
  exact ⟨_, ⟨_, Submodule.mem_iSup_of_mem (X.self.all.of (a - 0) s) (Submodule.mem_iSup_of_mem (of_mem ..) ⟨⟨ξ, i⟩, trivial, rfl⟩), rfl⟩, A₀.val_act (of_mem ..) _⟩

theorem vol_nonneg [NeZero d] (x : Cvx h) : 0 ≤ X.vol h := by
  have := vol_le X (a := (0 : ℝ) • h) (b := h) (x.smul le_rfl) x.congr
  rwa [Submodule.coe_smul, X.vol_smul x le_rfl, zero_pow (NeZero.ne d), zero_mul] at this

theorem isPlain_twist {M : Y.Mod H} (h : IsPlain M) (b) : IsPlain (M.twist b) := ⟨fun _ => h.space _, fun a => by simpa only [Over.IsOver, mul_twist] using! h.isOver (a + b)⟩

theorem Part.injective_mul [Module Y.Cᵐᵒᵖ V] {ρ : Y.Fn →+* Module.End Y.Cᵐᵒᵖ V} (N : Part H ρ) ⦃a b : Deg H⦄ ⦃s⦄ (m : s ∈ Y.all.sec ↑(b - a)) (unit : IsUnit s) :
    Function.Injective (mul N.mod a b s).hom := fun ξ ξ' e =>
  Subtype.ext (((Module.End.isUnit_iff _).1 ((unit.map Y.fn).map ρ)).1 ((N.val_mul m ξ).symm.trans ((congrArg Subtype.val e).trans (N.val_mul m ξ'))))

theorem Part.range_le [Module Y.Cᵐᵒᵖ V] {ρ : Y.Fn →+* Module.End Y.Cᵐᵒᵖ V} {N Z : Part H ρ} {a b : Deg H} (pos : 0 ≤ z.1) (le : N.row (a - z + b) ≤ Z.row a) :
    (mul N.mod (a + (b - z)) (a + b) 1).hom.range ≤ (N.subs Z b).1 a := by
  rintro _ ⟨ξ, rfl⟩
  refine Set.mem_of_eq_of_mem (s := Z.row a) ((N.val_mul ?_ ξ).trans (by rw [map_one, map_one]; rfl)) (le ((congrArg N.row (by module)).le ξ.2))
  rw [add_sub_add_left_eq_sub, sub_sub_cancel]; exact Y.all.one pos

theorem Level.generates {c : Numbers} {δ : ℝ} {g : Degrees X H} {𝒵} {M : Bool → Y.Mod H} {R : ∀ a, Submodule Y.Cᵐᵒᵖ ((total M).obj a)} (S : Level g c δ 𝒵 R Y' n (26 * c.range d) c.ω)
    (w : Window g c.T) {a : Deg H} (cv : Cvx a) : letI A := S.upper.read J γ
    Rk (A.row a) (⨆ s ∈ X.self.all.sec a, (A.row 0).map (reading J γ S.ρ (X.self.fn (X.self.all.value (X.self.all.of (a - 0) s))))) = 0 := by
  have low := w.cvx (D := 0) .zero
  have gens : S.upper.row a = gen J S.ρ (S.upper.row 0) a := by
    rw [S.upper_eq low, S.upper_eq (w.cvx cv), S.free.gen_eq J (ample_of g.ample c.quarter low _) cv, ← add_sub_assoc, add_zero]
  refine bot_unique ((Rk.anti_right ((site γ).le_symm_apply.1 (iSup₂_le fun s m => (site γ).le_symm_apply.2 (le_iSup₂_of_le s m ?_)))).trans
    ((Rk_site γ _ _).trans (Rk.le_closure_iff.1 gens.le)).le)
  rw [value_of (g := a - 0) (by rwa [sub_zero]), reading_fn_eq_siteEnd]; exact fun _ => id

namespace Presented
variable {c : Numbers} {δ : ℝ} {g : Degrees X H} {𝒵 : Set (P → ℝ)} {M : Bool → Y.Mod H} {R : ∀ a, Submodule Y.Cᵐᵒᵖ ((total M).obj a)} (S : Presented g c δ 𝒵 R Y') (j : Bool)
  (w : Window g c.T) {κ : ℝ}
include w

theorem shape {C E} (k : S.Complex J j C E) (pos : 0 ≤ g.p.1) (long : n ≤ c.K) :
    Diagonal.SheafComparison.Shape g.p n (2 * c.η) ((S.upper.read J γ).sp ((S.lower j).read J γ)) E.obj.chi := by
  obtain ⟨⟨_, u, v, near⟩, f, same⟩ := And.intro k.span (S.upper.exists_renumbered (S.lower j) J γ)
  obtain ⟨K0, d0⟩ := And.intro c.K0 (d.cast_nonneg (α := ℝ))
  have η0 := c.η0.le
  have win {t} (m : t ∈ Finset.Icc 1 n) : (S.cover J j w).InNefDegreeRange 0 c.K (t • g.p) := Nat.cast_smul_eq_nsmul ℝ t g.p ▸
    ((S.cover J j w).mem_interval_p.smul t.cast_nonneg).mono (by simp) (by simpa using (Nat.cast_le.2 (Finset.mem_Icc.1 m).2).trans long)
  replace near {t} (m) := near _ (w.cvx (win (t := t) m).cvx.1) (win m).cvx.2
  obtain ⟨x, x0⟩ := exists_error (A := S.upper.ground J) (fun _ => S.upper.ne_top _ ⊥) (inf_le_left (b := S.lattice J)) (inf_le_left (a := (S.lower j).ground J) (b := S.kernel J j))
  obtain ⟨y, y0⟩ := exists_error (S.finite J) (inf_le_right (a := S.upper.ground J)) (inf_le_right (a := (S.lower j).ground J) (b := S.kernel J j))
  have thick : Diagonal.SheafComparison.Thick g.p E := .of_thin (U := Transport.injective X.self H) (fun _ z => ⟨_, 1, X.self.all.one (smul_nonneg z.le pos), isUnit_one, rfl⟩)
    (squeeze_zero' (.of_forall fun _ => Transport.thin_nonneg ..) (mem_of_superset (Ioc_mem_nhdsGT one_pos) k.thin) (tendsto_modulus c.lim d c.s))
  refine ((Values.shape_moved (m := Values.renumber X γ) (η := 2 * c.η) ⟨E, thick, rfl, ?_, fun t m => (k.regular ((In.of (win m).cvx.1 (win m).cvx.2).mono g.cp (by nlinarith))).trans_le
    (by positivity)⟩ (fun _ _ => rfl) pos).close (.hom f le_rfl fun _ _ => same _)).mono le_rfl (zero_add _).le
  refine (((Diagonal.SheafComparison.Close.hom x le_rfl fun t m => (x0 _ ?_ ?_).le).symm.trans (.hom y le_rfl fun t m => (y0 _ ?_ ?_).le)).trans
    (.trans (.symm (.hom u η0 fun _ m => le_of_add_le_of_nonneg_left (near m) (isoError_nonneg _))) (.hom v η0 fun _ m => le_of_add_le_of_nonneg_right (near m) (isoError_nonneg _)))).mono le_rfl (by linarith)
  all_goals simp only [Sub.row_inf, Part.ground, Level.rows_eq (win m), inf_idem]

theorem isQuotient [NeZero d] {α : Deg H} {Z : Part H S.ρ} (le : ∀ a, (S.lower j).row (a + α) ≤ Z.row a) (m : z.1 ∈ 𝒵 ∧ 0 ≤ z.1) (small : In 1 g.p z) (up : 0 ≤ h.1) (cv : Cvx h)
    (dom : In 2⁻¹ h α) (little : In 2⁻¹ h z) : Values.IsQuotient n h (α - g.h) z S.sheaf (S.frame.part.subs Z (α - g.h)) := by
  have low := w.low.add (g.cu.smul c.mem.1.le)
  have x {t : ℝ} (l : 1 ≤ t) : Cvx (t • h - z + α) := (In.mono (K' := t) (dom.add little.neg) cv (by linarith)).1.congr
  have pos := div_pos c.m0 (vol_pos g.big g.ample)
  exact ⟨⟨up, m.2⟩, ⟨((dom.mono (K' := 1) cv (by norm_num)).1.add low).congr (b := α - g.h + h), ((x le_rfl).add low).congr (b := α - g.h + h - z)⟩,
    ⟨_, pos, fun x => S.frame.part.dim_mod.trans ((congrArg _ (S.frame_len x)).trans (ENNReal.toReal_ofReal (mul_nonneg pos.le (vol_nonneg x))))⟩, S.frame.part.injective_mul,
    fun t i => Part.range_le m.2 ((S.frame_eq w (Nat.cast_smul_eq_nsmul ℝ t h ▸ x (Nat.one_le_cast.2 i.1))).trans_le
      ((S.upper_le j w m.1 m.2 small _).trans ((congrArg (S.lower j).row (by module)).trans_le (le _))))⟩

variable (vol : X.vol g.p ≤ κ * X.vol g.u)
include vol

theorem upper_len {D} {k : ℝ} (x : Cvx D) (y : Cvx (k • g.p - D)) (z : 0 ≤ k) : (Rk (S.upper.row D) ⊥).toReal ≤ c.m * κ * (2 * (k + 1) + 1) ^ d := by
  rw [S.upper_eq (w.cvx x), ← S.lattice_eq (.refl _) (w.cvx x)]; exact (S.grows _ w vol x y z).1

variable [NeZero d] (k : RenumbersToEven J γ)
include k

theorem hasBed : Values.HasFreeCover (𝕋 := flatGroundFieldEmbedding Y') n g.p (c.m * κ * (2 * (n + 1) + 1) ^ d) ((S.upper.read J γ).sp ((S.lower j).read J γ)) := by
  obtain ⟨⟨Γ, ι, -, free, of, dim, -⟩, p, onto⟩ := And.intro (S.isLaid.exists_free k S.closed g.big.nonneg) (exists_onto ((S.lower j).read J γ) S.upper.isFinite)
  exact ⟨Γ, _, ι, p, free, of, fun x m => (dim _).trans (S.upper_len w vol (g.cp.smul (zero_le_one.trans m.1)) (g.cp.smul (sub_nonneg.2 m.2)).congr n.cast_nonneg), onto⟩

theorem rooted {v : Deg H} (cv : Cvx v) (le : Cvx (g.p - v)) : Values.Rooted (𝕋 := flatGroundFieldEmbedding Y') v (c.m * κ * (2 * (1 + 1) + 1) ^ d)
    ((rowModuleFunctor _ _).obj (((S.upper.twist (2 • v)).read J γ).sp (((S.lower j).twist (2 • v)).read J γ))) := by
  obtain ⟨Γ, ι, all, free, of, dim, -⟩ := S.isLaid.exists_free k S.closed g.big.nonneg
  refine rooted_of (𝕋 := flatGroundFieldEmbedding Y') _ (S.upper.twist _).isFinite (fun a => congrArg (site γ <| S.upper.row ·) (neg_add_cancel_right a (2 • v)).symm) all free of (fun x m => (dim _).trans
    (S.upper_len w vol (cv.smul (by linarith [m.1])) (le.add (cv.smul (sub_nonneg.2 m.2))).congr zero_le_one)) fun a far => S.generates w (far.add (cv.add cv)).congr

omit vol w in
theorem oddBed {b} (r : ℕ) (size : ∀ x ∈ Set.Icc (1 : ℝ) n, (Rk (S.frame.part.row (x • h + b)) ⊥).toReal ≤ B) :
    Values.IsOddFreeCover (𝕋 := flatGroundFieldEmbedding Y') n J γ h (r * B) (Summit.Products.power (S.sheaf.M.twist b) (Fin r)) := by
  refine ((S.frame.part.into.comp (𝟙 (S.sheaf.M.twist b))).power (Fin r)).oddBed k
    (fun _ null v m => funext fun i => S.closed.comap (LinearMap.proj (φ := fun _ : Fin r => S.V) i) (bot_unique ((Rk.anti_right bot_le).trans null.le)) m) g.big.nonneg
    (Summit.Products.Lat.isPlain_power _ (isPlain_twist S.frame.plain b)) (fun _ => Subtype.val_injective.comp_left) fun x m => ?_
  change (Rk ((S.frame.part.row (x • h + b)).subtype.compLeft (Fin r)).range ⊥).toReal ≤ _
  rw [LinearMap.range_compLeft, Submodule.range_subtype, ← Submodule.pi_univ_bot, QuaternionForms.Gauge.pi, Fin.sum_const, ENNReal.toReal_nsmul, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (size x m) r.cast_nonneg

end Presented
end FormsAsCovers.Summit.Robustness.Covers
