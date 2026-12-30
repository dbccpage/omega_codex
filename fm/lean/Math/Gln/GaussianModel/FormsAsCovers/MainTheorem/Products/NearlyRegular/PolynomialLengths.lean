import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.SpanAndCone
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.ComplexValues

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory Limits GaussianFoundations.Laurent QuaternionForms RamanujanBound RamanujanBound.Axes Finset Transport GenericFibreTheory.Rational Filter
open Transport.Frame (rowModuleFunctor rowsOf irreg points pointsIso liftToModuleHom toPoints)
open Robustness.Ranks (cohMap IsWindow)
open Language.Thick (coh)

theorem exists_extend (k N : ℕ) : ∃ C ≥ (0 : ℝ), ∀ (f : ℤ → ℝ) δ, (∀ n : ℤ, |n| ≤ N → |(fwdDiff 1)^[k] f n| ≤ δ) → (∀ n < k, |f (n : ℕ)| ≤ δ) → ∀ n : ℤ, |n| ≤ N → |f n| ≤ C * δ := by
  induction k with
  | zero => exact ⟨1, zero_le_one, by simp⟩
  | succ k ih =>
    obtain ⟨C, C0, ih⟩ := ih
    refine ⟨1 + N * (C * 2), by positivity, fun f δ d first n l => ?_⟩
    have δ0 := (abs_nonneg _).trans (first 0 k.succ_pos)
    replace ih := ih (fwdDiff 1 f) (2 * δ) (fun n l => (d n l).trans (by linarith))
      fun n l => (abs_sub ..).trans ((add_le_add (first (n + 1) (by omega)) (first n (by omega))).trans (two_mul δ).ge)
    suffices |f n| ≤ δ + n.natAbs * (C * (2 * δ)) by grw [this, show n.natAbs ≤ N by grind]; linarith
    simp only [fwdDiff, abs_le (b := (N : ℤ))] at ih l
    induction n using Int.induction_on with
    | zero => simpa using first 0 k.succ_pos
    | succ n h => rw [show (n + 1 : ℤ).natAbs = n + 1 by omega]; rw [Int.natAbs_natCast] at h; push_cast; linarith [h (by omega), ih n (by omega), abs_sub_abs_le_abs_sub (f (n + 1)) (f n)]
    | pred n h =>
      have := ih _ l
      rw [sub_add_cancel, abs_sub_comm] at this
      rw [show (-n - 1 : ℤ).natAbs = (-n : ℤ).natAbs + 1 by omega]; push_cast; linarith [h (by omega), abs_sub_abs_le_abs_sub (f (-n - 1)) (f (-n))]

section

variable {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] {r k : ℕ} {𝔸 : Axes 𝒜 r}
  {M N : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} {a e : G} {σ : Stability (𝔸.Mod Kᵐᵒᵖ)} {F : 𝔸.Mod Kᵐᵒᵖ}

theorem diff_le [HasLengths M] {z : Fin k → Subring.center B} (deg : ∀ i, (z i).1 ∈ 𝒜 e) (Z : GradedSubmodules M) (a) : |(fwdDiff e)^[k] (fun a => dm (Z.1 a)) a| ≤ submoduleKoszulLength z e Z a := by
  let U (p : ℕ) : Submodule Kᵐᵒᵖ (∀ T : Finset (Fin k), M.obj (a + #T • e)) := .pi .univ fun T => if Even (#T + p) then Z.1 _ else ⊥
  have mem {p v} : v ∈ U p ↔ ∀ T : Finset (Fin k), v T ∈ Z.1 _ ∧ (¬Even (#T + p) → v T = 0) := forall_congr' fun T => by by_cases h : Even (#T + p) <;> simp +contextual [h]
  have le (p q) (o : Odd (p + q)) : dm (U p) - dm (U q) ≤ submoduleKoszulLength z e Z a := by
    have sup : chains e Z 0 a = U p ⊔ U q := by
      rw [chains_zero, ← Submodule.iSup_map_single]; simp only [U, ← Submodule.iSup_map_single, ← iSup_sup_eq, ← Submodule.map_sup]
      exact iSup_congr fun T => by split_ifs; exacts [by simp, by simp, by simp, by grind]
    have inf : U p ⊓ U q = ⊥ := eq_bot_iff.2 fun v m => funext fun T => by have := mem.1 m.1 T; have := mem.1 m.2 T; change v T = 0; grind
    have into : (U p).map (Whole.diff M z e a) ≤ U q ⊓ (Whole.diff M z e a).ker := by
      rintro _ ⟨v, m, rfl⟩
      refine ⟨mem.2 fun T => ⟨(mem_chains.1 (diff_mem (sup.ge (Submodule.mem_sup_left m))) T).1, fun h => (Whole.diff_apply ..).trans (sum_eq_zero fun i n => ?_)⟩, diff_diff deg v⟩
      rw [(mem.1 m _).2 (by have := card_erase_add_one n; grind)]; simp
    have := ex_eq (U p) (U q)
    rw [inf, ex_eq', show dm ⊥ = 0 from Rk.real_self _] at this
    rw [submoduleKoszulLength, homol, sup, Submodule.map_sup]
    linarith [dim_submodule_mono into, dim_map_eq_sub_dim_inf_ker (Whole.diff M z e a) (U q), (ex_eq' ((U p).map (Whole.diff M z e a)) ((U q).map (Whole.diff M z e a))).ge.trans (ex_mono le_rfl bot_le)]
  refine (congrArg _ ?_).trans_le (abs_sub_le_iff.2 ⟨le k (k + 1) (by grind), le (k + 1) k (by grind)⟩)
  rw [dm, dm, ← Submodule.pi_univ_bot, ex_pi, ex_pi, ← sum_sub_distrib, ← powerset_univ,
    sum_congr rfl (g := fun T => (-1) ^ (k - #T) * dm (Z.1 (a + #T • e))) fun T _ => ?_, sum_powerset_apply_card fun n => (-1) ^ (k - n) * dm (Z.1 (a + n • e)), fwdDiff_iter_eq_sum_shift]
  · simp [mul_assoc, mul_left_comm]
  have := card_finset_fin_le T
  split_ifs
  exacts [by grind, by simp [ex, (show Even (k - #T) by grind).neg_one_pow], by simp [ex, (show Odd (k - #T) by grind).neg_one_pow], by grind]

def toRowsOf (fin : isFin _ ((𝔸.of Kᵐᵒᵖ).obj M)) : M ⟶ rowsOf (𝔸 := 𝔸) ⟨_, fin⟩ := liftToModuleHom (N := coh 0 (⟨_, fin⟩ : 𝔸.Mod Kᵐᵒᵖ))
  ((GrMod.mapCoefficientsFunctor 𝒜 (toQuot _)).map ((HomologicalComplex.homologyFunctorSingleIso _ (.up ℤ) 0).inv.app M) ≫ (Rate.Roof.toRows 𝔸 _ 0).app _)

theorem toRowsOf_comm (f : M ⟶ N) (m n) : f ≫ toRowsOf (𝔸 := 𝔸) n = toRowsOf m ≫ (rows K 𝔸).map (ObjectProperty.homMk ((𝔸.of _).map f)) := by
  have := (GrMod.mapCoefficientsFunctor 𝒜 (points Kᵐᵒᵖ)).congr_map ((Functor.whiskerRight (HomologicalComplex.homologyFunctorSingleIso _ (.up ℤ) 0).inv (GrMod.mapCoefficientsFunctor 𝒜 (toQuot _)) ≫
    Functor.whiskerLeft (HomologicalComplex.single _ (.up ℤ) 0) (Rate.Roof.toRows 𝔸 Kᵐᵒᵖ 0)).naturality f)
  rw [Functor.map_comp, Functor.map_comp] at this
  exact GrMod.hom_ext fun a => ((toPoints _).naturality_assoc (f.app a) _).trans (((toPoints _).app _ ≫= GrMod.congr_app this a).trans (Category.assoc ..).symm)

theorem lens_of_iso {U V : ModuleCat.{0} Kᵐᵒᵖ} [Finite' K U] [Finite' K V] (f : U ⟶ V) (_ : IsIso ((toQuot _).map f)) : dm f.hom.ker = 0 ∧ ex ⊤ f.hom.range = 0 := by
  have k := (Serre.isZero_q (BigLength.null _)).1 ((isZero_kernel_of_mono _).of_iso ((toQuot _).mapIso (ModuleCat.kernelIsoKer f).symm ≪≫ PreservesKernel.iso (toQuot _) f))
  have c := (Serre.isZero_q (BigLength.null _)).1 ((isZero_cokernel_of_epi _).of_iso
    ((toQuot _).mapIso (ModuleCat.cokernelIsoRangeQuotient f).symm ≪≫ PreservesCokernel.iso (toQuot _) f))
  exact ⟨congrArg ENNReal.toReal ((Rk.top_bot_subtype _).symm.trans k), congrArg ENNReal.toReal ((Rk.top_bot_quotient _).symm.trans c)⟩

theorem lens_toRowsOf [HasLengths M] (fin) (g : 𝔸.Good M a) : kerLen (toRowsOf (𝔸 := 𝔸) (M := M) fin) a = 0 ∧ cokerLen (toRowsOf fin) a = 0 := by
  have key {N : GrMod 𝒜 (Spaces Kᵐᵒᵖ)} (u : M.map (toQuot _) ⟶ N.map (isFinite _).ι) (_ : IsIso (u.app a)) : IsIso ((toQuot _).map ((liftToModuleHom u).app a)) :=
    ((toQuot _).map_comp ((toPoints _).app _) ((points _).map (u.app a))).symm ▸ IsIso.comp_isIso' inferInstance ((points _ ⋙ toQuot _).map_isIso (u.app a))
  exact lens_of_iso _ (key _ (IsIso.comp_isIso' ((GrMod.eval 𝒜 _ a ⋙ toQuot _).mapIso ((HomologicalComplex.homologyFunctorSingleIso _ (.up ℤ) 0).app M)).isIso_inv
    (Rate.Roof.isIso_toRows g 0)))

structure Spanned.Near {Z : GradedSubmodules (rowsOf F)} (z : Spanned σ a Z) (c : G) (δ : ℝ) : Prop where
  escape : z.escape c = 0
  fill : ex (((rows K 𝔸).map z.T.q).app c).hom.ker (Z.1 c) ≤ δ
  sub : irreg z.T.A c ≤ δ
  quot : irreg z.T.Z c ≤ δ
  chi : |z.T.A.obj.chi c - dm (Z.1 c)| ≤ δ

end

theorem exists_near (r n : ℕ) [NeZero r] : ∃ a > r, ∀ (b N : ℕ) (C : ℝ), 1 ≤ C → ∃ q : ℕ, ∃ D ≥ 0, ∀ {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B]
    [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] [Algebra ℚ Kᵐᵒᵖ] {𝔹 : Axes 𝒜 r} {A : Language.Rich 𝔹} (𝔸) [Same 𝔹 𝔸]
    {σ : Stability (𝔹.Mod Kᵐᵒᵖ)} {F} {Z : GradedSubmodules (rowsOf F)} (z : Spanned σ (a • 𝔸.h) Z) {δ}, IsWindow A 𝔸.h a b N C σ → (∀ c ∈ A.nef, irreg F c = 0) →
    (∀ j ≤ q, submoduleKoszulLength 𝔸.cen 𝔸.h Z (j • 𝔸.h) ≤ δ) → σ.mass (σ.lo (-(1 / 2)) z.T.Z) ≤ D * δ ∧ z.escape (b • 𝔸.h) ≤ D * δ ∧
      ∀ c ∈ A.nef, n • 𝔸.h - c ∈ A.nef → (∀ j ≤ q, submoduleKoszulLength 𝔸.cen 𝔸.h Z (c + j • 𝔸.h) ≤ δ) → z.Near c (D * δ) := by
  obtain ⟨a, big, le, main⟩ := ((eventually_gt_atTop r).and ((eventually_ge_atTop n).and (Robustness.Ranks.exists_spanned r n))).exists
  refine ⟨a, big, fun b N C one => ?_⟩
  obtain ⟨q, D, D0, main⟩ := main N C one
  refine ⟨q + b, 2 * D + (r + 2) ^ b, by positivity, ?_⟩
  intro G B S K _ _ _ _ _ _ 𝒜 _ _ _ 𝔹 A 𝔸 _ σ F Z z δ w reg near
  have δ0 := (submoduleKoszulLength_nonneg (z := 𝔸.cen) 𝔸.mem Z _).trans (near 0 (by omega))
  have : 0 ≤ D * δ ∧ 0 ≤ (r + 2) ^ b * δ := ⟨by positivity, by positivity⟩
  have _ := z.s.mono
  have ray {k} (l : k ≤ q + b) (j) (m : j ∈ Icc 1 k) := (z.s.koszulLength_span_le 𝔸 _).trans (near j ((mem_Icc.1 m).2.trans l))
  obtain ⟨lo, main⟩ := main ⟨A, ⟨Kᵐᵒᵖ⟩⟩ 𝔸 w z.s.φ (fun j _ => reg _ (nsmul_mem w.ample.nef j)) z.T z.spans δ (ray (by omega))
  refine ⟨lo.trans (by linarith), ?_, fun c nef l k => ?_⟩
  · exact (z.s.rank ..).trans_le ((Robustness.Ranks.rank_up (z.s.φ ≫ cohMap z.T.q) big (ray (k := b) (by omega)) (((z.s.rank ..).symm.trans z.escape_self).trans_le δ0)
      w.order.2.1 le_rfl).trans (by linarith))
  obtain ⟨u, v⟩ : irreg z.T.A c ≤ D * δ ∧ RamanujanBound.len ((coh 0 z.T.A).obj c) ≤ RamanujanBound.len (z.s.N.obj c) + D * δ := main c nef l fun j _ => (z.s.koszulLength_span_le 𝔸 _).trans (k j (by omega))
  have e := w.zero_earlier (z.s.φ ≫ cohMap z.T.q) z.T.above.mono (Robustness.Ranks.nef_sub w.ample.nef w.order.2.1) z.T.kill
    (Robustness.Ranks.nef_trans (Robustness.Ranks.nef_sub w.ample.nef le) l)
  rw [sub_sub_cancel] at e
  replace e := (z.s.rank z.T.q c).trans ((congrArg RamanujanBound.rank e).trans RamanujanBound.rank_zero)
  obtain ⟨-, -, mid, -⟩ := rows_tri z.T.tri c
  have sum : ex (((rows K 𝔹).map z.T.q).app c).hom.ker (Z.1 c) + kerLen ((rows K 𝔹).map z.T.i) c ≤ D * δ := by
    rw [ex_eq, inf_comm] at e
    linarith [ex_eq (((rows K 𝔹).map z.T.q).app c).hom.ker (Z.1 c), ex_triangle (((rows K 𝔹).map z.T.q).app c).hom.ker (((rows K 𝔹).map z.T.i).app c).hom.range ⊥,
      dim_range_eq_sub_dim_ker (((rows K 𝔹).map z.T.i).app c).hom, length_top_rowModule (coh 0 z.T.A) c, z.s.len c]
  have := ex_nonneg (((rows K 𝔹).map z.T.q).app c).hom.ker (Z.1 c); have := ex_nonneg (((rows K 𝔹).map z.T.i).app c).hom.ker ⊥
  refine ⟨e, by linarith, by linarith, by linarith [(irreg_cone z.T.tri c).1, reg c nef], abs_le.2 ⟨?_, ?_⟩⟩ <;>
    linarith [abs_le.1 (Transport.Frame.abs_chi_le z.T.A c), z.s.len c, ex_triangle (Z.1 c) (((rows K 𝔹).map z.T.q).app c).hom.ker ⊥,
      ex_triangle (((rows K 𝔹).map z.T.q).app c).hom.ker (((rows K 𝔹).map z.T.i).app c).hom.range ⊥, dim_range_eq_sub_dim_ker (((rows K 𝔹).map z.T.i).app c).hom, length_top_rowModule (coh 0 z.T.A) c]

end FormsAsCovers.Summit.Products.Rough
