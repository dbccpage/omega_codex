import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RegularPairs.ThickComplexApproximation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.LatticePairs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.ApproximateIsomorphismPullbackLeak

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.RegularPairs
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset Filter Topology GenericFibreTheory.Rational
open Diagonal.PartialClassEmbedding (IsNearlyRegularLattice Keeps Test one)
open Language.Thick (coh twistRestrictFunctor₂)
open FormsAsCovers.Rate.Fast (HasRows toSpaces len_toSpaces rank_toSpaces)
open Far.Line (IsNear)
open Robustness.Inner (shift)
open scoped ENNReal NNReal Diagonal.PartialClassEmbedding

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r b : ℕ} {𝔸 : Axes 𝒜 r}
  {R V : Type} [Ring R] [AddCommGroup V] [Module R V] {ρ : B →+* Module.End R V} {Γ : Sub 𝒜 ρ} {M : GrMod 𝒜 (ModuleCat.{0} R)} {η : ℝ≥0}

variable (Γ M) in
structure Onto where
  val (a : G) : Γ.row a →ₗ[R] M.obj a
  comm ⦃a b x⦄ (m : x ∈ 𝒜 (b - a)) (v : Γ.row a) : val b ⟨ρ x v, Γ.stable m v.2⟩ = M.act a b x (val a v)

def Onto.ker (φ : Onto Γ M) : Sub 𝒜 ρ := ⟨fun a => (φ.val a).ker.map (Submodule.subtype _), fun _ _ _ m _ ⟨v, k, e⟩ =>
  ⟨_, (φ.comm m v).trans ((congrArg _ k).trans (map_zero _)), e ▸ rfl⟩⟩

def Onto.shift (φ : Onto Γ M) (g) : Onto (shift Γ g) (M.twist g) := ⟨fun a => φ.val (a + g), fun _ _ _ m => φ.comm (by rwa [add_sub_add_right_eq_sub])⟩

variable [BigLength R]

theorem irregularity_eq_koszulHomologyLength (fin : Γ.IsFinite) {O : Sub 𝒜 ρ} (zero : O.row = ⊥) (n : ℤ) :
    Diagonal.PartialClassEmbedding.koszulIrregularity (ρ.comp 𝔸.toSpace.ring) (Γ.row ∘ 𝔸.toSpace.deg) (r + 1 + n) = .ofReal (Ranks.koszulHomologyLength₃ 𝔸 (Γ.sp O) (n • 𝔸.h)) := by
  have keeps := Keeps.toSpace (N := Γ.row) Γ.stable 𝔸
  have f := fin.hasRows O
  have e : keeps.mod.twist n ≅ (twistRestrictFunctor₂ 𝔸 R (n • 𝔸.h)).obj (Γ.mod O) := Hom.isoMk' (fun a => (.ofEq _ _ (congrArg Γ.row (add_smul a n 𝔸.h)) ≪≫ₗ
    (Submodule.quotEquivOfEqBot ((O.row _).comap (Γ.row (a • 𝔸.h + n • 𝔸.h)).subtype) (by simp [zero])).symm).toModuleIso) fun a b x m => by
      have k : 𝔸.toSpace.ring x ∈ 𝒜 (b • 𝔸.h + n • 𝔸.h - (a • 𝔸.h + n • 𝔸.h)) := by rw [add_sub_add_right_eq_sub, ← sub_smul]; exact 𝔸.toSpace.mem _ _ m
      refine ((show keeps.mod.act (a + n) (b + n) x = _ from GrMod.mk'_act (by rwa [add_sub_add_right_eq_sub])) =≫ _).trans
        (.trans ?_ (_ ≫= ((Γ.mod O).twist (n • 𝔸.h)).restrict_act _ _ 𝔸.toSpace.mem m).symm)
      exact ModuleCat.hom_ext (LinearMap.ext fun v => (Sub.act_cls (A := Γ) (C := O) k ⟨v.1, add_smul a n 𝔸.h ▸ v.2⟩).symm)
  let k : (Γ.mod O).map (toQuot R) ≅ (sp f).map (isFinite R).ι := .refl _
  have iso a : IsIso (k.hom.app a) := (GrMod.eval 𝒜 _ a).map_isIso k.hom
  rw [keeps.koszulIrregularity_eq_total, fin.sp_eq, ← Ranks.tot_onRay]
  refine tsum_congr fun j => .trans (Ranks.kl_twist.symm.trans (congrFun₂ (Infinity.True.Inverse.Down.kl_iso
    ((HomologicalComplex.singleMapHomologicalComplex (GrMod.twistF _ _ n) _ 0).app _ ≪≫ one.mapIso e)) _ j))
    (Ranks.kl_congr ((twistRestrictFunctor₂ 𝔸 R _).map (Frame.liftToModuleHom k.hom)) (fun _ => hasRows_rowModule _ _) fun b => ⟨?_, ?_⟩)
  · exact ((Frame.length_gradedPoints_obj (sp f) _).trans (by rw [len_toSpaces]; exact ENNReal.ofReal_toReal (f _))).ge
  · exact (Frame.length_cokernel_add_erank ((Frame.liftToModuleHom k.hom).app (b • 𝔸.h + n • 𝔸.h))).ge.trans (by rw [Frame.null_liftToModuleHom, zero_add]; rfl)

namespace Onto
variable (φ : Onto Γ M)

theorem gauge_ker (a) : 𝔤 (Γ.row a) (φ.ker.row a) = 𝔤 (φ.val a).range ⊥ := by
  rw [QuaternionForms.Gauge.range_left, ← (𝔤).map_eq (Submodule.injective_subtype _) ⊤, Submodule.map_subtype_top]; rfl

variable (fin : Γ.IsFinite) (f : HasRows M)
include fin

theorem exists_hom : ∃ u : Γ.sp φ.ker ⟶ sp f, ∀ a, isoError (u.app a) = (𝔤 ⊤ (φ.val a).range).toReal ∧ rank ((cokernel.π u).app a) = (𝔤 ⊤ (φ.val a).range).toReal := by
  obtain ⟨u, e⟩ : ∃ u : Γ.sp φ.ker ⟶ sp f, ∀ a, rank (u.app a) = (𝔤 (φ.val a).range ⊥).toReal := by
    rw [fin.sp_eq]
    refine ⟨spMap _ f (GrMod.homMk (fun a => ModuleCat.ofHom (Submodule.liftQ _ (φ.val a) (Submodule.comap_map_eq_of_injective (Submodule.injective_subtype _) _).le))
      fun a b x m => ?_), fun a => (rank_toSpaces ..).trans (congrArg _ ((Frame.erank_eq _).trans (congrArg (𝔤 · ⊥) (Submodule.range_liftQ ..))))⟩
    exact ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun v => (congrArg (Submodule.liftQ _ (φ.val b)
      (Submodule.comap_map_eq_of_injective (Submodule.injective_subtype _) _).le) (Sub.act_cls (C := φ.ker) m v)).trans (φ.comm m v)))
  refine ⟨u, fun a => ?_⟩
  have sum := ((𝔤).add_of_le (le_top (a := (φ.val a).range)) bot_le).trans (Gauged.eq (M.obj a)).symm
  have exact := len_of_exact ((ShortComplex.exact_cokernel u).map (GrMod.eval 𝒜 _ a))
  have total : len ((sp f).obj a) = _ := (len_toSpaces f a).trans (sum ▸ (ENNReal.add_ne_top.1 (sum.trans_ne (f a))).elim ENNReal.toReal_add)
  have first : len ((Γ.sp φ.ker).obj a) = _ := fin.len_sp_obj_eq_toReal.trans (congrArg _ (φ.gauge_ker a))
  change len ((sp f).obj a) = rank (u.app a) + rank ((cokernel.π u).app a) at exact
  constructor <;> linarith [e a, isoError_eq (u.app a)]

theorem coker_le (reg : ∀ n < b, Ranks.koszulHomologyLength₃ 𝔸 (sp f) (n • 𝔸.h - r • 𝔸.h) ≤ η) (first : 𝔤 ⊤ (φ.val 0).range ≤ η) : 𝔤 ⊤ (φ.val (b • 𝔸.h)).range ≤ ↑((r + 2) ^ b * η) := by
  obtain ⟨u, e⟩ := φ.exists_hom fin f
  induction b with
  | zero => rw [zero_smul]; simpa
  | succ b i =>
    have step := Ranks.rank_app_le_mul_add_koszulHomologyLength (𝔸 := 𝔸) (c := b • 𝔸.h - r • 𝔸.h) (cokernel.π u)
    rw [sub_add_cancel, show b • 𝔸.h - r • 𝔸.h + (r + 1) • 𝔸.h = (b + 1) • 𝔸.h by module, (e _).2, (e _).2] at step
    refine (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ((Gauged.eq _).symm.trans_ne (f _)) ((𝔤).anti_right bot_le)) ENNReal.coe_ne_top).1 ?_
    grw [step, ENNReal.toReal_le_coe_of_le_coe (i fun n l => reg n (by omega)), reg b (by simp), ENNReal.coe_toReal]
    push_cast; rw [pow_succ]; nlinarith [one_le_pow₀ (n := b) (show (1 : ℝ) ≤ r + 2 by linarith [r.cast_nonneg (α := ℝ)]), η.coe_nonneg]

theorem cover_kernel_bound (top : IsNearlyRegularLattice 𝔸 ρ b Γ.row 0) (reg : ∀ n ≤ b, Ranks.koszulHomologyLength₃ 𝔸 (sp f) (n • 𝔸.h) ≤ η) (onto : ∀ n ≤ b, 𝔤 ⊤ (φ.val (n • 𝔸.h)).range ≤ η) :
    IsNearlyRegularLattice 𝔸 ρ b φ.ker.row ((2 ^ (r + 1) * (r + 2) + 1) * η) := by
  have le : φ.ker ≤ Γ := fun _ => Submodule.map_subtype_le _ _
  refine ⟨fun _ _ => fin.mono le _, fun a p q => ?_⟩
  obtain ⟨n, rfl⟩ := Int.le.dest (show (r + 1 : ℤ) ≤ a from p)
  let O : Sub 𝒜 ρ := ⟨⊥, fun _ _ _ _ => bot_le⟩
  obtain ⟨⟨u, e⟩, _, _, _, exact⟩ := And.intro (φ.exists_hom fin f) (sup_of_le_left (show O ≤ φ.ker from fun _ => bot_le) ▸ fin.exists_short le O)
  have zero := top.flaw _ p q
  rw [irregularity_eq_koszulHomologyLength (O := O) fin rfl, ENNReal.ofReal_le_coe] at zero
  have near := (le_abs_self _).trans (Ranks.abs_koszulHomologyLength_sub_le_sum_isoError (𝔸 := 𝔸) (c := n • 𝔸.h) u)
  grw [sum_le_card_nsmul _ _ (η : ℝ) fun k m => (e _).1.trans_le (ENNReal.toReal_le_coe_of_le_coe (add_smul n k 𝔸.h ▸ onto _ (by have := mem_range.1 m; omega)))] at near
  rw [irregularity_eq_koszulHomologyLength (O := O) (fin.mono le) rfl, ENNReal.ofReal_le_coe]
  refine (Ranks.koszulHomologyLength_shortExact_le exact).2.2.trans ((add_le_of_nonpos_right zero).trans ?_)
  simp only [card_range, nsmul_eq_mul, natCast_zsmul] at near ⊢; push_cast at near ⊢; linarith [reg n (by omega)]

end Onto

variable (r b) in
set_option maxHeartbeats 400000 in
theorem exists_kernel [NeZero r] : ∃ (K : ℕ) (C : ℝ≥0), ∀ {l : Ranks.Stage r} {T : Test l.𝔸} {V : Type} [AddCommGroup V] [Module l.c.R V] {ρ : l.B →+* Module.End l.c.R V} {Γ : Sub l.𝒜 ρ} {M}
    (φ : Onto Γ M) {f : HasRows M} {Q a} {η : ℝ≥0}, T.Suits l → l.κ.kill = ∅ → (∀ s ∈ l.κ.U, ρ s = 1) → T.Acts ρ → (∀ a, 𝔤 (Γ.row a) ⊥ ≠ ∞) →
    (∀ a c, a - c ∈ l.A.nef → 𝔤 (Γ.row c) ⊥ ≤ 𝔤 (Γ.row a) ⊥) → l.κ.Has l.h Q → IsNear (sp f) Q ((K : ℝ) • l.h) η l.A → 𝔤 ⊤ (φ.val 0).range ≤ η → T.Has ρ K Γ.row 0 a →
      T.Has ρ b φ.ker.row (C * η) (a - Diagonal.PartialClassEmbedding.value T.t Q) ∧ ∀ n ≤ b, 𝔤 ⊤ (φ.val (n • l.h)).range ≤ ↑(C * η) := by
  obtain ⟨K, C, difference⟩ := Diagonal.PartialClassEmbedding.exists_difference r
  have more := Diagonal.PartialClassEmbedding.Test.lt_more (r := r) (b := b + (K + r))
  generalize eN : Diagonal.PartialClassEmbedding.more r (b + (K + r)) = N at more
  obtain ⟨x, hx, x1⟩ := exists_ge_ge (3 * 2 ^ (r + 1) * (r + 2) : ℝ≥0) 1
  obtain ⟨y, hy, xy⟩ := exists_ge_ge ((r + 2) ^ N * x) x
  obtain ⟨z, hz, yz⟩ := exists_ge_ge (N * (2 ^ (r + 1) * (r + 2) + 1) * y) y
  refine ⟨N + r + (r + 2), z + C * (2 * (r + 1) * z), fun {l T V _ _ ρ Γ M} φ f Q a η s free one acts fin mono has near first top => ?_⟩
  have nef := l.ample.nef
  have dom {n m : ℕ} (le : n ≤ m) : Dom l.A ((m : ℝ) • l.h) (n • l.𝔸.h) := (Dom.of_abs nef (n.abs_cast.trans_le (Nat.cast_le.2 le))).congr rfl (by rw [s.h]; module)
  have reg {n m} (p : n ≤ N) (q : m ≤ r) : Ranks.koszulHomologyLength₃ l.𝔸 (sp f) (n • l.𝔸.h - m • l.𝔸.h) ≤ ↑(x * η) := have := Same.refl (𝔸 := l.𝔸)
    (near.koszulDefect_le_of_isNear l.𝔸 fun j o => (((dom p).sub (dom q)).add (dom o.le)).congr).trans (by grw [← hx]; simp)
  have onto n (p : n ≤ N) : 𝔤 ⊤ (φ.val (n • l.𝔸.h)).range ≤ ↑(y * η) := (φ.coker_le fin f (fun _ o => reg (o.le.trans p) le_rfl)
    (first.trans (ENNReal.coe_le_coe.2 (le_mul_of_one_le_left' x1)))).trans (by grw [← hy, mul_assoc]; gcongr; exact le_add_left one_le_two)
  have fair := φ.cover_kernel_bound fin f (by simpa using (top.mono (b' := N) (by omega) le_rfl).isNearlyRegularLattice_of_has Γ.stable) (fun n p => by grw [← xy, ← reg p r.zero_le, zero_smul, sub_zero]) onto
  obtain ⟨a', bot⟩ := acts.exists_has φ.ker.stable (eN ▸ fair)
  replace bot := bot.mono (δ := z * η) le_rfl (by grw [eN, ← hz]; simp only [mul_assoc, le_rfl])
  have pair : T.Pair (b + (K + r)) Γ φ.ker _ a a' (z * η) := ⟨fin, fun _ => Submodule.map_subtype_le _ _, fun s m _ => by simp [one s m, Module.End.one_eq_id], by simp [free],
    fun c k => ENNReal.toReal_mono (fin _) (mono _ c k), top.mono (by omega) bot_le, _, le_rfl, by simp, bot⟩
  obtain ⟨u, e⟩ := (φ.shift (r • l.h)).exists_hom (fun _ => fin _) fun _ => f _
  obtain ⟨Z, v, w, k⟩ := (near_twist _ (g := r • l.h) (k' := (K : ℝ) • l.h) near fun c o =>
    ((o.add (dom (le_refl r))).congr (add_smul ..).symm (by rw [s.h])).of_le nef (by norm_cast; omega)).parts
  have close := difference (ε := 2 * (r + 1) * ↑(z * η)) (Q := (Shear.tw _ _ (r • l.h)).obj Q) s pair le_add_self
    ⟨squeeze_zero (fun _ => thin_nonneg ..) (fun _ => thin_tw nef (s.h ▸ dom (le_refl r)) ..) (by simpa using has.thick.const_mul (cost r r)), by simp [free], by simp [s.unit]⟩ le_rfl le_rfl
    ⟨_, _, pullback.fst u v, pullback.snd u v ≫ w, 𝟙 _, fun n m => by
      obtain ⟨i, j, o⟩ := k (n • l.h) (s.h ▸ dom (mem_Icc.1 m).2)
      have square := (IsPullback.of_hasPullback u v).map (GrMod.eval l.𝒜 _ (n • l.h))
      have small := (e (n • l.h)).1.trans_le (ENNReal.toReal_le_coe_of_le_coe (b := y * η) (by have := onto (n + r) (by have := (mem_Icc.1 m).2; omega); rwa [add_smul, s.h] at this))
      have large : ((y * η : ℝ≥0) + η : ℝ) ≤ 2 * (r + 1) * ↑(z * η) := by
        norm_cast; grw [← le_add_self (a := 1) (b := r), yz]; simpa [two_mul] using le_mul_of_one_le_left' (a := η) (x1.trans (xy.trans yz))
      have less := (le_add_of_nonneg_left (y * η).2).trans large
      exact ⟨(Far.Lift.isoError_pullback square).trans (i.trans less), (isoError_comp_le ..).trans ((add_le_add ((Far.Lift.isoError_pullback square.flip).trans small) j).trans large),
        (isoError_of_isIso (𝟙 _)).trans_le (by positivity), o.trans less⟩⟩
  refine ⟨(bot.congr (δ := C * (2 * (r + 1) * z) * η) (le_of_eq_of_le ?_ (close.trans_eq (by push_cast; ring)))).mono le_self_add (add_mul ..).ge, fun n p => ?_⟩
  · rw [show T.back _ = Diagonal.PartialClassEmbedding.value T.t Q by simp [Test.back, Diagonal.PartialClassEmbedding.value, Large.chi]]; congr 1; ring
  · grw [← s.h, onto n (by omega), yz, ← le_self_add]

end FormsAsCovers.Summit.Robustness.RegularPairs
