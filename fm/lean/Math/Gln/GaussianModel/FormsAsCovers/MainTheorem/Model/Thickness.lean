import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.SectionRanks
import Gln.GaussianModel.FormsAsCovers.PresentedModules.ThickComplexes.Cuts
import Gln.GaussianModel.AllRanks.Complexes.CurveCohomology

noncomputable section
namespace FormsAsCovers.Summit.Model
open CategoryTheory Limits QuaternionForms Grand Grand.Limit RamanujanBound RamanujanBound.Axes Filter Topology Finset Tests.Filtration
open Language.Thick (coh len_coh)
open Tests.Mods (tw)
open scoped ENNReal

section
variable {C : Type*} [Category C] [Abelian C] [SemiLength C]

theorem abs_rank_sub_le {A B A' B' : C} {e : A ⟶ B} {e' : A' ⟶ B'} {f : A ⟶ A'} {g : B ⟶ B'} (w : f ≫ e' = e ≫ g) :
    |RamanujanBound.rank e - RamanujanBound.rank e'| ≤ isoError f + isoError g := by
  have a := w ▸ rank_sylvester f e'; have b := w ▸ rank_comp_le_right f e'
  rw [abs_le, isoError_eq, isoError_eq]
  constructor <;> linarith [rank_sylvester e g, rank_comp_le_left e g, rank_le_src f, rank_le_tgt f, rank_le_src g, rank_le_tgt g]

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r} {a b g : G}

theorem isoError_five {M₁ M₂ M₃ M₄ M₅ : GrMod 𝒜 C} {e : M₁ ⟶ M₂} {f : M₂ ⟶ M₃} {g : M₃ ⟶ M₄} {h : M₄ ⟶ M₅} {u v w} (p : (ShortComplex.mk e f u).Exact)
    (q : (ShortComplex.mk f g v).Exact) (s : (ShortComplex.mk g h w).Exact) (a b x) :
    isoError (M₃.act a b x) ≤ 4 * (isoError (M₁.act a b x) + isoError (M₂.act a b x) + isoError (M₄.act a b x) + isoError (M₅.act a b x)) := by
  have l {T : ShortComplex (GrMod 𝒜 C)} (e : T.Exact) a : len (T.X₂.obj a) = RamanujanBound.rank (T.f.app a) + RamanujanBound.rank (T.g.app a) := len_of_exact (e.map (GrMod.eval 𝒜 C a))
  have k := rank_frobenius (f.app a) (M₃.act a b x) (g.app b)
  rw [g.comm, ← GrMod.comp_app_assoc, v, ← f.comm] at k
  have y := abs_le.1 (abs_rank_sub_le (e.comm a b x)); have z := abs_le.1 (abs_rank_sub_le (h.comm a b x))
  have := isoError_nonneg (M₁.act a b x); have := isoError_nonneg (M₅.act a b x)
  simp only [GrMod.zero_app, zero_comp, rank_zero, isoError_eq] at *
  linarith [l p a, l p b, l q a, l q b, l s a, l s b, rank_sylvester (M₂.act a b x) (f.app b), rank_sylvester (g.app a) (M₄.act a b x), rank_le_src (M₂.act a b x),
    rank_le_tgt (M₂.act a b x), rank_le_src (M₄.act a b x), rank_le_tgt (M₄.act a b x), y.1, y.2, z.1, z.2]

variable {R : Type} [Ring R] {M N : GrMod 𝒜 (ModuleCat.{0} R)}

theorem IsExactAt.of_iso (h : IsExactAt 𝔸 M g) (f : M ⟶ N) (k : ∀ n : ℕ, IsIso (f.app (g + n • 𝔸.h))) : IsExactAt 𝔸 N g := by
  let e := LinearEquiv.piCongrRight fun T : Finset (Fin (r + 1)) => (asIso (f.app (g + #T • 𝔸.h))).toLinearEquiv
  have w : koszul 𝔸 N _ ∘ₗ e.toLinearMap = e ∘ₗ koszul 𝔸 M _ := LinearMap.ext fun v => funext fun T => 
      show koszul 𝔸 N _ (e v) T = f.app _ (koszul 𝔸 M _ v T) by
    rw [block_apply, block_apply, map_sum]; exact sum_congr rfl fun U _ => congr($(f.comm _ _ _) (v U)).symm
  exact Function.Exact.of_ladder_linearEquiv_of_exact w w h

theorem eq_zero_of_nilpotent (h : ∀ n : ℕ, 𝔸.Good M (a + n • 𝔸.h)) {v : M.obj a} (z : ∀ i, ∃ n : ℕ, ∀ b, M.act a b (𝔸.x i ^ n) v = 0) : v = 0 := by
  choose n z using z
  induction n using WellFoundedLT.induction generalizing a with | _ n ih =>
  by_cases o : ∃ i, n i = 0
  · exact o.elim fun i e => by simpa [e, M.act_one] using z i a
  have m i : 𝔸.x i ∈ 𝒜 (a + 𝔸.h - a) := by simpa using 𝔸.mem i
  have key i b : M.act a b (𝔸.x i) v = 0 := by
    obtain rfl | e := eq_or_ne (a + 𝔸.h) b
    · refine ih (Function.update n i (n i - 1)) (update_lt_self_iff.2 (by grind)) (fun k => by convert h (k + 1) using 1; module) fun j b => ?_
      rw [← ModuleCat.comp_apply, M.act_comp (m i)]
      obtain rfl | e := eq_or_ne j i
      · rw [Function.update_self, pow_sub_one_mul (by grind), z]
      · rw [Function.update_of_ne e, ← (𝔸.central i _).eq, M.act_mul _ _ (SetLike.pow_mem_graded _ (𝔸.mem j)) rfl, ModuleCat.comp_apply, z, map_zero]
    · rw [M.act_of_ne (𝔸.mem i) (by rwa [add_comm])]; rfl
  have e := good_iff_exact.1 h 0
  rw [zero_smul, add_zero] at e
  obtain ⟨w, q⟩ := (e (Pi.single ∅ (M.act a _ 1 v))).1 <| funext fun U => (koszul_apply ..).trans <| sum_eq_zero fun i _ => by
    generalize U.erase i = T
    obtain rfl | n := eq_or_ne T ∅
    · rw [Pi.single_eq_same, ← ModuleCat.comp_apply, one_comp_act _ (by simp), key, smul_zero]
    · rw [Pi.single_eq_of_ne n, map_zero, smul_zero]
  have := congr(M.act _ a 1 ($q ∅))
  rwa [Pi.single_eq_same, ← ModuleCat.comp_apply, one_comp_act _ (by simp), M.act_one, koszul_apply, sum_empty, map_zero, eq_comm] at this

theorem injective_of_noZero (h : ∀ n : ℕ, 𝔸.Good M (a + n • 𝔸.h)) {ι : Type} [Fintype ι] {y : ι → B} (m : ∀ j, y j ∈ 𝒜 (b - a)) (k : 𝔸.NoZero (.range y)) :
    Function.Injective (LinearMap.pi fun j => (M.act a b (y j)).hom) := (injective_iff_map_eq_zero _).2 fun v z => eq_zero_of_nilpotent h fun i => (k i).imp fun n s c => by
  obtain ⟨x, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 s
  simp [← e, ← M.act_comp (m _), show ∀ j, M.act a b (y j) v = 0 from congrFun z]

variable [BigLength R]

theorem abs_chi_le_norm (E : 𝔸.Mod R) : |E.obj.chi 0| ≤ ‖E‖ := by
  obtain ⟨J, z, s⟩ := Language.Thick.exists_support E
  have := GradedComplexes.abs_chi_le E.2 0
  rw [tsum_eq_sum (s := J) fun j n => by simpa using z j n 0, ENNReal.ofReal_le_iff_le_toReal (ENNReal.sum_ne_top.2 fun _ _ => Large.cohomologyLength_ne_top₂ E.2 _ _),
    ENNReal.toReal_sum fun _ _ => Large.cohomologyLength_ne_top₂ E.2 _ _] at this
  exact this.trans (le_trans (sum_le_sum fun j _ => by rw [sum_range_succ', zero_smul]; exact le_add_of_nonneg_left (by positivity))
    (sum_le_hasSum J (fun _ _ => by positivity) s))

theorem exists_chi_near [Module ℝ G] (A : Tests.Ample 𝔸) (E : 𝔸.Mod R) (a : G) {ε : ℝ} (p : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ u, δ • 𝔸.h + u ∈ A.nef → δ • 𝔸.h - u ∈ A.nef → |E.obj.chi (a + u) - E.obj.chi a| ≤ ε := by
  let F := (tw (a - (4⁻¹ : ℝ) • 𝔸.h)).obj E
  obtain ⟨n, z, l⟩ := ((eventually_gt_atTop 0).and (((tendsto_const_div_atTop_nhds_zero_nat ‖F‖).const_mul (1 * Language.Thick.speed r)).eventually_le_const
    (u := ε / 2) (by simpa))).exists
  obtain ⟨δ, q, o, e⟩ : ∃ δ > (0 : ℝ), δ ≤ 4⁻¹ ∧ n * δ = 4⁻¹ := ⟨4⁻¹ / n, by positivity, div_le_self (by simp) (mod_cast z), by field_simp⟩
  have nef {c : ℝ} (p : 0 ≤ c) := A.nef.smul_mem p A.mem
  have key u (x : δ • 𝔸.h + u ∈ A.nef) (y : δ • 𝔸.h - u ∈ A.nef) (s : ℝ) (k : |s| = 1) : s * E.obj.chi (a + u) - s * E.obj.chi (a - δ • 𝔸.h) ≤ ε / 2 := by
    refine le_trans (le_of_eq ?_) ((Language.Thick.test_tw_le A (a := (4⁻¹ - δ) • 𝔸.h) (b := (4⁻¹ : ℝ) • 𝔸.h + u) (ζ := fun E => s * E.obj.chi 0)
      (fun _ _ _ t => (congrArg _ (𝔸.chi_additive R 0 t)).trans (mul_add ..)) zero_le_one (fun E => by simpa [k] using abs_chi_le_norm E) (nef (by linarith))
      (by convert nef (c := 3 / 4 + δ) (by linarith) using 1; module) (by convert x using 1; module)
      (by convert add_mem (nef (c := 2⁻¹) (by simp)) (nsmul_mem y n) using 1; linear_combination (norm := module) -e • (2 • 𝔸.h)) z F).trans l)
    have this (g) : ((tw g).obj F).obj.chi 0 = E.obj.chi (0 + g + (a - (4⁻¹ : ℝ) • 𝔸.h)) := (GradedComplexes.chi_twist ..).trans (GradedComplexes.chi_twist ..)
    simp only [this]; congr 3 <;> module
  have zero := key 0 (by simpa using nef q.le) (by simpa using nef q.le)
  exact ⟨δ, q, fun u x y => by rw [add_zero] at zero; rw [abs_le]; constructor <;> linarith [key u x y 1 (by simp), key u x y (-1) (by simp), zero 1 (by simp), zero (-1) (by simp)]⟩

end

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a b v : Deg H} {r δ ε : ℝ}

local notation "𝐡" => Tests.Space.polar H

def Slight (δ : ℝ) (u : Deg H) : Prop := IsConvex (δ • 𝐡 + u).1 ∧ IsConvex (δ • 𝐡 - u).1

theorem isConvex_add (h : IsConvex a.1) {c : ℝ} (p : 0 ≤ c) (e : b = a + c • 𝐡) : IsConvex b.1 := e ▸ Divisors.add_mem h (Divisors.smul_mem p H.2)

theorem Slight.mono (h : Slight δ v) (l : δ ≤ ε) : Slight ε v := ⟨isConvex_add h.1 (sub_nonneg.2 l) (by module), isConvex_add h.2 (sub_nonneg.2 l) (by module)⟩

theorem slight_smul (l : |r| ≤ δ) : Slight δ (r • 𝐡) := have z : IsConvex (0 : Deg H).1 := zero_mem (convex P).Convex
  ⟨isConvex_add z (c := δ + r) (by grind) (by module), isConvex_add z (c := δ - r) (by grind) (by module)⟩

theorem eventually_slight (v : Deg H) (p : 0 < δ) : ∀ᶠ θ : ℝ in 𝓝[>] 0, Slight δ (θ • v) := by
  obtain ⟨c, a, b⟩ := v.2
  filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (((continuous_mul_const c).tendsto' 0 0 (by simp)).eventually_le_const p)] with θ (z : 0 < θ) l
  exact Slight.mono ⟨by simpa [mul_smul] using! Divisors.smul_mem z.le a, by simpa [mul_smul, smul_sub] using! Divisors.smul_mem z.le b⟩ l

namespace Over

theorem IsRegular.ray (h : IsRegular M) (c : IsConvex a.1) (n : ℕ) : (Y.all.axes H).Good M (a + n • (Y.all.axes H).h) :=
  h _ ((convex P).Convex.add_mem c (nsmul_mem H.2 n))

theorem Kernels.lower (h : Kernels M b v r) (reg : IsRegular M) (f : elen (M.obj a) ≠ ∞) (g : elen (M.obj b) ≠ ∞) (c : IsConvex a.1) (k : IsConvex (b - a).1) :
    Kernels M a v ((d + 1) * r) := fun s m u => by
  obtain ⟨y, e, z⟩ := (Y.all.cox H).sections (g := b - a) k
  have mem j := e j ▸ (y j).mem
  have inj := injective_of_noZero (reg.ray c) mem z
  have : Rk (mul M a (a + v) s).hom.ker ⊥ ≤ ∑ _ : Fin (d + 1), Rk (mul M b (b + v) s).hom.ker ⊥ := by
    rw [← Rk.map_eq inj, Submodule.map_bot, ← Rk.pi, Submodule.pi_univ_bot]
    refine Rk.mono_left (Submodule.map_le_iff_le_comap.2 fun w (z : M.act _ _ _ w = 0) j _ => show (M.act a b (y j).x ≫ M.act b _ _) w = 0 from ?_)
    rw [add_sub_cancel_left] at z ⊢
    rw [M.act_comp (mem j), ← ((y j).central _).eq, M.act_mul _ _ (of_mem v s) (add_comm v a), ModuleCat.comp_apply, z, map_zero]
  replace := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => Rk_row_ne_top g _ _) this
  rw [Fin.sum_const, ENNReal.toReal_nsmul, ker_eq f, ker_eq g, nsmul_eq_mul, Nat.cast_succ] at this
  nlinarith [h s m u, d.cast_nonneg (α := ℝ)]

variable (Y H) in
def slight : Filter (Deg H × Deg H × Y.Ring) := ⨅ δ > 0, 𝓟 {t | Slight δ t.1 ∧ Slight δ t.2.1 ∧ t.2.2 ∈ Y.all.sec ↑(t.2.1 - t.1) ∧ 1 - δ ≤ ‖Y.fn t.2.2‖}

theorem hasBasis_slight : (Y.slight H).HasBasis (0 < ·) fun δ => {t | Slight δ t.1 ∧ Slight δ t.2.1 ∧ t.2.2 ∈ Y.all.sec ↑(t.2.1 - t.1) ∧ 1 - δ ≤ ‖Y.fn t.2.2‖} :=
  hasBasis_biInf_principal' (fun a p b q => ⟨min a b, lt_min p q, fun _ h => ⟨h.1.mono (by simp), h.2.1.mono (by simp), h.2.2.1, h.2.2.2.trans' (by grind)⟩,
    fun _ h => ⟨h.1.mono (by simp), h.2.1.mono (by simp), h.2.2.1, h.2.2.2.trans' (by grind)⟩⟩) ⟨1, one_pos⟩

def IsThickComplex (E : Y.Cx H) : Prop :=
  ∀ a j, Tendsto (fun t : _ × _ × _ => isoError ((coh j E).act (t.1 + a) (t.2.1 + a) (Y.all.of (t.2.1 - t.1) t.2.2))) (Y.slight H) (𝓝 0)

theorem triClass_slight (a : Deg H) : Tests.IsTriClass fun E : Y.Cx H =>
    ∀ j, Tendsto (fun t : _ × _ × _ => isoError ((coh j E).act (t.1 + a) (t.2.1 + a) (Y.all.of (t.2.1 - t.1) t.2.2))) (Y.slight H) (𝓝 0) := by
  have shift (E : Y.Cx H) (n j : ℤ) a b x : isoError ((coh j (E⟦n⟧)).act a b x) = isoError ((coh (j + n) E).act a b x) := by
    simp only [isoError_eq, Language.Thick.rank_shift, len_coh, ← Large.cohomologyLength_shift₂, Large.cohomologyLength_congr₂ (show (E⟦n⟧).obj ≅ E.obj⟦n⟧ from FinPart.shiftIso ..)]
  refine ⟨fun z j => squeeze_zero (fun _ => isoError_nonneg _) (fun _ => ?_) tendsto_const_nhds, fun n k j => by simpa only [shift] using k _, fun ⟨_, _, _, t⟩ x z j => ?_⟩
  · simpa [isoError_eq, len_coh, Large.isZero_iff.1 (FinPart.isZero_iff.1 z)] using rank_nonneg _
  have e := (FormsAsCovers.GenericFibreTheory.Rational.Ordinary.spaces (Y.all.axes H) Y.Cᵐᵒᵖ [] j).map_distinguished_exact
  refine squeeze_zero (fun _ => isoError_nonneg _) (fun _ => isoError_five (e _ (Pretriangulated.inv_rot_of_distTriang _ t)) (e _ t)
    (e _ (Pretriangulated.rot_of_distTriang _ t)) ..) ?_
  simpa only [add_zero, mul_zero] using! (((((z _).congr fun _ => (shift _ (-1) j ..).symm).add (x j)).add (z j)).add ((x _).congr fun _ => (shift _ 1 j ..).symm)).const_mul 4

theorem isThickCx_triClass : Tests.IsTriClass (IsThickComplex (Y := Y) (H := H)) :=
  ⟨fun z a => (triClass_slight a).zero z, fun n k a => (triClass_slight a).shift n (k a), fun t x z a => (triClass_slight a).ext₂ t (x a) (z a)⟩

theorem isoError_tw (E : Y.Cx H) (g a b j x) : isoError ((coh j ((tw g).obj E)).act a b x) = isoError ((coh j E).act (a + g) (b + g) x) := by
  simp only [isoError_eq, Language.Thick.rank_tw, len_coh, ← cohomologyLength_twist₂]; rfl

theorem IsThickComplex.tw {E : Y.Cx H} (h : IsThickComplex E) (g) : IsThickComplex ((tw g).obj E) := fun a j =>
  (h (a + g) j).congr fun _ => by rw [isoError_tw, add_assoc, add_assoc]

theorem isoError_model {E : Y.Cx H} {K j} (i : E.obj ≅ ((Y.all.axes H).Q _).obj K) (e : K.homology j ≅ M) (u : (Y.all.axes H).Saturated K a)
    (v : (Y.all.axes H).Saturated K b) (s) : isoError ((coh j E).act a b (Y.all.of (b - a) s)) = dim M a + dim M b - 2 * reach M a b s := by
  have k {a b} (u : (Y.all.axes H).Saturated K a) (v : (Y.all.axes H).Saturated K b) s : reach M a b s = RamanujanBound.rank ((coh j E).act a b (Y.all.of (b - a) s)) := by
    rw [Language.Thick.rank_model i u v, Language.Thick.erank_act e]; exact congrArg _ (Rk.top_bot_subtype _).symm
  simp only [isoError_eq, ← reach_one, k u u, k v v, k u v, sub_self, of_one, GrMod.act_one, rank_id]

namespace Sheaf
variable (E : Y.Sheaf H)

theorem finite (a) : elen (E.M.obj a) ≠ ∞ := (E.plain.isOver a).finite

theorem isoError_coh (c : IsConvex a.1) (k : IsConvex b.1) (s) : isoError ((coh 0 E.cx).act a b (Y.all.of (b - a) s)) = loss E.M a b s :=
  (isoError_model (.refl _) (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 E.M) (E.regular a c) (E.regular b k) s).trans (loss_eq (E.finite a) (E.finite b)).symm

theorem isThickCx : IsThickComplex E.cx := fun a => by
  refine fun j => (Language.Thick.all_twists (Y.all.cox H).toAmple (X := E.cx) (triClass_slight ((4⁻¹ : ℝ) • 𝐡))
    (fun g (x : IsConvex g.1) (y : IsConvex ((2⁻¹ : ℝ) • 𝐡 - g).1) j => ?_) (a - (4⁻¹ : ℝ) • 𝐡) j).congr fun _ => by rw [isoError_tw, add_add_sub_cancel, add_add_sub_cancel]
  refine (hasBasis_slight.tendsto_iff Metric.nhds_basis_closedBall).2 fun ε p => ?_
  obtain ⟨η, z, l⟩ := exists_pos_mul_lt p (4 + 2 * (d + 1) + 2 * dim E.M (g + (4⁻¹ : ℝ) • 𝐡))
  obtain ⟨θ, (q : 0 < θ), thin⟩ := (eventually_mem_nhdsWithin.and (E.thick.eventually_le_const z)).exists
  have ker : Kernels E.M 𝐡 (θ • 𝐡) η := fun s m u => by
    linarith [loss_le_thin (E.finite 𝐡) (E.finite _) m u, loss_eq (s := s) (E.finite 𝐡) (E.finite (𝐡 + θ • 𝐡)), reach_le_right (a := 𝐡) (s := s) (E.finite (𝐡 + θ • 𝐡))]
  obtain ⟨γ, o, chi⟩ := exists_chi_near (Y.all.cox H).toAmple E.cx (g + (4⁻¹ : ℝ) • 𝐡) z
  obtain ⟨δ, p, l₁, l₂, l₃, l₄⟩ : ∃ δ > 0, δ ≤ γ ∧ δ ≤ η ∧ δ ≤ θ / 2 ∧ δ ≤ 4⁻¹ := ⟨min γ (min η (min (θ / 2) 4⁻¹)), by positivity, by simp⟩
  have cv {u} (h : Slight δ u) : IsConvex (u + (4⁻¹ : ℝ) • 𝐡 + g).1 := isConvex_add (a := δ • 𝐡 + u + g) (Divisors.add_mem h.1 x) (sub_nonneg.2 l₄) (by module)
  have near {u} (h : Slight δ u) : |dim E.M (u + (4⁻¹ : ℝ) • 𝐡 + g) - dim E.M (g + (4⁻¹ : ℝ) • 𝐡)| ≤ η := by
    convert chi u (h.mono l₁).1 (h.mono l₁).2 using 3
    exacts [(GradedComplexes.chi_of_good (E.regular _ (cv h))).symm.trans (congrArg _ (by abel)), (GradedComplexes.chi_of_good (E.regular _ (isConvex_add x (by simp) rfl))).symm]
  refine ⟨δ, p, fun ⟨u, w, s⟩ ⟨hu, hw, m, n⟩ => (Real.dist_0_eq_abs _).trans_le ((abs_of_nonneg (isoError_nonneg _)).trans_le ?_)⟩
  dsimp only at hu hw m n ⊢
  rw [isoError_tw]
  obtain ne | rfl := ne_or_eq j 0
  · simp only [isoError_eq, len_coh, cx, Large.cohomologyLength_of_good₂ (E.regular _ (cv hu)), Large.cohomologyLength_of_good₂ (E.regular _ (cv hw)), ne, ite_false, ENNReal.toReal_zero]
    exact le_trans (by simpa using rank_nonneg _) (le_of_lt ‹0 < ε›)
  have ker := ker.lower E.regular (E.finite _) (E.finite _) (cv hu) (
    isConvex_add (a := δ • 𝐡 - u + ((2⁻¹ : ℝ) • 𝐡 - g)) (Divisors.add_mem hu.2 y) (sub_nonneg.2 l₄) (by module))
  obtain ⟨t, k, unit⟩ := Y.exists_central (U := ↑(θ • 𝐡 + u - w)) (
    isConvex_add (a := δ • 𝐡 + u + (δ • 𝐡 - w)) (Divisors.add_mem hu.1 hw.2) (c := θ - 2 * δ) (by linarith) (by module))
  have le := ker.le (s := t.1 * s) (E.plain.isOver _) (Divisors.smul_mem q.le H.2) (by simpa using Y.all.mul k m)
  have e : w - u = w + (4⁻¹ : ℝ) • 𝐡 + g - (u + (4⁻¹ : ℝ) • 𝐡 + g) := by abel
  rw [e] at m ⊢
  grw [map_mul, GaussianFoundations.Laurent.rank_unit_mul (unit.map _), reach_mul_le (E.finite _) m (by convert k using 3; abel)] at le
  rw [E.isoError_coh (cv hu) (cv hw), loss_eq (E.finite _) (E.finite _)]
  have A := abs_le.1 (near hu); have B := abs_le.1 (near hw)
  linarith [A.1, B.2, mul_le_mul_of_nonneg_left n (dim_nonneg (M := E.M) (a := u + (4⁻¹ : ℝ) • 𝐡 + g)), mul_le_mul_of_nonneg_left A.2 p.le,
    mul_le_mul_of_nonneg_left l₂ (dim_nonneg (M := E.M) (a := g + (4⁻¹ : ℝ) • 𝐡)), mul_le_mul_of_nonneg_left l₄ z.le]

theorem tendsto_thin (c : IsConvex a.1) (k : IsConvex v.1) : Tendsto (fun θ : ℝ => Over.thin E.M a (θ • v)) (𝓝[>] 0) (𝓝 0) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_
  obtain ⟨δ, z, h⟩ := hasBasis_slight.eventually_iff.1 ((E.isThickCx a 0).eventually_le_const p)
  filter_upwards [eventually_slight v z, eventually_mem_nhdsWithin] with θ l (q : 0 < θ)
  refine (Real.dist_0_eq_abs _).trans_le ((abs_of_nonneg (thin_nonneg ..)).trans_le (Real.iSup_le (fun s => ?_) p.le))
  have := @h (0, θ • v, s) ⟨by simpa using slight_smul (H := H) (r := 0) (by simpa using z.le), l, by simpa using s.2.1,
    by linarith [GaussianFoundations.Laurent.isUnit_iff_rank.1 (s.2.2.map Y.fn)]⟩
  dsimp only at this
  rw [zero_add, add_comm _ a, sub_zero] at this
  rwa [← E.isoError_coh c (b := a + θ • v) (Divisors.add_mem c (Divisors.smul_mem q.le k)), add_sub_cancel_left]

theorem eventually_kernels (c : IsConvex a.1) (k : IsConvex v.1) (p : 0 < ε) : ∀ᶠ θ : ℝ in 𝓝[>] 0, Kernels E.M a (θ • v) ε :=
  ((E.tendsto_thin c k).eventually_le_const p).mono fun θ l s m u => by
    linarith [loss_le_thin (E.finite a) (E.finite _) m u, loss_eq (s := s) (E.finite a) (E.finite (a + θ • v)), reach_le_right (a := a) (s := s) (E.finite (a + θ • v))]

end Sheaf

theorem IsRegular.thick (h : IsRegular M) (f : ∀ a, elen (M.obj a) ≠ ∞) (k : ∀ ε > 0, ∃ θ > (0 : ℝ), Kernels M 𝐡 (θ • 𝐡) ε) :
    Tendsto (fun θ : ℝ => thin M 𝐡 (θ • 𝐡)) (𝓝[>] 0) (𝓝 0) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_
  obtain ⟨γ, z, k⟩ := k (ε / 3) (by positivity)
  obtain ⟨δ, q, chi⟩ := exists_chi_near (Y.all.cox H).toAmple ⟨_, GradedComplexes.fin_of_good fun n => ⟨h.ray (a := 𝐡) H.2 n, f _⟩⟩ 𝐡 (ε := ε / 3) (by positivity)
  filter_upwards [eventually_slight 𝐡 q, Ioo_mem_nhdsGT z] with θ s ⟨a, b⟩
  have x := (kernels_iff (a := 𝐡) (v := θ • 𝐡) (f _) (f _) (Divisors.smul_mem a.le H.2)).1 (k.anti (w := θ • 𝐡) (f _) (slight_smul (by grind)).2)
  have y := le_of_abs_le (chi _ s.1 s.2)
  rw [GradedComplexes.chi_of_good (h 𝐡 H.2), GradedComplexes.chi_of_good (h _ (isConvex_add (a := 𝐡) H.2 a.le rfl))] at y
  exact (Real.dist_0_eq_abs _).trans_le ((abs_of_nonneg (thin_nonneg ..)).trans_le (by unfold dim at x; linarith))

theorem IsThickComplex.areThick {E : Y.Cx H} (h : IsThickComplex E) {K} (i : E.obj ≅ ((Y.all.axes H).Q _).obj K) (s : ∀ a, (Y.all.axes H).Saturated K a) (j) {I : Type}
    (l : Filter I) : (∀ a, elen ((K.homology j).obj a) ≠ ∞) ∧ AreUniformlyThick l fun _ => K.homology j := by
  have fin a : elen ((K.homology j).obj a) ≠ ∞ := by rw [← Grand.GradedComplexes.homologyLength_eq_of_saturated s, ← Large.cohomologyLength_congr₂ i]; exact Large.cohomologyLength_ne_top₂ E.2 _ _
  refine ⟨fin, fun a ε p => (hasBasis_slight.eventually_iff.1 ((h a j).eventually_le_const p)).imp fun δ ⟨z, k⟩ => ⟨z, .of_forall fun _ θ o t m n => ?_⟩⟩
  have := @k ((-θ) • 𝐡, (0 : ℝ) • 𝐡, t) ⟨slight_smul (by grind), slight_smul (by grind), by simpa using! m, n⟩
  dsimp only at this
  rw [show (-θ) • 𝐡 + a = a - θ • 𝐡 by module, show (0 : ℝ) • 𝐡 + a = a by module, show (0 : ℝ) • 𝐡 - (-θ) • 𝐡 = θ • 𝐡 by module] at this
  rwa [loss_eq (fin _) (fin _), ← isoError_model i (.refl _) (s _) (s _), sub_sub_cancel]

theorem Sheaf.exists_saturated (E : Y.Sheaf H) {I : Type} (l : Filter I) : ∃ (N : Y.Mod H) (f : E.M ⟶ N), (∀ a : Deg H, IsConvex a.1 → IsIso (f.app a)) ∧
    (∀ a, elen (N.obj a) ≠ ∞) ∧ AreUniformlyThick l fun _ => N := by
  obtain ⟨K, u, i, s, -⟩ := AxesMap.exists_local (𝔸' := Y.all.axes H) (𝔸 := Y.all.axes H)
    ⟨.id _, .id _, fun _ _ => id, (Y.all.axes H).central, fun i => ⟨1, Ideal.subset_span ⟨i, (pow_one _).symm⟩⟩⟩ ((HomologicalComplex.single _ (.up ℤ) 0).obj E.M)
  have : IsIso (((Y.all.axes H).Q _).map u) := (isIso_Q_iff _).2 fun j => (i j).imp negligible_of_torsion negligible_of_torsion
  refine ⟨_, (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 E.M).inv ≫ HomologicalComplex.homologyMap u 0, fun a c => ?_,
    E.isThickCx.areThick (@asIso _ _ _ _ _ this) s 0 l⟩
  have : IsIso ((GrMod.eval _ _ a).map (HomologicalComplex.homologyMap u 0)) := (NatIso.isIso_map_iff (ShortComplex.homologyFunctorIso (GrMod.eval _ _ a))
    ((HomologicalComplex.shortComplexFunctor _ _ 0).map u)).1 ((GradedComplexes.saturated_iff_of_isoMod i (s a)).1 (E.regular a c) 0)
  exact IsIso.comp_isIso' ((GrMod.eval _ _ a).mapIso (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 E.M)).isIso_inv this

end Over
end FormsAsCovers.Summit.Model
