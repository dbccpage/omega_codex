import Gln.GaussianModel.FormsAsCovers.PresentedModules.ThickComplexes.Length
import Gln.GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.CohomologyLimitFunctor
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.TwistSizes

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Language.Thick
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Filter Topology FormsAsCovers.GenericFibreTheory.Rational FormsAsCovers.Tests FormsAsCovers.Tests.Mods
open FormsAsCovers.Shear.Good (Short)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}
  {R : Type} [Ring R] [BigLength R] {X Y Z : 𝔸.Mod R} {K : GradedComplex 𝒜 R}

def coh (j : ℤ) (X : 𝔸.Mod R) : GrMod 𝒜 (Spaces R) := (Ordinary.spaces 𝔸 R [] j).obj X

theorem len_coh (j a) : len ((coh j X).obj a) = (X.obj.hl a j).toReal :=
  congrArg ENNReal.toReal ((Ordinary.serreQuotientLength_rows [] j X a).trans ((cohomologyLength_twist₂ ..).trans (by rw [zero_add]; rfl)))

variable (𝒜 R) in
def actNat (a b : G) (x : B) : GrMod.eval 𝒜 (ModuleCat.{0} R) a ⟶ GrMod.eval 𝒜 _ b := ⟨fun M => M.act a b x, fun _ _ f => (f.comm ..).symm⟩

theorem rank_eq_erank {U V : Spaces R} (f : U ⟶ V) {M N : ModuleCat.{0} R} (g : M ⟶ N) (e : Arrow.mk ((isFinite R).ι.map f) ≅ .mk ((toQuot R).map g)) :
    rank f = (erank g).toReal :=
  congrArg ENNReal.toReal <| (serreQuotientLength_congr ((PreservesImage.iso (isFinite R).ι f).symm ≪≫ im.mapIso e ≪≫ PreservesImage.iso (toQuot R) g)).trans
    (objectLength_congr (ModuleCat.imageIsoRange g))

variable (𝔸 R) in
abbrev twistRestrictFunctor₂ (a : G) := GrMod.twistF 𝒜 (ModuleCat.{0} R) a ⋙ 𝔸.toSpace.res R

instance (a) : Derives 𝔸 (space r) (twistRestrictFunctor₂ 𝔸 R a) := ⟨fun h => KeepsNull.null (𝔸 := 𝔸) (F := (𝔸.toSpace.res R).mapHomotopyCategory _)
  (KeepsNull.null (𝔸' := 𝔸) (F := (GrMod.twistF 𝒜 (ModuleCat.{0} R) a).mapHomotopyCategory _) h)⟩

def downIso (a : G) : 𝔸.twist R a ⋙ 𝔸.toSpace.push R ≅ derive 𝔸 (space r) (twistRestrictFunctor₂ 𝔸 R a) :=
  NatIso.hcomp (𝔸.twistIso R a) (𝔸.toSpace.pushIso R) ≪≫ deriveComp 𝔸 𝔸 (space r) (T := GrMod.twistF 𝒜 _ a) (U := 𝔸.toSpace.res R) (.refl _)

instance (a) : KeepsFin (derive 𝔸 (space r) (twistRestrictFunctor₂ 𝔸 R a)) :=
  ⟨fun {X} h => isFin.of_iso ((FinPart.map (𝔸.toSpace.push R)).obj ((tw a).obj ⟨X, h⟩)).2 ((downIso a).app X)⟩

abbrev down (a : G) : 𝔸.Mod R ⥤ (space r).Mod R := FinPart.map (derive 𝔸 (space r) (twistRestrictFunctor₂ 𝔸 R a))

def pushIso (a : G) (X : 𝔸.Mod R) : (FinPart.map (𝔸.toSpace.push R)).obj ((tw a).obj X) ≅ (down a).obj X := ObjectProperty.isoMk _ ((downIso a).app X.obj)

theorem hl_down_obj_eq (a) (n j : ℤ) : ((down a).obj X).obj.hl n j = X.obj.hl (n • 𝔸.h + a) j :=
  (cohomologyLength_congr₂ ((downIso a).app X.obj) n j).symm.trans ((Hom.cohomologyLength_push₂ ..).trans (cohomologyLength_twist₂ ..))

variable (𝔸 R) in
def twistRestrictMul (a b : G) (x : B) : twistRestrictFunctor₂ 𝔸 R a ⟶ twistRestrictFunctor₂ 𝔸 R b where
  app M := GrMod.homMk (fun _ => M.act _ _ x) fun c d y m => by
    have e g : ((twistRestrictFunctor₂ 𝔸 R g).obj M).act c d y = M.act (c • 𝔸.h + g) (d • 𝔸.h + g) (𝔸.toSpace.ring y) := (M.twist g).restrict_act _ _ 𝔸.toSpace.mem m
    have k g : 𝔸.toSpace.ring y ∈ 𝒜 (d • 𝔸.h + g - (c • 𝔸.h + g)) := by rw [add_sub_add_right_eq_sub, ← sub_smul]; exact 𝔸.toSpace.mem _ _ m
    refine (e a =≫ _).trans ((M.act_comp (k a) _ x).trans (.trans ?_ ((_ ≫= e b).trans (M.act_comp' (k b) _ x)).symm))
    exact congrArg _ (Subring.mem_center_iff.1 (Subtype.prop _) x)
  naturality _ _ f := GrMod.hom_ext fun _ => (f.comm ..).symm

def mul (a b : G) (x : B) (X : 𝔸.Mod R) : (down a).obj X ⟶ (down b).obj X := ObjectProperty.homMk ((deriveMap 𝔸 (space r) (twistRestrictMul 𝔸 R a b x)).app X.obj)

theorem mul_comm (f : X ⟶ Y) (a b x) : (down a).map f ≫ mul a b x Y = mul a b x X ≫ (down b).map f :=
  ObjectProperty.hom_ext _ ((deriveMap 𝔸 (space r) (twistRestrictMul 𝔸 R a b x)).naturality f.hom)

theorem hrank_model (i : X.obj ≅ (𝔸.Q R).obj K) {a b c d} {n : ℤ} (p : n • 𝔸.h + a = c) (q : n • 𝔸.h + b = d) (u : 𝔸.Saturated K c) (v : 𝔸.Saturated K d)
    (x j) : hrank (mul a b x X).hom n j = erank ((K.homology j).act c d x) := by
  subst p q
  have s {a} (u : 𝔸.Saturated K (n • 𝔸.h + a)) : (space r).Saturated (((twistRestrictFunctor₂ 𝔸 R a).mapHomologicalComplex _).obj K) n :=
    (𝔸.toSpace.saturated_res_iff (K := (twistComplex 𝒜 R a).obj K)).2 (saturated_twist.2 u)
  refine (hrank_congr _ _ ((model 𝔸 (space r) (twistRestrictFunctor₂ 𝔸 R a)).strict (model 𝔸 (space r) (twistRestrictFunctor₂ 𝔸 R b)) _ i) n j).trans ((hrank_Q _ (s u) (s v) j).trans ?_)
  refine .trans ?_ (congrArg erank (NatTrans.app_homology (actNat 𝒜 R (n • 𝔸.h + a) (n • 𝔸.h + b) x) (K.sc j))).symm
  rw [imageLength_epi_comp, imageLength_comp_mono]; rfl

theorem hrank_mul (a b x) (n j : ℤ) : (hrank (mul a b x X).hom n j).toReal = rank ((coh j X).act (n • 𝔸.h + a) (n • 𝔸.h + b) x) := by
  let V := Ordinary.operation 𝔸 R []
  have e : (V.rows j).obj X.obj ≅ (((𝔸.cech R).obj X.obj.cx).homology j).map (toQuot R) := (V.rows j).mapIso X.obj.complexIso ≪≫
    (Localization.fac (W := GenericFibreTheory.Rational.weak 𝔸 R) (V.F ⋙ sections 𝔸 R j) (fun _ _ f h => isIso_sections j _ (V.weak f h)) (𝔸.Q R)).app X.obj.cx
  rw [hrank_model (X.obj.complexIso ≪≫ asIso ((𝔸.Q R).map ((𝔸.toCech R).app _))) rfl rfl (𝔸.saturated_cech _ _) (𝔸.saturated_cech _ _)]
  generalize n • 𝔸.h + a = a, n • 𝔸.h + b = b
  refine (rank_eq_erank ((coh j X).act a b x) _ ?_).symm
  exact Arrow.isoMk ((GrMod.eval 𝒜 _ a).mapIso e) ((GrMod.eval 𝒜 _ b).mapIso e) (e.hom.comm a b x).symm

theorem rank_model (i : X.obj ≅ (𝔸.Q R).obj K) {a b} (u : 𝔸.Saturated K a) (v : 𝔸.Saturated K b) (x j) :
    rank ((coh j X).act a b x) = (erank ((K.homology j).act a b x)).toReal := by
  have e (a : G) : (0 : ℤ) • 𝔸.h + a = a := by simp
  rw [← hrank_model i (e a) (e b) u v, hrank_mul, e, e]

theorem erank_act {M N : GrMod 𝒜 (ModuleCat.{0} R)} (e : M ≅ N) (a b x) : erank (M.act a b x) = erank (N.act a b x) := by
  rw [← imageLength_comp_mono _ (e.hom.app b), e.hom.comm, imageLength_epi_comp]

theorem rank_tw (g a b x j) : rank ((coh j ((tw g).obj X)).act a b x) = rank ((coh j X).act (a + g) (b + g) x) := by
  have i := X.obj.complexIso ≪≫ asIso ((𝔸.Q R).map ((𝔸.toCech R).app _))
  rw [rank_model i (𝔸.saturated_cech _ _) (𝔸.saturated_cech _ _),
    rank_model (X := (tw g).obj X) ((Model.twist g).on i) (saturated_twist.2 (𝔸.saturated_cech _ _)) (saturated_twist.2 (𝔸.saturated_cech _ _))]
  exact congrArg _ (erank_act ((((𝔸.cech R).obj X.obj.cx).sc j).mapHomologyIso (GrMod.twistF 𝒜 _ g)) a b x)

theorem rank_shift (n : ℤ) (a b x j) : rank ((coh j (X⟦n⟧)).act a b x) = rank ((coh (j + n) X).act a b x) := by
  have e (a : G) : (0 : ℤ) • 𝔸.h + a = a := by simp
  rw [← e a, ← e b, ← hrank_mul, ← hrank_mul, ← hrank_shift]
  let τ := deriveMap 𝔸 (space r) (twistRestrictMul 𝔸 R a b x)
  have i : (X⟦n⟧).obj ≅ X.obj⟦n⟧ := FinPart.shiftIso ..
  exact congrArg _ ((hrank_congr (Functor.mapIso _ i) (Functor.mapIso _ i) (τ.naturality i.hom).symm 0 j).trans
    (hrank_congr ((Functor.commShiftIso _ n).app _) ((Functor.commShiftIso _ n).app _) (NatTrans.shift_app_comm τ n X.obj).symm 0 j))

theorem koszul_twists {Q : 𝔸.Mod R → Prop} (c : IsTriClass Q) {g n} {M : ℕ → 𝔸.Mod R} (k : IsKoszul g n M) (a : G)
    (l : ∀ j < n, Q ((tw (a + j • g)).obj (M 0))) (j : ℤ) : Q ((tw (a + j • g)).obj (M 0)) := by
  induction n generalizing M a j with
  | zero => exact c.zero (Functor.map_isZero _ (k.1 0 le_rfl))
  | succ n ih =>
    replace ih := ih k.tail (a + g) fun j _ => c.ext₃ (k.ext (by abel)) (l j (by omega)) (by convert l (j + 1) (by omega) using 3; module)
    induction j with
    | zero => convert l 0 n.succ_pos using 3; simp
    | succ j i => exact c.ext₂ (k.ext (by module)) i (by convert ih j using 3; module)
    | pred j i => exact c.ext₁ (k.ext (by module)) i (by convert ih (-j - 1) using 3; module)

variable [Module ℝ G] (A : Ample 𝔸)

theorem all_twists {Q : 𝔸.Mod R → Prop} (c : IsTriClass Q) (l : ∀ g ∈ A.nef, (2⁻¹ : ℝ) • 𝔸.h - g ∈ A.nef → Q ((tw g).obj X)) (a) : Q ((tw a).obj X) := by
  obtain ⟨⟨p, u⟩, q, v⟩ := And.intro (A.absorbs (-a)) (A.absorbs a)
  replace u := A.mono u (le_max_left p q); replace v := A.mono v (le_max_right p q)
  generalize max p q = p at u v
  obtain ⟨m, pos, big⟩ := ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * r * p))).exists
  obtain ⟨t, ht, e⟩ : ∃ t ≥ (0 : ℝ), m * t = 2⁻¹ := ⟨2⁻¹ / m, by positivity, by field_simp⟩
  replace u := A.nef.smul_mem ht u; replace v := A.nef.smul_mem ht v
  obtain ⟨M, rfl, k⟩ := A.koszul u X
  obtain ⟨N, n, k'⟩ := A.koszul v (M 0)
  convert koszul_twists c k (-(m : ℤ) • t • (p • 𝔸.h - a)) (fun i x => ?_) m using 3
  · linear_combination (norm := module) -e • (2 • a)
  convert n ▸ koszul_twists c k' (i • t • (p • 𝔸.h - -a)) (fun j y => n ▸ l _ (add_mem (nsmul_mem u i) (nsmul_mem v j)) ?_) (-m) using 3
  · exact add_comm ..
  have w {i} (x : i < r + 1) : (0 : ℝ) ≤ r - i := sub_nonneg.2 (mod_cast Nat.lt_succ_iff.1 x)
  convert add_mem (add_mem (A.nef.smul_mem (w x) u) (A.nef.smul_mem (w y) v)) (A.nef.smul_mem (mul_nonneg (sub_nonneg.2 big) ht) A.mem) using 1
  rw [← e]; module

namespace Narrow
variable {h : G} (N : Narrow 𝒜 h)

def IsThickComplex (X : 𝔸.Mod R) : Prop := ∀ j, N.IsThick (coh j X)

def thinLen (X : 𝔸.Mod R) (j : ℤ) (a : G) : ℝ := len ((coh j X).obj a) - N.thickLength (coh j X) a

theorem thinLen_nonneg (X : 𝔸.Mod R) (j a) : 0 ≤ N.thinLen X j a := sub_nonneg.2 (N.thickLength_le ..)

theorem isThickCx_iff : N.IsThickComplex X ↔ ∀ a j, ∀ᶠ t : ℝ in cocountable, N.thinLen X j (a + t • h) = 0 := by
  simp only [IsThickComplex, isThick_iff, thinLen, sub_eq_zero, eq_comm (a := N.thickLength _ _)]; exact forall_comm

theorem thinLen_tw (g j a) : N.thinLen ((tw g).obj X) j a = N.thinLen X j (a + g) := by
  have (δ : ℝ) s : rank ((coh j ((tw g).obj X)).act a (a + δ • h) s) = rank ((coh j X).act (a + g) (a + g + δ • h) s) := by rw [rank_tw, add_right_comm]
  simp only [thinLen, thickLength, this]
  rw [len_coh, len_coh]; exact congr(ENNReal.toReal $(cohomologyLength_twist₂ ..) - _)

theorem thin_exact {C : Type*} [Category C] [Abelian C] [SemiLength C] {T : ShortComplex (GrMod 𝒜 C)} (e : T.Exact) (a : G) :
    ∀ᶠ t : ℝ in cocountable, letI f (M : GrMod 𝒜 C) := len (M.obj (a + t • h)) - N.thickLength M (a + t • h); f T.X₂ ≤ f T.X₁ + f T.X₃ := by
  have := e.epi_kernelLift
  have u : Short _ _ _ := ⟨_, _, _, shortExact_kernel (kernel.lift T.g T.f T.zero)⟩
  have v := Short.of_mono (kernel.ι T.g)
  have w := Short.of_mono (Abelian.factorThruCoimage T.g)
  filter_upwards [N.thickLength_add a u, N.thickLength_add a v, N.thickLength_add a w] with t x y z
  generalize a + t • h = a at *
  linarith [len_short u a, len_short v a, len_short w a, N.thickLength_le (kernel (kernel.lift T.g T.f T.zero)) a,
    N.thickLength_le (cokernel (Abelian.factorThruCoimage T.g)) a]

theorem triClass_line {l : Filter ℝ} (le : l ≤ cocountable) (a : G) : IsTriClass fun X : 𝔸.Mod R => ∀ j, ∀ᶠ t in l, N.thinLen X j (a + t • h) = 0 where
  zero z j := .of_forall fun _ => (N.thinLen_nonneg ..).antisymm' <| by
    rw [thinLen, len_coh, Large.isZero_iff.1 (FinPart.isZero_iff.1 z)]; simpa using N.thickLength_nonneg ..
  shift {X} n k j := (k (j + n)).mono fun t => Eq.trans <| by
    simp only [thinLen, thickLength, rank_shift]
    rw [len_coh, len_coh, ← cohomologyLength_shift₂, cohomologyLength_congr₂ (show (X⟦n⟧).obj ≅ X.obj⟦n⟧ from FinPart.shiftIso ..)]
  ext₂ := fun ⟨_, _, _, t⟩ x z j => by
    filter_upwards [x j, z j, le (N.thin_exact ((Ordinary.spaces 𝔸 R [] j).map_distinguished_exact _ t) a)] with t x z y
    exact (N.thinLen_nonneg ..).antisymm' (le_trans y (add_nonpos x.le z.le))

theorem triClass : IsTriClass (N.IsThickComplex (𝔸 := 𝔸) (R := R)) :=
  have c := N.triClass_line (𝔸 := 𝔸) (R := R) le_rfl
  ⟨fun z => N.isThickCx_iff.2 fun a => (c a).zero z, fun n k => N.isThickCx_iff.2 fun a => (c a).shift n (N.isThickCx_iff.1 k a),
    fun t x z => N.isThickCx_iff.2 fun a => (c a).ext₂ t (N.isThickCx_iff.1 x a) (N.isThickCx_iff.1 z a)⟩

variable {N} in
theorem IsThickComplex.tw (k : N.IsThickComplex X) (g) : N.IsThickComplex ((tw g).obj X) :=
  N.isThickCx_iff.2 fun a j => (N.isThickCx_iff.1 k (a + g) j).mono fun t e => by rwa [thinLen_tw, add_right_comm]

theorem of_small (l : ∀ g ∈ A.nef, (2⁻¹ : ℝ) • 𝔸.h - g ∈ A.nef → ∀ j, ∀ᶠ t : ℝ in cocountable, t ∈ Set.Ioo 0 2⁻¹ → N.thinLen X j (g + t • h) = 0) :
    N.IsThickComplex X := N.isThickCx_iff.2 fun a j => by
  have k (q : ℚ) := all_twists A (X := X) (N.triClass_line (inf_le_left (b := 𝓟 (.Ioo 0 2⁻¹))) 0)
    (by simpa only [eventually_inf_principal, thinLen_tw, zero_add, add_comm (_ • h)] using l) (a + (q : ℝ) • h) j
  simp only [eventually_inf_principal, thinLen_tw] at k
  have m (q : ℚ) : Tendsto (fun t : ℝ => t - q) cocountable cocountable := fun _ m => mem_cocountable.2 ((mem_cocountable.1 m).preimage sub_left_injective)
  filter_upwards [eventually_countable_forall.2 fun q => (m q).eventually (k q)] with t k
  obtain ⟨q, u, v⟩ := exists_rat_btwn (show t - 2⁻¹ < t by norm_num)
  convert k q ⟨by linarith, by linarith⟩ using 2; module

end Narrow
end FormsAsCovers.Language.Thick
