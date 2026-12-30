import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.FiniteTestThickComplexes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.AlmostRegularComplex
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.DirectImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.BaseChange
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HodgeBound.ThetaVerticalPoles
import Gln.GaussianModel.FormsAsCovers.PresentedModules.ThickComplexes.Cuts

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Link
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology Finset Ranks Grand.GradedComplexes GenericFibreTheory.Rational Generic
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests.Space (polar)
open FormsAsCovers.Tests.Filtration (of_mem)
open FormsAsCovers.Shear (tw sec)
open Language.Thick (coh len_coh)
open Transport.Frame (irreg)
open Hodge (thinOf)

section
variable {G B S G' B' S' : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G' → S'} [GradedRing 𝒜'] {r r' : ℕ} {𝔸 : Axes 𝒜 r} {𝔸' : Axes 𝒜' r'}
  {R : Type} [Ring R] [BigLength R] {X : 𝔸.Mod R}

open Far.Line Grand FormsAsCovers.Rate.Fast CochainComplex in
theorem kills_image (f : AxesMap 𝔸' 𝔸) {y : Form 𝒜'} {z : Form 𝒜} (deg : f.deg y.g = z.g) (ring : f.ring y.x = z.x) (k : Kills z (𝟙 X.obj)) :
    Kills y (𝟙 (Far.Line.direct f X).obj) := by
  obtain ⟨_, _, _, c⟩ := z
  dsimp only at deg ring
  subst deg ring
  obtain ⟨⟨F, η, i⟩, K, m⟩ := And.intro (exists_direct R f) (exists_models X)
  have u := Strict.toTwist (x := ⟨_, Subring.mem_center_iff.2 fun z => (c z).symm⟩) (a := f.deg y.g) m.1.some
  have v := Strict.toTwist (x := y.cen) (a := y.g) (models_direct f m).1.some
  have zero {w : K ⟶ (twistComplex 𝒜 R (f.deg y.g)).obj K} (z : (𝔸.Q R).map w = 0) : (𝔸'.Q R).map ((f.restrictComplex₂ R).map w) = 0 :=
    have := i _ (m.tw (f.deg y.g)).2
    ((cancel_mono (η.app _)).1 ((η.naturality w).trans (.trans (congrArg (_ ≫ F.map ·) (z.trans (Functor.map_zero ..).symm)) (η.naturality 0).symm))).trans (Functor.map_zero ..)
  replace u := zero_comp.symm.trans ((((Category.id_comp _).symm.trans k).symm =≫ _).trans u)
  refine (Category.id_comp _).trans (zero_of_comp_mono _ (v.trans (.trans (congrArg _ ?_) comp_zero)))
  refine .trans ?_ ((zero (zero_of_epi_comp _ u.symm) =≫ (𝔸'.Q R).map ((NatIso.mapHomologicalComplex (resTwist R f y.g) _).hom.app K)).trans zero_comp)
  refine .trans (congrArg _ (HomologicalComplex.hom_ext _ _ fun n => GrMod.hom_ext fun g => ?_)) (Functor.map_comp ..)
  exact ((K.X n).restrict_act (a := g) (b := g + y.g) _ _ f.mem (by simpa using y.mem)).trans
    (((K.X n).act_comp (a := f.deg g) (b := f.deg g + f.deg y.g) (by simpa using f.mem _ _ y.mem) _ 1).trans (congrArg _ (one_mul _))).symm

theorem loss_twist (a g s) : loss 𝔸.h g s ((tw 𝔸 R a).obj X) = ‖Descent.cone (Thick.mul a (g + a) s X)‖ := by
  rw [← size_polar, size_eq_sum, loss_eq_sum]
  refine sum_congr rfl fun n _ => (lossAt_tw ..).trans ((hasSum_row ..).unique ?_)
  convert hasSum_row (Descent.cone (Thick.mul a (g + a) s X)) _ using 2
  have e (a : G) : (0 : ℤ) • 𝔸.h + a = a := by simp
  simp only [len_coh, Thick.homologyLength_cone_eq_sub_hrank, Thick.hrank_mul, Thick.hl_down_obj_eq]
  rw [e, e, show (n • (space r).h) • 𝔸.h = n • 𝔸.h by simp, add_assoc (n • 𝔸.h)]

end

variable {P P' R : Type} [Divisors P] [Divisors P'] {d d' : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'} {Y : X.Over} {Y' : X'.Over} {ρ : P' → P}
  {H : (convex P).Convex} {H' : (convex P').Convex} [Ring R] [BigLength R] {z W h g : Deg H} {p a : Deg H'} {θ η : ℝ}

theorem has_of_away [NeZero d] {E : (Y.all.axes H).Mod R} (k : IsAway Y z E) (kill : Kills ((Y.all.cox H).form W) (𝟙 E.obj)) : (Generic.kind Y z W).Has (polar H) E := by
  refine ⟨tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (thin_nonneg ..), fun ε pos => ?_⟩, by rintro _ rfl; exact ObjectProperty.hom_ext _ (kills_id.1 kill),
    by rintro _ rfl; exact @isIso_of_reflects_iso _ _ _ _ _ _ _ (ObjectProperty.ι _) k.2 _⟩
  obtain ⟨η, pη, lt⟩ := exists_pos_mul_lt pos ((1 + cost d 1) * cost d 1 * 3)
  obtain ⟨t, small, i⟩ := ((mem_cocountable.1 (k.1.small 0 pη)).dense_compl ℝ).exists_between one_pos
  obtain ⟨δ, m, small⟩ := (of_not_not small) (1 / 2) one_half_pos
  have nef := (Y.all.rich H).mem
  have dom {x y : ℝ} (l : |x| ≤ y) : Dom (Y.all.rich H) (y • polar H) (x • polar H) :=
    ⟨add_smul y x (polar H) ▸ (Y.all.rich H).nef.smul_mem (by linarith [neg_abs_le x]) nef, sub_smul y x (polar H) ▸ (Y.all.rich H).nef.smul_mem (by linarith [le_abs_self x]) nef⟩
  have c := cost_twist_constant_pos d 1
  have key : thinOf (polar H) δ E ≤ cost d 1 * (3 * η) := thin_le_of (by positivity) <| by
    rintro _ ⟨g, s, mem, unit, rfl⟩ o
    have v := Tests.Filtration.value_mem o
    have e := Tests.Filtration.of_value o
    rw [Tests.Filtration.value_of mem] at v e
    rw [← (isSize_loss ..).iso (Tests.Mods.twAdd (a := (t - δ) • polar H) E rfl ≪≫ Tests.Mods.twZero _ (add_neg_cancel _))]
    refine (loss_tw nef (dom (x := t - δ) (y := 1) (abs_le.2 ⟨by linarith [i.1, m.2], by linarith [i.2, m.1]⟩)).neg ..).trans (mul_le_mul_of_nonneg_left ((loss_twist ..).trans_le ?_) c.le)
    have := small _ ⟨s, ⟨v, unit⟩, e⟩
    rw [zero_add, zero_add] at this
    rwa [← add_smul, add_sub_cancel]
  filter_upwards [Ioc_mem_nhdsGT m.1] with θ o
  refine (Hodge.thin_le_thinOf nef (dom ((abs_of_pos o.1).trans_le o.2)) m.2.le E).trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left key (by positivity)) (by linarith))

variable (Y Y' ρ) in
structure Proper where
  isPull : IsPull (P := P) (· ∘ ρ)
  ring : Y.Ring →+* Y'.Ring
  mem {u s} : s ∈ Y.all.sec u → ring s ∈ Y'.all.sec (u ∘ ρ)
  proper {H : _} {H' : _} (m : H.1 ∘ ρ ∈ Deg H') : Tests.Filtration.Map.IsProper (⟨isPull.deg m, ring, mem⟩ : Y.all.Map Y'.all H H')

namespace Proper

open Grand.Variety GaussianFoundations.Laurent in
def of {F : Type} [OpField F] [Consts Y'.K F] [HasPoints Y'.K F] {f : X.Hom X' (· ∘ ρ)} {c : Change X.k X.F Y'.K F} (e : f.Extends c Y'.change) : Proper (X := X) ⟨Y'.K, F, c⟩ Y' ρ :=
  ⟨f.isPull, e.ring, e.mem_sec, e.isProper⟩

open Diagonal.PartialClassEmbedding in
def ground (f : X.Hom X' (· ∘ ρ)) (Y : X'.Over) : Proper X.self Y ρ := by
  refine ⟨f.isPull, (f.same Y).ring.comp (Diagonal.PartialClassEmbedding.ground (f.under Y)), fun m => (f.same Y).mem_sec (Diagonal.PartialClassEmbedding.ground_mem _ m), fun {H H'} dom => ?_⟩
  obtain ⟨⟨y, chart, h⟩, n, l⟩ := And.intro (exists_ground (f.under Y) H.2) (Tests.Space.eventually_convex (-((d + 1) • ⟨_, dom⟩ : Deg H'))).exists
  choose _ z m e using h
  refine ⟨fun x => (f.same Y).central ⟨_, (isProper_ground (f.under Y) H).central x⟩, n, fun i => ⟨z i, Subring.mem_center_iff.2 fun a =>
    (GaussianFoundations.Laurent.UltraPower.map _ (f.under Y).change.hom).injective.comp_left (show Diagonal.PartialClassEmbedding.ground (f.under Y) _ = Diagonal.PartialClassEmbedding.ground (f.under Y) _ by
      simp only [map_mul, e, Subring.mem_center_iff.1 (y i).2])⟩, m, fun s k => ((f.same Y).exists_sum chart l (Y.sec_le (neg_add_cancel_right ..).ge k)).imp fun b ⟨o, q⟩ =>
    ⟨fun i => Y.sec_le (le_of_eq ?_) (o i), .trans (sum_congr rfl fun i _ => (congrArg (_ * (f.same Y).ring ·) (e i)).trans (Subring.mem_center_iff.1 ((f.same Y).central _) _)) q⟩⟩
  change n • H'.1 + -((d + 1) • H.1 ∘ ρ) + d • H.1 ∘ ρ = n • H'.1 - H.1 ∘ ρ; module

variable (e : Proper Y Y' ρ) (m : H.1 ∘ ρ ∈ Deg H') (E : (Y'.all.axes H').Mod R)

abbrev deg : Deg H →ₗ[ℝ] Deg H' := e.isPull.deg m

abbrev map : Y.all.Map Y'.all H H' := ⟨e.isPull.deg m, e.ring, e.mem⟩

abbrev cx : (Y.all.axes H).Mod R := Far.Line.direct (e.proper m).axes E

theorem eulerChar_directImage (a) : (e.cx m E).obj.chi a = E.obj.chi (e.deg m a) := Far.Line.chi_direct ..

theorem irregularity_directImage (a) : irreg (e.cx m E) a = irreg E (e.deg m a) := congrArg₂ (· - ·) (Far.Line.row_direct ..) (Far.Line.len_direct ..)

theorem map_form (p : 0 ≤ g.1) : (e.map m).alg ((Y.all.cox H).form g).x = ((Y'.all.cox H').form (e.deg m g)).x :=
  (congrArg _ (ite_eq_left p)).trans (((e.map m).alg_of (g := g) (Y.all.one p)).trans ((congrArg _ (map_one _)).trans (ite_eq_left (show 0 ≤ (e.deg m g).1 from fun x => p (ρ x))).symm))

theorem lossAt_directImage (a) {x} (k : x ∈ Y.all.deg H g) : lossAt a (a + g) x (e.cx m E) = lossAt (e.deg m a) (e.deg m a + e.deg m g) ((e.map m).alg x) E :=
  Far.Line.lossAt_direct _ (by rwa [add_sub_cancel_left]) E

theorem size_directImage_le (c : IsConvex h.1) : size h (e.cx m E) ≤ (d + 1) * cost d' d * size (e.deg m h) E := by
  have nef : e.deg m h ∈ (Y'.all.rich H').nef := e.isPull.convex c
  rw [size_eq_sum, mul_assoc]
  refine (sum_le_card_nsmul _ _ _ fun n i => ?_).trans_eq (by rw [card_range, nsmul_eq_mul, Nat.cast_succ])
  rw [Far.Line.row_direct, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
  exact row_le nef (((Dom.refl nef).smul n.cast_nonneg).of_le nef (Nat.cast_le.2 (mem_range_succ_iff.1 i))) E

theorem thinOf_directImage_le (c : IsConvex h.1) : thinOf h θ (e.cx m E) ≤ (d + 1) * cost d' d * thinOf (e.deg m h) θ E := by
  have nef : e.deg m h ∈ (Y'.all.rich H').nef := e.isPull.convex c
  have := cost_twist_constant_pos d' d
  refine thin_le_of (mul_nonneg (by positivity) (thin_nonneg ..)) ?_
  rintro _ ⟨g, s, k, unit, rfl⟩ o
  rw [loss_eq_sum, mul_assoc]
  refine (sum_le_card_nsmul _ _ _ fun n i => ?_).trans_eq (by rw [card_range, nsmul_eq_mul, Nat.cast_succ])
  rw [e.lossAt_directImage m E _ o, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
  exact (cost_lossAt_le_const_mul_loss nef (((Dom.refl nef).smul n.cast_nonneg).of_le nef (Nat.cast_le.2 (mem_range_succ_iff.1 i))) ..).trans
    (mul_le_mul_of_nonneg_left (loss_le_thin (U := injective Y' H') ⟨e.deg m g, _, e.mem k, unit.map _, ((e.map m).alg_of k).symm⟩ ((e.map m).alg_mem _ _ o)) this.le)

variable {E}

theorem kills_directImage (p : 0 ≤ g.1) : Kills ((Y'.all.cox H').form (e.deg m g)) (𝟙 E.obj) → Kills ((Y.all.cox H).form g) (𝟙 (e.cx m E).obj) := kills_image _ rfl (e.map_form m p)

variable (d d') in
def price : ℝ := (d + 1) * cost d' d * (cost d' 1 * ((1 + cost d' 1) * cost d' 1))

theorem price_directImageConstant_pos : 0 < price d d' := by have := cost_twist_constant_pos d' d; have := cost_twist_constant_pos d' 1; unfold price; positivity

theorem gauge_directImage_le (c : IsConvex h.1) (nef : IsConvex p.1) (x : Dom (Y'.all.rich H') p (e.deg m h)) (y : Dom (Y'.all.rich H') p a) (o : θ ∈ Set.Icc 0 (1 / 2)) :
    thinOf h θ (e.cx m ((tw _ R a).obj E)) + θ * size h (e.cx m ((tw _ R a).obj E)) ≤ price d d' * (thinOf p θ E + θ * size p E) := by
  have := cost_twist_constant_pos d' d; have one := cost_twist_constant_pos d' 1; have pos := o.1
  have x' : Dom (Y'.all.rich H') ((1 : ℝ) • p) (e.deg m h) := by rwa [one_smul]
  rw [← one_smul ℝ p] at y
  grw [e.thinOf_directImage_le m _ c, e.size_directImage_le m _ c, thinOf, thin_le nef x', Hodge.thin_le_thinOf nef (x.smul pos) o.2, thinOf, thin_tw nef y, size_le nef x', size_tw nef y]
  have := size_nonneg p E
  rw [price]
  linarith [show 0 ≤ θ * (d + 1) * cost d' d * cost d' 1 ^ 3 * size p E by positivity]

theorem has_cx (pz : 0 ≤ z.1) (pW : 0 ≤ W.1) (c : IsConvex h.1) (am : IsAmple (Y'.all.rich H') p) (k : (Generic.kind Y' (e.deg m z) (e.deg m W)).Has p E) :
    (Generic.kind Y z W).Has h (e.cx m E) := by
  have thick : Tendsto (thinOf (e.deg m h) · E) (𝓝[>] 0) (𝓝 0) := by
    refine (Far.Line.NarrowSectionsNearlyInvertibleOn.of_tendsto am ?_ (fun g n => ?_) k.thick).tendsto_thin ..
    · rintro _ ⟨g, s, m, u, rfl⟩ _ ⟨g', s', m', u', rfl⟩
      exact ⟨g + g', _, Y'.all.mul m m', u.mul u', Tests.Filtration.of_mul m m' rfl⟩
    obtain ⟨z, m, u⟩ := Y'.exists_central (U := g.1) n
    exact ⟨_, ⟨g, _, m, u, rfl⟩, of_mem ..⟩
  refine ⟨squeeze_zero (fun _ => thin_nonneg ..) (fun _ => e.thinOf_directImage_le m E c) (by simpa only [mul_zero] using thick.const_mul ((d + 1) * cost d' d)), ?_, ?_⟩ <;> rintro _ rfl
  · exact ObjectProperty.hom_ext _ (kills_id.1 (e.kills_directImage m pW (kills_id.2 (congrArg (·.hom) (k.kill _ rfl)))))
  refine isIso_sec.2 fun a => (e.lossAt_directImage m E a ((Y.all.cox H).form z).mem).trans_le ?_
  rw [e.map_form m pz]
  exact isIso_sec.1 (k.unit _ rfl) _

theorem isNear_directImage [Algebra ℚ R] {M Z : GrMod (Y'.all.deg H') (Spaces R)} (u : Z ⟶ M) (v : Z ⟶ coh 0 E) {N : ℕ} (pz : 0 ≤ z.1) (has : (Generic.kind Y z W).Has h (e.cx m ((tw _ R a).obj E)))
    (unit : ∀ c, (Generic.kind Y' (e.deg m z) (e.deg m W)).Inverts (coh 0 E) c) (k : ∀ n ∈ Icc 1 N, letI c := e.deg m (n • h) + a; letI κ := Generic.kind Y' (e.deg m z) (e.deg m W)
      (κ.Inverts Z c ∧ κ.Inverts M c) ∧ isoError (u.app c) + isoError (v.app c) + irreg E c ≤ η) :
    IsNear (Generic.kind Y z W) h N ((e.map m).res (M.twist a)) (e.cx m ((tw _ R a).obj E)) η := by
  let F := GrMod.twistF (Y'.all.deg H') (Spaces R) a ⋙ GrMod.restrictF _ (e.map m).deg (e.map m).alg (e.map m).alg_mem
  have inv {M : GrMod (Y'.all.deg H') (Spaces R)} {c} (k : (Generic.kind Y' (e.deg m z) (e.deg m W)).Inverts M (e.deg m c + a)) : (Generic.kind Y z W).Inverts (F.obj M) c := by
    rintro _ rfl
    have key {b} (eq : b = e.deg m c + a - e.deg m z) : IsIso (M.act b (e.deg m c + a) ((e.map m).alg ((Y.all.cox H).form z).x)) := by
      rw [eq, e.map_form m pz]; exact k _ rfl
    exact (congrArg IsIso ((M.twist a).restrict_act (a := c - z) (b := c) _ _ (e.map m).alg_mem (by rw [sub_sub_cancel]; exact ((Y.all.cox H).form z).mem))).mpr
      (key (b := e.deg m (c - z) + a) (by rw [map_sub]; abel))
  have nn (c) := And.intro (isoError_nonneg (u.app c)) (And.intro (isoError_nonneg (v.app c)) (Frame.irreg_nonneg E c))
  refine ⟨has, NearCommonModule.iso (V := F.obj (coh 0 E)) ((Far.Line.coh_direct _ 0 _).some ≪≫ (GrMod.restrictF _ _ _ (e.map m).alg_mem).mapIso (Rate.Fast.rows_tw 0 a E).some).symm
    ⟨F.obj Z, F.map u, F.map v, fun n o => ⟨⟨inv (k n o).1.1, inv (k n o).1.2, inv (unit _)⟩, ?_⟩⟩, fun n o => ?_⟩
  all_goals have l := (k n o).2; obtain ⟨_, _, _⟩ := nn (e.deg m (n • h) + a)
  · exact ⟨show isoError (u.app (e.deg m (n • h) + a)) ≤ _ by linarith, show isoError (v.app (e.deg m (n • h) + a)) ≤ _ by linarith⟩
  rw [e.irregularity_directImage, show irreg ((tw _ R a).obj E) (e.deg m (n • h)) = irreg E (e.deg m (n • h) + a) from
    congrArg₂ (· - ·) (Tests.Mods.row_tw ..) (len_congr ((GrMod.eval _ _ _).mapIso (Rate.Fast.rows_tw 0 a E).some))]
  linarith

end Proper
end FormsAsCovers.Summit.Robustness.Link
