import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.WideRounding

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.RegularPairs
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset Filter Topology Tests.Filtration Robustness.Ranks GenericFibreTheory.Rational
open Language.Thick (coh)
open Transport.Frame (irreg rowModuleFunctor rowsOf)
open FormsAsCovers.Rate.Fast (HasRows toSpaces len_toSpaces rank_toSpaces)
open Far.Line (IsNear)
open FormsAsCovers.Shear (tw)

section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}
  {R R' : Type} [Ring R] [BigLength R] [Ring R'] [BigLength R'] {M M' : GrMod 𝒜 (ModuleCat.{0} R)} {N N' N'' : GrMod 𝒜 (Spaces R)}

abbrev sp (f : HasRows M) : GrMod 𝒜 (Spaces R) := toSpaces.obj ⟨M, f⟩

abbrev spMap (f : HasRows M) (g : HasRows M') (u : M ⟶ M') : sp f ⟶ sp g := toSpaces.map ⟨u⟩

theorem isoError_spMap (f : HasRows M) (g : HasRows M') (u a) :
    isoError ((spMap f g u).app a) = (elen (M.obj a)).toReal + (elen (M'.obj a)).toReal - 2 * (erank (u.app a)).toReal := by
  rw [isoError_eq, len_toSpaces, len_toSpaces, rank_toSpaces]

theorem rank_act_eq_toReal_erank (f : HasRows M) (a b s) : rank ((sp f).act a b s) = (erank (M.act a b s)).toReal := Language.Thick.rank_eq_erank _ _ (.refl _)

theorem hasRows_rowModule (N : GrMod 𝒜 (Spaces R)) : HasRows ((rowModuleFunctor R 𝒜).obj N) := fun _ => (Frame.length_gradedPoints_obj ..).trans_ne ENNReal.ofReal_ne_top

def pointRowsModuleIso (N : GrMod 𝒜 (Spaces R)) : N ≅ sp (hasRows_rowModule N) :=
  Hom.isoMk' (fun a => ObjectProperty.isoMk _ ((Frame.pointsIso R).app _)) fun _ _ _ _ => ObjectProperty.hom_ext _ ((Frame.pointsIso R).hom.naturality _)

theorem isoError_iso (u : N ⟶ N') (e : N' ≅ N'') (a) : isoError ((u ≫ e.hom).app a) ≤ isoError (u.app a) :=
  have : IsIso (e.hom.app a) := ((GrMod.eval _ _ a).mapIso e).isIso_hom
  (isoError_comp_le _ (e.hom.app a)).trans_eq (by rw [isoError_of_isIso (e.hom.app a), add_zero])

theorem len_iso (e : N ≅ N') (a) : len (N.obj a) = len (N'.obj a) := len_congr ((GrMod.eval _ _ a).mapIso e)

theorem rank_iso (e : N ≅ N') (a b s) : rank (N.act a b s) = rank (N'.act a b s) := rank_congr ((GrMod.eval _ _ a).mapIso e) ((GrMod.eval _ _ b).mapIso e) (e.hom.comm ..).symm

variable (T : ModuleCat.{0} R ⥤ ModuleCat.{0} R') [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T] (keeps : ∀ V, elen (T.obj V) = elen V)
include keeps

theorem erank_map {V W} (f : V ⟶ W) : erank (T.map f) = erank f := by
  rw [← Abelian.image.fac f, T.map_comp, imageLength_comp_mono, imageLength_comp_mono, imageLength_of_epi, imageLength_of_epi, keeps]

theorem hasRows_map (f : HasRows M) : HasRows (M.map T) := fun a => (keeps _).trans_ne (f a)

abbrev change (N : GrMod 𝒜 (Spaces R)) := sp (hasRows_map T keeps (hasRows_rowModule N))

theorem nonempty_change {f : HasRows M} (e : sp f ≅ N) : Nonempty (sp (hasRows_map T keeps f) ≅ change T keeps N) := by
  let k : M.map (toQuot R) ≅ N.map (isFinite R).ι := (GrMod.mapCoefficientsFunctor 𝒜 (isFinite R).ι).mapIso e
  let u := spMap (hasRows_map T keeps f) (hasRows_map T keeps (hasRows_rowModule N)) ((GrMod.mapCoefficientsFunctor 𝒜 T).map (Frame.liftToModuleHom k.hom))
  have iso a : IsIso (u.app a) := by
    have : IsIso (k.hom.app a) := (GrMod.eval 𝒜 _ a).map_isIso k.hom
    have onto := Frame.length_cokernel_add_erank ((Frame.liftToModuleHom k.hom).app a)
    rw [Frame.null_liftToModuleHom, zero_add] at onto
    refine isoError_eq_zero_iff.1 ((isoError_spMap ..).trans ?_)
    erw [keeps, keeps, erank_map T keeps, onto, Frame.length_gradedPoints_obj, ENNReal.toReal_ofReal (len_nonneg _), ← len_iso e, len_toSpaces]; ring
  exact ⟨Hom.isoMk' (fun a => asIso (u.app a)) fun _ _ _ _ => u.comm ..⟩

open Tests.Limit in
theorem exists_change (E : 𝔸.Mod R) : ∃ E' : 𝔸.Mod R', ∀ j, Nonempty (coh j E' ≅ change T keeps (coh j E)) := by
  obtain ⟨K, ⟨i⟩, -⟩ := Rate.Fast.exists_models E
  obtain ⟨⟨L⟩, u, loc, iso⟩ := exists_isLocal (R := fun _ : Unit => R) 𝔸 ((HomotopyCategory.quotient ..).obj (piComplex fun _ => K))
  obtain ⟨u, rfl⟩ := (HomotopyCategory.quotient ..).map_surjective (Y := L) u
  have : IsIso ((𝔸.Q R).map ((mapFamCochainComplex (ev _ ())).map u)) := iso ()
  obtain ⟨K, m, sat⟩ : ∃ K, Rate.Fast.Models 𝔸 K E ∧ ∀ a, 𝔸.Saturated (((GrMod.mapCoefficientsFunctor 𝒜 T).mapHomologicalComplex _).obj K) a :=
    ⟨_, ⟨⟨i ≪≫ asIso ((𝔸.Q R).map ((mapFamCochainComplex (ev _ ())).map u))⟩, loc _⟩, loc (ev _ () ⋙ T)⟩
  have e j : (((GrMod.mapCoefficientsFunctor 𝒜 T).mapHomologicalComplex _).obj K).homology j ≅ (K.homology j).map T := (K.sc j).mapHomologyIso (GrMod.mapCoefficientsFunctor 𝒜 T)
  have hl {R : Type} [Ring R] [BigLength R] {K : GradedComplex 𝒜 R} (s : ∀ a, 𝔸.Saturated K a) (a j) : ((𝔸.Q R).obj K).hl a j = elen ((K.homology j).obj a) :=
    ((Diagonal.PartialClassEmbedding.shows_of s).hl a j).trans (objectLength_congr ((Serre.homologyIso (GrMod.eval 𝒜 _ a) j).app K))
  have same a := funext fun j => (hl sat a j).trans ((objectLength_congr ((GrMod.eval _ _ a).mapIso (e j))).trans ((keeps _).trans ((Large.cohomologyLength_congr₂ m.1.some a j).trans (hl m.2 a j)).symm))
  let E' : 𝔸.Mod R' := ⟨_, Grand.GradedComplexes.isFin_of_homologyLength_lt_top fun _ _ => same _ ▸ Large.esum_cohomologyLength_lt_top E.2 _⟩
  refine ⟨E', fun j => ?_⟩
  obtain ⟨⟨f, ⟨x⟩⟩, _, ⟨y⟩⟩ := And.intro (m.rows j) (Rate.Fast.Models.rows (X := E') ⟨⟨.refl _⟩, sat⟩ j)
  exact ⟨y ≪≫ toSpaces.mapIso (Y := ⟨_, hasRows_map T keeps f⟩) (ObjectProperty.isoMk _ (e j)) ≪≫ (nonempty_change T keeps x.symm).some⟩

omit keeps in
variable (𝔸) in
theorem near_twist [Module ℝ G] {A : Language.Rich 𝔸} {E : 𝔸.Mod R} {k k' g η} (n : IsNear N E k η A) (dom : ∀ c, Dom A k' c → Dom A k (c + g)) :
    IsNear (N.twist g) ((tw _ _ g).obj E) k' η A := by
  obtain ⟨⟨Z, u, v, b⟩, ⟨i⟩⟩ := And.intro n (Rate.Fast.rows_tw 0 g E)
  let T := GrMod.twistF 𝒜 (Spaces R) g
  exact ⟨_, T.map u, T.map v ≫ i.symm.hom, fun c d => le_trans (add_le_add_three le_rfl (isoError_iso (T.map v) i.symm c) (Frame.irreg_tw ..).le) (b _ (dom c d))⟩

end

theorem exists_near (r K : ℕ) [NeZero r] : ∃ N : ℕ, ∀ (l : Stage r) (𝔸) [Same l.𝔸 𝔸] (M : l.Mod) {m η}, 𝔸.h = l.h →
    (∀ c, Dom l.A ((N : ℝ) • l.h) c → len (M.obj c) ≤ m ∧ koszulHomologyLength₃ 𝔸 M c ≤ η) → ∃ Q : l.Cx, IsNear M Q ((K : ℝ) • l.h) (N * η) l.A ∧ ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ s, ∀ ε ≥ 0,
      (∀ c, Dom l.A ((N : ℝ) • l.h) c → len (M.obj c) ≤ rank (M.act c (c + θ • l.h) s) + ε) → loss l.h (θ • l.h) s Q ≤ cost r K * (N * (ε + θ * m)) := by
  obtain ⟨N, bare⟩ := (exists_bare r (2 * K)).exists
  refine ⟨N + K, fun l 𝔸 _ M m η e bound => ?_⟩
  have nef := l.ample.nef
  have mid : Dom l.A ((K : ℝ) • l.h) ((K : ℝ) • l.h) := .of_abs nef K.abs_cast.le
  have dom {c j} (d : Dom l.A ((K : ℝ) • l.h) c) (le : j ≤ N) : Dom l.A (((N + K : ℕ) : ℝ) • l.h) (c + j • l.h) :=
    (d.add (.of_abs nef (j.abs_cast.trans_le (Nat.cast_le.2 le)))).congr
  have win {c} (w : c ∈ l.window N) : Dom l.A (((N + K : ℕ) : ℝ) • l.h) (c + -((K : ℝ) • l.h)) :=
    (Dom.sub (h := N • l.h) (g := c) ⟨add_mem (nsmul_mem nef N) (by simpa using add_mem w.1 nef), w.2⟩ mid).congr
  obtain ⟨Q, q⟩ := bare l 𝔸 e (M.twist (-((K : ℝ) • l.h)))
  have m0 := (len_nonneg _).trans (bound _ (dom mid le_rfl)).1
  have η0 := koszulHomologyLength_nonneg₂.trans (bound _ (dom mid le_rfl)).2
  refine ⟨(tw _ _ ((K : ℝ) • l.h)).obj Q, ?_, fun θ mem s ε _ thick => ?_⟩
  · obtain ⟨⟨Z, u, v, k⟩, ⟨i⟩⟩ := And.intro q.near (Rate.Fast.rows_tw 0 ((K : ℝ) • l.h) Q)
    let T := GrMod.twistF l.𝒜 (Spaces l.c.R) ((K : ℝ) • l.h)
    refine IsNear.of_iso ⟨_, T.map u, T.map v ≫ i.symm.hom, fun c d => ?_⟩
      (Hom.isoMk' (fun c => castIso M (add_neg_cancel_right c _)) fun c d _ _ => Hom.cast_comm M (add_neg_cancel_right c _) (add_neg_cancel_right d _) rfl rfl rfl)
    obtain ⟨iso, k⟩ := k (c + (K : ℝ) • l.h) (add_comm _ c ▸ d.1) (by convert d.2 using 1; module)
    have twist {a g b} (e : a + g = b) : koszulHomologyLength₃ 𝔸 (M.twist g) a = koszulHomologyLength₃ 𝔸 M b := e ▸ Robustness.Hodge.koszulHomologyLength_twist
    grw [isoError_iso]
    change isoError (u.app _) + isoError (v.app _) + _ ≤ _
    grw [isoError_of_isIso (u.app _), Frame.irreg_tw, zero_add,
      k η fun n lt => ⟨(twist (add_comm ..)).trans_le (bound _ (dom mid.neg lt)).2, (twist (by module)).trans_le (bound _ (dom d lt.le)).2⟩, ← N.le_add_right]
  have := cost_twist_constant_pos r K; have := mem.1
  have ray (n k : ℕ) (p : n + 3 ≤ N) (q : k * θ ≤ 1) : Dom l.A (((N + K : ℕ) : ℝ) • l.h) ((n + 2) • l.h + k • θ • l.h + -((K : ℝ) • l.h)) :=
    ((Dom.of_abs nef (show |n + 2 + k * θ| ≤ N by rw [abs_of_nonneg (by positivity)]; rify at p; linarith)).sub mid).congr
  grw [loss_tw nef mid, q.loss_ray (η := ε) s (fun c => m - len (M.obj (c + -((K : ℝ) • l.h)))) mem.1 mem.2 ‹_› (.of_abs nef (abs_of_nonneg mem.1).le)
    (fun n o => (bound _ ((dom mid.neg (mem_Icc.1 o).2).congr rfl (add_comm ..))).1) fun n k p => ⟨fun q => ⟨sub_nonneg.2 (bound _ (ray n k p q)).1, (add_sub_cancel ..).le⟩, fun q => ?_⟩,
    ← N.le_add_right]
  have k := thick _ (ray n k p (le_trans (by gcongr; simp) q))
  rw [add_right_comm _ _ (θ • l.h)] at k
  change len (M.obj _) + _ ≤ rank (M.act _ _ s) + ε + _
  linarith

variable {P A A' R R' : Type} [Ring A] [Ring A'] {S : Tests.Space P} {d : ℕ} {F : Tests.Filtration S d A} {F' : Tests.Filtration S d A'} {H H' : S.Convex} [Ring R] [BigLength R]
  [Ring R'] [BigLength R'] {p : S.under H} {p' : S.under H'} {K K' η η' : ℝ} {M M' : GrMod (F.deg H) (ModuleCat.{0} R)} {χ : S.under H → ℝ}

variable (p K η M χ) in
def IsNearThickComplex₂ : Prop := ∃ (f : HasRows M) (E : (F.axes H).Mod R), IsNear (sp f) E (K • p) η (F.rich H) ∧
  Tendsto (fun θ : ℝ => loss p (θ • p) (F.of (θ • p) 1) E) (𝓝[>] 0) (𝓝 0) ∧ E.obj.chi = χ

theorem numbers_eq {E : (F.axes H).Mod R} {E' : (F'.axes H').Mod R'} {a a'} (e : ∀ j, len ((coh j E').obj a') = len ((coh j E).obj a)) :
    E'.obj.chi a' = E.obj.chi a ∧ irreg E' a' = irreg E a :=
  ⟨let ⟨_, u, v⟩ := ((Frame.chi_eq_sum E' a').and (Frame.chi_eq_sum E a)).exists; by simp only [u, v, e],
    (Frame.hasSum_irreg ..).unique (by simpa only [e] using Frame.hasSum_irreg E a)⟩

def resIso [F'.IsWhole] (φ : F'.Map F H' H) (f : HasRows M) : sp (M := φ.res M) (fun _ => f _) ≅ φ.res (sp f) := Hom.isoMk' (fun _ => .refl _) fun _ _ _ m =>
  (Category.comp_id _).trans (.trans (ObjectProperty.hom_ext _ (congrArg (toQuot R).map (M.restrict_act _ _ φ.alg_mem m)))
    (((sp f).restrict_act _ _ φ.alg_mem m).symm.trans (Category.id_comp _).symm))

namespace IsNearThickComplex₂

theorem mono (nef : p ∈ (F.rich H).nef) (l : K' ≤ K) (k : η ≤ η') : IsNearThickComplex₂ p K η M χ → IsNearThickComplex₂ p K' η' M χ
  | ⟨f, E, n, h⟩ => ⟨f, E, n.mono (fun _ d => d.of_le nef l) k, h⟩

theorem of_iso (e : M ≅ M') : IsNearThickComplex₂ p K η M χ → IsNearThickComplex₂ p K η M' χ
  | ⟨f, E, n, h⟩ => ⟨fun a => (objectLength_congr ((GrMod.eval _ _ a).mapIso e)).symm.trans_ne (f a), E, n.of_iso (toSpaces.mapIso (ObjectProperty.isoMk _ e)), h⟩

theorem twist (nef : p ∈ (F.rich H).nef) {t : ℝ} (l : K' + |t| ≤ K) : IsNearThickComplex₂ p K η M χ → IsNearThickComplex₂ p K' η (M.twist (t • p)) fun a => χ (a + t • p)
  | ⟨f, E, n, thick, e⟩ => ⟨fun _ => f _, (tw _ _ (t • p)).obj E, near_twist _ n fun _ c => ((c.add (.of_abs nef le_rfl)).congr (add_smul ..).symm rfl).of_le nef l,
    squeeze_zero (fun _ => loss_nonneg ..) (fun _ => loss_tw nef (.of_abs nef le_rfl) ..) (by simpa using thick.const_mul (cost d |t|)), by ext; simp [← e, Large.chi]⟩

theorem map (T : ModuleCat.{0} R ⥤ ModuleCat.{0} R') [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T] (keeps : ∀ V, elen (T.obj V) = elen V) :
    IsNearThickComplex₂ p K η M χ → IsNearThickComplex₂ p K η (M.map T) χ := by
  rintro ⟨f, E, ⟨Z, u, v, near⟩, thick, rfl⟩
  obtain ⟨E', e⟩ := exists_change T keeps E
  have lens (N : GrMod (F.deg H) _) a : len ((change T keeps N).obj a) = len (N.obj a) := by rw [len_iso (pointRowsModuleIso N), len_toSpaces, len_toSpaces]; exact congrArg _ (keeps _)
  have ranks {V W : Spaces R} (f : V ⟶ W) : (erank (T.map ((Frame.points R).map f.hom))).toReal = rank f := by
    rw [erank_map T keeps, Frame.erank_points, ENNReal.toReal_ofReal (rank_nonneg _)]
  have maps {N N' : GrMod (F.deg H) _} (u : N ⟶ N') : ∃ v : change T keeps N ⟶ change T keeps N', ∀ a, isoError (v.app a) = isoError (u.app a) :=
    ⟨spMap _ _ ((rowModuleFunctor R _ ⋙ GrMod.mapCoefficientsFunctor _ T).map u), fun a => by rw [isoError_eq, isoError_eq, lens, lens, rank_toSpaces, ← ranks (u.app a)]; rfl⟩
  have same a j := (len_iso (e j).some a).trans (lens ..)
  obtain ⟨⟨u, x⟩, v, y⟩ := And.intro (maps u) (maps v)
  refine ⟨hasRows_map T keeps f, E', IsNear.of_iso ⟨_, u, v ≫ (e 0).some.symm.hom, fun c d => ?_⟩ (nonempty_change T keeps (.refl _)).some.symm, thick.congr fun θ => ?_,
    funext fun a => (numbers_eq (same a)).1⟩
  · grw [isoError_iso, x, y, (numbers_eq (same c)).2, near c d]
  have acts j a b s : rank ((coh j E').act a b s) = rank ((coh j E).act a b s) := (rank_iso (e j).some ..).trans ((rank_act_eq_toReal_erank ..).trans (ranks _))
  simp only [loss_eq_sum]
  exact sum_congr rfl fun _ _ => (hasSum_lossAt ..).unique (by simpa only [isoError_eq, same, acts] using hasSum_lossAt _ _ _ E')

theorem res [F'.IsWhole] {φ : F'.Map F H' H} (proper : φ.IsProper) (val : ∀ a, (φ.deg a).1 = a.1) (eq : p'.1 = p.1) (pos : 0 ≤ p.1) :
    IsNearThickComplex₂ p K η M χ → IsNearThickComplex₂ p' K η (φ.res M) (χ ∘ φ.deg) := by
  rintro ⟨f, E, ⟨Z, u, v, near⟩, thick, rfl⟩
  obtain ⟨E', e⟩ : ∃ E' : (F'.axes H').Mod R, ∀ j, Nonempty (coh j E' ≅ φ.res (coh j E)) := ⟨_, (Far.Line.coh_direct proper.axes · E)⟩
  have same a j : len ((coh j E').obj a) = len ((coh j E).obj (φ.deg a)) := len_iso (e j).some a
  have deg (t : ℝ) : φ.deg (t • p') = t • p := Subtype.ext ((val _).trans (congrArg (t • ·) eq))
  let T := GrMod.restrictF (Spaces R) _ _ φ.alg_mem
  refine ⟨fun _ => f _, E', IsNear.of_iso ⟨_, T.map u, T.map v ≫ (e 0).some.symm.hom, fun c d => ?_⟩ (resIso φ f).symm,
    thick.congr' (eventually_mem_nhdsWithin.mono fun θ (z : 0 < θ) => ?_), funext fun a => (numbers_eq (same a)).1⟩
  · grw [isoError_iso, (numbers_eq (same c)).2]
    exact near _ (show K • p.1 + (φ.deg c).1 ∈ S.Convex ∧ K • p.1 - (φ.deg c).1 ∈ S.Convex by rw [val, ← eq]; exact d)
  have acts j (n : ℕ) : isoError ((coh j E').act (n • p') (n • p' + θ • p') (F'.of (θ • p') 1)) = isoError ((coh j E).act (n • p) (n • p + θ • p) (F.of (θ • p) 1)) := by
    rw [isoError_eq, isoError_eq, same, same, rank_iso (e j).some, GrMod.restrict_act _ _ _ _ (by simpa using of_mem ..),
      φ.alg_of (g := θ • p') (F'.one (smul_nonneg z.le (eq ▸ pos))), φ.ring.map_one]
    change _ - 2 * rank (X := (coh j E).obj _) (Y := (coh j E).obj _) _ = _
    rw [φ.deg.map_add, ← Nat.cast_smul_eq_nsmul ℝ, deg, deg, Nat.cast_smul_eq_nsmul]
  simp only [loss_eq_sum]
  exact sum_congr rfl fun n _ => (hasSum_lossAt ..).unique ((hasSum_lossAt _ _ _ E').congr_fun fun j => (acts j n).symm)

end IsNearThickComplex₂

variable (p K M) in
def IsFirm : Prop := ∀ ε > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ c, Dom (F.rich H) (K • p) c → (elen (M.obj c)).toReal ≤ (erank (M.act c (c + θ • p) (F.of (θ • p) 1))).toReal + ε

theorem exists_larger (d K : ℕ) [NeZero d] : ∃ (N : ℕ) (C : NNReal), ∀ {P A A' R : Type} [Ring A] [Ring A'] {S : Tests.Space P} {F : Tests.Filtration S d A} {F' : Tests.Filtration S d A'}
    [F'.IsWhole] {H} [Ring R] [Algebra ℚ R] [BigLength R] {ρ mem p η χ} {W : GrMod (F.deg H) (ModuleCat.{0} R)}, letI φ : F'.Map F H H := ⟨.id _, ρ, mem⟩
    (∀ {x : F'.Alg H}, (∀ y, Commute x y) → F'.value x ∈ Subring.center A') → Rate.Moves (F.deg H) .univ →
    φ.IsProper → IsAmple (F'.rich H) p → IsNearThickComplex₂ p (N + d + 1) η (φ.res W) χ → IsFirm p N W → ∃ χ, IsNearThickComplex₂ p K (C * η) W χ := by
  obtain ⟨N, near⟩ := exists_near d K
  refine ⟨N, N * (3 * 2 ^ (d + 1) * (d + 2)), fun {P A A' R _ _ S F F' _ H _ _ _ ρ mem p η χ W} central moves proper am ⟨f, E, n, _⟩ firm => ?_⟩
  obtain ⟨𝔸, _, rfl⟩ : ∃ 𝔸, Same (F'.axes H) 𝔸 ∧ 𝔸.h = p := ⟨am.axes, inferInstance, rfl⟩
  let φ : F'.Map F H H := ⟨.id _, ρ, mem⟩
  have wide : IsAmple (F.rich H) 𝔸.h := am
  have comm i y : Commute (φ.alg (𝔸.x i)) y := of_value (𝔸.mem i) ▸ proper.commute (x := ⟨_, central (𝔸.central i)⟩) (value_mem (𝔸.mem i)) y
  let 𝔹 := wide.axesOf (fun i => φ.alg (𝔸.x i)) (fun i => φ.alg_mem _ _ (𝔸.mem i)) comm
  have : Same (F.axes H) 𝔹 := IsAmple.same (𝔸' := 𝔹) wide fun j => Summit.Model.pow_mem_trans proper.axes.central ((F.axes H).central j) (proper.axes.noZero j) fun i =>
    (Same.left (𝔸 := F'.axes H) (𝔸' := 𝔸) i).imp fun _ m => by
      have := Ideal.mem_map_of_mem φ.alg m
      rwa [Ideal.map_span, ← Set.range_comp, RingHom.map_pow] at this
  have g : HasRows W := f
  replace n : IsNear (φ.res (sp g)) E _ η _ := n.of_iso (resIso φ g)
  obtain ⟨m, size⟩ : ∃ m, ∀ c, Dom (F'.rich H) ((N : ℝ) • 𝔸.h) c → len ((sp g).obj c) ≤ m := ⟨cost d N * size 𝔸.h E + 2 * η, fun c dom => by
    obtain ⟨Z, u, v, k⟩ := n.parts
    obtain ⟨a, b, -⟩ := k c (dom.of_le am.nef (by linarith [d.cast_nonneg (α := ℝ)]))
    rw [isoError_eq] at a b
    change len ((φ.res (sp g)).obj c) ≤ _
    linarith [rank_le_src (u.app c), rank_le_tgt (v.app c), (len_le_row 0 c E).trans (row_le am.nef dom E)]⟩
  obtain ⟨Q, q, loss⟩ := near ⟨⟨F.rich H, ⟨R⟩⟩, moves, 𝔸.h, wide, ∅, ∅, ∅⟩ 𝔹 (sp g) rfl fun c dom => ⟨size c dom,
    (Far.Line.flaw_eq_flaw_restrict (𝔹 := 𝔸) _ φ.alg_mem rfl fun _ => rfl).trans_le (n.koszulDefect_le_of_isNear 𝔸 fun j l =>
      (Dom.add (A := F'.rich H) dom (.of_abs am.nef (j.abs_cast.trans_le (Nat.cast_le.2 (Nat.le_of_lt_succ l))))).congr)⟩
  refine ⟨_, g, Q, q.mono (fun _ => id) (le_of_eq (by push_cast; ring)), Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_, rfl⟩
  obtain ⟨δ, z, l⟩ := exists_pos_mul_lt p (cost d K * N)
  filter_upwards [firm δ z, Icc_mem_nhdsGT one_pos, nhdsWithin_le_nhds
    (((by fun_prop : Continuous fun θ => cost d K * (N * (δ + θ * m))).tendsto' 0 _ (by ring)).eventually_le_const l)] with θ k mem l
  rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (loss_nonneg ..)]; exact (loss θ mem _ δ z.le (by simpa only [len_toSpaces, rank_act_eq_toReal_erank] using k)).trans l

end FormsAsCovers.Summit.Robustness.RegularPairs
