import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Limit.SaturatedFamilies
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.TwistSizes

noncomputable section
namespace FormsAsCovers.Tests.Limit
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes
open RamanujanBound.Descent (cone toCone tri_cone ext_cone coneCongr coneMap ext_comp nine)
open HomotopyCategory (quotient)
open Mods Filter Topology
open scoped ENNReal NNReal
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {I : Type} {R : I → Type} [∀ i, Ring (R i)] [∀ i, BigLength (R i)] {U : Ultrafilter I} {c : I → ℝ≥0}
  {E E₁ E₂ : ∀ i, 𝔸.Large (R i)} {N : ∀ L : Lim R U c, 𝔸.Large L.S}

theorem sees (X : FamCochainComplex 𝒜 R) : ∀ᶠ L in big R U c, ∀ a j, ∀ b ≠ ∞, (∀ᶠ i in U, c i * elen ((PartCohomology 𝒜 _ a j).obj ((mapFamCochainComplex (ev R i)).obj X)) ≤ b) →
    Tendsto (fun i => c i * elen ((PartCohomology 𝒜 _ a j).obj ((mapFamCochainComplex (ev R i)).obj X))) U (𝓝 (elen ((PartCohomology 𝒜 _ a j).obj ((mapFamCochainComplex L.Φ).obj X)))) := by
  let T (a : G) (j : ℤ) := (((GrMod.eval 𝒜 _ a).mapHomologicalComplex _).obj X).sc j
  have e {S : Type} [Ring S] [BigLength S] (F : Fam R ⥤ ModuleCat.{0} S) [F.Additive] [F.PreservesHomology] (a : G) (j : ℤ) :
    elen ((PartCohomology 𝒜 _ a j).obj ((mapFamCochainComplex F).obj X)) = elen (F.obj (T a j).homology) := objectLength_congr ((T a j).mapHomologyIso F)
  obtain ⟨κ, u⟩ := Cardinal.bddAbove_of_small (s := .range fun x : G × ℤ × I => Cardinal.mk ((T x.1 x.2.1).homology x.2.2))
  filter_upwards [(eventually_ge_atTop κ).comap Lim.κ] with L l a j b
  simp only [e]
  exact L.tendsto fun i => (u ⟨(a, j, i), rfl⟩).trans l

def Tends (E : ∀ i, 𝔸.Large (R i)) (N : ∀ L : Lim R U c, 𝔸.Large L.S) : Prop :=
  ∃ X, IsLocal 𝔸 X ∧ (∀ i, Nonempty ((value 𝔸 (ev R i)).obj X ≅ E i)) ∧ ∀ᶠ L in big R U c, Nonempty ((value 𝔸 L.Φ).obj X ≅ N L)

theorem IsLocal.tends {X : FamHomotopyCategory 𝒜 R} (l : IsLocal 𝔸 X) (e : ∀ i, (value 𝔸 (ev R i)).obj X ≅ E i) : Tends E fun L : Lim R U c => (value 𝔸 L.Φ).obj X :=
  ⟨X, l, fun i => ⟨e i⟩, .of_forall fun _ => ⟨.refl _⟩⟩

namespace Tends

theorem hl (h : Tends E N) : ∀ᶠ L in big R U c, ∀ a j, ∀ b ≠ ∞, (∀ᶠ i in U, c i * (E i).hl a j ≤ b) → Tendsto (fun i => c i * (E i).hl a j) U (𝓝 ((N L).hl a j)) := by
  obtain ⟨X, l, e, n⟩ := h
  filter_upwards [n, sees X.as] with L ⟨n⟩ s a j
  simpa only [fun i => (cohomologyLength_congr₂ (e i).some a j).symm.trans (cohomologyLength_of_saturated₂ (l (ev R i) a) j), (cohomologyLength_congr₂ n a j).symm.trans (cohomologyLength_of_saturated₂ (l L.Φ a) j)] using s a j

theorem isZero (h : Tends E N) (z : ∀ i, IsZero (E i)) : ∀ᶠ L in big R U c, IsZero (N L) :=
  h.hl.mono fun L t => Large.isZero_iff.2 fun a j => .symm (by simpa [Large.isZero_iff.1 (z _)] using t a j 0)

theorem ext (h : Tends E N) (t : ∀ i, IsExt (E₁ i) (E i) (E₂ i)) : ∃ N₁ N₂, Tends E₁ N₁ ∧ Tends E₂ N₂ ∧ ∀ᶠ L in big R U c, IsExt (N₁ L) (N L) (N₂ L) := by
  obtain ⟨X, l, e, n⟩ := h
  choose f g t using fun i => (t i).of_iso (.refl _) (e i).some.symm (E₂ i).complexIso
  choose K u s o w _ using fun i => exists_left_fraction (K := (mapFamCochainComplex (ev R i)).obj X.as) (g i)
  obtain ⟨P, v, p, k⟩ := exists_strict 𝔸 X u
  choose j k using k
  obtain ⟨T, q, d⟩ := IsTri.cocone (B := X) ((quotient ..).map (toPi u) ≫ v)
  refine ⟨_, _, IsLocal.tends (X := T) (localClass.ext₁ d.isExt l p) fun i => ?_, p.tends fun i => ((E₂ i).complexIso ≪≫ asIso ((𝔸.Q _).map (s i)) ≪≫ j i).symm,
    n.mono fun L n => (d.isExt.map (value 𝔸 L.Φ)).iso₂ n.some⟩
  have := ((t i).comp_iso ((𝔸.Q _).map (s i))).comp_iso (j i).hom
  exact ((d.map (value 𝔸 (ev R i))).cocone_unique (Eq.subst (motive := IsTri (f i)) ((w i =≫ (j i).hom).trans (k i).symm) this)).choose

theorem kills {y : Form 𝒜} (h : Tends E N) (k : ∀ i, Kills y (𝟙 (E i))) : ∀ᶠ L in big R U c, Kills y (𝟙 (N L)) := by
  obtain ⟨X, l, e, n⟩ := h
  let Y : FamHomotopyCategory 𝒜 R := (quotient ..).obj (((GrMod.twistF 𝒜 _ y.g).mapHomologicalComplex _).obj X.as)
  let m : X.as ⟶ Y.as := ((toTwistF 𝒜 _ y.cen y.g).mapHomologicalComplex _).app X.as
  choose K s o z using fun i => exists_homotopy ((times_eq_zero_iff (K := (mapFamCochainComplex (ev R i)).obj X.as) (.refl _)).1 (kills_id.1 (kills_iso (e i).some.symm (k i))))
  obtain ⟨P, v, p, k⟩ := exists_strict 𝔸 Y s
  let u : Y ⟶ P := (quotient ..).map (toPi (X := Y.as) s) ≫ v
  have zero : (quotient ..).map m ≫ u = 0 := ((quotient ..).map_comp_assoc m _ v).symm.trans <| by
    rw [HomotopyCategory.eq_of_homotopy _ _ (piHomotopy (f := m ≫ toPi (X := Y.as) s) fun i => (z i).some), Functor.map_zero, zero_comp]
  have loc : IsLocal 𝔸 (cone u) := localClass.ext₃ (ext_cone u) (fun F _ a => (saturated_twist (K := (mapFamCochainComplex F).obj X.as)).2 (l F _)) p
  filter_upwards [n, (loc.tends fun _ => .refl _).isZero fun i => ((tri_cone u).map (value 𝔸 (ev R i))).isIso_left.1
    (let ⟨j, e⟩ := k i; Eq.subst (motive := IsIso) e.symm (IsIso.comp_isIso' (o i) j.isIso_hom))] with L ⟨n⟩ z
  have := ((tri_cone u).map (value 𝔸 L.Φ)).isIso_left.2 z
  have : (value 𝔸 L.Φ).map ((quotient ..).map m) = 0 :=
    zero_of_comp_mono ((value 𝔸 L.Φ).map u) (((value 𝔸 L.Φ).map_comp ..).symm.trans ((congrArg _ zero).trans (Functor.map_zero ..)))
  exact kills_iso n (kills_id.2 ((times_eq_zero_iff (K := (mapFamCochainComplex L.Φ).obj X.as) (.refl _)).2 this))

theorem chi {E : ∀ i, 𝔸.Mod (R i)} (h : Tends (fun i => (E i).obj) N) {b : ℝ} (l : ∀ᶠ i in U, c i * ‖E i‖ ≤ b)
    (d : ∀ a, ∃ n : ℕ, ∀ i (j : ℤ), n < |j| → (E i).obj.hl a j = 0) :
    ∀ᶠ L in big R U c, isFin _ (N L) ∧ ∀ a, Tendsto (fun i => c i * (E i).obj.chi a) U (𝓝 ((N L).chi a)) := by
  filter_upwards [h.hl] with L t
  replace t a j : (N L).hl a j ≠ ∞ ∧ Tendsto (fun i => c i * (E i).obj.hl a j) U (𝓝 ((N L).hl a j)) := by
    obtain ⟨C, u⟩ := 𝔸.exists_tsum_cohomologyLength_le a
    have : ∀ᶠ i in U, c i * (E i).obj.hl a j ≤ C * .ofReal b := l.mono fun i l => by
      grw [← l, ENNReal.le_tsum (f := (E i).obj.hl a) j, u, ENNReal.ofReal_mul (c i).coe_nonneg, FinPart.ofReal_norm]; simp [mul_left_comm]
    have t := t a j _ (by finiteness) this
    exact ⟨ne_top_of_le_ne_top (by finiteness) (le_of_tendsto t this), t⟩
  choose n d using d
  have z a (j : ℤ) (l : n a < |j|) : (N L).hl a j = 0 := .symm (by simpa [d a _ j l] using (t a j).2)
  refine ⟨isFin_of_homologyLength_lt_top fun k _ => ?_, fun a => ?_⟩
  · rw [finiteSupportSum, ite_eq_left ⟨_, z _⟩, tsum_eq_sum (s := .Icc (-n (k • 𝔸.h) : ℤ) (n (k • 𝔸.h))) fun j m => z _ j (by grind)]
    exact ENNReal.sum_lt_top.2 fun _ _ => (t ..).1.lt_top
  have e {S : Type} [Ring S] [BigLength S] (X : 𝔸.Large S) (z : ∀ j : ℤ, n a < |j| → X.hl a j = 0) : X.chi a = ∑ j ∈ .Icc (-n a : ℤ) (n a), (-1) ^ j * (X.hl a j).toReal :=
    finsum_eq_sum_of_support_subset _ fun j h => by_contra fun m => h (by simp [z j (by grind)])
  simp only [e _ (z a), e _ (d a _), Finset.mul_sum]
  exact tendsto_finsetSum _ fun j _ => (((ENNReal.tendsto_toReal (t a j).1).comp (t a j).2).const_mul _).congr (by simp [mul_left_comm])

end Tends

theorem negligible_of_ray [Module ℝ G] (A : Ample 𝔸) {R : Type} [Ring R] [BigLength R] {M : GrMod 𝒜 (ModuleCat.{0} R)} (z : ∀ n : ℕ, elen (M.obj (n • 𝔸.h)) = 0) :
    𝔸.negligible R M := negligible_of_imageLength fun i a => by
  obtain ⟨x, h⟩ := A.absorbs a
  obtain ⟨s, d, k⟩ := A.sections (A.mono h (Nat.le_ceil x))
  refine (k i).imp fun n e => ?_
  obtain ⟨u, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 e
  rw [← e, map_sum]
  refine Finset.sum_induction _ (erank · = 0) (fun f g a b => by simpa [a, b] using imageLength_add_le f g) (by simp) fun j _ => ?_
  rw [smul_eq_mul, M.act_mul (b := ⌈x⌉₊ • 𝔸.h) _ _ (s j).mem (by simp [d, Nat.cast_smul_eq_nsmul])]
  exact nonpos_iff_eq_zero.1 ((imageLength_comp_le_right ..).trans ((imageLength_le_src _).trans (z _).le))

theorem tends_of [Module ℝ G] (A : Ample 𝔸) (M : GrMod 𝒜 (Fam R)) (g : ∀ i (n : ℕ), 𝔸.Good (M.map (ev R i)) (n • 𝔸.h)) :
    Tends (fun i => (𝔸.of _).obj (M.map (ev R i))) fun L : Lim R U c => (𝔸.of _).obj (M.map L.Φ) := by
  let X : FamCochainComplex 𝒜 R := (HomologicalComplex.single _ _ 0).obj M
  have e {S : Type} [Ring S] (F : Fam R ⥤ ModuleCat.{0} S) [F.Additive] : (mapFamCochainComplex F).obj X ≅ (HomologicalComplex.single _ _ 0).obj (M.map F) :=
    (HomologicalComplex.singleMapHomologicalComplex (GrMod.mapCoefficientsFunctor 𝒜 F) _ 0).app M
  obtain ⟨P, ⟨u : X ⟶ P.as⟩, l, o⟩ := exists_isLocal 𝔸 ((quotient ..).obj X)
  have j {S : Type} [Ring S] (F : Fam R ⥤ ModuleCat.{0} S) [F.Additive] := CochainComplex.mappingCone.mapHomologicalComplexIso u (GrMod.mapCoefficientsFunctor 𝒜 F)
  refine ⟨P, l, fun i => ⟨(@asIso _ _ _ _ _ (o i)).symm ≪≫ (𝔸.Q _).mapIso (e _)⟩, (sees (CochainComplex.mappingCone u)).mono fun L s => ?_⟩
  suffices IsIso ((𝔸.Q _).map ((mapFamCochainComplex L.Φ).map u)) from ⟨(@asIso _ _ _ _ _ this).symm ≪≫ (𝔸.Q _).mapIso (e _)⟩
  refine (𝔸.isTri_cone _).isIso_left.2 (.of_iso (isZero_Q_iff.2 fun k => negligible_of_ray A fun n => ?_) ((𝔸.Q _).mapIso (j L.Φ).symm))
  have z i : elen ((PartCohomology 𝒜 _ (n • 𝔸.h) k).obj ((mapFamCochainComplex (ev R i)).obj (CochainComplex.mappingCone u))) = 0 := by
    let _ := HasDerivedCategory.standard (GrMod 𝒜 (ModuleCat.{0} (R i)))
    have := (𝔸.saturated_three (isTri_of_mem (DerivedCategory.mappingCone_triangle_distinguished ((mapFamCochainComplex (ev R i)).map u)))).2.2 ((g i n).of_iso (e _).symm) (l _ _)
    rw [← cohomologyLength_of_saturated₂ (this.of_iso (j _).symm)]
    exact Large.isZero_iff.1 (((𝔸.isTri_cone _).isIso_left.1 (o i)).of_iso ((𝔸.Q _).mapIso (j _))) ..
  refine (objectLength_congr ((((mapFamCochainComplex L.Φ).obj (CochainComplex.mappingCone u)).sc k).mapHomologyIso (GrMod.eval 𝒜 _ (n • 𝔸.h)))).symm.trans ?_
  have := s (n • 𝔸.h) k 0 (by simp)
  simp only [z, mul_zero] at this
  exact (tendsto_const_nhds_iff.1 (this (by simp))).symm

end FormsAsCovers.Tests.Limit
