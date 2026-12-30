import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Complexes.Basic
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Complexes.UnboundedComplexes
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

noncomputable section

namespace SteinbergRankThree.Picard.Slices.Cubes.Step
open CategoryTheory Limits Pretriangulated Triangles Maass.Varieties.Printed.Divisors.Hall

variable {ι 𝒜 : Type} [SmallCategory 𝒜] [Abelian 𝒜]

@[reducible] def coh (n : ℤ) (Y : ModuleCochainComplex₂ ι 𝒜) : Deg ι ⥤ 𝒜 where
  obj a := ((piece a.val).obj Y).homology n
  map f := HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex ((evaluation _ 𝒜).map f) _).app Y) n
  map_id _ := by rw [← HomologicalComplex.homologyMap_id]; congr 1; ext i; exact (Y.X i).map_id _
  map_comp _ _ := by rw [← HomologicalComplex.homologyMap_comp]; congr 1; ext i; exact (Y.X i).map_comp ..

def cohMap (n : ℤ) {P Y : ModuleCochainComplex₂ ι 𝒜} (g : P ⟶ Y) : coh n P ⟶ coh n Y where
  app a := HomologicalComplex.homologyMap ((piece a.val).map g) n
  naturality _ _ f := by
    dsimp only [coh]
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]; congr 1; ext i; exact (g.f i).naturality f

def cohIso (n : ℤ) (Y : ModuleCochainComplex₂ ι 𝒜) : coh n Y ≅ Y.homology n :=
  NatIso.ofComponents (fun a => (Y.sc n).mapHomologyIso ((evaluation _ 𝒜).obj a)) fun f =>
    ((Iso.eq_inv_comp _).1 (NatTrans.app_homology ((evaluation _ 𝒜).map f) (Y.sc n))).symm

abbrev H (c : Cube ι) (n : ℤ) : Der ι 𝒜 ⥤ 𝒜 := DerivedCategory.homologyFunctor _ n ⋙ (evaluation _ 𝒜).obj c

def locIso (c : Cube ι) (n : ℤ) : loc ⋙ H c n ≅ piece c.1.val ⋙ HomologicalComplex.homologyFunctor 𝒜 _ n :=
  (res.mapHomologicalComplex _).isoWhiskerLeft (Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactors _ n) ((evaluation _ 𝒜).obj c) ≪≫
    (HomologicalComplex.shortComplexFunctor _ _ n).isoWhiskerLeft (ShortComplex.homologyFunctorIso ((evaluation _ 𝒜).obj c)).symm)

variable [Ranked 𝒜] {A B A' B' : 𝒜}

theorem rank_iso (e : A ≅ B) : rank A = rank B := (le_of_mono e.hom).antisymm (le_of_mono e.inv)

theorem ran_iso {f : A ⟶ B} {g : A' ⟶ B'} (u : A ⟶ A') (v : B ⟶ B') [Epi u] [Mono v] (h : f ≫ v = u ≫ g) : ran f = ran g := by
  rw [← ran_comp_mono f v, h, ran_epi_comp]

theorem ran_le_target (f : A ⟶ B) : ran f ≤ rank B := le_of_mono (image.ι f)

theorem ran_add_ran {f : A ⟶ B} {g : B ⟶ A'} {z} (h : (ShortComplex.mk f g z).Exact) : ran f + ran g = rank B := by
  have : Epi (kernel.lift g f z) := h.epi_kernelLift
  rw [nullity g, ran_eq _ _ (kernel.lift_ι g f z)]

open DerivedCategory.HomologySequence in
theorem ranks (c : Cube ι) (n : ℤ) {t : Triangle (Der ι 𝒜)} (m : t ∈ distTriang _) :
    rank ((H c n).obj t.obj₃) = rank ((H c n).obj t.obj₂) - ran ((H c n).map t.mor₁) + (rank ((H c (n + 1)).obj t.obj₁) - ran ((H c (n + 1)).map t.mor₁)) := by
  have a : ran ((H c n).map t.mor₁) + ran ((H c n).map t.mor₂) = rank ((H c n).obj t.obj₂) := ran_add_ran ((exact₂ t m n).map ((evaluation _ 𝒜).obj c))
  have b : ran ((H c n).map t.mor₂) + ran ((δ t n (n + 1)).app c) = rank ((H c n).obj t.obj₃) :=
    ran_add_ran ((exact₃ t m n (n + 1)).map ((evaluation _ 𝒜).obj c))
  have d : ran ((δ t n (n + 1)).app c) + ran ((H c (n + 1)).map t.mor₁) = rank ((H c (n + 1)).obj t.obj₁) :=
    ran_add_ran ((exact₁ t m n (n + 1)).map ((evaluation _ 𝒜).obj c))
  linarith

def betti (c : Cube ι) : Betti (Cls (Der ι 𝒜)) where
  r n := Quotient.lift (fun X => rank ((H c n).obj X)) fun _ _ ⟨e⟩ => rank_iso ((H c n).mapIso e)
  r_zero n := rank_zero ((H c n).map_isZero (isZero_zero _))
  r_shift n := Quotient.ind fun X => rank_iso ((((DerivedCategory.homologyFunctor _ 0).shiftIso 1 n (n + 1) (add_comm ..)).app X).app c)
  long := by
    rintro _ _ _ ⟨t, m, rfl, rfl, rfl⟩
    let d n := rank ((H c n).obj t.obj₁) - ran ((H c n).map t.mor₁)
    refine ⟨fun n => d (n + 1), fun n => ⟨sub_nonneg.2 (ran_le _), ?_⟩⟩
    change d _ ≤ rank ((H c n).obj t.obj₃) ∧ rank ((H c n).obj t.obj₂) + d _ + d _ = rank ((H c n).obj t.obj₁) + rank ((H c n).obj t.obj₃)
    rw [sub_add_cancel, ranks c n m]
    exact ⟨le_add_of_nonneg_left (sub_nonneg.2 (ran_le_target _)), by ring⟩

theorem r_loc (c : Cube ι) (n : ℤ) (Y : ModuleCochainComplex₂ ι 𝒜) : (betti c).r n (cls (loc.obj Y)) = rank ((coh n Y).obj c.1) := rank_iso ((locIso c n).app Y)

def gap {P Y : ModuleCochainComplex₂ ι 𝒜} (g : P ⟶ Y) (a : ι → ℕ) (n : ℤ) : ℝ :=
  rank ((coh n Y).obj ⟨a⟩) - ran ((cohMap n g).app ⟨a⟩) + (rank ((coh (n + 1) P).obj ⟨a⟩) - ran ((cohMap (n + 1) g).app ⟨a⟩))

variable {P Y : ModuleCochainComplex₂ ι 𝒜} (g : P ⟶ Y)

instance (a : ι → ℕ) [QuasiIso ((piece a).map g)] (n : ℤ) : IsIso ((cohMap n g).app ⟨a⟩) :=
  inferInstanceAs (IsIso (HomologicalComplex.homologyMap ((piece a).map g) n))

theorem gap_eq_zero {a : ι → ℕ} (h : QuasiIso ((piece a).map g)) (n : ℤ) : gap g a n = 0 := by
  rw [gap, ran_mono, ran_mono, rank_iso (asIso ((cohMap n g).app ⟨a⟩)), sub_self, sub_self, add_zero]

theorem exists_cone : ∃ N, Tri (cls (loc.obj P)) (cls (loc.obj Y)) N ∧ ∀ c n, (betti c).r n N = gap g c.1.val n := by
  obtain ⟨N, u, v, m⟩ := distinguished_cocone_triangle (loc.map g)
  refine ⟨cls N, ⟨_, m, rfl, rfl, rfl⟩, fun c n => (ranks c n m).trans ?_⟩
  have e n := ran_iso _ _ ((locIso c n).hom.naturality g)
  exact congr($(r_loc c n Y) - $(e n) + ($(r_loc c (n + 1) P) - $(e (n + 1))))

theorem exists_cut (m : ℤ) (E : Cls (Der ι 𝒜)) : ∃ A Q, Tri A E Q ∧ ∀ c n, (m < n → (betti c).r n A = 0) ∧ (n ≤ m → (betti c).r n Q = 0) := by
  obtain ⟨X, rfl⟩ := cls_surjective E
  obtain ⟨A, Q, a, q, _, _, _, h⟩ := DerivedCategory.TStructure.t.exists_triangle X m _ rfl
  exact ⟨cls A, cls Q, ⟨_, h, rfl, rfl, rfl⟩, fun c n =>
    ⟨fun l => rank_zero (((A.isLE_iff m).1 ⟨a⟩ n l).obj c), fun l => rank_zero (((Q.isGE_iff _).1 ⟨q⟩ n (by omega)).obj c)⟩⟩

end SteinbergRankThree.Picard.Slices.Cubes.Step
