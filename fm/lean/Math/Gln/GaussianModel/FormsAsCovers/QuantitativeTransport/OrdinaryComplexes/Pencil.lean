import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Defs
import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Descent.Main

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Rate.Fast
open CategoryTheory Limits Real Filter Topology Finset RamanujanBound RamanujanBound.Axes RamanujanBound.Slicing GenericFibreTheory.Rational ZeroObject
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp nine coneCongr coneMap)
open FormsAsCovers.Shear (tw twAdd twZero sec move IsTest)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Algebra ℚ R] (L : 𝔸.Line)

theorem norm_cone_pow {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [IsTriangulated D] {L : Shear.Point D} {n} {A E : D} {y : A ⟶ E} (h : L.IsPow n y) {μ : D → ℝ} (m : IsNorm μ) : μ (cone y) ≤ n * μ (L.fib A) := by
  induction h with
  | zero y i => simp [m.zero ((tri_cone y).isIso_left.1 i)]
  | succ _ ih => grw [m.le_add (ext_comp rfl), ih, m.iso (L.koszul _).some]; push_cast; linarith

theorem isIso_shifted {C : Type*} [Category C] [Preadditive C] {A E : C} {ξ : A ⟶ A} (nil : IsNilpotent (End.of ξ)) {k : ℤ} (u : IsUnit (k : End A)) {x y z : A ⟶ E}
    (_ : IsIso y) (e : ξ ≫ y = x) (h : z = k • y + x) : IsIso z := by
  have := (isUnit_iff_isIso _).1 (nil.isUnit_add_left_of_commute u (Int.commute_cast ..))
  rw [← zsmul_one k] at this
  replace : IsIso (k • 𝟙 A + ξ) := this
  rw [show z = (k • 𝟙 A + ξ) ≫ y by simp [h, e]]; infer_instance

theorem isIso_far {i j : ℕ} (n : i ≠ j) (X : 𝔸.Large R) : IsIso (Descent.times (move L i).x L.deg (cone (Descent.times (move L j).x L.deg X))) := by
  obtain ⟨ξ, nil, e⟩ := Shear.exists_ratio (move L j) X
  have y := Shear.isIso_fib (move L j) X
  have u := (isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 (by omega) : ((i - j : ℤ) : ℚ) ≠ 0)).map (algebraMap ℚ (End (cone (Descent.times (move L j).x L.deg X))))
  rw [map_intCast] at u
  have k (Y : 𝔸.Large R) : Descent.times (move L i).x L.deg Y = (i - j : ℤ) • Descent.times L.y L.deg Y + Descent.times (move L j).x L.deg Y := by
    rw [Shear.times_move L i, Shear.times_move L j]; module
  exact isIso_shifted nil u y e (k _)

theorem exists_pencil (g : ℤ →+ G) (e : g 1 = L.deg) : (∀ j (E : 𝔸.Mod R), Nonempty (cone (sec (move L j).x (g 1) ((tw 𝔸 R (g 1)).obj E)) ≅ cone (sec (move L j).x (g 1) E))) ∧
    ∀ i j, i ≠ j → ∀ A : 𝔸.Mod R, IsIso (sec (move L i).x (g 1) (cone (sec (move L j).x (g 1) A))) ∧
      ∀ B, Perp (cone (sec (move L i).x (g 1) A)) ((cone (sec (move L j).x (g 1) B))⟦(1 : ℤ)⟧) := by
  rw [e]
  refine ⟨fun j => (Shear.point R (move L j)).koszul, fun i j n A => ⟨(tri_cone _).isIso_left.2 (.of_full_of_faithful_of_isZero (isFin _).ι _ ?_), fun B => ?_⟩⟩
  · exact ((tri_cone _).isIso_left.1 (isIso_far L n A.obj)).of_iso (Shear.coneSec .. ≪≫ Shear.coneIso _ _ (Shear.coneSec ..).symm)
  · exact (Perp.map_iff (isFin _).ι).1 ((Shear.perp_move L n A.obj (B.obj⟦(1 : ℤ)⟧)).of_iso (Shear.coneSec ..).symm
      (Shear.coneShift .. ≪≫ Functor.mapIso _ (Shear.coneSec ..).symm ≪≫ (FinPart.shiftIso ..).symm))

variable (R) in
abbrev pencil : Pencil (𝔸.Mod R) where
  T a := tw 𝔸 R (a • L.deg)
  zero := twZero (zero_smul ..)
  add h := twAdd (by rw [← h, add_smul])
  x j := sec (move L j).x _
  natural _ := Shear.natural_sec _ _
  koszul j E := ((exists_pencil L (zmultiplesHom G L.deg) (one_smul ..)).1 j E).some
  perp n A := ((exists_pencil L (zmultiplesHom G L.deg) (one_smul ..)).2 _ _ n A).2
  far n A := ((exists_pencil L (zmultiplesHom G L.deg) (one_smul ..)).2 _ _ n A).1
  pow j n := ⟨_, Shear.natural_sec ((move L j).x ^ n) _, fun μ m E => by
    rw [one_smul]; exact norm_cone_pow (Shear.isPow_sec (move L j) n (natCast_zsmul ..).symm E) m⟩

theorem fib_pencil (j) (X : 𝔸.Mod R) : (pencil R L).fib j X = fibre L j X := congrArg (fun g => cone (sec (move L j).x g X)) (one_smul ℤ L.deg)

theorem Pencil.ext_koszul {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [IsTriangulated D] (P : Pencil D) (E : D) : IsExt (P.tw (-1) E) (E ⊞ E) (P.tw 1 E) := by
  have e := P.add (neg_add_cancel 1) E ≪≫ P.zero E
  refine .of_iso ?_ (.refl _) (biprod.mapIso e e) ((P.T 1).mapIso e)
  change IsExt ((P.T (-1)).obj E) _ _
  generalize (P.T (-1)).obj E = F
  have t := tri_cone (biprod.desc ((P.T 1).map (P.x 0 F)) (P.x 1 ((P.T 1).obj F)))
  obtain ⟨u, v, k, h, -⟩ := (IsTri.biprod _ _).exists_octahedron t (s := (P.T 1).map (toCone (P.x 0 F))) (by simpa using (tri_cone _).map _)
  obtain rfl : u = toCone (P.x 0 F) ≫ P.x 1 _ := by simpa [P.natural 1 (toCone _)] using biprod.inr ≫= h
  have := P.far one_ne_zero F
  exact .of_rot (t.isExt.iso₃ (k.coneIso.symm ≪≫ coneCongr (.refl _) (asIso (P.x 1 (cone (P.x 0 F)))) (Category.id_comp _).symm ≪≫ (tri_cone _).coneIso'))

end FormsAsCovers.Rate.Fast
