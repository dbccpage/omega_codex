import Gln.GaussianModel.FormsAsCovers.ShearedStability.SmallCones
import Gln.GaussianModel.FormsAsCovers.ShearedStability.Descent
import Gln.GaussianModel.Ramanujan.Descent.ProductOfLines

noncomputable section
namespace FormsAsCovers.Shear
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent RamanujanBound.Axes

section
variable {D D' : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {L : Point D} {n : ℕ} {A B E : D}

theorem Point.IsPow.comp_iso {y : A ⟶ B} (h : L.IsPow n y) (e : B ⟶ E) [IsIso e] : L.IsPow n (y ≫ e) := by
  induction h with
  | zero y _ => exact .zero _ inferInstance
  | succ _ ih => rw [Category.assoc]; exact (ih e).succ

end

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] (L : 𝔸.Line) {X Y : 𝔸.Large R} {x y : Subring.center B} {g : G}

def coneTwist (x : Subring.center B) (g e : G) (X : 𝔸.Large R) : cone (times x g ((𝔸.twist R e).obj X)) ≅ (𝔸.twist R e).obj (cone (times x g X)) :=
  coneCongr (.refl _) (swap ..) ((map_times ..).trans (Category.id_comp _).symm) ≪≫ coneMap ..

def coneShift (x : Subring.center B) (g : G) (n : ℤ) (X : 𝔸.Large R) : cone (times x g (X⟦n⟧)) ≅ (cone (times x g X))⟦n⟧ :=
  coneCongr (f := (times x g X)⟦n⟧') (.refl _) (((𝔸.twist R g).commShiftIso n).app X).symm
    ((Large.times_shift n).symm.trans (Category.id_comp _).symm) ≪≫ ((tri_cone _).shift n).coneIso

def coneIso (x : Subring.center B) (g : G) (e : X ≅ Y) : cone (times x g Y) ≅ cone (times x g X) :=
  coneCongr e ((𝔸.twist R g).mapIso e) (times_comm ..).symm

theorem isIso_fib (X : 𝔸.Large R) : IsIso (times L.y L.deg (cone (times L.x L.deg X))) :=
  𝔸.isIso_toTwist_cone X L.x_mem L.y_mem L.noZero (tri_cone (times L.x L.deg X))

def koszul (X : 𝔸.Large R) : cone (times L.x L.deg ((𝔸.twist R L.deg).obj X)) ≅ cone (times L.x L.deg X) :=
  coneTwist .. ≪≫ (@asIso _ _ _ _ _ (isIso_fib L X)).symm

variable (𝔸 R) in
abbrev tw (g : G) : 𝔸.Mod R ⥤ 𝔸.Mod R := FinPart.map (𝔸.twist R g)

def twAdd {a b c : G} (h : a + b = c) (E : 𝔸.Mod R) : (tw 𝔸 R b).obj ((tw 𝔸 R a).obj E) ≅ (tw 𝔸 R c).obj E :=
  ObjectProperty.isoMk _ ((𝔸.twistAdd R a b c h).app E.obj)

def twZero (h : g = 0) (E : 𝔸.Mod R) : (tw 𝔸 R g).obj E ≅ E := h ▸ ObjectProperty.isoMk _ ((𝔸.twistZero R).app E.obj)

instance : (tw 𝔸 R g).IsEquivalence where
  essSurj := ⟨fun E => ⟨_, ⟨twAdd (neg_add_cancel g) E ≪≫ twZero rfl E⟩⟩⟩

def sec (x : Subring.center B) (g : G) (E : 𝔸.Mod R) : E ⟶ (tw 𝔸 R g).obj E := ⟨times x g E.obj⟩

theorem natural_sec (x : Subring.center B) (g : G) : Natural (tw 𝔸 R g) (sec x g) := fun _ _ f => ObjectProperty.hom_ext _ (times_comm _ _ f.hom)

def coneSec (x : Subring.center B) (g : G) (E : 𝔸.Mod R) : (cone (sec x g E)).obj ≅ cone (times x g E.obj) := (coneObj _).symm

variable (R) in
abbrev point : Point (𝔸.Mod R) where
  up := tw 𝔸 R L.deg
  x := sec L.x L.deg
  comm f := natural_sec _ _ f
  koszul E := ⟨ObjectProperty.isoMk _ (coneSec .. ≪≫ koszul L E.obj ≪≫ (coneSec ..).symm)⟩
  shift E := ⟨ObjectProperty.isoMk _ (coneSec .. ≪≫ coneIso _ _ (FinPart.shiftIso E _).symm ≪≫ coneShift .. ≪≫
    Functor.mapIso _ (coneSec ..).symm ≪≫ (FinPart.shiftIso ..).symm)⟩

theorem isPow_sec (n : ℕ) (e : n • L.deg = g) (E : 𝔸.Mod R) : (point R L).IsPow n (sec (L.x ^ n) g E) := by
  induction n generalizing g E with
  | zero =>
    rw [← e, pow_zero, zero_smul]
    exact .zero _ ((ObjectProperty.isIso_hom_iff _).1 (isIso_times_one E.obj))
  | succ n ih =>
    have k : L.deg + n • L.deg = g := (succ_nsmul' ..).symm.trans e
    convert ((ih rfl ((tw 𝔸 R L.deg).obj E)).comp_iso (twAdd k E).hom).succ (L := point R L) (A := E) using 1
    rw [pow_succ']
    exact ObjectProperty.hom_ext _ ((𝔸.toTwist_comp R L.x _ E.obj L.x_mem).symm.trans (_ ≫= (𝔸.toTwist_twist R _ E.obj k).symm))

theorem descends_of_line {σ : Stability (𝔸.Mod R)} (t : σ.Turns σ.toSlicing (tw 𝔸 R L.deg).obj (π / 6)) {T O P M : 𝔸.Mod R} (p : O ⟶ P) (q : O ⟶ M)
    {ι : Type*} [Fintype ι] (γ : ι → (T ⟶ O)) (z : ι → Subring.center B) {n : ℕ} {η w m : ℝ}
    (kills : Faint σ (∑ k, γ k ≫ p ≫ sec (z k) (n • L.deg) P) η) (hw : w ∈ Ioc 0 (1 / 2)) (hm : σ.mass M ≤ m)
    (h : σ.mass (cone p) + η + σ.mass (cone (∑ k, γ k ≫ q ≫ sec (z k) (n • L.deg) M)) +
      n * (σ.mass (cone (sec L.x L.deg M)) + σ.mass (cone (sec L.x L.deg P))) ≤ w ^ 2 * m) :
    (point R L).Descends σ M (σ.mass M + 1000 * w * m) (1000 * w * m) :=
  Point.descends (L := point R L) t (natural_sec _ _) (isPow_sec L n rfl) (fun k => natural_sec (z k) _) p q γ kills hw hm h

def move (j : ℕ) : 𝔸.Line :=
  { L with
    x := L.x + j • L.y
    x_mem := add_mem L.x_mem (nsmul_mem L.y_mem j)
    noZero := fun i => (L.noZero i).imp fun _ k => by
      refine Ideal.span_le.2 ?_ k
      have y : L.y.1 ∈ Ideal.span {(L.x + j • L.y).1, L.y.1} := Ideal.subset_span (.inr rfl)
      rintro _ (rfl | rfl)
      exacts [(Submodule.add_mem_iff_left _ (nsmul_mem y j)).1 (Ideal.subset_span (.inl rfl)), y] }

theorem times_move (j : ℕ) (X : 𝔸.Large R) : times (move L j).x L.deg X = times L.x L.deg X + j • times L.y L.deg X := by
  induction j with
  | zero => simp [move]
  | succ j ih =>
    rw [succ_nsmul, ← add_assoc, ← ih, move, move]; dsimp only
    rw [succ_nsmul, ← add_assoc, times, toTwist_add]; rfl

theorem exists_ratio (X : 𝔸.Large R) : ∃ ξ : End (cone (times L.x L.deg X)), IsNilpotent ξ ∧ ξ ≫ times L.y L.deg _ = times L.x L.deg _ := by
  have i := isIso_fib L X
  obtain ⟨n, z⟩ : Large.Nil (.of L.x L.x_mem) _ := .cone (tri_cone (times L.x L.deg X)) (pow_one _) (one_smul ..)
  generalize cone (times L.x L.deg X) = C at *
  obtain ⟨ξ, e⟩ : ∃ ξ : End C, ξ ≫ times L.y L.deg _ = times L.x L.deg _ := ⟨times L.x L.deg C ≫ inv (times L.y L.deg C), by simp⟩
  suffices ∀ n : ℕ, ∃ u : C ≅ (𝔸.twist R (n • L.deg)).obj C, (ξ ^ n) ≫ u.hom = times (L.x ^ n) (n • L.deg) C by
    obtain ⟨u, k⟩ := this n
    exact ⟨ξ, ⟨n, (cancel_mono u.hom).1 ((k.trans z).trans zero_comp.symm)⟩, e⟩
  intro n
  induction n with
  | zero => rw [zero_smul, pow_zero, pow_zero]; exact ⟨@asIso _ _ _ _ _ (isIso_times_one C), Category.id_comp _⟩
  | succ n ih =>
    obtain ⟨u, k⟩ := ih
    refine ⟨u ≪≫ (𝔸.twist R _).mapIso (asIso (times L.y L.deg C)) ≪≫ (𝔸.twistAdd R _ _ _ (succ_nsmul' ..).symm).app C, ?_⟩
    rw [pow_succ L.x, times_mul (x := L.x ^ n) (SetLike.pow_mem_graded n L.x_mem) _ (succ_nsmul' ..).symm, ← e, Functor.map_comp_assoc,
      ← times_comm_assoc, ← k, pow_succ, End.mul_def]
    simp

theorem perp_move [Algebra ℚ R] {i j : ℕ} (n : i ≠ j) (X Y : 𝔸.Large R) : Perp (cone (times (move L i).x L.deg X)) (cone (times (move L j).x L.deg Y)) := by
  obtain ⟨a, ⟨m, za⟩, ea⟩ := exists_ratio (move L i) X
  obtain ⟨b, zb, eb⟩ := exists_ratio (move L j) Y
  have u := isIso_fib (move L j) Y
  change a ≫ times L.y L.deg _ = times _ L.deg _ at ea
  change b ≫ times L.y L.deg _ = times _ L.deg _ at eb
  change IsIso (times L.y L.deg _) at u
  change Perp (cone (times _ (move L i).deg X)) (cone (times _ (move L j).deg Y))
  generalize cone (times (move L i).x (move L i).deg X) = A at *
  generalize cone (times (move L j).x (move L j).deg Y) = C at *
  obtain ⟨c, ec⟩ := zb.isUnit_add_right_of_commute ((isUnit_iff_ne_zero.2 (sub_ne_zero.2 (mod_cast n) : (i - j : ℚ) ≠ 0)).map (algebraMap ℚ (End C)))
    (Algebra.commute_algebraMap_right ..)
  intro f
  have k : a ≫ f = f ≫ c.1 := by
    have h := times_comm (move L i).x L.deg f
    rw [← ea, Category.assoc, ← times_comm] at h
    rw [← cancel_mono (times L.y L.deg C), Category.assoc, ← h, Category.assoc, ec, Algebra.algebraMap_eq_smul_one]
    change _ = f ≫ ((show C ⟶ C from b) + (i - j : ℚ) • 𝟙 C) ≫ _
    rw [Preadditive.add_comp, eb, times_move, times_move, Linear.smul_comp, Category.id_comp, sub_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
    congr 1; abel
  have := aeval_comm (K := ℚ) k.symm (.X ^ m)
  simp only [map_pow, Polynomial.aeval_X, za] at this
  have _ := (isUnit_iff_isIso _).1 (c.isUnit.pow m)
  exact (cancel_mono (c.1 ^ m)).1 (this.trans (zero_comp.trans zero_comp.symm))

theorem slight_of_line [Algebra ℚ R] {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D] (ι : D ⥤ 𝔸.Large R) [ι.CommShift ℤ] [ι.IsTriangulated] [ι.Full]
    [ι.Faithful] {σ : Stability D} {up far : D → D} {n : ℕ} {C : ℝ} (p : 0 < n) (e : ∀ E, ι.obj (up E) ≅ (𝔸.twist R L.deg).obj (ι.obj E))
    (e' : ∀ E, ι.obj (far E) ≅ (𝔸.twist R (n • L.deg)).obj (ι.obj E)) (h : ∀ E, σ.mass (far E) ≤ C * σ.mass E) : Slight σ up ((1 + C) / n) := by
  let x j E : E ⟶ up E := ι.preimage (times (move L j).x L.deg _ ≫ (e E).inv)
  have c j E : ι.obj (cone (x j E)) ≅ cone (times (move L j).x L.deg (ι.obj E)) := (coneMap ..).symm ≪≫ coneCongr (.refl _) (e E).symm (by simp [x])
  refine slight_of_pencil x (fun j E => ⟨ι.preimageIso (c .. ≪≫ coneIso _ _ (e E).symm ≪≫ koszul (move L j) _ ≪≫ (c ..).symm)⟩)
    (fun i j l A B => (Perp.map_iff ι).1 ((perp_move L l.ne' _ _).of_iso (c ..).symm
      (coneShift _ _ 1 _ ≪≫ Functor.mapIso _ (c ..).symm ≪≫ ((ι.commShiftIso (1 : ℤ)).app _).symm))) p fun E => ?_
  suffices ∀ n, Nonempty (ι.obj (up^[n] E) ≅ (𝔸.twist R (n • L.deg)).obj (ι.obj E)) from
    (σ.mass_iso (ι.preimageIso ((this n).some ≪≫ (e' E).symm))).trans_le (h E)
  intro n
  induction n with
  | zero => rw [zero_smul]; exact ⟨((𝔸.twistZero R).app _).symm⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨e _ ≪≫ Functor.mapIso _ ih.some ≪≫ (𝔸.twistAdd R _ _ _ (succ_nsmul ..).symm).app _⟩

theorem slight_tw [Algebra ℚ R] {σ : Stability (𝔸.Mod R)} {n : ℕ} {C : ℝ} (p : 0 < n) (h : ∀ E, σ.mass ((tw 𝔸 R (n • L.deg)).obj E) ≤ C * σ.mass E) :
    Slight σ (tw 𝔸 R L.deg).obj ((1 + C) / n) :=
  slight_of_line L (isFin _).ι p (fun _ => .refl _) (fun _ => .refl _) h

end FormsAsCovers.Shear
