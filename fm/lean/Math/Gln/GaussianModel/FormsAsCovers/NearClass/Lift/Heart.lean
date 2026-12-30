import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.Functor
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.RankInHeart
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Gluing.RankLift
import Gln.GaussianModel.FormsAsCovers.ShearedStability.Deformation
import Gln.GaussianModel.FormsAsCovers.ShearedStability.StandardTwist

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Near.Lift
open CategoryTheory RamanujanBound RamanujanBound.Axes Sheaf Grand Real
open scoped ModuleCat.Algebra
variable {G B 𝕊 A : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike 𝕊 B] [AddSubgroupClass 𝕊 B] {𝒜 : G → 𝕊} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} [Ring A] {𝔽 : Frame A 𝔸} {R S : Type} [Ring R] [BigLength R] [Ring S] [BigLength S] [NeZero r] [FineAxes 𝔸] (s : Scale r) (ν : PolyFun G →ₗ[ℝ] ℝ)

variable (𝔽 R) in
structure DeformedStability where
  σ : Stability (𝔸.Mod R)
  standard : Standard s σ
  b₀ : s.b₀ = 0
  Q : ObjectProperty (𝔸.Mod R)
  [closed : Q.IsClosedUnderIsomorphisms]
  [tri : Q.IsTriangulated]
  lo (θ E) : Q E → Q (σ.lo θ E)
  mem (E : Sheaf 𝔽 R) : Q E.complex
  τ : Stability Q.FullSubcategory
  proj (E) : τ.proj 0 ⟨_, mem E⟩ = ν E.chi
  turns : (Pairing.subStability σ lo).Turns τ.toSlicing id (1 / 2)
  mass_le (X) : τ.mass X ≤ 2 * σ.mass X.obj

attribute [instance] DeformedStability.closed DeformedStability.tri
variable {s ν} {σ : Stability (𝔸.Mod R)} {Q : ObjectProperty (𝔸.Mod R)}

variable (σ Q) in
def KeepsLimits : Prop := ∀ L, (∀ ε > 0, ∃ X C, Q X ∧ σ.mass C ≤ ε ∧ (IsExt X L C ∨ IsExt C L X)) → Q L

omit [NeZero r] [FineAxes 𝔸] in
theorem KeepsLimits.complete [Q.IsClosedUnderIsomorphisms] [Q.IsTriangulated] (h : KeepsLimits σ Q) (c : Shear.IsComplete σ) (lo : ∀ θ E, Q E → Q (σ.lo θ E)) :
    Shear.IsComplete (Pairing.subStability σ lo) := by
  have cone {X Y : Q.FullSubcategory} {f : X ⟶ Y} {δ} : ConeLE (Pairing.subStability σ lo).mass f δ ↔ ConeLE σ.mass f.hom δ :=
    ⟨fun ⟨C, _, t, l⟩ => ⟨_, _, t.map Q.ι, (Pairing.mass_subStability σ lo C).ge.trans l⟩, fun ⟨C, g, t, l⟩ =>
      ⟨⟨C, Q.ext_of_isTriangulatedClosed₃ _ t.choose_spec X.2 Y.2⟩, ObjectProperty.homMk g, (isTri_map_iff Q.ι).1 t, (Pairing.mass_subStability ..).trans_le l⟩⟩
  refine ⟨Stability.isNorm _, fun X f _ b sum l => ?_, fun X f _ b sum l => ?_⟩
  · obtain ⟨L, i, w, near, all⟩ := c.colimit (X · |>.obj) (f · |>.hom) b sum fun n => cone.1 (l n)
    exact ⟨⟨L, h L fun ε p => let ⟨n, C, _, t, l⟩ := (near ε p).exists; ⟨_, C, (X n).2, l, .inl t.isExt⟩⟩, fun n => ObjectProperty.homMk (i n),
      fun n => ObjectProperty.hom_ext _ (w n), fun ε p => (near ε p).mono fun _ k => cone.2 k, fun E u e =>
        (all E.obj (u · |>.hom) fun n => congrArg (·.hom) (e n)).elim fun v k => ⟨ObjectProperty.homMk v, fun n => ObjectProperty.hom_ext _ (k n)⟩⟩
  · obtain ⟨L, i, w, near, all⟩ := c.limit (X · |>.obj) (f · |>.hom) b sum fun n => cone.1 (l n)
    exact ⟨⟨L, h L fun ε p => let ⟨n, _, _, t, l⟩ := (near ε p).exists; ⟨_, _, (X n).2, (σ.mass_shift ..).trans_le l, .inr t.isExt.inv⟩⟩,
      fun n => ObjectProperty.homMk (i n), fun n => ObjectProperty.hom_ext _ (w n), fun ε p => (near ε p).mono fun _ k => cone.2 k, fun E u e =>
        (all E.obj (u · |>.hom) fun n => congrArg (·.hom) (e n)).elim fun v k => ⟨ObjectProperty.homMk v, fun n => ObjectProperty.hom_ext _ (k n)⟩⟩

theorem exists_deformedStability [Algebra ℚ R] (st : Standard s σ) (b₀ : s.b₀ = 0) {β} (h : IsTestOn σ Q (1 / 4) β) (lim : KeepsLimits σ Q)
    (eq : ∀ E : Sheaf 𝔽 R, Q E.complex ∧ (σ.Z E.complex).re + β E.complex = ν E.chi) :
    ∃ D : DeformedStability 𝔽 R s ν, (D.σ = σ ∧ D.Q = Q) ∧ ∀ E, D.τ.proj 0 E = (σ.Z E.obj).re + β E.obj := by
  have : Q.IsClosedUnderIsomorphisms := ⟨h.iso⟩
  have : Q.IsTriangulated := {
    exists_zero := ⟨_, Limits.isZero_zero _, h.zero (Limits.isZero_zero _)⟩
    isStableUnderShiftBy n := ⟨fun _ => h.shift n⟩
    toIsTriangulatedClosed₂ := .mk' fun _ t => h.ext₂ (isTri_of_mem t).isExt }
  obtain ⟨τ, e, -, t, c⟩ := Shear.IsTest.exists_deform (t := (β ·.obj)) (σ := Pairing.subStability σ h.lo) (d := 1 / 4)
    ⟨fun X Y W t => h.add (t.map Q.ι) X.2 Y.2 W.2, fun X => Pairing.mass_subStability σ h.lo X ▸ h.le X.2⟩
    (lim.complete (Shear.isComplete_of_standard st) _) ⟨by norm_num, le_rfl⟩
  replace e E : τ.proj 0 E = (σ.Z E.obj).re + β E.obj := by simp [Stability.proj, e]; rfl
  exact ⟨⟨σ, st, b₀, Q, h.lo, (eq · |>.1), τ, fun E => (e _).trans (eq E).2, by convert t; norm_num, fun X => Pairing.mass_subStability σ h.lo X ▸ c.le X⟩, ⟨rfl, rfl⟩, e⟩

variable (𝔽 R) in
abbrev toComplex : Sheaf 𝔽 R ⥤ 𝔸.Mod R := (isFin _).lift (toMod 𝔽 R ⋙ 𝔸.of R) (·.complex.property)

namespace DeformedStability
variable (D : DeformedStability 𝔽 R s ν) {E F H : Sheaf 𝔽 R} {f : E ⟶ F} {g : F ⟶ H}

abbrev functor : Sheaf 𝔽 R ⥤ D.Q.FullSubcategory := D.Q.lift (toComplex 𝔽 R) D.mem

def rk (f : E ⟶ F) : ℝ := (D.τ.rankFn 0).r (D.functor.map f)

theorem between {X : D.Q.FullSubcategory} (h : ∀ n ≤ s.b₁.toNat, ∀ j ≠ 0, X.obj.obj.hl (n • 𝔸.h) j = 0) : D.τ.Between (0 - π / 2) (0 + π / 2) X :=
  have b := (GradedComplexes.sector_of_homologyLength_eq_zero D.standard D.b₀ h).between
  have := two_le_pi
  ⟨(D.turns.above b.above).mono, (D.turns.below b.below).mono⟩

theorem between_sheaf (E : Sheaf 𝔽 R) : D.τ.Between (0 - π / 2) (0 + π / 2) (D.functor.obj E) :=
  D.between fun n _ j z => (Large.cohomologyLength_of_good₂ (Filtered.good E.exact (n • 𝔽.h)) j).trans (ite_eq_right z)

theorem dim_eq (E : Sheaf 𝔽 R) : (D.τ.rankFn 0).dim (D.functor.obj E) = ν E.chi := by
  rw [Hall.Angles.dim_rankFn, D.τ.rk_eq_proj (D.between_sheaf E)]; exact D.proj E

theorem rk_inj (h : ∀ x ∈ E.sec (s.b₁.toNat • 𝔽.h), lin f x = 0 → x = 0) : D.rk f = ν E.chi :=
  have t := Descent.tri_cone (D.functor.map f)
  (Hall.Angles.rank_of_above t (D.between fun n l => homologyLength_cone_eq_zero_of_injective (f := f) (FinPart.isTri_iff.1 (t.map D.Q.ι)) (inj_of_le h l)).above le_rfl).trans (D.dim_eq E)

theorem rk_short (h : Filtered.Short f g) : D.rk g = ν H.chi ∧ D.rk f + D.rk g = ν F.chi :=
  have t : IsTri (D.functor.map f) (D.functor.map g) := (isTri_map_iff D.Q.ι).1 (FinPart.isTri_iff.2 h.isTri)
  ⟨(Hall.Angles.rank_of_below' t (D.between_sheaf E).below le_rfl).trans (D.dim_eq H), (Hall.Angles.RankFn.exact _ t).trans (D.dim_eq F)⟩

theorem rk_square {E' F'} {f' : E' ⟶ F'} (u : E ⟶ E') (v : F ⟶ F') (a : ∀ p, ∀ x ∈ E.sec p, lin u x = 0 → x = 0) (b : ∀ p, ∀ x ∈ F.sec p, lin v x = 0 → x = 0)
    (same : E.chi = E'.chi) (e : ∀ x, lin v (lin f x) = lin f' (lin u x)) : D.rk f = D.rk f' := by
  rw [rk, rk, ← Hall.Angles.RankFn.comp_inj _ _ ((D.rk_inj (b _)).trans (D.dim_eq F).symm),
    ← Hall.Angles.RankFn.onto_comp _ ((D.rk_inj (a _)).trans (same ▸ (D.dim_eq E').symm)) (D.functor.map f'), ← Functor.map_comp, ← Functor.map_comp,
    show f ≫ v = u ≫ f' from Subtype.ext (LinearMap.ext e)]

theorem exists_sections [Algebra ℚ R] {I : Type} (E : I → Sheaf 𝔽 S) (T : InducedCategory _ (both E) ⥤ Sheaf 𝔽 R) [T.Additive] (chi : ∀ i, (T.obj i).chi = (both E i).chi)
    (inj : ∀ {i j : InducedCategory _ (both E)} (f : i ⟶ j) {p}, (∀ x ∈ (both E i).sec p, lin f.hom x = 0 → x = 0) → ∀ x ∈ (T.obj i).sec p, lin (T.map f) x = 0 → x = 0)
    (short : ∀ {i j k : InducedCategory _ (both E)} (f : i ⟶ j) (g : j ⟶ k), Filtered.Short f.hom g.hom → Filtered.Short (T.map f) (T.map g)) :
    ∃ H : Sections E ν (s.b₁.toNat • 𝔽.h), ∀ i j f, (moduleLength H.R' (H.im j i f)).toReal = D.rk (T.map (X := .inl i) (Y := .inl j) (InducedCategory.homMk f)) := by
  let : Linear ℚ (Hall.Angles.Centred D.τ 0) := (inferInstance : Linear ℚ (D.τ.Heart (0 - π / 2)))
  obtain ⟨C, Φ, _, rk⟩ : ∃ (C : LenCat ℚ) (Φ : _ ⥤ C), Φ.Additive ∧ ∀ {i j} (f : i ⟶ j), rank (Φ.map f) = D.rk (T.map f) := by
    let U := T ⋙ toMod 𝔽 R
    let F := inducedFunctor U.obj ⋙ 𝔸.of R
    let J := D.Q.lift ((isFin _).lift F fun i => (T.obj i).complex.property) fun i => D.mem (T.obj i)
    have : (HomologicalComplex.single (GrMod 𝒜 (ModuleCat.{0} R)) (.up ℤ) 0).Linear ℚ := inferInstanceAs ((CochainComplex.singleFunctor _ 0).Linear ℚ)
    have : J.Linear ℚ := ⟨fun f c => ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (F.map_smul c f))⟩
    have : (Hall.Angles.cohomology D.τ 0).Linear ℚ := ⟨fun f c => (Hall.cohomology D.τ.toSlicing (0 - π / 2)).map_smul c f⟩
    obtain ⟨C, Φ, _, -, same⟩ := exists_shrink ℚ (J ⋙ Hall.Angles.cohomology D.τ 0)
    let V : InducedCategory _ (both E) ⥤ InducedCategory _ U.obj :=
      ⟨id, fun f => ⟨U.map f⟩, fun _ => InducedCategory.hom_ext (U.map_id _), fun _ _ => InducedCategory.hom_ext (U.map_comp ..)⟩
    have : V.Additive := ⟨InducedCategory.hom_ext U.map_add⟩
    exact ⟨C, V ⋙ Φ, inferInstance, fun f => same (V.map f)⟩
  have len i : len (Φ.obj i) = ν (T.obj i).chi := by simpa using (rk (𝟙 i)).trans (D.rk_inj (inj _ fun _ _ => id))
  have mono {i j} (f : i ⟶ j) h : Mono (Φ.map f) := (mono_iff_rank _).2 ((rk f).trans ((D.rk_inj (inj f h)).trans (len i).symm))
  refine (Lift.exists_sections (z := ν) E Φ (fun i => chi i ▸ len i) mono fun {i j k} f g h => ?_).imp fun H e i j f => (e i j f).trans (rk _)
  obtain ⟨a, b⟩ := D.rk_short (short f g h)
  have t : IsTri (D.functor.map (T.map f)) (D.functor.map (T.map g)) := (isTri_map_iff D.Q.ι).1 (FinPart.isTri_iff.2 (short f g h).isTri)
  exact ⟨rank_eq_zero_iff.1 (by rw [← Φ.map_comp, rk, DeformedStability.rk, T.map_comp, Functor.map_comp, t.zero, Hall.Angles.RankFn.zero]),
    .mk' (exact_of_len_le (by simp [rk, len, b])) (mono f (h.inj _)) ((epi_iff_rank _).2 ((rk g).trans (a.trans (len k).symm)))⟩

theorem abs_corank_le {C L Q : D.Q.FullSubcategory} {u : _ ⟶ C} (t : IsTri (D.functor.map f) u) (e : IsExt L C Q) :
    |ν F.chi - D.rk f - D.τ.proj 0 Q| ≤ 2 * D.σ.mass (D.σ.hi (-5 / 2) L.obj) + 4 * (D.σ.mass (D.σ.lo (-1) Q.obj) + D.σ.mass (D.σ.hi 1 Q.obj)) := by
  have := two_le_pi; have := pi_le_four; have := pi_gt_three
  let lo θ (X : D.Q.FullSubcategory) : D.Q.FullSubcategory := ⟨_, D.lo θ _ X.2⟩
  let hi θ X : D.Q.FullSubcategory := ⟨_, Pairing.prop_hi D.σ D.lo θ X⟩
  have le X : D.τ.rk 0 X ≤ 2 * D.σ.mass X.obj := (D.τ.rk_le_mass ..).trans (D.mass_le X)
  have sub {X Y Z} (e : IsExt X Y Z) : D.τ.rk 0 Y ≤ D.τ.rk 0 X + D.τ.rk 0 Z := by simpa using (D.τ.rankFn 0).dim_le e
  have pr X := abs_le.1 (((Shear.isTest_proj D.τ 0).bound X).trans ((one_mul _).trans_le (D.mass_le X)))
  have c : ν F.chi - D.rk f = D.τ.rk 0 C := by
    rw [← D.dim_eq F, ← Hall.Angles.RankFn.exact _ t, Hall.Angles.rank_of_below' t (D.between_sheaf E).below le_rfl, rk]; simp
  have low : D.τ.below _ (lo (-5 / 2) L) := D.turns.below (D.σ.below_lo ..)
  have l : IsExt (lo _ L) L (hi _ L) := (isExt_map_iff D.Q.ι).1 (D.σ.isTri (-5 / 2) L.obj).isExt
  have l₀ := sub l
  have l₁ := sub (l.shift 1)
  rw [D.τ.rk_of_below low] at l₀
  rw [D.τ.rk_of_below (show D.τ.below (0 - π / 2) _ from low.shift 1)] at l₁
  have p : IsExt (lo 1 Q) Q (hi 1 Q) := (isExt_map_iff D.Q.ι).1 (D.σ.isTri 1 Q.obj).isExt
  have q : IsExt (lo (-1) Q) (lo 1 Q) (hi (-1) (lo 1 Q)) := (isExt_map_iff D.Q.ι).1 (D.σ.cuts_lo (a := -1) (b := 1) (by norm_num) Q.obj).isExt
  have b : (Pairing.subStability D.σ D.lo).Between (-1) 1 (hi (-1) (lo 1 Q)) := have b := D.σ.between_slice (-1) 1 Q.obj; ⟨b.above, b.below⟩
  have mid : D.τ.rk 0 (hi (-1) (lo 1 Q)) = _ := D.τ.rk_eq_proj ⟨(D.turns.above b.above).mono, (D.turns.below b.below).mono⟩
  have sh (X : D.Q.FullSubcategory) (n : ℤ) := (D.τ.rk_le_mass 0 (X⟦n⟧)).trans ((D.τ.mass_shift ..).trans_le (D.mass_le X))
  rw [c, D.τ.proj_additive 0 p, D.τ.proj_additive 0 q]
  change _ ≤ 2 * D.σ.mass (hi _ L).obj + 4 * (D.σ.mass (lo _ Q).obj + D.σ.mass (hi 1 Q).obj)
  rw [abs_le]
  constructor <;> linarith [sub e, sub e.rot, sub p, sub q, sub p.inv, sub q.rot, pr (hi 1 Q), pr (lo (-1) Q), le (hi 1 Q), le (lo (-1) Q),
    le (hi (-5 / 2) L), sh (hi (-5 / 2) L) 1, sh (hi 1 Q) (-1), sh (lo (-1) Q) 1]

end DeformedStability
end FormsAsCovers.Near.Lift
