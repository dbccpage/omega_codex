import Gln.GaussianModel.FormsAsCovers.NearClass.InverseImage.Derived
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

noncomputable section

namespace FormsAsCovers.Near.Inverse

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Serre Pretriangulated DerivedCategory

set_option backward.isDefEq.respectTransparency false

section

variable {C D : Type*} [Category C] [Category D] {F F' : C ⥤ D} (τ : F ⟶ F')

def agree : ObjectProperty C := fun X => IsIso (τ.app X)

instance : (agree τ).IsClosedUnderIsomorphisms := ⟨fun e => (NatTrans.isIso_app_iff_of_iso τ e).1⟩

theorem agree_tri [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated C] [Pretriangulated D]
    [F.CommShift ℤ] [F'.CommShift ℤ] [F.IsTriangulated] [F'.IsTriangulated] [NatTrans.CommShift τ ℤ] : (agree τ).IsTriangulated where
  exists_zero := ⟨_, isZero_zero _, (F.map_isZero (isZero_zero _)).isIso (F'.map_isZero (isZero_zero _)) _⟩
  isStableUnderShiftBy n := ⟨fun X (_ : IsIso _) => show IsIso _ by rw [NatTrans.app_shift]; infer_instance⟩
  toIsTriangulatedClosed₂ := .mk' fun T t => isIso₂_of_isIso₁₃ (Triangle.homMk (F.mapTriangle.obj T) (F'.mapTriangle.obj T) (τ.app _) (τ.app _) (τ.app _)
    (τ.naturality _) (τ.naturality _) (by simp [NatTrans.shift_app_comm])) (F.map_distinguished _ t) (F'.map_distinguished _ t)

end

section

variable {A A' : Type*} [Category A] [Abelian A] [HasDerivedCategory A] [Category A'] [Abelian A'] {X Y Z : DerivedCategory A} {m n : ℤ}

def Sees (Φ : DerivedCategory A ⥤ A') (m n : ℤ) : Prop :=
  Φ.IsHomological ∧ ∀ X, (∀ k, m ≤ k → k ≤ n → IsZero ((homologyFunctor A k).obj X)) → IsZero (Φ.obj X)

theorem sees_homology (k : ℤ) : Sees (homologyFunctor A k) k k := ⟨inferInstance, fun _ h => h k le_rfl le_rfl⟩

def homologyShift (X : DerivedCategory A) (n k : ℤ) : (homologyFunctor A k).obj (X⟦n⟧) ≅ (homologyFunctor A (n + k)).obj X :=
  ((homologyFunctor A 0).shiftIso n k _ rfl).app X

variable {Φ : DerivedCategory A ⥤ A'} {T : Triangle (DerivedCategory A)}

theorem Sees.left (s : Sees Φ m n) (t : T ∈ distTriang _) (h : ∀ k, m - 1 ≤ k → k ≤ n → IsZero ((homologyFunctor A k).obj T.obj₃)) : IsIso (Φ.map T.mor₁) := by
  have := s.1
  have : Epi (Φ.map T.mor₁) := (Φ.map_distinguished_exact _ t).epi_f ((s.2 _ fun k _ => h k (by omega)).eq_of_tgt ..)
  have : Mono (Φ.map T.mor₁) := (Φ.map_distinguished_exact _ (inv_rot_of_distTriang _ t)).mono_g
    ((s.2 _ fun k _ _ => (h _ (by omega) (by omega)).of_iso (homologyShift T.obj₃ (-1) k)).eq_of_src ..)
  exact isIso_of_mono_of_epi _

theorem Sees.right (s : Sees Φ m n) (t : T ∈ distTriang _) (h : ∀ k, m ≤ k → k ≤ n + 1 → IsZero ((homologyFunctor A k).obj T.obj₁)) : IsIso (Φ.map T.mor₂) :=
  s.left (rot_of_distTriang _ t) fun k _ _ => (h _ (by omega) (by omega)).of_iso (homologyShift T.obj₁ 1 k)

theorem exists_trunc (X : DerivedCategory A) (n : ℤ) : ∃ (U V : DerivedCategory A) (f : U ⟶ X) (g : X ⟶ V) (w : _), Triangle.mk f g w ∈ distTriang _ ∧
    (∀ k, n < k → IsZero ((homologyFunctor A k).obj U)) ∧ (∀ k ≤ n, IsZero ((homologyFunctor A k).obj V)) ∧
    ∀ (P : A → Prop) k, (∀ M, IsZero M → P M) → (∀ M N, (M ≅ N) → P N → P M) → P ((homologyFunctor A k).obj X) →
      P ((homologyFunctor A k).obj U) ∧ P ((homologyFunctor A k).obj V) := by
  obtain ⟨U, V, u, v, f, g, w, t⟩ := TStructure.t.exists_triangle X n _ rfl
  have u := (isLE_iff U n).1 ⟨u⟩
  have v := (isGE_iff V _).1 ⟨v⟩
  refine ⟨U, V, f, g, w, t, u, fun k _ => v k (by omega), fun P k z i p => ?_⟩
  obtain l | l := le_or_gt k n
  · exact ⟨i _ _ (@asIso _ _ _ _ _ ((sees_homology k).left t fun j _ _ => v j (by omega))) p, z _ (v k (by omega))⟩
  · exact ⟨z _ (u k l), i _ _ (@asIso _ _ _ _ _ ((sees_homology k).right t fun j _ _ => u j (by omega))).symm p⟩

theorem of_bounded (P : ObjectProperty (DerivedCategory A)) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] (l : ℕ)
    (z : ∀ k, k < m ∨ m + l < k → IsZero ((homologyFunctor A k).obj X)) (h : ∀ k, P ((singleFunctor A 0).obj ((homologyFunctor A k).obj X))) : P X := by
  induction l using Nat.strong_induction_on generalizing m X with | _ l ih =>
  obtain _ | l := l
  · have := (isLE_iff (X⟦m⟧) 0).2 fun k _ => (z _ (by omega)).of_iso (homologyShift X m k)
    have := (isGE_iff (X⟦m⟧) 0).2 fun k _ => (z _ (by omega)).of_iso (homologyShift X m k)
    obtain ⟨N, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE (X⟦m⟧) 0
    exact (P.prop_shift_iff_of_isStableUnderShift X m).1 (P.prop_of_iso ((singleFunctor A 0).mapIso ((homologyShift X m 0).symm ≪≫
      (homologyFunctor A 0).mapIso e ≪≫ (singleFunctorCompHomologyFunctorIso A 0).app N) ≪≫ e.symm) (h _))
  obtain ⟨U, V, f, g, w, t, u, v, p⟩ := exists_trunc X m
  have z k l := p IsZero k (fun _ => id) (fun _ _ e z => z.of_iso e) (z k l)
  have h k := p (fun N => P ((singleFunctor A 0).obj N)) k (fun _ z => P.prop_of_isZero (Functor.map_isZero _ z))
    (fun _ _ e => P.prop_of_iso (Functor.mapIso _ e.symm)) (h k)
  refine P.ext_of_isTriangulatedClosed₂ _ t (@ih 0 (by omega) _ m (fun k a => ?_) fun k => (h k).1) (@ih l (by omega) _ (m + 1) (fun k a => ?_) fun k => (h k).2)
  exacts [a.elim (fun a => (z k (.inl a)).1) fun _ => u k (by omega), a.elim (fun _ => v k (by omega)) fun _ => (z k (by omega)).2]

end

attribute [local instance] HasDerivedCategory.standard

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {G' B' S' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G' → S'} [GradedRing 𝒜']
  {r r' : ℕ} (𝔸 : Axes 𝒜 r) {𝔸' : Axes 𝒜' r'} (R : Type) {R' : Type} [Ring R] [Ring R']

abbrev satAt (a : G) : ObjectProperty (GrD 𝒜 R) := agree (Functor.whiskerRight (𝔸.sat R).η (derivedGradedPart 𝒜 R a))

instance (a : G) : (satAt 𝔸 R a).IsTriangulated := agree_tri _

theorem sees_part (a : G) (j : ℤ) : Sees (DerivedPartHomology 𝒜 R a j) j j := ⟨inferInstance, fun X h =>
  ((GrMod.eval 𝒜 _ a).map_isZero ((h j le_rfl le_rfl).of_iso (((homologyFunctorFactors _ j).app _).symm ≪≫
    (homologyFunctor _ j).mapIso (DerivedCategory.Q.objObjPreimageIso X)))).of_iso
    ((DerivedPartHomology 𝒜 R a j).mapIso (DerivedCategory.Q.objObjPreimageIso X).symm ≪≫ ((PartHomologyIso 𝒜 R a j).app _).symm ≪≫ (homologyIso (GrMod.eval 𝒜 _ a) j).app _)⟩

theorem sees_sat (a : G) (j : ℤ) : Sees ((𝔸.sat R).F ⋙ DerivedPartHomology 𝒜 R a j) (j - r) j := ⟨inferInstance, fun X h =>
  (𝔸.isZero_H_of_degrees a fun k l m => (𝔸.torsion R).prop_of_isZero ((h k l m).of_iso (((homologyFunctorFactors _ k).app _).symm ≪≫
    (homologyFunctor _ k).mapIso (DerivedCategory.Q.objObjPreimageIso X)))).of_iso
    (((𝔸.sat R).F ⋙ DerivedPartHomology 𝒜 R a j).mapIso (DerivedCategory.Q.objObjPreimageIso X).symm ≪≫ ((𝔸.HypercohomologyIso R a j).app _).symm)⟩

variable {𝔸 R} {a : G} {K : GradedComplex 𝒜 R}

theorem saturated_of_good (h : ∀ k, 𝔸.Good (K.homology k) a) : 𝔸.Saturated K a := by
  refine 𝔸.saturated_iff.2 ((DerivedCategory.isIso_iff ..).2 fun j => ?_)
  have move {X Y : GrD 𝒜 R} (f : X ⟶ Y) (p : IsIso ((DerivedPartHomology 𝒜 R a j).map f)) (q : IsIso ((DerivedPartHomology 𝒜 R a j).map ((𝔸.sat R).F.map f))) :
      IsIso ((DerivedPartHomology 𝒜 R a j).map ((𝔸.sat R).η.app X)) ↔ IsIso ((DerivedPartHomology 𝒜 R a j).map ((𝔸.sat R).η.app Y)) :=
    (MorphismProperty.isomorphisms _).arrow_mk_iso_iff (Arrow.isoMk' _ _ (@asIso _ _ _ _ _ p) (@asIso _ _ _ _ _ q)
      ((Functor.whiskerRight (𝔸.sat R).η (DerivedPartHomology 𝒜 R a j)).naturality f))
  obtain ⟨U, _, f, _, _, t, u, v, p⟩ := exists_trunc (DerivedCategory.Q.obj K) j
  obtain ⟨_, V, _, g, _, t', u', v', p'⟩ := exists_trunc U (j - r - 1)
  refine (move f ((sees_part R a j).left t fun k _ => v k) ((sees_sat 𝔸 R a j).left t fun k _ => v k)).1 <|
    (move g ((sees_part R a j).right t' fun k _ _ => u' k (by omega)) ((sees_sat 𝔸 R a j).right t' fun k _ _ => u' k (by omega))).2 ?_
  refine (DerivedCategory.isIso_iff ..).1 (of_bounded (satAt 𝔸 R a) (X := V) (m := j - r) r (fun k l => l.elim (fun _ => v' k (by omega)) fun _ =>
    (p' IsZero k (fun _ => id) (fun _ _ e z => z.of_iso e) (u k (by omega))).2) fun k => ?_) j
  let P N := satAt 𝔸 R a ((singleFunctor _ 0).obj N)
  have z M (z : IsZero M) : P M := (satAt 𝔸 R a).prop_of_isZero (Functor.map_isZero _ z)
  have i M N (e : M ≅ N) : P N → P M := (satAt 𝔸 R a).prop_of_iso (Functor.mapIso _ e.symm)
  exact (p' P k z i (p P k z i (i _ _ ((homologyFunctorFactors _ k).app K)
    ((satAt 𝔸 R a).prop_of_iso ((singleFunctorIsoCompQ _ 0).app _).symm (𝔸.saturated_iff.1 (h k))))).1).2

theorem inverts_of_terms {g : G} {x : B} (h : ∀ n, Inverts g x (K.X n)) (j : ℤ) : Inverts g x (K.homology j) := fun a b e => by
  let τ : GrMod.eval 𝒜 (ModuleCat.{0} R) a ⟶ GrMod.eval 𝒜 _ b := ⟨fun M => M.act _ _ x, fun _ _ f => (f.comm ..).symm⟩
  have : IsIso ((K.sc j).mapNatTrans τ) := @ShortComplex.isIso_of_isIso _ _ _ _ _ _ (h _ a b e) (h _ a b e) (h _ a b e)
  change IsIso (τ.app (K.sc j).homology)
  rw [NatTrans.app_homology]
  infer_instance

variable {T : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod 𝒜' (ModuleCat.{0} R')} [T.Additive] [T.PreservesHomology] {b : G'}
  (good : ∀ i N, Inverts 𝔸.h (𝔸.x i) N → 𝔸'.Good (T.obj N) b)

include good

theorem saturated_map (s : ∀ a, 𝔸.Saturated K a) : 𝔸'.Saturated ((T.mapHomologicalComplex _).obj K) b := by
  have := T.preservesFiniteLimits_of_preservesHomology
  have := T.preservesFiniteColimits_of_preservesHomology
  let P := (satAt 𝔸' R' b).inverseImage T.mapDerivedCategory
  have e (K : GradedComplex 𝒜 R) : P (DerivedCategory.Q.obj K) ↔ 𝔸'.Saturated ((T.mapHomologicalComplex _).obj K) b :=
    ((satAt 𝔸' R' b).prop_iff_of_iso (T.mapDerivedCategoryFactors.app K)).trans 𝔸'.saturated_iff.symm
  have := ((𝔸.loc R).isLocal_iff_isIso _ (loc_of_saturated s) (𝔸.loc_cech K)).1 (𝔸.isLocal_of_trW ((trW_Q _).2 (𝔸.isoMod_toCech K)))
  exact (e K).1 (P.prop_of_iso (@asIso _ _ _ _ _ this).symm (𝔸.cech_induction P (fun i L h => (e L).2 (saturated_of_good fun k =>
    (good i _ (inverts_of_terms h k)).of_iso (Functor.mapIso _ ((homologyIso T k).app L).symm))) K))

theorem Derived.exists_module [BigLength R] [BigLength R'] (D : Derived 𝔸 𝔸' T) (E : 𝔸.Large R) (j : ℤ) : ∃ N : GrMod 𝒜 (ModuleCat.{0} R),
    (∀ a, E.hl a j = elen (N.obj a)) ∧ (∀ x g a, Large.hrank (E.times x g) a j = erank (N.act a (a + g) x)) ∧ (D.F.obj E).hl b j = elen ((T.obj N).obj b) :=
  have ⟨K, s, ⟨i⟩⟩ := E.exists_saturated
  ⟨K.homology j, fun a => (Large.cohomologyLength_congr₂ i a j).trans ((Large.cohomologyLength_of_saturated₂ (s a) j).trans (objectLength_congr ((homologyIso (GrMod.eval 𝒜 _ a) j).app K))),
    (Large.hrank_times s i · · · j), (Large.cohomologyLength_congr₂ (D.on s i) b j).trans ((Large.cohomologyLength_of_saturated₂ (saturated_map good s) j).trans
      (objectLength_congr ((homologyIso (GrMod.eval 𝒜' _ b) j).app _ ≪≫ (GrMod.eval 𝒜' _ b).mapIso ((homologyIso T j).app K))))⟩

end FormsAsCovers.Near.Inverse
