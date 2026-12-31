import Gln.GaussianModel.Ramanujan.Module.Large.Localization
import Gln.GaussianModel.Ramanujan.Module.Large.SerreQuotient

noncomputable section
namespace RamanujanBound.Axes
open CategoryTheory Limits Pairing Serre CochainComplex ZeroObject

namespace Cech
variable {A : Type*} [Category A] [Abelian A]

section
open mappingCocone
variable {K L K' L' : CochainComplex A ℤ} {φ : K ⟶ L} {φ' : K' ⟶ L'} (a : K ⟶ K') (b : L ⟶ L') (w : φ ≫ b = a ≫ φ')

set_option backward.isDefEq.respectTransparency false in
def coconeMap : mappingCocone φ ⟶ mappingCocone φ' :=
  lift φ' (fst φ ≫ a) ((snd φ).comp (.ofHom b) (add_zero _)) (by
    have : HomComplex.δ (-1) 0 (snd φ) = -.ofHom (fst φ ≫ φ) := by
      refine (HomComplex.Cochain.δ_leftShift (mappingCone.snd φ) (-1) (-1) 0 rfl 1 rfl).trans ?_
      ext p
      simp [fst, mappingCocone, mappingCone.δ_snd, HomComplex.Cochain.leftShift_comp_zero_cochain]
    rw [HomComplex.δ_comp_ofHom, this, Category.assoc, ← w]
    simp)

@[reassoc (attr := simp)] theorem coconeMap_fst (p) : (coconeMap a b w).f p ≫ (fst φ').f p = (fst φ).f p ≫ a.f p := lift_f_fst_f ..

@[reassoc (attr := simp)] theorem coconeMap_snd (p q h) : (coconeMap a b w).f p ≫ (snd φ').v p q h = (snd φ).v p q h ≫ b.f q := by simp [coconeMap]

theorem cocone_ext {f g : K' ⟶ mappingCocone φ} (h : ∀ p, f.f p ≫ (fst φ).f p = g.f p ≫ (fst φ).f p)
    (h' : ∀ p, f.f p ≫ (snd φ).v p _ rfl = g.f p ≫ (snd φ).v p _ rfl) : f = g := by
  ext p
  rw [← cancel_mono (𝟙 _), ← id_X φ p _ rfl]
  simp only [Preadditive.comp_add, reassoc_of% h, reassoc_of% h']
end

variable (A) in
structure Pointed where
  F : CochainComplex A ℤ ⥤ CochainComplex A ℤ
  η (K) : K ⟶ F.obj K
  nat {K L} (f : K ⟶ L) : η K ≫ F.map f = f ≫ η L

namespace Pointed
attribute [local simp] nat
variable (C L : Pointed A)

def diff (K) : C.F.obj K ⊞ L.F.obj K ⟶ L.F.obj (C.F.obj K) := biprod.desc (L.η _) (-L.F.map (C.η K))

abbrev glue : Pointed A where
  F.obj K := mappingCocone (diff C L K)
  F.map f := coconeMap (biprod.map (C.F.map f) (L.F.map f)) (L.F.map (C.F.map f)) (by apply biprod.hom_ext' <;> simp [diff, ← Functor.map_comp])
  F.map_id K := by
    have : biprod.map (𝟙 (C.F.obj K)) (𝟙 (L.F.obj K)) = 𝟙 _ := by apply biprod.hom_ext <;> simp
    apply cocone_ext <;> simp [this]
  F.map_comp f g := by
    have : biprod.map (C.F.map f ≫ C.F.map g) (L.F.map f ≫ L.F.map g) = biprod.map (C.F.map f) (L.F.map f) ≫ biprod.map (C.F.map g) (L.F.map g) := by
      apply biprod.hom_ext <;> simp
    apply cocone_ext <;> simp [this]
  η K := mappingCocone.lift _ (biprod.lift (C.η K) (L.η K)) 0 (by simp [diff])
  nat {K M} f := by
    have : biprod.lift (C.η K) (L.η K) ≫ biprod.map (C.F.map f) (L.F.map f) = f ≫ biprod.lift (C.η M) (L.η M) := by apply biprod.hom_ext <;> simp
    exact cocone_ext (fun p => by simpa using congr(($this).f p)) (by simp)

end Pointed
end Cech

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {R : Type} [Ring R] {M N : GrMod 𝒜 (ModuleCat.{0} R)}

theorem nilp_kernel {y : B} (f : M ⟶ N) (h : ∀ m, Tot.map f m = 0 → ∃ n : ℕ, y ^ n • m = 0) : nilp R y (kernel f) := nilp_iff.2 fun t =>
  (h _ ((Tot.map_exact (ShortComplex.exact_kernel f)).ge ⟨t, rfl⟩)).imp fun _ e => Tot.map_injective (kernel.ι f) (by simpa using e)

theorem nilp_cokernel {y : B} (f : M ⟶ N) (h : ∀ t, ∃ (n : ℕ) (m : Tot M), y ^ n • t = Tot.map f m) : nilp R y (cokernel f) :=
  nilp_iff.2 <| (Tot.map_surjective (cokernel.π f)).forall.2 fun t => (h t).imp fun _ ⟨m, e⟩ =>
    (Tot.map_smul ..).symm.trans ((Tot.map_exact (ShortComplex.exact_cokernel f)).ge ⟨m, e.symm⟩)

theorem Form.isoModSerre_toAway (y : Form 𝒜) (M) : (nilp R y.x).isoModSerre (y.toAway M) :=
  ⟨nilp_kernel _ fun _ => y.toAway_eq_zero.1, nilp_cokernel _ y.away_surj⟩

variable (R) in
abbrev Form.awayComplex (y : Form 𝒜) : Cech.Pointed (GrMod 𝒜 (ModuleCat.{0} R)) :=
  ⟨(y.away R).mapHomologicalComplex _, ((y.awayNat R).mapHomologicalComplex _).app, fun f => (((y.awayNat R).mapHomologicalComplex _).naturality f).symm⟩

namespace Cech
open Pointed DerivedCategory
attribute [local instance] HasDerivedCategory.standard

variable (R) in
def on : List (Form 𝒜) → Pointed (GrMod 𝒜 (ModuleCat.{0} R))
  | [] => ⟨(Functor.const _).obj 0, fun _ => 0, fun _ => (isZero_zero _).eq_of_tgt ..⟩
  | y :: l => (on l).glue (y.awayComplex R)

variable {l : List (Form 𝒜)} (K : GradedComplex 𝒜 R)

theorem isoMod_on {z : Form 𝒜} (h : z ∈ l) : IsoMod (nilp R z.x) ((on R l).η K) := by
  have a K : IsoMod (nilp R z.x) ((z.awayComplex R).η K) := isoMod_of_terms fun _ => z.isoModSerre_toAway _
  induction h with
  | head l =>
    have := (isTri_cocone (diff (on R l) (z.awayComplex R) K)).trW_cross (derived (nilp R z.x)) (isTri_inl ..)
    simp only [← Functor.map_comp, trW_Q] at this
    exact .of_comp (f := ((on R l).glue (z.awayComplex R)).η K) (this (by rw [diff, biprod.inl_desc]; exact a _))
      (by rw [mappingCocone.lift_fst_assoc, biprod.lift_snd]; exact a _)
  | @tail y l _ ih =>
    have := (isTri_cocone (diff (on R l) (y.awayComplex R) K)).trW_cross (derived (nilp R z.x)) (isTri_inr ..).neg_left
    simp only [← Functor.map_neg, ← Functor.map_comp, trW_Q] at this
    exact .of_comp (f := ((on R l).glue (y.awayComplex R)).η K) (this (by simpa [diff] using ih.map (y.away R) fun _ => y.nilp_away))
      (by rwa [mappingCocone.lift_fst_assoc, biprod.lift_fst])

theorem induction (P : ObjectProperty (DerivedCategory (GrMod 𝒜 (ModuleCat.{0} R)))) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (h : ∀ y ∈ l, ∀ K : GradedComplex 𝒜 R, (∀ n, Inverts y.g y.x (K.X n)) → P (Q.obj K)) : P (Q.obj ((on R l).F.obj K)) := by
  induction l with
  | nil => exact P.prop_of_isZero (Q.map_isZero (isZero_zero _))
  | cons y l ih =>
    obtain ⟨h, h'⟩ := List.forall_mem_cons.1 h
    exact P.ext_of_isTriangulatedClosed₁ _ (isTri_cocone (diff (on R l) (y.awayComplex R) K)).choose_spec
      ((isTri_inl ((on R l).F.obj K) ((y.awayComplex R).F.obj K)).isExt.prop₂ P (ih h') (h _ fun _ => y.inverts_away _)) (h _ fun _ => y.inverts_away _)

theorem prop_homology (P : ObjectProperty (GrMod 𝒜 (ModuleCat.{0} R))) [P.IsSerreClass] (k : ∀ (y : Form 𝒜) M, P M → P ((y.away R).obj M)) (j : ℤ)
    (h : ∀ y ∈ l, ∀ m, j - l.length < m → m ≤ j → P ((y.away R).obj (K.homology m))) : P (((on R l).F.obj K).homology j) := by
  induction l generalizing j with
  | nil => exact P.prop_of_isZero ((HomologicalComplex.homologyFunctor _ _ j).map_isZero (isZero_zero _))
  | cons y l ih =>
    simp only [List.forall_mem_cons, List.length_cons] at h
    have e K j p := (prop_Q (K := (y.awayComplex R).F.obj K)).2 (P.prop_of_iso ((homologyIso (y.away R) j).app K).symm p)
    exact prop_Q.1 (prop_of_isExt (isTri_cocone (diff (on R l) (y.awayComplex R) K)).isExt.inv
      (prop_shift.2 (e _ _ (k _ _ (ih _ fun z m i _ _ => h.2 z m i (by omega) (by omega)))))
      (prop_of_isExt (isTri_inl ..).isExt (prop_Q.2 (ih _ fun z m i _ => h.2 z m i (by omega))) (e _ _ (h.1 _ (by omega) le_rfl))))

variable (l) in
def Charts (f : M ⟶ N) : Prop := ∃ (ι : Type) (_ : Fintype ι) (P : ι → GrMod 𝒜 (ModuleCat.{0} R)) (p : ∀ k, M ⟶ P k) (s : ∀ k, P k ⟶ N),
  ∑ k, p k ≫ s k = f ∧ ∀ k, ∃ y ∈ l, Inverts y.g y.x (P k)

omit [DecidableEq G] [AddSubgroupClass σ B] [GradedRing 𝒜] in
theorem Charts.add {P} {p : P ⟶ M} {s : M ⟶ P} {p' : P ⟶ N} {s' : N ⟶ P} (e : p ≫ s + p' ≫ s' = 𝟙 _) : Charts l (𝟙 M) → Charts l (𝟙 N) → Charts l (𝟙 P) := by
  rintro ⟨ι, _, A, a, b, w, h⟩ ⟨κ, _, A', a', b', w', h'⟩
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim A A', Sum.rec (p ≫ a ·) (p' ≫ a' ·), Sum.rec (b · ≫ s) (b' · ≫ s'), (Fintype.sum_sum_type _).trans ?_, Sum.rec h h'⟩
  change ∑ k, (p ≫ a k) ≫ b k ≫ s + ∑ k, (p' ≫ a' k) ≫ b' k ≫ s' = _
  simpa [Preadditive.sum_comp, Preadditive.comp_sum, e] using congr(p ≫ $w ≫ s + p' ≫ $w' ≫ s')

theorem charts {l'} (h : l ⊆ l') (n : ℤ) : Charts l' (𝟙 (((on R l).F.obj K).X n)) := by
  induction l with
  | nil => exact ⟨Empty, inferInstance, nofun, nofun, nofun, ((HomologicalComplex.eval _ _ n).map_isZero (isZero_zero _)).eq_of_src .., nofun⟩
  | cons y l ih =>
    obtain ⟨m, h⟩ := List.cons_subset.1 h
    have c M : Charts l' (𝟙 ((y.away R).obj M)) := ⟨Unit, inferInstance, fun _ => _, fun _ => 𝟙 _, fun _ => 𝟙 _, by simp, fun _ => ⟨y, m, y.inverts_away M⟩⟩
    exact .add (mappingCocone.id_X (diff (on R l) (y.awayComplex R) K) n _ rfl) (.add (HomologicalComplex.biprod_total_f ..) (ih h) (c _)) (c _)

end Cech
end RamanujanBound.Axes
