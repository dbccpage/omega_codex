import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.Existence.PaddingProducts
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.FunctionFieldMorphism

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Function

theorem tiltHt_of_skewHt {L L' : Lin} [World L] [World L'] {A : L.Sub Unit} {A' : L'.Sub Unit} {Λ : ℝ}
    (h : 0 < Λ → 0 < Λ → skewHt Λ Λ A' = skewHt Λ Λ A) (l : 0 ≤ Λ) : tiltHt Λ A' = tiltHt Λ A := by
  obtain rfl | p := l.eq_or_lt
  · simp
  · simpa only [Norms.skewHt_self] using h p p

theorem _root_.RankTwoForms.Surf.IsChange.morphism {k k' : Lin} [Tensor k] [Tensor k'] [Complete k] [Complete k'] {S : Surf k} {T : Surf k'} {f} (h : S.IsChange T f) :
    Morphism S.V T.V id id ((Fun.map f).toPartialFieldEmb _) :=
  let ⟨e, h⟩ := h; h ▸ ⟨injective_id, injective_id, e.const, e.field, e.tiltHt, by simp⟩

namespace Multi
variable {ι : Type} [Finite ι] (A : Multi) {B : Multi} {n m : ℕ} {s t Λ : ℝ}

theorem exists_slice (j : Fin n) : ∃ σ, IsSlice (A.diag (Fun.tuples n)) j σ ∧
    ∀ {ι : Type} [Finite ι] {Y : (Fun A.k).Sub ι} {i : Fin n}, i ≠ j → (A.S i).V.field Y → σ (Fun.value A.k i Y) = Fun.const _ (Fun.value A.k i Y) :=
  (exists_isSlice (A.diag (Fun.tuples n)) (.refl (A.others j)) fun _ => rfl).imp fun _ h => ⟨h.1, fun n y => h.2 (others_value n y)⟩

variable {A} in
theorem others_init {Y : (MultiSurfaceFunctions n A.k).Sub ι} (y : A.field n Y) : A.others (.last n) (MultiSurfaceFunctions.init n A.k Y) :=
  field_le (F := .preimage (MultiSurfaceFunctions.init n A.k) (A.others (.last n))) (by simp [others_const]) (fun j _ _ _ y => by simpa using others_value j.castSucc_ne_last y) y

theorem exists_back (n) : ∃ σ, IsSlice (A.diag (Fun.tuples n)) (.last n) σ ∧ ∀ {ι : Type} [Finite ι] {Y : (MultiSurfaceFunctions n A.k).Sub ι}, A.field n Y → σ (MultiSurfaceFunctions.init n A.k Y) = Fun.const _ Y := by
  have le : A.others (.last n) ≤ (MultiSurfaceFunctions.init n A.k).range :=
    others_le (fun _ _ X => ⟨_, trivial, MultiSurfaceFunctions.init_const X⟩) fun j h _ _ Y _ => ⟨_, trivial, MultiSurfaceFunctions.init_value (j.castPred h) Y⟩
  exact (exists_isSlice (A.diag (Fun.tuples n)) ((MultiSurfaceFunctions.init n A.k).invOn.restrict le) fun X => MultiSurfaceFunctions.init_const (n := n) X ▸ SitedFieldEmbedding.invOn_apply _).imp
    fun _ h => ⟨h.1, fun y => (h.2 (others_init y)).trans (congrArg (Fun.const _ ·) (SitedFieldEmbedding.invOn_apply _))⟩

variable {A} {f : A.Hom B} {j : Fin n} {Y : (MultiSurfaceFunctions n A.k).Sub Unit}

theorem IsSlice.skew {σ} (h : IsSlice f j σ) (i) (y : A.field n Y) (s0 : 0 < s) (t0 : 0 < t) :
    skewHt s t (((B.S j).V.height i).emb (σ Y)) = skewHt s t (((A.var n).height (j, i)).emb Y) := (A.isProduct n).skew h i y s0 t0

theorem IsSlice.morphism {σ} (h : IsSlice f j σ) : Morphism (A.var n) (B.S j).V (j, ·) _root_.id (σ.restrict (A.var_field n).le) :=
  ⟨Prod.mk_right_injective j, injective_id, fun c => (B.S j).const_eq.ge (h.others (SubField.sup_left ((A.var_const n).le c))),
    fun y => h.field ((A.var_field n).le y), fun i y => tiltHt_of_skewHt (h.skew i ((A.var_field n).le y)), by simp⟩

theorem tilt_others (i) (y : A.others j Y) (l : 0 ≤ Λ) : tiltHt Λ (((A.var n).height (j, i)).emb Y) = 0 :=
  (tiltHt_of_skewHt ((A.isSlice j).skew i (others_le_field y)) l).symm.trans
    (tiltHt_neutral l (Height.neutral _ (((A.S j).map (A.toOthers j).emb).const_eq.ge ((A.isSlice j).others y))))

structure Along (f : A.Hom B) (τ : SitedFieldEmbedding (MultiSurfaceFunctions n A.k) (MultiSurfaceFunctions m B.k)) (j : Fin n) (j' : Fin m) : Prop where
  eq : j.1 = j'.1
  const {ι : Type} [Finite ι] (X : A.k.Sub ι) : τ (MultiSurfaceFunctions.const n A.k X) = MultiSurfaceFunctions.const m B.k (f.emb X)
  same {ι : Type} [Finite ι] (Y : (Fun A.k).Sub ι) : τ (Fun.value A.k j Y) = Fun.value B.k j' (Fun.map f.emb Y)
  other {ι : Type} [Finite ι] {Y : (Fun A.k).Sub ι} (i : Fin n) : i ≠ j → (A.S i).V.field Y → B.others j' (τ (Fun.value A.k i Y))

theorem Hom.field_map (f : A.Hom B) {j} {Y : (Fun A.k).Sub ι} (y : (A.S j).V.field Y) : (B.S j).V.field (Fun.map f.emb Y) := (f.change j).morphism.field y

namespace Along
variable {τ : SitedFieldEmbedding (MultiSurfaceFunctions n A.k) (MultiSurfaceFunctions m B.k)} {j' : Fin m} (h : Along f τ j j')
include h

theorem var_const {Y : (MultiSurfaceFunctions n A.k).Sub ι} (c : (A.var n).const Y) : (B.var m).const (τ Y) := by
  obtain ⟨X, -, rfl⟩ := (A.var_const n).le c
  exact (B.var_const m).ge ⟨_, trivial, (h.const X).symm⟩

theorem field {Y : (MultiSurfaceFunctions n A.k).Sub ι} (y : A.field n Y) : B.field m (τ Y) := by
  refine field_le (F := .preimage τ (B.field m)) (by simp [h.const, field_const]) (fun i _ _ Y y => ?_) y
  obtain rfl | ne := eq_or_ne i j
  exacts [by simpa [h.same] using field_value (h.eq ▸ f.field_map y), others_le_field (h.other i ne y)]

theorem var_field {Y : (MultiSurfaceFunctions n A.k).Sub ι} (y : (A.var n).field Y) : (B.var m).field (τ Y) := (B.var_field m).ge (h.field ((A.var_field n).le y))

theorem skew (i) (y : A.field n Y) (s0 : 0 < s) (t0 : 0 < t) : skewHt s t (((B.var m).height (j', i)).emb (τ Y)) = skewHt s t (((A.var n).height (j, i)).emb Y) := by
  have b := B.isSlice j'
  have a : IsSlice ((B.toOthers j').comp f) j ((B.slice j').comp (τ.toPartialFieldEmb _) fun _ _ _ => h.field) :=
    ⟨fun X => (congrArg (B.slice j' ·) (h.const X)).trans (b.const _),
      fun y => (congrArg (B.slice j' ·) (h.same _)).trans ((b.same (h.eq ▸ f.field_map y)).trans (Fun.map_map rfl _)), fun n y => b.others (h.other _ n y)⟩
  rw [← a.skew i y s0 t0, ← b.skew i (h.field y) s0 t0, h.eq]; rfl

theorem tilt (i) (y : (A.var n).field Y) : 0 ≤ Λ → tiltHt Λ (((B.var m).height (j', i)).emb (τ Y)) = tiltHt Λ (((A.var n).height (j, i)).emb Y) :=
  tiltHt_of_skewHt (h.skew i ((A.var_field n).le y))

end Along

theorem Hom.along (f : A.Hom B) (j : Fin n) : Along f (MultiSurfaceFunctions.map n f.emb) j j :=
  ⟨rfl, MultiSurfaceFunctions.map_const _, MultiSurfaceFunctions.map_value _ j, fun i n y => by simpa using others_value n (f.field_map y)⟩

theorem Hom.field (f : A.Hom B) {Y : (MultiSurfaceFunctions n A.k).Sub ι} (y : A.field n Y) : B.field n (MultiSurfaceFunctions.map n f.emb Y) := f.fieldOver_eq n ▸ MultiSurfaceFunctions.fieldOver_map y

theorem Hom.skew (f : A.Hom B) (i) (y : A.field n Y) (s0 : 0 < s) (t0 : 0 < t) :
    skewHt s t (((B.var n).height i).emb (MultiSurfaceFunctions.map n f.emb Y)) = skewHt s t (((A.var n).height i).emb Y) := (f.along i.1).skew i.2 y s0 t0

theorem Hom.morphism (f : A.Hom B) (n) [NeZero n] : Morphism (A.var n) (B.var n) _root_.id _root_.id ((MultiSurfaceFunctions.map n f.emb).toPartialFieldEmb _) :=
  ⟨injective_id, injective_id, (f.along 0).var_const, (f.along 0).var_field, fun i => (f.along i.1).tilt i.2, fun h => (h _ rfl).elim⟩

variable (A)

theorem morphism_value (j : Fin n) : Morphism (A.S j).V (A.var n) _root_.id (j, ·) ((Fun.value A.k j).toPartialFieldEmb _) :=
  ⟨injective_id, Prod.mk_right_injective j, fun c => (A.var_const n).ge (range_value c), fun y => (A.var_field n).ge (field_value y),
    fun i y => tiltHt_of_skewHt ((A.isProduct n).skew_value i y), fun {_ _ i} h y => tilt_others i.2 (others_value (fun e => h i.2 (Prod.ext e rfl)) y)⟩

theorem morphism_init (n) [NeZero n] : Morphism (A.var n) (A.var (n + 1)) _root_.id (fun i => (i.1.castSucc, i.2)) ((MultiSurfaceFunctions.init n A.k).toPartialFieldEmb _) := by
  have h (j : Fin n) : Along A.id (MultiSurfaceFunctions.init n A.k) j j.castSucc :=
    ⟨rfl, by simp, by simp, fun i n y => by simpa using others_value (i := i.castSucc) (by simpa) y⟩
  refine ⟨injective_id, (Fin.castSucc_injective n).prodMap injective_id, (h 0).var_const, (h 0).var_field, fun i => (h i.1).tilt i.2, @fun _ _ ⟨j, i⟩ e y => ?_⟩
  induction j using Fin.lastCases
  exacts [tilt_others i (others_init ((A.var_field n).le y)), (e (_, i) rfl).elim]

theorem morphism_curryLast (n) [NeZero n] :
    Morphism (A.var (n + 1)) ((A.upow (hyperfilter ℕ)).var n) (fun i => (i.1.castSucc, i.2)) _root_.id ((MultiSurfaceFunctions.front n A.k).toPartialFieldEmb _) := by
  have h (j : Fin n) : Along (A.diag (hyperfilter ℕ)) (MultiSurfaceFunctions.front n A.k) j.castSucc j := ⟨rfl, MultiSurfaceFunctions.curryLast_const, MultiSurfaceFunctions.curryLast_value_castSucc j, fun {_ _ Y} => Fin.lastCases
    (fun _ _ => MultiSurfaceFunctions.curryLast_value_last (n := n) Y ▸ others_const _) fun i e y => MultiSurfaceFunctions.curryLast_value_castSucc i Y ▸ others_value (by simpa using e) ((A.diag _).field_map y)⟩
  exact ⟨(Fin.castSucc_injective n).prodMap injective_id, injective_id, (h 0).var_const, (h 0).var_field, fun i => (h i.1).tilt i.2, fun h => (h _ rfl).elim⟩

theorem dense {Y : (MultiSurfaceFunctions n A.k).Sub ι} (y : A.field n Y) : Y ∈ closure {X | subsheaf (A.var n) X} := by
  let V := A.var n
  let N : SubField (MultiSurfaceFunctions n A.k) := ⟨(subsheaf V).closure, Class.closed_closure _, fun g _ h =>
    map_mem_closure (perm g).continuous h fun X h => ⟨V.field.perm_mem g h.1, fun i => (V.height i).emb.map_perm g h.1 ▸ (subbundle_perm_iff g).2 (h.2 i)⟩⟩
  have c : V.const ≤ N := fun _ _ _ c => Class.le_closure _ ⟨V.le c, fun i => ((V.height i).neutral c).1⟩
  refine field_le (F := N) (fun _ _ X => c ((A.var_const n).ge (SitedFieldEmbedding.range_self _ X))) (fun j => ?_) y
  have h := A.morphism_value j
  refine RankTwoForms.Values.le_of_unit (F' := N.preimage (Fun.value A.k j)) (A.S j).V.packings (A.S j).V.le (fun _ _ _ x => c (h.const x)) fun Y y =>
    map_mem_closure (Fun.value A.k j).continuous ((A.S j).dense y) fun X x => ⟨h.field x.1, fun i => ?_⟩
  by_cases! e : ∃ a, (j, a) = i
  · obtain ⟨a, rfl⟩ := e
    exact (Change.ht_le_iff.2 fun Λ => (h.tilt a x.1 Λ.cast_nonneg).trans_le (Change.ht_le_iff.1 ⟨x.2 a, le_rfl⟩ Λ)).1
  · exact (Change.ht_le_iff.2 fun Λ => (h.other e x.1 Λ.cast_nonneg).le).1

end Multi
end RankTwoForms.Hybrid
