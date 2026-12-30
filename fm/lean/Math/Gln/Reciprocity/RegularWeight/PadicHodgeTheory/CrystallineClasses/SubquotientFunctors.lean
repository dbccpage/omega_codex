import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.PeriodRingOfPiece
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PoincareLemma.ChangeOfCategory
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PoincareLemma.Main
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.InverseLimits
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.FontaineMinimalRelation
section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Function PerfectRingCohomology
noncomputable section
namespace EichlerShimuraIwahori
namespace PiecewisePredicates
theorem completeOrthogonalIdempotents_prod {R : Type} [CommRing R] {I J : Type} [Fintype I] [Fintype J] {e : I → R} {f : J → R}
    (he : CompleteOrthogonalIdempotents e) (hf : CompleteOrthogonalIdempotents f) :
    CompleteOrthogonalIdempotents (fun x : I × J => e x.1 * f x.2) := by
  refine ⟨⟨fun x => ?_, ?_⟩, ?_⟩
  · exact (he.idem x.1).mul (hf.idem x.2)
  · rintro ⟨i, j⟩ ⟨i', j'⟩ hne
    by_cases hi : i = i'
    · have hj : j ≠ j' := fun hj => hne (by rw [hi, hj])
      change e i * f j * (e i' * f j') = 0
      rw [mul_mul_mul_comm, hf.ortho hj, mul_zero]
    · change e i * f j * (e i' * f j') = 0
      rw [mul_mul_mul_comm, he.ortho hi, zero_mul]
  · rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, hf.complete, mul_one, he.complete]
variable {p : ℕ} [Fact p.Prime]
theorem one_of_mul {R : Type} [CommRing R] {u w : R} (hu : IsIdempotentElem u) (h : u * w = 1) : u = 1 := by
  calc u = u * (u * w) := by rw [h, mul_one]
    _ = u * w := by rw [← mul_assoc, hu.eq]
    _ = 1 := h
theorem piecewise_and {c : PerfectTestObject p} {P P' : ∀ c' : PerfectTestObject p, (c ⟶ c') → Prop} (h : HoldsOnIdempotentPieces c P) (h' : HoldsOnIdempotentPieces c P') :
    HoldsOnIdempotentPieces c fun c' v => P c' v ∧ P' c' v := by
  obtain ⟨k, e, he, H⟩ := h
  obtain ⟨k', e', he', H'⟩ := h'
  refine ⟨k * k', fun i => e (finProdFinEquiv.symm i).1 * e' (finProdFinEquiv.symm i).2, ?_, ?_⟩
  · exact (CompleteOrthogonalIdempotents.equiv finProdFinEquiv.symm).2 (completeOrthogonalIdempotents_prod he he')
  · intro i c' v hv
    have hv' : v.g (e (finProdFinEquiv.symm i).1) * v.g (e' (finProdFinEquiv.symm i).2) = 1 := by
      rw [← map_mul]; exact hv
    have h1 := one_of_mul ((he.idem _).map v.g) hv'
    have h2 := one_of_mul ((he'.idem _).map v.g) ((mul_comm _ _).trans hv')
    exact ⟨H _ c' v h1, H' _ c' v h2⟩
theorem piecewise_mono₂ {c : PerfectTestObject p} {P P' : ∀ c' : PerfectTestObject p, (c ⟶ c') → Prop} (h : HoldsOnIdempotentPieces c P)
    (hP : ∀ c' v, P c' v → P' c' v) : HoldsOnIdempotentPieces c P' := by
  obtain ⟨k, e, he, H⟩ := h
  exact ⟨k, e, he, fun i c' v hv => hP c' v (H i c' v hv)⟩
theorem piecewise_of_forall {c : PerfectTestObject p} {P : ∀ c' : PerfectTestObject p, (c ⟶ c') → Prop} (hP : ∀ c' v, P c' v) : HoldsOnIdempotentPieces c P := by
  refine ⟨1, fun _ => 1, ?_, fun _ c' v _ => hP c' v⟩
  exact ⟨⟨fun _ => IsIdempotentElem.one, fun i j hij => absurd (Subsingleton.elim i j) hij⟩, by simp⟩
end PiecewisePredicates
end EichlerShimuraIwahori
end
end
section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Function PerfectRingCohomology
open EichlerShimuraIwahori.PiecewisePredicates EichlerShimuraIwahori.SubQuotientFunctors EichlerShimuraIwahori.NormMapPullback
noncomputable section
namespace EichlerShimuraIwahori
namespace NormInvariantVanishing
variable {p : ℕ} [Fact p.Prime] {h h' : PerfectTestObject p ⥤ Type} {η : h' ⟶ h} {Δ : Type} [Group Δ] [Fintype Δ]
  {t : Δ → (h' ⟶ h')}
theorem nrm_inv (hm : ∀ g g', t (g * g') = t g ≫ t g') {c : PerfectTestObject p} (g : Δ) (w : h'.obj c) :
    (normMap t).app c (freeAbelianGenerator h' ((t g).app c w)) = (normMap t).app c (freeAbelianGenerator h' w) := by
  rw [nrm_app, nrm_app]
  simp only [freeAbelianFunctor_map_app_generator]
  have e : ∀ k, (t k).app c ((t g).app c w) = (t (g * k)).app c w := fun k => by rw [hm]; rfl
  simp only [e]
  exact Equiv.sum_comp (Equiv.mulLeft g) (fun k => freeAbelianGenerator h' ((t k).app c w))
theorem piecewise_map_normMap_eq_zero (hm : ∀ g g', t (g * g') = t g ≫ t g')
    (hp : ∀ c (y y' : h'.obj c), η.app c y = η.app c y' →
      HoldsOnIdempotentPieces c fun c' v => ∃ g, h'.map v y' = (t g).app c' (h'.map v y))
    {c : PerfectTestObject p} (z : (FreeAbelianFunctor.obj h').obj c) (hz : z ∈ AddSubgroup.closure (difSet η c)) :
    HoldsOnIdempotentPieces c fun c' v => (FreeAbelianFunctor.obj h').map v ((normMap t).app c z) = 0 := by
  induction hz using AddSubgroup.closure_induction with
  | mem w hw =>
    obtain ⟨y, y', e, rfl⟩ := hw
    refine piecewise_mono₂ (hp c y y' e) ?_
    rintro c' v ⟨g, hg⟩
    rw [← NatTrans.naturality_apply (normMap t) v, map_sub, map_sub, freeAbelianFunctor_obj_map_generator, freeAbelianFunctor_obj_map_generator, hg, nrm_inv hm, sub_self]
  | zero => exact piecewise_of_forall fun c' v => by simp
  | add x y _ _ hx hy =>
    refine piecewise_mono₂ (piecewise_and hx hy) ?_
    rintro c' v ⟨e, e'⟩
    rw [map_add, map_add, e, e', add_zero]
  | neg x _ hx =>
    refine piecewise_mono₂ hx ?_
    intro c' v e
    rw [map_neg, map_neg, e, neg_zero]
theorem lzero (hm : ∀ g g', t (g * g') = t g ≫ t g') (hs : ∀ c, Surjective (η.app c))
    (hp : ∀ c (y y' : h'.obj c), η.app c y = η.app c y' →
      HoldsOnIdempotentPieces c fun c' v => ∃ g, h'.map v y' = (t g).app c' (h'.map v y)) : IsPiecewiseZero (ImageSubfunctor η t) := by
  rintro c ⟨_, z, hz, rfl⟩
  refine piecewise_mono₂ (piecewise_map_normMap_eq_zero hm hp z (ker_gen η (hs c) z hz)) ?_
  intro c' v e
  exact Subtype.ext e
end NormInvariantVanishing
end EichlerShimuraIwahori
end
end
section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Function PerfectRingCohomology
open EichlerShimuraIwahori.SubQuotientFunctors EichlerShimuraIwahori.NormMapPullback EichlerShimuraIwahori.NormInvariantVanishing
noncomputable section
namespace EichlerShimuraIwahori
namespace TautologicalMaps
variable {C : Type 1} [Category.{0} C] {h h' : C ⥤ Type}
abbrev tautologicalIntMap (h : C ⥤ Type) : FreeAbelianFunctor.obj (ptF h.Elements) ⟶ CategoryOfElements.π h ⋙ FreeAbelianFunctor.obj h := FreeAbelianFunctor.map (ptη h)
def tautologicalPullbackMap (η : h' ⟶ h) : FreeAbelianFunctor.obj (ptF h'.Elements) ⟶ CategoryOfElements.π h' ⋙ FreeAbelianFunctor.obj h :=
  Functor.whiskerLeft (CategoryOfElements.map η) (tautologicalIntMap h)
theorem map_pt (η : h' ⟶ h) :
    tautologicalPullbackMap η = tautologicalIntMap h' ≫ Functor.whiskerLeft (CategoryOfElements.π h') (FreeAbelianFunctor.map η) :=
  freeAbelianFunctor_hom_ext fun _ _ => rfl
theorem restriction_pullback_cohomology (η : h' ⟶ h) {R : Type} [CommRing R] (F : C ⥤ ModuleCat.{0} R) (q : ℕ) (x : FunctorExtGroup (FreeAbelianFunctor.obj h) F q) :
    (FunctorExtGroup.res (P := FreeAbelianFunctor.obj (ptF h.Elements)) (F := CategoryOfElements.π h ⋙ F) (CategoryOfElements.map η)
      (FunctorExtGroup.sl (ptη h) F q x) : FunctorExtGroup (FreeAbelianFunctor.obj (ptF h'.Elements)) (CategoryOfElements.π h' ⋙ F) q) =
      FunctorExtGroup.sl (ptη h') F q (FunctorExtGroup.pb (FreeAbelianFunctor.map η) x) := by
  have e0 : (FunctorExtGroup.res (CategoryOfElements.π h') x : FunctorExtGroup (CategoryOfElements.π h' ⋙ FreeAbelianFunctor.obj h) (CategoryOfElements.π h' ⋙ F) q) =
      FunctorExtGroup.res (CategoryOfElements.map η) (FunctorExtGroup.res (CategoryOfElements.π h) x) :=
    (resComp C _ _ (CategoryOfElements.π h) (CategoryOfElements.map η) (FreeAbelianFunctor.obj h) R F q x).1
  have e1 : FunctorExtGroup.sl (ptη h') F q (FunctorExtGroup.pb (FreeAbelianFunctor.map η) x) =
      FunctorExtGroup.pb (tautologicalIntMap h' ≫ Functor.whiskerLeft (CategoryOfElements.π h') (FreeAbelianFunctor.map η))
        (FunctorExtGroup.res (CategoryOfElements.π h') x) := by
    have e2 : FunctorExtGroup.sl (ptη h') F q (FunctorExtGroup.pb (FreeAbelianFunctor.map η) x) = FunctorExtGroup.pb (tautologicalIntMap h')
        (FunctorExtGroup.res (CategoryOfElements.π h') (FunctorExtGroup.pb (FreeAbelianFunctor.map η) x)) := rfl
    rw [e2, FunctorExtGroup.res_pullback]
    exact FunctorExtGroup.pullback_pullback₂ _ _ _
  have e3 : FunctorExtGroup.pb (tautologicalPullbackMap η) (FunctorExtGroup.res (CategoryOfElements.map η) (FunctorExtGroup.res (CategoryOfElements.π h) x)) =
      FunctorExtGroup.res (CategoryOfElements.map η) (FunctorExtGroup.sl (ptη h) F q x) :=
    (FunctorExtGroup.res_pullback (CategoryOfElements.map η) (tautologicalIntMap h) (FunctorExtGroup.res (CategoryOfElements.π h) x)).symm
  rw [e1, ← map_pt, e0]
  exact e3.symm
end TautologicalMaps
variable (p : ℕ) [Fact p.Prime]
theorem inj_of (h : LocallyZeroVanishing p) : Inj p := by
  intro k k' η Δ _ _ t hm hη hs hp i n x hx
  let F := PerfectTestObject.pf p ⋙ AmaxModPowFunctor p n
  obtain ⟨x₀, rfl⟩ := (FunctorExtGroup.sl_bij (ptη k) ptη_isTot F i).2 x
  have e : FunctorExtGroup.sl (ptη k') F i (FunctorExtGroup.pb (FreeAbelianFunctor.map η) x₀) = 0 := (TautologicalMaps.restriction_pullback_cohomology η F i x₀).symm.trans hx
  have e' : FunctorExtGroup.pb (FreeAbelianFunctor.map η) x₀ = 0 := (FunctorExtGroup.sl_bij (ptη k') ptη_isTot F i).1 (e.trans (map_zero _).symm)
  have e'' := core hη hs F (fun q y => h _ n q (lzero hm hs hp) y) i x₀ e'
  have := congrArg (FunctorExtGroup.sl (ptη k) F i) e''
  rwa [map_nsmul, map_zero] at this
end EichlerShimuraIwahori
end
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Ideal PadicHodge PerfectRingCohomology
noncomputable section
namespace EichlerShimuraIwahori.PiecewiseVanishing
section
variable {C : Type 1} [Category.{0} C] {E E' : Fab C} {q : ℕ}
def slA (h : C ⥤ Type) (E : Fab C) (q : ℕ) :
    Ext.{2} (FreeAbelianFunctor.obj h) E q →+ Ext.{2} (ZZ h.Elements) (CategoryOfElements.π h ⋙ E) q :=
  AddMonoidHom.mk' (fun z => (Ext.mk₀ (X := ZZ h.Elements) (Y := CategoryOfElements.π h ⋙ FreeAbelianFunctor.obj h)
    (FreeAbelianFunctor.map (ptη h))).comp (extWhiskerHom (CategoryOfElements.π h) z) (zero_add q))
    fun x y => by rw [map_add, Ext.comp_add]
theorem extToElements_eq (h : C ⥤ Type) (z : Ext.{2} (FreeAbelianFunctor.obj h) E q) : slA h E q z =
    (Ext.mk₀ (X := ZZ h.Elements) (Y := CategoryOfElements.π h ⋙ FreeAbelianFunctor.obj h)
    (FreeAbelianFunctor.map (ptη h))).comp (extWhiskerHom (CategoryOfElements.π h) z) (zero_add q) := rfl
theorem extToElements_comp_whiskerLeft (h : C ⥤ Type) (z : Ext.{2} (FreeAbelianFunctor.obj h) E q) (u : E ⟶ E') :
    (slA h E q z).comp (Ext.mk₀ (Functor.whiskerLeft (CategoryOfElements.π h) u)) (add_zero q) =
      slA h E' q (z.comp (Ext.mk₀ u) (add_zero q)) := by
  rw [extToElements_eq, extToElements_eq, extWhiskerHom_postcomp, Ext.comp_assoc_of_third_deg_zero]
theorem extToElements_precomp {h : C ⥤ Type} {P : Fab C} (t : FreeAbelianFunctor.obj h ⟶ P) (z : Ext.{2} P E q) :
    slA h E q ((Ext.mk₀ t).comp z (zero_add q)) =
      (Ext.mk₀ (X := ZZ h.Elements) (Y := CategoryOfElements.π h ⋙ P)
        (FreeAbelianFunctor.map (ptη h) ≫ Functor.whiskerLeft (CategoryOfElements.π h) t)).comp
        (extWhiskerHom (CategoryOfElements.π h) z) (zero_add q) := by
  rw [extToElements_eq, extWhiskerHom_comp, extWhiskerHom_mk_zero]
  exact Ext.mk₀_comp_mk₀_assoc _ _ _
theorem restrict_extToElements {h h' : C ⥤ Type} (η : h' ⟶ h) (z : Ext.{2} (FreeAbelianFunctor.obj h) E q) :
    (extWhiskerHom (CategoryOfElements.map η) (slA h E q z) :
      Ext.{2} (ZZ h'.Elements) (CategoryOfElements.π h' ⋙ E) q) =
      slA h' E q ((Ext.mk₀ (FreeAbelianFunctor.map η)).comp z (zero_add q)) := by
  rw [extToElements_precomp, extToElements_eq, extWhiskerHom_comp]
  erw [extWhiskerHom_mk_zero]
  have hr : extWhiskerHom (CategoryOfElements.map η) (extWhiskerHom (CategoryOfElements.π h) z) =
      extWhiskerHom (CategoryOfElements.map η ⋙ CategoryOfElements.π h) z := (extRestrict_comp _ _ q _ z).symm
  rw [hr]
  have e : Functor.whiskerLeft (CategoryOfElements.map η) (ptη h) =
      ptη h' ≫ Functor.whiskerLeft (CategoryOfElements.π h') η := by
    ext c y; rfl
  have e2 := (congrArg FreeAbelianFunctor.map e).trans (FreeAbelianFunctor.map_comp (ptη h') (Functor.whiskerLeft (CategoryOfElements.π h') η))
  exact congrArg (fun u : ZZ h'.Elements ⟶ CategoryOfElements.π h' ⋙ FreeAbelianFunctor.obj h =>
    (Ext.mk₀ u).comp (extWhiskerHom (CategoryOfElements.π h') z) (zero_add q)) e2
theorem tw_post {C' : Type 1} [Category.{0} C'] {G : C ⥤ C'} (τ : G ⟶ G) {P F : Fab C'}
    (a : G ⋙ F ⟶ E) (φ : E ⟶ E) (e : CrystallinePoincareLemma.CrystallineGluing.tw τ F ≫ a = a ≫ φ) (x : Ext.{2} P F q) :
    ((extWhiskerHom G x).comp (Ext.mk₀ a) (add_zero q)).comp (Ext.mk₀ φ) (add_zero q) =
      (Ext.mk₀ (CrystallinePoincareLemma.CrystallineGluing.tw τ P)).comp ((extWhiskerHom G x).comp (Ext.mk₀ a) (add_zero q)) (zero_add q) := by
  rw [post_post, ← e, ← post_post, CrystallinePoincareLemma.CrystallineGluing.ext_nat, Ext.comp_assoc_of_third_deg_zero]
theorem sum_pre {P P' : Fab C} {J : Type} [Fintype J] (m : J → ℤ) (u : J → (P' ⟶ P))
    (z : Ext.{2} P E q) : ∑ a, m a • (Ext.mk₀ (u a)).comp z (zero_add q) =
      (Ext.mk₀ (∑ a, m a • u a)).comp z (zero_add q) := by
  let Ψ : (P' ⟶ P) →+ Ext.{2} P' E q := AddMonoidHom.mk' (fun u => (Ext.mk₀ u).comp z (zero_add q))
    fun u v => by rw [Ext.mk₀_add, Ext.add_comp]
  change ∑ a, m a • Ψ (u a) = Ψ _
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => (map_zsmul _ _ _).symm
end
theorem fib_sum {J Z M : Type*} [Fintype J] [AddCommGroup M] (m : J → ℤ) (z : J → Z) (w : J → M)
    (Q : J → Z → Prop) [∀ a t, Decidable (Q a t)] (hQ : ∀ a t, Q a t ↔ t = z a)
    (hw : ∀ a b, z a = z b → w a = w b) (h : ∀ t, ∑ a, (if Q a t then m a else 0) = 0) :
    ∑ a, m a • w a = 0 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image z) (g := z)
    fun a _ => Finset.mem_image_of_mem _ (Finset.mem_univ a)]
  refine Finset.sum_eq_zero fun t ht => ?_
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 ht
  rw [Finset.sum_congr rfl (g := fun a => m a • w b) fun a ha => by
    rw [hw a b (Finset.mem_filter.1 ha).2], ← Finset.sum_smul, Finset.sum_filter]
  have := h (z b)
  simp only [hQ, eq_comm (a := z b)] at this
  rw [this, zero_smul]
variable {p : ℕ} [Fact p.Prime]
theorem piecewise_imp {c : PerfectTestObject p} {P Q : ∀ c' : PerfectTestObject p, (c ⟶ c') → Prop} (h : HoldsOnIdempotentPieces c P)
    (e : ∀ c' v, P c' v → Q c' v) : HoldsOnIdempotentPieces c Q := by
  obtain ⟨k, u, hu, h⟩ := h
  exact ⟨k, u, hu, fun i c' v hv => e _ _ (h i c' v hv)⟩
theorem piecewise_of_forall_hom {c : PerfectTestObject p} {P : ∀ c' : PerfectTestObject p, (c ⟶ c') → Prop} (e : ∀ c' v, P c' v) : HoldsOnIdempotentPieces c P :=
  ⟨1, fun _ => 1, ⟨⟨fun _ => IsIdempotentElem.one, Subsingleton.pairwise⟩, by simp⟩,
    fun _ c' v _ => e c' v⟩
theorem idem_one {A : Type} [CommRing A] {a b : A} (ha : IsIdempotentElem a) (h : a * b = 1) : a = 1 := by
  have := congrArg (· * b) ha.eq
  simp only [mul_assoc, h, mul_one] at this
  exact this
theorem piecewise_and_intro {c : PerfectTestObject p} {P Q : ∀ c' : PerfectTestObject p, (c ⟶ c') → Prop} (h : HoldsOnIdempotentPieces c P) (h' : HoldsOnIdempotentPieces c Q) :
    HoldsOnIdempotentPieces c fun c' v => P c' v ∧ Q c' v := by
  obtain ⟨k, u, hu, h⟩ := h
  obtain ⟨l, w, hw, h'⟩ := h'
  have H : CompleteOrthogonalIdempotents fun x : Fin k × Fin l => u x.1 * w x.2 := by
    refine ⟨⟨fun x => (hu.idem _).mul (hw.idem _), fun x y e => ?_⟩, ?_⟩
    · by_cases e1 : x.1 = y.1
      · have e2 : x.2 ≠ y.2 := fun e2 => e (Prod.ext e1 e2)
        have := hw.ortho e2
        linear_combination (u x.1 * u y.1) * this
      · have := hu.ortho e1
        linear_combination (w x.2 * w y.2) * this
    · rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, hw.complete, mul_one, hu.complete]
  refine ⟨k * l, _, (CompleteOrthogonalIdempotents.equiv finProdFinEquiv.symm).2 H, fun i c' v hv => ?_⟩
  simp only [Function.comp_apply, map_mul] at hv
  exact ⟨h _ c' v (idem_one ((hu.idem _).map v.g) hv),
    h' _ c' v (idem_one ((hw.idem _).map v.g) ((mul_comm _ _).trans hv))⟩
theorem van (hz : LocallyZeroVanishing p) {h : PerfectTestObject p ⥤ Type} {P : Fab (PerfectTestObject p)} (u : FreeAbelianFunctor.obj h ⟶ P)
    (hu : ∀ c (y : h.obj c), HoldsOnIdempotentPieces c fun c' v =>
      u.app c' (FreeAbelianGroup.of (ULift.up (h.map v y))) = 0) {n q : ℕ}
    (z : Ext.{2} P ((ab (AmaxRing p)).obj (PerfectTestObject.pf p ⋙ AmaxModPowFunctor p n)) q) : (Ext.mk₀ u).comp z (zero_add q) = 0 := by
  have h1 : ∀ c (w : (FreeAbelianFunctor.obj h).obj c), HoldsOnIdempotentPieces c fun c' v => u.app c' ((FreeAbelianFunctor.obj h).map v w) = 0 := by
    intro c w
    induction w using FreeAbelianGroup.induction_on with
    | zero => exact piecewise_of_forall_hom fun c' v => (congrArg (u.app c') (map_zero ((FreeAbelianFunctor.obj h).map v).hom)).trans (map_zero _)
    | of y => exact hu c y.down
    | neg y ih => exact piecewise_imp ih fun c' v e => by erw [map_neg, map_neg, e, neg_zero]
    | add a b ha hb => exact piecewise_imp (piecewise_and_intro ha hb) fun c' v e => by erw [map_add, map_add, e.1, e.2, add_zero]
  have hN : IsPiecewiseZero (Limits.image u) := fun c x => by
    have s : Function.Surjective ((factorThruImage u).app c) :=
      (AddCommGrpCat.epi_iff_surjective _).1 inferInstance
    obtain ⟨w, rfl⟩ := s x
    refine piecewise_imp (h1 c w) fun c' v e => ?_
    have i : Function.Injective ((Limits.image.ι u).app c') :=
      (AddCommGrpCat.mono_iff_injective _).1 inferInstance
    refine i ?_
    rw [map_zero, ← e, ← NatTrans.naturality_apply]
    exact congrArg (fun t : FreeAbelianFunctor.obj h ⟶ P => t.app c' ((FreeAbelianFunctor.obj h).map v w)) (Limits.image.fac u)
  have h0 := hz _ n q hN ((Ext.mk₀ (Limits.image.ι u)).comp z (zero_add q))
  rw [← Limits.image.fac u, ← Ext.mk₀_comp_mk₀_assoc]
  exact (congrArg (fun t => (Ext.mk₀ (factorThruImage u)).comp t (zero_add q)) h0).trans
    (Ext.comp_zero _ _ _ _ _)
end EichlerShimuraIwahori.PiecewiseVanishing
end
end
section
open CategoryTheory Ideal PadicHodge PerfectRingCohomology PerfectRingCohomology.CrystallinePoincareLemma
noncomputable section
namespace EichlerShimuraIwahori.FrobeniusKernelTau
variable {p : ℕ} [Fact p.Prime]
theorem frob_pow_mem_tI (B : Pf p) (k : ℕ) : ∀ x ∈ B.tI, (B.frob.toRingHom ^ k) x ∈ B.tI := fun x hx => by
  rw [frob_pow]
  exact pow_mem_of_mem _ hx _ (pow_pos (Fact.out : p.Prime).pos _)
def fkM (B : Pf p) (k : ℕ) : B.M →+* B.M := Pf.mM (B.frob.toRingHom ^ k) (frob_pow_mem_tI B k)
theorem periodRingMap_congr {B C : Pf p} (s t : B.T →+* C.T) (e : s = t) (hs ht) (y : B.M) :
    Pf.mM s hs y = Pf.mM t ht y := by subst e; rfl
theorem periodFrobeniusIterate_zero (B : Pf p) (y : B.M) : fkM B 0 y = y :=
  (periodRingMap_congr _ (RingHom.id _) rfl _ (fun _ h => h) y).trans (Pf.mM_id_apply _ y)
theorem periodFrobeniusIterate_succ (B : Pf p) (k : ℕ) (y : B.M) :
    Pf.mM B.frob.toRingHom (frob_mem_ideal_of_mem B) (fkM B k y) = fkM B (k + 1) y :=
  (Pf.amaxMap_comp _ _ (frob_pow_mem_tI B k) (frob_mem_ideal_of_mem B) (fun x hx => frob_mem_ideal_of_mem B _ (frob_pow_mem_tI B k x hx)) y).trans
    (periodRingMap_congr _ _ (by rw [pow_succ', RingHom.mul_def]) _ _ y)
theorem periodFrobeniusIterate_naturality {B C : Pf p} (a : B ⟶ C) (k : ℕ) (y : B.M) :
    fkM C k (Pf.mM a.f a.tI y) = Pf.mM a.f a.tI (fkM B k y) :=
  (Pf.amaxMap_comp _ _ a.tI (frob_pow_mem_tI C k) (fun x hx => frob_pow_mem_tI C k _ (a.tI x hx)) y).trans
    ((periodRingMap_congr _ _ (RingHom.ext fun t => by simp only [RingHom.comp_apply, frob_pow, map_pow]) _ _ y).trans
      (Pf.amaxMap_comp _ _ (frob_pow_mem_tI B k) a.tI (fun x hx => a.tI _ (frob_pow_mem_tI B k x hx)) y).symm)
theorem periodFrobeniusIterate_algebraMap (B : Pf p) (k : ℕ) (x : WittVector p B.T) :
    fkM B k (algebraMap _ B.M x) = algebraMap _ B.M (WittVector.map (B.frob.toRingHom ^ k) x) :=
  mM_algebraMap_eq_algebraMap_map _ _ x
theorem prime_dvd_periodFrobeniusIterate_sub_pow (B : Pf p) (k : ℕ) (x : WittVector p B.T) :
    (p : B.M) ∣ fkM B k (algebraMap _ B.M x) - algebraMap _ B.M x ^ p ^ k := by
  rw [periodFrobeniusIterate_algebraMap, ← map_pow, ← map_sub]
  refine alg_mem B _ ?_
  rw [← WittVector.constantCoeff_apply, map_sub, map_pow, WittVector.constantCoeff_apply,
    WittVector.constantCoeff_apply, WittVector.map_coeff, frob_pow, sub_self]
  exact zero_mem _
def phT (p : ℕ) [Fact p.Prime] (n k : ℕ) :
    (ab (AmaxRing p)).obj (PerfectTestObject.pf p ⋙ AmaxModPowFunctor p n) ⟶ (ab (AmaxRing p)).obj (PerfectTestObject.pf p ⋙ AmaxModPowFunctor p n) where
  app c := AddCommGrpCat.ofHom ((AddEquiv.ulift (α := c.toPf.AmaxModPow n)).symm.toAddMonoidHom.comp
    ((Pf.amaxQuotientMap _ (frob_pow_mem_tI c.toPf k) n).toAddMonoidHom.comp
      (AddEquiv.ulift (α := c.toPf.AmaxModPow n)).toAddMonoidHom))
  naturality c c' a := AddCommGrpCat.ext fun x => congrArg ULift.up (by
    obtain ⟨x⟩ := x
    obtain ⟨y, rfl⟩ := c.toPf.amaxQuotientMk_surjective n x
    exact congrArg (c'.toPf.mq n) (periodFrobeniusIterate_naturality a.f k y))
theorem whiskerLeft_frobeniusPow_zero (h : PerfectTestObject p ⥤ Type) (n : ℕ) :
    Functor.whiskerLeft (CategoryOfElements.π h) (phT p n 0) = 𝟙 _ :=
  NatTrans.ext (funext fun c => AddCommGrpCat.ext fun x => by
    obtain ⟨x⟩ := x
    obtain ⟨y, rfl⟩ := c.1.toPf.amaxQuotientMk_surjective n x
    exact congrArg (fun t => ULift.up (c.1.toPf.mq n t)) (periodFrobeniusIterate_zero _ y))
theorem whiskerLeft_frobeniusPow_succ (h : PerfectTestObject p ⥤ Type) (n k : ℕ) :
    Functor.whiskerLeft (CategoryOfElements.π h) (phT p n k) ≫ phA h n =
      Functor.whiskerLeft (CategoryOfElements.π h) (phT p n (k + 1)) :=
  NatTrans.ext (funext fun c => AddCommGrpCat.ext fun x => by
    obtain ⟨x⟩ := x
    obtain ⟨y, rfl⟩ := c.1.toPf.amaxQuotientMk_surjective n x
    exact congrArg (fun t => ULift.up (c.1.toPf.mq n t)) (periodFrobeniusIterate_succ _ k y))
theorem frobenius_iterate_eq_ext_comp (h : PerfectTestObject p ⥤ Type) (i n k : ℕ) (y : MHh h i n) : (phM h i n)^[k] y =
    Abelian.Ext.comp y (Abelian.Ext.mk₀ (Functor.whiskerLeft (CategoryOfElements.π h) (phT p n k)))
      (add_zero i) := by
  induction k with
  | zero => rw [whiskerLeft_frobeniusPow_zero]; exact (Abelian.Ext.comp_mk₀_id y).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← whiskerLeft_frobeniusPow_succ]
    exact post_post _ _ _
def frZ (S : Type) [CommRing S] (h : (p : S) = 0) : S →+* S where
  toFun x := x ^ p
  map_one' := one_pow _
  map_mul' _ _ := mul_pow _ _ _
  map_zero' := zero_pow (Fact.out : p.Prime).ne_zero
  map_add' x y := by
    obtain ⟨r, e⟩ := exists_add_pow_prime_eq (Fact.out : p.Prime) x y
    rw [e, h]; ring
theorem charFrobenius_pow_apply (S : Type) [CommRing S] (h : (p : S) = 0) (m : ℕ) (x : S) :
    (frZ S h ^ m) x = x ^ p ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, ih, pow_succ, pow_mul]; rfl
theorem quo_p (A : Type) [CommRing A] : (p : A ⧸ span {(p : A)}) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk _)]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (mem_span_singleton_self _)
def sig (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] (k : ℕ) : A →+* A ⧸ span {(p : A)} :=
  (frZ _ (quo_p (p := p) A) ^ k).comp (Ideal.Quotient.mk _)
theorem sig_eq (A : Type) [CommRing A] (k : ℕ) (a : A) :
    sig p A k a = Ideal.Quotient.mk _ (a ^ p ^ k) := by
  rw [sig, RingHom.comp_apply, charFrobenius_pow_apply, map_pow]
theorem frPt_iff {A : Type} [CommRing A] {X : AlgebraicGeometry.Scheme.{0}} (k : ℕ) (x : UnitarySimilitudeShimura.Sp A ⟶ X) (z) :
    FrPt p k x z ↔ z = UnitarySimilitudeShimura.spectrumMap₂ (sig p A k) ≫ x :=
  ⟨fun ⟨σ, h, e⟩ => by rw [e, show σ = sig p A k from RingHom.ext fun a => (h a).trans (sig_eq A k a).symm],
    fun e => ⟨_, sig_eq A k, e⟩⟩
def quotientLiftModP (c : PerfectTestObject p) (m : ℕ) : c.A ⧸ span {(p : c.A)} →+* c.M ⧸ span {(p : c.M)} :=
  Ideal.Quotient.lift _ (lam c m) fun a ha => by
    obtain ⟨b, rfl⟩ := mem_span_singleton.1 ha
    rw [map_mul, map_natCast, quo_p, zero_mul]
theorem lamq_sig_eq_lam_pow (c : PerfectTestObject p) (m k : ℕ) (a : c.A) : quotientLiftModP c m (sig p c.A k a) = lam c m a ^ p ^ k := by
  rw [sig_eq, quotientLiftModP, Ideal.Quotient.lift_mk, map_pow]
variable {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} (D : ResidueFieldData ι)
theorem res_pow (hb : Base ι) {f₀ : ℕ} (h : ResidueFieldDegreeDivides (Fix ι) f₀) (a : D.k) : a ^ p ^ f₀ = a := by
  obtain ⟨r, rfl⟩ := D.surj a
  obtain ⟨_, hd⟩ := hb.dvr
  obtain ⟨b, e⟩ := hb.alg r
  have h1 : ‖b ^ p ^ f₀ - b‖ < 1 := h.2 b (fun g hg => by
    have e1 : σC g (ι r : ℂ_[p]) = ι r := congrArg Subtype.val (hg r)
    rw [e, σC_coe] at e1
    exact UniformSpace.Completion.coe_injective _ e1) (by
    rw [← PadicComplex.norm_extends, ← e]; exact CrystallineGluing.norm_coe_padicComplexInteger_le_one _)
  have h2 : ¬ IsUnit (r ^ p ^ f₀ - r) := fun u => by
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.1 (u.map ι)
    have e2 : ((ι (r ^ p ^ f₀ - r) : PadicComplexIntegers₃ p) : ℂ_[p]) = ((b ^ p ^ f₀ - b : Qp p) : ℂ_[p]) := by
      rw [map_sub, map_pow]
      change (ι r : ℂ_[p]) ^ p ^ f₀ - ι r = algebraMap (Qp p) ℂ_[p] (b ^ p ^ f₀ - b)
      rw [e, map_sub, map_pow]; rfl
    have e3 := congrArg (fun t : PadicComplexIntegers₃ p => ‖(t : ℂ_[p])‖) hv
    simp only [MulMemClass.coe_mul, norm_mul, OneMemClass.coe_one, norm_one] at e3
    rw [e2, PadicComplex.norm_extends] at e3
    have := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h1 (CrystallineGluing.norm_coe_padicComplexInteger_le_one v)
    exact this.ne e3
  have h3 : r ^ p ^ f₀ - r ∈ RingHom.ker D.π := by
    rw [IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective D.π D.surj)]
    exact (IsLocalRing.mem_maximalIdeal _).2 h2
  rw [RingHom.mem_ker, map_sub, map_pow, sub_eq_zero] at h3
  exact h3
theorem res_pow' (hb : Base ι) {f₀ : ℕ} (h : ResidueFieldDegreeDivides (Fix ι) f₀) {k : ℕ} (hk : f₀ ∣ k) (a : D.k) :
    a ^ p ^ k = a := by
  obtain ⟨j, rfl⟩ := hk
  induction j with
  | zero => simp
  | succ j ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, res_pow D hb h]
variable {k : ℕ} (hk : ∀ a : D.k, a ^ p ^ k = a)
include hk in
theorem periodFrobeniusIterate_fixes_coefficients (B : Pf p) (x : D.W) :
    fkM B k (algebraMap (AmaxRing p) B.M (D.ω₀ x)) = algebraMap (AmaxRing p) B.M (D.ω₀ x) := by
  have e : algebraMap (AmaxRing p) B.M (D.ω₀ x) =
      algebraMap (WittVector p B.T) B.M (WittVector.map B.s (WittVector.map D.κ x)) :=
    mM_algebraMap_eq_algebraMap_map B.perfectStructureMap.f B.perfectStructureMap.tI (WittVector.map D.κ x)
  rw [e, periodFrobeniusIterate_algebraMap]
  refine congrArg _ (WittVector.ext fun n => ?_)
  simp only [WittVector.map_coeff, frob_pow]
  rw [← map_pow]
  refine congrArg B.s ?_
  change D.κ (WittVector.coeff (p := p) x n) ^ p ^ k = D.κ (WittVector.coeff (p := p) x n)
  rw [← map_pow, hk]
def tau : D.G ⟶ D.G where
  app c := ⟨fkM c.toPf k, RingHom.ext fun x => periodFrobeniusIterate_fixes_coefficients D hk c.toPf x, by
    change span {(p : c.toPf.M)} ≤ (span {(p : c.toPf.M)}).comap (fkM c.toPf k)
    simp [span_le]⟩
  naturality _ _ a := Th.Hom.ext (RingHom.ext fun y => periodFrobeniusIterate_naturality a.f k y)
set_option maxHeartbeats 1000000 in
theorem tau_a (n : ℕ) : CrystallineGluing.tw (tau D hk) ((ab D.W).obj (ThickeningModPowModule p D.W n)) ≫ D.a n = D.a n ≫ phT p n k :=
  NatTrans.ext (funext fun c => AddCommGrpCat.ext fun x => by
    obtain ⟨x⟩ := x
    obtain ⟨y, rfl⟩ := c.toPf.amaxQuotientMk_surjective n x
    rfl)
set_option maxHeartbeats 1000000 in
theorem tau_lam (c : PerfectTestObject p) :
    ((tau D hk).app c).q.comp (lam c D.m) = (quotientLiftModP c D.m).comp (sig p c.A k) := RingHom.ext fun a => by
  obtain ⟨x, rfl⟩ := c.surj a
  refine Eq.trans ?_ (lamq_sig_eq_lam_pow c D.m k _).symm
  refine (congrArg ((tau D hk).app c).q (lam_θ c D.m x)).trans ?_
  rw [lam_θ]
  exact (Ideal.Quotient.eq.2 (mem_span_singleton.2 (prime_dvd_periodFrobeniusIterate_sub_pow c.toPf k _))).trans (map_pow _ _ _)
end EichlerShimuraIwahori.FrobeniusKernelTau
end
end
section
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry Ideal UnitarySimilitudeShimura PadicHodge PerfectRingCohomology CC PerfectRingCohomology.CrystallinePoincareLemma PerfectRingCohomology.CrystallinePoincareLemma.CrystallineGluing
noncomputable section
namespace EichlerShimuraIwahori.CongruenceTermClasses
open PiecewiseVanishing FrobeniusKernelTau
section
variable {C C' : Type 1} [Category.{0} C] [Category.{0} C'] {E : Fab C} {q : ℕ} (G : C ⥤ C')
  {P F : Fab C'} (a : G ⋙ F ⟶ E) {h h' : C ⥤ Type} (t : FreeAbelianFunctor.obj h ⟶ G ⋙ P)
theorem beta_eq (ψ : ZZ h.Elements ⟶ (_root_.CategoryTheory.CategoryOfElements.π h ⋙ G) ⋙ P)
    (e : (FreeAbelianFunctor.map (ptη h) : ZZ h.Elements ⟶ _root_.CategoryTheory.CategoryOfElements.π h ⋙ FreeAbelianFunctor.obj h) ≫
      Functor.whiskerLeft (_root_.CategoryTheory.CategoryOfElements.π h) t = ψ) (x : _root_.CategoryTheory.Abelian.Ext.{2} P F q) :
    ((Ext.mk₀ ψ).comp (extWhiskerHom (_root_.CategoryTheory.CategoryOfElements.π h ⋙ G) x) (zero_add q)).comp
      (Ext.mk₀ (X := (_root_.CategoryTheory.CategoryOfElements.π h ⋙ G) ⋙ F) (Y := _root_.CategoryTheory.CategoryOfElements.π h ⋙ E)
        (Functor.whiskerLeft (_root_.CategoryTheory.CategoryOfElements.π h) a)) (add_zero q) =
    slA h E q ((Ext.mk₀ t).comp ((extWhiskerHom G x).comp (Ext.mk₀ a) (add_zero q)) (zero_add q)) := by
  subst e
  rw [extToElements_precomp, extWhiskerHom_postcomp, extRestrict_comp G (_root_.CategoryTheory.CategoryOfElements.π h) q P x]
  exact Ext.comp_assoc_of_third_deg_zero _ _ _ _
theorem term_eq (η : h' ⟶ h) (τ : G ⟶ G) (φ : E ⟶ E) (e : tw τ F ≫ a = a ≫ φ) (x : _root_.CategoryTheory.Abelian.Ext.{2} P F q) :
    (extWhiskerHom (_root_.CategoryTheory.CategoryOfElements.map η) ((slA h E q ((Ext.mk₀ t).comp
      ((extWhiskerHom G x).comp (Ext.mk₀ a) (add_zero q)) (zero_add q))).comp
        (Ext.mk₀ (Functor.whiskerLeft (_root_.CategoryTheory.CategoryOfElements.π h) φ)) (add_zero q)) :
      _root_.CategoryTheory.Abelian.Ext.{2} (ZZ h'.Elements) (_root_.CategoryTheory.CategoryOfElements.π h' ⋙ E) q) =
    slA h' E q ((Ext.mk₀ (FreeAbelianFunctor.map η ≫ t ≫ tw τ P)).comp
      ((extWhiskerHom G x).comp (Ext.mk₀ a) (add_zero q)) (zero_add q)) := by
  rw [extToElements_comp_whiskerLeft, restrict_extToElements, Ext.comp_assoc_of_third_deg_zero, tw_post τ a φ e,
    Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc, Category.assoc]
end
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {X : SmallScheme₃} {f : X ⟶ _root_.UnitarySimilitudeShimura.Sp R₀} {r : ℕ}
  {P : FiniteMapToProjectiveSpace f r} {ι : R₀ →+* PadicComplexIntegers₃ p} (D : _root_.PerfectRingCohomology.CrystallinePoincareLemma.ResidueFieldData ι) (ha : _root_.PerfectRingCohomology.ChartCoverNerve.Aff P) (hc : _root_.PerfectRingCohomology.ChartCoverNerve.Cov ha ι)
def tP : _root_.PerfectRingCohomology.pt ι f ⟶ D.G ⋙ _root_.PerfectRingCohomology.CrystallinePoincareLemma.CrystallineGluing.hT D.ν (ChartCoverNerve.v ha 0) where
  app c := TypeCat.ofHom fun x => (tT D ha hc).app (CategoryTheory.Functor.elementsMk _ (c) ( x)) ⟨⟩
  naturality c c' u := by
    ext x
    exact NatTrans.naturality_apply (tT D ha hc) (X := (CategoryTheory.Functor.elementsMk _ (c) ( x))) (Y := (CategoryTheory.Functor.elementsMk _ (c') ( (_root_.PerfectRingCohomology.pt ι f).map u x))) ⟨u, rfl⟩ ⟨⟩
theorem whiskerLeft_tP_eq_tT : ptη (_root_.PerfectRingCohomology.pt ι f) ≫ Functor.whiskerLeft (_root_.CategoryTheory.CategoryOfElements.π (_root_.PerfectRingCohomology.pt ι f)) (tP D ha hc) =
    tT D ha hc := by
  ext c y; (first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim))
variable {k : ℕ} (hk : ∀ a : D.k, a ^ p ^ k = a)
def tK : _root_.PerfectRingCohomology.pt ι f ⟶ D.G ⋙ _root_.PerfectRingCohomology.CrystallinePoincareLemma.CrystallineGluing.hT D.ν (ChartCoverNerve.v ha 0) :=
  tP D ha hc ≫ Functor.whiskerRight (_root_.EichlerShimuraIwahori.FrobeniusKernelTau.tau D hk) (_root_.PerfectRingCohomology.CrystallinePoincareLemma.CrystallineGluing.hT D.ν (ChartCoverNerve.v ha 0))
theorem tK_app_val (c : PerfectTestObject p) (x : (_root_.PerfectRingCohomology.pt ι f).obj c) :
    ((tK D ha hc hk).app c x).1 = spectrumMap₂ (quotientLiftModP c D.m) ≫ spectrumMap₂ (sig p c.A k) ≫ x.1 := by
  (try (change spectrumMap₂ ((_root_.EichlerShimuraIwahori.FrobeniusKernelTau.tau D hk).app c).q ≫ spectrumMap₂ (_root_.PerfectRingCohomology.CrystallinePoincareLemma.lam c D.m) ≫ x.1 = _))
  have e : spectrumMap₂ ((_root_.EichlerShimuraIwahori.FrobeniusKernelTau.tau D hk).app c).q ≫ spectrumMap₂ (_root_.PerfectRingCohomology.CrystallinePoincareLemma.lam c D.m) = spectrumMap₂ (quotientLiftModP c D.m) ≫ spectrumMap₂ (sig p c.A k) :=
    (ChartNerveMaps.specMap_comp₉ _ _).symm.trans ((congrArg spectrumMap₂ (tau_lam D hk c)).trans (ChartNerveMaps.specMap_comp₉ _ _))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ x.1) e).trans (Category.assoc _ _ _))
def cls (i n : ℕ) (x : FunctorExtGroup (FreeAbelianFunctor.obj (_root_.PerfectRingCohomology.CrystallinePoincareLemma.CrystallineGluing.hT D.ν (ChartCoverNerve.v ha 0))) (ThickeningModPowModule p D.W n) i) :
    _root_.CategoryTheory.Abelian.Ext.{2} (FreeAbelianFunctor.obj (D.G ⋙ _root_.PerfectRingCohomology.CrystallinePoincareLemma.CrystallineGluing.hT D.ν (ChartCoverNerve.v ha 0))) ((ab (AmaxRing p)).obj (PerfectTestObject.pf p ⋙ AmaxModPowFunctor p n)) i :=
  (extWhiskerHom D.G (P := FreeAbelianFunctor.obj (_root_.PerfectRingCohomology.CrystallinePoincareLemma.CrystallineGluing.hT D.ν (ChartCoverNerve.v ha 0))) (Y := (ab D.W).obj (ThickeningModPowModule p D.W n)) x).comp
    (Ext.mk₀ (D.a n)) (add_zero i)
end EichlerShimuraIwahori.CongruenceTermClasses
end
end
section
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry Ideal UnitarySimilitudeShimura PadicHodge PerfectRingCohomology CC PerfectRingCohomology.CrystallinePoincareLemma PerfectRingCohomology.CrystallinePoincareLemma.CrystallineGluing
noncomputable section
namespace EichlerShimuraIwahori.RestrictedHeckeTerms
open PiecewiseVanishing FrobeniusKernelTau CongruenceTermClasses
section
variable {C C' : Type 1} [Category.{0} C] [Category.{0} C'] {R R' : Type} [CommRing R] [CommRing R']
def sliceComparisonModule (h : C ⥤ Type) (M : C ⥤ ModuleCat.{0} R) (q : ℕ) : _root_.CategoryTheory.Abelian.Ext.{2} (FreeAbelianFunctor.obj h) ((ab R).obj M) q →+
    FunctorExtGroup (ZZ h.Elements) (_root_.CategoryTheory.CategoryOfElements.π h ⋙ M) q := slA h ((ab R).obj M) q
def elementsCohomologyRestrict {h h' : C ⥤ Type} (η : h' ⟶ h) (M : C ⥤ ModuleCat.{0} R) (q : ℕ) :
    FunctorExtGroup (ZZ h.Elements) (_root_.CategoryTheory.CategoryOfElements.π h ⋙ M) q →ₗ[R] FunctorExtGroup (ZZ h'.Elements) (_root_.CategoryTheory.CategoryOfElements.π h' ⋙ M) q :=
  _root_.PerfectRingCohomology.FunctorExtGroup.res (P := ZZ h.Elements) (F := _root_.CategoryTheory.CategoryOfElements.π h ⋙ M) (_root_.CategoryTheory.CategoryOfElements.map η)
def elementsCohomologyPostcomp (h : C ⥤ Type) (M : C ⥤ ModuleCat.{0} R) (φ : (ab R).obj M ⟶ (ab R).obj M) (q : ℕ)
    (y : FunctorExtGroup (ZZ h.Elements) (_root_.CategoryTheory.CategoryOfElements.π h ⋙ M) q) :
    FunctorExtGroup (ZZ h.Elements) (_root_.CategoryTheory.CategoryOfElements.π h ⋙ M) q :=
  _root_.CategoryTheory.Abelian.Ext.comp y (Ext.mk₀ (Functor.whiskerLeft (_root_.CategoryTheory.CategoryOfElements.π h) φ)) (add_zero q)
def restrictedExtClass (G : C ⥤ C') {P : Fab C'} {F : C' ⥤ ModuleCat.{0} R'} {M : C ⥤ ModuleCat.{0} R}
    (a : (ab R').obj (G ⋙ F) ⟶ (ab R).obj M) {q : ℕ} (x : FunctorExtGroup P F q) : _root_.CategoryTheory.Abelian.Ext.{2} (G ⋙ P) ((ab R).obj M) q :=
  (extWhiskerHom G (P := P) (Y := (ab R').obj F) x).comp (Ext.mk₀ (X := G ⋙ (ab R').obj F) a) (add_zero q)
theorem elementsCohomologyRestrict_postcomp (G : C ⥤ C') {H : C' ⥤ Type} {F : C' ⥤ ModuleCat.{0} R'} {M : C ⥤ ModuleCat.{0} R}
    (a : (ab R').obj (G ⋙ F) ⟶ (ab R).obj M) {h h' : C ⥤ Type} (t : h ⟶ G ⋙ H)
    (ψ : (Functor.const _).obj PUnit ⟶ (_root_.CategoryTheory.CategoryOfElements.π h ⋙ G) ⋙ H)
    (e : ptη h ≫ Functor.whiskerLeft (_root_.CategoryTheory.CategoryOfElements.π h) t = ψ) {σ : R' →+* R}
    (a' : (ab R').obj ((_root_.CategoryTheory.CategoryOfElements.π h ⋙ G) ⋙ F) ⟶ (ab R).obj (_root_.CategoryTheory.CategoryOfElements.π h ⋙ M))
    (ea : a' = Functor.whiskerLeft (_root_.CategoryTheory.CategoryOfElements.π h) a) (hs : Semi σ a')
    (η : h' ⟶ h) (τ : G ⟶ G) (φ : (ab R).obj M ⟶ (ab R).obj M)
    (eφ : tw τ ((ab R').obj F) ≫ a = a ≫ φ) (q : ℕ) (x : FunctorExtGroup (FreeAbelianFunctor.obj H) F q) :
    elementsCohomologyRestrict η M q (elementsCohomologyPostcomp h M φ q (_root_.PerfectRingCohomology.CrystallinePoincareLemma.cmp (_root_.CategoryTheory.CategoryOfElements.π h ⋙ G) (P := FreeAbelianFunctor.obj H) (P' := ZZ h.Elements)
      (FreeAbelianFunctor.map ψ) a' hs q x)) =
    sliceComparisonModule h' M q ((Ext.mk₀ (FreeAbelianFunctor.map (η ≫ t ≫ Functor.whiskerRight τ H))).comp (restrictedExtClass G a x) (zero_add q)) := by
  subst ea
  have e1 := beta_eq (E := (ab R).obj M) G (P := FreeAbelianFunctor.obj H) (F := (ab R').obj F) a (FreeAbelianFunctor.map t) (FreeAbelianFunctor.map ψ)
    ((FreeAbelianFunctor.map_comp (ptη h) (Functor.whiskerLeft (_root_.CategoryTheory.CategoryOfElements.π h) t)).symm.trans (congrArg FreeAbelianFunctor.map e)) x
  have e2 := term_eq (E := (ab R).obj M) G (P := FreeAbelianFunctor.obj H) (F := (ab R').obj F) a (FreeAbelianFunctor.map t) η τ φ eφ x
  rw [FreeAbelianFunctor.map_comp, FreeAbelianFunctor.map_comp]
  exact (congrArg (fun z => elementsCohomologyRestrict η M q (elementsCohomologyPostcomp h M φ q z)) e1).trans e2
theorem sum_app {h H : C ⥤ Type} {J : Type} [Fintype J] (m : J → ℤ)
    (u : J → (h ⟶ H)) (c : C) (y : h.obj c) :
    (∑ a, m a • FreeAbelianFunctor.map (u a)).app c (_root_.FreeAbelianGroup.of (_root_.ULift.up y)) =
      ∑ a, m a • _root_.FreeAbelianGroup.of (_root_.ULift.up.{1} ((u a).app c y)) := by
  let Ψ : (FreeAbelianFunctor.obj h ⟶ FreeAbelianFunctor.obj H) →+ FreeAbelianGroup (ULift.{1} (H.obj c)) :=
    AddMonoidHom.mk' (fun t => t.app c (_root_.FreeAbelianGroup.of (_root_.ULift.up y))) fun _ _ => rfl
  change Ψ _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => map_zsmul _ _ _
theorem sum_sl {h' K : C ⥤ Type} {M : C ⥤ ModuleCat.{0} R} {q : ℕ} {J : Type} [Fintype J] (m : J → ℤ)
    (u : J → (h' ⟶ K)) (z : _root_.CategoryTheory.Abelian.Ext.{2} (FreeAbelianFunctor.obj K) ((ab R).obj M) q)
    (w : J → FunctorExtGroup (ZZ h'.Elements) (_root_.CategoryTheory.CategoryOfElements.π h' ⋙ M) q)
    (hw : ∀ a, w a = sliceComparisonModule h' M q ((Ext.mk₀ (FreeAbelianFunctor.map (u a))).comp z (zero_add q)))
    (h0 : (Ext.mk₀ (∑ a, m a • FreeAbelianFunctor.map (u a))).comp z (zero_add q) = 0) : ∑ a, m a • w a = 0 := by
  rw [← sum_pre] at h0
  have := congrArg (sliceComparisonModule h' M q) h0
  rw [map_sum, map_zero] at this
  rw [← this]
  exact Finset.sum_congr rfl fun a _ => by rw [hw, map_zsmul]
end
variable {p : ℕ} [Fact p.Prime]
theorem pullback_eq_elementsCohomologyRestrict {h h' : PerfectTestObject p ⥤ Type} (η : h' ⟶ h) (i n : ℕ) :
    pbM η i n = elementsCohomologyRestrict η (PerfectTestObject.pf p ⋙ AmaxModPowFunctor p n) i := rfl
theorem frobenius_iterate_eq_elementsCohomologyPostcomp (h : PerfectTestObject p ⥤ Type) (i n k : ℕ) (y : MHh h i n) :
    (phM h i n)^[k] y = elementsCohomologyPostcomp h (PerfectTestObject.pf p ⋙ AmaxModPowFunctor p n) (phT p n k) i y := frobenius_iterate_eq_ext_comp h i n k y
variable {R₀ : Type} [CommRing R₀] {X : SmallScheme₃} {f : X ⟶ _root_.UnitarySimilitudeShimura.Sp R₀} {r : ℕ}
  {P : FiniteMapToProjectiveSpace f r} {ι : R₀ →+* PadicComplexIntegers₃ p} (D : _root_.PerfectRingCohomology.CrystallinePoincareLemma.ResidueFieldData ι) (ha : _root_.PerfectRingCohomology.ChartCoverNerve.Aff P) (hc : _root_.PerfectRingCohomology.ChartCoverNerve.Cov ha ι)
theorem term {k : ℕ} (hk : ∀ a : D.k, a ^ p ^ k = a) (i n : ℕ)
    (x : FunctorExtGroup (FreeAbelianFunctor.obj (_root_.PerfectRingCohomology.CrystallinePoincareLemma.CrystallineGluing.hT D.ν (ChartCoverNerve.v ha 0))) (ThickeningModPowModule p D.W n) i) {h' : PerfectTestObject p ⥤ Type}
    (η : h' ⟶ _root_.PerfectRingCohomology.pt ι f) : pbM η i n ((phM (_root_.PerfectRingCohomology.pt ι f) i n)^[k] (βT D ha hc i n x)) =
      sliceComparisonModule h' (PerfectTestObject.pf p ⋙ AmaxModPowFunctor p n) i ((Ext.mk₀ (FreeAbelianFunctor.map (η ≫ tK D ha hc hk))).comp
        (restrictedExtClass D.G (D.a n) x) (zero_add i)) := by
  rw [pullback_eq_elementsCohomologyRestrict, frobenius_iterate_eq_elementsCohomologyPostcomp]
  exact elementsCohomologyRestrict_postcomp D.G (D.a n) (tP D ha hc) (tT D ha hc) (whiskerLeft_tP_eq_tT D ha hc) (aP D n) rfl (aP_semi D n) η
    (_root_.EichlerShimuraIwahori.FrobeniusKernelTau.tau D hk) (phT p n k) (tau_a D hk n) i x
theorem gd (hz : LocallyZeroVanishing p) (hb : _root_.PerfectRingCohomology.Base ι) {f₀ : ℕ} (h : ResidueFieldDegreeDivides (Fix ι) f₀) (i n : ℕ)
    (x : FunctorExtGroup (FreeAbelianFunctor.obj (_root_.PerfectRingCohomology.CrystallinePoincareLemma.CrystallineGluing.hT D.ν (ChartCoverNerve.v ha 0))) (ThickeningModPowModule p D.W n) i) : Gd ι f f₀ (βT D ha hc i n x) := by
  intro h' J _ η m k hk hC
  classical
  have hk' : ∀ a (b : D.k), b ^ p ^ k a = b := fun a => res_pow' D hb h (hk a)
  refine sum_sl m (fun a => η a ≫ tK D ha hc (hk' a)) (restrictedExtClass D.G (D.a n) x) _
    (fun a => _root_.EichlerShimuraIwahori.RestrictedHeckeTerms.term D ha hc (hk' a) i n x (η a)) (van hz _ (fun c y => ?_) _)
  refine _root_.EichlerShimuraIwahori.PiecewiseVanishing.piecewise_imp (hC c y) fun c' v hv => ?_
  refine (_root_.EichlerShimuraIwahori.RestrictedHeckeTerms.sum_app m _ c' _).trans ?_
  refine fib_sum m (fun a => spectrumMap₂ (sig p c'.A (k a)) ≫ ((η a).app c' (h'.map v y)).1) _ _
    (fun a t => frPt_iff _ _ t) (fun a b e => ?_) hv
  refine congrArg (fun t => _root_.FreeAbelianGroup.of (_root_.ULift.up.{1} t)) (_root_.Subtype.ext ?_)
  exact (tK_app_val D ha hc (hk' a) c' _).trans ((congrArg (spectrumMap₂ (quotientLiftModP c' D.m) ≫ ·) e).trans
    (tK_app_val D ha hc (hk' b) c' _).symm)
end EichlerShimuraIwahori.RestrictedHeckeTerms
end
end
section
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry Function Ideal UnitarySimilitudeShimura PadicHodge PerfectRingCohomology CC PerfectRingCohomology.CrystallinePoincareLemma PerfectRingCohomology.CrystallinePoincareLemma.CrystallineGluing
namespace EichlerShimuraIwahori
theorem cRG (p : ℕ) [Fact p.Prime] (h : LocallyZeroVanishing p) : CrystallineClassesSatisfyRelations p := fun {R₀} _ ι X f d f₀ hb sp hf i => by
  obtain ⟨r, P, hP⟩ := PerfectRingCohomology.T.existsChartedCover_holds f d sp
  obtain ⟨D⟩ := rsEx_holds ι hb
  obtain ⟨hdom, hfree⟩ := PerfectRingCohomology.CrystallinePoincareLemma.free.{2} (p := p)
  obtain ⟨hflat, J, e, he⟩ := hfree ι D
  obtain ⟨c, hc0, hc⟩ := PerfectRingCohomology.CrystallinePoincareLemma.loc (good_coef E.good_modT_finsupp).2.2.2.1 ι D d
  have ha : ChartCoverNerve.Aff P := ChartCoverNerve.aff_of _root_.PerfectRingCohomology.T.chartRingFunctoriality_holds P
  have hCh := ChartCoverNerve.nerveCharted_holds _root_.PerfectRingCohomology.T.chartRingFunctoriality_holds f r d P hP
  have hCov : ChartCoverNerve.Cov ha ι := cov_of_aff ha ι
  have hL : ∀ a n q, IsoUp c (semilinearExtend (cmp D.G (P := FreeAbelianFunctor.obj (ptT D.ν (ChartCoverNerve.NerveRing P a)))
      (P' := FreeAbelianFunctor.obj (ptR ι (ChartCoverNerve.NerveRing P a))) (FreeAbelianFunctor.map (D.up _)) (D.a n) (D.a_semi n) q)) := fun a n q => by
    obtain ⟨T, hT⟩ := chart_pi (R₀ := R₀) (d := d) (S := fun I : Fin (a + 1) → Fin (r + 1) => P.W (ChartCoverNerve.im I)) (hCh a)
    exact hc (ChartCoverNerve.NerveRing P a) T hT n q
  refine ⟨(c ^ ((i + 1) * (i + 2))) ^ 2, pow_ne_zero _ (pow_ne_zero _ hc0), fun x hx => ?_⟩
  obtain ⟨y, hy, hs⟩ := PerfectRingCohomology.CrystallinePoincareLemma.limit (W := D.W) (Λ := AmaxRing p)
    (H := fun n => FunctorExtGroup (FreeAbelianFunctor.obj (hT D.ν (ChartCoverNerve.v ha 0))) (ThickeningModPowModule p D.W n) i) (M := fun n => AmaxModPowCohomology ι f i n)
    (fun h => FunctorExtGroup.map (ThickeningModPowModule.r h)) (fun h => AmaxModPowCohomology.r ι f i h) (fun n => βT D ha hCov i n)
    (fun n m h x => βT_r D ha hCov i n m h x) e
    (fun n => he _ n fun x => functorExtGroup_smul_eq_zero₂ _ (on_kill D n) x) (c ^ ((i + 1) * (i + 2)))
    (fun n => E_iso D ha hCov hL n i) x hx
  refine ⟨J, e, fun j n => βT D ha hCov i n (y j n), fun j n m h => ?_, fun j n g => ?_,
    fun j n => RestrictedHeckeTerms.gd D ha hCov h hb hf i n _, hs⟩
  · rw [βT_r, hy]
  · exact act_cmp D g ha hCov n i _
end EichlerShimuraIwahori
end
section
open scoped Matrix
open PadicHodge Matrix
noncomputable section
namespace EichlerShimuraIwahori.AnnihilatingPolynomialTransfer
variable {p : ℕ} [Fact p.Prime]

theorem clear {ι : Type*} [Fintype ι] (F : ι → ℚ_[p]) : ∃ (a : ℕ) (c : ι → ℤ_[p]), ∀ i, (c i : ℚ_[p]) = (p : ℚ_[p]) ^ a * F i := by
  choose a c hc using fun i => PerfectRingCohomology.B.den (F i)
  refine ⟨∑ i, a i, fun i => (p : ℤ_[p]) ^ (∑ j, a j - a i) * c i, fun i => ?_⟩
  have hk : a i ≤ ∑ j, a j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [PadicInt.coe_mul, hc, PadicInt.coe_pow, PadicInt.coe_natCast, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]

theorem lin_comm (F : BQ p →ₗ[Qp p] BQ p) {n m : ℕ} (A : Matrix (Fin n) (Fin m) (Qp p)) (v : Fin m → BQ p) :
    (fun l => F ((A.map (algebraMap (Qp p) (BQ p)) *ᵥ v) l)) = A.map (algebraMap (Qp p) (BQ p)) *ᵥ fun l => F (v l) := by
  funext l
  simp only [mulVec, dotProduct, map_sum, Matrix.map_apply, ← Algebra.smul_def, map_smul]

theorem phi_comm {n m : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin m) (Qp p)) (v : Fin m → BQ p) :
    phi k (A.map (algebraMap (Qp p) (BQ p)) *ᵥ v) = A.map (algebraMap (Qp p) (BQ p)) *ᵥ phi k v := by
  have : ∀ {j : ℕ} (w : Fin j → BQ p), phi k w = fun l => ((coeffTensorMap (Qp p) (φB (p := p))).toLinearMap ^ k) (w l) :=
    fun w => funext fun l => (Module.End.pow_apply _ k _).symm
  rw [this, this]
  exact lin_comm _ A v

theorem kilT_of_conjugate {n m : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p m} {τ : LRep p n} {f E : ℕ}
    {T : ℕ → Matrix (Fin m) (Fin m) (Qp p)} {S : ℕ → Matrix (Fin n) (Fin n) (Qp p)}
    (X : Matrix (Fin n) (Fin m) (Qp p)) (Y : Matrix (Fin m) (Fin n) (Qp p)) (hYX : Y * X = 1)
    (hτ : ∀ g ∈ H, (τ g).val = X * (ρ g).val * Y) (hS : ∀ e < E, S e = X * T e * Y) (h : MatrixFrobeniusSumKills H ρ f E T) :
    MatrixFrobeniusSumKills H τ f E S := by
  intro x hx
  set a := algebraMap (Qp p) (BQ p)
  have hy : Y.map a *ᵥ x ∈ PeriodModulesAndTowers.PeriodInvariants₃ σB H ρ := fun g hg => by
    have e1 := lin_comm (coeffTensorMap (Qp p) (σB g)).toLinearMap Y x
    simp only [AlgHom.toLinearMap_apply] at e1
    rw [e1, mulVec_mulVec, ← Matrix.map_mul]
    have e2 : (ρ g).val * Y = Y * (τ g).val := by rw [hτ g hg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hYX, Matrix.one_mul]
    rw [e2, Matrix.map_mul, ← mulVec_mulVec, hx g hg]
  have := h _ hy
  have e3 : ∀ e < E, (S e).map a *ᵥ phi (f * e) x = X.map a *ᵥ ((T e).map a *ᵥ phi (f * e) (Y.map a *ᵥ x)) := fun e he => by
    rw [phi_comm, mulVec_mulVec, mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, hS e he]
  rw [Finset.sum_congr rfl fun e he => e3 e (Finset.mem_range.1 he), ← mulVec_sum, this, mulVec_zero]

theorem kilT_congr_of_eq {n : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} {f E : ℕ} {T T' : ℕ → Matrix (Fin n) (Fin n) (Qp p)}
    (hT : ∀ e < E, T e = T' e) (h : MatrixFrobeniusSumKills H ρ f E T) : MatrixFrobeniusSumKills H ρ f E T' := fun x hx => by
  rw [← h x hx]
  exact Finset.sum_congr rfl fun e he => by rw [hT e (Finset.mem_range.1 he)]

theorem kilT_of_smul {n : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} {f E : ℕ} {T : ℕ → Matrix (Fin n) (Fin n) (Qp p)}
    (c : Qp p) (hc : c ≠ 0) (h : MatrixFrobeniusSumKills H ρ f E fun e => c • T e) : MatrixFrobeniusSumKills H ρ f E T := fun x hx => by
  have := h x hx
  simp only [Matrix.map_smul' _ _ _ (map_mul _), smul_mulVec, ← Finset.smul_sum] at this
  have e := congrArg (algebraMap (Qp p) (BQ p) c⁻¹ • ·) this
  simp only [smul_smul, ← map_mul, inv_mul_cancel₀ hc, map_one, one_smul, smul_zero] at e
  exact e
end EichlerShimuraIwahori.AnnihilatingPolynomialTransfer
end
end
section
open scoped Matrix
open PadicHodge Matrix
noncomputable section
namespace EichlerShimuraIwahori.StableLattice
variable {p : ℕ} [Fact p.Prime]

theorem lattice {N V : Type} [AddCommGroup N] [Module ℤ_[p] N] [AddCommGroup V] [Module ℚ_[p] V] {s : ℕ}
    (K : N →ₗ[ℤ_[p]] (Fin s → ℤ_[p])) (q : N →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] V)
    (hq : Submodule.span ℚ_[p] (Set.range q) = ⊤) (hK : ∀ x, K x = 0 → q x = 0) (hK' : ∀ x, q x = 0 → K x = 0) :
    ∃ (r' : ℕ) (x : Fin r' → N) (b' : Module.Basis (Fin r') ℚ_[p] V) (cf : N →ₗ[ℤ_[p]] (Fin r' → ℤ_[p])),
      (∀ l, q (x l) = b' l) ∧ (∀ y, K y = ∑ l, cf y l • K (x l)) ∧ (∀ y l, b'.repr (q y) l = cf y l) ∧
      ∃ (Λ : Matrix (Fin r') (Fin s) ℤ_[p]) (a : ℕ),
        Λ * Matrix.of (fun m l => K (x l) m) = (p : ℤ_[p]) ^ a • (1 : Matrix (Fin r') (Fin r') ℤ_[p]) := by
  classical
  obtain ⟨r', β⟩ := Submodule.basisOfPid (Pi.basisFun ℤ_[p] (Fin s)) (LinearMap.range K)
  choose x hx using fun l => K.surjective_rangeRestrict (β l)
  set cf : N →ₗ[ℤ_[p]] (Fin r' → ℤ_[p]) := β.equivFun.toLinearMap.comp K.rangeRestrict with hcf
  have hz : ∀ y, K.rangeRestrict (y - ∑ l, cf y l • x l) = 0 := fun y => by
    rw [map_sub, map_sum]
    simp only [map_smul, hx, hcf, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.sum_equivFun, sub_self]
  have hz' : ∀ y, K (y - ∑ l, cf y l • x l) = 0 := fun y => congrArg Subtype.val (hz y)
  have hKy : ∀ y, K y = ∑ l, cf y l • K (x l) := fun y => by
    have := hz' y
    rw [map_sub, map_sum, sub_eq_zero] at this
    rw [this]; simp only [map_smul]
  have hqy : ∀ y, q y = ∑ l, (cf y l : ℚ_[p]) • q (x l) := fun y => by
    have := hK _ (hz' y)
    rw [map_sub, map_sum, sub_eq_zero] at this
    rw [this]
    exact Finset.sum_congr rfl fun l _ => by rw [map_smulₛₗ]; rfl
  have hli : LinearIndependent ℚ_[p] (q ∘ x) := by
    refine Fintype.linearIndependent_iff.2 fun g hg l => ?_
    obtain ⟨a, c, hc⟩ := AnnihilatingPolynomialTransfer.clear g
    have e1 : q (∑ l, c l • x l) = 0 := by
      rw [map_sum]
      simp only [map_smulₛₗ]
      change ∑ l, (c l : ℚ_[p]) • q (x l) = 0
      simp only [hc, mul_smul, ← Finset.smul_sum]
      simp only [Function.comp_apply] at hg
      rw [hg, smul_zero]
    have e3 : ∑ l, c l • β l = 0 := by
      have : K.rangeRestrict (∑ l, c l • x l) = ∑ l, c l • β l := by
        rw [map_sum]; simp only [map_smul, hx]
      rw [← this]
      exact Subtype.ext (hK' _ e1)
    have e4 := Fintype.linearIndependent_iff.1 β.linearIndependent c e3 l
    have e5 := hc l
    rw [e4, PadicInt.coe_zero, eq_comm] at e5
    exact (mul_eq_zero.1 e5).resolve_left (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  have hsp : ⊤ ≤ Submodule.span ℚ_[p] (Set.range (q ∘ x)) := by
    rw [← hq]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨y, rfl⟩
    rw [hqy y]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  set b' := Module.Basis.mk hli hsp with hb'
  have hbl : ∀ l, b' l = q (x l) := fun l => by rw [hb', Module.Basis.mk_apply]; rfl
  refine ⟨r', x, b', cf, fun l => (hbl l).symm, hKy, fun y l => ?_, ?_⟩
  · have : q y = ∑ l, (cf y l : ℚ_[p]) • b' l := by simp only [hbl]; exact hqy y
    rw [this, b'.repr_sum_self]
  · obtain ⟨Φ, hΦ⟩ := PerfectRingCohomology.B.ex_Phi K (b'.equivFun.toLinearMap.comp q) fun y hy => by
      simp [hK y hy]
    set Mt := LinearMap.toMatrix' Φ
    obtain ⟨a, c, hc⟩ := AnnihilatingPolynomialTransfer.clear fun z : Fin r' × Fin s => Mt z.1 z.2
    refine ⟨Matrix.of fun i m => c (i, m), a, Matrix.ext fun i l => ?_⟩
    refine sub_eq_zero.1 (PadicInt.coe_eq_zero.1 ?_)
    have e1 := congrFun (hΦ (x l)) i
    rw [← Matrix.toLin'_toMatrix' Φ, Matrix.toLin'_apply] at e1
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← hbl, Module.Basis.equivFun_self] at e1
    simp only [Matrix.mul_apply, Matrix.of_apply, PadicInt.coe_sub, PadicInt.coe_sum, PadicInt.coe_mul, hc,
      Matrix.smul_apply, smul_eq_mul, PadicInt.coe_pow, PadicInt.coe_natCast, Matrix.one_apply]
    simp only [mulVec, dotProduct] at e1
    have e1' : ∑ z, Mt i z * (K (x l) z : ℚ_[p]) = if l = i then 1 else 0 := e1
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [e1']
    by_cases h : i = l
    · subst h; simp
    · simp [h, Ne.symm h]
end EichlerShimuraIwahori.StableLattice
end
end
section
open scoped TensorProduct Matrix
open PadicHodge PadicHodge.W PadicHodge.Z PadicHodge.G PerfectRingCohomology PerfectRingCohomology.B Ideal
noncomputable section
namespace EichlerShimuraIwahori.AmaxAdmissibility
variable {p : ℕ} [Fact p.Prime]

theorem eM_phi (x : AmaxRing p) : Q.eM p (frobeniusAmax p x) = (mφ p ℤ_[p]).M (Q.eM p x) := by
  refine Q.completionMap_comm_square _ (Q.eR p) _ (Q.eR p) (fun y => Subtype.ext ?_) x
  obtain ⟨y, -⟩ := y
  change Q.eP p (Pf.mP (B := Pf.O p) (C := Pf.O p) (Pf.O p).frob.toRingHom y) = (mφ p ℤ_[p]).P (Q.eP p y)
  have := IsLocalization.ringHom_ext (M := Submonoid.powers (p : WittVector p (Pf.O p).T))
    (S := (Pf.O p).WittAwayP)
    (j := (Q.eP p : (Pf.O p).WittAwayP →+* RP p ℤ_[p]).comp (Pf.mP (B := Pf.O p) (C := Pf.O p) (Pf.O p).frob.toRingHom))
    (k := (mφ p ℤ_[p]).P.comp (Q.eP p : (Pf.O p).WittAwayP →+* RP p ℤ_[p])) (RingHom.ext fun r => ?_)
  · exact RingHom.congr_fun this y
  change Q.eP p (Pf.mP (B := Pf.O p) (C := Pf.O p) (Pf.O p).frob.toRingHom (algebraMap _ _ r)) =
    (mφ p ℤ_[p]).P (Q.eP p (algebraMap _ _ r))
  unfold Pf.mP; rw [IsLocalization.map_eq]
  refine (Q.eP_algebraMap _).trans ?_
  refine Eq.trans ?_ (congrArg _ (Q.eP_algebraMap r)).symm
  refine Eq.trans ?_ (Mor.P_alg _ _).symm
  exact congrArg _ (Mor.morphism_map_ainf (mφ p ℤ_[p]) (r : Ainf p)).symm

variable (p) in
def jMax : AmaxRing p →+* BmaxPlusWithCoefficients p ℤ_[p] := (mB p ℤ_[p]).comp (Q.eM p : AmaxRing p →+* AmaxWithCoefficients p ℤ_[p])
theorem jMax_inj : Function.Injective (jMax p) := fun a b h => (Q.eM p).injective (amax_to_bmaxPlus_injective h)
theorem jMax_surj (y : BmaxPlusWithCoefficients p ℤ_[p]) : ∃ n z, (p : BmaxPlusWithCoefficients p ℤ_[p]) ^ n * y = jMax p z := by
  obtain ⟨n, z, h⟩ := exists_p_pow_mul_eq_mB y
  obtain ⟨z, rfl⟩ := (Q.eM p).surjective z
  exact ⟨n, z, h⟩
theorem jMax_phi (x : AmaxRing p) : jMax p (frobeniusAmax p x) = BreuilKisin.fB ℤ_[p] (jMax p x) :=
  (congrArg (mB p ℤ_[p]) (eM_phi x)).trans (Mor.B_alg _ _).symm
theorem jMax_sig (g : Γ p) (x : AmaxRing p) : jMax p (σM g x) = BreuilKisin.gB ℤ_[p] g (jMax p x) :=
  (congrArg (mB p ℤ_[p]) (Q.eM_σ g x)).trans (Mor.B_alg _ _).symm
theorem jMax_z (z : ℤ_[p]) : jMax p (padicIntToAmax p z) = BreuilKisin.aB ℤ_[p] z := by
  have : Q.eM p (padicIntToAmax p z) = zM p z := by
    rw [RingHom.comp_apply, Q.eM_alg, ← aR_alg, Algebra.algebraMap_self, RingHom.id_apply]; rfl
  exact congrArg (mB p ℤ_[p]) this
theorem jMax_iter (k : ℕ) (x : AmaxRing p) : jMax p ((frobeniusAmax p)^[k] x) = (BreuilKisin.fB ℤ_[p])^[k] (jMax p x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', jMax_phi, ih]
theorem frobeniusAmax_padicIntToAmax (z : ℤ_[p]) : frobeniusAmax p (padicIntToAmax p z) = padicIntToAmax p z := jMax_inj (by rw [jMax_phi, jMax_z, BreuilKisin.GaloisInvariantsOfPeriods.frobenius_coefficient])
theorem frobeniusAmax_injective : Function.Injective (frobeniusAmax p) := fun a b h => jMax_inj ((BreuilKisin.rg p _ coef_padicInt₂).phi_inj (by
  rw [← jMax_phi, ← jMax_phi, h]))
theorem Mo_eq_zero_of_forall_pow_dvd {z : AmaxRing p} (h : ∀ n, (p : AmaxRing p) ^ n ∣ z) : z = 0 := by
  refine (Q.eM p).injective ((M_haus fun n => ?_).trans (map_zero _).symm)
  simpa using map_dvd (Q.eM p) (h n)
theorem p_ne : (p : AmaxRing p) ≠ 0 := fun h => by
  have := PhiModuleAlgebra.B_dom (p := p)
  exact (isUnit_p_bmaxPlusWithCoefficients (p := p) (A := ℤ_[p])).ne_zero (by rw [← map_natCast (jMax p), h, map_zero])
theorem nat_ne {c : ℕ} (hc : c ≠ 0) : (c : AmaxRing p) ≠ 0 := by
  have := Mo_isDomain (p := p)
  have h0 : (c : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hc
  rw [← map_natCast (padicIntToAmax p), PadicInt.unitCoeff_spec h0, map_mul, map_pow, map_natCast]
  exact mul_ne_zero ((PadicInt.unitCoeff h0).isUnit.map _).ne_zero (pow_ne_zero _ p_ne)

theorem frac (h1 : FixPhi p) {H : Subgroup (Γ p)} {f : ℕ} (ho : IsOpen (H : Set (Γ p))) (hf : ResidueFieldDegreeDivides H f)
    (a b : AmaxRing p) (hb : b ≠ 0) (h : ∀ g : H, σM g.1 a * b = a * σM g.1 b) :
    ∃ (k : ℕ) (s : AmaxRing p), (frobeniusAmax p)^[f] s = s ∧ (p : AmaxRing p) ^ k * a = s * b := by
  obtain ⟨K, fd, rfl⟩ := BreuilKisin.GaloisInvariantsOfPeriods.ex_K ho
  have R := PeriodModulesAndTowers.regMax (PeriodModulesAndTowers.sen p) (PeriodModulesAndTowers.frac p) K fd
  have := R.dom
  have inj := bT_injective (p := p) (A := ℤ_[p]) coef_padicInt₂
  obtain ⟨e, he, e1⟩ := R.frac (bT p _ (jMax p a)) (bT p _ (jMax p b))
    (fun h => hb (jMax_inj (inj (by rw [h, map_zero, map_zero])))) fun g hg => by
      rw [PeriodModulesAndTowers.σM_alg, PeriodModulesAndTowers.σM_alg, ← jMax_sig, ← jMax_sig, ← map_mul, ← map_mul, ← map_mul, ← map_mul, h ⟨g, hg⟩]
  obtain ⟨d, y, hy⟩ := T_rep e
  obtain ⟨y', hK, rfl⟩ := (BreuilKisin.iv' p ℤ_[p] K ⟨inferInstance, inferInstance⟩ fd).B d y fun g hg => inj (by
    have e2 : σT _ g e = e := he g hg
    rw [σ_rep hy g, e2, map_mul, map_pow, hy, mul_assoc])
  have e3 : bT p _ y' = e := by
    rw [map_mul, map_pow] at hy
    refine mul_left_cancel₀ (pow_ne_zero d fun h => tBmax_ne_zero (p := p) (inj ?_)) hy
    rw [h, map_zero]
  have e4 := (h1 _ f ho hf).2 y' ((BreuilKisin.iv' p ℤ_[p] K ⟨inferInstance, inferInstance⟩ fd).fix y' hK).2.2
  obtain ⟨k, s, hs⟩ := jMax_surj y'
  refine ⟨k, s, jMax_inj ?_, jMax_inj (inj ?_)⟩
  · rw [jMax_iter, ← hs, ← RingHom.coe_pow, map_mul, map_pow, map_natCast, RingHom.coe_pow, e4]
  · rw [map_mul, map_mul, map_mul, map_mul, ← hs, e1, map_mul, e3, map_pow (jMax p), map_natCast, mul_assoc]

theorem adm1 {n : ℕ} {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin n) ℤ_[p]} (c : IsCrystallineWithWeights H (toQ ρ) (Set.Ici 0)) :
    ∃ h, BreuilKisin.TPowMemSpanInvariants H ρ h := by
  obtain ⟨h, hh⟩ := weights_bdd (local_admissibility_laws p) c.1
  have a := (BreuilKisin.int' p ⊥ n h H (BreuilKisin.psh (PhiModuleAlgebra.x0 p).toRingHom ρ) inferInstance c.1.1).2
    ⟨c.1, fun γ i hi => ⟨c.2 γ i hi, (hh γ i hi).2⟩⟩
  refine ⟨h, (BreuilKisin.ops p).pts _ n h H ρ ⟨inferInstance, inferInstance⟩ fun x hx =>
    ⟨⊥, PhiModuleAlgebra.x0 p, inferInstance, fun e => hx ?_, BreuilKisin.GaloisInvariantsOfPeriods.AdmS.adm1_of_admS a⟩⟩
  have : algebraMap ℤ_[p] (Qp p) x = 0 := congrArg Subtype.val e
  rwa [algebraMap_padicInt_eq_coe p, map_eq_zero, PadicInt.coe_eq_zero] at this
end EichlerShimuraIwahori.AmaxAdmissibility
end
end
section
open scoped Matrix
open PadicHodge Matrix
noncomputable section
namespace EichlerShimuraIwahori.LinearCombinationTransport
variable {p : ℕ} [Fact p.Prime]

def linearCombinationMap {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ} (w : Fin n → M) : (Fin n → R) →ₗ[R] M where
  toFun v := ∑ l, v l • w l
  map_add' u v := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]
theorem linearCombinationMap_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ} (w : Fin n → M) (v : Fin n → R) :
    linearCombinationMap w v = ∑ l, v l • w l := rfl
theorem linearCombinationMap_single {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ} (w : Fin n → M) (l : Fin n) :
    linearCombinationMap w (Pi.single l (1 : R)) = w l := by
  classical
  rw [linearCombinationMap_apply, Finset.sum_eq_single l (fun b _ h => by rw [Pi.single_eq_of_ne h, zero_smul]) (by simp)]
  simp

theorem col_pre {n : ℕ} (v : Fin n → BmaxPlusWithCoefficients p ℤ_[p]) : ∃ (k : ℕ) (d : Fin n → PerfectRingCohomology.AmaxRing p), ∀ l, AmaxAdmissibility.jMax p (d l) = (p : BmaxPlusWithCoefficients p ℤ_[p]) ^ k * v l := by
  choose k d hd using fun l => AmaxAdmissibility.jMax_surj (v l)
  refine ⟨∑ l, k l, fun l => (p : PerfectRingCohomology.AmaxRing p) ^ (∑ j, k j - k l) * d l, fun l => ?_⟩
  have hk : k l ≤ ∑ j, k j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
  rw [map_mul, map_pow, map_natCast, ← hd, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]

theorem transport {V : Type} [AddCommGroup V] [Module ℚ_[p] V] {r r' : ℕ} (b : Module.Basis (Fin r) ℚ_[p] V)
    (b' : Module.Basis (Fin r') ℚ_[p] V) (W : Γ p → Module.End ℚ_[p] V) (T : ℕ → Module.End ℚ_[p] V)
    {H : Subgroup (Γ p)} (τ : LRep p r) (ρ' : Γ p → GL (Fin r') ℤ_[p]) {f E : ℕ} (Tz : ℕ → Matrix (Fin r') (Fin r') ℤ_[p])
    (N : ℕ) (hτ : ∀ g ∈ H, (τ g).val = (LinearMap.toMatrix b b (W g)).map (algebraMap _ _))
    (hρ : ∀ g ∈ H, ∀ m l, ((ρ' g).val m l : ℚ_[p]) = LinearMap.toMatrix b' b' (W g) m l)
    (hT : ∀ e < E, ∀ m l, (Tz e m l : ℚ_[p]) = (p : ℚ_[p]) ^ N * LinearMap.toMatrix b' b' (T e) m l)
    (h : MatrixFrobeniusSumKills H (PerfectRingCohomology.toQ ρ') f E fun e => (Tz e).map (algebraMap _ _)) :
    MatrixFrobeniusSumKills H τ f E fun j => (LinearMap.toMatrix b b (T j)).map (algebraMap _ _) := by
  classical
  set a := algebraMap ℚ_[p] (Qp p)
  have h1 : MatrixFrobeniusSumKills H (PerfectRingCohomology.toQ ρ') f E fun e => (LinearMap.toMatrix b' b' (T e)).map a := by
    refine AnnihilatingPolynomialTransfer.kilT_of_smul (a ((p : ℚ_[p]) ^ N)) (by simp [a, (Fact.out : p.Prime).ne_zero]) ?_
    refine AnnihilatingPolynomialTransfer.kilT_congr_of_eq (fun e he => ?_) h
    ext m l
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, PerfectRingCohomology.B.algebraMap_padicInt_eq_coe p, hT e he m l, map_mul, a]
  refine AnnihilatingPolynomialTransfer.kilT_of_conjugate ((b.toMatrix b').map a) ((b'.toMatrix b).map a) ?_ (fun g hg => ?_) (fun e he => ?_) h1
  · rw [← Matrix.map_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.map_one _ (map_zero a) (map_one a)]
  · rw [hτ g hg, ← basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix (b' := b') (c' := b'),
      Matrix.map_mul, Matrix.map_mul]
    congr 2
    ext m l
    change _ = algebraMap ℤ_[p] (Qp p) _
    rw [PerfectRingCohomology.B.algebraMap_padicInt_eq_coe p, hρ g hg m l]; rfl
  · rw [← basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix (b' := b') (c' := b'), Matrix.map_mul, Matrix.map_mul]
end EichlerShimuraIwahori.LinearCombinationTransport
end
end
section
open scoped TensorProduct Matrix
open CategoryTheory PadicHodge Ideal AlgebraicGeometry PerfectRingCohomology PerfectRingCohomology.B Matrix
noncomputable section
namespace EichlerShimuraIwahori.LatticeInductionStep
variable {p : ℕ} [Fact p.Prime]
variable {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X : Scheme.{0}} {f : X ⟶ UnitarySimilitudeShimura.Sp R₀} {i : ℕ}

def alphaL (P : T.Prim ι f) {N : Type} [AddCommGroup N] [Module ℤ_[p] N] (α : ∀ n, N →ₗ[ℤ_[p]] ZModPowCohomology ι f i n)
    (hαr : ∀ n m (h : m ≤ n) x, ZModPowCohomology.r ι f i h (α n x) = α m x) : N →ₗ[ℤ_[p]] P.T.lim i where
  toFun x := ⟨fun n => α n x, fun n m h => by rw [P.hr]; exact hαr n m h x⟩
  map_add' x y := Subtype.ext (funext fun n => map_add _ _ _)
  map_smul' c x := Subtype.ext (funext fun n => map_smul _ _ _)

set_option maxHeartbeats 1600000 in
theorem step (h1 : FixPhi p) (P : T.Prim ι f) (f₀ : ℕ) (φ : ∀ n, AmaxModPowCohomology ι f i n →+ AmaxModPowCohomology ι f i n)
    (Gd : ∀ i n, AmaxModPowCohomology ι f i n → Prop) (hB : Base ι) (hf : ResidueFieldDegreeDivides (Fix ι) f₀) (hC : CrystallineClassesWith ι f Gd)
    (hφu : ∀ n x, φ n (P.u i n x) = P.u i n x) (hφs : ∀ n (a : AmaxRing p) x, φ n (a • x) = frobeniusAmax p a • φ n x)
    {N : Type} [AddCommGroup N] [Module ℤ_[p] N] (ν : Fix ι → N → N) (α : ∀ n, N →ₗ[ℤ_[p]] ZModPowCohomology ι f i n)
    (hαr : ∀ n m (h : m ≤ n) x, ZModPowCohomology.r ι f i h (α n x) = α m x) (hαa : ∀ g n x, α n (ν g x) = ZModPowCohomology.act ι f g i n (α n x))
    [Module.Finite ℤ_[p] (P.T.lim i)] {r' : ℕ} (x : Fin r' → N) (ρ' : Fix ι → Matrix (Fin r') (Fin r') ℤ_[p])
    (hK : ∀ g l, κ P.T i (alphaL P α hαr (ν g (x l))) = ∑ m, ρ' g m l • κ P.T i (alphaL P α hαr (x m)))
    (Λ : Matrix (Fin r') (Fin (rk P.T i)) ℤ_[p]) (a0 : ℕ)
    (hΛ : Λ * Matrix.of (fun m l => κ P.T i (alphaL P α hαr (x l)) m) = (p : ℤ_[p]) ^ a0 • (1 : Matrix (Fin r') (Fin r') ℤ_[p]))
    (M' : ℕ → Type 2) [∀ n, AddCommGroup (M' n)] [∀ n, Module (AmaxRing p) (M' n)] (J : Type) [Fintype J]
    (B₀ : ∀ n, AmaxModPowCohomology ι f i n →ₗ[AmaxRing p] M' n) (B : J → ∀ n, AmaxModPowCohomology ι f i n →ₗ[AmaxRing p] M' n) (m : J → ℤ) (e : J → ℕ) (E s c : ℕ)
    (hc0 : c ≠ 0) (he : ∀ a, e a < E) (hB₀ : ∀ n y, B₀ n y = 0 → c • y = 0)
    (hrel : ∀ n y, Gd i n y → ∑ a, m a • B a n ((φ n)^[f₀ * e a + s] y) = 0)
    (Tz : ℕ → Matrix (Fin r') (Fin r') ℤ_[p]) (Nn : ℕ)
    (hTz : ∀ j < E, ∀ l, ∃ k' : ℕ, ∀ n, p ^ k' • B₀ n (P.u i n (α n (∑ m, Tz j m l • x m))) =
      p ^ (k' + Nn) • ∑ a, (if e a = j then m a else 0) • B a n (P.u i n (α n (x l))))
    (d : Fin r' → AmaxRing p) (hd : ∀ g, (ρ' g).map (padicIntToAmax p) *ᵥ (fun l => σM g.1 (d l)) = d) :
    ∑ j ∈ Finset.range E, (Tz j).map (padicIntToAmax p) *ᵥ (fun l => (frobeniusAmax p)^[f₀ * j + s] (d l)) = 0 := by
  letI := (padicIntToAmax p).toAlgebra
  haveI := Mo_isDomain (p := p)
  obtain ⟨k, hk⟩ := P.iso i
  choose a ha1 ha2 using hk
  obtain ⟨b, hb, hCb⟩ := hC i
  have ha : ∀ n m (h : m ≤ n) z, AmaxModPowCohomology.r ι f i h (a n z) = a m ((P.T.r i h).lTensor (AmaxRing p) z) := fun n m h z =>
    tens_ext id ((AmaxModPowCohomology.r ι f i h).toAddMonoidHom.comp (a n).toAddMonoidHom)
      ((a m).toAddMonoidHom.comp ((P.T.r i h).lTensor (AmaxRing p)).toAddMonoidHom)
      (fun m' x => by
        simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, id]
        rw [tmul_eq, map_smul, map_smul])
      (fun m' x => by
        simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, id]
        rw [tmul_eq, lTensor_map_smul_left, map_smul])
      (fun x => by
        simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearMap.lTensor_tmul]
        rw [ha1, ha1, P.u_r, P.hr]) z
  have hact : ∀ (g : Fix ι) n z, AmaxModPowCohomology.act ι f g i n (a n z) =
      a n (TensorProduct.map (σZ g.1).toLinearMap (zmodCohomologyAction P i g n) z) := fun g n z =>
    tens_ext (σM g.1) ((AmaxModPowCohomology.act ι f g i n).comp (a n).toAddMonoidHom)
      ((a n).toAddMonoidHom.comp (TensorProduct.map (σZ g.1).toLinearMap (zmodCohomologyAction P i g n)).toAddMonoidHom)
      (fun m' x => by
        simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
        rw [tmul_eq, map_smul, P.actSmulSemilinear])
      (fun m' x => by
        simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, TensorProduct.map_tmul,
          AlgHom.toLinearMap_apply, σZ_apply, map_one]
        rw [tmul_eq, map_smul])
      (fun x => by
        simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, TensorProduct.map_tmul,
          AlgHom.toLinearMap_apply, map_one]
        rw [ha1, ha1, P.u_act]; rfl) z
  obtain ⟨W, y, hyR, hW, hdet, hZ⟩ := AdicLimitElement.exists_of_adic_complete_action P.T i Mo_torsionFree Mo_adicComplete (fun z h => AmaxAdmissibility.Mo_eq_zero_of_forall_pow_dvd h)
    (fun n m h => AmaxModPowCohomology.r ι f i h) a ha (algebraMap (Ainf p) (AmaxRing p) (mu1 p)) mu_ne k (fun n => (ha2 n).1)
    (fun n => (ha2 n).2) (fun g : Fix ι => σZ g.1) (zmodCohomologyAction P i) (zmodCohomologyAction_reduction P i) (fun g n => AmaxModPowCohomology.act ι f g i n) hact
    (fun g n r x => P.actSmulSemilinear g i n r x) (fun n => Gd i n) b hb hCb
  set μ := algebraMap (Ainf p) (AmaxRing p) (mu1 p) with hμ
  set Kx : Matrix (Fin (rk P.T i)) (Fin r') ℤ_[p] := Matrix.of fun m l => κ P.T i (alphaL P α hαr (x l)) m with hKxd
  set Z := Matrix.of fun l j => TensorCoordinateMap (R := AmaxRing p) (κ P.T i) (W j) l with hZd
  set V : ∀ n, (Fin r' → AmaxRing p) →ₗ[AmaxRing p] AmaxModPowCohomology ι f i n := fun n => LinearCombinationTransport.linearCombinationMap (fun l => P.u i n (α n (x l))) with hV
  set Dt : (Fin r' → AmaxRing p) → AmaxRing p ⊗[ℤ_[p]] P.T.lim i := fun v => ∑ l, v l ⊗ₜ alphaL P α hαr (x l) with hDt
  have hDa : ∀ n v, a n ((P.T.pr i n).lTensor (AmaxRing p) (Dt v)) = V n v := fun n v => by
    simp only [hDt, map_sum, LinearMap.lTensor_tmul, hV, LinearCombinationTransport.linearCombinationMap_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [tmul_eq, map_smul, ha1]; rfl
  have hDP : ∀ v, TensorCoordinateMap (κ P.T i) (Dt v) = Kx.map (algebraMap ℤ_[p] (AmaxRing p)) *ᵥ v := fun v => by
    ext m'
    simp only [hDt, map_sum, Pj_tmul_eq_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
      Matrix.map_apply, hKxd, Matrix.of_apply]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hZP : ∀ cc : Fin (rk P.T i) → AmaxRing p, TensorCoordinateMap (κ P.T i) (∑ j, cc j • W j) = Z *ᵥ cc := fun cc => by
    ext l
    simp only [map_sum, tensorCoordinates_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, hZd,
      Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine RelationRegrouping.final (fun g : Fix ι => σM g.1) (fun g z => σM_z g.1 z) (frobeniusAmax p) AmaxAdmissibility.frobeniusAmax_injective f₀ AmaxAdmissibility.p_ne
    (fun a' b' hb' h => AmaxAdmissibility.frac h1 hB.op hf a' b' hb' h) (fun g => ρm P.T i (limitCohomologyAction P i g)) Kx ρ' ?_
    (μ ^ (2 * k)) (pow_ne_zero _ mu_ne) Z hdet ?_ (fun n => Gd i n) y hyR V ?_ ?_ φ hφs ?_ B₀ B m e E s (c : AmaxRing p)
    (AmaxAdmissibility.nat_ne hc0) he ?_ hrel Tz Nn ?_ d hd
  · intro g
    ext m' l
    have e1 := congrFun (hK g l) m'
    have e2 := congrFun (κ_act P.T i (limitCohomologyAction P i g) (alphaL P α hαr (x l))) m'
    have e3 : limitCohomologyAction P i g (alphaL P α hαr (x l)) = alphaL P α hαr (ν g (x l)) :=
      Subtype.ext (funext fun n => (hαa g n (x l)).symm)
    rw [e3] at e2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e1
    simp only [Matrix.mul_apply, hKxd, Matrix.of_apply]
    rw [show (∑ j, ρm P.T i (limitCohomologyAction P i g) m' j * κ P.T i (alphaL P α hαr (x l)) j) =
      (ρm P.T i (limitCohomologyAction P i g) *ᵥ κ P.T i (alphaL P α hαr (x l))) m' from rfl, ← e2, e1]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · intro g; rw [map_pow]; exact hZ g
  · intro v cc hv
    obtain ⟨K, hK'⟩ := ProjectionKernel.exists_prime_pow_smul_eq_zero_of_mem_ker_tensor (κ P.T i) (κ_surj P.T i) (κ_ker P.T i) (Dt v - ∑ j, cc j • W j)
      (by rw [map_sub, hDP, hZP, hv, sub_self])
    refine ⟨K, fun n => ?_⟩
    have e1 : (p : AmaxRing p) ^ K • (Dt v - ∑ j, cc j • W j) = 0 := by
      rw [← hK', ← algebraMap_smul (AmaxRing p) ((p : ℤ_[p]) ^ K), map_pow, map_natCast]
    have e2 := congrArg (fun X => a n ((P.T.pr i n).lTensor (AmaxRing p) X)) e1
    simp only [lTensor_map_smul_left, map_smul, map_sub, map_sum, hDa, hW, map_zero] at e2
    rw [smul_sub, sub_eq_zero] at e2
    exact e2
  · intro v hv
    have e1 : ∀ n, (P.T.pr i n).lTensor (AmaxRing p) (μ ^ k • Dt v) = 0 := fun n => by
      rw [lTensor_map_smul_left]; exact (ha2 n).1 _ (by rw [hDa, hv])
    have e2 := lim_zero P.T i Mo_torsionFree Mo_adicComplete _ e1
    have e3 := congrArg (TensorCoordinateMap (R := AmaxRing p) (κ P.T i)) e2
    rw [tensorCoordinates_smul, hDP, map_zero] at e3
    have e4 := congrArg (fun w => Λ.map (algebraMap ℤ_[p] (AmaxRing p)) *ᵥ w) e3
    simp only [mulVec_smul, mulVec_mulVec, ← Matrix.map_mul, hΛ, mulVec_zero] at e4
    rw [Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _), smul_mulVec,
      one_mulVec] at e4
    rcases smul_eq_zero.1 e4 with h | h
    · exact absurd h (pow_ne_zero _ mu_ne)
    rcases smul_eq_zero.1 h with h' | h'
    · exact absurd h' (by rw [map_pow, map_natCast]; exact pow_ne_zero _ AmaxAdmissibility.p_ne)
    exact h'
  · intro n v
    simp only [hV, LinearCombinationTransport.linearCombinationMap_apply, map_sum, hφs, hφu]
  · intro n y' h
    rw [Nat.cast_smul_eq_nsmul]; exact hB₀ n y' h
  · intro j hj l
    obtain ⟨k', hk'⟩ := hTz j hj l
    refine ⟨k', fun n => ?_⟩
    have e1 : V n (fun m' => algebraMap ℤ_[p] (AmaxRing p) (Tz j m' l)) = P.u i n (α n (∑ m', Tz j m' l • x m')) := by
      simp only [hV, LinearCombinationTransport.linearCombinationMap_apply, map_sum, map_smul, map_smulₛₗ]; rfl
    have e2 : V n (Pi.single l 1) = P.u i n (α n (x l)) := LinearCombinationTransport.linearCombinationMap_single _ l
    rw [e1, e2, ← Nat.cast_pow, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
    exact hk' n
end EichlerShimuraIwahori.LatticeInductionStep
end
end
section
open scoped TensorProduct Matrix
open CategoryTheory PadicHodge Ideal AlgebraicGeometry PerfectRingCohomology PerfectRingCohomology.B Matrix
noncomputable section
namespace EichlerShimuraIwahori

set_option maxHeartbeats 1600000 in
theorem asmK (p : ℕ) [Fact p.Prime] (h1 : FixPhi p) (h2 : Span p) (h3 : Max p) : CrystallineRelationsToDcris p := by
  intro R₀ _ ι X f i f₀ P φ Gd hB hf hC hφu hφs V _ _ r b W τ N _ _ q ν α hτ hq hν hαr hαa hαt M' _ _ J _ B₀ B m
    e E s c T hc0 he hB₀ hrel hTj
  haveI : Module.Finite ℤ_[p] (P.T.lim i) := (PhiModuleAlgebra.proL _ P.T i).1
  have pz : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  set K := κ P.T i ∘ₗ LatticeInductionStep.alphaL P α hαr with hKd
  have hK1 : ∀ x, K x = 0 → q x = 0 := fun x hx => by
    obtain ⟨k, hk⟩ := κ_ker P.T i _ hx
    exact (hαt x).2 ⟨k, fun n => congrFun (congrArg Subtype.val hk) n⟩
  have hK2 : ∀ x, q x = 0 → K x = 0 := fun x hx => by
    obtain ⟨k, hk⟩ := (hαt x).1 hx
    have h0 : (p : ℤ_[p]) ^ k • LatticeInductionStep.alphaL P α hαr x = 0 := Subtype.ext (funext fun n => hk n)
    have e := congrArg (κ P.T i) h0
    rw [map_smul, map_zero] at e
    exact (smul_eq_zero.1 e).resolve_left (pow_ne_zero _ pz)
  obtain ⟨r', x, b', cf, hxb, hKy, hrepr, Λ, a0, hΛ⟩ := StableLattice.lattice K q hq hK1 hK2
  set Mg : Fix ι → Matrix (Fin r') (Fin r') ℤ_[p] := fun g => Matrix.of fun m l => cf (ν g (x l)) m with hMg
  set Kx : Matrix (Fin (rk P.T i)) (Fin r') ℤ_[p] := Matrix.of fun m l => K (x l) m with hKxd
  have hKM : ∀ g, Kx * Mg g = ρm P.T i (limitCohomologyAction P i g) * Kx := fun g => by
    ext m' l
    have e1 := congrFun (hKy (ν g (x l))) m'
    have e2 := congrFun (κ_act P.T i (limitCohomologyAction P i g) (LatticeInductionStep.alphaL P α hαr (x l))) m'
    have e3 : limitCohomologyAction P i g (LatticeInductionStep.alphaL P α hαr (x l)) = LatticeInductionStep.alphaL P α hαr (ν g (x l)) :=
      Subtype.ext (funext fun n => (hαa g n (x l)).symm)
    rw [e3] at e2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e1
    simp only [Matrix.mul_apply, hKxd, hMg, Matrix.of_apply]
    rw [show (∑ j, ρm P.T i (limitCohomologyAction P i g) m' j * K (x l) j) =
      (ρm P.T i (limitCohomologyAction P i g) *ᵥ κ P.T i (LatticeInductionStep.alphaL P α hαr (x l))) m' from rfl, ← e2]
    change _ = K (ν g (x l)) m'
    rw [e1]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hinv : ∀ g : Fix ι, Mg g * Mg g⁻¹ = 1 := fun g => by
    have e : Kx * (Mg g * Mg g⁻¹) = Kx := by
      rw [← Matrix.mul_assoc, hKM, Matrix.mul_assoc, hKM, ← Matrix.mul_assoc, ← ρm_comp, ← limitCohomologyAction_mul,
        mul_inv_cancel, limitCohomologyAction_one, ρm_id, Matrix.one_mul]
    have e2 := congrArg (Λ * ·) e
    simp only [← Matrix.mul_assoc, hΛ, Matrix.smul_mul, Matrix.one_mul] at e2
    exact smul_right_injective _ (pow_ne_zero a0 pz) e2
  have hinv' : ∀ g : Fix ι, Mg g⁻¹ * Mg g = 1 := fun g => by simpa using hinv g⁻¹
  classical
  set ρ' : Γ p → GL (Fin r') ℤ_[p] := fun g => if hg : g ∈ Fix ι then
    ⟨Mg ⟨g, hg⟩, Mg ⟨g, hg⟩⁻¹, hinv _, hinv' _⟩ else 1 with hρ'd
  have hρv : ∀ g (hg : g ∈ Fix ι), (ρ' g).val = Mg ⟨g, hg⟩ := fun g hg => by
    simp only [hρ'd, dif_pos hg]
  have hρQ : ∀ g ∈ Fix ι, ∀ m l, ((ρ' g).val m l : ℚ_[p]) = LinearMap.toMatrix b' b' (W g) m l := fun g hg m l => by
    rw [hρv g hg, LinearMap.toMatrix_apply, ← hxb l, ← hν ⟨g, hg⟩ (x l), hrepr]; rfl
  have crs : PerfectRingCohomology.T.Crs ι f := fun i' => by
    obtain ⟨b0, hb0, h⟩ := hC i'
    exact ⟨b0, hb0, fun x0 hx0 => by
      obtain ⟨J', e', y', a1, a2, -, a4⟩ := h x0 hx0
      exact ⟨J', e', y', a1, a2, a4⟩⟩
  have hτ' : ∀ g ∈ Fix ι, (toQ ρ' g).val = (LinearMap.toMatrix b' b' (W g)).map (algebraMap _ _) := fun g hg => by
    ext m l
    change algebraMap ℤ_[p] (Qp p) ((ρ' g).val m l) = _
    rw [Matrix.map_apply, PerfectRingCohomology.B.algebraMap_padicInt_eq_coe p, hρQ g hg]
  have cw := PerfectRingCohomology.asm1 p ι f i hB ⟨P⟩ crs V r' b' W (toQ ρ') N q ν α hτ' hq hν hαr hαa
    (fun x0 k h => (hαt x0).2 ⟨k, h⟩)
  obtain ⟨h, dP, PP, QQ, hInv, hPQ⟩ := AmaxAdmissibility.adm1 cw
  obtain ⟨Nn, cT, hcT⟩ := AnnihilatingPolynomialTransfer.clear fun z : Fin E × Fin r' × Fin r' =>
    LinearMap.toMatrix b' b' (T z.1) z.2.1 z.2.2
  set Tz : ℕ → Matrix (Fin r') (Fin r') ℤ_[p] := fun j =>
    if hj : j < E then Matrix.of fun m l => cT (⟨j, hj⟩, m, l) else 0 with hTzd
  have hTz : ∀ j < E, ∀ m l, (Tz j m l : ℚ_[p]) = (p : ℚ_[p]) ^ Nn * LinearMap.toMatrix b' b' (T j) m l :=
    fun j hj m l => by
      simp only [hTzd, dif_pos hj, Matrix.of_apply]
      exact hcT (⟨j, hj⟩, m, l)
  have hT' : ∀ j < E, ∀ l, ∃ k' : ℕ, ∀ n, p ^ k' • B₀ n (P.u i n (α n (∑ m, Tz j m l • x m))) =
      p ^ (k' + Nn) • ∑ a, (if e a = j then m a else 0) • B a n (P.u i n (α n (x l))) := fun j hj l =>
    hTj j hj (x l) (∑ m, Tz j m l • x m) Nn (by
      rw [map_sum, hxb l]
      simp only [map_smulₛₗ, hxb]
      change ∑ m', (Tz j m' l : ℚ_[p]) • b' m' = _
      simp only [hTz j hj, mul_smul, ← Finset.smul_sum]
      congr 1
      conv_rhs => rw [← b'.sum_repr (T j (b' l))]
      exact Finset.sum_congr rfl fun m' _ => by rw [LinearMap.toMatrix_apply])
  have hpf : ∀ k kc, (BreuilKisin.fB (p := p) ℤ_[p])^[k] ((p : BmaxPlusWithCoefficients p ℤ_[p]) ^ kc) = (p : BmaxPlusWithCoefficients p ℤ_[p]) ^ kc := fun k kc => by
    rw [← RingHom.coe_pow, map_pow, map_natCast]
  have hcol : ∀ jc : Fin dP, ∑ e' ∈ Finset.range E, (Tz e').map (BreuilKisin.aB ℤ_[p]) *ᵥ
      (fun l => (BreuilKisin.fB (p := p) ℤ_[p])^[f₀ * e' + s] (PP l jc)) = 0 := fun jc => by
    obtain ⟨kc, dd, hdd⟩ := LinearCombinationTransport.col_pre (fun l => PP l jc)
    have hd : ∀ g : Fix ι, (Mg g).map (padicIntToAmax p) *ᵥ (fun l => σM g.1 (dd l)) = dd := fun g => by
      funext l
      apply AmaxAdmissibility.jMax_inj
      have e1 := congrFun (congrFun (hInv g.1 g.2) l) jc
      rw [hρv g.1 g.2] at e1
      simp only [Matrix.mul_apply, Matrix.map_apply] at e1
      simp only [mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, AmaxAdmissibility.jMax_z, AmaxAdmissibility.jMax_sig, hdd,
        map_pow, map_natCast]
      rw [← e1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hw := LatticeInductionStep.step h1 P f₀ φ Gd hB hf hC hφu hφs ν α hαr hαa x Mg (fun g l => hKy (ν g (x l))) Λ a0 hΛ
      M' J B₀ B m e E s c hc0 he hB₀ hrel Tz Nn hT' dd hd
    funext l
    have e3 := congrFun (congrArg (fun v => fun l => AmaxAdmissibility.jMax p (v l)) hw) l
    simp only [Finset.sum_apply, map_sum, mulVec, dotProduct, Matrix.map_apply, map_mul, AmaxAdmissibility.jMax_z,
      AmaxAdmissibility.jMax_iter, hdd, Pi.zero_apply, map_zero, IterateFixedKilling.iter_mul, hpf] at e3
    simp only [Finset.sum_apply, mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    refine ((isUnit_p_bmaxPlusWithCoefficients (p := p) (A := ℤ_[p])).pow kc).mul_right_eq_zero.1 ?_
    rw [← e3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m' _ => by ring
  have hk := (h3 r' (Fix ι) ρ' f₀ E Tz hB.op hf).2 dP h s PP QQ hInv hPQ (by
    ext l jc
    have := congrFun (hcol jc) l
    rw [Matrix.sum_apply, Matrix.zero_apply]
    simp only [Finset.sum_apply, mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at this
    simpa only [Matrix.mul_apply, Matrix.map_apply] using this)
  exact LinearCombinationTransport.transport b b' W T τ ρ' Tz Nn hτ hρQ hTz hk
end EichlerShimuraIwahori
end
end
