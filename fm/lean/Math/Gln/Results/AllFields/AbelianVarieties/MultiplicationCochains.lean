import Gln.Results.AllFields.AbelianVarieties.CohomologySteps
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.KernelAndImage
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianEtaleOfUnit
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianMultiplicationSurjectiveOfFlat

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry MonObj

noncomputable section
namespace MainClauses.ArithmeticGeometry.AbelGeometry.Level
open MainClauses.AbelianCuspForms (AbelianVariety specAlong)

section
variable {X Y T S : Scheme.{0}} {M : Type} (π : Y ⟶ X) (z : LocallyConstant (pullback π π : Scheme.{0}) M)

theorem val_apply (a b : T ⟶ Y) (h : a ≫ π = b ≫ π) (t : T) : val π z a b h t = z (pullback.lift a b h t) := rfl

theorem val_comp (a b : T ⟶ Y) (h : a ≫ π = b ≫ π) (p : S ⟶ T) (a' b' : S ⟶ Y) (h' : a' ≫ π = b' ≫ π) (ha : a' = p ≫ a) (hb : b' = p ≫ b) (s : S) :
    val π z a' b' h' s = val π z a b h (p s) := by
  have e : pullback.lift a' b' h' = p ≫ pullback.lift a b h := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, ha]
    · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, hb]
  rw [val_apply, val_apply, e, Scheme.Hom.comp_apply]

theorem val_point (p : S ⟶ pullback π π) (h : (p ≫ pullback.fst π π) ≫ π = (p ≫ pullback.snd π π) ≫ π) (s : S) : val π z _ _ h s = z (p s) := by
  have e : pullback.lift _ _ h = p := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
    · rw [pullback.lift_snd]
  rw [val_apply, e]
end

def o (Ω : Type) [Field Ω] : (Spec (.of Ω) : Scheme.{0}) := IsLocalRing.closedPoint Ω

variable {Ω : Type} [Field Ω] {M : Type}

theorem lc_ext [IsAlgClosed Ω] {X : Scheme.{0}} (f : X ⟶ Spec (.of Ω)) [LocallyOfFiniteType f] (u v : LocallyConstant X M)
    (h : ∀ p : Spec (.of Ω) ⟶ X, p ≫ f = 𝟙 _ → u (p (o Ω)) = v (p (o Ω))) : u = v := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  let _ : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  refine LocallyConstant.ext (congrFun (Continuous.ext_on (dense_iff_closure_eq.2 closure_closedPoints) u.continuous v.continuous fun x hx => ?_))
  have e := h (pointOfClosedPoint f x hx) (pointOfClosedPoint_comp f x hx)
  have k : pointOfClosedPoint f x hx (o Ω) = x := pointOfClosedPoint_apply f x hx _
  rwa [k] at e

theorem base_eq : Spec.map (CommRingCat.ofHom (algebraMap Ω Ω)) = 𝟙 (Spec (.of Ω)) := Spec.map_id (CommRingCat.of Ω)

abbrev multiplicationByN (A : AbelianVariety Ω) (N : ℕ) : A.X.left ⟶ A.X.left := (𝟙 A.X ^ N).left

theorem irreducible (A : AbelianVariety Ω) : IrreducibleSpace A.X.left :=
  haveI : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  inferInstance

theorem etale_surjective [CharZero Ω] (A : AbelianVariety Ω) {N : ℕ} (hN : N ≠ 0) : Etale (multiplicationByN A N) ∧ Surjective (multiplicationByN A N) := by
  obtain ⟨g, hg, -⟩ := MainClauses.AbelianCuspForms.dimension Ω A
  obtain ⟨-, hc, -⟩ := MainClauses.AbelianCuspForms.to_bundle.1 Ω A
  have e : (MainClauses.AbelianCuspForms.law A.X).schemeNsmul N = multiplicationByN A N := (congrArg Subtype.val (MainClauses.AbelianCuspForms.toPt_pow (𝟙 A.X) N)).symm
  have h : Etale ((MainClauses.AbelianCuspForms.law A.X).schemeNsmul N) :=
    (MainClauses.AbelianCuspForms.law A.X).etale_schemeNsmul_of_isUnit_of_smoothOfRelativeDimension (fun t x y => hc t x y) g N (Nat.cast_ne_zero.2 hN).isUnit
  have := irreducible A
  rw [← e]
  exact ⟨h, (MainClauses.AbelianCuspForms.law A.X).surjective_schemeNsmul_of_flat_of_field hc N⟩

variable {A : AbelianVariety Ω} {N : ℕ}

theorem comm {T : Over (Spec (.of Ω))} (a b : T ⟶ A.X) : Commute a b :=
  haveI : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X
  _root_.mul_comm a b

theorem comp_mulN {T : Over (Spec (.of Ω))} (a : T ⟶ A.X) : a.left ≫ multiplicationByN A N = (a ^ N).left := by
  have e : a ≫ 𝟙 A.X ^ N = a ^ N := by rw [MonObj.comp_pow, Category.comp_id]
  exact congrArg (fun x : T ⟶ A.X => x.left) e

theorem cond_iff {T : Over (Spec (.of Ω))} (a b : T ⟶ A.X) : a.left ≫ multiplicationByN A N = b.left ≫ multiplicationByN A N ↔ a ^ N = b ^ N :=
  ⟨fun h => Over.OverMorphism.ext ((comp_mulN a).symm.trans (h.trans (comp_mulN b))),
    fun h => (comp_mulN a).trans ((congrArg (fun x : T ⟶ A.X => x.left) h).trans (comp_mulN b).symm)⟩

theorem div_pow_eq {T : Over (Spec (.of Ω))} (a b : T ⟶ A.X) (h : a.left ≫ multiplicationByN A N = b.left ≫ multiplicationByN A N) : (a * b⁻¹) ^ N = 1 := by
  rw [(comm a b⁻¹).mul_pow, inv_pow, (cond_iff a b).1 h, mul_inv_cancel]

theorem over_of_cond {T : Scheme.{0}} {a b : T ⟶ A.X.left} (h : a ≫ multiplicationByN A N = b ≫ multiplicationByN A N) : b ≫ A.X.hom = a ≫ A.X.hom := by
  have w : multiplicationByN A N ≫ A.X.hom = A.X.hom := Over.w _
  calc b ≫ A.X.hom = (b ≫ multiplicationByN A N) ≫ A.X.hom := by rw [Category.assoc, w]
    _ = a ≫ A.X.hom := by rw [← h, Category.assoc, w]

def pointMorphism (y : A.Pt) : Spec (.of Ω) ⟶ A.X.left := y.left

theorem lf_comp_hom_eq_id (y : A.Pt) : pointMorphism y ≫ A.X.hom = 𝟙 _ := (Over.w y).trans base_eq

def pt (p : Spec (.of Ω) ⟶ A.X.left) (h : p ≫ A.X.hom = 𝟙 _) : A.Pt := Over.homMk p (h.trans base_eq.symm)

theorem cond_one (y : Torsion A N) : pointMorphism y.1 ≫ multiplicationByN A N = pointMorphism 1 ≫ multiplicationByN A N := (cond_iff y.1 1).2 (y.2.trans (one_pow N).symm)

def ev (z : LocallyConstant (pullback (multiplicationByN A N) (multiplicationByN A N) : Scheme.{0}) M) (y : Torsion A N) : M := val (multiplicationByN A N) z (pointMorphism y.1) (pointMorphism 1) (cond_one y) (o Ω)

theorem val_pt (z : LocallyConstant (pullback (multiplicationByN A N) (multiplicationByN A N) : Scheme.{0}) M) (y : Torsion A N) (a b : A.Pt) (hab : a = y.1 * b)
    (h : pointMorphism a ≫ multiplicationByN A N = pointMorphism b ≫ multiplicationByN A N) : val (multiplicationByN A N) z (pointMorphism a) (pointMorphism b) h (o Ω) = ev z y := by
  let c : A.X ⟶ specAlong (algebraMap Ω Ω) := Over.homMk A.X.hom ((congrArg (A.X.hom ≫ ·) base_eq).trans (Category.comp_id _))
  have hc (x : A.Pt) : x ≫ c = 𝟙 _ := Over.OverMorphism.ext (lf_comp_hom_eq_id x)
  have ht : ((c ≫ y.1) * 𝟙 A.X) ^ N = 𝟙 A.X ^ N := by
    rw [(comm _ _).mul_pow, ← MonObj.comp_pow, y.2, MonObj.comp_one, _root_.one_mul]
  have hx (x : A.Pt) : x ≫ ((c ≫ y.1) * 𝟙 A.X) = y.1 * x := by
    rw [MonObj.comp_mul, ← Category.assoc, hc, Category.id_comp, Category.comp_id]
  have key (x' x : A.Pt) (e : x' = y.1 * x) (h' : pointMorphism x' ≫ multiplicationByN A N = pointMorphism x ≫ multiplicationByN A N) :
      val (multiplicationByN A N) z (pointMorphism x') (pointMorphism x) h' (o Ω) = val (multiplicationByN A N) z _ _ ((cond_iff _ _).2 ht) (pointMorphism x (o Ω)) :=
    val_comp _ z _ _ _ (pointMorphism x) _ _ h' (congrArg pointMorphism (e.trans (hx x).symm)) (congrArg pointMorphism (Category.comp_id x).symm) _
  have := irreducible A
  exact (key a b hab h).trans ((LocallyConstant.apply_eq_of_preconnectedSpace _ _ _).trans (key y.1 1 (_root_.mul_one _).symm (cond_one y)).symm)

def dif (a b : A.Pt) (h : pointMorphism a ≫ multiplicationByN A N = pointMorphism b ≫ multiplicationByN A N) : Torsion A N := ⟨a * b⁻¹, div_pow_eq a b h⟩

theorem val_dif (z : LocallyConstant (pullback (multiplicationByN A N) (multiplicationByN A N) : Scheme.{0}) M) (a b : A.Pt) (h : pointMorphism a ≫ multiplicationByN A N = pointMorphism b ≫ multiplicationByN A N) :
    val (multiplicationByN A N) z (pointMorphism a) (pointMorphism b) h (o Ω) = ev z (dif a b h) := by
  have e : a = (dif a b h).1 * b := by
    change a = a * b⁻¹ * b
    rw [inv_mul_cancel_right]
  exact val_pt z (dif a b h) a b e h

theorem ev_injective [IsAlgClosed Ω] [Etale (multiplicationByN A N)] (z z' : LocallyConstant (pullback (multiplicationByN A N) (multiplicationByN A N) : Scheme.{0}) M) (h : ev z = ev z') : z = z' := by
  refine lc_ext (pullback.fst (multiplicationByN A N) (multiplicationByN A N) ≫ A.X.hom) z z' fun p hp => ?_
  have e : (p ≫ pullback.fst (multiplicationByN A N) (multiplicationByN A N)) ≫ multiplicationByN A N = (p ≫ pullback.snd (multiplicationByN A N) (multiplicationByN A N)) ≫ multiplicationByN A N := by
    rw [Category.assoc, Category.assoc, pullback.condition]
  have ha : (p ≫ pullback.fst (multiplicationByN A N) (multiplicationByN A N)) ≫ A.X.hom = 𝟙 _ := (Category.assoc _ _ _).trans hp
  have key (w : LocallyConstant (pullback (multiplicationByN A N) (multiplicationByN A N) : Scheme.{0}) M) :
      w (p (o Ω)) = ev w (dif (pt _ ha) (pt _ ((over_of_cond e).trans ha)) e) :=
    (val_point _ w p e _).symm.trans (val_dif w (pt _ ha) (pt _ ((over_of_cond e).trans ha)) e)
  rw [key, key, h]

theorem ev_surjective [IsAlgClosed Ω] [Etale (multiplicationByN A N)] [Zero M] (χ : Torsion A N → M) : ∃ z, ev z = χ := by
  let P : Over (Spec (.of Ω)) := Over.mk (pullback.fst (multiplicationByN A N) (multiplicationByN A N) ≫ A.X.hom)
  let a : P ⟶ A.X := Over.homMk (pullback.fst (multiplicationByN A N) (multiplicationByN A N)) rfl
  let b : P ⟶ A.X := Over.homMk (pullback.snd (multiplicationByN A N) (multiplicationByN A N)) (over_of_cond pullback.condition)
  let d : pullback (multiplicationByN A N) (multiplicationByN A N) ⟶ A.X.left := (a * b⁻¹).left
  let e : Spec (.of Ω) ⟶ A.X.left := (1 : Over.mk (𝟙 (Spec (.of Ω))) ⟶ A.X).left
  have hd : d ≫ multiplicationByN A N = (pullback.fst (multiplicationByN A N) (multiplicationByN A N) ≫ A.X.hom) ≫ e :=
    (comp_mulN (a * b⁻¹)).trans ((congrArg (fun x : P ⟶ A.X => x.left) (div_pow_eq a b pullback.condition)).trans MainClauses.AbelianCuspForms.KernelAndImage.one_left)
  have hm (p) : d p ∈ multiplicationByN A N ⁻¹' {e (o Ω)} := by
    change multiplicationByN A N (d p) = e (o Ω)
    rw [← Scheme.Hom.comp_apply, hd, Scheme.Hom.comp_apply]
    exact congrArg e (Subsingleton.elim (α := (Spec (.of Ω) : Scheme.{0})) _ _)
  have := MainClauses.AbelianCuspForms.KernelAndImage.locallyQuasiFinite_of_etale (multiplicationByN A N)
  have := ((multiplicationByN A N).isDiscrete_preimage_singleton (e (o Ω))).to_subtype
  have hi : Function.Injective fun y : Torsion A N => pointMorphism y.1 (o Ω) := fun y y' h =>
    Subtype.ext (Over.OverMorphism.ext (ext_of_apply_closedPoint_eq A.X.hom (lf_comp_hom_eq_id y.1) (lf_comp_hom_eq_id y'.1) h))
  let F : A.X.left → M := Function.extend (fun y : Torsion A N => pointMorphism y.1 (o Ω)) χ 0
  refine ⟨⟨fun p => F (d p), (IsLocallyConstant.of_discrete fun x : ↥(multiplicationByN A N ⁻¹' {e (o Ω)}) => F x).comp_continuous (d.continuous.subtype_mk hm)⟩, funext fun y => ?_⟩
  let q : specAlong (algebraMap Ω Ω) ⟶ P := Over.homMk (pullback.lift (pointMorphism y.1) (pointMorphism 1) (cond_one y))
    ((pullback.lift_fst_assoc (pointMorphism y.1) (pointMorphism 1) (cond_one y) A.X.hom).trans (Over.w y.1))
  have ha : q ≫ a = y.1 := Over.OverMorphism.ext (pullback.lift_fst (pointMorphism y.1) (pointMorphism 1) (cond_one y))
  have hb : q ≫ b = 1 := Over.OverMorphism.ext (pullback.lift_snd (pointMorphism y.1) (pointMorphism 1) (cond_one y))
  have hq : q ≫ (a * b⁻¹) = y.1 := by rw [MonObj.comp_mul, GrpObj.comp_inv, ha, hb, inv_one, _root_.mul_one]
  have hq' : pullback.lift (pointMorphism y.1) (pointMorphism 1) (cond_one y) ≫ d = pointMorphism y.1 := congrArg pointMorphism hq
  change F (d (pullback.lift (pointMorphism y.1) (pointMorphism 1) (cond_one y) (o Ω))) = χ y
  rw [← Scheme.Hom.comp_apply, hq']
  exact hi.extend_apply χ 0 y

variable [Add M] {z : LocallyConstant (pullback (multiplicationByN A N) (multiplicationByN A N) : Scheme.{0}) M}

theorem character (h : IsCocycle (multiplicationByN A N) z) : IsCharacter (ev z) := fun x y w e => by
  have k := congrArg (fun u : LocallyConstant (Spec (.of Ω) : Scheme.{0}) M => u (o Ω))
    (h _ (pointMorphism w.1) (pointMorphism y.1) (pointMorphism 1) ((cond_one w).trans (cond_one y).symm) (cond_one y))
  exact k.symm.trans (congrArg (· + ev z y) (val_pt z x w.1 y.1 e _))

theorem cocycle_aux [IsAlgClosed Ω] (hz : IsCharacter (ev z)) (T : Scheme.{0}) (a b c : T ⟶ A.X.left) (h : a ≫ multiplicationByN A N = b ≫ multiplicationByN A N) (h' : b ≫ multiplicationByN A N = c ≫ multiplicationByN A N)
    [LocallyOfFiniteType (a ≫ A.X.hom)] : val (multiplicationByN A N) z a b h + val (multiplicationByN A N) z b c h' = val (multiplicationByN A N) z a c (h.trans h') := by
  refine lc_ext (a ≫ A.X.hom) _ _ fun p hp => ?_
  have e : (p ≫ a) ≫ multiplicationByN A N = (p ≫ b) ≫ multiplicationByN A N := by rw [Category.assoc, Category.assoc, h]
  have e' : (p ≫ b) ≫ multiplicationByN A N = (p ≫ c) ≫ multiplicationByN A N := by rw [Category.assoc, Category.assoc, h']
  have ha : (p ≫ a) ≫ A.X.hom = 𝟙 _ := (Category.assoc _ _ _).trans hp
  have hb := (over_of_cond e).trans ha
  have hc := (over_of_cond e').trans hb
  have k1 := (val_comp _ z a b h p _ _ e rfl rfl (o Ω)).symm.trans (val_dif z (pt _ ha) (pt _ hb) e)
  have k2 := (val_comp _ z b c h' p _ _ e' rfl rfl (o Ω)).symm.trans (val_dif z (pt _ hb) (pt _ hc) e')
  have k3 := (val_comp _ z a c (h.trans h') p _ _ (e.trans e') rfl rfl (o Ω)).symm.trans (val_dif z (pt _ ha) (pt _ hc) (e.trans e'))
  rw [LocallyConstant.add_apply, k1, k2, k3]
  refine (hz _ _ _ ?_).symm
  change pt _ ha * (pt _ hc)⁻¹ = pt _ ha * (pt _ hb)⁻¹ * (pt _ hb * (pt _ hc)⁻¹)
  rw [← _root_.mul_assoc, inv_mul_cancel_right]

theorem cocycle [IsAlgClosed Ω] [Etale (multiplicationByN A N)] (hz : IsCharacter (ev z)) : IsCocycle (multiplicationByN A N) z := by
  intro T a b c h h'
  let f := pullback.fst (multiplicationByN A N) (multiplicationByN A N)
  let s := pullback.snd (multiplicationByN A N) (multiplicationByN A N)
  have e : (pullback.fst s f ≫ f) ≫ multiplicationByN A N = (pullback.fst s f ≫ s) ≫ multiplicationByN A N := by
    rw [Category.assoc, Category.assoc, pullback.condition]
  have e' : (pullback.fst s f ≫ s) ≫ multiplicationByN A N = (pullback.snd s f ≫ s) ≫ multiplicationByN A N := by
    rw [pullback.condition, Category.assoc, Category.assoc, pullback.condition]
  have : LocallyOfFiniteType f := inferInstanceAs (LocallyOfFiniteType (pullback.fst (multiplicationByN A N) (multiplicationByN A N)))
  have k := cocycle_aux hz _ _ _ _ e e'
  let p : T ⟶ pullback s f := pullback.lift (pullback.lift a b h) (pullback.lift b c h') ((pullback.lift_snd a b h).trans (pullback.lift_fst b c h').symm)
  have ha : a = p ≫ pullback.fst s f ≫ f := ((pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst a b h)).symm
  have hb : b = p ≫ pullback.fst s f ≫ s := ((pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_snd a b h)).symm
  have hc : c = p ≫ pullback.snd s f ≫ s := ((pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_snd b c h')).symm
  ext t
  rw [LocallyConstant.add_apply, val_comp _ z _ _ e p a b h ha hb, val_comp _ z _ _ e' p b c h' hb hc, val_comp _ z _ _ (e.trans e') p a c _ ha hc, ← k,
    LocallyConstant.add_apply]

end MainClauses.ArithmeticGeometry.AbelGeometry.Level
