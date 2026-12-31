import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.Statements
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.PairingsBaseChange
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.TraitValuationRing
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Specialisation.ExtremeCell
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.CartesianLocalisations
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.ModificationProperties
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.LocalityOnOpens
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ArrowCategory
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.OffDiagonal
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.DimensionOne
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory MvPolynomial
noncomputable section
namespace NearbyCycles
namespace NaiveChartRingTower
section tower
variable {O : Type} [CommRing O] {A : Type} [CommRing A] [Algebra O A] {k : ℕ} (s : Fin k → A)

def inc (t : O) : A →+* NaiveChartFamily A s t := (Ideal.Quotient.mk _).comp C
def gen (t : O) (j : Fin k) : NaiveChartFamily A s t := Ideal.Quotient.mk _ (X j)

theorem gen_rel (t : O) (j : Fin k) : inc s t (s j) * gen s t j = inc s t (algebraMap O A t) := by
  have h : C (s j) * X j - C (algebraMap O A t) ∈ Ideal.span (Set.range fun j =>
    MvPolynomial.C (s j) * MvPolynomial.X j - MvPolynomial.C (algebraMap O A t)) := Ideal.subset_span ⟨j, rfl⟩
  have := (Ideal.Quotient.eq_zero_iff_mem).2 h
  rw [map_sub, map_mul, sub_eq_zero] at this
  exact this

variable {s}
def lift {T : Type} [CommRing T] (b : A →+* T) (w : Fin k → T) (t : O) (h : ∀ j, b (s j) * w j = b (algebraMap O A t)) :
    NaiveChartFamily A s t →+* T :=
  Ideal.Quotient.lift _ (eval₂Hom b w) (fun x hx => by
    refine Submodule.span_induction (p := fun x _ => eval₂Hom b w x = 0) ?_ (by simp) ?_ ?_ hx
    · rintro _ ⟨a, rfl⟩
      simp [h a]
    · intro x y _ _ hx hy
      rw [map_add, hx, hy, add_zero]
    · intro c x _ hx
      rw [smul_eq_mul, map_mul, hx, mul_zero])

theorem lift_inc {T : Type} [CommRing T] (b : A →+* T) (w : Fin k → T) (t : O) (h) : (lift (s := s) b w t h).comp (inc s t) = b := by
  ext x
  simp [lift, inc]

theorem lift_gen {T : Type} [CommRing T] (b : A →+* T) (w : Fin k → T) (t : O) (h) (j : Fin k) :
    lift (s := s) b w t h (gen s t j) = w j := by
  simp [lift, gen]

theorem hom_ext {T : Type} [CommRing T] {t : O} {f g : NaiveChartFamily A s t →+* T} (h₁ : f.comp (inc s t) = g.comp (inc s t))
    (h₂ : ∀ j, f (gen s t j) = g (gen s t j)) : f = g :=
  Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun a => RingHom.congr_fun h₁ a) h₂)

theorem inc_eq (t : O) : inc s t = algebraMap A (NaiveChartFamily A s t) := rfl

variable (s) {t u : ℕ → O} (ht : ∀ m, t m = u m * t (m + 1))
include ht
def tr (m : ℕ) : NaiveChartFamily A s (t m) →+* NaiveChartFamily A s (t (m + 1)) :=
  lift (inc s (t (m + 1))) (fun j => inc s (t (m + 1)) (algebraMap O A (u m)) * gen s (t (m + 1)) j) (t m) (fun j => by
    rw [ht m, map_mul, map_mul, ← gen_rel]
    ring)

theorem tr_inc (m : ℕ) : (tr s ht m).comp (inc s (t m)) = inc s (t (m + 1)) := lift_inc _ _ _ _

theorem tr_gen (m : ℕ) (j : Fin k) :
    tr s ht m (gen s (t m) j) = inc s (t (m + 1)) (algebraMap O A (u m)) * gen s (t (m + 1)) j :=
  lift_gen _ _ _ _ j

def seq : ℕ ⥤ CommRingCat := Functor.ofSequence (X := fun m => CommRingCat.of (NaiveChartFamily A s (t m)))
  fun m => CommRingCat.ofHom (tr s ht m)

theorem seq_succ (m : ℕ) : (seq s ht).map (homOfLE (Nat.le_add_right m 1)) = CommRingCat.ofHom (tr s ht m) :=
  Functor.ofSequence_map_homOfLE_succ _ m

def toSeq : (Functor.const ℕ).obj (CommRingCat.of A) ⟶ seq s ht :=
  NatTrans.ofSequence (fun m => CommRingCat.ofHom (inc s (t m))) fun m => by
    rw [seq_succ]
    refine (Category.id_comp _).trans ?_
    exact (congrArg CommRingCat.ofHom (tr_inc s ht m)).symm.trans (CommRingCat.ofHom_comp _ _)

def tw : ℕᵒᵖ ⥤ Over (Sp A) :=
  Over.lift ((seq s ht).op ⋙ Scheme.Spec)
    { app := fun d => Scheme.Spec.map (((toSeq s ht).app d.unop).op)
      naturality := fun i j a => by
        have e : (toSeq s ht).app j.unop ≫ (seq s ht).map a.unop = (toSeq s ht).app i.unop :=
          ((toSeq s ht).naturality a.unop).symm.trans (Category.id_comp _)
        change Scheme.Spec.map ((seq s ht).map a.unop).op ≫ Scheme.Spec.map ((toSeq s ht).app j.unop).op =
          Scheme.Spec.map ((toSeq s ht).app i.unop).op ≫ 𝟙 _
        rw [Category.comp_id, ← Functor.map_comp, ← op_comp, e] }

theorem tw_hom (m : ℕ) : ((tw s ht).obj (op m)).hom = specMapOfRingHom₂ (algebraMap A (NaiveChartFamily A s (t m))) := rfl
end tower
end NaiveChartRingTower
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace SpecMapRingHomCorrespondence
variable {O : Type} [CommRing O] {A : Type} [CommRing A] [Algebra O A] {k : ℕ} (s : Fin k → A) (t : O)
def rh {N : Type} [CommRing N] {Y : SmallScheme₂} (a : Y ⟶ Sp N) : N →+* Γ(Y, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of N)).inv ≫ a.appTop).hom
theorem rh_comp_spm {N N' : Type} [CommRing N] [CommRing N'] {Y : SmallScheme₂} (a : Y ⟶ Sp N) (φ : N' →+* N) :
    rh (a ≫ specMapOfRingHom₂ φ) = (rh a).comp φ := by
  simp only [rh, Scheme.Hom.comp_appTop]
  rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
  rfl
theorem hom_ext_toSpec_of_ringHom_eq {N : Type} [CommRing N] {Y : SmallScheme₂} {a a' : Y ⟶ Sp N} (h : rh a = rh a') : a = a' := by
  apply ext_of_isAffine
  have h' : (Scheme.ΓSpecIso (CommRingCat.of N)).inv ≫ a.appTop = (Scheme.ΓSpecIso (CommRingCat.of N)).inv ≫ a'.appTop :=
    CommRingCat.hom_ext h
  simpa using h'
def toSpecOfRingHom {N : Type} [CommRing N] (Y : SmallScheme₂) (φ : N →+* Γ(Y, ⊤)) : Y ⟶ Sp N := Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)
theorem rh_toSp_eq {N : Type} [CommRing N] (Y : SmallScheme₂) (φ : N →+* Γ(Y, ⊤)) : rh (toSpecOfRingHom Y φ) = φ := by
  ext r
  simp [rh, toSpecOfRingHom]
theorem uniq {Y : SmallScheme₂} {a a' : Y ⟶ Sp (NaiveChartFamily A s t)} (h : a ≫ specMapOfRingHom₂ (NaiveChartRingTower.inc s t) = a' ≫ specMapOfRingHom₂ (NaiveChartRingTower.inc s t))
    (hu : ∀ j, IsUnit (rh (a ≫ specMapOfRingHom₂ (NaiveChartRingTower.inc s t)) (s j))) : a = a' := by
  apply hom_ext_toSpec_of_ringHom_eq
  have h1 : (rh a).comp (NaiveChartRingTower.inc s t) = (rh a').comp (NaiveChartRingTower.inc s t) := by rw [← rh_comp_spm, ← rh_comp_spm, h]
  refine NaiveChartRingTower.hom_ext h1 fun j => ?_
  have e := congrArg (rh a) (NaiveChartRingTower.gen_rel s t j)
  have e' := congrArg (rh a') (NaiveChartRingTower.gen_rel s t j)
  have c1 := RingHom.congr_fun h1 (s j)
  have c2 := RingHom.congr_fun h1 (algebraMap O A t)
  simp only [map_mul, RingHom.comp_apply] at e e' c1 c2
  rw [rh_comp_spm] at hu
  have hj := hu j
  rw [RingHom.comp_apply] at hj
  rw [c2, ← e', ← c1] at e
  exact hj.mul_left_cancel e
end SpecMapRingHomCorrespondence
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace ChartTransitionMorphisms
open SpecMapRingHomCorrespondence
theorem ringHom_comp_isoSpec_hom {X Y : SmallScheme₂} [IsAffine X] (a : Y ⟶ X) : rh (a ≫ X.isoSpec.hom) = a.appTop.hom := by
  ext r
  have e : X.isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(X, ⊤)).hom := Scheme.toSpecΓ_appTop X
  simp only [rh, Scheme.Hom.comp_appTop, e]
  simp
theorem toSp_rh_eq {N : Type} [CommRing N] {Y : SmallScheme₂} (a : Y ⟶ Sp N) : toSpecOfRingHom Y (rh a) = a := hom_ext_toSpec_of_ringHom_eq (rh_toSp_eq Y (rh a))
variable {O : Type} [CommRing O] {X : SmallScheme₂} [IsAffine X] [Algebra O Γ(X, ⊤)] (σ : Γ(X, ⊤)) {t u : ℕ → O} (ht : ∀ m, t m = u m * t (m + 1))
abbrev ChartScheme (m : ℕ) : SmallScheme₂ := Sp (NaiveChartFamily Γ(X, ⊤) (fun _ : Fin 1 => σ) (t m))
abbrev πm (m : ℕ) : ChartScheme σ (t := t) m ⟶ Sp Γ(X, ⊤) := specMapOfRingHom₂ (NaiveChartRingTower.inc (fun _ : Fin 1 => σ) (t m))
def toChartOfSection {Y : SmallScheme₂} (a : Y ⟶ X) (m : ℕ) (τ : Γ(Y, ⊤)) (hτ : a.appTop σ * τ = a.appTop (algebraMap O Γ(X, ⊤) (t m))) :
    Y ⟶ ChartScheme σ (t := t) m :=
  toSpecOfRingHom Y (NaiveChartRingTower.lift (rh (a ≫ X.isoSpec.hom)) (fun _ => τ) (t m) (fun _ => by rw [ringHom_comp_isoSpec_hom]; exact hτ))
theorem toChartOfSection_π {Y : SmallScheme₂} (a : Y ⟶ X) (m : ℕ) (τ : Γ(Y, ⊤)) (hτ) : toChartOfSection σ (t := t) a m τ hτ ≫ πm σ m = a ≫ X.isoSpec.hom := by
  apply hom_ext_toSpec_of_ringHom_eq
  rw [toChartOfSection, rh_comp_spm, rh_toSp_eq, NaiveChartRingTower.lift_inc]
theorem toChartOfSection_ρ {Y : SmallScheme₂} (a : Y ⟶ X) (m : ℕ) (τ : Γ(Y, ⊤)) (hτ) : toChartOfSection σ (t := t) a m τ hτ ≫ πm σ m ≫ X.isoSpec.inv = a := by
  rw [← Category.assoc, toChartOfSection_π, Category.assoc, Iso.hom_inv_id, Category.comp_id]
theorem chartScheme_hom_ext {Y : SmallScheme₂} (m : ℕ) {a a' : Y ⟶ ChartScheme σ (t := t) m} (h : a ≫ πm σ m = a' ≫ πm σ m)
    (hu : IsUnit ((a ≫ πm σ m ≫ X.isoSpec.inv).appTop σ)) : a = a' := by
  refine uniq _ _ h fun _ => ?_
  have e : a ≫ πm σ m = (a ≫ πm σ m ≫ X.isoSpec.inv) ≫ X.isoSpec.hom := by simp
  rw [e, ringHom_comp_isoSpec_hom]
  exact hu
def trm (m m' : ℕ) (h : m ≤ m') : ChartScheme σ (t := t) m' ⟶ ChartScheme σ (t := t) m :=
  ((NaiveChartRingTower.tw (fun _ : Fin 1 => σ) ht).map (homOfLE h).op).left
theorem trm_comp_pi (m m' : ℕ) (h : m ≤ m') : trm σ ht m m' h ≫ πm σ m = πm σ m' := by
  have e := Over.w ((NaiveChartRingTower.tw (fun _ : Fin 1 => σ) ht).map (homOfLE h).op)
  rw [NaiveChartRingTower.tw_hom, NaiveChartRingTower.tw_hom] at e
  exact e
theorem trm_comp_trm (m m' m'' : ℕ) (h : m ≤ m') (h' : m' ≤ m'') :
    trm σ ht m' m'' h' ≫ trm σ ht m m' h = trm σ ht m m'' (h.trans h') := by
  have e := (NaiveChartRingTower.tw (fun _ : Fin 1 => σ) ht).map_comp (homOfLE h').op (homOfLE h).op
  exact (congrArg (fun φ => φ.left) e).symm
end ChartTransitionMorphisms
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace ChartGenericMapLift
open SpecMapRingHomCorrespondence ChartTransitionMorphisms ChartSystemTransitions
variable {O : Type} [CommRing O] {X G : SmallScheme₂} [IsAffine X] [Algebra O Γ(X, ⊤)] (σ : Γ(X, ⊤)) {t u : ℕ → O}
  (ht : ∀ m, t m = u m * t (m + 1)) (g : G ⟶ X) (hu : IsUnit (g.appTop σ))
def gm (m : ℕ) : G ⟶ ChartScheme σ (t := t) m :=
  toChartOfSection σ g m (hu.unit⁻¹ * g.appTop (algebraMap O Γ(X, ⊤) (t m))) (by
    rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])
theorem gm_π (m : ℕ) : gm σ g hu (t := t) m ≫ πm σ m = g ≫ X.isoSpec.hom := toChartOfSection_π σ g m _ _
def naiveChartTower : SchemeTowerUnder g where
  Xm := ChartScheme σ (t := t)
  ρ m := πm σ m ≫ X.isoSpec.inv
  tr := trm σ ht
  tr_ρ m m' h := by rw [← Category.assoc, trm_comp_pi]
  tr_tr := trm_comp_trm σ ht
  gm := gm σ g hu
  gm_ρ m := toChartOfSection_ρ σ g m _ _
  gm_tr m m' h := by
    apply chartScheme_hom_ext σ m
    · rw [Category.assoc, trm_comp_pi, gm_π, gm_π]
    · have e : (gm σ g hu (t := t) m' ≫ trm σ ht m m' h) ≫ πm σ m ≫ X.isoSpec.inv = g := by
        rw [Category.assoc, ← Category.assoc (trm σ ht m m' h), trm_comp_pi, ← Category.assoc, gm_π, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      rw [e]
      exact hu
theorem chs_rho_eq (m : ℕ) : (naiveChartTower σ ht g hu).ρ m = πm σ m ≫ X.isoSpec.inv := rfl
theorem lift {U : SmallScheme₂} (a : U ⟶ X) (gU : G ⟶ U) (hg : gU ≫ a = g) (m : ℕ) (τ : Γ(U, ⊤))
    (hτ : τ * a.appTop σ = a.appTop (algebraMap O Γ(X, ⊤) (t m))) :
    ∃ q : U ⟶ (naiveChartTower σ ht g hu).Xm m, q ≫ (naiveChartTower σ ht g hu).ρ m = a ∧ gU ≫ q = (naiveChartTower σ ht g hu).gm m := by
  refine ⟨toChartOfSection σ (t := t) a m τ (by rw [mul_comm]; exact hτ), toChartOfSection_ρ σ a m τ _, ?_⟩
  apply chartScheme_hom_ext σ m
  · show (gU ≫ toChartOfSection σ a m τ _) ≫ πm σ m = gm σ g hu m ≫ πm σ m
    rw [Category.assoc, toChartOfSection_π, gm_π, ← Category.assoc, hg]
  · have e : (gU ≫ toChartOfSection σ (t := t) a m τ (by rw [mul_comm]; exact hτ)) ≫ πm σ m ≫ X.isoSpec.inv = g := by
      rw [Category.assoc, toChartOfSection_ρ, hg]
    exact (congrArg (fun z : G ⟶ X => IsUnit (z.appTop σ)) e).mpr hu
end ChartGenericMapLift
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
namespace GenericFibreUnitRange
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {X : SmallScheme₂} {f : X ⟶ Sp O} (Φ : Fib O K f)
theorem isUnit_genericFibre_of_dvd_globalConstant (σ : Γ(X, ⊤)) (t₀ : O) (ht₀ : t₀ ≠ 0) (hσ : σ ∣ globalConstant f t₀) : IsUnit (Φ.g.appTop σ) := by
  haveI : IsDomain O := Trait.dom (K := K)
  haveI : IsFractionRing O K := Trait.fr
  obtain ⟨c, hc⟩ := hσ
  have h1 : Φ.g.appTop (globalConstant f t₀) = Φ.g.appTop σ * Φ.g.appTop c := by rw [hc, map_mul]
  have e : Φ.g.appTop (globalConstant f t₀) = Φ.fG.appTop ((specMapOfRingHom₂ (algebraMap O K)).appTop ((Scheme.ΓSpecIso (.of O)).inv t₀)) := by
    have w := congrArg (fun z => z.appTop ((Scheme.ΓSpecIso (.of O)).inv t₀)) Φ.sqG.w
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at w
    exact w
  have e2 : (specMapOfRingHom₂ (algebraMap O K)).appTop ((Scheme.ΓSpecIso (.of O)).inv t₀) =
      (Scheme.ΓSpecIso (.of K)).inv (algebraMap O K t₀) := by
    have w := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap O K))
    exact (congrArg (fun z => z.hom t₀) w).symm
  have hK : IsUnit (algebraMap O K t₀) := isUnit_iff_ne_zero.2 fun h =>
    ht₀ ((IsFractionRing.injective O K) (h.trans (map_zero _).symm))
  have h2 : IsUnit (Φ.g.appTop (globalConstant f t₀)) := by
    rw [e, e2]
    exact (hK.map _).map _
  rw [h1] at h2
  exact isUnit_of_mul_isUnit_left h2
theorem range_g (σ : Γ(X, ⊤)) (hu : IsUnit (Φ.g.appTop σ)) : Set.range Φ.g ⊆ (X.basicOpen σ : Set X) := by
  rintro _ ⟨z, rfl⟩
  have : z ∈ Φ.G.basicOpen (Φ.g.appTop σ) := by rw [Scheme.basicOpen_of_isUnit _ hu]; trivial
  rw [← Scheme.preimage_basicOpen_top] at this
  exact this
theorem pre_sub : f ⁻¹' {closedPoint O} ⊆ Set.range Φ.i := by
  intro x hx
  have h : f x = specMapOfRingHom₂ (residue O) (closedPoint (ResidueField O)) := by
    haveI : IsLocalHom (CommRingCat.Hom.hom (CommRingCat.ofHom (residue O))) := (inferInstance : IsLocalHom (residue O))
    rw [Spec_closedPoint]; exact hx
  obtain ⟨z, hz1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := specMapOfRingHom₂ (residue O)) x (closedPoint (ResidueField O)) h
  refine ⟨Φ.sqS.isoPullback.inv z, ?_⟩
  rw [← hz1, ← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst]
end GenericFibreUnitRange
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace BasicOpenUnitChart
open SpecMapRingHomCorrespondence ChartTransitionMorphisms
theorem isUnit_basicOpen_appTop {X : SmallScheme₂} (σ : Γ(X, ⊤)) : IsUnit ((X.basicOpen σ).ι.appTop σ) := by
  have h1 := X.toRingedSpace.isUnit_res_basicOpen σ
  have e : (X.basicOpen σ).ι.appTop σ = X.presheaf.map (eqToHom (Scheme.Opens.ι_image_top (X.basicOpen σ))).op
      (X.presheaf.map (homOfLE (X.basicOpen_le σ)).op σ) := by
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  rw [e]
  exact h1.map _
variable {O : Type} [CommRing O] {X : SmallScheme₂} [IsAffine X] [Algebra O Γ(X, ⊤)] (f : X ⟶ Sp O) (σ : Γ(X, ⊤)) {t u : ℕ → O}
  (ht : ∀ m, t m = u m * t (m + 1))
def τm (m : ℕ) : Γ(ChartScheme σ (t := t) m, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (NaiveChartFamily Γ(X, ⊤) (fun _ : Fin 1 => σ) (t m)))).inv (NaiveChartRingTower.gen _ (t m) 0)
theorem app_inv {N : Type} [CommRing N] {Y : SmallScheme₂} (a : Y ⟶ Sp N) (r : N) :
    a.appTop ((Scheme.ΓSpecIso (CommRingCat.of N)).inv r) = rh a r := rfl
theorem app_p {Y : SmallScheme₂} (m : ℕ) (q : Y ⟶ ChartScheme σ (t := t) m) (r : Γ(X, ⊤)) :
    (q ≫ πm σ m ≫ X.isoSpec.inv).appTop r = rh q (NaiveChartRingTower.inc _ (t m) r) := by
  have e : (q ≫ πm σ m ≫ X.isoSpec.inv) ≫ X.isoSpec.hom = q ≫ πm σ m := by simp
  rw [← RingHom.comp_apply, ← rh_comp_spm, ← e, ringHom_comp_isoSpec_hom]
theorem rh_id_apply {N : Type} [CommRing N] (r : N) : rh (𝟙 (Sp N)) r = (Scheme.ΓSpecIso (CommRingCat.of N)).inv r := by
  simp [rh]
theorem isUniversalDivisionChart_naiveChart (hA : ∀ a, algebraMap O Γ(X, ⊤) a = globalConstant f a) (m : ℕ) :
    IsUniversalDivisionChart (πm σ (t := t) m ≫ X.isoSpec.inv) (τm σ m) σ (globalConstant f (t m)) := by
  refine ⟨?_, fun Z a τ' hτ' => ?_⟩
  · have k1 := app_p σ (t := t) m (𝟙 _) σ
    have k2 := app_p σ (t := t) m (𝟙 _) (globalConstant f (t m))
    simp only [Category.id_comp] at k1 k2
    show τm σ m * (πm σ m ≫ X.isoSpec.inv).appTop σ = (πm σ m ≫ X.isoSpec.inv).appTop (globalConstant f (t m))
    rw [k1, k2, ← hA, ← NaiveChartRingTower.gen_rel _ _ (0 : Fin 1), map_mul, mul_comm]
    rfl
  · have h' : a.appTop σ * τ' = a.appTop (algebraMap O Γ(X, ⊤) (t m)) := by
      rw [hA, mul_comm]; exact hτ'
    refine ⟨toChartOfSection σ (t := t) a m τ' h', ⟨toChartOfSection_ρ σ a m τ' h', ?_⟩, ?_⟩
    · show (toChartOfSection σ a m τ' h').appTop (τm σ m) = τ'
      rw [τm, app_inv, toChartOfSection, rh_toSp_eq, NaiveChartRingTower.lift_gen]
    · rintro q' ⟨hq', hτq'⟩
      apply hom_ext_toSpec_of_ringHom_eq
      rw [toChartOfSection, rh_toSp_eq]
      refine NaiveChartRingTower.hom_ext ?_ fun j => ?_
      · ext r
        rw [RingHom.comp_apply, NaiveChartRingTower.lift_inc, ringHom_comp_isoSpec_hom, ← app_p σ (t := t) m q' r, hq']
      · rw [NaiveChartRingTower.lift_gen, Subsingleton.elim j 0, ← app_inv]
        exact hτq'
end BasicOpenUnitChart
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace ChartTowerLocalisationMap
open SpecMapRingHomCorrespondence ChartTransitionMorphisms BasicOpenUnitChart
variable {O : Type} [CommRing O] {X G : SmallScheme₂} [IsAffine X] [Algebra O Γ(X, ⊤)] (σ : Γ(X, ⊤)) {t u : ℕ → O}
  (ht : ∀ m, t m = u m * t (m + 1)) (g : G ⟶ X) (hu : IsUnit (g.appTop σ))
def lam (m : ℕ) : (X.basicOpen σ : SmallScheme₂) ⟶ ChartScheme σ (t := t) m :=
  toChartOfSection σ (X.basicOpen σ).ι m ((isUnit_basicOpen_appTop σ).unit⁻¹ * (X.basicOpen σ).ι.appTop (algebraMap O Γ(X, ⊤) (t m))) (by
    rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])
theorem g₀_ex (hu : IsUnit (g.appTop σ)) : Set.range g ⊆ Set.range (X.basicOpen σ).ι := by
  rintro _ ⟨z, rfl⟩
  rw [Scheme.Opens.range_ι]
  have : z ∈ G.basicOpen (g.appTop σ) := by rw [Scheme.basicOpen_of_isUnit _ hu]; trivial
  rw [← Scheme.preimage_basicOpen_top] at this
  exact this
def tw : ChartTowerTransitionMaps.ChartTower g where
  Y := ChartScheme σ (t := t)
  p m := πm σ m ≫ X.isoSpec.inv
  tr := trm σ ht
  htr m m' h := by rw [← Category.assoc, trm_comp_pi]
  htt := trm_comp_trm σ ht
  D := X.basicOpen σ
  k := (X.basicOpen σ).ι
  lam := lam σ
  chartCompProj m := toChartOfSection_ρ σ _ m _ _
  hlt m m' h := by
    apply chartScheme_hom_ext σ m
    · rw [Category.assoc, trm_comp_pi, lam, lam, toChartOfSection_π, toChartOfSection_π]
    · have e : (lam σ m' ≫ trm σ ht m m' h) ≫ πm σ m ≫ X.isoSpec.inv = (X.basicOpen σ).ι := by
        rw [Category.assoc, ← Category.assoc (trm σ ht m m' h), trm_comp_pi, lam, toChartOfSection_ρ]
      exact (congrArg (fun z : (X.basicOpen σ : SmallScheme₂) ⟶ X => IsUnit (z.appTop σ)) e).mpr (isUnit_basicOpen_appTop σ)
  gm := ChartGenericMapLift.gm σ g hu
  hgm m := toChartOfSection_ρ σ g m _ _
  g₀ := IsOpenImmersion.lift (X.basicOpen σ).ι g (g₀_ex σ g hu)
  hg₀ := IsOpenImmersion.lift_fac _ _ _
  hgl m := by
    apply chartScheme_hom_ext σ m
    · rw [Category.assoc, lam, toChartOfSection_π, ← Category.assoc, IsOpenImmersion.lift_fac, ChartGenericMapLift.gm_π σ g hu (t := t) m]
    · have e : (IsOpenImmersion.lift (X.basicOpen σ).ι g (g₀_ex σ g hu) ≫ lam σ (t := t) m) ≫ πm σ m ≫ X.isoSpec.inv = g := by
        rw [Category.assoc, lam, toChartOfSection_ρ, IsOpenImmersion.lift_fac]
      exact (congrArg (fun z : G ⟶ X => IsUnit (z.appTop σ)) e).mpr hu
end ChartTowerLocalisationMap
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
variable (Λ : Type) [Field Λ]
def HomConstructibleStalkwiseColimit : Prop := ∀ ⦃X : SmallScheme₂⦄ [IsQuasiCompactSeparated X] [IsNoetherian X] (W : ℕ → D Λ X) (W₀ : D Λ X)
  (ρ : ∀ m m', m ≤ m' → DerivedArrowOver (𝟙 X) 0 (W m') (W m)) (β : ∀ m, DerivedArrowOver (𝟙 X) 0 W₀ (W m)) (a : ℤ), (∀ m, (W m).IsGE a) →
  W₀.IsGE a → (∀ m m' (h : m ≤ m'), (β m').comp (ρ m m' h) (𝟙 X) 0 = β m) →
  (∀ m m' m'' (h : m ≤ m') (h' : m' ≤ m''), (ρ m' m'' h').comp (ρ m m' h) (𝟙 X) 0 = ρ m m'' (h.trans h')) →
  (∀ x : GPt X, IsCohomologyColimitAt Λ W W₀ ρ β x.x) → ∀ (E : D Λ X), EtaleDuality.IsConstructibleComplex E → ∀ (n : ℤ) (z : DerivedArrowOver (𝟙 X) n W₀ E),
  ∃ m, ∃ y : DerivedArrowOver (𝟙 X) n (W m) E, (β m).comp y (𝟙 X) n = z
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
variable (Λ : Type) [Field Λ] (l : ℕ)
def SpecialFibreTriangleLift : Prop := ForallTraits l fun O K _ _ _ _ => PreValuationRing O → ¬ IsField O →
  ∀ ⦃X : SmallScheme₂⦄ [IsAffine X] (f : X ⟶ Sp O) [LocallyOfFiniteType f] (Φ : Fib O K f) (σ : Γ(X, ⊤)) (t₀ : O), t₀ ≠ 0 →
  σ ∣ globalConstant f t₀ → ∀ (x : NearbyCyclesData Φ.g Φ.i (done Λ Φ.G)) ⦃J P : D Λ X⦄ (R : Tri J x.B₁ P), IsSub (Set.range Φ.i) R.a →
  IsRes (Set.range Φ.i) R.b → ∀ (V₀ : D Λ X) (φ₀ : DerivedArrowOver (X.basicOpen σ).ι 0 ((derivedEtalePullback Λ (X.basicOpen σ).ι).obj J) V₀), φ₀.IsPush →
  ∀ (g₀ : Φ.G ⟶ X.basicOpen σ) (hg₀ : g₀ ≫ (X.basicOpen σ).ι = Φ.g)
    (e₀ : DerivedArrowOver g₀ 0 (done Λ Φ.G) ((derivedEtalePullback Λ (X.basicOpen σ).ι).obj J)),
  e₀.comp (DerivedArrowOver.cartesianArrow (X.basicOpen σ).ι J) Φ.g 0 hg₀ = x.φ.comp R.a Φ.g 0 →
  ∀ (ι₀ : DerivedArrowOver (𝟙 X) 0 x.B₁ V₀), x.φ.comp ι₀ Φ.g 0 = e₀.comp φ₀ Φ.g 0 hg₀ →
  ∀ (ξ₀ : DerivedArrowOver (𝟙 Φ.S) 0 x.B₀ ((derivedEtalePullback Λ Φ.i).obj V₀)), ξ₀.comp (DerivedArrowOver.cartesianArrow Φ.i V₀) Φ.i 0 = x.χ.comp ι₀ Φ.i 0 →
  ∀ ⦃E : D Λ Φ.S⦄ (a : DerivedArrowOver (𝟙 Φ.S) 0 x.B₀ E),
  (DerivedArrowOver.cartesianArrow (Φ.S.basicOpen (fn Φ.i σ)).ι x.B₀).comp a (Φ.S.basicOpen (fn Φ.i σ)).ι 0 = 0 →
  ∃ a₀ : DerivedArrowOver (𝟙 Φ.S) 0 ((derivedEtalePullback Λ Φ.i).obj V₀) E, ξ₀.comp a₀ (𝟙 Φ.S) 0 = a
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory MvPolynomial
noncomputable section
namespace NearbyCycles
namespace ChartSequenceCone
variable {O : Type} [CommRing O] {A : Type} [CommRing A] [Algebra O A] {k : ℕ} (s : Fin k → A)

def inc (t : O) : A →+* NaiveChartFamily A s t := (Ideal.Quotient.mk _).comp C
def gen (t : O) (j : Fin k) : NaiveChartFamily A s t := Ideal.Quotient.mk _ (X j)

theorem gen_rel (t : O) (j : Fin k) : inc s t (s j) * gen s t j = inc s t (algebraMap O A t) := by
  have h : C (s j) * X j - C (algebraMap O A t) ∈ Ideal.span (Set.range fun j =>
    MvPolynomial.C (s j) * MvPolynomial.X j - MvPolynomial.C (algebraMap O A t)) := Ideal.subset_span ⟨j, rfl⟩
  have := (Ideal.Quotient.eq_zero_iff_mem).2 h
  rw [map_sub, map_mul, sub_eq_zero] at this
  exact this

variable {s}
def lift {T : Type} [CommRing T] (b : A →+* T) (w : Fin k → T) (t : O) (h : ∀ j, b (s j) * w j = b (algebraMap O A t)) :
    NaiveChartFamily A s t →+* T :=
  Ideal.Quotient.lift _ (eval₂Hom b w) (fun x hx => by
    refine Submodule.span_induction (p := fun x _ => eval₂Hom b w x = 0) ?_ (by simp) ?_ ?_ hx
    · rintro _ ⟨a, rfl⟩
      simp [h a]
    · intro x y _ _ hx hy
      rw [map_add, hx, hy, add_zero]
    · intro c x _ hx
      rw [smul_eq_mul, map_mul, hx, mul_zero])

theorem lift_inc {T : Type} [CommRing T] (b : A →+* T) (w : Fin k → T) (t : O) (h) : (lift (s := s) b w t h).comp (inc s t) = b := by
  ext x
  simp [lift, inc]

theorem lift_gen {T : Type} [CommRing T] (b : A →+* T) (w : Fin k → T) (t : O) (h) (j : Fin k) :
    lift (s := s) b w t h (gen s t j) = w j := by
  simp [lift, gen]

theorem hom_ext {T : Type} [CommRing T] {t : O} {f g : NaiveChartFamily A s t →+* T} (h₁ : f.comp (inc s t) = g.comp (inc s t))
    (h₂ : ∀ j, f (gen s t j) = g (gen s t j)) : f = g :=
  Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun a => RingHom.congr_fun h₁ a) h₂)

theorem inc_eq (t : O) : inc s t = algebraMap A (NaiveChartFamily A s t) := rfl

variable (s) {t u : ℕ → O} (ht : ∀ m, t m = u m * t (m + 1))
include ht
def tr (m : ℕ) : NaiveChartFamily A s (t m) →+* NaiveChartFamily A s (t (m + 1)) :=
  lift (inc s (t (m + 1))) (fun j => inc s (t (m + 1)) (algebraMap O A (u m)) * gen s (t (m + 1)) j) (t m) (fun j => by
    rw [ht m, map_mul, map_mul, ← gen_rel]
    ring)

theorem tr_inc (m : ℕ) : (tr s ht m).comp (inc s (t m)) = inc s (t (m + 1)) := lift_inc _ _ _ _

theorem tr_gen (m : ℕ) (j : Fin k) :
    tr s ht m (gen s (t m) j) = inc s (t (m + 1)) (algebraMap O A (u m)) * gen s (t (m + 1)) j :=
  lift_gen _ _ _ _ j

def seq : ℕ ⥤ CommRingCat := Functor.ofSequence (X := fun m => CommRingCat.of (NaiveChartFamily A s (t m)))
  fun m => CommRingCat.ofHom (tr s ht m)

theorem seq_succ (m : ℕ) : (seq s ht).map (homOfLE (Nat.le_add_right m 1)) = CommRingCat.ofHom (tr s ht m) :=
  Functor.ofSequence_map_homOfLE_succ _ m

def toSeq : (Functor.const ℕ).obj (CommRingCat.of A) ⟶ seq s ht :=
  NatTrans.ofSequence (fun m => CommRingCat.ofHom (inc s (t m))) fun m => by
    rw [seq_succ]
    refine (Category.id_comp _).trans ?_
    exact (congrArg CommRingCat.ofHom (tr_inc s ht m)).symm.trans (CommRingCat.ofHom_comp _ _)

abbrev ChartLimitRing : Type := ↑(colimit (seq s ht))
def ci (m : ℕ) : NaiveChartFamily A s (t m) →+* ChartLimitRing s ht := (colimit.ι (seq s ht) m).hom
def sig : A →+* ChartLimitRing s ht := (ci s ht 0).comp (inc s (t 0))

theorem ci_tr (m : ℕ) : (ci s ht (m + 1)).comp (tr s ht m) = ci s ht m := by
  have := colimit.w (seq s ht) (homOfLE (Nat.le_succ m))
  rw [show homOfLE (Nat.le_succ m) = homOfLE (Nat.le_add_right m 1) from rfl, seq_succ] at this
  exact congrArg CommRingCat.Hom.hom this

theorem ci_inc (m : ℕ) : (ci s ht m).comp (inc s (t m)) = sig s ht := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← ih, ← tr_inc s ht m, ← RingHom.comp_assoc, ci_tr]

def wi (m : ℕ) (j : Fin k) : ChartLimitRing s ht := ci s ht m (gen s (t m) j)

theorem sig_mul_wi (m : ℕ) (j : Fin k) : sig s ht (s j) * wi s ht m j = sig s ht (algebraMap O A (t m)) := by
  have := congrArg (ci s ht m) (gen_rel s (t m) j)
  rw [map_mul] at this
  rw [wi, ← ci_inc s ht m]
  exact this

def tw : ℕᵒᵖ ⥤ Over (Sp A) :=
  Over.lift ((seq s ht).op ⋙ Scheme.Spec)
    { app := fun d => Scheme.Spec.map (((toSeq s ht).app d.unop).op)
      naturality := fun i j a => by
        have e : (toSeq s ht).app j.unop ≫ (seq s ht).map a.unop = (toSeq s ht).app i.unop :=
          ((toSeq s ht).naturality a.unop).symm.trans (Category.id_comp _)
        change Scheme.Spec.map ((seq s ht).map a.unop).op ≫ Scheme.Spec.map ((toSeq s ht).app j.unop).op =
          Scheme.Spec.map ((toSeq s ht).app i.unop).op ≫ 𝟙 _
        rw [Category.comp_id, ← Functor.map_comp, ← op_comp, e] }

def cn : Cone (tw s ht) where
  pt := Over.mk (specMapOfRingHom₂ (sig s ht))
  π :=
    { app := fun d => Over.homMk (Spec.map (colimit.ι (seq s ht) d.unop)) (by
        change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (inc s (t d.unop))) = specMapOfRingHom₂ (sig s ht)
        have e : CommRingCat.ofHom (inc s (t d.unop)) ≫ colimit.ι (seq s ht) d.unop = CommRingCat.ofHom (sig s ht) := by
          rw [← ci_inc s ht d.unop]
          rfl
        exact (Spec.map_comp _ _).symm.trans (congrArg Spec.map e))
      naturality := fun i j a => by
        refine Over.OverMorphism.ext ?_
        refine (Category.id_comp _).trans ?_
        change Spec.map _ = Spec.map _ ≫ Spec.map ((seq s ht).map a.unop)
        exact (congrArg Spec.map (colimit.w (seq s ht) a.unop)).symm.trans (Spec.map_comp _ _) }

def chartConeIsLimit : IsLimit (cn s ht) := by
  have h := isLimitOfPreserves Scheme.Spec (colimit.isColimit (seq s ht)).op
  refine isLimitOfReflects (Over.forget (Sp A)) ?_
  exact h

theorem qcqs_tower_obj (i : ℕᵒᵖ) : IsQuasiCompactSeparated ((tw s ht).obj i).left := by
  change IsQuasiCompactSeparated (Spec _)
  exact ⟨inferInstance, inferInstance⟩

theorem tw_aff {i j : ℕᵒᵖ} (a : i ⟶ j) : IsAffineHom ((tw s ht).map a).left := by
  change IsAffineHom (Spec.map _)
  infer_instance

theorem tw_hom (m : ℕ) : ((tw s ht).obj (op m)).hom = specMapOfRingHom₂ (algebraMap A (NaiveChartFamily A s (t m))) := rfl

theorem cn_pi_app_left (m : ℕ) : ((cn s ht).π.app (op m)).left = specMapOfRingHom₂ (ci s ht m) := rfl

theorem tw_map_succ (m : ℕ) : ((tw s ht).map (homOfLE (Nat.le_add_right m 1)).op).left = specMapOfRingHom₂ (tr s ht m) := by
  change Spec.map ((seq s ht).map (homOfLE (Nat.le_add_right m 1))) = _
  rw [seq_succ]
  rfl

end ChartSequenceCone
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ChartToLocalisationMap
open ChartSequenceCone

section val
variable {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O] (ν : TraitValuation O)
include ν

omit [IsDomain O] in
theorem v_one : ν.v 1 = 0 := by
  have := ν.mul 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at this
  linarith

theorem v_pow {a : O} (ha : a ≠ 0) (n : ℕ) : ν.v (a ^ n) = n * ν.v a := by
  induction n with
  | zero => simp [v_one]
  | succ n ih =>
    rw [pow_succ, ν.mul _ _ (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

omit [IsDomain O] in
theorem v_pos {a : O} (ha : a ≠ 0) (hm : a ∈ maximalIdeal O) : 0 < ν.v a := by
  by_contra h
  have h1 : a ∣ 1 := (ν.dvd a 1 ha one_ne_zero).2 (by rw [v_one]; exact not_lt.1 h)
  exact (mem_maximalIdeal a).1 hm (isUnit_of_dvd_one h1)

theorem dvd_pow {a t : O} (ha : a ≠ 0) (hm : a ∈ maximalIdeal O) (ht : t ≠ 0) : ∃ n : ℕ, t ∣ a ^ n := by
  obtain ⟨n, hn⟩ := Archimedean.arch (ν.v t) (v_pos ν ha hm)
  refine ⟨n, (ν.dvd t _ ht (pow_ne_zero _ ha)).2 ?_⟩
  rw [v_pow ν ha]
  simpa [nsmul_eq_mul] using hn

theorem exists_pow_dvd_of_mem_maximalIdeal {t : ℕ → O} (ht : ∀ m, t m ≠ 0)
    (hval : ∀ a : O, a ≠ 0 → 0 < ν.v a → ∃ m, ν.v (t m) < ν.v a) (e : ℕ) {a : O} (ha : a ≠ 0)
    (hm : a ∈ maximalIdeal O) : ∃ m, t m ^ (e + 1) ∣ a := by
  have hv := v_pos ν ha hm
  have he : (0 : ℝ) < e + 1 := by positivity
  obtain ⟨r, hr0, hr⟩ := exists_rat_btwn (show (0 : ℝ) < ν.v a / (e + 1) by positivity)
  obtain ⟨c, hc, hcv⟩ := ν.sur r (by exact_mod_cast hr0.le)
  obtain ⟨m, hm'⟩ := hval c hc (by rw [hcv]; exact hr0)
  refine ⟨m, (ν.dvd _ _ (pow_ne_zero _ (ht m)) ha).2 ?_⟩
  rw [v_pow ν (ht m)]
  rw [hcv] at hm'
  have h2 : ((e : ℝ) + 1) * r < ν.v a := by
    rw [lt_div_iff₀ he] at hr
    linarith
  push_cast
  nlinarith

theorem mem_of_t {R : Type} [CommRing R] (f : O →+* R) (p : Ideal R) [hp : p.IsPrime] {t : O} (ht : t ≠ 0)
    (htp : f t ∈ p) {a : O} (hm : a ∈ maximalIdeal O) : f a ∈ p := by
  by_cases ha : a = 0
  · rw [ha, map_zero]
    exact p.zero_mem
  obtain ⟨n, c, hc⟩ := dvd_pow ν ha hm ht
  have h1 : f a ^ n ∈ p := by
    rw [← map_pow, hc, map_mul]
    exact p.mul_mem_right _ htp
  exact hp.mem_of_pow_mem n h1

theorem mem_of_sig {R A : Type} [CommRing R] [CommRing A] [Algebra O A] {k : ℕ} (s : Fin k → A) (f : A →+* R)
    (w : Fin k → R) {t : O} (ht : t ≠ 0) (hw : ∀ j, f (s j) * w j = f (algebraMap O A t)) (p : Ideal R) [hp : p.IsPrime]
    (hs : f (∏ j, s j) ∈ p) {a : O} (hm : a ∈ maximalIdeal O) : f (algebraMap O A a) ∈ p := by
  rw [map_prod] at hs
  obtain ⟨j, -, hj⟩ := hp.prod_mem_iff.1 hs
  exact mem_of_t ν (f.comp (algebraMap O A)) p ht (by rw [RingHom.comp_apply, ← hw j]; exact p.mul_mem_right _ hj) hm

theorem le_sig {R A : Type} [CommRing R] [CommRing A] [Algebra O A] {k : ℕ} (s : Fin k → A) (f : A →+* R)
    {t : ℕ → O} (ht : ∀ m, t m ≠ 0) (hval : ∀ a : O, a ≠ 0 → 0 < ν.v a → ∃ m, ν.v (t m) < ν.v a)
    (w : ℕ → Fin k → R) (hw : ∀ m j, f (s j) * w m j = f (algebraMap O A (t m))) :
    (maximalIdeal O).map (f.comp (algebraMap O A)) ≤
      Ideal.span {f (∏ j, s j)} * (maximalIdeal O).map (f.comp (algebraMap O A)) := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  rw [Ideal.mem_comap]
  by_cases h0 : a = 0
  · rw [h0, map_zero]
    exact Ideal.zero_mem _
  obtain ⟨m, c, hc⟩ := exists_pow_dvd_of_mem_maximalIdeal ν ht hval k h0 ha
  have hu : t m * c ∈ maximalIdeal O := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro h
    have h1 : IsUnit (t m) := isUnit_of_mul_isUnit_left h
    have h2 : IsUnit a := by
      rw [hc, pow_succ, mul_assoc]
      exact (h1.pow k).mul h
    exact (mem_maximalIdeal a).1 ha h2
  have e : f.comp (algebraMap O A) a = f (∏ j, s j) * ((∏ j, w m j) * f.comp (algebraMap O A) (t m * c)) := by
    rw [hc, pow_succ, mul_assoc, map_mul, map_pow, map_prod, ← mul_assoc, ← Finset.prod_mul_distrib]
    simp only [RingHom.comp_apply, hw, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [e]
  exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
    (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hu))
end val

section loc
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {k : ℕ} (s : Fin k → A)

abbrev Lc : Type := Localization.Away (∏ j, s j)

theorem s_unit (j : Fin k) : IsUnit (algebraMap A (Lc s) (s j)) :=
  isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem s (Finset.mem_univ j)))
    (IsLocalization.Away.algebraMap_isUnit _)

theorem uniq {T : Type} [CommRing T] {t : O} {f g : NaiveChartFamily A s t →+* T} (h₁ : f.comp (inc s t) = g.comp (inc s t))
    (hu : ∀ j, IsUnit (f (inc s t (s j)))) : f = g := by
  refine hom_ext h₁ fun j => (hu j).mul_left_cancel ?_
  have e1 := congrArg f (gen_rel s t j)
  have e2 := congrArg g (gen_rel s t j)
  rw [map_mul] at e1 e2
  rw [e1, show f (inc s t (s j)) = g (inc s t (s j)) from RingHom.congr_fun h₁ _, e2]
  exact RingHom.congr_fun h₁ _

def chartToLocalization (t : O) : NaiveChartFamily A s t →+* Lc s :=
  lift (algebraMap A (Lc s)) (fun j => ((s_unit s j).unit⁻¹ : (Lc s)ˣ) * algebraMap A _ (algebraMap O A t)) t
    (fun j => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])

theorem lamc_comp_inc (t : O) : (chartToLocalization s t).comp (inc s t) = algebraMap A (Lc s) := lift_inc _ _ _ _

theorem eq_lamc_of_comp_algebraMap {t : O} (f : NaiveChartFamily A s t →+* Lc s) (hf : f.comp (algebraMap A _) = algebraMap A _) : f = chartToLocalization s t :=
  uniq s (by rw [inc_eq, hf, ← inc_eq, lamc_comp_inc]) (fun j => by
    rw [← RingHom.comp_apply, inc_eq, hf]
    exact s_unit s j)
end loc
end ChartToLocalisationMap
end NearbyCycles
end
end
section
open IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ValuationParameterSequence
variable {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O] (ν : TraitValuation O)
theorem tseq : ∃ t u : ℕ → O, (∀ m, t m ≠ 0) ∧ (∀ m, t m = u m * t (m + 1)) ∧ (∀ m, t m ∈ maximalIdeal O) ∧
    ∀ a : O, a ≠ 0 → 0 < ν.v a → ∃ m, ν.v (t m) < ν.v a := by
  have hs : ∀ m : ℕ, ∃ a, a ≠ 0 ∧ ν.v a = ((1 / ((m : ℚ) + 1) : ℚ) : ℝ) := fun m => ν.sur _ (by positivity)
  choose t ht0 htv using hs
  have hd : ∀ m, t (m + 1) ∣ t m := fun m => by
    rw [ν.dvd _ _ (ht0 _) (ht0 _), htv, htv]
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  choose u hu using hd
  refine ⟨t, u, ht0, fun m => by rw [hu m, mul_comm], fun m => ?_, fun a _ ha => ?_⟩
  · rw [mem_maximalIdeal, mem_nonunits_iff]
    intro h
    have h1 := (ν.dvd _ 1 (ht0 m) one_ne_zero).1 (h.dvd)
    rw [ChartToLocalisationMap.v_one ν, htv] at h1
    have : (0 : ℝ) < ((1 / ((m : ℚ) + 1) : ℚ) : ℝ) := by positivity
    linarith
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt ha
    refine ⟨m, ?_⟩
    rw [htv]
    push_cast
    exact hm
end ValuationParameterSequence
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
variable (Λ : Type) [Field Λ] (l : ℕ)
theorem arrowToNearbyCyclesLocalVanishing_of_stalkColimit (hJ : ChartPushforwardStalkColimit Λ l) (hL : SpecialFibreTriangleLift Λ l) (hS : HomConstructibleStalkwiseColimit Λ) (hν : TraitHasRealValuation l) : ArrowToNearbyCyclesLocalVanishing l Λ := by
  intro O K _ _ _ _ _ hl hL' hpv hnf X _ f _ Φ σ t₀ ht₀ hσ x E a hE ha
  haveI : IsDomain O := Trait.dom (K := K)
  obtain ⟨ν⟩ := hν O K hl hL'
  obtain ⟨t, u, ht0, htu, htm, hval⟩ := ValuationParameterSequence.tseq ν
  letI : Algebra O Γ(X, ⊤) := (f.appTop.hom.comp (Scheme.ΓSpecIso (.of O)).inv.hom).toAlgebra
  have hA : ∀ c, algebraMap O Γ(X, ⊤) c = globalConstant f c := fun _ => rfl
  have hu := GenericFibreUnitRange.isUnit_genericFibre_of_dvd_globalConstant Φ σ t₀ ht₀ hσ
  let C := ChartTowerLocalisationMap.tw σ htu Φ.g hu
  haveI : IsClosedImmersion (specMapOfRingHom₂ (residue O)) := IsClosedImmersion.spec_of_surjective _ residue_surjective
  haveI : IsClosedImmersion Φ.i := MorphismProperty.of_isPullback (P := @IsClosedImmersion) Φ.sqS.flip inferInstance
  have hT : IsClosed (Set.range Φ.i) := Φ.i.isClosedEmbedding.isClosed_range
  obtain ⟨J, P, R, hSub, hRes, hge, -⟩ := exists_res_tri hT x.B₁
  obtain ⟨b, hb⟩ := x.hφ.bdd (bounded_single₂ _)
  have hJb : J.IsGE b := (hge b hb).1
  have hV : ∀ m, ∃ (V : D Λ X) (φ : DerivedArrowOver (C.p m) 0 ((derivedEtalePullback Λ (C.p m)).obj J) V), V.IsGE b ∧ φ.IsPush := fun m => by
    have := EtaleCohomologyTheory.derivedEtalePullback_isGE (C.p m) J b
    exact DerivedArrowOver.exists_push (C.p m) _ b
  choose V φ hVb hφ using hV
  obtain ⟨V₀, φ₀, hV₀b, hφ₀⟩ : ∃ (V₀ : D Λ X) (φ₀ : DerivedArrowOver C.k 0 ((derivedEtalePullback Λ C.k).obj J) V₀), V₀.IsGE b ∧ φ₀.IsPush := by
    have := EtaleCohomologyTheory.derivedEtalePullback_isGE C.k J b
    exact DerivedArrowOver.exists_push C.k _ b
  haveI : IsQuasiCompactSeparated X := ⟨inferInstance, inferInstance⟩
  haveI hQY : ∀ m, IsQuasiCompactSeparated (C.Y m) := fun m =>
    show IsQuasiCompactSeparated (Sp (NaiveChartFamily Γ(X, ⊤) (fun _ : Fin 1 => σ) (t m))) from ⟨inferInstance, inferInstance⟩
  have hVan : VanOn J (f ⁻¹' {closedPoint O}) := fun z hz => hSub.1 z (GenericFibreUnitRange.pre_sub Φ hz)
  have hci : ∀ w : GPt X, IsCohomologyColimitAt Λ V V₀ (ChartTowerTransitionMaps.ρ C V φ hφ) (ChartTowerTransitionMaps.β C V φ V₀ φ₀ hφ₀) w.x :=
    hJ O K hl hL' ν f σ t u htu ht0 hval C.Y C.p (BasicOpenUnitChart.τm σ) (fun m => BasicOpenUnitChart.isUniversalDivisionChart_naiveChart f σ hA m) C.tr C.htr C.lam C.chartCompProj
      J ⟨b, hJb⟩ hVan V φ V₀ φ₀ _ _ hφ hφ₀ (ChartTowerTransitionMaps.ρ_spec C V φ hφ) (ChartTowerTransitionMaps.β_spec C V φ V₀ φ₀ hφ₀)
  let Sy : AbelianDirectSystem.DerivedDirectSystem Λ X := ⟨V, V₀, ChartTowerTransitionMaps.ρ C V φ hφ, ChartTowerTransitionMaps.β C V φ V₀ φ₀ hφ₀, ChartTowerTransitionMaps.βρ C V φ hφ V₀ φ₀ hφ₀,
    ChartTowerTransitionMaps.ρρ C V φ hφ⟩
  let Sp' := AbelianDirectSystem.pull Sy Φ.i
  obtain ⟨hQS, hNS⟩ := SpecialFibreNoetherian.spN f Φ
  have hciS : ∀ y : GPt Φ.S, IsCohomologyColimitAt Λ Sp'.W Sp'.W₀ Sp'.ρ Sp'.β y.x := fun y =>
    (AbelianDirectSystem.isCohomologyColimitAt_iff Sp' y.x).2 fun k => PullbackCompositionComparison.ci_pull_pull Sy Φ.i y.x k ((AbelianDirectSystem.isCohomologyColimitAt_iff Sy (y.map Φ.i).x).1 (hci (y.map Φ.i)) k)
  obtain ⟨ξ₀, hξ₀⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree Φ.i V₀).bij (𝟙 Φ.S) Φ.i (by simp) 0 0 (by simp) x.B₀).2
    (x.χ.comp (ChartTowerComparisonArrow.ι₀ C R.a x.φ x.hφ V₀ φ₀) Φ.i 0)
  have hξ₀' : ξ₀.comp (DerivedArrowOver.cartesianArrow Φ.i V₀) Φ.i 0 = x.χ.comp (ChartTowerComparisonArrow.ι₀ C R.a x.φ x.hφ V₀ φ₀) Φ.i 0 := hξ₀
  obtain ⟨a₀, ha₀⟩ := hL O K hl hL' hpv hnf f Φ σ t₀ ht₀ hσ x R hSub hRes V₀ φ₀ hφ₀ C.g₀ C.hg₀ (ChartTowerComparisonArrow.e₀ C R.a x.φ)
    (ChartTowerComparisonArrow.e₀_spec C R.a x.φ) (ChartTowerComparisonArrow.ι₀ C R.a x.φ x.hφ V₀ φ₀) (ChartTowerComparisonArrow.ι₀_spec C R.a x.φ x.hφ V₀ φ₀) ξ₀ hξ₀ a ha
  obtain ⟨m, am, ham⟩ := hS Sp'.W Sp'.W₀ Sp'.ρ Sp'.β b (fun m => by have := hVb m; exact EtaleCohomologyTheory.derivedEtalePullback_isGE Φ.i (V m) b)
    (by have := hV₀b; exact EtaleCohomologyTheory.derivedEtalePullback_isGE Φ.i V₀ b) Sp'.hβ Sp'.hρ hciS E hE 0 a₀
  refine ⟨t m, ht0 m, htm m, ?_⟩
  intro U Us uu τ gU hg iU us hs hτ y κ₁ κ h₁ h₂
  have hτ' : τ * uu.appTop σ = uu.appTop (algebraMap O Γ(X, ⊤) (t m)) := by
    rw [hA]; simp only [globalConstant, Scheme.Hom.comp_appTop] at hτ; exact hτ
  obtain ⟨q, hq, hgq⟩ := ChartGenericMapLift.lift σ htu Φ.g hu uu gU hg m τ hτ'
  have hξm : (ξ₀.comp (Sp'.β m) (𝟙 Φ.S) 0).comp (DerivedArrowOver.cartesianArrow Φ.i (V m)) Φ.i 0 =
      x.χ.comp (ChartTowerComparisonArrow.ι C R.a x.φ x.hφ V φ m) Φ.i 0 := by
    rw [NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ ξ₀ (Sp'.β m) (DerivedArrowOver.cartesianArrow Φ.i (V m)) (𝟙 Φ.S) Φ.i Φ.i (by simp) (by simp) (by simp)]
    show ξ₀.comp ((auxTermNine Λ _ Φ.i).comp (DerivedArrowOver.cartesianArrow Φ.i (V m)) Φ.i 0) Φ.i 0 = _
    rw [AbelianDirectSystem.apb_comp_cart₂, ← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ ξ₀ (DerivedArrowOver.cartesianArrow Φ.i V₀) _ Φ.i Φ.i Φ.i (by simp) (by simp) (by simp), hξ₀',
      NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ x.χ _ _ Φ.i (𝟙 X) Φ.i (by simp) (by simp) (by simp), ChartTowerComparisonArrow.ι₀β]
  have e2 : a = (ξ₀.comp (Sp'.β m) (𝟙 Φ.S) 0).comp am (𝟙 Φ.S) 0 := by
    rw [NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ ξ₀ (Sp'.β m) am (𝟙 Φ.S) (𝟙 Φ.S) (𝟙 Φ.S) (by simp) (by simp) (by simp)]
    exact ((congrArg (fun z => ξ₀.comp z (𝟙 Φ.S) 0) ham).trans ha₀).symm
  have hv : κ.comp (ξ₀.comp (Sp'.β m) (𝟙 Φ.S) 0) us 0 = 0 :=
    ChartTowerVanishing.van C x R.a V φ hSub.1 m _ hξm uu gU hg iU us hs q hq hgq y κ₁ κ ⟨h₁, h₂⟩
  rw [e2, ← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ κ _ am us (𝟙 Φ.S) us (by simp) (by simp) (by simp),
    hv, DerivedArrowOver.zero_comp]
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
theorem homConstructibleStalkwiseColimit_of_isGlobal (Λ : Type) [Field Λ] (hS : StalkwiseColimitIsGlobal Λ) : HomConstructibleStalkwiseColimit Λ := by
  intro X _ _ W W₀ ρ β a hW h0 hβ hρ hx E hE n z
  let S : AbelianDirectSystem.DerivedDirectSystem Λ X := ⟨W, W₀, ρ, β, hβ, hρ⟩
  have G := (NatIndexedDirectSystem.natSystem S a hW h0).main (EtaleDuality.gen Λ) (EtaleDuality.noe Λ) (EtaleDuality.cd Λ) (GeneratorStalkColimit.natSystem_gen_of_stalks hS S a hW h0 hx) E hE
  obtain ⟨m, y, h⟩ := (G n).1 z
  exact ⟨m.unop, y, h⟩
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
variable (Λ : Type) [Field Λ] (l : ℕ)
def CartesianOffSpecialFibre : Prop := ForallTraits l fun O K _ _ _ _ => PreValuationRing O → ¬ IsField O →
  ∀ ⦃X : SmallScheme₂⦄ [IsAffine X] (f : X ⟶ Sp O) [LocallyOfFiniteType f] (Φ : Fib O K f) (σ : Γ(X, ⊤)) (t₀ : O), t₀ ≠ 0 →
  σ ∣ globalConstant f t₀ → ∀ (x : NearbyCyclesData Φ.g Φ.i (done Λ Φ.G)) ⦃J P : D Λ X⦄ (R : Tri J x.B₁ P), IsSub (Set.range Φ.i) R.a →
  IsRes (Set.range Φ.i) R.b → ∀ (V₀ : D Λ X) (φ₀ : DerivedArrowOver (X.basicOpen σ).ι 0 ((derivedEtalePullback Λ (X.basicOpen σ).ι).obj J) V₀), φ₀.IsPush →
  ∀ (g₀ : Φ.G ⟶ X.basicOpen σ) (hg₀ : g₀ ≫ (X.basicOpen σ).ι = Φ.g)
    (e₀ : DerivedArrowOver g₀ 0 (done Λ Φ.G) ((derivedEtalePullback Λ (X.basicOpen σ).ι).obj J)),
  e₀.comp (DerivedArrowOver.cartesianArrow (X.basicOpen σ).ι J) Φ.g 0 hg₀ = x.φ.comp R.a Φ.g 0 →
  ∀ (ι₀ : DerivedArrowOver (𝟙 X) 0 x.B₁ V₀), x.φ.comp ι₀ Φ.g 0 = e₀.comp φ₀ Φ.g 0 hg₀ →
  ∀ y : GPt X, y.pt ∉ Set.range Φ.i → ((DerivedArrowOver.cartesianArrow y.x x.B₁).comp ι₀ y.x 0).IsCartesianOfDegree
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
namespace PushforwardIntoBasicOpen
variable {Λ : Type} [Field Λ]
theorem push_into' {G W X : SmallScheme₂} (g₀ : G ⟶ W) (kX : W ⟶ X) {g : G ⟶ X} (h : g₀ ≫ kX = g) {K : D Λ G} {B : D Λ X}
    (φ : DerivedArrowOver g 0 K B) (hφ : φ.IsPush) (hK : Bdd K) : ∃ (Q : D Λ W) (ψ : DerivedArrowOver kX 0 Q B), ψ.IsPush ∧ Bdd Q := by
  subst h
  exact BasicOpenConeLocality.push_into g₀ kX φ hφ hK
end PushforwardIntoBasicOpen
variable (Λ : Type) [Field Λ] (l : ℕ)
theorem lvLift_of (hS : CartesianOffSpecialFibre Λ l) : SpecialFibreTriangleLift Λ l := by
  intro O K _ _ _ _ _ hl hLift hVR hNF X _ f _ Φ σ t₀ ht₀ hσ x J P R hsub hres V₀ φ₀ hφ₀ g₀ hg₀ e₀ he₀ ι₀ hι₀ ξ₀ hξ₀
    E a ha
  obtain ⟨C, RC, hRC⟩ := Tri.exists_cone ι₀
  have hsupp := hS O K hl hLift hVR hNF f Φ σ t₀ ht₀ hσ x R hsub hres V₀ φ₀ hφ₀ g₀ hg₀ e₀ he₀ ι₀ hι₀
  have hCv : VanOn C (Set.range Φ.i)ᶜ := fun y hy => (res_tri_a RC y.x).1 (by rw [hRC]; exact hsupp y hy)
  have hB₁ : Bdd x.B₁ := x.hφ.bdd (bounded_single₂ _)
  have hJ : Bdd J := by
    obtain ⟨c, hc⟩ := hB₁
    exact ⟨c, IsSub.isGE hsub c⟩
  have hJW : Bdd ((derivedEtalePullback Λ (X.basicOpen σ).ι).obj J) := (DerivedArrowOver.cart_isCartesianOfDegree _ J).bdd hJ
  have hV₀ : Bdd V₀ := hφ₀.bdd hJW
  have hCb : Bdd C := RC.bdd₃ hV₀ hB₁
  obtain ⟨QB, ψB, hψB, hQB⟩ := PushforwardIntoBasicOpen.push_into' g₀ (X.basicOpen σ).ι hg₀ x.φ x.hφ (bounded_single₂ _)
  have hloc : (DerivedArrowOver.cartesianArrow (X.basicOpen σ).ι C).IsPush := BasicOpenConeLocality.cone_local _ RC φ₀ hφ₀ hJW ψB hψB hQB
  have hci : IsClosedImmersion Φ.i :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion) Φ.sqS.flip
      (IsClosedImmersion.spec_of_surjective _ residue_surjective)
  have hθ := BasicOpenConeLocality.res_local Φ.i (X.basicOpen σ).ι (Φ.i ⁻¹ᵁ X.basicOpen σ).ι (Φ.i ∣_ X.basicOpen σ)
    (isPullback_morphismRestrict Φ.i (X.basicOpen σ)).flip hCv hCb hloc
  have e : Φ.i ⁻¹ᵁ X.basicOpen σ = Φ.S.basicOpen (fn Φ.i σ) := Scheme.preimage_basicOpen Φ.i σ
  rw [e] at hθ
  exact LiftOfLocalLift.lift_of_local Φ.i _ RC x.χ x.hχ ξ₀ (by rw [hξ₀, hRC]) _ hθ a ha
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
namespace GenericFibreMembership
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {X : SmallScheme₂} {f : X ⟶ Sp O} (Φ : Fib O K f)
theorem mem_g (x : X) (hx : x ∉ Set.range Φ.i) : x ∈ Set.range Φ.g := by
  have : IsDomain O := Trait.dom (K := K)
  have : IsFractionRing O K := Trait.fr
  rcases (inferInstance : Trait O K).two (f x).asIdeal (f x).isPrime with h | h
  · have e : f x = specMapOfRingHom₂ (algebraMap O K) (closedPoint K) := by
      refine PrimeSpectrum.ext (h.trans ?_)
      show ⊥ = Ideal.comap (algebraMap O K) (maximalIdeal K)
      rw [maximalIdeal_eq_bot, Ideal.comap_bot_of_injective _ (IsFractionRing.injective O K)]
    obtain ⟨z, hz1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := specMapOfRingHom₂ (algebraMap O K)) x (closedPoint K) e
    refine ⟨Φ.sqG.isoPullback.inv z, ?_⟩
    rw [← hz1, ← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst]
  · refine absurd ?_ hx
    have e : f x = specMapOfRingHom₂ (residue O) (closedPoint (ResidueField O)) := by
      have : IsLocalHom (CommRingCat.Hom.hom (CommRingCat.ofHom (residue O))) := (inferInstance : IsLocalHom (residue O))
      rw [Spec_closedPoint]
      exact PrimeSpectrum.ext h
    obtain ⟨z, hz1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := specMapOfRingHom₂ (residue O)) x
      (closedPoint (ResidueField O)) e
    refine ⟨Φ.sqS.isoPullback.inv z, ?_⟩
    rw [← hz1, ← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst]
end GenericFibreMembership
theorem lvSupp (Λ : Type) [Field Λ] (l : ℕ) : CartesianOffSpecialFibre Λ l := by
  intro O K _ _ _ _ _ _ _ _ _ X _ f _ Φ σ t₀ _ _ x J P R hS _ V₀ φ₀ hφ₀ g₀ hg₀ e₀ he₀ ι₀ hι₀ y hy
  have := (inferInstance : Trait O K).op
  have : IsOpenImmersion Φ.g := MorphismProperty.of_isPullback (P := @IsOpenImmersion) Φ.sqG.flip inferInstance
  have rg : Set.range y.x ⊆ Set.range Φ.g := by
    rintro _ ⟨p, rfl⟩
    rw [Subsingleton.elim p (closedPoint y.Ω)]
    exact GenericFibreMembership.mem_g Φ _ hy
  let z := IsOpenImmersion.lift Φ.g y.x rg
  have hz : z ≫ Φ.g = y.x := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨a, ha⟩ := x.hφ.bdd (bounded_single₂ _)
  have := hS.isGE a
  have bJ : Bdd J := ⟨a, this⟩
  have cu : (DerivedArrowOver.u z : DerivedArrowOver z 0 (done Λ _) (done Λ _)).IsCartesianOfDegree := DerivedArrowOver.cst_isCartesianOfDegree _
  have cA : ((DerivedArrowOver.u z).comp x.φ y.x 0 hz).IsCartesianOfDegree := cu.comp (x.hφ.isCartesianOfDegree_open (bounded_single₂ _)) _ _
  obtain ⟨c, hc⟩ := (DerivedArrowOver.cart_isCartesianOfDegree y.x x.B₁).ex (𝟙 _) 0 ((DerivedArrowOver.u z).comp x.φ y.x 0 hz) (Category.id_comp _)
  have cc : c.IsCartesianOfDegree := cA.isCartesianOfDegree_of_ce_comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) hc
  have t1 := congrArg DerivedArrowOver.ce he₀
  have t2 := congrArg DerivedArrowOver.ce hι₀
  simp only [DerivedArrowOver.comp_ce] at t1 t2 hc
  have c1 : ((DerivedArrowOver.u z).comp e₀ (z ≫ g₀) 0).IsCartesianOfDegree := by
    refine DerivedArrowOver.IsCartesianOfDegree.isCartesianOfDegree_of_ce_comp (y := c.comp ((DerivedArrowOver.cartesianArrow y.x x.B₁).comp R.a y.x 0) y.x 0) (cc.comp (hS.2 y hy) _ _)
      (DerivedArrowOver.cart_isCartesianOfDegree (X.basicOpen σ).ι J) ?_
    simp only [DerivedArrowOver.comp_ce]
    rw [Category.assoc, t1, ← Category.assoc, ← hc, Category.assoc]
  have c2 : (c.comp ((DerivedArrowOver.cartesianArrow y.x x.B₁).comp ι₀ y.x 0) y.x 0).IsCartesianOfDegree := by
    refine c1.of_ce_comp_eq (hφ₀.isCartesianOfDegree_open ((DerivedArrowOver.cart_isCartesianOfDegree _ J).bdd bJ)) ?_
    simp only [DerivedArrowOver.comp_ce]
    rw [Category.assoc, ← t2, ← Category.assoc, ← hc, Category.assoc]
  exact cc.of_comp_left' _ c2
end NearbyCycles
end
end
section
noncomputable section
namespace NearbyCycles
theorem lvLift (Λ : Type) [Field Λ] (l : ℕ) : SpecialFibreTriangleLift Λ l := lvLift_of Λ l (lvSupp Λ l)
end NearbyCycles
end
end
