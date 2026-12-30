import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.IsogenyTwist
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Length.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.ProductMaps

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam MeasureTheory MulOpposite Function Equiv
open scoped NNReal

variable {K : Lin} [Tensor K] [ValuedField K] {M M' : Type*} [AddCommGroup M] [Module (Bop K)ᵐᵒᵖ M] [AddCommGroup M'] [Module (Bop K)ᵐᵒᵖ M']

variable (K M M') in
structure SiteEquiv (g : Perm Site) extends M ≃+ M' where
  map_smul' (a : Bop K) (x) : toFun (op a • x) = op (g • a) • toFun x

namespace SiteEquiv
variable {g : Perm Site}

instance : EquivLike (SiteEquiv K M M' g) M M' where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' := by rintro ⟨e, _⟩ ⟨f, _⟩ h -; congr; exact DFunLike.coe_injective h

instance : AddEquivClass (SiteEquiv K M M' g) M M' := ⟨fun e => e.map_add'⟩

variable (e : SiteEquiv K M M' g)

@[simp] theorem map_smul (a : (Bop K)ᵐᵒᵖ) (x) : e (a • x) = op (g • a.unop) • e x := e.map_smul' ..

protected theorem injective : Injective e := EquivLike.injective e
protected theorem surjective : Surjective e := EquivLike.surjective e

def symm : SiteEquiv K M' M g⁻¹ := ⟨e.toAddEquiv.symm, fun a x => e.injective <| by
  rw [map_smul]; exact (e.right_inv _).trans (congrArg₂ _ (by simp) (e.right_inv x).symm)⟩

@[simp] theorem apply_symm (x) : e (e.symm x) = x := e.right_inv x
@[simp] theorem symm_apply (x) : e.symm (e x) = x := e.left_inv x

def pi (ι : Type*) : SiteEquiv K (ι → M) (ι → M') g := ⟨.piCongrRight fun _ => e.toAddEquiv, fun _ _ => funext fun _ => e.map_smul' ..⟩

@[simp] theorem pi_apply {ι : Type*} (x i) : e.pi ι x i = e (x i) := rfl

def subspace (A : Submodule (Bop K)ᵐᵒᵖ M) : Submodule (Bop K)ᵐᵒᵖ M' :=
  ⟨A.toAddSubmonoid.comap e.symm, fun a x m => show e.symm _ ∈ A from e.symm.map_smul a x ▸ A.smul_mem _ m⟩

def sub : Submodule (Bop K)ᵐᵒᵖ M ≃o Submodule (Bop K)ᵐᵒᵖ M' := Equiv.toOrderIso ⟨e.subspace, e.symm.subspace,
  fun A => SetLike.ext fun x => (congrArg (· ∈ A) (e.symm_apply x)).to_iff, fun A => SetLike.ext fun x => (congrArg (· ∈ A) (e.apply_symm x)).to_iff⟩
  (fun _ _ h _ m => h m) fun _ _ h _ m => h m

def conj : Module.End (Bop K)ᵐᵒᵖ M ≃+* Module.End (Bop K)ᵐᵒᵖ M' where
  toFun Φ := ⟨⟨fun x => e (Φ (e.symm x)), by simp⟩, by simp⟩
  invFun Φ := ⟨⟨fun x => e.symm (Φ (e x)), by simp⟩, by simp⟩
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  map_mul' _ _ := by ext; simp
  map_add' _ _ := by ext; simp

variable [Datum]

def lattice (A : Submodule (UnitBallSubring₆ K) M) : Submodule (UnitBallSubring₆ K) M' := ⟨A.toAddSubmonoid.comap e.symm, fun a x m =>
  show e.symm (a.1 • x) ∈ A from e.symm.map_smul a.1 x ▸ A.smul_mem ⟨op (g⁻¹ • a.1.unop), (Bop.norm_perm ..).trans_le a.2⟩ m⟩

def lat : Submodule (UnitBallSubring₆ K) M ≃o Submodule (UnitBallSubring₆ K) M' := Equiv.toOrderIso ⟨e.lattice, e.symm.lattice,
  fun A => SetLike.ext fun x => (congrArg (· ∈ A) (e.symm_apply x)).to_iff, fun A => SetLike.ext fun x => (congrArg (· ∈ A) (e.apply_symm x)).to_iff⟩
  (fun _ _ h _ m => h m) fun _ _ h _ m => h m

end SiteEquiv

variable [Datum] {σ : Scale} [AdicField σ K] {P Γ H P' Γ' H' P'' Γ'' H'' : Type}
  [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]
  [Leaf P'] [TopologicalSpace H'] [MeasureSpace H'] [Group Γ'] [MulAction Γ' P'] [MulAction Γ' H']
  [Leaf P''] [TopologicalSpace H''] [MeasureSpace H''] [Group Γ''] [MulAction Γ'' P''] [MulAction Γ'' H'']

variable (K) in
@[simps] def UnitBallSubring₆.perm (g : Perm Site) : UnitBallSubring₆ K →+* UnitBallSubring₆ K where
  toFun a := ⟨op (g • a.1.unop), (Bop.norm_perm ..).trans_le a.2⟩
  map_one' := Subtype.ext (congrArg op (smul_one g))
  map_zero' := Subtype.ext (congrArg op (smul_zero g))
  map_mul' _ _ := Subtype.ext (congrArg op (smul_mul' g ..))
  map_add' _ _ := Subtype.ext (congrArg op (smul_add g ..))

instance (g) : RingHomSurjective (UnitBallSubring₆.perm K g) := ⟨fun a => ⟨UnitBallSubring₆.perm K g⁻¹ a, Subtype.ext (congrArg op (smul_inv_smul g _))⟩⟩

namespace Map
variable (f : Map P' Γ' H' P Γ H)

@[simps] protected def id : Map P Γ H P Γ H := ⟨.id _, id, id, isFn_id, continuous_id, measurable_id, fun _ _ => rfl, fun _ _ => rfl⟩

@[simps] protected def comp (k : Map P'' Γ'' H'' P' Γ' H') : Map P'' Γ'' H'' P Γ H :=
  ⟨f.hom.comp k.hom, fun z => f.leaf (k.leaf z), fun x => f.base (k.base x), f.isFn.comp k.isFn, f.continuous.comp k.continuous,
    f.measurable.comp k.measurable, by simp [leaf_smul], by simp [base_smul]⟩

variable (P Γ H) in
@[simps] def power {A A' : Type} [Fintype A] [Fintype A'] (u : A → A') : Map (A' → P) (A' → Γ) (A' → H) (A → P) (A → Γ) (A → H) :=
  ⟨⟨⟨fun γ a => γ (u a), rfl⟩, fun _ _ => rfl⟩, fun z a => z (u a), fun x a => x (u a), isFn_pi fun _ => isFn_apply _,
    continuous_pi fun _ => continuous_apply _, measurable_pi_iff.2 fun _ => measurable_pi_apply _, fun _ _ => rfl, fun _ _ => rfl⟩

def cocycle : Cocycle σ P Γ →* Cocycle σ P' Γ' := ⟨⟨fun j => j.comap f.hom f.leaf f.isFn f.leaf_smul, rfl⟩, fun _ _ => rfl⟩

def weight : (σ → H → P → ℝ≥0) →* σ → H' → P' → ℝ≥0 := ⟨⟨fun ρ i x z => ρ i (f.base x) (f.leaf z), rfl⟩, fun _ _ => rfl⟩

@[simps] def character [TatePeriod] (u : Character P Γ) : Character P' Γ' :=
  ⟨fun z => u (f.leaf z), u.hom.comp f.hom, u.isFn.comp f.isFn, by simp [leaf_smul, u.smul]⟩

structure IsIso : Prop where
  hom : Surjective f.hom
  leaf : Bijective f.leaf
  base : Bijective f.base
  isFn {Q : Type} [Leaf Q] {ψ : Q → P'} : (IsFn ⊥ fun z => f.leaf (ψ z)) → IsFn ⊥ ψ
  measurable {X : Type} [MeasurableSpace X] {ψ : X → H'} : (Measurable fun x => f.base (ψ x)) → Measurable ψ
  mem_region {z R} : f.leaf z ∈ region P R ↔ z ∈ region P' R

end Map

structure IsCopy (f : Map P' Γ' H' P Γ H) (g : Perm Site) (L : Label K P Γ H) (L' : Label K P' Γ' H') : Prop where
  iso : f.IsIso
  allSites : L'.allSites = g '' L.allSites
  window : L'.window = f.base ⁻¹' L.window
  cut {Z} : MeasurableSet Z → L'.cut (f.base ⁻¹' Z) = g • L.cut Z
  move (γ z) : L'.move γ z = g • L.move (f.hom γ) (f.leaf z)
  jets : ∃ e, L'.chart.Renames (L.chart.move g) e ∧ ∀ 𝕜 θ, IsFn 𝕜 θ → ∀ i z u, L'.jet i z (fun y => θ (f.leaf y)) u = L.jet i (f.leaf z) θ (e i u)

variable [TatePeriod]

structure Twist.Setup.Matches {τ : Twist K} {L : Label K P Γ H} {L' : Label K P' Γ' H'} {I I' : Type} (f : Map P' Γ' H' P Γ H) (g : Perm Site)
    (u : I ≃ I') (X : τ.Setup L I) (X' : τ.Setup L' I') : Prop where
  y (a k) : X'.y (u a) k = f.character (X.y a k)
  copy (a) : ∀ s ∈ τ.sites, g (X.copy a s) = X'.copy (u a) s

@[reducible] def labelOf {A B : Type} (X : A → Label K Hs SteinbergRankThree.Γ G) (Y : B → Label K Clˣ Period Odometer) :
    ∀ c : A ⊕ B, Label K (LeafOf c) (GroupOf c) (BaseOf c)
  | .inl a => X a
  | .inr b => Y b

end SteinbergRankThree.Bundles
