import Gln.GaussianModel.Foundations.Statement.FieldOfIntegers
import Gln.GaussianModel.QuaternionForms.GlobalCurve.GaloisCovers.InfiniteProducts
import Gln.GaussianModel.Cohomology.GenericBundles.CorankLimits.OppositeHardField
import Gln.GaussianModel.Varieties.Defs

noncomputable section

namespace GaussianVarieties
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Laurent GaussianCohomology

class Setting where
  L : Lin
  [world : World L]
  [sheaves : Sheaves L]
  [places : Places L]
  [large : Integers.Large L]
  Θ : Integers.Theta L
  scalars : Qbar →+* Op (constants L).lin
  smul_scalars (g : Equiv.Perm Site) (x) : g • scalars x = scalars x
  Kbar : SubField L
  isClosure : IsClosure Θ.field Kbar
  G : Type
  [group : Group G]
  [topology : TopologicalSpace G]
  [topologicalGroup : IsTopologicalGroup G]
  [compact : CompactSpace G]
  [t2 : T2Space G]
  galExt : GalExt Θ.field Kbar G
  flow : ℝ → PartialFieldEmb Kbar L
  flow_theta (s t) : flow s (Θ.A t) = Θ.A (t + s)
  flow_spec {ι : Type} [Finite ι] {X : L.Sub ι} : Kbar X → flow 0 X = X ∧ (Continuous fun s => flow s X) ∧
    ∀ s, Kbar (flow s X) ∧ (Neutral X → flow s X = X) ∧ (∀ t, flow (s + t) X = flow t (flow s X)) ∧ ∀ g, flow s (galExt g X) = galExt g (flow s X)

namespace Setting
attribute [instance_reducible, instance] world sheaves places group topology
attribute [instance] large topologicalGroup compact t2

variable [Setting]

theorem constants_le : constants L ≤ Kbar := Θ.constants_le.trans galExt.le

theorem products {N : SubField L} (h : constants L ≤ N) : Products N.lin :=
  (hasProducts_iff.2 ⟨hasPackings h, (QuaternionForms.Global.exchanges_constants L).mono h (Set.subset_univ _)⟩).lin

instance : Products (constants L).lin := products le_rfl
instance : Products Kbar.lin := products constants_le

abbrev R := Mirror (Op (constants L).lin)

abbrev F := Mirror (Op Kbar.lin)

def mirror {A B : Type} [OpField A] [OpField B] (φ : A →ₒ B) : Mirror A →ₒ Mirror B :=
  ⟨φ.toRingHom.op, fun g _ => congrArg MulOpposite.op (φ.map_smul' g _), fun _ => φ.norm_map' _⟩

def onOps {N : SubField L} [Products N.lin] (σ : PartialFieldEmb N L) (h : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, N X → Kbar (σ X)) : Mirror (Op N.lin) →ₒ F :=
  mirror (.ofFEmb (Kbar.toLin.comp σ h).toSitedFieldEmbedding)

instance : Algebra Qbar R := (scalars.toOpposite fun a b => (Commute.all a b).map scalars).toAlgebra' (S := R) fun _ _ =>
  congrArg MulOpposite.op (Laurent.Apart.of_fixed (smul_scalars · _)).commute.symm

instance : Algebra Qbar F := algebraAlong Qbar (onOps ((SitedFieldEmbedding.id L).toPartialFieldEmb _) constants_le)

def const : R →ₒ[Qbar] F := ⟨onOps ((SitedFieldEmbedding.id L).toPartialFieldEmb _) constants_le, fun _ => rfl⟩

abbrev Z := Multiplicative ℝ × G

def modulus : Z →* ℝ := Real.expMonoidHom.comp (.fst _ _)

def act (z : Z) : PartialFieldEmb Kbar L := (flow z.1.toAdd).comp (galExt z.2⁻¹) fun _ _ _ => galExt.mem _

theorem act_mem (z : Z) ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄ (h : Kbar X) : Kbar (act z X) := ((flow_spec (galExt.mem _ h)).2.2 _).1

theorem act_neutral (z : Z) {ι : Type} [Finite ι] {X : L.Sub ι} (h : Neutral X) : act z X = X :=
  (congrArg _ ((galExt.fixed_iff.1 (Θ.constants_le h)).2 _)).trans (((flow_spec (constants_le h)).2.2 _).2.1 h)

def graphIn {N : SubField L} [Products N.lin] (x : Mirror (Op N.lin)) : L.Sub (Unit ⊕ Unit) := N.incl (Mirror.of.symm x).graph

theorem graphIn_injective {N : SubField L} [Products N.lin] : Function.Injective (graphIn (N := N)) :=
  fun _ _ h => Mirror.of.symm.injective (Op.graph_inj.1 (N.incl.eq_iff.1 h))

@[simp] theorem graphIn_mem {N : SubField L} [Products N.lin] (x : Mirror (Op N.lin)) : N (graphIn x) := N.incl_mem _

@[simp] theorem graphIn_onOps {N : SubField L} [Products N.lin] (σ : PartialFieldEmb N L) (h x) : graphIn (onOps σ h x) = σ (graphIn x) :=
  (congrArg (Kbar.incl ·) (graph_ofFEmb ..)).trans (Kbar.incl_toLin (h (N.incl_mem _)))

theorem onOps_const (z x) : onOps (act z) (act_mem z) (const x) = const x :=
  have e : graphIn (const x) = graphIn x := graphIn_onOps ..
  graphIn_injective (by rw [graphIn_onOps, e, act_neutral _ (graphIn_mem x)])

def actOp (z : Z) : F →ₒ[Qbar] F := ⟨onOps (act z) (act_mem z), fun _ => onOps_const z _⟩

def Fixes (z : Z) (v : L.Place) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, Kbar X → Places.val v (act z X) = Places.val v X

end GaussianVarieties.Setting
