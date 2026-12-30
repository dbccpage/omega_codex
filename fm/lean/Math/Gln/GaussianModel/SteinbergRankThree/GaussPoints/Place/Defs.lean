import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PointTypes.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.Classes
import Gln.GaussianModel.SteinbergRankThree.Frobenius.Defs
import Gln.GaussianModel.SteinbergRankThree.Shimura.Points
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Ultrapower

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K}

variable (W σ) in
structure Place extends Frobenius.Prime W where
  H : Subgroup Z
  𝒟 : W.Local p H
  selects : 𝒟.Selects s
  θ_mem : θ ∈ H
  val_θ : 𝒟.val ⟨θ, θ_mem⟩ = ϖ
  ϖ_eq : ϖ.1 = p
  L : Lin
  [tensor : Tensor L]
  [valued : ValuedField L]
  old : SitedFieldEmbedding K L
  frob : ℤ → SitedFieldEmbedding L L
  frob_add {ι : Type} [Finite ι] (i j) (X : L.Sub ι) : frob (i + j) X = frob i (frob j X)
  frob_scales (j) : IsScalingEmbedding (frob j) (p ^ (-j))
  frob_compat_base {ι : Type} [Finite ι] (j) (X : K.Sub ι) : frob j (old X) = old (σ (θ ^ j) X)
  red_H {ι : Type} [Finite ι] {z} : z ∈ H → ∀ X : K.Sub ι, red (old (σ z X)) = red (old X)
  packings (ι : Type) [Finite ι] [Nonempty ι] : ∃ Φ : K.Sub (ι ⊕ Unit), IsPacking Φ ∧ IsPacking (red (old Φ))

attribute [instance] Place.tensor Place.valued

theorem Place.red_θ (x : Place W σ) {ι : Type} [Finite ι] (X : K.Sub ι) : red (x.old (σ x.θ X)) = red (x.old X) := x.red_H x.θ_mem X

variable (W σ) in
def sound : Filter (Place W σ) := comap (·.p) atTop ⊓ ⨅ (X : K.Sub Unit) (Y : K.Sub Unit) (ε > (0 : ℝ)),
  𝓟 {x | ∀ z, exc X Y ≤ exc (red (x.old (σ z X))) (red (x.old (σ z Y))) + ε}

def Place.pairs (x : Place W σ) : Subgroup (Z × Addrˣ) := W.pairs ⊓ (Subgroup.zpowers x.θ).comap (.fst _ _)

variable (𝓜 : Model W σ) (x : Place W σ)

structure Over {L : Lin} [Tensor L] [Complete L] (j : SitedFieldEmbedding K L) where
  F : Lin
  [tensor : Tensor F]
  [complete : Complete F]
  [rich : IsRich F]
  old : SitedFieldEmbedding 𝓜.Fn F
  const : SitedFieldEmbedding L F
  const_compatibility {ι : Type} [Finite ι] (X : K.Sub ι) : old (𝓜.const X) = const (j X)
  S : Surface F 𝔾 𝓜.P
  toFrames_eq : S.toFrames = ⟨(·.map old) '' 𝓜.S.frames, 𝓜.S.bound, 𝓜.S.nhd⟩
  generic_eq : S.generic = 𝓜.S.generic
  v : S.Var
  const_eq : v.const = const.range
  frames_eq : v.frames = S.frames
  pt_eq : v.pt = 𝓜.v.pt
  field_eq : v.field = ⊤
  [pointed : v.Pointed]

attribute [instance] Over.tensor Over.complete Over.rich Over.pointed

structure Setting extends Over 𝓜 x.old where
  act : Action x.pairs F
  act_original {ι : Type} [Finite ι] (φ) (X : 𝓜.Fn.Sub ι) : act φ (old X) = old (𝓜.act ⟨φ.1, φ.2.1⟩ X)
  act_const {ι : Type} [Finite ι] {φ : x.pairs} {j : ℤ} : φ.1.1 = x.θ ^ j → ∀ X : x.L.Sub ι, act φ (const X) = const (x.frob j X)
  M : Lin
  [tensorM : Tensor M]
  [valuedM : ValuedField M]
  incl : SitedFieldEmbedding x.L M
  scales : IsScalingEmbedding incl 1
  val : CMPoint → Galois.Point F M
  val_const {ι : Type} [Finite ι] (y) (X : x.L.Sub ι) : val y (const X) = incl X
  val_K {T ψ} (y) (g : 𝔾) : 𝓜.S.Fits T ψ → val y (old (T.K (g • 𝓜.v.pt) ψ)) = val y (old (T.K (g • 𝓜.cm y) ψ))

attribute [instance] Setting.tensorM Setting.valuedM

def Place.shift : Gt →* x.pairs where
  toFun g := ⟨(1, g.1), (Weil.moves_one g (Classical.arbitrary Special).point).mem_pairs, one_mem (Subgroup.zpowers x.θ)⟩
  map_one' := rfl
  map_mul' g h := by ext <;> simp

namespace Setting
variable {𝓜 x} (𝓢 : Setting 𝓜 x)

abbrev V : Hodge.Variety 𝓢.F := 𝓢.v.variety

theorem exists_const {ι : Type} [Finite ι] {X : 𝓢.F.Sub ι} (c : 𝓢.V.const X) : ∃ Y, 𝓢.const Y = X := by
  simpa using 𝓢.const_eq.le c

instance (y) : KeepsPackings ((Galois.Point.comp red (𝓢.val y)).toPPoint 𝓢.V.const) := ⟨fun ι _ _ => by
  obtain ⟨Φ, p, q⟩ := exists_packing_red x.L ι
  refine ⟨𝓢.const Φ, p.hom 𝓢.const.toHom, 𝓢.const_eq.ge (by simp), ?_⟩
  change IsPacking (ValuedField.red (𝓢.val y (𝓢.const Φ)))
  rw [𝓢.val_const, ← 𝓢.scales.res_red]; exact q.hom 𝓢.scales.res.toHom⟩

abbrev B : Fibre 𝓢.V.const := { κ := 𝓢.M.Res, c := (Galois.Point.comp red (𝓢.val (Classical.arbitrary Special).point)).toPPoint _ }

@[simp] theorem c_const {ι : Type} [Finite ι] (X : x.L.Sub ι) : 𝓢.B.c (𝓢.const X) = red (𝓢.incl X) := congrArg (fun X => red X) (𝓢.val_const _ X)

def cm (y : CMPoint) : 𝓢.B.Rat where
  x := Galois.Point.comp red (𝓢.val y)
  const c := by obtain ⟨X, rfl⟩ := 𝓢.exists_const c; rw [c_const]; exact congrArg (fun X => red X) (𝓢.val_const _ X)

theorem cm_apply {ι : Type} [Finite ι] (y) (A : 𝓢.F.Sub ι) : (𝓢.cm y).x A = red (𝓢.val y A) := rfl

theorem _root_.SteinbergRankThree.Gauss.Place.frob_zero (x : Place W σ) {ι : Type} [Finite ι] (X : x.L.Sub ι) : x.frob 0 X = X :=
  (x.frob 0).toEmb.isometry.injective (x.frob_add 0 0 X).symm

def ρ : Translations 𝓢.V.const Gt where
  toFun g := 𝓢.act (x.shift g)
  one_apply X := by rw [_root_.map_one]; exact 𝓢.act.one_apply X
  mul_apply g h X := by rw [map_mul]; exact 𝓢.act.mul_apply ..
  continuous X := (𝓢.act.continuous X).comp (Continuous.subtype_mk (by fun_prop) _)
  const g c := by obtain ⟨X, rfl⟩ := 𝓢.exists_const c; exact (𝓢.act_const (j := 0) (zpow_zero _).symm X).trans (by rw [x.frob_zero])

end Setting
end SteinbergRankThree.Gauss
