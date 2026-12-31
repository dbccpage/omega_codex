import Gln.GaussianModel.Ramanujan.Pairing.SizeBound
import Gln.GaussianModel.Ramanujan.Pairing.EulerCharacteristic

noncomputable section
namespace RamanujanBound.Axes
open CategoryTheory Limits Function Pairing Variety CochainComplex

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {k : Type} [Field k] {X : Variety k} [Algebra X.A B]

variable (𝔸 X) in
structure Setting extends 𝔸.Base X where
  Z : Set X.Point
  N : ℕ
  flat : 𝔸.FlatAlong Z

namespace Setting

variable (s : 𝔸.Setting X) {J : Ideal X.A} {𝔅 : Type} [BooleanAlgebra 𝔅] (e : s.ColourSections J 𝔅) {V : X.Mod} {E F H : 𝔸.Large R} {P K : GradedComplex 𝒜 R}

structure Presents (P : GradedComplex 𝒜 R) (E : 𝔸.Large R) : Prop where
  acyclic (n) : 𝔸.acyclic R s.Z s.N (P.X n)
  iso : Nonempty ((𝔸.Q R).obj P ≅ E)

structure Admits (J : Ideal X.A) (V : X.Mod) : Prop where
  finite : Module.Finite X.A V
  tame : Pairing.Tame V s.Z s.N
  kills : ∀ a ∈ J, ∀ v : V, a • v = 0

theorem exists_presents (E : 𝔸.Large R) : ∃ P, s.Presents P E := ((s.enough s.flat s.N).exists_iso E).imp fun _ h => ⟨h.1, h.2⟩

def res (E : 𝔸.Large R) : GradedComplex 𝒜 R := (s.exists_presents E).choose

theorem presents (E : 𝔸.Large R) : s.Presents (s.res E) E := (s.exists_presents E).choose_spec

def tensor (V : X.Mod) (E : 𝔸.Large R) : 𝔸.Large R := (𝔸.Q R).obj ((s.timesComplex R V).obj (s.res E))

def cls (V : X.Mod) (E : 𝔸.Large R) : 𝔅 → ℝ := e.chi ((s.timesComplex R V).obj (s.res E))

variable {s} [IsNoetherianRing X.A]

theorem Presents.of_iso (p : s.Presents P E) (i : E ≅ F) : s.Presents P F := ⟨p.acyclic, p.iso.map (· ≪≫ i)⟩

namespace Admits

variable (v : s.Admits J V)
include v

theorem exists_esize_le : ∃ C : ℕ, ∀ (R : Type) [Ring R] [BigLength R] (E : 𝔸.Large R), esize (s.tensor V E) ≤ C * esize E :=
  have := v.finite
  (s.toBase.exists_esize_le v.tame).imp fun _ h R _ _ E => esize_iso (s.presents E).iso.some ▸ h R _ (s.presents E).acyclic

theorem fin (h : isFin _ E) : isFin _ (s.tensor V E) := (v.exists_esize_le.choose_spec R E).trans_lt (ENNReal.mul_lt_top (by simp) h)

theorem isIso (a : ∀ n, 𝔸.acyclic R s.Z s.N (P.X n)) (b : ∀ n, 𝔸.acyclic R s.Z s.N (K.X n)) (f : P ⟶ K) (i : IsIso ((𝔸.Q R).map f)) :
    IsIso ((𝔸.Q R).map ((s.timesComplex R V).map f)) := by
  have := v.finite
  have h := (s.toBase.exists_esize_le v.tame).choose_spec R _ (summable_acyclic.cone f a b)
  rw [esize_eq_zero.2 ((𝔸.isTri_cone f).isIso_left.1 i), mul_zero, nonpos_iff_eq_zero, esize_eq_zero] at h
  exact (𝔸.isTri_cone _).isIso_left.2 (h.of_iso ((𝔸.Q R).mapIso (mappingCone.mapHomologicalComplexIso f _).symm))

theorem compute (p : s.Presents P E) : Nonempty ((𝔸.Q R).obj ((s.timesComplex R V).obj P) ≅ s.tensor V E) ∧
    (isFin _ (s.tensor V E) → s.cls e V E = e.chi ((s.timesComplex R V).obj P)) := by
  obtain ⟨K, f, g, a, i, w⟩ := (s.enough s.flat s.N).exists_roof (p.iso.some ≪≫ (s.presents E).iso.some.symm).hom
  have hf := v.isIso a (s.presents E).acyclic f (w ▸ inferInstance)
  have hg := v.isIso a p.acyclic g i
  let f' := asIso ((𝔸.Q R).map ((s.timesComplex R V).map f))
  let g' := asIso ((𝔸.Q R).map ((s.timesComplex R V).map g))
  have fin {P : GradedComplex 𝒜 R} (h) : 𝔸.FinOn J ((s.timesComplex R V).obj P) := ⟨fun _ => s.kills_times v.kills _, h⟩
  refine ⟨⟨g'.symm ≪≫ f'⟩, fun h => ?_⟩
  have h' := isFin.of_iso h f'.symm
  exact (e.chi_of_isIso (fin h') (fin h) _ hf).symm.trans (e.chi_of_isIso (fin h') (fin (h'.of_iso g')) _ hg)

include e in
theorem finOn (p : s.Presents P E) (h : isFin _ (s.tensor V E)) : 𝔸.FinOn J ((s.timesComplex R V).obj P) :=
  ⟨fun _ => s.kills_times v.kills _, h.of_iso (v.compute e p).1.some.symm⟩

theorem cls_ext (x : IsExt E F H) (a : isFin _ (s.tensor V E)) (c : isFin _ (s.tensor V H)) :
    isFin _ (s.tensor V F) ∧ s.cls e V F = s.cls e V E + s.cls e V H := by
  obtain ⟨K, L, f, hK, hL, ⟨i, j, l⟩⟩ := (s.enough s.flat s.N).exists_cone x
  have p : s.Presents K E := ⟨hK, ⟨i⟩⟩
  have q : s.Presents L F := ⟨hL, ⟨j⟩⟩
  have o : s.Presents _ H := ⟨summable_acyclic.cone f hK hL, ⟨l⟩⟩
  have m := mappingCone.mapHomologicalComplexIso f (s.times R V)
  have b := ((isTri_cone (𝔸 := 𝔸) ((s.timesComplex R V).map f)).isExt.of_iso (v.compute e p).1.some (v.compute e q).1.some
    ((𝔸.Q R).mapIso m.symm ≪≫ (v.compute e o).1.some)).fin₂ a c
  refine ⟨b, ?_⟩
  rw [(v.compute e p).2 a, (v.compute e q).2 b, (v.compute e o).2 c, e.chi_iso m]
  exact e.chi_cone (v.finOn e p a) (v.finOn e q b) _

theorem cls_additive : TriAdditive fun E : 𝔸.Mod R => s.cls e V E.obj := fun A _ C x =>
  (v.cls_ext e (FinPart.isExt_iff.1 x) (v.fin A.property) (v.fin C.property)).2

theorem cls_sup (h : isFin _ (s.tensor V E)) {c d : 𝔅} (x : Disjoint c d) : s.cls e V E (c ⊔ d) = s.cls e V E c + s.cls e V E d :=
  e.chi_sup (v.finOn e (s.presents E) h) x

theorem exists_cls_le : ∃ C : ℕ, ∀ (R : Type) [Ring R] [BigLength R] (E : 𝔸.Mod R) (c), |s.cls e V E.obj c| ≤ C * ‖E‖ :=
  v.exists_esize_le.imp fun C h R _ _ E c => (e.abs_chi_le (v.finOn e (s.presents _) (v.fin E.property)) c).trans <|
    (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) E.property.ne) (h R E.obj)).trans (by simp [FinPart.norm_def])

end Admits
end Setting
end RamanujanBound.Axes
