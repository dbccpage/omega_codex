import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.ConstantExtension
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Volume.Sequence

noncomputable section
namespace FormsAsCovers.Summit
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Filter Topology
open scoped Pointwise

variable (K F E : Type) [OpField K] [OpField F] [Consts K F] [HasPoints K F] [AddCommGroup E] [Module ℚ E] (d : ℕ)

structure Padding where
  finite : Module.Finite ℚ E
  x : AddChar E F
  smul_x (g : 𝔖) (φ) : g • x φ = x φ
  H : Val E → ℝ
  polytope : IsPolytope H
  absorbs (φ) : ∃ c > 0, ∀ G : Val E, G φ ≤ c * H G
  grid : ℕ → AddSubgroup E
  mem_grid (φ) : ∀ᶠ i in late, φ ∈ grid i
  finite_grid (i) (D : Val E → ℝ) : {φ ∈ grid i | ∀ G : Val E, G φ ≤ D G}.Finite
  base : ℕ → Set F
  finite_base (i) : (base i).Finite
  κ : ℕ → ℕ
  κ_pos (i) : 0 < κ i
  κ_top : Tendsto κ late atTop

variable {F E} in
abbrev Padding.pads (A : Padding F E) : Pads K E := { A with F := F }

structure Chart extends Padding F E where
  axioms : (toPadding.pads K).Axioms
  even : Powers.IsEven (toPadding.pads K)
  numbers : Numbers E d
  vol_eq {D} : IsPolytope D → (toPadding.pads K).vol D = numbers.num (Chow.of D ^ d) / d.factorial

variable {K F E d} {K' F' E' : Type} [OpField K'] [OpField F'] [Consts K' F'] [AddCommGroup E'] [Module ℚ E'] {d' : ℕ}

abbrev Chart.variety (A : Chart K F E d) : Variety K E d := ⟨A.pads K, A.axioms, A.numbers, A.vol_eq⟩

def Chart.of (X : Variety K E d) (even : Powers.IsEven X.toPads) : Chart K X.F E d := { X with even := even }

abbrev Padding.map (A : Padding F E) (i : F →ₒ F') : Padding F' E := { A with
  x := i.toRingHom.toMonoidHom.compAddChar A.x
  smul_x g φ := (map_smul i g _).symm.trans (congrArg i (A.smul_x g φ))
  base n := i '' A.base n
  finite_base n := (A.finite_base n).image _ }

variable [HasPoints K' F']

theorem Padding.pad_map (A : Padding F E) (i : F →ₒ F') (D n) : ((A.map i).pads K').pad D n = i '' (A.pads K).pad D n := by
  simp only [Pads.pad, image_mul, image_image]; rfl

def Padding.change (A : Padding F E) (c : Change K F K' F') : Powers.BaseChange c.j (A.pads K) ((A.map c.hom).pads K') :=
  ⟨c.hom, c.const, fun _ => rfl, rfl, rfl, A.pad_map _, c.excess⟩

theorem Chart.axioms_map (A : Chart K F E d) (c : Change K F K' F') : ((A.toPadding.map c.hom).pads K').Axioms := (A.change c).axioms A.axioms rfl

theorem Chart.vol_map (A : Chart K F E d) (c : Change K F K' F') (D) : ((A.toPadding.map c.hom).pads K').vol D = (A.pads K).vol D :=
  (A.change c).vol_eq A.axioms (A.axioms_map c) D

abbrev Chart.map (A : Chart K F E d) (c : Change K F K' F') : Chart K' F' E d where
  toPadding := A.toPadding.map c.hom
  axioms := A.axioms_map c
  even D p Λ l := A.vol_map c D ▸ (A.even D p Λ l).congr fun n => by
    rw [A.pad_map (K := K)]; exact (c.excess _ ((A.pads K).finite_pad ..) _ (mul_pos (mod_cast A.κ_pos n) l)).symm
  numbers := A.numbers
  vol_eq p := (A.vol_map c _).trans (A.vol_eq p)

structure Chart.Maps (A : Chart K F E d) (B : Chart K' F' E' d') (i : F → F') (f : E →+ E') : Prop where
  x (φ) : i (A.x φ) = B.x (f φ)
  base : Tendsto (i '' A.base ·) late (B.variety.sections 0)

end FormsAsCovers.Summit
