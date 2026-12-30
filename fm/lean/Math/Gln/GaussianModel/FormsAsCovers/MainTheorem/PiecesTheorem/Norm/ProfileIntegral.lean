import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.LinearDensity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.Models
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Main.Choices
open Grand (fdeg)
open Grand.Limit FormsAsCovers.Graph FormsAsCovers.Close Filter Topology Fibres Products.Lat
open Products.Generic (Site)
open Products.Rough (shift)
open Real (exp)

variable {G : Given} (C : Choices G) [C.HasGrids] (a : Fin 2 → signs)

@[reducible] def factorParameters : Option (Fin 2) → FactorListData C.Top G.n
  | some i => (C.oneFactorWithLines (a i)).plan (C.side i ∘ C.down) C.bandData
  | none => (C.wings a).plan C.down C.bandData

theorem isSolved (k : Option (Fin 2)) : (C.factorParameters a k).IsSolved C.N G.φ C.Fr C.S (C.pr <| C.place (k.getD 0) ·) C.recurrence := by
  obtain _ | i := k
  · exact ⟨C.frob, C.classes.solves, le_rfl, _, _, C.bandData.suits_pull (C.lifting_down.factors (C.wings a).factors)⟩
  · exact ⟨C.frob, C.classes.solves, one_le_two, _, _, C.bandData.suits_pull (((C.lifting_side i).andThen C.lifting_down).factors (C.oneFactorWithLines (a i)).factors)⟩

def density (k : Option (Fin 2)) (j : ℕ) (H : (Summit.convex C.Top).Convex) : (Deg H → ℝ) →ₗ[ℝ] flow (C.tower.towerLevels.C j).labels → ℝ :=
  (FilterPositions.towerLevels C (k.getD 0)).density C.N C.dim G.φ C.recurrence (C.factorParameters a k) j H

theorem isRule (k : Option (Fin 2)) (j) : IsRule (n := G.n) C.N C.dim G.φ ((FilterPositions.towerLevels C (k.getD 0)).X j).base (C.factorParameters a k).forms (C.factorParameters a k).lines
    (C.recurrence.solutions ((C.tower.towerLevels.C j).q ∘ C.Fr)) (C.density a k j) := (C.isSolved a k).isRule C.dim (FilterPositions.towerLevels C (k.getD 0)) j

variable {C} {Q : Fin 2 → C.T.P → ℝ} {H : (Summit.convex C.Top).Convex}

namespace Frame
variable (F : C.Frame Q H) {W : Stage F.frame} (S : Site W)

def area (n : F.ι) : ℝ := legUnit * ⌈exp (F.L n / 9)⌉₊ * F.N n * (S.L.f * (legUnit * F.N' n) * fdeg G.n) / W.unit n

def solution (k : Option (Fin 2)) (j : ℕ) (n : F.ι) (E : (W.Y n).Cx H) : flow (C.tower.towerLevels.C j).labels → ℝ :=
  (F.area S n * F.N n ^ (C.factorParameters a k).lines.length) • C.density a k j H (shift (F.frame.deg S.g n) E.obj.chi)

theorem holds (k j n E) : C.recurrence.Holds ((C.tower.towerLevels.C j).q ∘ C.Fr) (F.solution a S k j n E) :=
  (C.recurrence.solutions _).smul_mem _ ((C.isRule a k j).mem ..)

omit [C.HasGrids] in
theorem label_shift (τ : F.ι → Transport.Test H) (n E) : S.label (fun n => τ n ∘ₗ shift (F.frame.one.deg n)) n E = (S.add (Dir.one.by 1)).label τ n E := by
  refine congrArg (τ n · / _) (funext fun g => ?_)
  have e (c : Point) : F.frame.deg (c + Dir.one.by 1) n = F.frame.one.deg n + F.frame.deg c n := by
    rw [Products.Lat.Frame.deg_add, Products.Lat.Frame.deg_by, NNRat.cast_one, one_smul]; exact add_comm ..
  exact congrArg₂ (E.obj.chi · - E.obj.chi ·) ((add_assoc ..).trans (congrArg (g + ·) ((e _).symm.trans (congrArg (F.frame.deg · n) (add_right_comm S.g (S.L.up 1) (Dir.one.by 1))))))
    ((add_assoc ..).trans (congrArg (g + ·) (e S.g).symm))

end Frame

variable {a} {A : C.FilterPositions} {𝓛 : Set (ℕ → PolarisedTester C.Top)}

variable (A) in
def FilterPositions.IsOn (j : ℕ) (ψ : A.profiles.Ψ) : Prop := ∃ χ : _ → ℝ, Continuous χ ∧ HasCompactSupport χ ∧ ψ.1 = χ ∘ (C.tower.towerLevels.C j).q

theorem eventually_label (k : Option (Fin 2)) (Φ : Flight C.dim C.N G.φ C.recurrence (FilterPositions.towerLevels C (k.getD 0)) (C.factorParameters a k) (|A.y₁| + 1) 𝓛) :
    ∀ᶠ H in polars C.Top, ∀ ⦃j ψ⦄, A.IsOn j ψ → ∀ {Q} (F : C.Frame Q H) {W : Stage F.frame} (S : Site W) {n E}, Transport.IsThick E →
      S.label (F.scaled (C.factorParameters a k).lines.length (Φ.test ψ.1)) n E = ∫ z, ψ.1 z * F.solution a S k j n E ((C.tower.towerLevels.C j).q z) :=
  (Φ.eventually_level (C.isSolved a k)).mono fun H h j ψ ⟨χ, c, s, e⟩ Q F W S n E thick => by
    have := h ⟨ψ.2.1, ψ.2.2, ψ.2.3, ψ.2.4⟩ c s e thick (F.frame.deg S.g n) (F.frame.deg (S.L.up 1) n) (S.L.f * (legUnit * F.N' n)) (mul_nonneg S.L.f.cast_nonneg (mul_pos legUnit_pos (F.pos n).2.1).le) (by
      rw [Leg.up, Products.Lat.Frame.deg_by, Nat.cast_one, one_mul, mul_smul]
      exact congrArg ((S.L.f : ℝ) • ·) ((F.fast n).trans (funext fun q => congrArg (legUnit * F.N' n * ·.1.z) ((C.twin (C.down q)).base 0 _)))) (F.L n)
    simp only [Site.label, Frame.scaled, Frame.solution, Pi.smul_apply, smul_eq_mul, mul_left_comm (ψ.1 _), MeasureTheory.integral_const_mul, LinearMap.smul_apply,
      Products.Lat.Frame.deg_add, this, Frame.area, density]
    ring

theorem FilterPositions.FarTestFamily.eventually_labels (Φ : A.FarTestFamily a 𝓛) : ∀ᶠ H in polars C.Top, ∀ ⦃j ψ⦄, A.IsOn j ψ →
    ∀ {Q} (F : C.Frame Q H) {W : Stage F.frame} (S : Site W) {n E}, Transport.IsThick E → letI mean k := ∫ z, ψ.1 z * F.solution a S k j n E ((C.tower.towerLevels.C j).q z)
      S.label (F.τ₁ Φ ψ) n E = mean (some 1) ∧ S.label (F.t₂ Φ ψ) n E = mean (some 0) ∧ S.label (F.τ₂ Φ ψ) n E = mean none := by
  filter_upwards [eventually_label (a := a) (some 1) Φ.first, eventually_label (a := a) (some 0) Φ.second, eventually_label (a := a) none Φ.both] with H x y z j ψ on Q F W S n E thick
  exact ⟨x on F S thick, y on F S thick, z on F S thick⟩

end FormsAsCovers.Summit.Main.Choices
