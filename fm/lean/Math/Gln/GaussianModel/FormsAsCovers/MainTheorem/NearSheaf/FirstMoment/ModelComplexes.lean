import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FirstMoment.FarNearTestAnnihilation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.AmpleDegree
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.AmpleMass

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Near

open CategoryTheory FormsAsCovers.Tests FormsAsCovers.Tests.Mods FormsAsCovers.Summit.Transport Fibres RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Filter
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Period.Local (euler image)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h Z : Deg H} {E : Y.Cx H}

theorem exists_lying (k : IsAmple (Y.all.rich H) h) (pos : 0 ≤ Z.1) (zero : E.obj.times (Y.all.cen Z 1) Z = 0) :
    ∃ M : (theory (polarOf k) Y).Ob, hilbertOf H euler M = E.obj.chi ∧ (theory _ Y).mass M = size h E ∧ (theory _ Y).LiesOn Z M := by
  let f := (Y.again.isProper (H := polarOf k) (H' := H) h.2).axes
  let 𝔸 := k.axesOf (fun i => f.ring ((Y.all.axes _).x i)) (fun i => f.mem _ _ ((Y.all.axes _).mem i)) f.central
  have := IsAmple.same (𝔸' := 𝔸) k f.noZero
  let φ : Axes.Hom (Y.all.axes (polarOf k)) 𝔸 := ⟨f.deg, f.ring, f.mem, rfl, fun _ => rfl⟩
  let M := (image φ).obj ((switch 𝔸).obj E)
  let g : Deg (polarOf k) := ⟨Z, (deg_polarOf k).ge Z.2⟩
  have rows (a j) : M.obj.hl a j = E.obj.hl (f.deg a) j := (φ.cohomologyLength_push₂ Y.Cᵐᵒᵖ _ _ _).trans (Same.homologyLength_large_obj ..)
  have sends : Period.Local.Sends φ ((Y.all.cox _).form g) ⟨Z, Y.all.of _ 1, Filtration.of_mem .., fun y => (Subring.mem_center_iff.1 (Y.all.cen _ 1).2 y).symm⟩ :=
    ⟨rfl, (congrArg f.ring (ite_eq_left pos)).trans (((Y.again.map (H := polarOf k) (H' := H) h.2).alg_of (g := g) (Y.all.one pos)).trans (congrArg (Y.all.of _) (map_one _)))⟩
  refine ⟨Cox.ob M, funext fun a => (congrFun (chi_eq_euler _ Y M) ⟨a, (deg_polarOf k).ge a.2⟩).symm.trans (finsum_congr fun j => congrArg (_ * ENNReal.toReal ·) (rows _ j)),
    Cox.mass_isoClass.trans ?_, 1, (Cox.killed_ob_iff _).2 ⟨g, pos, by rw [Nat.cast_one, one_smul]; exact le_sup_left, sends.kills (Hecke.kills_switch (kills_id.2 zero))⟩⟩
  rw [← size_polar, size_eq_sum, size_eq_sum]
  exact Finset.sum_congr rfl fun n _ => by simp only [row]; congr 2; exact funext (rows _)

theorem IsFaint.le {n} [Grand.HasField n] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Grand.Fld n))] [NeZero n] {pr : P → Graph.Pair n} {V U H₀ ζ l A δ τ}
    (faint : IsFaint d pr V U H₀ ζ l A δ τ) (c : IsConvex H₀) : ∀ᶠ H in polars P, ∀ {X : Summit.Model P d} {Y : X.Over} {h g Z : Deg H} {E : Y.Cx H}, IsAmple (Y.all.rich H) h →
      IsConvex (A • h.1 - H₀) → ∀ x ∈ Set.Ioc (0 : ℝ) 1, (convex P).Dominates (x • h.1) (fastPencil pr) → (convex P).Dominates (x • h.1) U →
      ∀ z > (0 : ℝ), (∀ υ ∈ l, (convex P).Dominates (z • h.1) (υ ⊔ 0)) → ∀ K ≥ (1 : ℝ), (convex P).Dominates (K • h.1) g → 0 ≤ Z.1 → Below Z.1 (V ⊔ 0) →
        E.obj.times (Y.all.cen Z 1) Z = 0 → |τ H (lifted (hilbertTest H d ζ U) (E.obj.chi <| · + g))| ≤ |δ| * (x * x * z ^ l.length * ((2 * K) ^ Cox.const d 0 * size h E)) := by
  filter_upwards [polars_theory faint, polars_mem (Space.mem_div (Y := convex P) c)] with H true m X Y h g Z E k nef x px dx dy z pz dz K one dg pos below zero
  obtain ⟨M, chi, mass, lies⟩ := exists_lying k pos zero
  have dom {x : ℝ} {u} (l : (convex P).Dominates (x • h.1) u) : (theory (polarOf k) Y).Dom x u :=
    have a : u ∈ Deg (polarOf k) := ⟨x, l⟩; have b := Submodule.smul_mem _ x ((deg_polarOf k).ge h.2)
    ⟨nef_theory l.1 (add_mem b a), nef_theory l.2 (sub_mem b a)⟩
  have div := (div_theory (polarOf k) Y).trans (deg_polarOf k)
  have := true Y _ (deg_polarOf k) (nef_theory nef ((deg_polarOf k).ge (sub_mem (A • h).2 m))) x px (dom dx) x px.1 (dom dy) (fun _ => z) (fun υ i => ⟨pz, dom (dz υ i)⟩)
    div (χ := euler) (Cox.isTest_chi _ _ _) (fun _ => hasParts ..) ((Sheaves.thick_liesOn V).twist g ((lies.of_isBelow below).mono fun p q => max_le le_rfl ((lt_max_iff.1 q).resolve_right (lt_irrefl _)).le))
  rw [List.map_const', List.prod_replicate] at this
  have p := px.1; have q := (theory (polarOf k) Y).mass_nonneg ((theory _ Y).twist g M)
  rw [← chi, ← mass]
  refine le_of_eq_of_le (congrArg (|τ H <| lifted _ ·|) (funext fun u => congrArg euler ((theory _ Y).twist_add (div.ge u.2) (div.ge g.2) M))) (this.trans ?_)
  exact mul_le_mul (le_abs_self δ) (mul_le_mul_of_nonneg_left ((theory _ Y).mass_twist one (dom dg).1 (dom dg).2 (.refl _)) (by positivity)) (by positivity) (abs_nonneg δ)

end FormsAsCovers.Summit.Near
