import Gln.GaussianModel.Ramanujan.Lifting.Weights
import Gln.GaussianModel.Ramanujan.Pairing.TorsionFunctor.FibreCoordinates
import Gln.GaussianModel.Ramanujan.Averaging.DescentVariety.Kronecker

namespace RamanujanBound.Lift
open CategoryTheory Limits Variety Filter GrMod Pairing
open scoped PowerSeries LaurentSeries

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {P : Variety k} [P.Projective] [P.Integral] {Γ Ω : Type} [Group Γ]
  [MeasurableSpace Ω] [MulAction Γ Ω] {𝒞 : Colours Ω} [𝒞.Invariant Γ] {π : P.Covering Γ} {O : π.Operators 𝒞} {B : P.Params}

variable [PerfectField k] [Countable k] [π.Small] [sm : π.Smooth] {F : Fld p}

theorem exists_lifts (Λ : π.Lamination 𝒞 F) (lef : P.WeakLefschetz₃ π.I) (hB : B.Regular) (dom : (Average.family B).Horizontal P.generic) {z : P.Point}
    (hz : z ∈ π.Z) (lci : ∀ y, z ≤ y → ∃ l, y.Equations z.ideal (B.forms ++ l)) :
    ∃ (h : P.G) (c : ℕ) (size : P.G → ℝ) (std : P.Mod → ℝ), P.Polarises h ∧ P.Generated h ∧ IsStandard 𝒞 π std ∧ ∀ φ, IsSmall φ →
      ∃ D : LenCat k⸨X⸩, D.Over F ∧ ∀ a, IsArc a → ∃ (E : P.Sheaf D) (K : E.Colouring π 𝒞), IsLift B a h c size E ∧ P.FlatOn π.Z E.el ∧
        ∀ x ∈ π.Z, ∀ V : P.Mod, V.Over x → ∀ A, K.cls x V A = std V * 𝒞.mass A + φ (meet p π z x V A) := by
  obtain ⟨O, reg, start⟩ := Λ.exists_start lef sm.out
  obtain ⟨C, first, ⟨L⟩⟩ : ∃ C : ℕ → LenCat k, C 0 = F.spaces k ∧ Nonempty (∀ n, O.Start p (C n) (C (n + 1))) := by
    choose next lies L using start
    let C : ℕ → {D : LenCat k // D.Over F} := Nat.rec ⟨_, F.spaces_over k⟩ fun _ D => ⟨_, lies D D.2⟩
    exact ⟨fun n => (C n).1, rfl, ⟨fun n => (L _ (C n).2).some⟩⟩
  obtain ⟨c⟩ : Nonempty (Coords P) := inferInstance
  have hh := c.polarises
  have le : B.ideal ≤ z.ideal := B.ideal_le.2 fun v => (lci z le_rfl).elim fun _ e => e.mem (B.form v) (by simp [Params.forms])
  have perfect := perfect_cutSheaf lci
  have weight := isWeight_rootEuler Λ lef
  have H := source L hB hh
  obtain ⟨box, Z, fin, sections⟩ := exists_sections c O p hz (reg _ hB) perfect
  have add := additive_rootEuler Λ lef
  let l (V : P.Mod) := ∑ n, Z n * (V.twist (n.1 • c.S.deg)).rootEuler p 0
  have hl : Variety.IsAdditive π.Z l := ⟨fun n => by simp [l, (add.twist _).null n], fun f g o i e s => by
    simp only [l, (add.twist _).exact f g o i e s, mul_add, Finset.sum_add_distrib]⟩
  have hs := additive_tor (S := π.Z) (additive_direct hl (P.cutMap B.ideal)) _ fun V o => (P.cutMap B.ideal).finOn_tor o (sm.projDimLE V)
  have ray : OnRay c.S.deg (.range fun n : ℕ => n • c.S.deg) := ⟨0, fun _ => .imp fun _ e => e ▸ (zero_add _).symm⟩
  obtain ⟨w, good, lens⟩ := on_fibre L H
  obtain ⟨r, size, lifts⟩ := exists_assembled L H sm.out dom ray fin (ray.far (good.and lens)) fun g => ∑ n, Z n * w (n.1 • c.S.deg + g) + |z.sheaf.rootEuler p g|
  refine ⟨_, r, size, _, hh, .of_forms c.S.mem c.S.irr_le, (and_iff_right_of_imp fun main => ⟨hs, ?standard⟩).2 fun φ small => ?_⟩
  case standard =>
    obtain ⟨D, -, main⟩ := main 0 fun _ _ _ b => by simpa using (abs_nonneg _).trans (b ⊥)
    obtain ⟨a, ind, zero⟩ := Average.exists_arcs k
    obtain ⟨i, inj⟩ := exists_injective_nat B.τ
    obtain ⟨E, K, -, -, e⟩ := main (a ∘ i) ⟨fun _ => zero _, ind.comp i inj⟩
    exact ⟨_, _, D, E, K, fun x m V o => by simp [e x m V o]⟩
  obtain ⟨S, hΔ, hbox, (values : HasValues c hz S Z φ)⟩ := sections φ small
  obtain ⟨D, lies, ⟨𝓣⟩⟩ := S.exists_lifted C first
  refine ⟨D, lies, fun a arc => (lifts S D 𝓣 hΔ hbox (fun g good => ?_) a arc (fun T J _ A g => l ((P.O.quot J).twist g) * 𝒞.mass A +
    φ (overlap A (crossOn (·.rootEuler p 0) le T (((P.cutMap B.ideal).pull (P.O.quot J)).twist g)))) fun T J _ base sub => ⟨?_, fun g =>
      ⟨_, fun A => (add_le_add le_rfl (le_of_abs_le (small.overlap_le _ A))).trans (add_mul ..).ge⟩⟩).imp fun E => .imp fun K ⟨lift, e⟩ => ?_⟩
  · refine ⟨∑ n, Z n * w (n.1 • c.S.deg + g) + z.sheaf.rootEuler p g * φ 𝒞.mass, add_le_add le_rfl (le_of_abs_le ?_), fun n W N q pres => ?_⟩
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (small _ _ (fun _ _ => 𝒞.mass_sup) fun A => (abs_of_nonneg (𝒞.mass_nonneg A)).trans_le (𝒞.mass_le_one A))
    exact values.fibre le perfect add (L n) pres (fun j => (good _ ⟨j, rfl⟩).1 n W N q pres) fun j => (good _ ⟨j, rfl⟩).2 n W N q pres
  · exact (ray.far (eventually_good_tensor (O := O) (p := p) hh.ample (T.cyclic J base))).mono fun g good n W A N r i ir ri =>
      values.colour le perfect weight (L n) base sub ir ri fun j => good _ ⟨j, rfl⟩ (L n) W
  · have flat := lift.flatOn arc dom hh sm.out
    refine ⟨lift, flat, fun x m V o => congrFun ((K.isClass flat).ext ((IsWeight.of_additive hs upper fun _ _ _ _ => rfl).isClass_mass.add (weight.isClass hz φ))
      hh.ample (fun x m g => (eventually_far.1 (e (π.closure x m 1) x.ideal Covering.base_closure.ge) g).mono fun n e => funext fun A => ?_) x m V o)⟩
    refine (K.cls_twist m x.over ..).trans ((e A).trans ?_)
    rw [weight.crossOn_flatLimit hz hB arc le perfect, flatLimit_direct hB arc m hl]; rfl

variable (p)

theorem isClass_meet (Λ : π.Lamination 𝒞 F) (lef : P.WeakLefschetz₃ π.I) {z : P.Point} (hz : z ∈ π.Z) (φ : (𝒞 → ℝ) →ₗ[ℝ] ℝ) :
    π.IsClass fun x V A => φ (meet p π z x V A) := (isWeight_rootEuler Λ lef).isClass hz φ

theorem exists_meet_le (z x : P.Point) (V : P.Mod) : ∃ b, ∀ φ, IsSmall φ → ∀ A : 𝒞, |φ (meet p π z x V A)| ≤ b * 𝒞.mass A :=
  ⟨_, fun _ s => s.overlap_le _⟩

end RamanujanBound.Lift
