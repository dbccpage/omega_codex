import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Basic

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Curves
open ShtukaTheory.Abelian Matrix Polynomial Filter Topology

variable {ℓ : ℕ} [Fact ℓ.Prime] {g r : ℕ}

namespace DivisionTowerCurves

theorem aeval_map {C : Tower ℓ g r} {R : Type} [CommRing R] (φ : R →+* Qbar) (G : MvPolynomial (Fin (r + 1)) R) :
    MvPolynomial.aeval C.y (MvPolynomial.map φ G) = MvPolynomial.eval₂ ((algebraMap Qbar C.A).comp φ) C.y G := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]

theorem totalDegree_map {σ R : Type} [CommRing R] (φ : R →+* Qbar) (G : MvPolynomial σ R) :
    (MvPolynomial.map φ G).totalDegree ≤ G.totalDegree :=
  Finset.sup_mono (MvPolynomial.support_map_subset _ _)

theorem integral_taylor {C : Tower ℓ g r} {d δ} (G : Generic' C d δ) (I : Integral C) (f : C.A) :
    (Polynomial.coeToPowerSeries.ringHom (R := Qbar)).IsIntegralElem (C.taylor f) := by
  obtain ⟨p, m, hp⟩ := I f
  refine ⟨p, m, ?_⟩
  have e : C.taylor.toRingHom.comp (aeval (R := Qbar) C.t).toRingHom = Polynomial.coeToPowerSeries.ringHom :=
    RingHom.ext fun P => G.taylor_aeval P
  have := Polynomial.hom_eval₂ p (aeval (R := Qbar) C.t).toRingHom C.taylor.toRingHom f
  rw [hp, map_zero, e] at this
  exact this.symm

theorem pos {C : Tower ℓ g r} {d δ} (G : C.Generic d δ) : 0 < d := by
  have := G.isDomain
  refine Nat.pos_of_ne_zero ?_
  rintro rfl
  obtain ⟨f, -, h, -⟩ := G.split 0
  obtain ⟨P, hP, -⟩ := h 1 (one_mem _)
  have : IsEmpty (Fin (0 * (ℓ ^ 0) ^ (2 * g))) := ⟨fun i => absurd i.2 (by simp)⟩
  rw [Fintype.sum_empty] at hP
  exact zero_ne_one hP

variable {X : Family ℓ g} {P : Patch X} {x : Fin X.m → Qbar}

theorem relations (S : Standard' P) (hx : P.In x) : Relations (P.tower x) := by
  obtain ⟨M, h⟩ := S.finite
  refine ⟨M, fun i => ?_⟩
  obtain ⟨G, H, a, b, h⟩ := h i
  refine ⟨MvPolynomial.map (P.ev x) G, MvPolynomial.map (P.ev x) H, (totalDegree_map _ _).trans a,
    (totalDegree_map _ _).trans b, ?_⟩
  rw [aeval_map, aeval_map]
  exact h x hx

theorem parameter (S : Standard' P) (hx : P.In x) : Parameter (P.tower x) := fun i => by
  obtain ⟨G, H, h⟩ := S.parameter i
  have mem (F : MvPolynomial (Fin (P.r + 1)) _) : MvPolynomial.eval₂ ((algebraMap Qbar (P.tower x).A).comp (P.ev x))
      (P.tower x).y F ∈ (P.tower x).level 0 := by
    rw [← aeval_map, (S.generic hx).level_zero, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩
  exact ⟨_, mem G, fun k l => ⟨_, mem (H k l)⟩, h x hx⟩

variable (L : Leaves ℓ g) (B : X.Basic) (S : Standard' P)
include L B S

theorem generic (hx : P.In x) : (P.tower x).Generic P.d (P.δ.map (P.ev x)) := by
  have G := S.generic hx
  have fin := L.finiteZero _ _ _ _ G (relations S hx)
  have int := L.integral _ _ _ _ G fin
  have inj := L.injective _ _ _ _ G int
  let e : Qbar →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := Qbar) (M := ℂ)).toRingHom
  obtain ⟨M, Q, F, -, -, h⟩ := S.analytic
  obtain ⟨T, hT⟩ := h x e hx
  have nz := L.noZero _ _ _ _ _ _ T M fun i z => ⟨_, (hT i z).2⟩
  have unit := B.isUnit_betti hx.1 e
  have free := L.free _ L.translate _ _ _ _ _ _ T G int (B.principal (hx.1.map e)) unit nz
    (L.existsPoint _ (L.orbit _) _ _ _ _ _ _ T G unit)
  obtain ⟨p, v, hv, hp, hi⟩ := exists_integral (P.coord x) P.p₁
  exact {
    injective := inj
    taylor_t := G.taylor_t
    origin := G.origin
    deck_add := G.deck_add
    exists_level := G.exists_level
    level_zero := G.level_zero
    free := free _ _
    derivation := L.derivation _ _ _ _ G inj free _
    split j := by
      obtain ⟨b, pole, -, ne⟩ := (S.reduces j ⟨hv, hp, hx, hi⟩).poles
      refine L.split _ _ _ _ G j _ (L.finiteAt _ _ _ _ G free fin j) (L.rank _ _ _ _ G j) b pole fun i i' n => ?_
      obtain ⟨f, hf, k, -, one⟩ := ne i i' n
      refine ⟨f, ((Tower.mem_model hv.ultra).1 hf).1, fun same => ?_⟩
      rw [same, sub_self, map_zero] at one
      exact zero_ne_one one
    defined f := ⟨L.field _ (integral_taylor G int f), L.eisenstein _ (integral_taylor G int f)⟩ }

theorem reduces {p v} (j) (h : P.Good p v x) (s : Span (P.tower x) v j) : (P.tower x).Reduces P.d v j :=
  have G := generic L B S h.mem
  have R := S.reduces j h
  have fin := L.finiteModel _ _ _ _ G v j h.prime.ultra R
  { span := s
    deck_mem := L.deckMem _ _ _ _ G v j h.prime.ultra s fin
    smooth := R.smooth
    connected := L.connected _ _ _ _ G p v j h.prime
    finite := fin
    poles := L.poles _ _ _ _ G _ v j h.prime.ultra R.poles }

theorem analytic (hx : P.In x) {e : Qbar →+* ℂ}
    (T : Analytic' (P.tower x) (P.δ.map (P.ev x)) e (X.period (e ∘ x)) (X.betti x e)) (nz : T.NoZero) :
    ∃ T' : (P.tower x).Analytic (P.δ.map (P.ev x)) e (X.period (e ∘ x)) (X.betti x e), T'.θ = T.θ :=
  have G' := S.generic hx
  have G := generic L B S hx
  have unit := B.isUnit_betti hx.1 e
  have theta := L.existsTheta _ L.translate _ _ _ _ _ _ T G (B.principal (hx.1.map e)) unit nz
  ⟨{  θ := T.θ
      curve := T.curve
      point := T.point
      γ := T.γ
      isTheta := T.isTheta
      θ_zero := T.θ_zero
      θ_ne := T.θ_ne nz
      point_const := T.point_const
      point_y i z hz := eq_div_of_mul_eq (T.θ_ne nz z hz) (T.point_y i z hz)
      point_add := T.point_add
      exists_point := L.existsPoint _ (L.orbit _) _ _ _ _ _ _ T G' unit _
      exists_theta := theta _
      algebraic := T.algebraic
      γ_zero := T.γ_zero
      analyticAt := T.analyticAt
      hasSum := L.sums _ (L.orbit _) _ _ _ _ _ _ T G' (fun _ _ => G.free) (parameter S hx) nz theta
      differential := T.differential }, rfl⟩

theorem standard (hx : P.In x) : ∃ q, Patch.Standard { P with p₁ := q } := by
  have unit := L.unit X P _ fun x hx => S.unit hx
  obtain ⟨q, hq⟩ := L.span X P S unit fun x hx => generic L B S hx
  have good {p v x} (h : Patch.Good { P with p₁ := max P.p₁ (max X.p₀ q) } p v x) : P.Good p v x :=
    ⟨h.prime, (le_max_left _ _).trans h.large, h.mem, h.integral⟩
  refine ⟨max P.p₁ (max X.p₀ q), {
    pos := pos (generic (P := P) L B S hx)
    large := (le_max_left _ _).trans (le_max_right _ _)
    monic := S.monic
    unit := unit
    generic h := generic (P := P) L B S h
    reduces j h := reduces L B S j (good h)
      (hq _ _ _ j (((le_max_right _ _).trans (le_max_right _ _)).trans h.large) (good h))
    congruent j ϖ h h' := S.congruent j ϖ (good h) (good h')
    parameter := S.parameter
    finite := S.finite
    analytic := ?_ }⟩
  obtain ⟨M, Q, F, hQ, hF, h⟩ := S.analytic
  refine ⟨M, Q, F, hQ, hF, fun x e hx => ?_⟩
  obtain ⟨T, hT⟩ := h x e hx
  obtain ⟨T', same⟩ := analytic L B S hx T (L.noZero _ _ _ _ _ _ T M fun i z => ⟨_, (hT i z).2⟩)
  refine ⟨T', ?_⟩
  rw [← same] at hT
  exact hT

end DivisionTowerCurves

theorem hasCurvesOfShortList_holds (ℓ : ℕ) [Fact ℓ.Prime] (g : ℕ) : HasCurvesOfShortList ℓ g := fun L X B h => L.cover X fun x hx => by
  obtain ⟨P, S, hP⟩ := h x hx
  obtain ⟨q, hq⟩ := DivisionTowerCurves.standard L B S hP
  exact ⟨_, hq, hP⟩

end AbelianMotives.ClassicalResults₂.Curves
