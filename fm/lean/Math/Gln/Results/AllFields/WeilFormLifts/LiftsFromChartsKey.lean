import Gln.Results.AllFields.WeilFormLifts.Steps
import Gln.Results.AllFields.Lifts.Main
import Gln.Results.AllFields.WeilForm.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex

noncomputable section
namespace SectionsAndComplements.Close.Gr
open MainClauses.ArithmeticGeometry FunctorialLifts
open FunctorialLifts.Lifts (exists_has one_of)
open FunctorialLifts.HolomorphicFunctoriality (move step)
open Model (Has)
open CharactersWithLocalConditions (Qb)
open AutomorphicRepresentation (Fam)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)

namespace Key
variable {a : LocalCorrespondence.ArtinMapFamily} {𝒲 : Candidate} {F : Type} [Field F] [NumberField F] {J : Qb ≃+* AlgebraicClosure F} {s : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)]
  [∀ i, Algebra F (E i)] {n : Fin s → ℕ} {m : ℕ} {r : Form 𝒲 J E n →* GL (Fin m) ℂ} {ψ : ∀ i, Fam (E i) (n i)} {χ χ' : Fam F m}

theorem iso_at (Q : Places a 𝒲 J) (P : Parameters F ψ) {v} (b : IsLiftAt r a ψ χ v) (b' : IsLiftAt r a ψ χ' v) : (χ.fin v).Iso (χ'.fin v) := by
  obtain ⟨⟨ι, o⟩, P⟩ := P.fin v
  obtain ⟨l, N, f⟩ := (P ι o).1
  obtain ⟨μ, g⟩ := (Q.fin v ι o).1
  obtain ⟨X, x, y⟩ := b ι l N μ o f g
  obtain ⟨X', x', y'⟩ := b' ι l N μ o f g
  refine ⟨X' * X⁻¹, FinitePlaceParameters.of_exp fun c => ?_, fun w => move (x w) (x' w)⟩
  exact move (y c (fun i t => (Matrix.isUnit_exp (c • N i t)).unit) fun _ _ => rfl) (y' c _ fun _ _ => rfl)

theorem iso (Q : Places a 𝒲 J) (P : Parameters F ψ) (b : IsLiftW r a ψ χ) (b' : IsLiftW r a ψ χ') : χ.Iso χ' := by
  refine ⟨fun v => iso_at Q P (b.1 v) (b'.1 v), fun τ => ?_⟩
  obtain ⟨θ, rfl⟩ := P.inf.1 τ
  obtain ⟨l, f⟩ := (P.inf.2 θ).1
  obtain ⟨μ, g⟩ := (Q.inf θ).1
  obtain ⟨X, x⟩ := b.2 θ l μ f g
  obtain ⟨X', x'⟩ := b'.2 θ l μ f g
  let e : (Fin m → ℂ) ≃ₗ[ℂ] Fin m → ℂ := LinearEquiv.ofLinearMap (X' * X⁻¹).val.mulVecLin (X' * X⁻¹)⁻¹.val.mulVecLin
    (by rw [← mulVecLin_mul, Units.mul_inv, mulVecLin_one]) (by rw [← mulVecLin_mul, Units.inv_mul, mulVecLin_one])
  refine ⟨.mk e fun w => LinearMap.ext fun z => ?_⟩
  have q (z : Fin m → ℂ) : (X' * X⁻¹).val *ᵥ X.val *ᵥ z = X'.val *ᵥ z := by rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel_right]
  obtain ⟨z, rfl⟩ : ∃ y, z = X.val *ᵥ y := ⟨X⁻¹.val *ᵥ z, by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]⟩
  show (X' * X⁻¹).val *ᵥ χ.inf _ w _ = χ'.inf _ w ((X' * X⁻¹).val *ᵥ _)
  rw [x, q, q, x']

theorem comp {l : ℕ} {r' : GL (Fin m) ℂ →* GL (Fin l) ℂ} {Z : Fam F l} (b : IsLiftW r a ψ χ) (b' : IsLift r' χ Z) : IsLiftW (r'.comp r) a ψ Z := by
  have val {X g : GL (Fin m) ℂ} {A} (h : A * X.val = X.val * g.val) : (X * g * X⁻¹).val = A := by rw [Units.val_mul, Units.val_mul, ← h, Units.mul_inv_cancel_right]
  refine ⟨fun v ι l N μ o f g => ?_, fun θ l μ f g => ?_⟩
  · obtain ⟨X, x, y⟩ := b.1 v ι l N μ o f g
    obtain ⟨X', x', y'⟩ := b'.fin v
    refine ⟨X' * r' X, fun w => ?_, fun c u e => ?_⟩
    · rw [MonoidHom.comp_apply r', ← step, ← x' w _ (val (x w)), Units.val_mul, mul_assoc]
    · rw [MonoidHom.comp_apply r', ← step, ← y' c _ (val (y c u e)), Units.val_mul, mul_assoc]
  · obtain ⟨X, x⟩ := b.2 θ l μ f g
    obtain ⟨X', x'⟩ := b'.inf (θ.comp (algebraMap F _))
    refine ⟨X' * r' X, fun w z => ?_⟩
    rw [MonoidHom.comp_apply r', mulVec_mulVec, ← step, Units.val_mul, ← mulVec_mulVec, x' w (X * r ⟨(l w).left, μ w⟩ * X⁻¹) (LinearMap.ext fun y => ?_), mulVec_mulVec, mulVec_mulVec]
    have := x w (X⁻¹.val *ᵥ y)
    rw [mulVec_mulVec, Units.mul_inv, one_mulVec, mulVec_mulVec, mulVec_mulVec] at this
    exact this.symm

theorem through (Q : Places a 𝒲 J) (r : LGroup ℂ F E n →* GL (Fin m) ℂ) (χ) : IsLiftW (r.comp galois : Form 𝒲 J E n →* _) a ψ χ ↔ IsFunctorialLift r ψ χ := by
  have fin {v c l N} {μ : _ →* Weil 𝒲 J} (f : IsFin ψ v c l N) (g : IsFinMap a v c μ) (w) : r.comp galois (⟨(l w).left, μ w⟩ : Form 𝒲 J E n) = r (l w) :=
    congrArg r (SemidirectProduct.ext rfl (AlgEquiv.ext fun z => c.injective ((g.galois w z).trans (f.galois w z).symm)))
  have inf {θ l} {μ : _ →* Weil 𝒲 J} (f : IsInf ψ θ l) (g : IsInfMap θ μ) (w) : r.comp galois (⟨(l w).left, μ w⟩ : Form 𝒲 J E n) = r (l w) :=
    congrArg r (SemidirectProduct.ext rfl (AlgEquiv.ext fun z => θ.injective (Quaternion.ofComplex.toRingHom.injective
      ((Units.mul_left_inj w.1).1 ((g.galois w z).trans (f.galois w z).symm)))))
  refine ⟨fun b => ⟨fun v c l N o f => ?_, fun θ l f => ?_⟩, fun b => ⟨fun v c l N μ o f g => ?_, fun θ l μ f g => ?_⟩⟩
  · obtain ⟨μ, g⟩ := (Q.fin v c o).1
    exact (b.1 v c l N μ o f g).imp fun X x => ⟨fun w => (x.1 w).trans (by rw [fin f g]), x.2⟩
  · obtain ⟨μ, g⟩ := (Q.inf θ).1
    exact (b.2 θ l μ f g).imp fun X x w z => (x w z).trans (by rw [inf f g])
  · exact (b.1 v c l N o f).imp fun X x => ⟨fun w => (x.1 w).trans (by rw [fin f g]), x.2⟩
  · exact (b.2 θ l f).imp fun X x w z => (x w z).trans (by rw [inf f g])
end Key
open Key

theorem s_key (pl : A_places) (pu : St_pull) (fi : St_fin) (inf : St_inf) : St_key := fun a ε rec L 𝒲 W F _ _ s E _ _ _ n C ψ A S m r H hr => by
  have P := (HolomorphicFunctoriality.key st_chart (st_fin st_normal st_chart) (st_inf st_normal) L C S H).1
  obtain ⟨Y, rk, one, -⟩ := ((WeilForm.result.2.2.2.1 𝒲 W C.k _ _ S.f fun j => ⟨C.le _, S.isSplitting.1 j⟩).2 S.x).2.2.2.1 m _ (pu a ε rec L 𝒲 W F s E n C ψ A S m r H hr).1
  have p := ((models.2.2.2.2 a ε rec L).1 C.k F C.σ).1
  have t (χ) (c : Has C.σ χ Y) : IsLiftW r a ψ χ :=
    ⟨fi a ε rec L 𝒲 W F s E n C ψ A S m r H hr χ Y c ((one Y).2 rfl), inf a ε rec L 𝒲 W F s E n C ψ A S m r H hr χ Y c ((one Y).2 rfl)⟩
  obtain ⟨χ₀, c⟩ := exists_has p rk
  exact ⟨Y, rk, one, fun χ => ⟨fun h => ((p.unique m χ₀ Y c).2.1 χ).2 (iso (pl a ε rec L 𝒲 W F C.J) P (t χ₀ c) h), t χ⟩⟩

theorem a_charts (ch : St_chart) (ke : St_key) : A_charts := fun a ε rec L 𝒲 W F _ _ J s E _ _ _ n => by
  refine ⟨?_, fun C => ⟨eqv 𝒲 C.lies, fun w => ⟨rfl, ((ch a ε rec L 𝒲 W F C.J s E n).2 C.k C.σ C.lies).1 w⟩, fun m r ψ A S χ hr H => ?_⟩⟩
  · obtain ⟨⟨k, _, σ, h⟩, c⟩ := ch a ε rec L 𝒲 W F J s E n
    obtain ⟨_, _, _, _, _, _, _, _, ⟨C, e⟩⟩ := (c k σ h).2
    exact ⟨C, congrArg Chart.J e⟩
  · obtain ⟨Y, -, one, h⟩ := ke a ε rec L 𝒲 W F s E n C ψ A S m r H hr
    exact (h χ).trans ⟨fun c => ⟨Y, c, (one Y).2 rfl⟩, fun ⟨Z, c, z⟩ => (one Z).1 z ▸ c⟩

theorem a_lifts (pl : A_places) (ch : St_chart) (al : St_alg) (ke : St_key) (fu : St_function) (ga : St_galois) : A_lifts := fun a ε rec L 𝒲 W F _ _ J s E _ _ _ n ψ is => by
  obtain ⟨C, rfl⟩ := (a_charts ch ke a ε rec L 𝒲 W F J s E n).1
  have Q := pl a ε rec L 𝒲 W F C.J
  obtain ⟨-, Li, -, -, -, -, G⟩ := FunctorialLifts.result a ε rec L F
  have P := ((G s E n).2.1 ψ is).1
  have D := models.2.2.2.2 a ε rec L
  have p := (D.1 C.k F C.σ).1
  have q (i) := (D.1 (C.K i) (E i) (C.τ i)).1
  choose A H using fun i => ((q i).isobaric _ (ψ i)).2.1.1 (is i)
  obtain ⟨S⟩ := (((BlockLifts.result.2.1 C.k s C.K C.le).2 A).1 n).2 fun i => ((q i).unique _ _ _ (H i)).1
  refine ⟨P, fun m => ⟨fun r hr => ?_, through Q⟩⟩
  obtain ⟨Y, rk, -, h⟩ := ke a ε rec L 𝒲 W F s E n C ψ A S m r H hr
  have i {χ} (c : IsLiftW r a ψ χ) := (p.isobaric m χ).2.1.2 ⟨Y, (h χ).1 c⟩
  refine ⟨one_of p rk h, fun χ => ⟨⟨fun c => ⟨i c, .of_forall c.1⟩, fun ⟨j, c⟩ => ?_⟩, fun c => ⟨fu a ε rec L 𝒲 W F C.J s E n m r ψ χ hr is (i c) c,
    ga a ε rec L 𝒲 W F C.J s E n m r ψ χ hr is (i c) c, fun l r' Z alg => ⟨(al a ε rec L 𝒲 W F C.J s E n m r hr).2 l r' alg, fun z => ?_, comp c⟩⟩⟩⟩
  · obtain ⟨χ₀, c₀⟩ := exists_has p rk
    exact (h χ).2 (((p.unique m χ₀ Y c₀).2.1 χ).2 ((D.2 F).2.1 m χ₀ χ (i ((h χ₀).2 c₀)) j (c.mono fun v => iso_at Q P (((h χ₀).2 c₀).1 v))))
  · obtain ⟨Z₀, z₀⟩ := (Li m l r' χ alg (i c)).1
    exact (z₀ Z).2 (iso Q P (comp c ((z₀ Z₀).2 ⟨fun _ => ⟨1, by simp, by simp⟩, fun _ => ⟨.refl _⟩⟩)) z)

end SectionsAndComplements.Close.Gr
