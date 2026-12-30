import Gln.Results.AllFields.WeilFormLifts.Exponents
import Gln.Results.AllFields.SatoTate.GrandRiemann

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Complex
open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.Gr
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model FunctorialLifts
open CharactersWithLocalConditions (Qb)
open AutomorphicRepresentation (Fam)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open WeilForm (twist)
open Gb (HasExponents)

namespace Fn
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec} {F : Type} [Field F] [NumberField F]

theorem single (L : LocalCorrespondence.IsLocalLanglandsData a ε rec) {n : ℕ} {ψ : Fam F n} {ξ} (h : HasExponents rec ψ ξ) (y : ℝ) : Isobaric rec ψ {y} ↔ ∀ p, ξ p = y := by
  obtain ⟨c, d, π, x, i, e⟩ := h
  obtain ⟨φ, p, -⟩ := id i.1
  have mem (z) : z ∈ Set.range ξ ↔ z ∈ Set.range x := by
    have : z ∈ Finset.univ.val.map ξ ↔ _ := e ▸ Multiset.mem_sum
    simpa [Multiset.mem_replicate, fun j => (p j).1.1.ne', eq_comm (a := z)] using this
  rw [(NonUnitaryPairs.grandRiemann L n c d π ψ x φ i fun j => (p j).2).1, ← Set.ext mem]
  exact Set.forall_mem_range

variable {𝒲 : Candidate} {J : Qb ≃+* AlgebraicClosure F} {s m : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ}
  {r : Form 𝒲 J E n →* GL (Fin m) ℂ} {ψ : ∀ i, Fam (E i) (n i)} {χ χ' : Fam F m}

theorem isLiftW_dual (h : IsLiftW r a ψ χ) (d : CompletedLFunctionResults.IsDualParameterFamily χ χ') : IsLiftW (dual r) a ψ χ' := by
  have i (b) : dual r b = inverseTranspose ℂ m (r b) := rfl
  refine ⟨fun v c l N μ o f g => ?_, fun θ l μ f g => ?_⟩
  · obtain ⟨X, x, y⟩ := h.1 v c l N μ o f g
    obtain ⟨B, b, b'⟩ := d.1 v
    refine ⟨B⁻¹ * inverseTranspose ℂ m X, fun w => ?_, fun c a e => ?_⟩ <;> rw [i]
    exacts [Gb.intertwine_dual (x w) (b' w), Gb.intertwine_dual (y c a e) (Gb.exp_dual b c)]
  · obtain ⟨X, x⟩ := h.2 θ l μ f g
    obtain ⟨e⟩ := d.2 (θ.comp (algebraMap F _))
    exact Gb.equiv_dual (l := pair l μ (right_inf f g)) e x
end Fn
open Fn

theorem s_function (_ : A_places) (R : A_representations) (ch : St_chart) (pl : St_pull) (key : St_key) : St_function := fun a ε rec L 𝒲 W F _ _ J s E _ _ _ n m r ψ χ rep iso isoχ lift => by
  obtain ⟨C, rfl⟩ : ∃ C : Chart F E n, C.J = J := by
    obtain ⟨⟨k, _, σ, h⟩, all⟩ := ch a ε rec L 𝒲 W F J s E n
    obtain ⟨K, _, le, τ, comm, Φ, right, left, -⟩ := (all k σ h).2
    exact ⟨⟨k, σ, J, h, K, le, τ, comm, Φ, right, left⟩, rfl⟩
  have nm := ((ch a ε rec L 𝒲 W F C.J s E n).2 C.k C.σ C.lies).1
  have N := WeilForm.s_norm WeilForm.inputs
  choose A hA using fun i => ((NonUnitaryPairs.forms (C.τ i) L).isobaric _ (ψ i)).2.1.1 (iso i)
  obtain ⟨S⟩ := (((BlockLifts.result.2.1 C.k s C.K C.le).2 A).1 n).2 fun i => ((NonUnitaryPairs.forms (C.τ i) L).unique _ _ _ (hA i)).1
  obtain ⟨Y, -, un, has⟩ := key a ε rec L 𝒲 W F s E n C ψ A S m r hA rep
  have hY := (has χ).1 lift
  have ex (ξ : ∀ i, Fin (n i) → ℝ) (η : Fin m → ℝ) (hξ : ∀ i, HasExponents rec (ψ i) (ξ i)) (hη : HasExponents rec χ η) (b : Form 𝒲 C.J E n)
      (hb : ∀ i t, (b.left i t).val = diagonal fun p => exp (logNorm b.right * ξ i p)) :
      (r b).val.charpoly.roots.map norm = Finset.univ.val.map fun p => Real.exp (logNorm b.right * η p) := by
    obtain ⟨g, w⟩ := b
    obtain ⟨w, rfl⟩ := (eqv 𝒲 C.lies).surjective w
    obtain ⟨c, e⟩ := conj_embed C S (fun i => (hξ i).ex L (hA i)) g w (nm w ▸ hb)
    have t := weights W (fun j => ⟨C.le _, S.isSplitting.1 j⟩) ((r.comp (embed 𝒲 C S)).comp (.mk' (twist S.x) (WeilForm.twist_mul S.x (N 𝒲 W C.k).2.2.1)))
      ((pl a ε rec L 𝒲 W F s E n C ψ A S m r hA rep).1.comp ((WeilForm.twist_cont S.x (N 𝒲 W C.k).2.1).prodMk continuous_snd)) (fun Y' => (un Y').1) ⟨1, w⟩
    rw [← hη.ex L hY, Multiset.map_map, ← nm] at t
    refine .trans ?_ t
    rw [eq_mul_inv_of_mul_eq e, map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, coe_units_inv, charpoly_units_conj]
    rfl
  obtain ⟨w, g, o, cm⟩ : ∃ w : Weil 𝒲 C.J, gal w = 1 ∧ logNorm w = 1 ∧ ∀ w', w * w' = w' * w := by
    obtain ⟨z, -, -, h⟩ := WeilForm.Pieces.central (k := C.k) WeilForm.inputs N W
    exact ⟨eqv 𝒲 C.lies (z 1), (congrArg (galOf C.lies) (Subtype.ext (h 1).1)).trans (map_one _), (nm _).trans (h 1).2.1,
      (eqv 𝒲 C.lies).surjective.forall.2 fun w => by rw [← map_mul, ← map_mul, (h 1).2.2]⟩
  have val (x : Fin s → ℝ) (i t) : ((central x 1 : LGroup ℂ F E n).left i t).val = exp (1 * x i) • 1 := Algebra.algebraMap_eq_smul_one _
  have line (x : Fin s → ℝ) (hx : ∀ i, Isobaric rec (ψ i) {x i}) (T : GL (Fin m) ℂ) (c : ℂ) (U : unitaryGroup (Fin m) ℂ) (e : (T⁻¹ * r ⟨(central x 1).left, w⟩ * T).val = c • U.val) :
      Isobaric rec χ {Real.log ‖c‖} := by
    choose ξ hξ using fun i => Gb.exists_exponents (iso i)
    obtain ⟨η, hη⟩ := Gb.exists_exponents isoχ
    have t := (moduli_one U e).symm.trans (ex ξ η hξ hη _ fun i t => by
      simp only [o, val, (single L (hξ i) _).1 (hx i), smul_one_eq_diagonal, ofReal_one])
    refine (single L hη _).2 fun p => ?_
    rw [← Multiset.eq_of_mem_replicate (Multiset.mem_of_le t.ge (Multiset.mem_map_of_mem _ (Finset.mem_univ p))), Real.log_exp, o, one_mul]
  refine ⟨?_, ex, ⟨fun x hx irr => ?_, fun y u ⟨T, h⟩ => ?_, fun y i => ?_, fun i => ?_⟩, fun χ' => ⟨isLiftW_dual lift, fun lift' => ?_⟩⟩
  · obtain ⟨c, d, π, y, -, -, i, -⟩ := isoχ
    obtain ⟨φ, p, -⟩ := id i.1
    obtain ⟨e, ⟨P, mix⟩, -⟩ := NonUnitaryPairs.grandRiemann L m c d π χ y φ i fun j => (p j).2
    exact ⟨c, d, π, y, φ, P, i, (e _).2 subset_rfl, fun j => (p j).2, mix⟩
  · obtain ⟨c, e⟩ := FunctorialOperations.schur irr (r ⟨(central x 1).left, w⟩).val fun b => by
      rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul]
      refine congrArg (fun b => (r b).val) (SemidirectProduct.ext (funext₂ fun i t => Units.ext ?_) (cm _))
      show ((central x 1).left i t).val * (permute ℂ F E n (gal w) b.left i t).val = (b.left i t).val * ((central x 1).left i t).val
      rw [g, map_one, val, smul_one_mul, mul_smul_one]
      rfl
    exact ⟨_, line x hx 1 c 1 (by rwa [inv_one, one_mul, mul_one])⟩
  · have t := line 0 u T (exp (y * logNorm w)) ⟨_, h ⟨(central 0 1).left, w⟩ fun i t => by
      show ((central 0 1 : LGroup ℂ F E n).left i t).val ∈ _
      rw [val, Pi.zero_apply, ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
      exact one_mem _⟩ (by rw [smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul])
    rwa [o, ofReal_one, mul_one, norm_exp_ofReal, Real.log_exp] at t
  · have sub := (NonUnitaryPairs.isobaric_iff L hY).1 i
    exact ⟨_, NonUnitaryPairs.modulus L hY sub ▸ NonUnitaryPairs.riemann_of_has L hY sub⟩
  · refine ⟨if m = 0 then 0 else poles Y, ?_⟩
    rw [HasPoles]
    split_ifs with z
    · rfl
    · exact (s_global inputs (s_forms inputs) (s_local inputs (s_forms inputs)) a ε rec L C.k F C.σ m χ Y hY).2
        (((Growth.result.2.1 C.k).2 Y).2.2.1.2 ((NonUnitaryPairs.isobaric_iff L hY).1 i)) (Nat.pos_of_ne_zero z)
  · obtain ⟨χ₀, d⟩ := (models.2.2.1 F).2.1 m χ
    obtain ⟨Y', -, -, has'⟩ := key a ε rec L 𝒲 W F s E n C ψ A S m (dual r) hA ((R a ε rec L 𝒲 W F C.J s E n m).operations r rep).1
    rw [(NonUnitaryPairs.factors L hY).dual χ', ← ((has' χ₀).1 (isLiftW_dual lift d)).unique inputs (((NonUnitaryPairs.factors L hY).dual χ₀).1 d)]
    exact (has' χ').1 lift'

end SectionsAndComplements.Close.Gr
