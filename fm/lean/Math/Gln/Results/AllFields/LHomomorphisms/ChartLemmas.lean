import Gln.Results.AllFields.Transfers.Steps
import Gln.Results.AllFields.Lifts.Main
import Gln.Results.AllFields.LawsOfLifts.Main
import Gln.Results.AllFields.WeilDeligne.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix

noncomputable section
namespace SectionsAndComplements.Close.Gq
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model FunctorialLifts
open CharactersWithLocalConditions (Fld Qb)
open RamanujanSelberg (Pl)
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (lf)
open AutomorphicTensorProduct (Isob)

section
variable {F : Type} [Field F] {s : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ} {k : Fld} [NumberField k] {σ : k ≃+* F} {J : Qb ≃+* AlgebraicClosure F}

def IsChart.chart {K : Fin s → Fld} [∀ i, NumberField (K i)] {τ : ∀ i, K i ≃+* E i} {Φ : FunctorialOperations.ComplexLGroup k K n ≃* LGroup ℂ F E n} (h : IsChart σ J τ Φ) : Chart F E n :=
  ⟨k, σ, J, h.lies, K, h.le, τ, h.comm, Φ, h.right, h.left⟩

theorem isChart (C : Chart F E n) : IsChart C.σ C.J C.τ C.Φ := ⟨C.lies, C.le, C.comm, C.right, C.left⟩

variable [∀ i, NumberField (E i)]

variable (n) in
theorem exists_isChart (lies : ∀ a : k, J a = algebraMap F _ (σ a)) (t : ∀ i, Emb F (E i)) :
    ∃ (K : Fin s → Fld) (_ : ∀ i, NumberField (K i)) (τ : ∀ i, K i ≃+* E i) (Φ : _), IsChart (n := n) σ J τ Φ ∧ ∀ i y, t i (τ i y) = J y := by
  choose K _ τ h using fun i => FunctorialLifts.exists_model (J.symm.toRingHom.comp (t i).toRingHom)
  have fit (i) (y : K i) : t i (τ i y) = J y := J.symm_apply_eq.1 (h i y)
  have up (i) (a : k) : (((τ i).symm (algebraMap F (E i) (σ a)) : K i) : Qb) = a := J.injective (by rw [← fit, (τ i).apply_symm_apply, (t i).commutes, lies])
  have le (i) : k ≤ K i := fun a m => (congrArg (· ∈ K i) (up i ⟨a, m⟩)).mp (Subtype.prop _)
  exact ⟨K, ‹_›, τ, _, isChart (chartOf n lies (le := le) (τ := τ) fun i a => (τ i).eq_symm_apply.1 (Subtype.ext (up i a).symm)), fit⟩

variable [NumberField F] {ψ ψ' : ∀ i, Fam (E i) (n i)} (a : Dual ℂ F E n)

theorem isFin_conj {v : Pl F} {ι l N} (h : IsFin ψ v ι l N) :
    IsFin ψ v ι ((MulAut.conj (⟨a, 1⟩ : LGroup ℂ F E n)).toMonoidHom.comp l) fun i t => (a i t).val * N i t * (a i t)⁻¹.val := by
  have r (w) : ((⟨a, 1⟩ : LGroup ℂ F E n) * l w * (⟨a, 1⟩ : LGroup ℂ F E n)⁻¹).right = (l w).right := by simp
  refine ⟨fun w z => (congrArg (fun g : Γ F => ι (g z)) (r w)).trans (h.galois w z), fun w i t => ?_, fun i t u x th => ?_⟩
  · show (a i t * (l w).left i t * (a i (act (l w).right⁻¹ t))⁻¹).val * ((a i (act (l w).right⁻¹ t)).val * N i (act (l w).right⁻¹ t) * (a i (act (l w).right⁻¹ t))⁻¹.val) =
      _ • ((a i t).val * N i t * (a i t)⁻¹.val * (a i t * (l w).left i t * (a i (act (l w).right⁻¹ t))⁻¹).val)
    simp only [Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc ((l w).left i t).val, h.monodromy, smul_mul_assoc, mul_smul_comm, mul_assoc]
  · obtain ⟨X, p, q⟩ := h.entry i t u x th
    refine ⟨X * (a i t)⁻¹, by simp only [Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]; rw [← mul_assoc, p, mul_assoc], fun w' w m => ?_⟩
    have fix : act (l w).right⁻¹ t = t := AlgHom.ext fun y => (l w).right.symm_apply_eq.2 (ι.injective (x.b.injective (by
      rw [h.galois, m, th]
      exact (th y).trans (w'.1.1.commutes _).symm)))
    show _ = _ * (a i t * (l w).left i t * (a i (act (l w).right⁻¹ t))⁻¹).val
    rw [fix]
    exact FinitePlaceParameters.shift (q w' w m)

omit [NumberField F] in
theorem isInf_conj {θ l} (h : IsInf ψ θ l) : IsInf ψ θ ((MulAut.conj (⟨a, 1⟩ : LGroup ℂ F E n)).toMonoidHom.comp l) := by
  refine ⟨h.galois, fun i t => ?_⟩
  obtain ⟨X, q⟩ := h.entry i t
  refine ⟨X * (a i t)⁻¹, fun w' w m => (Weil.intertwine_iff ..).2 ?_⟩
  have fix : act (l w).right⁻¹ t = t := AlgHom.ext fun y => (l w).right.symm_apply_eq.2 (Infinite.fixed t (h.galois w) (m ▸ w'.2) y).symm
  show _ = _ * (a i t * (l w).left i t * (a i (act (l w).right⁻¹ t))⁻¹).val
  rw [fix]
  exact FinitePlaceParameters.shift ((Weil.intertwine_iff ..).1 (q w' w m))

theorem isFin_iso {v : Pl F} {ι l N} (e : ∀ i, (ψ i).Iso (ψ' i)) (h : IsFin ψ v ι l N) : IsFin ψ' v ι l N :=
  ⟨h.galois, h.monodromy, fun i t u x th => (h.entry i t u x th).elim fun X p => ((e i).1 u).elim fun Y q => ⟨Y * X, LiftsAlongModels.chain p.1 q.1, fun w' w m => LiftsAlongModels.chain (p.2 w' w m) (q.2 w')⟩⟩

variable {x ε rec} (L : LocalCorrespondence.IsLocalLanglandsData x ε rec)
include L

theorem places (i : ∀ i, Isobaric rec (ψ i) .univ) {v : Pl F} {ι} (o : IsOver v ι) : FinitePlaceParameters.Places E ι := by
  obtain ⟨C⟩ := (st_chart x ε rec L F s E n).1
  choose A a _ using fun j => LiftsAlongModels.has_of L (C.τ j) (i j)
  obtain ⟨S⟩ := (((BlockLifts.result.2.1 C.k s C.K C.le).2 A).1 n).2 fun j => LiftsAlongModels.has_rank L (a j)
  obtain ⟨l⟩ := FinitePlaceParameters.parameters C S
  obtain ⟨_, _, _, -, -, P, -⟩ := FinitePlaceParameters.bridge C S l a o
  exact P

theorem parameters (i : ∀ i, Isobaric rec (ψ i) .univ) : Parameters F ψ := (((FunctorialLifts.result x ε rec L F).2.2.2.2.2.2 s E n).2.1 ψ i).1
end

variable {F : Type} [Field F] [NumberField F] {n n' m : ℕ} {k : Fld} [NumberField k] {σ : k ≃+* F} {ψ : Fam F n} {ψ' : Fam F n'} {χ : Fam F m} {A B : Isob k}

theorem sum₂_iff (h : Has σ ψ A) (h' : Has σ ψ' B) : IsSum₂ ψ ψ' χ ↔ Has σ χ (A + B) := by
  have := LiftsAlongModels.sum_iff (σ := σ) (d := fun b => cond b n n') (φ := fun b => Bool.rec ψ' ψ b) (B := fun b => cond b A B) (fun b => by cases b <;> assumption) χ
  rwa [Fintype.sum_bool] at this

theorem part_iff {x ε rec} (L : LocalCorrespondence.IsLocalLanglandsData x ε rec) (h : Has σ ψ A) (h' : Has σ χ B) : IsPart rec ψ χ ↔ A ≤ B := by
  refine ⟨fun ⟨_, φ, i, e⟩ => ?_, fun e => ?_⟩
  · obtain ⟨C, c, -⟩ := LiftsAlongModels.has_of L σ i
    exact LiftsAlongModels.has_unique ((sum₂_iff h c).1 e) h' ▸ Multiset.le_add_right A C
  · obtain ⟨C, rfl⟩ := Multiset.le_iff_exists_add.1 e
    obtain ⟨φ, c⟩ := LiftsAlongModels.exists_has L σ (Y := C) rfl
    exact ⟨_, φ, LiftsAlongModels.isobaric_univ L c, (sum₂_iff h c).2 h'⟩

end SectionsAndComplements.Close.Gq
