import Gln.Results.AllFields.WeilForm.Reduction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.WeilGroup.StatementComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise Topology

noncomputable section
namespace SectionsAndComplements.Close.WeilForm
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)
open BaseChangeAndInduction (UH)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate IdeleClass atPlace modulus)
open MainClauses.ArithmeticGeometry.Lift (U)
open MainClauses.ArithmeticGeometry.Transfer (Grp)
open GeneralLinearForms.WeilForms (Pre)
open GaussianFoundations.Motives.Fields (layer)
open SemidirectProduct (inr)

namespace Conj
variable {F : Candidate} {k : Fld} {m : ℕ}

theorem mem_weil {K : Fld} [NumberField K] {w : F.W} : w ∈ F.pre.H (inc K) ↔ F.gal w ∈ Gal K :=
  Pre.mem_H.trans ⟨fun h => (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => h ⟨x, hx⟩, fun h x => (IntermediateField.mem_fixingSubgroup_iff _ _).1 h x x.2⟩

theorem permute_eq {s : ℕ} {E : Fin s → Fld} {n : Fin s → ℕ} (σ : Gal k) (h : ∀ i (g : GQ) (a : E i), σ.1 (g a) = g a) (a : Dual k E n) : permute k E n σ a = a := by
  funext i x
  show a i (σ⁻¹ • x) = a i x
  congr 1
  rw [inv_smul_eq_iff]
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  refine (QuotientGroup.eq (a := g) (b := σ * g)).2 ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy => ?_)
  show g.1.symm (σ.1 (g.1 y)) = y
  rw [h i g.1 ⟨y, hy⟩]
  exact g.1.symm_apply_apply y

theorem trace_conj (A B : U m) : (A * B * A⁻¹).val.trace = B.val.trace := by
  rw [Submonoid.coe_mul, trace_mul_comm, ← Submonoid.coe_mul, inv_mul_cancel_left]

theorem level (h : F.pre.IsWeil) (ρ : Weil F k →* U m) (c : Continuous ρ) {p : ℕ → Prop} (hp : ∀ᶠ n in atTop, p n) :
    ∃ n, p n ∧ ∀ u : Weil F k, F.pre.Kills (GeneralLinearForms.WeilForms.Lim.l n) u → ρ u = 1 := by
  obtain ⟨V, hV, s⟩ : GaussianFoundations.Galois.NoSmallSubgroups (Matrix.unitaryGroup (Fin m) ℂ) := by
    open scoped Matrix.Norms.Operator in
    exact GaussianFoundations.Galois.noSmallSubgroups_of_injective (Matrix.unitaryGroup (Fin m) ℂ).subtype continuous_subtype_val Subtype.val_injective
  have : ∀ n, ∃ u : Weil F k, F.pre.Kills (GeneralLinearForms.WeilForms.Lim.l n) u ∧ (ρ u ∈ V → ∀ u : Weil F k, F.pre.Kills (GeneralLinearForms.WeilForms.Lim.l n) u → ρ u ∈ V) := fun n => by
    by_cases a : ∀ u : Weil F k, F.pre.Kills (GeneralLinearForms.WeilForms.Lim.l n) u → ρ u ∈ V
    · exact ⟨1, ⟨one_mem _, (h.1.basic.2 _ _).one⟩, fun _ => a⟩
    · push Not at a
      exact a.imp fun u b => ⟨b.1, fun d => (b.2 d).elim⟩
  choose κ a b using this
  have t : Tendsto κ atTop (𝓝 1) := tendsto_subtype_rng.2 (GeneralLinearForms.WeilForms.Lim.tendsto_kills h a)
  obtain ⟨n, v, e⟩ := ((((c.tendsto' _ _ (map_one ρ)).comp t).eventually_mem hV).and hp).exists
  have A := h.1.basic.2 _ (GeneralLinearForms.WeilForms.Lim.l n)
  refine ⟨n, e, fun u k => Subgroup.mem_bot.1 (s (((F.pre.J (GeneralLinearForms.WeilForms.Lim.l n)).subgroupOf _).map ρ) ?_ ▸ ⟨u, A.mem_J.2 k, rfl⟩)⟩
  rintro _ ⟨u, k, rfl⟩
  exact b n v u (A.mem_J.1 k)

variable [NumberField k] {w w' : Weil F k}

theorem kills (h : F.pre.IsWeil) (S : Same w w') {K : Type} [Field K] [NumberField K] {j : K →+* Qb} (hw : w.1 ∈ F.pre.H j) : F.pre.Kills j (w'.1 * w.1⁻¹) := by
  let R : Fld := j.toRatAlgHom.fieldRange
  have : FiniteDimensional ℚ R := (AlgEquiv.ofInjectiveField j.toRatAlgHom).toLinearEquiv.finiteDimensional
  have : NumberField (k ⊔ R : Fld) := { to_finiteDimensional := IntermediateField.finiteDimensional_sup k R }
  have g : F.gal w ∈ Gal (k ⊔ R) := IntermediateField.fixingSubgroup_sup.ge ⟨w.2, (IntermediateField.mem_fixingSubgroup_iff _ _).2 (by
    rintro _ ⟨x, rfl⟩
    exact Pre.mem_H.1 hw x)⟩
  have a : w.1 ∈ F.pre.H (inc (k ⊔ R)) := mem_weil.2 g
  have a' : w'.1 ∈ F.pre.H (inc (k ⊔ R)) := mem_weil.2 (S.1 ▸ g)
  have A := h.1.basic.2 _ (inc (k ⊔ R))
  have e : F.pre.a (inc (k ⊔ R)) w.1 = F.pre.a (inc (k ⊔ R)) w'.1 := S.2 _ le_sup_left g
  exact h.1.basic.kills (i := inc (k ⊔ R)) (j.codRestrict (k ⊔ R : Fld) fun x => (le_sup_right : R ≤ k ⊔ R) ⟨x, rfl⟩)
    ⟨mul_mem a' (inv_mem a), by rw [A.mul _ a' _ (inv_mem a), A.inv a, e, mul_inv_cancel]⟩

theorem conjugate (h : F.pre.IsWeil) (S : Same w w') {N : Type} [Field N] [NumberField N] [IsGalois ℚ N] (i : N →+* Qb) :
    ∃ y ∈ F.pre.H i, ∃ κ, F.pre.Kills i κ ∧ w'.1 = κ * (y * w.1 * y⁻¹) := by
  obtain ⟨K, σ, o, g⟩ := GeneralLinearForms.WeilForms.Cls.fixed (F := F.pre) (i := i) w.1
  obtain ⟨cj, R⟩ := (GeneralLinearForms.WeilForms.s_rules GeneralLinearForms.WeilForms.s_ideles F.pre h.1 K _ i).2 _ σ o
  have A := h.1.basic.2 _ i
  obtain ⟨a, c, b⟩ := (R g).2 _ (kills h S o.mem)
  obtain ⟨y, hy, rfl⟩ := A.onto c
  have p := GeneralLinearForms.WeilForms.NormsAndConjugation.conj_mem o hy
  exact ⟨y, hy, w'.1 * w.1⁻¹ * (w.1 * y * w.1⁻¹) * y⁻¹, ⟨mul_mem (mul_mem a p) (inv_mem hy), by
    rw [A.mul _ (mul_mem a p) _ (inv_mem hy), A.mul _ a _ p, A.inv hy, b, cj y hy, div_mul_cancel, mul_inv_cancel]⟩, by group⟩
end Conj

open Conj in
theorem s_conj (_ : Inputs) : St_conj := fun F h k _ s E _ n m r c a w w' S => by
  have h := h.pre
  obtain ⟨N, ⟨⟨f, e⟩, eE⟩, kl⟩ := level h (r.comp inr) (c.comp (Continuous.prodMk_right 1))
    ((GaussianFoundations.Motives.Fields.NumberFieldEmbedding.eventually_factors (inc k)).and (eventually_all.2 fun i => GaussianFoundations.Motives.Fields.NumberFieldEmbedding.eventually_factors (inc (E i))))
  have mem {u : F.W} (hu : u ∈ F.pre.H (GeneralLinearForms.WeilForms.Lim.l N)) : F.gal u ∈ Gal k := mem_weil.1 (e ▸ Pre.H_le f hu)
  have triv (u : Weil F k) (hu : u.1 ∈ F.pre.H (GeneralLinearForms.WeilForms.Lim.l N)) (b) : permute k E n (toGal F k u) b = b := permute_eq _ (fun i g x => by
    obtain ⟨f, e⟩ := eE i
    obtain ⟨σ, t⟩ := Pre.exists_aut (K := ℚ) (i := GeneralLinearForms.WeilForms.Lim.l N) (j := (g : Qb →+* Qb).comp (GeneralLinearForms.WeilForms.Lim.l N)) (Subsingleton.elim ..)
    have : g x = GeneralLinearForms.WeilForms.Lim.l N (σ (f x)) := (congrArg g (RingHom.congr_fun e x).symm).trans (RingHom.congr_fun t (f x))
    rw [this]
    exact Pre.mem_H.1 hu _) b
  obtain ⟨y, hy, κ, hκ, q⟩ := conjugate h S (GeneralLinearForms.WeilForms.Lim.l N)
  let Y : Weil F k := ⟨y, mem hy⟩
  let K : Weil F k := ⟨κ, mem hκ.1⟩
  have : (⟨a, w'⟩ : Form F k E n) = inr K * (inr Y * ⟨a, w⟩ * inr Y⁻¹) := SemidirectProduct.ext (by
    show a = 1 * permute k E n (toGal F k K) (1 * permute k E n (toGal F k Y) a * 1)
    rw [mul_one, one_mul, one_mul, triv K hκ.1, triv Y hy]) (Subtype.ext q)
  rw [this, r.map_mul, show r (inr K) = 1 from kl K hκ, one_mul, r.map_mul, r.map_mul, MonoidHom.map_inv, r.map_inv, trace_conj]

end SectionsAndComplements.Close.WeilForm
