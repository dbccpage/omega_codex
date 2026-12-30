import Gln.Results.AllFields.WeilFormLifts.Steps
import Gln.Results.AllFields.WeilFormLifts.Eigenspaces
import Gln.Results.AllFields.Covers.Main
import Gln.Results.AllFields.NonUnitaryPairs.GrandRiemannHypothesis
import Gln.Results.AllFields.Lifts.AlongModels

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.Gr.Glob
open MainClauses.ArithmeticGeometry FunctorialLifts Lin
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)
open LocalLanglandsTheory (Datum)
open WeilDeligneTheory (WW ptV)
open Transfer (Grp)
open Transfer.Global (mem weilAt)
open AllSums (Rep Given mat)
open AllSums.Core (mat_coe)
open FunctorialOperations (characterAt)

variable {D : Datum} {pos : D.Z → ℝ} (g : Given D pos) {k : Fld} [NumberField k] {n : ℕ} {A : Isob k} {ρ : Rep D k n} {c : ℂ} {ν : Grp D k → ℂ}
include g

theorem loc_mem {p x σ} (h : σ ∈ WW k (D.prime p x)) (a) : D.loc p x σ a ∈ (Gal k).comap D.gal :=
  have B := Pairs.base g.2.2.1
  (mem B _).1 ((B.weil.inW _ _ _ _ _ _ _ (weilAt B h)).2 a)

theorem exists_sum (s : IsSemisimple ρ.toMonoidHom) : ∃ A, AllSums.IsParameter A ρ :=
  let ⟨e, he⟩ := ((g.2.2.2.2 k).2 n).sums
  let ⟨A, a⟩ := e.surjective (Quot.mk _ ⟨ρ, s⟩)
  ⟨A.1, (he A ⟨ρ, s⟩).1 a⟩

theorem sum_unique {B} (p : AllSums.IsParameter A ρ) (q : AllSums.IsParameter B ρ) : A = B :=
  let ⟨_, X⟩ := (g.2.2.2.2 k).1
  X.inj (funext fun z => (((X.iff n A ρ).1 p).2 z).trans (((X.iff n B ρ).1 q).2 z).symm)

theorem character (h : AllSums.IsParameter A ρ) {p x a σ} {z : Grp D k} (m : σ ∈ WW k (D.prime p x)) (e : z = D.loc p x σ a) : (ρ z).val.trace = characterAt A (D.prime p x) σ a := by
  rw [← mat_coe, e]
  exact g.2.1 D k n A ρ h p x a ((Pairs.base g.2.2.1).weil.max p x).1 σ m

theorem of_local (s : IsSemisimple ρ.toMonoidHom) (h : ∀ v p x, D.prime p x = (ptV k v).P → ∀ a (z : Grp D k), ∀ σ ∈ WW k (D.prime p x), z = D.loc p x σ a →
    (ρ z).val.trace = characterAt A (D.prime p x) σ a) : AllSums.IsParameter A ρ := by
  obtain ⟨B, p⟩ := exists_sum g s
  suffices e : B = A from e ▸ p
  refine FunctorialOperations.eq_of_characterAt fun v => ?_
  obtain ⟨q, y, e⟩ := (Pairs.base g.2.2.1).weil.onto _ (ptV k v).max
  suffices H : ∀ P, D.prime q y = P → ∀ σ ∈ WW k P, ∀ a, characterAt B P σ a = characterAt A P σ a from H _ e
  rintro _ rfl σ m a
  exact (character g p (z := ⟨_, loc_mem g m a⟩) m rfl).symm.trans (h v q y e a _ σ m rfl)

theorem isNorm_pos (c : ℂ) : IsNorm c fun z : Grp D k => exp (c * pos z) :=
  ⟨continuous_exp_mul c (g.2.2.2.1.cont.comp continuous_subtype_val), fun z z' => by simp only [Subgroup.coe_mul, g.2.2.2.1.add z z', ofReal_add, mul_add, exp_add],
    fun p x a _ σ m e => (congrArg (fun y => exp (c * pos y)) e).trans (g.2.2.2.1.finite k p x a c σ m)⟩

theorem norm_eq (h : IsNorm c ν) : ν = fun z : Grp D k => exp (c * pos z) := by
  have rep {ν : Grp D k → ℂ} (h : IsNorm c ν) : ∃ ρ : Rep D k 1, ∀ z, (ρ z).val.trace = ν z := by
    have e := ((Pairs.base g.2.2.1).weil.one ⟨2, Nat.prime_two⟩ 1).symm
    have ne : ν 1 ≠ 0 := ((h.2.2 _ _ _ 1 1 (one_mem _) e).trans ((isNorm_pos g c).2.2 _ _ _ 1 1 (one_mem _) e).symm).trans_ne (exp_ne_zero _)
    let χ : Grp D k →* ℂ := ⟨⟨ν, mul_left_cancel₀ ne (by rw [← h.2.1, mul_one, mul_one])⟩, h.2.1⟩
    exact ⟨⟨((scalar (Fin 1)).toMonoidHom.comp χ).toHomUnits, AllSums.continuous_of_val (continuous_scalar h.1)⟩, fun z => trace_fin_one _⟩
  obtain ⟨ρ, e⟩ := rep h
  obtain ⟨ρ', e'⟩ := rep (isNorm_pos g c)
  obtain ⟨A, p⟩ := exists_sum g (ρ := ρ) (AllSums.Chars.semisimple_one _)
  have q := of_local g (ρ := ρ') (AllSums.Chars.semisimple_one _) fun _ q x _ a z σ m j => by
    rw [← character g p m j, e, e', h.2.2 q x a z σ m j]
    exact (isNorm_pos g c).2.2 q x a z σ m j
  obtain ⟨_, X⟩ := (g.2.2.2.2 k).1
  funext z
  rw [← e, ← e', ← mat_coe, ← mat_coe, ← ((X.iff 1 A ρ).1 p).2, ((X.iff 1 A ρ').1 q).2]

omit [NumberField k] in
theorem exists_pos : ∃ z : Grp D k, pos z ≠ 0 := by
  let u : ℂˣ := .mk0 2 two_ne_zero
  refine ⟨⟨D.ι u, by rw [Subgroup.mem_comap, D.ι_gal]; exact one_mem _⟩, fun e => ?_⟩
  have := g.2.2.2.1.real 1 1 (some u)
  rw [inv_one, one_mul, one_mul, mul_one, show pos ((some u).elim D.j D.ι) = 0 from e] at this
  norm_num [AllSums.realWeilModulus, AutomorphicRepresentationsGL.chC, u] at this

theorem count_eq (p : AllSums.IsParameter A ρ) (h : IsNorm (-c) ν) : A.count (normPower k (-c)) = multiplicity ρ ν := by
  have O := globalCorrespondence.2.2 D g.2.2.1 k
  have B := Pairs.base g.2.2.1
  obtain ⟨s, d, x, r, -, -, j⟩ := g.2.2.2.1.decompose k n ρ p.1
  choose f q using fun i => AllSums.Core.exists_sum O (r i)
  obtain ⟨X, Y, a, b, e⟩ := AllSums.Core.iso_coe j
  rw [sum_unique g p (AllSums.s_local D pos g.2.2.2.1 k n s d x r f ρ q p.1 j), Multiset.count_sum', norm_eq g h]
  refine .symm ((finrank_iso a b e).trans ((finrank_blocks fun i (z : Grp D k) => exp (x i * pos z : ℝ) • Param.mat (r i) z).trans (Finset.sum_congr rfl fun i _ => ?_)))
  rw [← Growth.count_allPoles, Growth.count_twist, eig_smul, funext (Param.mat_coe (r i)),
    show (fun z : Grp D k => exp (-c * pos z - (x i * pos z : ℝ))) = fun z : Grp D k => exp (-(c + x i) * pos z) from funext fun z => by push_cast; ring_nf]
  by_cases t : ∃ t : ℝ, c + x i = t * I
  · obtain ⟨t, e⟩ := t
    obtain ⟨ν, h⟩ := Transfer.Global.exists_norm B (k := k) t
    rw [e, ← LFunctionPoles.count_poles, Transfer.Global.count_eq B (((O.bijection _).characters _ _).2.1 (q i)) (r := (r i).toMonoidHom) (Param.mat_coe (r i)) h,
      ← norm_eq g (ν := ν) ⟨h.1, ν.map_mul, h.2.2⟩]
    rfl
  · obtain ⟨z, ne⟩ := exists_pos g (k := k)
    rw [Growth.count_zero (q i).1 (not_exists.1 t), eig_bot (A := fun z => (r i z).val) (g := z) (r i z).2 fun e => t ⟨(c + x i).im, ?_⟩, finrank_bot]
    rw [norm_exp, Real.exp_eq_one_iff, re_mul_ofReal, mul_eq_zero_iff_right ne, neg_re, neg_eq_zero] at e
    conv_lhs => rw [← re_add_im (c + x i), e, ofReal_zero, zero_add]

omit g in
theorem _root_.SectionsAndComplements.Close.Gr.a_poles : A_poles := fun a ε rec L F _ _ D d cp k _ σ => by
  obtain ⟨pos, g⟩ := AllSums.given D d cp
  refine ⟨fun z => ⟨_, isNorm_pos g z, fun _ => norm_eq g⟩, fun m R χ ⟨ρ, e, A, h, p⟩ => ⟨?_, ?_, fun T τ ν i t j => ?_⟩⟩
  · rw [show R = ρ.toMonoidHom from DFunLike.coe_injective e.symm]
    exact ((AllSums.s_families.2 D pos g k a ε rec L F σ m).pairs ρ χ ⟨A, h, p⟩).2.2.1
  · obtain ⟨c, d, π, y, -, -, i, -⟩ := LiftsAlongModels.isobaric_univ L h
    obtain ⟨φ, q, -⟩ := id i.1
    obtain ⟨_, _, has, one⟩ := NonUnitaryPairs.lift σ L i fun j => (q j).2
    refine ⟨c, d, π, y, φ, _, i, fun j => (q j).2, NonUnitaryPairs.mixed L has (fun j => (one j).2.1) fun j => (one j).2.2.subset, fun z ν j => ?_⟩
    rw [← e, ← count_eq g p j, LiftsAlongModels.has_unique h has, Multiset.count_sum', Multiset.count_sum']
    exact Finset.sum_congr rfl fun _ _ => Growth.count_allPoles ..
  · rw [(LiftsAlongModels.poles_iff L h ((LiftsAlongModels.isobaric_zero L h).1 i) T).1 t, LFunctionPoles.count_poles, count_eq g p j, e]

end SectionsAndComplements.Close.Gr.Glob
