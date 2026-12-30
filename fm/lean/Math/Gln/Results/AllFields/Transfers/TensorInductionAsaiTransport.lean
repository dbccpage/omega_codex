import Gln.Results.AllFields.LHomomorphisms.ChartLemmas

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix

noncomputable section
namespace SectionsAndComplements.Close.Gq.Prs
open MainClauses.ArithmeticGeometry
open System.Induce (ext ext_res ext_mul ext_of_notMem)

variable {H G E : Type} [Group H] [Group G] [Field E] {n m : ℕ} {res : H →* G} (ρ : H →* GL (Fin n) E)

theorem semisimple_twist {τ : H →* GL (Fin n) E} {c : H → E} (ne : ∀ g, c g ≠ 0) (h : ∀ g, (τ g).val = c g • (ρ g).val) : IsSemisimple τ ↔ IsSemisimple ρ := by
  simp only [IsSemisimple, h, smul_mulVec, Submodule.smul_mem_iff _ (ne _)]

section
variable [Fintype (G ⧸ res.range)] (e : (G ⧸ res.range → Fin n) ≃ Fin m) (inj : Function.Injective res)

def factors (u v : G ⧸ res.range → G) (g : G) : Matrix (Fin m) (Fin m) E :=
  Matrix.of fun i j => ∏ x, ext res ρ ((u x)⁻¹ * g * v (g⁻¹ • x)) (e.symm i x) (e.symm j (g⁻¹ • x))

include inj
theorem factors_mul (u : G ⧸ res.range → G) {v w : G ⧸ res.range → G} (hv : ∀ x, (v x : G ⧸ res.range) = x) (hw : ∀ x, (w x : G ⧸ res.range) = x) (g h : G) :
    factors ρ e u w g * factors ρ e w v h = factors ρ e u v (g * h) := by
  classical
  refine Matrix.ext fun i j => ?_
  have key (y : G ⧸ res.range) : ext res ρ ((u (g • y))⁻¹ * (g * h) * v (h⁻¹ • y)) = ext res ρ ((u (g • y))⁻¹ * g * w y) * ext res ρ ((w y)⁻¹ * h * v (h⁻¹ • y)) := by
    obtain ⟨s, hs⟩ := QuotientGroup.eq.1 ((hw y).trans ((congrArg (h • ·) (hv (h⁻¹ • y))).trans (smul_inv_smul h y)).symm)
    replace hs : res s = (w y)⁻¹ * h * v (h⁻¹ • y) := hs.trans (mul_assoc ..).symm
    rw [← hs, ext_res inj, ← ext_mul inj, hs]
    congr 1
    group
  have shift (f : G ⧸ res.range → E) : ∏ x, f x = ∏ y, f (g • y) := (Equiv.prod_comp (MulAction.toPerm g) f).symm
  rw [mul_apply, ← e.sum_comp]
  simp only [factors, of_apply, e.symm_apply_apply]
  rw [shift]
  simp only [_root_.mul_inv_rev, mul_smul, inv_smul_smul, key, mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [shift, Finset.prod_mul_distrib]
  simp only [inv_smul_smul]

theorem factors_one (w : G ⧸ res.range → G) : factors ρ e w w 1 = 1 := by
  refine Matrix.ext fun i j => ?_
  have one : ext res ρ 1 = 1 := by rw [← map_one res, ext_res inj, map_one, Units.val_one]
  simp only [factors, of_apply, inv_one, one_smul, mul_one, inv_mul_cancel, one, one_apply, Fintype.prod_boole, ← funext_iff, e.symm.injective.eq_iff]
end

variable {ρ} {H' G' : Type} [Group H'] [Group G'] {res' : H' →* G'} {τ : G →* GL (Fin m) E} {ε : ℤˣ}

theorem asaiInduced_move (inj : Function.Injective res) (fin : res.range.FiniteIndex) (α : H' ≃* H) (β : G' ≃* G) (c : ∀ s, β (res' s) = res (α s)) (h : LawsOfLifts.IsAsaiInduced res ε ρ τ) :
    ∃ τ' : G' →* GL (Fin m) E, LawsOfLifts.IsAsaiInduced res' ε (ρ.comp α.toMonoidHom) τ' ∧ ∃ T, ∀ g, τ' g = T * τ.comp β.toMonoidHom g * T⁻¹ := by
  obtain ⟨τ₀, ⟨e, he⟩, sign⟩ := h
  have := Fintype.ofFinite (G ⧸ res.range)
  have inj' : Function.Injective res' := fun a b k => α.injective (inj ((c a).symm.trans ((congrArg β k).trans (c b))))
  have mem (z) : z ∈ res'.range ↔ β z ∈ res.range :=
    ⟨fun ⟨s, k⟩ => ⟨α s, k ▸ (c s).symm⟩, fun ⟨s, k⟩ => ⟨α.symm s, β.injective (by rw [c, α.apply_symm_apply, k])⟩⟩
  have ex (z) : ext res ρ (β z) = ext res' (ρ.comp α.toMonoidHom) z := by
    by_cases k : z ∈ res'.range
    · obtain ⟨s, rfl⟩ := k
      rw [c, ext_res inj, ext_res inj']
      rfl
    · rw [ext_of_notMem k, ext_of_notMem (mt (mem z).2 k)]
  obtain ⟨q, hq⟩ : ∃ q : G' ⧸ res'.range ≃ G ⧸ res.range, ∀ g : G', q g = β g := ⟨Quotient.congr β.toEquiv fun a b =>
    QuotientGroup.leftRel_apply.trans (((mem _).trans (by rw [map_mul, map_inv]; rfl)).trans QuotientGroup.leftRel_apply.symm), fun _ => rfl⟩
  have act (g : G') (x) : (β g)⁻¹ • q x = q (g⁻¹ • x) := QuotientGroup.induction_on x fun z => by
    rw [MulAction.Quotient.smul_coe, hq, hq, smul_eq_mul, map_mul, map_inv]
    rfl
  let u (x : G ⧸ res.range) : G := β (q.symm x).out
  have hu (x) : (u x : G ⧸ res.range) = x := (hq _).symm.trans ((congrArg q (QuotientGroup.out_eq' (q.symm x))).trans (q.apply_symm_apply x))
  have ho (x : G ⧸ res.range) : (x.out : G ⧸ res.range) = x := QuotientGroup.out_eq' x
  have val (g) : (τ₀ g).val = factors ρ e Quotient.out Quotient.out g := Matrix.ext fun i j => by
    obtain ⟨p, rfl⟩ := e.surjective i
    obtain ⟨p', rfl⟩ := e.surjective j
    simp only [factors, of_apply, e.symm_apply_apply]
    exact (he g p p').trans (finprod_eq_prod_of_fintype _)
  let T : GL (Fin m) E := ⟨factors ρ e u Quotient.out 1, factors ρ e Quotient.out u 1,
    by rw [factors_mul ρ e inj _ hu ho, mul_one, factors_one ρ e inj], by rw [factors_mul ρ e inj _ ho hu, mul_one, factors_one ρ e inj]⟩
  refine ⟨(MulAut.conj T).toMonoidHom.comp (τ.comp β.toMonoidHom), ⟨(MulAut.conj T).toMonoidHom.comp (τ₀.comp β.toMonoidHom),
    ⟨(q.arrowCongr (.refl _)).trans e, fun g p p' => ?_⟩, fun g => ?_⟩, T, fun _ => rfl⟩
  · change (factors ρ e u Quotient.out 1 * (τ₀ (β g)).val * factors ρ e Quotient.out u 1) (e (p ∘ q.symm)) (e (p' ∘ q.symm)) =
      ∏ᶠ x, ext res' (ρ.comp α.toMonoidHom) (x.out⁻¹ * g * (g⁻¹ • x).out) (p x) (p' (g⁻¹ • x))
    have := Fintype.ofEquiv _ q.symm
    rw [val, factors_mul ρ e inj _ ho ho, factors_mul ρ e inj _ hu ho, one_mul, mul_one, finprod_eq_prod_of_fintype]
    simp only [factors, of_apply, e.symm_apply_apply, ← q.prod_comp, act, u, q.symm_apply_apply, Function.comp_apply, ← ex, map_mul, map_inv]
  · change T.val * (τ (β g)).val * T⁻¹.val = _ • (T.val * (τ₀ (β g)).val * T⁻¹.val)
    rw [sign, mul_smul_comm, smul_mul_assoc]
    by_cases k : g ∈ res'.range
    · rw [ite_eq_left k, ite_eq_left ((mem g).1 k)]
    · rw [ite_eq_right k, ite_eq_right (mt (mem g).2 k)]

end SectionsAndComplements.Close.Gq.Prs
