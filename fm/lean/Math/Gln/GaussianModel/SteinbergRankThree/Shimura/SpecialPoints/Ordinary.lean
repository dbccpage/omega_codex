import Gln.GaussianModel.SteinbergRankThree.Shimura.SpecialPoints.PairAction
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Places.CubicForm

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Motives Filter Topology Special Polynomial
open GaussianFoundations.Ideles (Place pnorm)

variable [Datum] {Z : Flow} {p : ℕ} [Fact p.Prime] {W : Weil Z} {y : CMPoint} {g : Gt}
  {H : Subgroup Z} {s : Split ℚ_[p]} {ι : Qbar →+* PadicAlgCl p} {x : Special}

def Special.matAt (x : Special) (s : Split ℚ_[p]) (h : Addrˣ) : Away x.prime →+* M3 ℚ_[p] :=
  s.mat.comp ((MulSemiringAction.toRingHom _ Addr (ConjAct.toConjAct h)).comp x.away)

theorem Special.matAt_apply (h u) : x.matAt s h u = s.mat (h * x.away u * h⁻¹.1) := rfl
theorem Special.matAt_algebraMap (h a) : x.matAt s h (algebraMap x.F _ a) = s.mat (h * addr (x.incl a) * h⁻¹.1) := by simp [matAt_apply]

@[fun_prop] theorem Special.continuous_matAt (h) : Continuous (x.matAt s h) :=
  s.continuous_mat.comp ((continuous_const.mul x.continuous_away).mul continuous_const)

theorem Special.exists_padic {h : Addrˣ} (o : ∀ a, Commute (x.matAt s h (algebraMap x.F _ a)) (Matrix.single 0 0 1)) : ∃ j : x.F →+* ℚ_[p],
    (∀ a, j a = x.matAt s h (algebraMap x.F _ a) 0 0) ∧ ∀ c, s.gl (firstGL c) * h = h * x.idele (padicIdele j c) := by
  have o (u) : Commute (x.matAt s h u) (Matrix.single 0 0 1) := x.denseRange_algebraMap.induction_on u (isClosed_eq (by fun_prop) (by fun_prop)) o
  obtain ⟨j, e⟩ : ∃ j : x.F →+* ℚ_[p], ∀ a, j a = x.matAt s h (algebraMap x.F _ a) 0 0 :=
    ⟨⟨⟨⟨fun a => x.matAt s h (algebraMap x.F _ a) 0 0, by simp⟩, by simp [mul_corner (o _)]⟩, by simp, by simp⟩, fun _ => rfl⟩
  have n : padicPlace j ≠ x.prime := fun e => Nat.Prime.not_prime_pow (x := ℓ) (n := 3) (by simp) (by
    rw [← x.pnorm_prime, ← e, pnorm_padicPlace]; exact Fact.out)
  have v (u) : x.matAt s h u 0 0 = padicEquiv j (Away.fin _ n u) := x.denseRange_algebraMap.induction_on u
    (isClosed_eq ((continuous_matAt h).matrix_elem 0 0) ((isometry_padicEquiv j).continuous.comp (by fun_prop))) fun a => by
      rw [Away.fin_algebraMap, padicEquiv_algebraMap, e]
  obtain ⟨i, k⟩ := x.exists_away_eq (y := h⁻¹.1 * s.single (Matrix.single 0 0 1) * h) fun a => by
    have := congrArg (h⁻¹.1 * s.single · * h) (o (algebraMap x.F _ a)).eq.symm
    simp only [matAt_algebraMap, ← s.single_mul, ← s.mul_single] at this
    simpa [commute_iff_eq, mul_assoc] using this
  have one : Away.fin _ n i = 1 := (padicEquiv j).injective (by rw [← v, matAt_apply, k]; simp [mul_assoc, s.mat_single])
  refine ⟨j, e, fun c => Units.ext ?_⟩
  obtain ⟨u, t⟩ : ∃ u, Away.proj x.prime (padicIdele j c) - 1 = u := ⟨_, rfl⟩
  have a : u * i = u := by
    subst t
    refine Away.ext (by simp [← Away.inf_apply]) fun w m => ?_
    simp only [← Away.fin_apply m]
    obtain rfl | z := eq_or_ne w (padicPlace j)
    · simp [one]
    · simp [ev_padicIdele_ne j z]
  have b : x.matAt s h u 0 0 = c - 1 := by simp [v, ← t, ← padicEv_apply]
  have d : (firstGL c).1 - 1 = x.matAt s h u * Matrix.single 0 0 1 := by
    rw [mul_single_eq (o u), b]; ext i j; fin_cases i <;> fin_cases j <;> simp [firstGL]
  rw [Units.val_mul, Units.val_mul, s.val_gl, d, matAt_apply, ← s.mul_single, val_idele, sub_eq_iff_eq_add'.1 t]
  conv_rhs => rw [← a]
  simp [k, mul_add, add_mul, mul_assoc]

namespace CMPoint

theorem ordinary_iff : (g • x.point).Ordinary ι s ↔ ∀ a,
    let m := s.mat (g.1.1 * addr (x.incl a) * g.1⁻¹.1)
    Commute m (Matrix.single 0 0 1) ∧ ι (x.emb a) = algebraMap ℚ_[p] _ (m 0 0) := by
  refine ⟨fun ⟨b, y, e, h⟩ a => ?_, fun h => ⟨g, x, rfl, h⟩⟩
  obtain ⟨γ, rfl, rfl⟩ := eq_iff.1 e.symm
  have : (unitAddr γ)⁻¹.1 = addr γ⁻¹.1 := rfl
  simpa [mul_assoc, this] using h (x.conj γ a)

theorem Ordinary.smul (o : y.Ordinary ι s) (c : Commute (s.mat g.1.1) (Matrix.single 0 0 1)) : (g • y).Ordinary ι s := by
  obtain ⟨b, x, rfl, h⟩ := o
  refine ⟨g * b, x, mul_smul .., fun a => ?_⟩
  obtain ⟨k, e⟩ := h a
  have d : Commute (s.mat g.1⁻¹.1) (Matrix.single 0 0 1) := Commute.units_inv_left (u := s.glAt g) c
  rw [show s.mat ((g * b).1.1 * addr (x.incl a) * (g * b).1⁻¹.1) = s.mat g.1.1 * s.mat (b.1.1 * addr (x.incl a) * b.1⁻¹.1) * s.mat g.1⁻¹.1 by
    simp [mul_assoc]]
  refine ⟨(c.mul_left k).mul_left d, ?_⟩
  rw [e, corner_mul d, mul_corner c, mul_right_comm (s.mat g.1.1 0 0), ← mul_corner c, ← map_mul, Units.mul_inv]; simp

theorem ordinary_of_generator {a} (n : x.incl a ∉ (⊥ : Subalgebra E D)) (c : Commute (s.mat (g.1.1 * addr (x.incl a) * g.1⁻¹.1)) (Matrix.single 0 0 1))
    (e : ∀ a, ι (embE a) = algebraMap ℚ_[p] _ (s.val (algebraMap E Scal a)))
    (v : ι (x.emb a) = algebraMap ℚ_[p] _ (s.mat (g.1.1 * addr (x.incl a) * g.1⁻¹.1) 0 0)) : (g • x.point).Ordinary ι s := by
  refine ordinary_iff.2 fun b => ?_
  simp only [← matAt_algebraMap] at c v ⊢
  induction (x.adjoin_eq_top n).ge (Algebra.mem_top (x := b)) using Algebra.adjoin_induction with
  | mem _ h => cases h; exact ⟨c, v⟩
  | algebraMap r =>
    rw [matAt_algebraMap, AlgHom.commutes, Alg.of_algebraMap, ← Algebra.commutes, Units.mul_inv_cancel_right, s.mat_algebraMap]
    exact ⟨Algebra.commutes .., by simp [e, Matrix.algebraMap_matrix_apply]⟩
  | add _ _ _ _ a b => simpa [a.2, b.2] using a.1.add_left b.1
  | mul _ _ _ _ a b => simpa [a.2, b.2, mul_corner a.1] using a.1.mul_left b.1

theorem existsUnique_ordinary {𝒟 : W.Local p H} (e : 𝒟.Selects s) {δ : D} (i : Inert δ)
    (c : Commute (s.mat (g.1.1 * addr δ * g.1⁻¹.1)) (Matrix.single 0 0 1)) : ∃! x : Special, δ ∈ x.pt.field ∧ (g • x.point).Ordinary 𝒟.emb s := by
  obtain ⟨β, v, r⟩ := exists_root_eq 𝒟.emb embE (monic_poly δ).ne_zero (c := algebraMap ℚ_[p] _ (s.mat (g.1.1 * addr δ * g.1⁻¹.1) 0 0)) (by
    rw [show 𝒟.emb.comp embE = (algebraMap ℚ_[p] _).comp (s.val.comp (algebraMap E Scal)) from RingHom.ext e, ← hom_eval₂, _root_.map_eq_zero,
      ← det_eq_eval₂ (s.mat.comp (MulSemiringAction.toRingHom _ Addr (ConjAct.toConjAct g.1))) s.val fun r =>
        show s.mat (g.1.1 * _ * g.1⁻¹.1) = _ by rw [← Algebra.commutes, Units.mul_inv_cancel_right, s.mat_algebraMap]]
    show (_ - s.mat (g.1.1 * addr δ * g.1⁻¹.1)).det = 0
    generalize s.mat (g.1.1 * addr δ * g.1⁻¹.1) = m at c
    simp [Matrix.det_fin_three, commute_single_iff.1 c])
  obtain ⟨x, ⟨a, rfl, rfl⟩, u⟩ := i.existsUnique_special r
  refine ⟨x, ⟨x.incl_mem a, ordinary_of_generator i.1 c e v⟩, fun y ⟨m, o⟩ => u y ?_⟩
  exact (y.exists_incl m).imp fun b k => ⟨k, 𝒟.emb.injective (by rw [(ordinary_iff.1 o b).2, k, v])⟩

theorem exists_ordinary {𝒟 : W.Local p H} (e : 𝒟.Selects s) : ∃ y, Ordinary 𝒟.emb s y := by
  obtain ⟨δ, i, l⟩ := s.exists_inert (V := {m | ‖m.det‖ < ‖m.trace‖ ^ 3}) (isOpen_lt (by fun_prop) (by fun_prop))
    ⟨Matrix.single 0 0 1, by simp [Matrix.det_fin_three]⟩
  obtain ⟨c, r⟩ : ∃ c : ℚ_[p], (c • 1 - s.mat (addr δ)).det = 0 := by
    generalize s.mat (addr δ) = m at l
    by_contra! n
    exact l.out.not_ge (by
      simpa using Places.hensel_norm_cube_le_of_cubic_rootless (b := -m.trace) (c := m.adjugate.trace) (d := -m.det) fun t h => n t (by rw [det_sub, ← h]; ring))
  obtain ⟨g, k⟩ := exists_block r (trace_eq_eval₂ _ _ s.mat_algebraMap δ c ▸ derivative_ne_zero i.1 (det_eq_eval₂ _ _ s.mat_algebraMap δ c ▸ r))
  obtain ⟨x, ⟨-, o⟩, -⟩ := existsUnique_ordinary (g := G.toGt (s.sl g)) e i (by
    have := ((Commute.one_left _).smul_left c).sub_left k
    rw [mul_sub, sub_mul, mul_smul_one, smul_mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
      sub_sub_cancel] at this
    rwa [G.val_toGt, s.val_sl, ← map_inv, map_mul, map_mul, s.mat_gl, s.mat_gl])
  exact ⟨_, o⟩

end CMPoint

namespace Weil

theorem Local.moves (𝒟 : W.Local p H) (o : y.Ordinary 𝒟.emb s) (z) : W.Moves (𝒟.pair s z) y y := by
  obtain ⟨g, x, e, o⟩ := o
  simp only [← matAt_algebraMap] at o
  obtain ⟨j, a, b⟩ := exists_padic fun a => (o a).1
  exact ⟨x, g, g, _, e, e, 𝒟.artin (j := j) (fun c => a c ▸ (o c).2) z, b _⟩

theorem Local.Selects.pair_mem {𝒟 : W.Local p H} (e : 𝒟.Selects s) (z) : 𝒟.pair s z ∈ W.pairs :=
  (CMPoint.exists_ordinary e).elim fun _ o => (𝒟.moves o z).mem_pairs

theorem eventually_selects : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] {Z : Flow} {W : Weil Z} {H} (𝒟 : W.Local p H), (∃ v : Place E, pnorm v = p) →
    ∃ (v : Place E) (s : Split ℚ_[p]), pnorm v = p ∧ s.IsAt v ∧ s.Integral ∧ 𝒟.Selects s := by
  filter_upwards [(eventually_cofinite.1 eventually_split_padic).eventually_all.2 fun v _ => eventually_ne_atTop (pnorm v)] with p h _ Z W H 𝒟 ⟨v, e⟩
  have h (v) (e : pnorm v = p) := not_not.1 (fun n => h v n e.symm) p e
  obtain ⟨j, k⟩ : ∃ j : E →+* ℚ_[p], ∀ a, algebraMap ℚ_[p] _ (j a) = 𝒟.emb (embE a) := by
    obtain ⟨s, -⟩ := h v e
    let j := s.val.comp (algebraMap E Scal)
    let := ((algebraMap ℚ_[p] (PadicAlgCl p)).comp j).toAlgebra
    let f := (𝒟.emb.comp embE).toRatAlgHom
    exact ⟨j.comp (f.restrictNormal E).toRingHom, f.restrictNormal_commutes E⟩
  obtain ⟨s, a, i⟩ := h _ (pnorm_padicPlace j)
  refine ⟨_, s, pnorm_padicPlace j, a, i, fun b => ?_⟩
  have n (b) : ‖s.val (algebraMap E Scal b)‖ = ‖j b‖ := by
    have n : padicPlace j ≠ lam := fun e => by have := a 1; rw [e] at this; simp at this
    rw [a, ← Away.fin_apply n, Away.fin_algebraMap, ← norm_padicEquiv, padicEquiv_algebraMap]
  have (t : ℚ_[p]) : ‖s.val (algebraMap E Scal b) - t‖ = ‖j b - t‖ :=
    (Padic.denseRange_ratCast p).induction_on t (isClosed_eq (by fun_prop) (by fun_prop)) fun q => by
      simpa only [← s.val.comp_apply, map_sub, map_ratCast] using n (b - q)
  rw [← k, show s.val (algebraMap E Scal b) = j b by simpa [sub_eq_zero] using this (j b)]

end Weil
end SteinbergRankThree
