import Gln.ZilberPink.SiegelEffective.ThetaEquations.Statement
import Gln.ZilberPink.Siegel.Assembly
import Gln.ZilberPink.Siegel.AuxiliaryFunction.Basic

set_option autoImplicit false
namespace SiegelEffective.Q
open MvPolynomial SiegelZilberPink SiegelZilberPink.ScaleAuxiliaryFunction

theorem dehom (p1 : ScaleAuxiliaryFunction.P1) {ι : Type} [Fintype ι] {P : MvPolynomial (Option ι) ℤ} {b : ℕ} {B : ℝ} (p0 : P ≠ 0)
    (h : PS P b B) : ∃ (n : ℤ) (Q : MvPolynomial ι ℤ), Q ≠ 0 ∧ PS Q b (B * (b + 1) ^ b) ∧
      ∀ y : ι → ℂ, aeval y Q = aeval (fun o : Option ι => n * o.elim 1 y) P := by
  have e : ∀ (n : ℤ) (y : ι → ℂ), aeval y (aeval (fun o : Option ι => (C n * o.elim 1 X : MvPolynomial ι ℤ)) P) =
      aeval (fun o : Option ι => n * o.elim 1 y) P := fun n y => (comp_aeval_apply _ _ P).trans
    (congrArg (aeval · P) (funext fun o => by cases o <;> simp))
  by_contra! a
  refine p0 (eq_zero_of_eval_zero_at_prod_finset P (fun _ => Finset.Icc 1 (b + 1 : ℤ)) (fun i => by
    simpa using Nat.lt_succ_of_le ((degreeOf_le_totalDegree P i).trans (p1 _ P _ _ h).1)) fun x hx => ?_)
  obtain ⟨a1, a2⟩ := Finset.mem_Icc.1 (hx none)
  have a3 : (x none : ℂ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
  have a4 : |(x none : ℝ)| * 1 ≤ b + 1 := by
    rw [mul_one]
    exact_mod_cast abs_le.2 ⟨by omega, a2⟩
  have a5 := e (x none) fun i => x (some i) / x none
  rw [not_not.1 fun c => (a (x none) _ c ((h.comp (E := 1) (le_add_of_nonneg_left b.cast_nonneg) (Option.rec
    (((PS.C _).mul PS.one).mono (Nat.zero_le _) a4) fun i => ((PS.C _).mul (PS.X i)).mono le_rfl a4)).mono (one_mul b).le
      le_rfl)).elim fun y c => c (e _ y), map_zero] at a5
  exact Int.cast_eq_zero.1 ((comp_aeval_apply x (Algebra.ofId ℤ ℂ) P).trans (Eq.trans (congrArg (aeval · P)
    (funext fun o => by cases o <;> simp [mul_div_cancel₀ _ a3])) a5.symm))

theorem gen (l11 : SpecialDomainsAdmissible) (a2' : A2) (p2 : F.P2) (mo : MOD) (al : WeaklySpecialAlgebraicity) (ts : CMPointsDenseAlgebraic) {g M : ℕ}
    {𝒯 : Finset (Finset (LevelCharacteristic g M))} (lv : Lvl g M 𝒯) (g1 : GaloisMarkingExistsAtLevel g M) {c₀ : LevelCharacteristic g M}
    {τ : Pt g} (hτ : τ ∈ siegel g) (h0 : thetaNull₂ M τ c₀ ≠ 0) : ∃ p ∈ siegel g, thetaNull₂ M p c₀ ≠ 0 ∧
      (∃ j : AxSchanuelOnArc.UpperTriangleIndex g → LevelCharacteristic g M, AlgebraicIndependent ℚ (ratio M c₀ p ∘ j)) ∧ ∀ Q : MvPolynomial (LevelCharacteristic g M) F.Qb,
        aeval (ratio M c₀ p) Q = 0 → ∀ τ ∈ siegel g, thetaNull₂ M τ c₀ ≠ 0 → aeval (ratio M c₀ τ) Q = 0 := by
  classical
  obtain ⟨s1, s2⟩ := (ts g M _ lv g1).sub _ (ts g M _ lv g1).top
  obtain ⟨k1, k2⟩ := p2 _ _ _ _ _ (mo g M _ lv)
  obtain ⟨p, hp, ge⟩ := k1 _ F.Qb s1 ((Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h)
  have p0 : thetaNull₂ M p c₀ ≠ 0 := fun h => h0 ((ge hτ).2 (thetaNull₂ M · c₀) ⟨1, X c₀, isHomogeneous_X _ _, fun m => by
    rw [← map_X F.Qb.subtype, coeff_map]; exact Subtype.prop _, funext fun _ => (eval_X _).symm⟩ h)
  obtain ⟨q1, q2⟩ := (k2 s2 F.Qb (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed p hp).2 c₀ p0
  rw [← ge.antisymm (Set.sep_subset _ _)] at q1 q2
  obtain ⟨𝔰, a1, a2, a3⟩ : ∃ 𝔰, Adm 𝔰 p ∧ domain 𝔰 = siegel g ∧ md 𝔰 p = g * (g + 1) / 2 := by
    first | exact ((l11 g p).2.2.2 hp).2.2 | exact ((l11 g p).2.2.2.2 hp).2.2
  obtain ⟨b1, b2, -⟩ := (l11 g p).2.1 𝔰 a1
  have b3 := ((al g M _ lv).1 𝔰 p b1).2
  rw [← b2, a2, (a2' g M _ lv).2.2.2.2.2.1 _ s1.1, a3] at b3
  obtain ⟨j, hj⟩ := (q2 (Fintype.card (AxSchanuelOnArc.UpperTriangleIndex g))).1 (le_of_le_of_eq (by
    rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Nat.choose_two_right, Fintype.card_fin, mul_comm]
    rfl) b3.symm)
  refine ⟨p, hp, p0, ⟨j ∘ Fintype.equivFin _, (hj.restrictScalars (algebraMap ℚ F.Qb).injective).comp _ (Equiv.injective _)⟩,
    fun Q h τ a b => (eval_map _ _ Q).symm.trans (q1.ge (Ideal.subset_span ⟨fun m => ?_, (eval_map _ _ Q).trans h⟩) _
      ⟨τ, ⟨a, b⟩, rfl⟩)⟩
  rw [coeff_map]
  exact Subtype.prop _

theorem eqn_of (l11 : SpecialDomainsAdmissible) (a2' : A2) (p2 : F.P2) (mo : MOD) (al : WeaklySpecialAlgebraicity) (ts : CMPointsDenseAlgebraic) (p1 : ScaleAuxiliaryFunction.P1) : ThetaEquationsOfInputs :=
    fun eq cut g M b G lv c₀ => by
  by_cases h0 : ∃ τ ∈ siegel g, thetaNull₂ M τ c₀ ≠ 0
  swap
  · exact ⟨{1}, fun _ h => Finset.mem_singleton.1 h ▸ PS.one.mono (Nat.zero_le _) (one_le_pow₀ one_le_two),
      fun τ a b => absurd ⟨τ, a, b⟩ h0, fun x h => absurd (h 1 (Finset.mem_singleton_self _)) (by simp)⟩
  obtain ⟨τ, h1, h2⟩ := h0
  obtain ⟨p, a1, a2, ⟨j, a3⟩, a4⟩ := gen l11 a2' p2 mo al ts G.lvl G.gal h1 h2
  obtain ⟨𝓔₀, b1, b2⟩ := eq g M lv c₀
  have M0 : 8 * M ^ 2 ≠ 0 := by have := G.pos; positivity
  have hz : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
    rw [show (8 * M ^ 2 : ℂ) = (8 * M ^ 2 : ℕ) by simp, ex, ← Complex.exp_nat_mul, mul_left_comm,
      mul_one_div_cancel (Nat.cast_ne_zero.2 M0), mul_one, Complex.exp_two_pi_mul_I]
  have a := fun j => Le.atom (j := j) (le_refl b)
  have l := fun j n (h : n ≤ 65536) => Le.lit (j := j) (R := b) h
  have n1 := step0 G.big (((a 0).add (l 0 1 (by norm_num))).mono (by norm_num))
  have n2 := step0 G.big (((l 2 8 (by norm_num)).mul ((Le.atom G.le.1).pow (l 0 2 (by norm_num)))).mono (by norm_num))
  have n3 := (step0 G.big ((((l 1 2 (by norm_num)).pow (a 1)).mul (((a 0).add (l 0 1 (by norm_num))).pow (a 1))).mono
    (by norm_num))).trans Nat.lt_two_pow_self.le
  have n4 : E 5 (E 1 b) ≤ E 8 b := (E_E 5 1 b).trans_le (E_mono_left (by norm_num) b)
  have n5 := G.big.E 1
  have n6 := G.le.2
  generalize ex (1 / (8 * M ^ 2)) = ζ, E 1 b = R, E 8 b = R' at *
  obtain ⟨𝓔, c1, c2⟩ := cut (Option (LevelCharacteristic g M)) _ (fun o => o.elim ζ (ratio M c₀ p)) (some ∘ j) R n5 (by
    simp only [Fintype.card_option, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, ← two_mul]
    omega) a3 (by
    rintro (_ | c)
    · exact ⟨X none ^ (8 * M ^ 2) - 1, fun h => by simpa [zero_pow M0] using congrArg constantCoeff h,
        (((PS.X _).pow _).sub (PS.one.mono (Nat.zero_le _) le_rfl)).mono (by omega) (by
          rw [one_pow, one_add_one_eq_two]; exact le_self_pow₀ one_le_two (by omega)), by simp [hz]⟩
    obtain ⟨P, d1, d2, d3⟩ := G.rel0 fun o => o.elim c₀ fun o => o.elim c j
    obtain ⟨n, Q, e1, e2, e3⟩ := dehom p1 d1 d2
    refine ⟨Q, e1, e2.mono (by omega) (by exact_mod_cast n3), (e3 _).trans (Eq.trans (congrArg (aeval · P)
      (funext fun o => ?_)) (d3 p a1 (n / thetaNull₂ M p c₀)))⟩
    rcases o with _ | _ | i <;> simp [ratio, a2, div_mul_eq_mul_div, mul_div_assoc])
  obtain ⟨z, ez⟩ : ∃ z : F.Qb, algebraMap _ ℂ z = ζ :=
    ⟨⟨ζ, mem_algebraicClosure_iff.2 (.of_pow (Nat.pos_of_ne_zero M0) (hz ▸ isAlgebraic_one))⟩, rfl⟩
  have e : ∀ (x : LevelCharacteristic g M → ℂ) (P : MvPolynomial (Option (LevelCharacteristic g M)) ℤ), aeval (fun o : Option (LevelCharacteristic g M) => o.elim ζ x) P =
      aeval x (aeval (fun o : Option (LevelCharacteristic g M) => o.elim (C z) X) P) := fun x P => Eq.trans (congrArg (aeval · P)
    (funext (Option.rec ((aeval_C x z).trans ez).symm fun i => (aeval_X (R := F.Qb) x i).symm)))
      (comp_aeval_apply _ (aeval (R := F.Qb) x).toRingHom.toIntAlgHom P).symm
  exact ⟨𝓔, fun P h => (c1 P h).1.mono n4 (pow_le_pow_right₀ one_le_two n4), fun τ a b P h => (e _ P).trans (a4 _
    ((e _ P).symm.trans (c1 P h).2) τ a b), fun x h => b2 x fun P h' => c2 _ h P (b1 p a1 a2 P h')⟩

end SiegelEffective.Q
