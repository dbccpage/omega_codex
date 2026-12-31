import Gln.GaussianModel.SteinbergForms.Statement.Algebra
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Defs
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Places.FiniteCompletion
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.AdmissibleAlgebras.CyclicPresentation
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.FullAdeles

namespace SteinbergForms
open NumberField Hasse Module
open GaussianFoundations.Ideles (Place)
open Cyclic (param param_ne_zero)

namespace Hasse
variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B]

theorem exists_ringHom_mat_norm_le_one (i) (h : IsNormAt M (lam i) (param B)) : ∃ ρ : B →+* Mat ℚ_[ℓ], (∀ a, ρ (algebraMap F B a) = algebraMap ℚ_[ℓ] _ (embL i a)) ∧
    ∀ x, IsIntegral ℤ x → ∀ j k, ‖ρ (ofM x) j k‖ ≤ 1 := by
  obtain ⟨ρ, c⟩ : ∃ ρ : B →+* Mat ℚ_[ℓ], ∀ a, ρ (algebraMap F B a) = algebraMap ℚ_[ℓ] _ (embL i a) :=
    let := (embL i).toAlgebra
    have ⟨ρ⟩ := splits_iff.2 (h.map (AlgEquiv.ofRingEquiv (R := F) (SteinbergRankThree.completionEquiv_algebraMap (embL i) (norm_embL i))).toAlgHom)
    ⟨ρ.toRingHom, ρ.commutes⟩
  let f := (ρ.comp ofM.toRingHom).comp (algebraMap (𝓞 M) M)
  let A := Submodule.span ℤ_[ℓ] (.range f)
  have l : A * A ≤ A := (Submodule.span_mul_span ..).trans_le (Submodule.span_mono (Set.mul_subset_iff.2 fun _ a _ b => f.range.mul_mem a b))
  have := continuousSMul_of_algebraMap ℤ_[ℓ] ℚ_[ℓ] continuous_subtype_val
  obtain ⟨g, k⟩ := exists_conj_integral (Submodule.isCompact_of_fg (N := A) (Submodule.FG.span (Submodule.fg_range f.toIntAlgHom.toLinearMap)))
    (Submodule.mul_le.1 l)
  refine ⟨(MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct g)).comp ρ, fun a => ?_, fun x i => k _ (Submodule.subset_span ⟨⟨x, i⟩, rfl⟩)⟩
  show g.1 * ρ _ * g⁻¹.1 = _
  rw [c, ← Algebra.commutes, Units.mul_inv_cancel_right]

theorem datum_induction {P : ∀ (_ : ℕ) (F : Type) [Field F] [NumberField F] (D : Type) [DivisionRing D] [Algebra F D], Prop}
    (datum : ∀ d : Datum, P (@n d.toBase) (@F d.toBase) d.D) (deg : 2 < finrank ℚ F) (w : Place F) (mem : (ℓ : 𝓞 F) ∈ w.asIdeal) (pair : lam = ![w, bar F • w])
    (a : F) (par : param B = a) (zero : ord w a = -1) (ram : ∀ v : Place F, (ℓ : 𝓞 F) ∈ v.asIdeal → ord v a = -1 ∨ ord v a = 1)
    (opp : ∀ v : Place F, (ℓ : 𝓞 F) ∈ v.asIdeal → ord (bar F • v) a = -ord v a) : P n F B := by
  subst par
  classical
  obtain ⟨rfl, conj⟩ : w = lam 0 ∧ bar F • w = lam 1 := by simp [pair]
  have mem' : (ℓ : 𝓞 F) ∈ (lam 1).asIdeal := conj ▸ nat_mem_smul.2 mem
  have one : ord (lam 1) (param B) = 1 := by rw [← conj, opp _ mem, zero]; rfl
  obtain ⟨τ, ne, third⟩ : ∃ τ : Gal(F/ℚ), τ ≠ 1 ∧ ord (τ • lam 1) (param B) = 1 := by
    obtain ⟨τ, -, n⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {1, (bar F)⁻¹}) (t := .univ)
      (Finset.card_le_two.trans_lt (by rwa [Finset.card_univ, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]))
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at n
    have m := (nat_mem_smul (τ := τ)).2 mem'
    exact (ram _ m).elim (fun e => ⟨bar F * τ, mt eq_inv_of_mul_eq_one_right n.2, by rw [mul_smul, opp _ m, e]; rfl⟩) (⟨τ, n.1, ·⟩)
  obtain ⟨b, b0, b1, rest⟩ := have := generates.isCyclic
    exists_quotient M (bar F) (isFrobenius.smul_ne mem bar_ne_one) (Fact.out : ℓ.Prime).ne_zero
  rw [conj] at b1 rest
  have z : b ≠ 0 := by rintro rfl; simp at b0
  have add (v) := ord_mul (v := v) (param_ne_zero (B := B)) z
  have sp : ∀ i, IsNormAt M (lam i) (param B * b) := Fin.forall_fin_two.2
    ⟨(isFrobenius.isNormAt_iff mem generates).2 (by simp [add, zero, b0]), (isFrobenius.isNormAt_iff mem' generates).2 (by simp [add, one, b1])⟩
  have m := (nat_mem_smul (τ := τ)).2 mem'
  obtain ⟨B', _, _, _, e⟩ := exists_cyclic (a := param B * b) (fun v => by
    obtain rfl | x := eq_or_ne v (lam 0); exact .inl (sp 0)
    obtain rfl | y := eq_or_ne v (lam 1); exact .inl (sp 1)
    exact (Cyclic.split_or (B := B) v).imp (fun h => (splits_iff.1 h).mul (rest v x y).1) fun ⟨m, _⟩ => ⟨m, by simpa [add, (rest v x y).2 m] using ram v m⟩) m
    (by rw [add, third, (rest _ (fun e => by rw [e] at third; omega) (isFrobenius.smul_ne mem' ne)).2 m]; rfl)
  choose ρ c int using fun i => exists_ringHom_mat_norm_le_one (B := B') i (e ▸ sp i)
  obtain ⟨agree, k⟩ := exists_agree (B := B) (B' := B') (R := Away lams) <| isNorm_away.2 fun v n => by
    rw [e, div_mul_cancel_left₀ param_ne_zero]
    exact (rest v (ne_of_mem_of_not_mem (lam_mem 0) n).symm (ne_of_mem_of_not_mem (lam_mem 1) n).symm).1.inv
  exact datum
    { D := B, D' := B', matL := ρ, matL_algebraMap := c, norm_matL_ofM i _ := int i _, agree, agree_ofM := k
      norm_param_zero := (norm_embL ..).trans ((isFrobenius.norm_eq_iff mem).1.2 zero)
      norm_param_one := (norm_embL ..).trans ((isFrobenius.norm_eq_iff mem').2.2 one)
      norm_param v m := (ram v m).imp (isFrobenius.norm_eq_iff m).1.2 (isFrobenius.norm_eq_iff m).2.2
      exists_third := ⟨(embL 1).comp τ⁻¹.toRingHom, fun e => ne (inv_eq_one.1 (AlgEquiv.ext fun x => (embL 1).injective congr($e x))), (norm_embL ..).trans <| by
        have := Hasse.norm_smul (v := τ • lam 1) (a := param B) τ⁻¹
        rw [inv_smul_smul] at this; exact this.trans ((isFrobenius.norm_eq_iff m).2.2 third)⟩ }

end Hasse

@[elab_as_elim] theorem Statement.Admissible.induction
    {P : ∀ (_ : ℕ) (F : Type) [Field F] [NumberField F] (D : Type) [DivisionRing D] [Algebra F D], Prop} (datum : ∀ [Datum], P n F D)
    {n : ℕ} {F : Type} [Field F] [NumberField F] {D : Type} [DivisionRing D] [Algebra F D] (h : Admissible n F D) : P n F D := by
  obtain ⟨l, _, d, _, _, imag, deg, p, ⟨Q⟩⟩ := h
  obtain ⟨prime, M, ι, r, σ, o, fr, j, a, mul, pow, ram, opp, split⟩ := Q
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have := Fact.mk prime
  replace ram v h : ord v a = -1 ∨ ord v a = 1 := (ram v h).imp (by simp [ord, ·]) (by simp [ord, ·])
  have z : a ≠ 0 := fun z => by simpa [z] using ram _ (exists_over F p).choose_spec
  replace opp (v : Place F) (h : (p : 𝓞 F) ∈ v.asIdeal) : ord (bar F • v) a = -ord v a := by
    have : ord v (a * bar F a) = 0 := congrArg (-WithZero.log ·) (opp v h)
    rw [ord_mul z (by simpa), ord_bar] at this; omega
  obtain ⟨v, h, e⟩ : ∃ v : Place F, (p : 𝓞 F) ∈ v.asIdeal ∧ ord v a = -1 :=
    have ⟨v, h⟩ := exists_over F p
    (ram v h).elim (⟨v, h, ·⟩) fun e => ⟨bar F • v, nat_mem_smul.2 h, e ▸ opp v h⟩
  let b := InertField.base ⟨M, σ, ⟨r, o⟩, fr⟩ (Nat.le_of_succ_le_succ l) imag h
  let Q : Pres σ (m + 1) a D := ⟨ι, j, mul, pow⟩
  let := @Pres.cyclic b D _ ‹_› a Q z d fun v => or_iff_not_imp_right.2 fun k =>
    Q.isNorm ⟨r, o⟩ z ((split v fun h => k ⟨h, ram v h⟩).some.nonempty_algHom d).some
  exact @datum_induction b D _ ‹_› this P @datum deg v h rfl a rfl e ram opp

end SteinbergForms
