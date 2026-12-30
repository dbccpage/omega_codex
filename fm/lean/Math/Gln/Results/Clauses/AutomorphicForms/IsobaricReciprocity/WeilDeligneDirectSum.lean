import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.Steps
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.InductionAndRestriction
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.UnramifiedAwayFromEll

set_option autoImplicit false

open NumberField IsDedekindDomain Matrix FontaineMazurTheory.Automorphy.CMFields IsNilpotent

namespace MainClauses.ArithmeticGeometry.IsobaricReciprocityDirectSums

namespace SemiAway

section ring

variable {A B : Type} [Ring A] [Module ℚ A] [Ring B] [Module ℚ B]

theorem commute_exp {e X : A} (h : Commute e X) : Commute e (exp X) :=
  Commute.sum_right _ _ _ fun i _ => (h.pow_right i).smul_right _

theorem exp_nsmul {X : A} (nil : IsNilpotent X) (m : ℕ) : exp (m • X) = exp X ^ m := by
  induction m with
  | zero => rw [zero_smul, exp_zero, pow_zero]
  | succ m ih => rw [succ_nsmul, exp_add_of_commute ((Commute.refl X).smul_left m) (nil.smul m) nil, ih, _root_.pow_succ]

theorem commute_of_exp {e X : A} (nil : IsNilpotent X) (h : Commute e (exp X)) : Commute e X := by
  obtain ⟨k, hk⟩ := id nil
  have hk' : X ^ (k + 2) = 0 := by rw [pow_add, hk, zero_mul]
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_)
  let ψ : A →+ ℚ := φ.toAddMonoidHom.comp (AddMonoidHom.mulLeft e - AddMonoidHom.mulRight e)
  have hψ (y : A) : ψ y = φ (e * y - y * e) := rfl
  have zero : (∑ i ∈ Finset.range (k + 2), Polynomial.monomial i ((i.factorial : ℚ)⁻¹ * ψ (X ^ i))) = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (m : ℚ)) Nat.cast_injective fun m => ?_)
    have a : ψ (exp (m • X)) = 0 := by rw [exp_nsmul nil, hψ, (h.pow_right m).eq, sub_self, map_zero]
    rw [exp_eq_sum (k := k + 2) (by rw [smul_pow, hk', smul_zero]), map_sum] at a
    show Polynomial.eval _ _ = 0
    rw [Polynomial.eval_finsetSum, ← a]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_monomial, map_rat_smul, smul_pow, map_nsmul, smul_eq_mul, nsmul_eq_mul, Nat.cast_pow]
    ring
  have one := congrArg (Polynomial.coeff · 1) zero
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, Polynomial.coeff_zero,
    show 1 < k + 2 by omega, if_true] at one
  rw [← hψ]
  simpa using one

theorem map_exp_of_pow (f : A →+ B) {X : A} {Y : B} (nil : IsNilpotent X) (h : ∀ j : ℕ, f (X ^ j) = Y ^ j) : f (exp X) = exp Y := by
  obtain ⟨k, hk⟩ := nil
  rw [exp_eq_sum hk, exp_eq_sum (k := k) (by rw [← h, hk, map_zero]), map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_rat_smul, h]

end ring

section split

variable {E : Type} [Field E] {r k : ℕ} {n : Fin k → ℕ} (D : Split E r n)

def cut (i : Fin k) : Matrix (Fin r) (Fin r) E →ₗ[E] Matrix (Fin (n i)) (Fin (n i)) E where
  toFun M := D.p i * M * D.s i
  map_add' M M' := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem cut_apply (i : Fin k) (M : Matrix (Fin r) (Fin r) E) : cut D i M = D.p i * M * D.s i := rfl

theorem cut_one (i : Fin k) : cut D i 1 = 1 := by rw [cut_apply, Matrix.mul_one, D.one]

variable {D} {M : Matrix (Fin r) (Fin r) E} {Ms : ∀ i, Matrix (Fin (n i)) (Fin (n i)) E}

theorem commute_of_on (h : D.IsMatrixDirectSum M Ms) (i : Fin k) : Commute (D.s i * D.p i) M := by
  show D.s i * D.p i * M = M * (D.s i * D.p i)
  rw [Matrix.mul_assoc, (h i).1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (h i).2]

theorem eq_of_on (h : D.IsMatrixDirectSum M Ms) (i : Fin k) : Ms i = cut D i M := by
  rw [cut_apply, (h i).1, Matrix.mul_assoc, D.one, Matrix.mul_one]

theorem left_of_commute {i : Fin k} (h : Commute (D.s i * D.p i) M) : D.p i * M = cut D i M * D.p i := by
  rw [cut_apply, Matrix.mul_assoc, Matrix.mul_assoc, ← h.eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, D.one, Matrix.one_mul]

theorem on_of_commute (h : ∀ i, Commute (D.s i * D.p i) M) : D.IsMatrixDirectSum M fun i => cut D i M := fun i =>
  ⟨left_of_commute (h i), by
    show M * D.s i = D.s i * (D.p i * M * D.s i)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (h i).eq, Matrix.mul_assoc, Matrix.mul_assoc, D.one, Matrix.mul_one]⟩

theorem cut_mul {i : Fin k} (h : Commute (D.s i * D.p i) M) (M' : Matrix (Fin r) (Fin r) E) :
    cut D i (M * M') = cut D i M * cut D i M' := by
  rw [cut_apply D i (M * M'), cut_apply D i M', ← Matrix.mul_assoc, left_of_commute h, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc]

theorem cut_pow {i : Fin k} (h : Commute (D.s i * D.p i) M) (j : ℕ) : cut D i (M ^ j) = cut D i M ^ j := by
  induction j with
  | zero => rw [pow_zero, pow_zero, cut_one]
  | succ j ih => rw [pow_succ', pow_succ', cut_mul h, ih]

noncomputable def part {x : WeilDeligneTheory.Pt} (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P E r) (i : Fin k) (hN : Commute (D.s i * D.p i) V.N)
    (hρ : ∀ w, Commute (D.s i * D.p i) (V.ρ w)) : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P E (n i) where
  ρ :=
    { toFun w := cut D i (V.ρ w)
      map_one' := by rw [map_one, cut_one]
      map_mul' a b := by rw [map_mul, cut_mul (hρ a)] }
  N := cut D i V.N
  smooth := V.smooth.imp fun _ h => ⟨h.1, fun g a b => by
    show cut D i (V.ρ g) = 1
    rw [h.2 g a b, cut_one]⟩
  nil := V.nil.imp fun j h => by rw [← cut_pow hN, h, map_zero]
  rel w := by
    show cut D i (V.ρ w) * cut D i V.N = _ • (cut D i V.N * cut D i (V.ρ w))
    rw [← cut_mul (hρ w), ← cut_mul hN, V.rel, map_smul]

end split

theorem away {x : WeilDeligneTheory.Pt} {ℓ r k : ℕ} [Fact ℓ.Prime] {n : Fin k → ℕ} (D : Split (PadicAlgCl ℓ) r n)
    {ρ : CharactersWithLocalConditions.G → WeilDeligneTheory.Mat r (PadicAlgCl ℓ)} {ρs : ∀ i, CharactersWithLocalConditions.G → WeilDeligneTheory.Mat (n i) (PadicAlgCl ℓ)}
    (on : ∀ g ∈ CharactersWithLocalConditions.Gal x.k, D.IsMatrixDirectSum (ρ g) fun i => ρs i g) {V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P (PadicAlgCl ℓ) r} (hV : WeilDeligneTheory.IsAttachedWeilDeligne x.k x.P ρ V) :
    ∃ Vs, D.WD V Vs ∧ ∀ i, WeilDeligneTheory.IsAttachedWeilDeligne x.k x.P (ρs i) (Vs i) := by
  obtain ⟨Φ, t, frob, ht, eq⟩ := hV
  have := x.fd
  have := x.max
  have gal (w : WeilDeligneTheory.WW x.k x.P) : (w : CharactersWithLocalConditions.G) ∈ CharactersWithLocalConditions.Gal x.k := WeilDeligneTheory.loc_Gal (WeilDeligneTheory.weilGroup_le_loc w.2)
  have hN (i) : Commute (D.s i * D.p i) V.N := by
    obtain ⟨L, fd, triv⟩ := V.smooth
    obtain ⟨add, -, a, mem, ne⟩ := ht
    have := WeilDeligneTheory.fin_quot (k := x.k) (L := L)
    obtain ⟨m, pos, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
      (Subgroup.index_ne_zero_of_finite (H := (CharactersWithLocalConditions.Gal L).subgroupOf (CharactersWithLocalConditions.Gal x.k))) ⟨a, WeilDeligneTheory.mem_gal_of_mem_localInertiaGroup mem⟩
    have pow (j : ℕ) : t (a ^ (j + 1)) = ((j + 1 : ℕ) : PadicAlgCl ℓ) * t a := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [_root_.pow_succ, add _ (pow_mem mem _) _ mem, ih]
        push_cast
        ring
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    have ne' : t (a ^ (j + 1)) ≠ 0 := by
      rw [pow]
      exact mul_ne_zero (Nat.cast_ne_zero.2 j.succ_ne_zero) ne
    have mem' : a ^ (j + 1) ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P := pow_mem mem _
    have e := eq 0 _ mem' ⟨_, WeilDeligneTheory.localInertiaGroup_le_weilGroup mem'⟩ (by rw [zpow_zero, one_mul])
    rw [triv ⟨_, WeilDeligneTheory.localInertiaGroup_le_weilGroup mem'⟩ mem' hm, one_mul] at e
    have c := commute_of_on (on _ (WeilDeligneTheory.mem_gal_of_mem_localInertiaGroup mem')) i
    rw [show ρ (a ^ (j + 1)) = _ from e] at c
    have := (commute_of_exp (V.nil.smul _) c).smul_right (t (a ^ (j + 1)))⁻¹
    rwa [inv_smul_smul₀ ne'] at this
  have hρ (i) (w : WeilDeligneTheory.WW x.k x.P) : Commute (D.s i * D.p i) (V.ρ w) := by
    have mem := WeilDeligneTheory.frob_dec frob w.2
    have e := eq (-WeilDeligneTheory.deg x.k x.P w) _ mem w (by rw [_root_.zpow_neg, _root_.inv_zpow, inv_inv, inv_mul_cancel_left])
    have c := (commute_of_on (on _ (gal w)) i).mul_right
      (commute_exp ((hN i).smul_right (t ((Φ⁻¹ ^ WeilDeligneTheory.deg x.k x.P w)⁻¹ * w))).neg_right)
    rwa [e, mul_assoc, exp_mul_exp_neg_self (V.nil.smul _), mul_one] at c
  refine ⟨fun i => part V i (hN i) (hρ i), ⟨on_of_commute hN, fun w => on_of_commute fun i => hρ i w⟩,
    fun i => ⟨Φ, t, frob, ht, fun a σ mem w hw => ?_⟩⟩
  show ρs i w = cut D i (V.ρ w) * exp (t σ • cut D i V.N)
  rw [show ρs i w = _ from eq_of_on (on _ (gal w)) i, eq a σ mem w hw, cut_mul (hρ i w), ← map_smul]
  exact congrArg _ (map_exp_of_pow (cut D i).toAddMonoidHom (V.nil.smul _) (cut_pow ((hN i).smul_right _)))

end SemiAway

theorem st_par : St_par := by
  intro x E _ σ r k n D V Vs h
  have sum : ∑ i, (D.s i).map σ * (D.p i).map σ = 1 := by
    have := congrArg σ.mapMatrix D.sum
    rw [map_sum, map_one] at this
    exact (Finset.sum_congr rfl fun i _ => (Matrix.map_mul (f := σ)).symm).trans this
  have rank : r = ∑ i, n i := by
    have := congrArg Matrix.trace sum
    rw [Matrix.trace_sum, Matrix.trace_one, Fintype.card_fin, Finset.sum_congr rfl fun i _ => show _ = (n i : ℂ) by
      rw [Matrix.trace_mul_comm, ← Matrix.map_mul, D.one, Matrix.map_one _ (map_zero σ) (map_one σ), Matrix.trace_one,
        Fintype.card_fin]] at this
    exact_mod_cast this.symm
  refine (WeilDeligneDictionary.WeilDeligneDirectSum₂.par_sum (V.map σ) (fun i => (Vs i).map σ) (fun _ => 0) rank (fun i => (D.s i).map σ) ?_ (fun i => ?_)
    fun i w => ?_).trans (Finset.sum_congr rfl fun i _ => SymmetricPowerDeduction.Loc.shift_zero (l := WeilDeligneTheory.locOf x) _)
  · refine eq_top_iff.2 fun v _ => ?_
    rw [← Matrix.one_mulVec v, ← sum, Matrix.sum_mulVec]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ⟨(D.p i).map σ *ᵥ v, by
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]⟩
  · show V.N.map σ * (D.s i).map σ = (D.s i).map σ * (Vs i).N.map σ
    rw [← Matrix.map_mul, ← Matrix.map_mul, (h.1 i).2]
  · show (V.ρ w).map σ * (D.s i).map σ = WeilDeligneTheory.nrm x.k x.P ((0 : ℝ) : ℂ) w • ((D.s i).map σ * ((Vs i).ρ w).map σ)
    rw [WeilDeligneTheory.nrm, Complex.ofReal_zero, mul_zero, Complex.cpow_zero, one_smul, ← Matrix.map_mul, ← Matrix.map_mul, (h.2 w i).2]

theorem st_away : St_away := by
  intro F _ ℓ _ r k n D R Rs h v V hV
  refine SemiAway.away (x := WeilDeligneTheory.ptV F v) D (ρs := fun i => matrixOf (Rs i)) (fun g mem => ?_) hV
  obtain ⟨g, rfl⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_restrict (F := F) mem
  simp only [ReciprocityAllWeights.LocalGlobalCompatibility.matrixOf_restrict]
  exact h g

end MainClauses.ArithmeticGeometry.IsobaricReciprocityDirectSums
