import Gln.Results.AllFields.LanglandsGroupUniqueness.Splittings
import Gln.Results.AllFields.LanglandsGroupUniqueness.Quotient
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.CompactLanglandsGroup

set_option autoImplicit false

noncomputable section

open Filter Function Topology Matrix
open GeneralLinearForms.Unique (Cpt tr IsUnitaryRepCharacter IrrOn Gives Alike Same Types Hilbert incl mats isCh_tr_rep continuous_mats t_char t_match t_classes t_isog)
open GeneralLinearForms.Unique.IsArtinParameterOf (detCharacter₃)
open GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness (generic)
open scoped ComplexConjugate

namespace SectionsAndComplements.Close.Gr.Two
open LocalLanglandsTheory MainClauses.ArithmeticGeometry
open Lift (U)
open Transfer (Grp)
open Joint (toImage dense_toImage)

theorem HasSameFrobeniusEigenvalues.irreducible {ι : Type} {Γ : Cpt} {X Y : Sys ι Γ} {d : ℕ} {r : X.Z →ₜ* U d} {r' : Y.Z →ₜ* U d} (t : HasSameFrobeniusEigenvalues X Y r r') (P : IsPair X Y) (i : IrrOn Set.univ r) : IrrOn Set.univ r' := by
  have M : Matched X Y (H := CompactUnitaryGroup₂ d) (H' := CompactUnitaryGroup₂ d) r r' := ⟨Unit, fun _ => d, fun _ => .id _, fun _ => .id _, fun _ e => e (), fun _ e => e (), fun _ => t⟩
  have c := t_classes _ _ _ (t_match ι (img (H := CompactUnitaryGroup₂ d) r) (img (H := CompactUnitaryGroup₂ d) r') _ _ ⟨gives P M, gives P.symm M.symm⟩).1
  have j := (c.irr d d (incl _) (incl _) fun g g' h => by
    simpa only [pow_one] using h _ _ (isCh_tr_rep _) (isCh_tr_rep _) (HasSameFrobeniusEigenvalues.frobenius_classes_agree (H := CompactUnitaryGroup₂ d) (H' := CompactUnitaryGroup₂ d) (φ := r) (φ' := r') (r := incl _) (r' := incl _) t) 1).2.1
    ⟨i.1, fun A m => i.2 A fun g _ => m (toImage r g) trivial⟩
  have : ContinuousAdd ℂ := (SeminormedAddCommGroup.toIsTopologicalAddGroup (E := ℂ)).toContinuousAdd
  have : ContinuousMul ℂ := NonUnitalSeminormedRing.toContinuousMul (α := ℂ)
  exact ⟨i.1, fun A m => j.2 A fun g _ => (dense_toImage r').induction_on (p := fun g => A * g.1.1 = g.1.1 * A) g
    (isClosed_eq (continuous_const.matrix_mul (continuous_mats (incl _))) ((continuous_mats (incl _)).matrix_mul continuous_const)) fun z => m z trivial⟩

variable {D D' : Datum} (S : Splitting D) (S' : Splitting D')
def line (t : ℝ) : Grp D ⊥ := whole D (S.f.symm (.ofAdd t, 1))
def second : (primes D).Z →ₜ* (⟨S.G⟩ : Cpt) := (ContinuousMonoidHom.snd _ _).comp ((S.f : D.Z →ₜ* Multiplicative ℝ × S.G).comp (incl _))
def factorMap : S.G →ₜ* Grp D ⊥ := (whole D).comp ((S.f.symm : Multiplicative ℝ × S.G →ₜ* D.Z).comp (.inr _ _))
def expUnit (t : ℝ) : ℂˣ := .mk0 (Real.exp t) (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero t))

theorem f_line (t) : S.f (line S t).1 = (.ofAdd t, 1) := S.f.apply_symm_apply _
theorem second_factorMap (g) : second S (factorMap S g) = g := congrArg Prod.snd (S.f.apply_symm_apply _)
theorem line_mul (z : Grp D ⊥) : line S (pos S z) * factorMap S (second S z) = z :=
  Subtype.ext ((map_mul S.f.symm _ _).symm.trans (S.f.symm_apply_eq.2 (Prod.ext (mul_one _) (one_mul _))))
theorem line_comm (t z) : Commute (line S t) z := Subtype.ext (S.f.injective (by
  rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul, f_line]
  exact Prod.ext (mul_comm _ _) ((one_mul _).trans (mul_one _).symm)))
theorem line_pow (t : ℝ) (n : ℕ) : line S t ^ n = line S (n * t) := by
  rw [line, ← map_pow, ← map_pow, Prod.pow_mk, one_pow, ← ofAdd_nsmul, nsmul_eq_mul, line]

theorem frobenius_eq : S.Frobenius = IsFrobeniusClass (primes D) (second S) := by
  ext p g
  refine ⟨fun ⟨σ, c, d, h⟩ => ⟨whole D _, (frobenius_iff p _).2 ⟨σ, c, 1, d, by rw [inv_one, one_mul, mul_one]; rfl⟩, h⟩, fun ⟨z, f, h⟩ => ?_⟩
  obtain ⟨σ, c, x, d, e⟩ := (frobenius_iff p z).1 f
  exact ⟨σ, c, d, (((second S).comp (whole D)).toMonoidHom.map_isConj (isConj_iff.2 ⟨x⁻¹, by rw [inv_inv]; exact e.symm⟩)).trans h⟩

variable (l : D.IsLanglands) (l' : D'.IsLanglands)
include l

theorem on_line (η : Grp D ⊥ →ₜ* Circle) (t) : η (line S t) = η (whole D (D.ι (expUnit (t / 2)))) := by
  let ξ := η.comp (whole D)
  let m : D.Z →ₜ* D.Z := ⟨.mk' (fun z => D.ι (expUnit (pos S z / 2))) fun y z => (congrArg D.ι (Units.ext (by simp [expUnit, pos_mul, add_div, Complex.exp_add]))).trans (map_mul _ _ _),
    D.ι_cont.comp (Units.isEmbedding_val₀.continuous_iff.2 (Complex.continuous_ofReal.comp (Real.continuous_exp.comp ((continuous_pos S).div_const _))))⟩
  have := of_infinity l (ξ := ξ / ξ.comp m) (z := (line S t).1) (fun u => div_eq_one.2 ?_) (by rw [← S.gal, f_line, map_one])
  · exact (div_eq_one.1 this).trans (congrArg (fun a : Multiplicative ℝ × S.G => ξ (D.ι (expUnit (a.1.toAdd / 2)))) (f_line S t))
  obtain ⟨a, e⟩ := IsAlgClosed.exists_eq_mul_self (u : ℂ)
  lift a to ℂˣ using isUnit_of_mul_isUnit_left (e ▸ u.isUnit)
  obtain rfl : u = a * a := Units.ext e
  have bar := congrArg ξ (D.j_conj a (star a) rfl)
  rw [map_mul, map_mul, mul_comm, mul_left_inj] at bar
  show ξ (D.ι (a * a)) = ξ (D.ι (expUnit (pos S (D.ι (a * a)) / 2)))
  rw [pos_infinity S l, map_mul, map_mul]
  nth_rewrite 2 [bar]
  rw [← map_mul, ← map_mul, Real.log_pow, Nat.cast_two, mul_div_cancel_left₀ _ two_ne_zero]
  refine congrArg (fun u => ξ (D.ι u)) (Units.ext ((Complex.mul_conj' (a : ℂ)).trans ?_))
  rw [expUnit, Units.val_mk0, Real.exp_log (norm_pos_iff.2 (a * a).ne_zero), Units.val_mul, norm_mul, Complex.ofReal_mul, sq]

include l'

theorem trivial_line {d} {r : S.G →ₜ* U d} {r'} (i : IrrOn Set.univ r) (w : HasSameFrobeniusEigenvalues (primes D) (primes D') (r.comp (second S)) r') (t) : r' (line S' t) = 1 := by
  have i' := w.irreducible (pair l l') ⟨i.1, fun A m => i.2 A fun g _ => second_factorMap S g ▸ m (factorMap S g) trivial⟩
  have one : detCharacter₃ r' (line S' (t / d)) = detCharacter₃ r (second S (line S (t / d))) := (on_line S' l' _ _).trans ((at_infinity l l' (w.mono fun p e z z' f f' => Subtype.ext
    ((det_eq_prod_roots_charpoly _).trans ((congrArg Multiset.prod (e z z' f f')).trans (det_eq_prod_roots_charpoly _).symm))) _).symm.trans (on_line S l (detCharacter₃ (r.comp (second S))) _).symm)
  rw [show second S (line S (t / d)) = 1 from congrArg Prod.snd (f_line S _), map_one] at one
  have one : (r' (line S' (t / d))).1.det = 1 := congrArg Subtype.val one
  obtain ⟨c, hc⟩ := i'.2 (r' (line S' (t / d))).1 fun g _ => (line_comm S' _ g).map (mats r')
  rw [hc, det_smul, det_one, mul_one, Fintype.card_fin] at one
  rw [← mul_div_cancel₀ t (Nat.cast_ne_zero.2 i.1.ne'), ← line_pow, map_pow]
  refine Subtype.ext ?_
  rw [SubmonoidClass.coe_pow, hc, smul_pow, one, one_pow, one_smul]
  rfl

theorem gives_split : Gives (IsFrobeniusClass (primes D) (second S)) (IsFrobeniusClass (primes D') (second S')) := by
  have P := pair l l'
  refine ⟨(gives_cl P.left (RightInverse.surjective (second_factorMap S)).denseRange fun d r => (P.forth d _).elim fun _ w => ⟨r, w.trans P.right w.symm⟩).1, fun f h => ?_⟩
  replace h := ((t_char _).1 f).1 h
  induction h using AddSubmonoid.closure_induction with
  | mem f h =>
    obtain ⟨d, r, i, rfl⟩ := h
    obtain ⟨r', w⟩ := P.forth d (r.comp (second S))
    have e : r' = (r'.comp (factorMap S')).comp (second S') := ContinuousMonoidHom.ext fun z =>
      (congrArg r' (line_mul S' z).symm).trans ((map_mul r' _ _).trans ((congrArg (· * _) (trivial_line S S' l l' i w _)).trans (one_mul _)))
    exact ⟨_, isCh_tr_rep _, HasSameFrobeniusEigenvalues.cl (r' := r'.comp (factorMap S')) (e ▸ w)⟩
  | zero => exact ⟨0, GeneralLinearForms.Unique.isUnitaryCharacter_zero, .of_forall fun _ _ _ _ _ _ => rfl⟩
  | add f g _ _ a b =>
    obtain ⟨f', a, a'⟩ := a
    obtain ⟨g', b, b'⟩ := b
    exact ⟨_, a.add b, (a'.and b').mono fun v q u u' x y k => congrArg₂ (· + ·) (q.1 u u' x y k) (q.2 u u' x y k)⟩

theorem same_split : Same (Γ := ΓQ) (IsFrobeniusClass (primes D) (second S)) (IsFrobeniusClass (primes D') (second S')) S.γ S'.γ :=
  same_cl (Γ := ΓQ) generic (pair l l') (RightInverse.surjective (second_factorMap S)).denseRange (RightInverse.surjective (second_factorMap S')).denseRange
    (fun z => S.gal z.1) (fun z => S'.gal z.1) ⟨gives_split S S' l l', gives_split S' S l' l⟩

omit l l' in
theorem world : ∃ (D : Datum) (S : Splitting D), D.IsLanglands ∧ Types ⟨S.G⟩ ∧ Hilbert ⟨S.G⟩ := by
  obtain ⟨-, -, -, L, D, θ, J, M, -, h, l, -⟩ := langlandsGroupDefinitionsAgree_holds
  obtain ⟨s⟩ := M.shape.split
  refine ⟨D, ⟨s.G, θ.symm.trans s.f, fun ⟨p, hp⟩ σ n c d => ?_, GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness.gal s, fun z => (GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness.gal_snd s M.shape (θ.symm z)).trans
    ((J.gal _).symm.trans (congrArg D.gal (θ.apply_symm_apply z)))⟩, l, Name.CompactLanglandsGroup.abelian s ⟨M.shape, (h ℚ).1.bijection, (h ℚ).1.finite, (h ℚ).1.infinite⟩⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨w, rfl, rfl⟩ := ((J.weil p).2 σ n).1 d
  obtain ⟨e, he⟩ := J.unit
  obtain ⟨y, rfl⟩ := e.surjective c
  have t := J.fin p (w, y) (e y) (he y)
  rw [Param.gal_fin] at t
  exact (congrArg (fun z => (s.f z).1.toAdd) (θ.symm_apply_eq.2 t.symm)).trans (s.fin p (w, y))

omit l l' in
theorem s_isogenous : St_isogenous := fun D D' l l' S S' => by
  obtain ⟨D₀, S₀, l₀, ty, hi⟩ := world
  obtain ⟨R, -, -, h, -⟩ := (same_split S₀ S l₀ l).aligned
  rw [frobenius_eq, frobenius_eq]
  exact ⟨GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness.same_of (same_split S S' l l'), GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness.isogenous_of (t_isog _ ⟨S.G⟩ ⟨S'.G⟩ ΓQ _ _ _ _ generic
    ⟨gives_split S S' l l', gives_split S' S l' l⟩ (same_split S S' l l') (GeneralLinearForms.Unique.Free.types' (Γ := ΓQ) h ty) (GeneralLinearForms.Unique.Free.hilbert' (Γ := ΓQ) h hi))⟩

end SectionsAndComplements.Close.Gr.Two
