import Gln.Results.Clauses.AutomorphicForms.Functoriality.Steps
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.ZariskiClosure
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.SemisimpleDecomposition
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.BrauerNesbitt
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Main

set_option autoImplicit false

open Matrix Complex

noncomputable section
namespace MainClauses.ArithmeticGeometry.FunctorialOperations
open WeilDeligneTheory LocalLanglandsTheory

namespace Local

variable {n m : ℕ}

theorem eq_of_exp {N N' : Matrix (Fin n) (Fin n) ℂ} (h : ∀ t : ℂ, NormedSpace.exp (t • N) = NormedSpace.exp (t • N')) : N = N' := by
  open scoped Matrix.Norms.Operator in
  have a := hasDerivAt_exp_smul_const N (0 : ℂ)
  open scoped Matrix.Norms.Operator in
  have b := hasDerivAt_exp_smul_const N' (0 : ℂ)
  open scoped Matrix.Norms.Operator in
  simpa using a.unique (b.congr_of_eventuallyEq (Filter.Eventually.of_forall h))

theorem semisimple_iff {G : Type} [Group G] (τ : G →* GL (Fin n) ℂ) : IsSemisimple τ ↔ SatoTateMaximalCompact.IsSemisimple (Set.range fun g => (τ g).val) := by
  simp only [IsSemisimple, SatoTateMaximalCompact.IsSemisimple, SatoTateMaximalCompact.Stable, Set.forall_mem_range, and_comm]

theorem cancel (Z : GL (Fin n) ℂ) (A B : Matrix (Fin n) (Fin n) ℂ) : Z.val * A * Z⁻¹.val * (Z.val * B * Z⁻¹.val) = Z.val * (A * B) * Z⁻¹.val := by
  simp only [mul_assoc, Units.inv_mul_cancel_left]

variable {x : Pt}

def conjugate (Z : GL (Fin n) ℂ) (V : ComplexWeilDeligne x n) : ComplexWeilDeligne x n where
  ρ := ⟨⟨fun w => Z.val * V.ρ w * Z⁻¹.val, by rw [map_one, mul_one, Units.mul_inv]⟩, fun a b => (congrArg (Z.val * · * Z⁻¹.val) (map_mul V.ρ a b)).trans (cancel ..).symm⟩
  N := Z.val * V.N * Z⁻¹.val
  smooth := V.smooth.imp fun _ h => ⟨h.1, fun g a b => show Z.val * V.ρ g * Z⁻¹.val = 1 by rw [h.2 g a b, mul_one, Units.mul_inv]⟩
  nil := V.nil.imp fun j h => by rw [Units.conj_pow, h, mul_zero, zero_mul]
  rel w := show Z.val * V.ρ w * Z⁻¹.val * _ = _ • (_ * (Z.val * V.ρ w * Z⁻¹.val)) by rw [cancel, cancel, V.rel, mul_smul_comm, smul_mul_assoc]

theorem iso_conjugate (Z : GL (Fin n) ℂ) (V : ComplexWeilDeligne x n) : V.Iso (conjugate Z V) :=
  ⟨Z, (Units.inv_mul_cancel_right _ _).symm, fun _ => (Units.inv_mul_cancel_right _ _).symm⟩

theorem frobeniusSemisimple_conjugate (Z : GL (Fin n) ℂ) {V : ComplexWeilDeligne x n} (h : V.IsFrobeniusSemisimple) : (conjugate Z V).IsFrobeniusSemisimple := fun w hw =>
  (LinearEquiv.isSemisimple_iff (V.ρ w).mulVecLin (Z.val * V.ρ w * Z⁻¹.val).mulVecLin
    (LinearEquiv.ofLinearMap Z.val.mulVecLin Z⁻¹.val.mulVecLin (by rw [← mulVecLin_mul, Units.mul_inv, mulVecLin_one]) (by rw [← mulVecLin_mul, Units.inv_mul, mulVecLin_one]))
    (by rw [LinearEquiv.toLinearMap_ofLinearMap, ← mulVecLin_mul, ← mulVecLin_mul, Units.inv_mul_cancel_right])).1 (h w hw)

theorem unique {r : GL (Fin n) ℂ →* GL (Fin m) ℂ} {V : ComplexWeilDeligne x n} {T T' : ComplexWeilDeligne x m} (h : IsWeilDeligneComposite r V T) (h' : IsWeilDeligneComposite r V T') : T = T' := by
  have a : T.ρ = T'.ρ := MonoidHom.ext fun w => (h.1 w (V.ρ.toHomUnits w) rfl).symm.trans (h'.1 w _ rfl)
  have b : T.N = T'.N := eq_of_exp fun t => (h.2 t (Matrix.isUnit_exp (t • V.N)).unit rfl).symm.trans (h'.2 t _ rfl)
  cases T
  cases T'
  cases a
  cases b
  rfl

end Local

open Local

theorem st_local : St_alg → St_model → St_local := by
  intro A M x n m r V ψ l hr fss dim hl hrl
  have par := monodromy_and_kummer_and_steinberg.2.2.2.2.1
  obtain ⟨U, a, fssU, parU, alg, ss, tr, frob, uni⟩ := M x V.par n (par.dim x n V)
  obtain ⟨U', b, fssU', parU', alg', ss', tr', frob', uni'⟩ := M x ψ m dim
  obtain ⟨Y, hY⟩ := IsobaricReciprocityDirectSums.st_brauerNesbitt IsobaricReciprocityDirectSums.st_decompose _ ℂ m _ (r.comp (a.comp ((MonoidHom.id _).prodMap su2ToGL2))) ss'
    ((semisimple_iff _).2 (A.semisimple _ n m r _ hr ((semisimple_iff _).1 ss))) fun g => by
      have e := A.charpoly n m r (l g) (a.comp ((MonoidHom.id _).prodMap su2ToGL2) g) hr (A.newton n _ _ fun j => by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← map_pow, ← map_pow, hl]
        exact (tr (g ^ j).1 (su2ToGL2 (g ^ j).2)).symm)
      refine ((tr' g.1 (su2ToGL2 g.2)).trans (hrl g).symm).trans ?_
      rw [trace_eq_sum_roots_charpoly, trace_eq_sum_roots_charpoly, e]
      rfl
  replace hY (w c) : r (a (w, su2ToGL2 c)) = Y * b (w, su2ToGL2 c) * Y⁻¹ := hY (w, c)
  have ext (w) (c : GL (Fin 2) ℂ) (hc : c.val.det = 1) : r (a (w, c)) = Y * b (w, c) * Y⁻¹ := by
    refine Units.ext (Matrix.ext fun i j => sub_eq_zero.1 ?_)
    have split (c : GL (Fin 2) ℂ) : (w, c) = (w, 1) * (1, c) := by simp
    have one : r (a (1, c)) = Y * b (1, c) * Y⁻¹ := Units.ext (Matrix.ext fun i j => sub_eq_zero.1 <|
      A.dense _ (sub_mem (A.comp _ _ _ _ r alg hr i j)
        (A.comp _ _ _ _ (MulAut.conj Y).toMonoidHom alg' (fun i j => SatoTateMaximalCompact.ZariskiClosure.move Y Y⁻¹ _ (SatoTateMaximalCompact.ZariskiClosure.entry_mem i j)) i j))
        (fun g hg => sub_eq_zero.2 (by
          have e := hY 1 ⟨g.val, hg⟩
          rw [show su2ToGL2 ⟨g.val, hg⟩ = g from Units.ext rfl] at e
          exact congrArg (fun u : GL (Fin m) ℂ => u.val i j) e)) c hc)
    have two := hY w 1
    rw [map_one] at two
    rw [split c, map_mul, map_mul, map_mul, one, two, sub_eq_zero]
    congr 2
    group
  obtain ⟨X, hN, hρ⟩ := (par.inj x n U V).2 fssU fss parU
  have key (w) (c : GL (Fin 2) ℂ) (hc : c.val.det = 1) (g : GL (Fin n) ℂ) (hg : g.val = X.val * (a (w, c)).val * X⁻¹.val) :
      (r g).val = (r X * Y).val * (b (w, c)).val * (r X * Y)⁻¹.val := by
    obtain rfl : g = X * a (w, c) * X⁻¹ := Units.ext hg
    rw [map_mul, map_mul, map_inv, ext w c hc, ← Units.val_mul, ← Units.val_mul]
    congr 1
    group
  have comp : IsWeilDeligneComposite r V (conjugate (r X * Y) U') := by
    refine ⟨fun w g hg => ?_, fun t g hg => ?_⟩
    · have d : (!![nrm x.k x.P (1 / 2) w.val, 0; 0, nrm x.k x.P (-(1 / 2)) w.val] : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
        rw [det_fin_two_of, mul_zero, sub_zero, nrm, nrm, ← cpow_add _ _ (Nat.cast_ne_zero.2 (one_pos.trans (show 1 < GaloisComparison.qq x.k x.P from (weil.phi x).2.2.1)).ne'), mul_neg, add_neg_cancel, cpow_zero]
      let c := GeneralLinearGroup.mkOfDetNeZero _ (d.trans_ne one_ne_zero)
      rw [key w c d g (by rw [frob w c rfl, hρ, Units.mul_inv_cancel_right, hg]), frob' w c rfl]
      rfl
    · have d : (!![1, t; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by simp
      let c := GeneralLinearGroup.mkOfDetNeZero _ (d.trans_ne one_ne_zero)
      rw [key 1 c d g (by rw [uni t c rfl, ← Matrix.exp_units_conj, mul_smul_comm, hN, smul_mul_assoc, Units.mul_inv_cancel_right, hg]), uni' t c rfl,
        ← Matrix.exp_units_conj, mul_smul_comm, smul_mul_assoc]
      rfl
  refine ⟨⟨_, comp, fun T h => unique h comp⟩, fun T h => ?_⟩
  rw [unique h comp]
  exact ⟨frobeniusSemisimple_conjugate _ fssU', ((par.inj x m _ _).1 (iso_conjugate _ U')).symm.trans parU'⟩

end MainClauses.ArithmeticGeometry.FunctorialOperations
