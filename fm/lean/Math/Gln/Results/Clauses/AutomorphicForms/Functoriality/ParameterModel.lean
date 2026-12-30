import Gln.Results.Clauses.AutomorphicForms.Functoriality.WeilDeligneOperations
import Gln.Results.Clauses.AutomorphicForms.Functoriality.ParameterModelLinearAlgebra
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.BrauerNesbitt

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix

noncomputable section
namespace MainClauses.ArithmeticGeometry.FunctorialOperations
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc WeilDeligneOperations
open LocalLanglandsTheory (SU2)
open TotallyRealAndCMFunctoriality (symPowerMatrix symPowerDerivation symPowerWeilDeligne E2)

namespace Model

variable {x : Pt}

structure IsModel {n : ℕ} (φ : Par x) (V : ComplexWeilDeligne x n) (l : x.W × GL (Fin 2) ℂ →* LocalLanglandsTheory.Mat n) : Prop where
  fss : V.IsFrobeniusSemisimple
  par : V.par = φ
  regular : ∀ i j, (fun c => l (1, c) i j) ∈ SatoTateMaximalCompact.regularFunctionsGL (Fin 2)
  reducible : Reducible fun g : x.W × SU2 => l (g.1, su2ToGL2 g.2)
  char : ∀ w c, (l (w, c)).trace = character x φ w c.val
  weil : ∀ w c, c.val = !![nrm x.k x.P (1 / 2) w.val, 0; 0, nrm x.k x.P (-(1 / 2)) w.val] → l (w, c) = V.ρ w
  monodromy : ∀ (t : ℂ) c, c.val = !![1, t; 0, 1] → l (1, c) = NormedSpace.exp (t • V.N)

variable (x) in
def special : ComplexWeilDeligne x 2 where
  ρ := ⟨⟨fun w => !![weilNormHom weil x (1 / 2) w, 0; 0, weilNormHom weil x (-(1 / 2)) w], by rw [map_one, map_one, one_fin_two]⟩,
    fun w w' => by simp only [map_mul, mul_fin_two, mul_zero, zero_mul, add_zero, zero_add]⟩
  N := E2
  smooth := ⟨⊥, inferInstance, fun w h _ => by
    change !![nrm _ _ _ _, 0; 0, nrm _ _ _ _] = _
    rw [nrm_I weil x _ h, nrm_I weil x _ h, one_fin_two]⟩
  nil := ⟨2, by
    change (!![0, 1; 0, 0] : LocalLanglandsTheory.Mat 2) ^ 2 = 0
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq]⟩
  rel w := by
    have e : nrm x.k x.P (1 / 2) w = (GaloisComparison.qq x.k x.P : ℂ) ^ deg x.k x.P w * nrm x.k x.P (-(1 / 2)) w := by
      rw [show (1 / 2 : ℂ) = 1 + -(1 / 2) by norm_num, nrm_add weil, Pi.mul_apply, nrm, mul_one, Complex.cpow_intCast]
      norm_num
    change !![nrm _ _ _ _, 0; 0, nrm _ _ _ _] * !![0, 1; 0, 0] = _ • (!![0, 1; 0, 0] * !![nrm _ _ _ _, 0; 0, nrm _ _ _ _])
    rw [e]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

theorem semisimple_two (a b : ℂ) : ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsSemisimple !![a, 0; 0, b] := by
  obtain ⟨p, s, e⟩ := WeilDeligneDictionary.WeilDeligneSymmetricPower.sq_diag ![a, b]
  have d : !![a, 0; 0, b] = diagonal ![a, b] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  exact ReciprocityAllWeights.FrobeniusSemisimplicity₂.isSemisimple_iff_separable.2 ⟨p, PerfectField.separable_iff_squarefree.2 s, d ▸ e⟩

theorem single (a : IrrF x × ℝ) : ∃ (n : ℕ) (V : ComplexWeilDeligne x n) (l : _), IsModel {a} V l := by
  obtain ⟨⟨a, j⟩, s⟩ := a
  obtain ⟨n, N, t, ρ, fd, triv, -, e⟩ := a.fin weil
  have fi := gal_fi fd
  have : ρ.toHomUnits.ker.FiniteIndex := Subgroup.finiteIndex_of_le (H := (CharactersWithLocalConditions.Gal N).subgroupOf x.W) fun g hg => Units.ext (triv g hg)
  have : Finite ρ.toHomUnits.range := .of_equiv _ (QuotientGroup.quotientKerEquivRange _).toEquiv
  have sm : Smooth ρ := ⟨N, fd, fun g _ => triv g⟩
  let U : ComplexWeilDeligne x n := ⟨twR (weilNormHom weil x (t * Complex.I + s)) ρ, 0, sm.tw weil _, .zero, fun _ => by simp⟩
  have hU (w : x.W) : U.ρ w = nrm x.k x.P (t * Complex.I + s) w • ρ w := rfl
  have tr (w : x.W) : (U.ρ w).trace = a.1 w * nrm x.k x.P s w := by
    rw [hU, trace_smul, e, nrm_add weil, Pi.mul_apply, Pi.mul_apply, ch, subgroupExtendByZero_coe, smul_eq_mul]
    ring
  let l : x.W × GL (Fin 2) ℂ →* LocalLanglandsTheory.Mat (n * (j + 1)) := ⟨⟨fun g => WeilDeligneOperations.kroneckerReindexed (U.ρ g.1) (symPowerMatrix j g.2.val), by
    rw [Prod.fst_one, Prod.snd_one, map_one, Units.val_one, TotallyRealAndCMFunctoriality.symPowerMatrix_one, WeilDeligneOperations.kroneckerReindexed_one]⟩, fun g h => by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Units.val_mul, TotallyRealAndCMFunctoriality.symPowerMatrix_mul, WeilDeligneOperations.kroneckerReindexed_mul]⟩
  have hl (w c) : l (w, c) = WeilDeligneOperations.kroneckerReindexed (U.ρ w) (symPowerMatrix j c.val) := rfl
  refine ⟨_, tensor U (symPowerWeilDeligne (special x) (.inr rfl) j), l, frobeniusSemisimple_tensor (fun w _ => ?_) fun w _ => WeilDeligneDictionary.WeilDeligneSymmetricPower.isSemisimple_symPowerMatrix j _ (semisimple_two _ _),
    TotallyRealAndCMFunctoriality.parameter_ext_of_forall_eq fun u w => ?_, fun p q => ?_, fun W st => ?_, fun w c => ?_, fun w c h => ?_, fun u c h => ?_⟩
  · have p : ρ w ^ Nat.card ρ.toHomUnits.range = 1 := by
      simpa using congrArg (fun g : ρ.toHomUnits.range => g.val.val) (pow_card_eq_one' (x := ρ.toHomUnits.rangeRestrict w))
    refine ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsSemisimple.smul (.of_pow (ρ.toHomUnits w).isUnit Nat.card_pos (p.symm ▸ ?_ : ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsSemisimple (ρ w ^ Nat.card ρ.toHomUnits.range))) _
    exact ReciprocityAllWeights.FrobeniusSemisimplicity₂.isSemisimple_iff_separable.2 ⟨_, Polynomial.separable_X_sub_C (x := 1), by simp⟩
  · have one : (special x).ρ w 0 0 * nrm x.k x.P (-(1 / 2)) w = 1 :=
      (congrFun (nrm_add weil x (1 / 2) _) w).symm.trans (by simp [nrm])
    rw [par_tensor, z_tenP weil, TotallyRealAndCMFunctoriality.Z_N0 U rfl, TotallyRealAndCMFunctoriality.Z_E _ _ rfl, one, one_pow, one_mul, tr, Z_single]
    rfl
  · exact (SatoTateMaximalCompact.regularFunctionsGL _).smul_mem (sym_mem _ _ SatoTateMaximalCompact.Compact.val_mem j _ _) (U.ρ 1 _ _)
  · have := topologicalGroup
    have := compactSpace
    let T : ρ.toHomUnits.range × SU2 →* LocalLanglandsTheory.Mat (n * (j + 1)) := ⟨⟨fun g => WeilDeligneOperations.kroneckerReindexed g.1.val.val (symPowerMatrix j g.2.val),
      (congrArg (WeilDeligneOperations.kroneckerReindexed 1) (TotallyRealAndCMFunctoriality.symPowerMatrix_one j)).trans WeilDeligneOperations.kroneckerReindexed_one⟩, fun g h => (congrArg (WeilDeligneOperations.kroneckerReindexed _) (TotallyRealAndCMFunctoriality.symPowerMatrix_mul j _ _)).trans (WeilDeligneOperations.kroneckerReindexed_mul ..).symm⟩
    have cont : Continuous T := continuous_matrix fun p q =>
      ((Units.continuous_val.comp (continuous_subtype_val.comp continuous_fst)).matrix_elem _ _).mul
        (sym_mem continuousSubalgebra (fun g : ρ.toHomUnits.range × SU2 => g.2.val)
          (fun _ _ => (continuous_subtype_val.comp continuous_snd).matrix_elem _ _) j _ _)
    have key (w : x.W) (c : SU2) (v) (W : Submodule ℂ _) : l (w, su2ToGL2 c) *ᵥ v ∈ W ↔ T (ρ.toHomUnits.rangeRestrict w, c) *ᵥ v ∈ W := by
      rw [hl, hU, WeilDeligneOperations.kroneckerReindexed_smul_left, smul_mulVec, W.smul_mem_iff (nrm_ne weil x _ _)]
      rfl
    obtain ⟨W', c, st'⟩ := SatoTateMaximalCompact.Compact.isSemisimple T cont W (by
      rintro _ ⟨⟨⟨_, w, rfl⟩, c⟩, rfl⟩ v hv
      exact (key w c v W).1 (st (w, c) v hv))
    exact ⟨W', fun g v hv => (key g.1 g.2 v W').2 (st' _ ⟨_, rfl⟩ v hv), c⟩
  · rw [hl, WeilDeligneOperations.trace_kroneckerReindexed, tr, character, Multiset.map_singleton, Multiset.sum_singleton]
  · rw [hl, h]
    rfl
  · have z : (tensor U (symPowerWeilDeligne (special x) (.inr rfl) j)).N = right n (symPowerDerivation j E2) :=
      (congrArg (· + _) (map_zero (left (j + 1)))).trans (zero_add _)
    rw [hl, h, map_one, symM_unipotent_eq_exp, z, ← map_smul, ← map_exp _ (IsNilpotent.smul ⟨_, TotallyRealAndCMFunctoriality.symPowerDerivation_pow_succ_eq_zero j⟩ u)]
    rfl

theorem sum {k : ℕ} {n : Fin k → ℕ} {φ : Fin k → Par x} {V : ∀ i, ComplexWeilDeligne x (n i)} {l : ∀ i, x.W × GL (Fin 2) ℂ →* LocalLanglandsTheory.Mat (n i)}
    (h : ∀ i, IsModel (φ i) (V i) (l i)) :
    ∃ (U : ComplexWeilDeligne x (∑ i, n i)) (l' : _), IsModel (∑ i, φ i) U l' := by
  obtain ⟨D⟩ := IsobaricReciprocityDirectSums.SemiLin.nonempty_split (E := ℂ) (rfl : ∑ i, n i = _)
  have nil := nil_pi fun i => (V i).nil
  let U : ComplexWeilDeligne x (∑ i, n i) :=
    { ρ := (block D).toMonoidHom.comp (MonoidHom.pi fun i => (V i).ρ)
      N := block D fun i => (V i).N
      smooth := by
        choose N fd hN using fun i => (V i).smooth
        obtain ⟨M, f, -, le⟩ := exists_big N fd
        exact ⟨M, f, fun w a b => (congrArg (block D) (funext fun i => hN i w a (le i b))).trans (map_one _)⟩
      nil := nil.map _
      rel w := by
        change block D _ * _ = _ • (_ * block D _)
        rw [← map_mul, ← map_mul, ← map_smul]
        exact congrArg _ (funext fun i => (V i).rel w) }
  refine ⟨U, (block D).toMonoidHom.comp (MonoidHom.pi l), IsobaricReciprocityDirectSums.frobeniusSemisimpleDirectSum_holds x ℂ _ _ _ D U V ⟨on_block D _, fun _ => on_block D _⟩ fun i => (h i).fss, ?_,
    block_mem D _ _ fun i => (h i).regular, reducible_block D _ fun i => (h i).reducible, fun w c => ?_,
    fun w c e => congrArg (block D) (funext fun i => (h i).weil w c e), fun t c e => ?_⟩
  · refine (WeilDeligneDictionary.WeilDeligneDirectSum₂.par_sum U V (fun _ => 0) rfl D.s (eq_top_iff.2 fun v _ => ?_) (fun i => (on_block D _ i).2) fun i w => ?_).trans
      (Finset.sum_congr rfl fun i _ => (shift_zero (l := locOf x) _).trans (h i).par)
    · exact IsobaricReciprocityDirectSums.SemiLin.sum_mulVec_eq D v ▸ sum_mem fun i _ => Submodule.mem_iSup_of_mem i ⟨_, rfl⟩
    · exact (on_block D _ i).2.trans (by simp [nrm])
  · refine ((IsobaricReciprocityDirectSums.st_charpoly ℂ _ _ _ D).2 _ _ (on_block D _)).2.trans ((Finset.sum_congr rfl fun i _ => (h i).char w c).trans ?_)
    exact (map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom _)) φ _).symm
  · refine (congrArg (block D) (funext fun i => (h i).monodromy t c e)).trans ((block_exp D (nil.smul t)).trans ?_)
    rw [map_smul]

end Model
open Model

theorem st_model : St_model := fun x φ n d => by
  obtain ⟨L⟩ := φ
  choose m V l h using fun i => single (x := x) (L.get i)
  obtain ⟨U, l', M⟩ := Model.sum h
  have e : ∑ i, ({L.get i} : Par x) = Quot.mk _ L := by
    rw [Finset.sum, ← Function.comp_def _ L.get, ← Multiset.map_map, Multiset.sum_map_singleton, Fin.univ_val_map, List.ofFn_get]
    rfl
  rw [e] at M
  obtain rfl : ∑ i, m i = n := (P.par_dim U).symm.trans (M.par ▸ d)
  exact ⟨U, l'.toHomUnits, M.fss, M.par, M.regular, M.reducible, M.char, M.weil, M.monodromy⟩

end MainClauses.ArithmeticGeometry.FunctorialOperations
