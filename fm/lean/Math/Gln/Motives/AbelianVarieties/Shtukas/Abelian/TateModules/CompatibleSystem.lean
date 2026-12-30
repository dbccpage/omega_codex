import Gln.Motives.AbelianVarieties.Shtukas.Abelian.TateModules.RationalTraceSummand
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.TateModules.WeightSplitting
import Gln.Motives.Shtukas.AbelianVarieties.Statement.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian.TateModuleRepresentations
open Filter Module Weights.Field Weights.Rep Representation Polynomial TensorProduct
open Weights.Statement hiding AbsoluteGaloisGroupOfRationals TheoremB MostPrimesBoundEveryPrime
open AutomorphicGLn.Factors (mem_eigs)

structure Compatible (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] where
  Q : Place K → M[X]
  ρ (q : ℕ) [Fact q.Prime] : Reps q K M 2
  system (q) [Fact q.Prime] : IsSystem Q (ρ q)
  irreducible (q) [Fact q.Prime] (ι) : (ρ q ι).IsIrreducible
  pure : ∀ᶠ v in cofinite, ∀ e, ∀ α ∈ rootsIn e (Q v), ‖α‖ = (ResidueFieldSize v : ℝ) ^ (1 / 2 : ℝ)

namespace Compatible
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] (S : Compatible K M) (q : ℕ) [Fact q.Prime]

def total (σ : NumberFieldGaloisGroup K) : PadicAlgCl q := ∑ ι, (S.ρ q ι).character σ

theorem continuous_character (ι) : Continuous (S.ρ q ι).character :=
  continuous_linear ((S.system q).galois ι).continuous _

theorem continuous_total : Continuous (S.total q) := continuous_finsetSum _ fun ι _ => S.continuous_character q ι

theorem character_frob : ∀ᶠ v in cofinite, ∀ ι σ, IsFrobeniusAt v σ → (S.ρ q ι).character σ = ι (-(S.Q v).nextCoeff) :=
  eventually_all.2 (trace_system (S.system q))

theorem total_frob : ∀ᶠ v in cofinite, ∀ σ, IsFrobeniusAt v σ → S.total q σ = Algebra.trace ℚ M (-(S.Q v).nextCoeff) :=
  (S.character_frob q).mono fun _ h σ hσ => (Finset.sum_congr rfl fun ι _ => h ι σ hσ).trans (sum_embeddings _ _)

def Has (X : Model K) (n : ℕ) : Prop := ∀ σ, algebraMap _ _ ((X.ρ 2).character σ) = n * S.total 2 σ

theorem has_of_mem (H : NumberFieldAbelianVarietyTheorems) {c n} (h : c ∈ tateChars 2 K) (e : ∀ σ, algebraMap _ _ (c σ) = (n : ℕ) * S.total 2 σ) :
    ∃ X, S.Has X n := by
  obtain ⟨X, rfl⟩ := model_of_mem H h
  exact ⟨X, e⟩

variable [Chebotarev]

theorem exists_rep : ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℚ_[q] W) (_ : FiniteDimensional ℚ_[q] W)
    (R : Representation ℚ_[q] (NumberFieldGaloisGroup K) W) (n : ℕ), n ≠ 0 ∧ IsNumberFieldGaloisRepresentation R ∧ R.IsSemisimpleRepresentation ∧
    MostlySmallOverNumberField R (1 / 2) ∧ ∀ σ, algebraMap _ _ (R.character σ) = n * S.total q σ := by
  obtain ⟨W, _, _, _, R₀, c, ker, ⟨n, tr⟩, ⟨π, surj, -⟩, -⟩ :=
    exists_restriction (isContinuous_product fun ι => ((S.system q).galois ι).continuous)
  obtain ⟨R, h⟩ := Weights.Examples.exists_simplifies R₀ c
  obtain ⟨C, hC⟩ := (hasTraces_system (S.system q) (w := 1) (S := (eventually_cofinite.1 S.pure).toFinset)
    fun v hv => by simpa using hv).small
  have frob : ∀ᶠ v in cofinite, ∀ σ, IsFrobeniusAt v σ → ∃ a : ℤ, S.total q σ = a ∧ R.character σ = n * a ∧
      |(a : ℝ)| ≤ Fintype.card (M →+* ℂ) * (C * (ResidueFieldSize v : ℝ) ^ (1 / 2 : ℝ)) := by
    filter_upwards [hC, S.total_frob q] with v ⟨int, le⟩ e σ hσ
    have := (e σ hσ).trans ((floor_trace int (PadicAlgCl q)).trans (sum_embeddings _ _)).symm
    refine ⟨_, this, ?_, (abs_floor_trace_le int).trans ((Finset.sum_le_sum fun e _ => le e).trans_eq (by simp))⟩
    rw [character, trace_eq_nextCoeff, h.charpoly, ← trace_eq_nextCoeff]
    exact tr σ _ ((character_pi (S.ρ q) σ).trans this)
  have eq := congrFun <| eq_of_cofiniteFrobeniusFilter₂ (f := fun σ => algebraMap _ _ (R.character σ)) (g := fun σ => n * S.total q σ)
    ((continuous_algebraMap _ _).comp (continuous_linear h.continuous _)) (continuous_const.mul (S.continuous_total q))
    (eventually_frobs.2 (frob.mono fun v h σ hσ => (h σ hσ).elim fun a h => by rw [h.1, h.2.1, map_mul, map_natCast, map_intCast]))
  refine ⟨W, _, _, ‹_›, R, n, ?_, ⟨h.continuous, ?_⟩, h.semisimple, ⟨by norm_num, n * Fintype.card (M →+* ℂ) * C,
    densityOne_of_eventually tendsto_placeNorm₂ (frob.mono fun v h σ hσ => ?_)⟩, eq⟩
  · rintro rfl
    have : Subsingleton W := (finrank_zero_iff (R := ℚ_[q])).1 (by simpa using eq 1)
    exact not_subsingleton _ surj.subsingleton
  · exact (eventually_all.2 fun ι => ((S.system q).galois ι).unramified).mono fun v u σ hσ =>
      h.ker σ (ker σ (product_eq_one fun ι => u ι σ hσ))
  · obtain ⟨a, -, e, le⟩ := h σ hσ
    refine ⟨n * a, e.trans (by simp), ?_⟩
    simpa [abs_mul, mul_assoc] using mul_le_mul_of_nonneg_left le n.cast_nonneg

theorem exists_has (H : NumberFieldAbelianVarietyTheorems) (B : TheoremB 2) : ∃ n, n ≠ 0 ∧ ∃ X, S.Has X n := by
  obtain ⟨W, _, _, _, R, n, hn, gal, ss, small, eq⟩ := S.exists_rep 2
  obtain ⟨V₀, V₁, c, fin, m, A, hm, T⟩ := B K W R gal ss small
  have : Subsingleton V₀.toSubmodule := by
    by_contra! nt
    obtain ⟨v, pure, poly⟩ := (S.pure.and (eventually_all.2 (S.system 2).charpoly)).exists
    obtain ⟨σ, hσ⟩ := exists_isFrobeniusAt v
    obtain ⟨a, b, lt, e⟩ := fin.exists_lt_map_eq_of_forall_mem (f := fun j : ℕ => V₀.toRepresentation (σ ^ j)) 
      fun _ => Set.mem_range_self _
    obtain ⟨z, hz⟩ := End.exists_eigenvalue (overClosure V₀.toRepresentation σ)
    obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
    have pow : z ^ a = z ^ b := smul_left_injective _ hx.2 <| by
      simp only [← hx.pow_apply, ← map_pow]
      rw [overClosure_apply, overClosure_apply, e]
    have mem := AutomorphicGLn.Factors.eigs_subset (inclusionOverClosure_injective V₀) σ (mem_eigs.2 ⟨x, hx.2, hx.apply_eq_smul⟩)
    rw [eigs_eq (s := n • eigs (piRep (S.ρ 2) σ)) fun j => by
      rw [character_overClosure, eq, Multiset.map_nsmul, Multiset.sum_nsmul, ← character_pow, character_pi, nsmul_eq_mul, total]] at mem
    obtain ⟨y, ne, hy⟩ := mem_eigs.1 (Multiset.mem_of_mem_nsmul mem)
    obtain ⟨ι, ne⟩ := Function.ne_iff.1 ne
    have root := isRoot_of_mem_roots ((mem_eigs (f := S.ρ 2 ι σ)).2 ⟨y ι, ne, congrFun hy ι⟩)
    rw [poly ι σ hσ] at root
    obtain ⟨e⟩ : Nonempty (M →+* ℂ) := inferInstance
    have ne : S.Q v ≠ 0 := fun h => (S.ρ 2 ι σ).charpoly_monic.ne_zero (by rw [poly ι σ hσ, h, Polynomial.map_zero])
    have cop : IsCoprime (S.Q v) (X ^ a - X ^ b) := by
      refine (isCoprime_map e).1 ((isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).2 fun α => imp_iff_not_or.1 fun h n => ?_)
      have : 1 < ‖α‖ := (Real.one_lt_rpow (one_lt_placeNorm₆ v) (by norm_num)).trans_eq (pure e α ((mem_roots (Polynomial.map_ne_zero ne)).2 h)).symm
      have n : α ^ a = α ^ b := by simpa [sub_eq_zero] using n
      exact (pow_lt_pow_right₀ this lt).ne (by simpa using congrArg (‖·‖) n)
    simpa [root.eq_zero, pow] using aeval_ne_zero_of_isCoprime ((isCoprime_map ι).2 cop) z
  refine ⟨m * n, mul_ne_zero hm.ne' hn, S.has_of_mem H ⟨_, _, _, inferInstance, _, ⟨A, T⟩, rfl⟩ fun σ => ?_⟩
  have := character_compl c σ
  rw [character, Subsingleton.elim (V₀.toRepresentation σ) 0, map_zero, zero_add] at this
  have e : (directSum fun _ : Fin m => V₁.toRepresentation).character = (piRep fun _ : Fin m => V₁.toRepresentation).character :=
    char_iso (V := DirectSum (Fin m) fun _ => V₁.toSubmodule) (W := Fin m → V₁.toSubmodule)
      (directSumEquiv fun _ : Fin m => V₁.toRepresentation)
  rw [e, character_pi, this, map_sum, eq]
  simp [mul_assoc]

variable {S} {X : Model K} {n : ℕ}

theorem Has.equiv (h : S.Has X n) :
    Nonempty ((overClosure (X.ρ q)).Equiv (piRep fun i : (M →+* PadicAlgCl q) × Fin n => S.ρ q i.1)) := by
  have := S.irreducible q
  have eq := congrFun <| eq_of_cofiniteFrobeniusFilter₂ (f := fun σ => algebraMap _ _ ((X.ρ q).character σ)) (g := fun σ => n * S.total q σ)
    ((continuous_algebraMap _ _).comp (continuous_linear (X.continuous q) _)) (continuous_const.mul (S.continuous_total q)) <|
    eventually_frobs.2 <| by
      filter_upwards [eventually_frobs.1 (X.compatible 2 q), S.total_frob 2, S.total_frob q] with v a b c σ hσ
      obtain ⟨t, a, a'⟩ := a σ hσ
      have := h σ
      rw [a, b σ hσ, map_intCast] at this
      rw [a', c σ hσ, map_intCast]
      have : (t : ℚ) = n * Algebra.trace ℚ M (-(S.Q v).nextCoeff) := Rat.cast_injective (α := PadicAlgCl 2) (by push_cast; exact this)
      simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] using congrArg (Rat.cast (K := PadicAlgCl q)) this
  refine nonempty_equiv (semisimple_overClosure (X.semisimple q)) (semisimple_pi _ fun _ => inferInstance) (funext fun σ => ?_)
  rw [character_overClosure, character_pi, eq]
  simp [total, Fintype.sum_prod_type, Finset.mul_sum]

theorem Has.hasModule (h : S.Has X n) : X.A.HasModule fun i : (M →+* PadicAlgCl q) × Fin n => S.ρ q i.1 :=
  ⟨_, _, ⟨X.S q⟩, (h.equiv q).map (·.trans (directSumEquiv _).symm)⟩

omit [Chebotarev] in
theorem Has.dim (h : S.Has X n) : X.g = n * finrank ℚ M := by
  have := h 1
  simp only [total, char_one, finrank_fin_fun, map_natCast, Finset.sum_const, Finset.card_univ,
    NumberField.Embeddings.card, nsmul_eq_mul] at this
  have : 2 * X.g = n * (finrank ℚ M * 2) := by exact_mod_cast this
  linarith

end Compatible
end ShtukaTheory.Abelian.TateModuleRepresentations
