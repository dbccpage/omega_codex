import Gln.GaussianModel.Foundations.SlidingFunctions.Purity.Recurrence

namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Motives Systems Rankin
variable [Calculus] [IntegerFacts] [Relations]

theorem Rankin.pureSystem {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] [Cancellation ℓ] (S : System k ℓ) (ι) :
    PureSystem S ι where
  norm_eigen m h g f i _ e := norm_map_eigen m h g f i e 1
  hasWeight_iff := hasWeight_iff
  conj_eq m h f := by rw [mul_cyclo_zpow, conj_eq m h f]
  conjugates m c := ⟨mult_conjugates m c, fun _ => ⟨fun h => ofWeight_conjugates m h c, fun h =>
    have ⟨_, k⟩ := ofWeight_of_mem m; (ofWeight_conjugates m k c).unique h (isIrr_of_mem c.mem) ▸ k⟩⟩
  pure of h := (exists_pure of h).imp fun _ => And.left
  recurs r h := by
    obtain ⟨S', e, dim, good⟩ := exists_induced S ι
    obtain ⟨M, of, t⟩ := Links.exists_coefs (S := S') (dim ▸ Nat.mul_pos (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) r)
    obtain ⟨Q, k⟩ := recurs (ι := ι) of t (e ▸ h.induce)
    exact ⟨S', M, Q, e, of, t, dim ▸ k, fun p σ g f => ⟨(Links.coefs_good of).2 (good g), e ▸ cast_int ι of (good g) f⟩⟩

theorem Weights.of {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z)
    (h : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ (R : Digits L ℓ) (c : Lead R), Tate T c ∧
      ∀ (S : System ⊥ ℓ) (M : Coefs ℓ), M.IsModuleOfSystem S → M.t = 0 → Space T c M ∧ MeansSlide T c M ∧ TraceLocalUpperBound T M) : Weights := by
  have (ℓ : ℕ) [Fact ℓ.Prime] : Cancellation ℓ := by obtain ⟨R, c, _, k⟩ := h ℓ; exact cancellation T c k
  exact { motives := pureMotives, system := pureSystem, purity := Rankin.purity, traceFields := Rankin.traceFields }

end GaussianFoundations.SlidingFunctions
