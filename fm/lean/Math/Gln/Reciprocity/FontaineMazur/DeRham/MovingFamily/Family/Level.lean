import Gln.Reciprocity.FontaineMazur.Traces.Galois.BoundedConductor
import Gln.Reciprocity.FontaineMazur.Registers.Main

noncomputable section

open NumberField Finset Real FontaineMazurTheory.Traces FontaineMazurTheory.Traces.Galois FontaineMazurTheory.Registers
open scoped BigOperators

namespace FontaineMazurTheory.DeRham.Moving

theorem hasFibres_of_le {M : Model} {A : Type} [Finite A] [Nonempty A] {σ} {x : M.Point A} {C C' first : ℕ} {γ : ℝ}
    (h : M.HasFibres C first γ σ x) (two : 2 ≤ γ) (le : C ≤ C') : M.HasFibres C' first γ σ x := by
  have power {L} (hL : γ ≤ L) : L ^ C ≤ L ^ C' := pow_le_pow_right₀ (by linarith) le
  have depth {L b ν p} (hL : γ ≤ L) (hb : 0 < b) (hν : 0 < ν) (v : M.Place p) (y z : M.Point A) :
      (M.atDepth v (b * ν / (γ + log L) ^ C')).dis y z ≤ (M.atDepth v (b * ν / (γ + log L) ^ C)).dis y z := by
    have : 0 ≤ log L := log_nonneg (by linarith)
    exact M.atDepth_dis_mono v (by positivity)
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (power (by linarith))) y z
  refine ⟨fun hL hw one hb hν => ?_, fun hL hw one hb hν p hp ge j hj => ?_⟩
  · obtain ⟨u, s, ht, few, near⟩ := h.exists_fibre hL hw one hb hν
    exact ⟨u, s, M.height_mono ht (by grw [power hL]), few.trans (by grw [power hL]), fun p hp ge out j hj =>
      (expect_le_expect fun v _ => depth hL hb hν v _ _).trans (near p hp ge out j hj)⟩
  · exact (expect_le_expect fun v _ => depth hL hb ((pow_pos (by linarith) _).trans_le hν) v _ _).trans
      (h.of_large hL hw one hb ((power hL).trans hν) p hp ge j hj)

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {first : ℕ}

abbrev largeRep [IsAlgClosed Ω] {ℓ r : ℕ} [Fact ℓ.Prime] {ρ : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) ℤ_[ℓ]} (C : ℕ)
    (h : UPlus) (hρ : Continuous ρ) (unramified : UnramifiedFrom first ρ.ker) (rank : ¬ℓ ∣ r) : Rep where
  toFrobGroup := frobGroup Ω (first + h.choose + ℓ + 1) (h.choose + C)
  ℓ := ℓ
  r := r
  not_dvd := rank
  ρ := ρ
  χ := normCharacter Ω ℓ
  χ_frob := (toRep h hρ unramified rank).χ_frob
  exists_level := (toRep h hρ unramified rank).exists_level.imp fun _ level n => (level n).map fun M =>
    ⟨M.toModel, M.two_le, M.first_le, M.φ, M.isConj, M.central, fun act le _ mark =>
      hasFibres_of_le (M.hasFibres act le mark) M.two_le le_self_add⟩
  equidistributed n := equidistributed _ (isOpen_ker_matrixMod n hρ)
    (unramified.mono (by omega) (ker_le_ker_matrixMod ρ n))

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] [Algebra F Ω]

variable (Ω) in
theorem exists_lift (p : ℕ) (v : frobenii (Primes.ramified F) (Primes.law F) p) :
    ∃ σ, restrict Ω F σ = v ∧ (p.Prime ∧ p ∉ Primes.ramified F → IsConj (Primes.frob Ω p) σ) := by
  by_cases good : p.Prime ∧ p ∉ Primes.ramified F
  · obtain ⟨τ, eq⟩ := (Primes.isFrobenius_frob Ω good.1).exists_conj_eq (g := v.1) good.2
      ((mem_frobenii good.1 good.2).1 v.2)
    exact ⟨_, eq, fun _ => isConj_iff.2 ⟨τ, rfl⟩⟩
  · exact (restrict_surjective Ω F _).imp fun _ eq => ⟨eq, fun h => (good h).elim⟩

variable {Λ : DepthSpace} {P : PrimeDepths Λ} (V : PlaceDepths P (Primes.ramified F) (Primes.law F)) (G : Ground Λ)
  [Registers G] {C : ℕ} {γ : ℝ} {U : Subgroup Gal(Ω/ℚ)}

abbrev groundLevel (le : (restrict Ω F).ker ≤ U) (two : 2 ≤ γ) (first_le : first ≤ γ)
    (small : ∀ p ∈ Primes.ramified F, p < first)
    (fibres : ∀ {A : Type} [Finite A] [Nonempty A] (act : Gal(F/ℚ) →* Equiv.Perm A) (x : Point G A),
      G.points.IsMark x → (V.model G).HasFibres C first γ (fun _ v => act v.1) x) :
    (frobGroup Ω first C).Level U γ where
  toModel := V.model G
  two_le := two
  first_le := first_le
  φ p v := (exists_lift Ω p v).choose
  isConj good v := (exists_lift Ω _ v).choose_spec.2 ⟨good.1, fun h => (small _ h).not_ge good.2⟩
  central {p} good f hf g := by
    obtain ⟨f, rfl⟩ := (Function.factorsThrough_iff (f := restrict Ω F) f).1 fun a b eq => by
      simpa using (hf a (a⁻¹ * b) (le (by simp [eq]))).symm
    have law := V.expect_frobenii good.1 fun h => (small _ h).not_ge good.2
    simp only [Function.comp_apply, map_mul, map_inv, fun v => (exists_lift Ω (F := F) p v).choose_spec.1]
    refine (law fun k => f (restrict Ω F g * k * (restrict Ω F g)⁻¹)).trans (Eq.trans ?_ (law f).symm)
    exact Fintype.sum_equiv (MulAut.conj (restrict Ω F g)).toEquiv _ _ fun k => by simp [Primes.law_conj]
  hasFibres act h x mark := by
    obtain ⟨act, rfl⟩ : ∃ a : Gal(F/ℚ) →* _, a.comp (restrict Ω F) = act :=
      ⟨(restrict Ω F).liftOfSurjective (restrict_surjective Ω F) ⟨act, le.trans h⟩, by simp⟩
    simpa only [MonoidHom.comp_apply, fun p v => (exists_lift Ω (F := F) p v).choose_spec.1] using fibres act x mark

end FontaineMazurTheory.DeRham.Moving
