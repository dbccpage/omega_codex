import Gln.Reciprocity.FontaineMazur.Local.Parameters.WeilDeligne.Twists
import Gln.Reciprocity.FontaineMazur.Local.Parameters.WeilDeligne.Invariants
import Gln.Reciprocity.FontaineMazur.Local.Parameters.WeightCount.Main
import Gln.Reciprocity.FontaineMazur.Local.Parameters.WeilKernel
import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.Eigenspace
import Gln.Reciprocity.FontaineMazur.Local.Towers.ListTower
import Gln.Reciprocity.FontaineMazur.Local.Parameters.Conductor

open MeasureTheory FontaineMazurTheory.Character

namespace FontaineMazurTheory.Local.Parameters

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime] {𝔔 : ∀ p, PrimeAbove Ω p}
  {σ : PadicAlgCl ℓ →+* ℂ} {𝒮 : Set (Parameter 𝔔)} {P : Parameter 𝔔} {bad : Finset ℕ} {w : ℕ} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ}
  {p : Nat.Primes} {n : Type} [Fintype n] [DecidableEq n]

theorem WeilDeligne.IsTransported.dominates {W : WeilDeligne (𝔔 p) (PadicAlgCl ℓ) n} (moved : W.IsTransported σ w τ)
    (h : IsComplete σ 𝒮) (ar : IsArithmetic bad ⊤ w τ) (belongs : Belongs σ 𝒮 w τ P) : P.Dominates p (normalise σ w W.trace) := by
  obtain ⟨M, mean, mult⟩ := W.exists_multiset σ w
  refine ⟨M, mean, fun ω unit => ?_⟩
  by_cases m : ω ∈ M
  swap; · simp [m]
  obtain ⟨α, μ, value, has, le⟩ := mult ω m (ne_zero_of_norm_ne_zero (by simp [unit]))
  obtain ⟨_, G, _, _, K, _, _, T, X, windows, -, -, ⟨members⟩, real⟩ := exists_listTower ar.ell_mem (fun _ : Unit => ar) σ
  obtain ⟨r, U, real⟩ := real ()
  have conductor : T.LogConductor := h.logConductor members
  have cont : Continuous U := continuous_matrix fun a b => continuous_iff_continuousAt.2 fun k => by
    obtain ⟨C, lip⟩ := real.lipschitz
    exact tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ => norm_nonneg _) (lip · k a b) <|
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
  exact le.trans <| Nat.add_le_add_left (T.le_count p.2 unit.ge cont (fun _ _ => real.map_mul trivial trivial)
    (E := fun v => localEigenspace (T.kernel v) p U ω) (fun _ _ => .rfl) (h.norm_root_le ar belongs p)
    (fun _ => (real.hasCharacter ar).integral_ofDegree h.toIsSystem belongs p) (moved T windows conductor real value unit has)) _

theorem LocalFunctor.exists_dominates (F : LocalFunctor σ (𝔔 p)) (h : IsComplete σ 𝒮) (ar : IsArithmetic bad ⊤ w τ) (mem : τ ∈ F.domain) :
    ∃ P, Belongs σ 𝒮 w τ P ∧ P.Dominates p (normalise σ w (F.trace τ)) := by
  suffices IsTrace ⊤ τ ∧ (τ ∈ F.domain → ∃ (P : _) (t : ℕ → (𝔔 p).group → ℂ), Belongs σ 𝒮 w τ P ∧ P.Dominates p t ∧
      ∀ j > 0, Integrable (t j) ((𝔔 p).measure j) ∧ ∀ φ, HasDegree j φ → normalise σ w (F.trace τ) j φ = t j φ) from
    have ⟨P, t, b, ⟨M, mean, le⟩, eq⟩ := this.2 mem
    ⟨P, b, M, fun j pos => (PrimeAbove.integral_congr (eq j pos).2).trans (mean j pos), le⟩
  obtain ⟨m, χ, parts, sum⟩ := ar.isTrace.exists_eq_sum
  rw [sum]
  induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
  | empty =>
    refine ⟨isTrace_zero, fun mem => ⟨0, 0, ⟨zero_mem _, .of_forall fun _ _ _ _ => by simp⟩, ⟨0, by simp⟩, fun j pos => ⟨integrable_zero .., fun φ deg => ?_⟩⟩⟩
    have : F.trace 0 j φ = 0 := by simpa using (F.add isTrace_zero isTrace_zero (by simpa using mem)).2 j φ pos deg
    simp [normalise, this]
  | cons i s _ ih =>
    rw [Finset.sum_cons]
    have ar := ar.of_isSummand (parts i).2
    refine ⟨ar.isTrace.add ih.1, fun mem => ?_⟩
    obtain ⟨Q, t, c, ⟨M', mean', le'⟩, rest⟩ := ih.2 (F.add ih.1 ar.isTrace (by rwa [add_comm])).1
    obtain ⟨mem, add⟩ := F.add ar.isTrace ih.1 mem
    obtain ⟨r, W, moved, eq⟩ := F.transport ar (parts i).1 mem
    obtain ⟨P, b⟩ := h.exists_belongs ar
    obtain ⟨M, mean, le⟩ := WeilDeligne.IsTransported.dominates moved h ar b
    refine ⟨_, normalise σ w W.trace + t, WeilDeligne.belongs_add b c, ⟨M + M', fun j pos => ?_, fun ω unit => ?_⟩,
      fun j pos => ⟨(W.integrable σ w pos).add (rest j pos).1, fun φ deg => ?_⟩⟩
    · simp [integral_add (W.integrable σ w pos) (rest j pos).1, mean j pos, mean' j pos]
    · simp only [Parameter.roots_add, Multiset.count_add]; linarith [le ω unit, le' ω unit]
    · simp only [Pi.add_apply, ← (rest j pos).2 φ deg, normalise, add j φ pos deg, eq j φ pos deg, map_add, add_div]

theorem LocalFunctor.traceOn_eq (F : LocalFunctor σ (𝔔 p)) (h : IsComplete σ 𝒮) (ar : IsArithmetic bad ⊤ w τ) (mem : τ ∈ F.domain)
    (belongs : Belongs σ 𝒮 w τ P) (W : WeilDeligne (𝔔 p) (PadicAlgCl ℓ) n) (rank : τ 1 = Fintype.card n)
    (trace : ∀ j φ, 0 < j → HasDegree j φ → F.trace τ j φ = W.trace j φ)
    (pure : ∀ j φ, 0 < j → HasDegree j φ →
      ∃ M : ℕ, Monodromy.HasBounds ((((p : ℕ) ^ j : ℕ) : PadicAlgCl ℓ) ^ M • W.act j φ) W.N ((p : ℕ) ^ j) (w + 2 * M)) :
    (∀ a ∈ P.finite p, a.shift.re = 0) ∧ ∀ k j φ, 0 < j → HasDegree j φ →
      ∃ keeps : ∀ v ∈ LinearMap.ker (W.N ^ k).mulVecLin, (W.act j φ).mulVecLin v ∈ LinearMap.ker (W.N ^ k).mulVecLin,
        P.traceOn p k j φ = σ (LinearMap.trace _ _ ((W.act j φ).mulVecLin.restrict keeps)) / (√(p : ℕ) : ℝ) ^ (j * w) := by
  replace pure j φ pos deg := WeilDeligne.HasWeights.of_twist (pure j φ pos deg).choose_spec
  have bounded := h.isBounded belongs.mem
  have card : Fintype.card n = P.rank := by
    obtain ⟨q, eq⟩ := belongs.traces.exists
    simpa [bounded.trace_one, rank] using (eq 0 1 hasDegree_one).symm
  have has : F.Has 𝒮 w τ (normalise σ w W.trace) (P.trace p) :=
    ⟨⟨_, ar⟩, mem, fun j φ pos deg => by simp only [normalise, trace j φ pos deg], P, belongs, fun _ _ _ => rfl⟩
  have tempered : IsTemperedCharacter (normalise σ w W.trace) P.rank := card ▸ WeilDeligne.isTemperedCharacter σ pure
  have count := tempered.matches_of_dominates bounded fun i H hH => ?_
  · exact ⟨count.1, fun k j φ pos deg => ⟨_, ((count.2 j φ pos deg).2 _ (card ▸ W.hasEigenvalues σ w deg) k).trans
      (WeilDeligne.sum_sub_eigenvalues σ (pure j φ pos deg) k)⟩⟩
  obtain ⟨_, special⟩ := F.exists_has_special h i
  obtain ⟨⟨_, ar⟩, mem, galois, Q, c, eq⟩ := (has.mul h special).mul h (F.has_fixedCount h hH)
  obtain ⟨R, b, M, mean, le⟩ := F.exists_dominates h ar mem
  exact ⟨R, h.isBounded b.mem, fun j φ _ deg => (h.trace_eq b c deg).trans (eq j φ deg), M,
    fun j pos => (PrimeAbove.integral_congr (galois j · pos)).symm.trans (mean j pos), le⟩

end FontaineMazurTheory.Local.Parameters
