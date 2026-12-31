import Gln.Reciprocity.FontaineMazur.Ground.Slope.Morphism
import Gln.ForMathlib.ValuedLattice.RealFiltration.Basic

noncomputable section

open Set Filter Topology MetricLattice

namespace FontaineMazurTheory

open Bundle

variable {Λ : DepthSpace} {E F : Bundle Λ} {S' S : E.Sub} {a c m : ℝ} (f : E.Sub → ℝ) [IsDegree f]

theorem le_slopeExcess_of_subadditive (hS : FinLE S' S) (Φ : E.Sub → E.Sub → ℝ) (hm : 0 ≤ m)
    (sub : ∀ X Y Z, FinLE X Y → FinLE Y Z → Φ X Z ≤ Φ X Y + Φ Y Z)
    (bound : ∀ X Y s, a ≤ s → SlopesLE f X Y s → Φ X Y ≤ (c + m * (s - a)) * (val Y - val X))
    (small : ∀ ε > 0, ∃ C, ∀ X, FinLE S' X → X ≤ S → Φ S' X ≤ ε + C * (val X - val S')) :
    Φ S' S ≤ c * (val S - val S') + m * slopeExcess f S' S a := by
  suffices key : ∀ ε > 0, Φ S' S ≤ ε + (c + m * ε) * (val S - val S') + m * slopeExcess f S' S a by
    have cont : Continuous fun ε : ℝ => ε + (c + m * ε) * (val S - val S') + m * slopeExcess f S' S a := by
      fun_prop
    simpa using ge_of_tendsto (cont.continuousWithinAt (s := Ioi 0) (x := 0)) (eventually_nhdsWithin_of_forall key)
  intro ε pos
  obtain ⟨C, hC⟩ := small ε pos
  obtain ⟨A, hA⟩ : ∃ A : ℕ → E.Sub, ∀ n, A n = harderNarasimhanStep f S' S (a + n * ε) := ⟨_, fun _ => rfl⟩
  have ge (n : ℕ) : a ≤ a + n * ε := le_add_of_nonneg_right (by positivity)
  have low (n) : SlopesGE f S' (A n) a := hA n ▸ (slopesGE_harderNarasimhanStep f hS _).mono (ge n)
  have up (n) : SlopesLE f (A n) S (a + n * ε) := hA n ▸ slopesLE_harderNarasimhanStep f hS _
  have main (n) : Φ (A n) S ≤ (c + m * ε) * (val S - val (A n)) +
      m * (slopeExcess f S' S a - (f (A n) - f S' - a * (val (A n) - val S'))) := by
    induction n with
    | zero =>
      have h₁ := bound _ _ _ (ge 0) (up 0)
      have h₂ := mul_nonneg (mul_nonneg hm pos.le) (sub_nonneg.2 (val_mono (up 0).le))
      simp only [hA, Nat.cast_zero, zero_mul, add_zero, slopeExcess_eq_harderNarasimhanStep f hS] at h₁ h₂ ⊢
      linarith
    | succ n ih =>
      have le : a + n * ε ≤ a + (n + 1 : ℕ) * ε := by push_cast; linarith
      have l := slopesLE_harderNarasimhanStep_harderNarasimhanStep f hS le
      have g := slopesGE_harderNarasimhanStep_harderNarasimhanStep f hS le
      rw [← hA, ← hA] at l g
      have h₁ := bound _ _ _ (ge _) l
      push_cast at h₁
      linarith [sub _ _ _ l.finLE (up n).finLE, mul_le_mul_of_nonneg_left g.le_deg hm]
  have lim : Tendsto A atTop (𝓝 S') := by
    rw [funext hA]
    exact (tendsto_harderNarasimhanStep_atTop f hS).comp
      (tendsto_atTop_add_const_left _ a (tendsto_natCast_atTop_atTop.atTop_mul_const pos))
  have cont : Continuous fun X : E.Sub =>
      ε + C * (val X - val S') + (c + m * ε) * (val S - val X) + m * slopeExcess f S' S a := by fun_prop
  refine (ge_of_tendsto' ((cont.tendsto _).comp lim) fun n => ?_).trans_eq (by ring)
  dsimp only [Function.comp]
  linarith [main n, sub _ _ _ (low n).finLE (up n).finLE, hC _ (low n).finLE (up n).le,
    mul_le_mul_of_nonneg_left (low n).le_deg hm]

theorem exists_slopeExcess_le_of_inf_eq (hS : FinLE S' S) (a : ℝ) {ε : ℝ} (pos : 0 < ε) :
    ∃ C, ∀ X' X : E.Sub, X.FinDeg → X ≤ S → X ⊓ S' = X' → slopeExcess f X' X a ≤ ε + C * (val X - val X') := by
  obtain ⟨s, hs, le⟩ := (((tendsto_slopeExcess f hS).eventually_le_const pos).and (eventually_ge_atTop a)).exists
  refine ⟨s - a, fun X' X hX h₁ e => ?_⟩
  have fin : FinLE X' X := e ▸ ⟨inf_le_left, hX.inf hS.finDeg_left, hX⟩
  linarith [slopeExcess_le_add_mul f fin le, slopeExcess_le_of_inf_eq f hX hS h₁ e s]

theorem le_map_harderNarasimhanStep_of_forall_lt (hS : FinLE S' S) {φ : E.Sub → F.Sub} (cont : Continuous φ) {V : F.Sub}
    (h : ∀ s < a, V ≤ φ (harderNarasimhanStep f S' S s)) : V ≤ φ (harderNarasimhanStep f S' S a) := by
  have lim := (antitone_harderNarasimhanStep (f := f) (S' := S') (S := S)).tendsto_nhdsLT_iInf a
  rw [iInf_harderNarasimhanStep f hS] at lim
  exact ge_of_tendsto ((cont.tendsto _).comp lim) (eventually_nhdsWithin_of_forall h)

theorem harderNarasimhanStep_map_of_slopes {g : F.Sub → ℝ} [IsDegree g] (hS : FinLE S' S) {φ : E.Sub → F.Sub}
    (cont : Continuous φ) (le : ∀ X Y s, SlopesLE f X Y s → SlopesLE g (φ X) (φ Y) s)
    (ge : ∀ X Y s, SlopesGE f X Y s → SlopesGE g (φ X) (φ Y) s) (a : ℝ) :
    harderNarasimhanStep g (φ S') (φ S) a = φ (harderNarasimhanStep f S' S a) := by
  have l (s) := le _ _ _ (slopesLE_harderNarasimhanStep f hS s)
  have r (s) := ge _ _ _ (slopesGE_harderNarasimhanStep f hS s)
  exact le_antisymm (le_map_harderNarasimhanStep_of_forall_lt f hS cont fun s lt => (l s).harderNarasimhanStep_le (r s).le le_rfl lt)
    ((r a).le_harderNarasimhanStep (l a).le)

end FontaineMazurTheory
