import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Basic

noncomputable section
namespace GaussianFoundations.Points.Construction.FlatSheaf
open Lin.Sub Filter Topology
variable {Z : Flow} {S : Zeros.Spectrum Z} {k : Type} [Field k] {U : Type} [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U]
  {K K' : Lin} [Ranked K] [Module k K.M] [Linear k K] [Ranked K'] [Module k K'.M] [Linear k K'] {N : Submodule ℝ S.N} [IsProbeSpace N]
  (W : FlatSheaf k U K) (G : FlatSheaf k (U × N) K') (Λ : Emb K K') (T : ℝ → K'.Sub Unit) (A : ℝ)

structure Layered : Prop where
  scalars : Λ.KeepsScalars k
  mono : Monotone T
  neutral (v a) : G.Neutral (v, 0) (T a)
  fin {ι : Type} [Finite ι] {Y : K.Sub ι} {v} : W.Fin v Y → G.Fin (v, 0) (Λ Y)
  rk_eq {ι : Type} [Finite ι] (Y : K.Sub ι) {a} : 0 ≤ a → a ≤ A → A * rk (Λ Y ⊓ (T a).pow ι) = a * rk Y
  h0_eq {ι : Type} [Finite ι] {Y' Y : K.Sub ι} {v a' a} : W.Fin v Y' → W.Fin v Y → Y' ≤ Y → 0 ≤ a' → a' ≤ a → a ≤ A → ∀ t,
    A * G.h0 (v, 0) (Λ Y' ⊓ (T a).pow ι ⊔ (T a').pow ι) (Λ Y ⊓ (T a).pow ι ⊔ (T a').pow ι) t = (a - a') * W.h0 v Y' Y t
  descend {ι : Type} [Finite ι] {Y : K.Sub ι} {X : K'.Sub ι} {v a' a} {s b m : ℝ} : 0 ≤ b →
    (∀ E, W.Fin v E → s * rk E - W.ht v E - b * exc E Y ≤ m) → 0 ≤ a' → a' ≤ a → a ≤ A → G.Fin (v, 0) X → (T a').pow ι ≤ X → X ≤ (T a).pow ι →
      A * (s * (rk X - rk ((T a').pow ι)) - G.ht (v, 0) X - b * exc X (Λ Y ⊓ (T a).pow ι ⊔ (T a').pow ι)) ≤ (a - a') * m

structure Condition (x : U) (B : ℝ) (C : Lax K K') : Prop where
  inf {ι : Type} [Finite ι] (X Y : K.Sub ι) : C (X ⊓ Y) = C X ⊓ C Y
  kcomap {ι κ : Type} [Finite ι] [Finite κ] (f : Matrix κ ι k) (Y : K.Sub κ) : C (Y.scalarComap f) = (C Y).scalarComap f
  ht_le {ι : Type} [Finite ι] {Y : K.Sub ι} {v} (φ) : W.Neutral v Y → G.Fin (v, φ) (C Y) ∧ G.ht (v, φ) (C Y) ≤ Nat.card ι * ‖φ.1‖ ^ 2 / A
  rk_le {ι : Type} [Finite ι] {Y : K.Sub ι} {a} : W.Fin x Y → a ≤ A → A * rk (C Y ⊓ (T a).pow ι) ≤ W.h0 x ⊥ Y a + W.h0 x Y ⊤ (a - B)

variable {W G Λ T A} [Complete K']

private theorem exists_tendsto {ι : Type} [Finite ι] {X : ℕ → K'.Sub ι} (h : Antitone X) : ∃ Y, Tendsto X atTop (𝓝 Y) := by
  have t := (tendsto_atTop_ciInf (f := fun n => rk (X n)) (fun _ _ l => rk_mono (h l)) ⟨0, by simp [lowerBounds]⟩).cauchySeq
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε p => (Metric.cauchySeq_iff'.1 t ε p).imp fun n e m l => ?_)
  rw [dist_of_le (h l)]; exact (abs_sub_lt_iff.1 (e m l)).2

theorem Layered.exists_untwisted (h : W.Layered G Λ T A) {x : U} {Φ : Emb K K'} [Φ.KeepsScalars k] {C : ℕ → Lax K K'} (pos : 0 < A)
    (fin_Φ : ∀ {ι : Type} [Finite ι] {Y : K.Sub ι} {v} φ, W.Fin v Y → G.Fin (v, φ) (Φ Y))
    (h0_Φ : ∀ {ι : Type} [Finite ι] {Y' Y : K.Sub ι} {v} φ, W.Fin v Y' → W.Fin v Y → Y' ≤ Y → G.h0 (v, φ) (Φ Y') (Φ Y) = W.h0 v Y' Y)
    (rk_Φ : ∀ {ι : Type} [Finite ι] {Y : K.Sub ι} {a}, W.Fin x Y → a ≤ A → A * rk (Φ Y ⊓ (T a).pow ι) ≤ W.h0 x ⊥ Y a + W.h0 x Y ⊤ (a - A))
    (fin_Λ : ∀ {ι : Type} [Finite ι] φ (Y : K.Sub ι), G.Fin (0, φ) (Λ Y))
    (neutral_Λ : ∀ {ι : Type} [Finite ι] {Y : K.Sub ι} {v}, W.Neutral v Y → G.Neutral (v, 0) (Λ Y))
    (fin_T : ∀ p a, G.Fin p (T a)) (c : ∀ n : ℕ, W.Condition G T A x (A + n) (C n))
    (anti : ∀ {ι : Type} [Finite ι] (Y : K.Sub ι), Antitone (C · Y)) (le : ∀ {ι : Type} [Finite ι] (Y : K.Sub ι), C 0 Y ≤ Φ Y)
    (lower : ∀ {ι : Type} [Finite ι] {Y : K.Sub ι} {a}, W.Fin x Y → a ≤ A → ∃ E ≤ Λ Y ⊓ (T a).pow ι, (∀ n, E ≤ C n Y) ∧ W.h0 x ⊥ Y a ≤ A * rk E) :
    have := h.scalars
    ∃ (Γ : Lax K K') (_ : Γ.KeepsScalars k) (R : W.Untwisted x N A), R.toValues = ⟨K', G, Φ, Γ, T, Λ⟩ ∧
      ∀ {ι : Type} [Finite ι] {Y : K.Sub ι} {E}, E ≤ Λ Y → (∀ n, E ≤ C n Y) → E ≤ Γ Y := by
  intro
  choose D t using fun {ι : Type} [Finite ι] (Y : K.Sub ι) => exists_tendsto (anti Y)
  have low {ι : Type} [Finite ι] (Y : K.Sub ι) (n) : D Y ≤ C n Y := (anti Y).le_of_tendsto (t Y) n
  let Γ : Lax K K' := ⟨fun Y => Λ Y ⊓ D Y, fun {ι} _ => by simpa [eq_comm] using t (ι := ι) ⊤, by simp, fun {_ _ _ _ f X Y} l => inf_le_inf (Λ.le_comap l) <|
    le_of_tendsto_of_tendsto' (t X) (((continuous_comap f).tendsto _).comp (t Y)) fun n => (C n).le_comap l⟩
  have e {ι : Type} [Finite ι] (Y : K.Sub ι) : Γ Y = Λ Y ⊓ D Y := rfl
  have kc {ι κ : Type} [Finite ι] [Finite κ] (f : Matrix κ ι k) (Y : K.Sub κ) : Γ (Y.scalarComap f) = (Γ Y).scalarComap f := by
    rw [e, e, scalarComap_inf, Λ.map_kcomap, tendsto_nhds_unique ((t _).congr fun n => (c n).kcomap f Y) (((continuous_scalarComap f).tendsto _).comp (t Y))]
  have sc : Γ.KeepsScalars k := ⟨fun l => (Γ.mono l).trans (kc ..).le⟩
  have ge {ι : Type} [Finite ι] {Y : K.Sub ι} {E} (l : E ≤ Λ Y) (l' : ∀ n, E ≤ C n Y) : E ≤ Γ Y := le_inf l (ge_of_tendsto' (t Y) l')
  have ht {ι : Type} [Finite ι] {Y : K.Sub ι} {v} (φ) (n : W.Neutral v Y) := G.fin_of_tendsto (t Y) tendsto_const_nhds (.of_forall fun m => (c m).ht_le φ n)
  have leΦ {ι : Type} [Finite ι] (Y : K.Sub ι) : Γ Y ≤ Φ Y := inf_le_right.trans ((low Y 0).trans (le Y))
  have rank {ι : Type} [Finite ι] {Y : K.Sub ι} {a} (f : W.Fin x Y) (l : a ≤ A) : A * rk (Γ Y ⊓ (T a).pow ι) = W.h0 x ⊥ Y a := by
    obtain ⟨E, m, m', r⟩ := lower f l
    refine le_antisymm ?_ (r.trans (by gcongr; exact le_inf (ge (m.trans inf_le_left) m') (m.trans inf_le_right)))
    have z : Tendsto (fun n : ℕ => a - (A + n)) atTop atBot :=
      tendsto_atBot_add_const_left _ a (tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_left _ A tendsto_natCast_atTop_atTop))
    refine (ge_of_tendsto' (((W.tendsto_h0 (W.isBundleQuotientAlong_top f)).comp z).const_add _) fun n => le_trans ?_ ((c n).rk_le f l)).trans (add_zero _).le
    gcongr; exact inf_le_right.trans (low Y n)
  refine ⟨Γ, sc, ⟨⟨K', G, Φ, Γ, T, Λ⟩, pos, fin_Φ, h0_Φ, fun X Y => ?_, kc, leΦ, fun _ => inf_le_left, h.mono, fin_T, h.neutral, rank, fun f l z => ?_,
    fun φ Y => ?_, fun n => ?_, h.fin, h.rk_eq, h.h0_eq, h.descend⟩, rfl, ge⟩
  · change Γ _ = Γ X ⊓ Γ Y
    rw [e, e, e, Λ.map_inf, tendsto_nhds_unique ((t _).congr fun n => (c n).inf X Y) ((t X).inf_nhds (t Y)), inf_inf_inf_comm]
  · exact eq_of_le_of_rk_le (inf_le_inf_right _ (leΦ _)) (le_of_mul_le_mul_left ((rk_Φ f l).trans (by rw [z, add_zero]; exact (rank f l).ge)) pos)
  · exact Class.inf _ (fin_Λ φ Y) (ht φ (W.neutral_zero Y)).1
  · exact Class.inf _ (neutral_Λ n) (G.neutral_iff_le.2 (by simpa using ht 0 n))

end GaussianFoundations.Points.Construction.FlatSheaf
