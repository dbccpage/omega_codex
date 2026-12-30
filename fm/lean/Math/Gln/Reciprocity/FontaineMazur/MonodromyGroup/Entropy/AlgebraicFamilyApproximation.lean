import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Entropy.ShortPolynomialDetermination

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

open Entropy

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {𝓠 : Filter ℕ} {ε η : ℝ} {A : ℕ → ℝ → G.Sub} {X : ℝ → G.Sub}

variable (P 𝓠) in
def NearFine (X : ℝ → G.Sub) (ε : ℝ) : Prop :=
  ∃ (g : ℕ ↪ ℕ) (ι : Type) (F : Filter ι) (B : ι → ℝ → G.Sub), F.NeBot ∧ Fine P atTop 𝓠 F B ∧
    ∀ᶠ i in F, ∀ᶠ u in atTop, dist (X u) ((G.rename g).sub (G.tensor.left (B i u))) ≤ ε

variable [IsThick 𝓠] (base : G.HasBaseCurve P)
include base

theorem Fine.nearFine {ι : Type} {F : Filter ι} {A : ι → ℝ → G.Sub} (hA : Fine P atTop 𝓠 F A) (hε : 0 < ε) (g : ℕ ↪ ℕ) :
    ∀ᶠ i in F, NearFine P 𝓠 (fun u => (G.rename g).sub (G.tensor.left (A i u))) ε := by
  obtain ⟨k, n, F', neBot, le, built⟩ := hA.exists_built base hε
  obtain ⟨f, hf⟩ := exists_trans_eq (IndexRelabelling.even.trans IndexRelabelling.even) (b := IndexRelabelling.even.trans g) (c := IndexRelabelling.odd.trans g)
    fun m n => by simp; omega
  filter_upwards [built.curry] with i h
  obtain ⟨B, hB⟩ := skolem.1 h
  refine ⟨f, _, F', B, neBot, ((fine_productOf hA k).comp (tendsto_id.mono_left le)).built (hB.mono fun _ h => h.1),
    hB.mono fun j h => h.2.mono fun u hu => ?_⟩
  simp only [G.left_eq] at hu ⊢
  rwa [G.rename_rename_sub _ g, ← hf, ← G.rename_rename_sub, ← G.rename_rename_sub, Embedding.dist_sub, Embedding.dist_sub,
    dist_comm]

theorem NearFine.exists_next (h : NearFine P 𝓠 X ε) (hη : 0 < η) :
    ∃ Y : ℝ → G.Sub, NearFine P 𝓠 Y η ∧ ∀ᶠ u in atTop, dist (X u) (Y u) ≤ ε := by
  obtain ⟨g, ι, F, B, _, fine, near⟩ := h
  obtain ⟨i, h⟩ := ((fine.nearFine base hη g).and near).exists
  exact ⟨_, h⟩

theorem NearFine.exists_algebraic (h : NearFine P 𝓠 X (ε / 2)) (hε : 0 < ε) :
    ∃ B : ℝ → G.Sub, Algebraic P atTop 𝓠 B ∧ ∀ᶠ u in atTop, dist (B u) (X u) ≤ ε := by
  choose! next near step using fun (k : ℕ) (X : ℝ → G.Sub) (h : NearFine P 𝓠 X (ε / 2 / 2 ^ k)) =>
    h.exists_next base (show 0 < ε / 2 / 2 ^ (k + 1) by positivity)
  let Y : ℕ → ℝ → G.Sub := Nat.rec X next
  have hY (k) : NearFine P 𝓠 (Y k) (ε / 2 / 2 ^ k) := by
    induction k with
    | zero => rwa [pow_zero, div_one]
    | succ k ih => exact near k _ ih
  obtain ⟨B, lim⟩ := exists_germ_limit (X := Y) hε.le fun k => step k _ (hY k)
  refine ⟨B, fun η pos => ?_, (lim 0).mono fun u h => by rwa [pow_zero, div_one, dist_comm] at h⟩
  obtain ⟨k, small⟩ := ((tendsto_halves (4 * ε)).eventually_le_const pos).exists
  obtain ⟨g, ι, F, C, _, fine, close⟩ := hY k
  obtain ⟨Q, mem, inv⟩ := fine (ε / 2 ^ k) (by positivity)
  obtain ⟨i, inv, close⟩ := (inv.and close).exists
  exact ⟨Q, mem, (((inv.left.map (G.rename g)).of_dist_le (close.mono fun _ h => (dist_comm ..).trans_le h)).of_dist_le
    (lim k)).mono le_rfl (le_of_eq_of_le (by ring) small)⟩

theorem Fine.exists_algebraic (hA : Fine P atTop 𝓠 atTop A) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ B : ℝ → G.Sub, Algebraic P atTop 𝓠 B ∧ ∀ᶠ u in atTop, dist (B u) (G.tensor.left (A n u)) ≤ ε :=
  (hA.nearFine base (half_pos hε) (.refl ℕ)).mono fun n h => by
    simpa only [G.rename_refl, Embedding.refl_sub] using h.exists_algebraic base hε

end FontaineMazurTheory.Monodromy
