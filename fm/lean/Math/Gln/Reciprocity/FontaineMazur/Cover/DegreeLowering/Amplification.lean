import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.NearlyNeutralEmbedding
import Gln.Reciprocity.FontaineMazur.Ground.Limit.DegreesAndSlopes

noncomputable section

open Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover.Lowering

open Bundle

variable {Λ Λ' : DepthSpace}

def tilt (E : Bundle Λ) (s : ℝ) : Bundle Λ :=
  { E with
    deg' := fun S => S.deg + s * val S
    deg_bot' := by simp
    isClosed' := IsDegree.isClosed fun S : E.Sub => S.deg + s * val S
    bddAbove' := IsDegree.exists_le fun S : E.Sub => S.deg + s * val S
    liouville' := fun {S T δ} hS hT h => by
      change _ + contact δ S T ≤ _
      linear_combination liouville hS hT h - s * val_sup_add_val_inf S T }

def untwist {A E : Bundle Λ} (e : Subquotient A E) : Subquotient (tilt A e.shift) E :=
  { e with
    shift := 0
    deg_sub := fun h => by rw [zero_mul, add_zero]; exact e.deg_sub h }

variable {ι : Type} {c : Scales ι} {Λs : ι → DepthSpace} {D : c.DepthLimit Λs Λ'} {A : ∀ i, Bundle (Λs i)}
  {G : ∀ i, Ground (Λs i)} {A' : Bundle Λ'} {G' : Ground Λ'} {s : ι → ℝ}

theorem degGE_of_tilt (M : c.BundleLimit D A A') (dim : ∀ i, (A i).dim = 1)
    (small : Tendsto (fun i => s i / c.factor i) c.filter (𝓝 0)) {S : ∀ i, (A i).Sub} {a : ℝ}
    (h : ∀ᶠ i in c.filter, (S i).FinDeg ∧ a * c.factor i ≤ (S i).deg + s i * val (S i)) :
    ∃ S', M.SubLim S S' ∧ S'.DegGE a := by
  have lim : Tendsto (fun i => a - |s i / c.factor i|) c.filter (𝓝 a) := by simpa using small.abs.const_sub a
  have le : ∀ᶠ i in c.filter, (S i).FinDeg ∧ (a - |s i / c.factor i|) * c.factor i ≤ (S i).deg := h.mono fun i h => by
    rw [sub_mul, abs_div, abs_of_pos (c.factor_pos i), div_mul_cancel₀ _ (c.factor_ne i)]
    have := mul_le_mul (le_abs_self (s i)) ((val_mono (le_top (a := S i))).trans (dim i).le)
      (CompleteMetricLattice.val_nonneg _) (abs_nonneg _)
    exact ⟨h.1, by linarith [h.2]⟩
  obtain ⟨S', l⟩ := M.degLim.hasLim lim le
  exact ⟨S', l, (M.degLim.le_of_tendsto l lim le).elim .mk⟩

theorem best_of_tilt (M : c.BundleLimit D A A') (small : Tendsto (fun i => s i / c.factor i) c.filter (𝓝 0))
    {S' : A'.Sub} (fin : S'.FinDeg) : ∃ S, M.SubLim S S' ∧ (∀ i, (S i).FinDeg) ∧
      Tendsto (fun i => ((S i).deg + s i * val (S i)) / c.factor i) c.filter (𝓝 S'.deg) :=
  let ⟨S, l, fin, lim⟩ := M.exists_best fin
  ⟨S, l, fin, by simpa [add_div, mul_div_right_comm] using lim.add (small.mul (M.tendsto_val l))⟩

theorem nonempty_embedding (e : ∀ i, Subquotient (A i) (G i).toBundle) (side : ∀ i, (e i).sub ⊥ = ⊥)
    [∀ i, (A i).IsNeutral] (dim : ∀ i, (A i).dim = 1)
    (small : Tendsto (fun i => (e i).shift / c.factor i) c.filter (𝓝 0)) (M : c.BundleLimit D A A')
    (L : c.GroundLimit D G G') : Nonempty (Embedding A' G'.toBundle) :=
  Scales.NearlyNeutral.nonempty_embedding (e := fun i => untwist (e i))
    ⟨.inl side, fun _ => rfl, dim, small.congr fun i => by
      change _ = ((⊤ : (A i).Sub).deg + (e i).shift * (A i).dim) / _
      simp [dim]⟩
    { M with
      exists_of_degGE := fun h => degGE_of_tilt M dim small (h.mono fun _ h => ⟨h.1, h.2⟩)
      lat_exists_lim := fun l h => M.lat_exists_lim l (h.mono fun _ h => ⟨h.1, h.2, h.3⟩)
      exists_best := best_of_tilt M small } L

end FontaineMazurTheory.Cover.Lowering
