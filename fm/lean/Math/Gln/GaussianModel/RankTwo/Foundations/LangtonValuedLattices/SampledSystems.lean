import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.FlatLattices
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.ChangeOfBasis
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.StableKernels
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.ChangeOfBasis

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {N : K.Sub Unit} {A : P → K.Sub Unit} {c s θ Λ Λ' ε : ℝ}

namespace Samp

variable (X : Samp K P) (w : Weight P)

@[simp] theorem hullAt_sampled (N : K.Sub Unit) (A : P → K.Sub Unit) [HasLim A] (θ Λ : ℝ) : (sampledSystem₂ N A).hullAt w θ Λ = w.hullAt θ Λ (lat N) A := by
  obtain ⟨g, n, a⟩ := exists_perm N A
  rw [hullAt, n, a, ← move_lat, w.hullAt_move, w.hullAt_inf_kernel θ Λ (lat_le_sub N)]

theorem hullAt_eq_hull (θ Λ : ℝ) (p : 0 < θ := by positivity) (l : 0 ≤ Λ := by positivity) :
    X.hullAt w θ Λ = w.hull Λ (redMod θ X.source) fun z => redMod θ (X.kernel z) := w.hullAt_eq_hull θ Λ X.kernel_le

@[gcongr] theorem hullAt_mono (h : s ≤ θ) (k : Λ ≤ Λ') (p : 0 < s := by positivity) (l : 0 ≤ Λ := by positivity) : X.hullAt w s Λ ≤ X.hullAt w θ Λ' :=
  w.hullAt_mono h k _ _

theorem hullAt_le_hull (θ Λ : ℝ) (p : 0 < θ := by positivity) (l : 0 ≤ Λ := by positivity) : X.hullAt w θ Λ ≤ X.hull w Λ := by
  simpa [hull, hullAt] using w.hullAt_le_hull θ Λ (lat X.source) X.kernel

theorem hull_fibre (l : 0 ≤ Λ := by positivity) : (X.map red).hull w Λ = w.hull Λ (red X.source) fun z => red (X.kernel z) := hull_sampled _ _ _

theorem hull_fibre_le_hullAt (θ Λ : ℝ) (p : 0 < θ := by positivity) (l : 0 ≤ Λ := by positivity) : (X.map red).hull w Λ ≤ X.hullAt w θ Λ :=
  (X.hull_fibre w).trans_le (w.hull_red_le_hullAt θ Λ _ _)

def Steady : Prop := w.SteadyUnderRelations X.kernel

variable {X w} {Y : Samp K P}

theorem steady_sampled_of_steadyUnderRelations [HasLim A] (h : w.SteadyUnderRelations A) : (sampledSystem₂ N A).Steady w := by
  obtain ⟨g, -, a⟩ := exists_perm N A
  rw [Steady, a]; exact (h.inf N).perm g

namespace Steady

variable (h : X.Steady w)
include h

theorem iso (i : X.Iso Y) : Y.Steady w := by
  obtain ⟨N, R, -, rfl⟩ := (iso_iff (N := X.source) (A := X.kernel) (Y := Y)).1 (by simpa)
  exact steady_sampled_of_steadyUnderRelations (.relImage h R)

theorem isSub (i : Y.IsSub X) : Y.Steady w := by
  obtain ⟨N, -, rfl⟩ := (isSub_iff (N := X.source) (A := X.kernel) (X := Y)).1 (by simpa)
  exact steady_sampled_of_steadyUnderRelations h

theorem of_le {v : Weight P} {p : 0 ≤ c} (l : v ≤ w.scale c p) : X.Steady v := Weight.SteadyUnderRelations.of_le h l

theorem restrict (s : Set P) : X.Steady (w.restrict s) := Weight.SteadyUnderRelations.restrict h s

theorem tendsto_hullAt (Λ : ℝ) (l : 0 ≤ Λ := by positivity) : Tendsto (X.hullAt w · Λ) (𝓝[>] 0) (𝓝 ((X.map red).hull w Λ)) := by
  rw [X.hull_fibre w]; exact (Weight.SteadyUnderRelations.steady h).tendsto_hullAt X.kernel_le

theorem le_hull_fibre (k : ∀ θ > 0, c ≤ X.hullAt w θ Λ) (l : 0 ≤ Λ := by positivity) : c ≤ (X.map red).hull w Λ :=
  ge_of_tendsto (h.tendsto_hullAt Λ) (eventually_nhdsWithin_of_forall k)

end Steady

theorem exists_iso_of_lattice (M : K.Mod Unit) (A : P → K.Sub Unit) [HasLim A] (b : M ≲ ball 0 := by within) :
    ∃ Y, (sampledSystem₂ (span M) A).Iso Y ∧ ∀ (w : Weight P) θ Λ, Y.hullAt w θ Λ = w.hullAt θ Λ M A := by
  obtain ⟨e⟩ := nonempty_basis_span M
  exact ⟨_, iso_sampled_relImage (core_eq_bot b ▸ e.iso.symm) A, fun w θ Λ => by rw [hullAt_sampled, ← w.hullAt_down e]; simp⟩

variable (X w)

theorem exists_flat_finset (F : Finset ℝ) (θ : ℝ) (p : 0 < θ := by positivity) :
    ∃ Y, X.Iso Y ∧ ∀ s > 0, ∀ Λ ≥ 0, X.hullAt w s Λ ≤ Y.hullAt w s Λ ∧ (Λ ∈ F → X.hullAt w θ Λ ≤ Y.hullAt w s Λ) := by
  obtain ⟨J, i, j, f, m, -⟩ := w.exists_flat_finset {Λ ∈ F | 0 ≤ Λ} (fun _ => θ) id (lat X.source) X.kernel (fun _ _ => p) (by simp)
  obtain ⟨Y, y, e⟩ := exists_iso_of_lattice J X.kernel
  rw [(span.mono i).antisymm (Within.span_le ⟨_, j⟩), span_lat, sampled_source_kernel] at y
  exact ⟨Y, y, fun s q Λ l => e w s Λ ▸ ⟨m s q Λ l, fun k => f Λ (Finset.mem_filter.2 ⟨k, l⟩) s q⟩⟩

theorem exists_flat (θ Λ : ℝ) (p : 0 < θ := by positivity) (l : 0 ≤ Λ := by positivity) : ∃ Y, X.Iso Y ∧ ∀ s > 0, X.hullAt w θ Λ ≤ Y.hullAt w s Λ :=
  (X.exists_flat_finset w {Λ} θ).imp fun _ h => ⟨h.1, fun s q => (h.2 s q Λ l).2 (by simp)⟩

variable {X w}

theorem Steady.exists_flat (h : X.Steady w) (θ Λ : ℝ) (p : 0 < θ := by positivity) (l : 0 ≤ Λ := by positivity) :
    ∃ Y, X.Iso Y ∧ X.hullAt w θ Λ ≤ (Y.map red).hull w Λ := (X.exists_flat w θ Λ).imp fun _ k => ⟨k.1, (h.iso k.1).le_hull_fibre k.2⟩

theorem exists_flat_of_tendsto (t : ∀ Λ ≥ 0, Tendsto (X.hullAt w · Λ) atTop (𝓝 (X.hull w Λ))) (e : 0 < ε) :
    ∃ Y, X.Iso Y ∧ ∀ Λ ≥ 0, ∀ s > 0, X.hull w Λ - ε ≤ Y.hullAt w s Λ := by
  have e := half_pos e
  obtain ⟨F, f⟩ : ∃ F : Finset ℝ, (∀ a ∈ F, 0 ≤ a) ∧ ∀ Λ ≥ 0, ∃ a ∈ F, a ≤ Λ ∧ X.hull w Λ ≤ X.hull w a + ε / 2 := by
    obtain ⟨d, p, k⟩ := exists_pos_mul_lt e (w.share X.kernel X.source)
    obtain ⟨n, big⟩ := (((w.tendsto_hull X.source X.kernel).comp (tendsto_natCast_atTop_atTop.atTop_mul_const p)).eventually_const_lt (sub_lt_self _ e)).exists
    refine ⟨(Finset.Iic n).image fun i : ℕ => i * d, Finset.forall_mem_image.2 fun _ _ => by positivity, fun Λ l => ?_⟩
    have a := (le_div_iff₀ p).1 (Nat.floor_le (div_nonneg l p.le))
    have b := (div_lt_iff₀ p).1 (Nat.lt_floor_add_one (Λ / d))
    obtain o | o := le_total n ⌊Λ / d⌋₊
    · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_Iic.2 le_rfl), by grw [o, a], (w.hull_le_excess_relations ..).trans (sub_le_iff_le_add.1 big.le)⟩
    · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_Iic.2 o), a, (w.price_hull_le_hull_add_of_le _ _ a).trans
        (add_le_add le_rfl (by nlinarith [w.share_nonneg X.kernel X.source]))⟩
  obtain ⟨θ, p, k⟩ := ((eventually_gt_atTop 0).and (F.eventually_all.2 fun a m => (t a (f.1 a m)).eventually_const_lt (sub_lt_self _ e))).exists
  refine (X.exists_flat_finset w F θ).imp fun Y y => ⟨y.1, fun Λ l s q => ?_⟩
  obtain ⟨a, m, o, h⟩ := f.2 Λ l
  linarith [k a m, (y.2 s q a (f.1 a m)).2 m, Y.hullAt_mono w le_rfl o q (f.1 a m)]

theorem Steady.exists_flat_of_tendsto (h : X.Steady w) (t : ∀ Λ ≥ 0, Tendsto (X.hullAt w · Λ) atTop (𝓝 (X.hull w Λ))) (e : 0 < ε) :
    ∃ Y, X.Iso Y ∧ ∀ Λ ≥ 0, X.hull w Λ - ε ≤ (Y.map red).hull w Λ :=
  (Samp.exists_flat_of_tendsto t e).imp fun _ k => ⟨k.1, fun Λ l => (h.iso k.1).le_hull_fibre (k.2 Λ l)⟩

end Samp
end RankTwoForms
