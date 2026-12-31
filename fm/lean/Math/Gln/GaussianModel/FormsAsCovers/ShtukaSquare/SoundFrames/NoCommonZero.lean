import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Defs

noncomputable section
namespace FormsAsCovers.Blur.Sound
open GaussianFoundations.Laurent QuaternionForms Filter Topology
open scoped ENNReal Pointwise

variable {R 𝔾 : Type} [Sections R] [Group 𝔾] [MulSemiringAction 𝔾 R] (Y : Space R) {S T : Set R} {w t : ℝ}

def span (S : Set R) (t : ℝ) : Submodule Y.Λ Y.Amb := ⨆ p : consts R × S, Y.im (p.1 * p.2) t

theorem span_mono (l : S ⊆ T) : span Y S t ≤ span Y T t := iSup_le fun p => le_iSup_of_le (p.1, ⟨_, l p.2.2⟩) le_rfl

theorem span_le (l : S ⊆ sec R w) : span Y S t ≤ Y.Γ (w + t) := iSup_le fun p => by
  rintro _ ⟨ξ, m, rfl⟩
  exact Y.smul_mem (by simpa using Sections.mul_mem (Sections.const_mem p.1.2) (l p.2.2)) m

theorem exists_finset {Λ M ι : Type} [Ring Λ] [AddCommGroup M] [Module Λ M] (G : Gauge Λ) {X} {Z : ι → Submodule Λ M} {r} (fin : G X ⊥ ≠ ∞) (h : G X (⨆ i, Z i) < r) :
    ∃ F : Finset ι, G X (⨆ i : F, Z i) < r := by
  classical
  have := G.iSup_right (X := X) (Monotone.directed_le (f := fun F : Finset ι => F.sup Z) fun _ _ => Finset.sup_mono) (i := ∅) fin
  simp only [Finset.sup_eq_iSup, ← iSup_eq_iSup_finset] at this
  simpa only [iSup_subtype] using iInf_lt_iff.1 (this ▸ h)

variable {Y} (sym : Y.Symmetric 𝔾)
include sym

theorem len_span_le (g : 𝔾) (l : S ⊆ sec R w) : Y.G (span Y S t) ⊥ ≤ Y.G (span Y (g • S) t) ⊥ := by
  classical
  have sup {ι : Type} (X : ι → Submodule Y.Λ Y.Amb) : Y.G (⨆ i, X i) ⊥ = ⨆ F : Finset ι, Y.G (⨆ i ∈ F, X i) ⊥ := by
    rw [iSup_eq_iSup_finset X]; simp only [← Finset.sup_eq_iSup]
    exact Y.G.iSup_left (Monotone.directed_le (f := fun F : Finset ι => F.sup X) fun _ _ => Finset.sup_mono) _
  rw [span, sup]
  refine iSup_le fun F => ?_
  have le : ⨆ p : F, Y.im (g • (p.1.1 * p.1.2 : R)) t ≤ span Y (g • S) t := iSup_le fun p =>
    le_iSup_of_le (p.1.1, ⟨_, Set.smul_mem_smul_set p.1.2.2⟩) (by simp [sym.const g p.1.1.2])
  have fin : Y.G (⨆ p : F, Y.im (p.1.1 * p.1.2 : R) t) ⊥ ≠ ∞ :=
    ne_top_of_le_ne_top (Y.finite (w + t)) (Y.G.mono_left (iSup_le fun p : F => iSup_le_iff.1 (span_le Y (t := t) l) p.1))
  have := sym.len g (s := fun p : F => (p.1.1 : R) * (p.1.2 : R)) (w := 0 + w) t fun p =>
    Sections.mul_mem (s := (p.1.1 : R)) (s' := (p.1.2 : R)) (a := 0) (b := w) (Sections.const_mem p.1.1.2) (l p.1.2.2)
  rw [iSup_subtype', ← ENNReal.ofReal_toReal fin, ← Space.len, ← this]
  exact ENNReal.ofReal_toReal_le.trans (Y.G.mono_left le)

theorem len_span (g : 𝔾) (l : S ⊆ sec R w) : Y.G (span Y (g • S) t) ⊥ = Y.G (span Y S t) ⊥ :=
  le_antisymm (by simpa using len_span_le sym (t := t) g⁻¹ (Set.smul_set_subset_iff.2 fun _ m => sym.sec g (l m))) (len_span_le sym g l)

theorem generates {𝓕 : Filter R} (deg : ↑(sec R w) ∈ 𝓕) {H : Type} (φ : H → 𝔾) (inv : ∀ g, Tendsto (φ g • ·) 𝓕 𝓕)
    (few : ∀ ε > 0, ∃ N : ℕ, ∀ T ∈ 𝓕, T ⊆ sec R w → ∃ g : Fin N → H, Y.G (Y.Γ (w + t)) (⨆ i, span Y (φ (g i) • T) t) ≤ ε) (m : S ∈ 𝓕) :
    Y.G (Y.Γ (w + t)) (span Y S t) = 0 := by
  refine nonpos_iff_eq_zero.1 (le_of_forall_gt_imp_ge_of_dense fun ε p => ?_)
  have half := ENNReal.half_pos p.ne'
  obtain ⟨N, few⟩ := few _ half
  obtain ⟨δ, pos, small⟩ := ENNReal.exists_nnreal_pos_mul_lt (ENNReal.natCast_ne_top N) half.ne'
  let ℓ (T : {T ∈ 𝓕 | T ⊆ sec R w}) := Y.G (span Y T t) ⊥
  have fin (T) : ℓ T ≠ ∞ := ne_top_of_le_ne_top (Y.finite _) (Y.G.mono_left (span_le Y T.2.2))
  obtain ⟨T, least⟩ := iInf_lt_iff.1 (ENNReal.lt_add_right (ne_top_of_le_ne_top (fin ⟨_, deg, le_rfl⟩) (iInf_le ℓ _)) (ENNReal.coe_ne_zero.2 pos.ne'))
  obtain ⟨g, gen⟩ := few T T.2.1 T.2.2
  have near {g : 𝔾} (inv : Tendsto (g • ·) 𝓕 𝓕) : Y.G (span Y (g • T.1) t) (span Y S t) ≤ δ := by
    let U : {T ∈ 𝓕 | T ⊆ sec R w} := ⟨T ∩ (g • ·) ⁻¹' S, inter_mem T.2.1 (inv m), Set.inter_subset_left.trans T.2.2⟩
    have := Y.G.add_of_le (span_mono Y (t := t) (Set.smul_set_mono (a := g) (Set.inter_subset_left : U.1 ⊆ T))) bot_le
    rw [len_span sym g U.2.2, len_span sym g T.2.2] at this
    refine (Y.G.anti_right (span_mono Y (S := g • U.1) (Set.smul_set_subset_iff.2 fun _ m => m.2))).trans (ENNReal.le_of_add_le_add_right (fin U) ?_)
    exact this.trans_le (least.le.trans ((add_le_add (iInf_le ℓ U) le_rfl).trans_eq (add_comm ..)))
  grw [Y.G.triangle _ (⨆ i, span Y (φ (g i) • T.1) t), gen, Y.G.iSup_le_sum, Finset.sum_le_sum fun i _ => near (inv (g i))]
  simpa [mul_comm] using add_le_add (le_refl (ε / 2)) small.le

end FormsAsCovers.Blur.Sound
