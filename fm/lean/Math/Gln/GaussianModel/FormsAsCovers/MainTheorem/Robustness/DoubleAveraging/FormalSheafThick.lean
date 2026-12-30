import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.Graded.LayerRanks

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Second

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply unshared HasConsts moveConsts berth relationSites spare)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal

set_option maxHeartbeats 600000

variable {K Λ ι : Type} [OpField K] [Ring Λ] {d k : ℕ} [NeZero d] {X : Polarised K Unit d} {G : Gauge Λ} {M : Presentation X.Lim Λ k} {P : Formal X.Lim k} {w : ℚ}

theorem exists_thick (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞) (p : P.Fits (sections _) w) (μ : ScaledLengthModel X) (mem : ∀ x ∈ P.gen ∪ P.rel, x.In μ.𝓡) :
    ∃ 𝒢 m, (P.presentationModule M μ.π).Thick μ.𝓡 G X.geometry.toSpace 𝒢 m ∧ ↑𝒢 ⊆ Icc 0 w := by
  have := p.gen.1.fintype
  obtain ⟨m, e⟩ : ∃ m : ℝ≥0, .ofReal (μ.ν / X.tower.v) * G (⊤ : Submodule Λ (Fin k → M.W)) ⊥ = m :=
    ⟨_, (ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (gauge_ne_top fin _ _))).symm⟩
  let N (x : P.gen) := Layer.onU M.const μ.π even (x.1.src.elim ⊤ (coeffs M)) ⊥
  have thick (x) : (N x).Thick μ.𝓡 G X.geometry.toSpace {0} m :=
    Layer.thick_onU (const := M.const) μ.is μ.full (isShut_const_elim M _) (by simp) (e ▸ mul_le_mul_right (G.mono_left le_top) _)
  refine ⟨Finset.univ.image fun x : P.gen => P.e + x.1.deg, Fintype.card P.gen * m, ⟨Formal.over μ mem, fun Ω _ Gen Rel t h => ?_⟩,
    by simpa [range_subset_iff] using fun x m => p.low (x := x) m⟩
  have eq {F : Set (ℚ × (Ω → X.Lim))} (sub : F ⊆ Gen ∪ Rel) : (P.presentationModule M μ.π).span F t = ⨆ x, ((N x).span F (t - (P.e + x.1.deg))).map
      ((LinearMap.pi fun ω => lin M.const fun i => μ.π (t - P.e - x.1.deg) (t - P.e) (od (x.1.q ω i))).compLeft Ω) := by
    simp only [SubquotientModule₂.span, Submodule.map_iSup, Row.span, ← Submodule.map_comp]
    rw [iSup₂_comm, iSup_subtype']
    refine iSup_congr fun x => biSup_congr fun q i => congrArg (Submodule.map · _) (LinearMap.ext fun ξ => funext₂ fun o ω => ?_)
    have := Layer.lin_comm (const := M.const) μ.is μ.full (a := t - q.1 - P.e) (b := t - P.e) (s := q.2 o) (mem x (.inl x.2) ω)
      (by rw [sub_sub_sub_cancel_right, sub_sub_cancel]; exact h q (sub i) o) ξ
    rw [← sub_sub, show t - P.e - x.1.deg - q.1 = t - q.1 - P.e - x.1.deg by ring]
    exact this
  rw [eq subset_union_left, eq subset_union_right, ENNReal.coe_mul, mul_assoc, ENNReal.coe_natCast, ← nsmul_eq_mul]
  refine (G.anti_right le_sup_left).trans ((G.iSup_le_sum ..).trans (Finset.sum_le_card_nsmul _ _ _ fun x _ =>
    (G.anti_right (le_iSup _ x)).trans ((G.map_le ..).trans (le_trans (G.anti_right ?_) (((thick x).le (t - (P.e + x.1.deg)) h).trans (mul_le_mul_right ?_ _))))))
  · exact sup_le le_rfl fun ξ m => by rw [show ξ = 0 from funext fun o => m o trivial]; exact zero_mem _
  rw [Finset.sum_singleton, sub_zero]
  exact Finset.single_le_sum_of_canonicallyOrdered (f := fun g => X.geometry.toSpace.G (spanOf (fun t : ℚ => X.geometry.toSpace.Γ t) Gen (t - g))
    (spanOf (fun t : ℚ => X.geometry.toSpace.Γ t) Rel (t - g))) (Finset.mem_image_of_mem (fun x : P.gen => P.e + x.1.deg) (Finset.mem_univ x))

variable (M G w) in
structure IsEventualWeakRank (𝓓 : Finset ℚ) (lo : ℚ) (l : Filter ι) (ρ : ι → Formal X.Lim k → ℝ) : Prop where
  nonneg {P : Formal X.Lim k} : P.Fits (sections _) w → ∀ᶠ i in l, 0 ≤ ρ i P
  le {P : Formal X.Lim k} : lo ≤ P.e → P.Fits (sections _) w → ∀ ε > 0, ∀ᶠ i in l, ρ i P ≤ 2 * P.mass M G 𝓓 + ε
  ext {Ω : Type} [Fintype Ω] {e} {A B C : Set (Row X.Lim k Ω)} : (Formal.mk e (A ∪ B) C).Fits (sections _) w → ∀ᶠ i in l, ρ i ⟨e, A ∪ B, C⟩ ≤ ρ i ⟨e, A, B ∪ C⟩ + ρ i ⟨e, B, C⟩
  prod {P P' : Formal X.Lim k} : P.Fits (sections _) w → P'.Fits (sections _) w → P.e = P'.e → ∀ᶠ i in l, ρ i (P.prod P') = ρ i P + ρ i P'
  onto {P P' : Formal X.Lim k} (f : P.Arrow P' (sections _)) : P.Fits (sections _) w → P'.Fits (sections _) w → P'.gen ⊆ (·.mul (P.e - P'.e) f.u) '' P.gen → ∀ᶠ i in l, ρ i P' ≤ ρ i P
  within {Ω : Type} [Fintype Ω] {e} {A C A' C' : Set (Row X.Lim k Ω)} : lo ≤ e → (Formal.mk e A C).Fits (sections _) w → (Formal.mk e A' C').Fits (sections _) w →
    Within M A (A' ∪ C') → Within M A' (A ∪ C') → Within M C C' → ∀ᶠ i in l, ρ i ⟨e, A', C'⟩ ≤ ρ i ⟨e, A, C⟩

theorem IsEventualWeakRank.exists_weak {𝓓 lo} {l : Filter ι} [l.NeBot] {ρ} (h : IsEventualWeakRank G M w 𝓓 lo l ρ) : ∃ ρ₀, IsWeak M G 𝓓 w ρ₀ ∧
    ∀ ⦃P⦄, lo ≤ P.e → P.Fits (sections _) w → ∀ x, ((∀ᶠ i in l, ρ i P ≤ x) → ρ₀ P ≤ x) ∧ ((∀ᶠ i in l, x ≤ ρ i P) → x ≤ ρ₀ P) := by
  obtain ⟨U, le⟩ := Ultrafilter.exists_le l
  have (P : Formal X.Lim k) : ∃ x, (¬lo ≤ P.e → x = 0) ∧ (lo ≤ P.e → P.Fits (sections _) w → Tendsto (ρ · P) U (𝓝 x)) := by
    by_cases p : lo ≤ P.e ∧ P.Fits (sections _) w
    · obtain ⟨x, -, lim⟩ := (isCompact_Icc (a := 0) (b := 2 * P.mass M G 𝓓 + 1)).ultrafilter_le_nhds' (U.map (ρ · P)) (le ((h.nonneg p.2).and (h.le p.1 p.2 1 one_pos)))
      exact ⟨x, (absurd p.1 ·), fun _ _ => lim⟩
    exact ⟨0, fun _ => rfl, fun a b => (p ⟨a, b⟩).elim⟩
  choose f zero lim using this
  have pos {P : Formal X.Lim k} (p : P.Fits (sections _) w) : 0 ≤ f P := (em (lo ≤ P.e)).elim (fun a => ge_of_tendsto (lim P a p) (le (h.nonneg p))) (zero P · |>.ge)
  refine ⟨f, ⟨pos, fun {P} p => ?_, fun {Ω _ e A B C} p => ?_, fun {P P'} p p' e => ?_, fun {P P'} g p p' o => ?_, fun {Ω _ e A C A' C'} p p' x y z => ?_⟩,
    fun P a p x => ⟨fun k => le_of_tendsto (lim P a p) (le k), fun k => ge_of_tendsto (lim P a p) (le k)⟩⟩
  · by_cases a : lo ≤ P.e
    · exact le_of_forall_pos_le_add fun ε k => le_of_tendsto (lim P a p) (le (h.le a p ε k))
    · exact (zero P a).trans_le (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => Grading.zero_le_len P))
  · by_cases a : lo ≤ e
    · exact le_of_tendsto_of_tendsto (lim _ a p) ((lim _ a (p.change subset_union_left (rows_union.2 ⟨p.gen.mono subset_union_right, p.rel⟩))).add
        (lim _ a (p.change subset_union_right p.rel))) (le (h.ext p))
    · rw [zero _ a, zero _ a, zero _ a, add_zero]
  · by_cases a : lo ≤ P.e
    · exact tendsto_nhds_unique_of_eventuallyEq (lim (P.prod P') a (p.prod p' e)) ((lim P a p).add (lim P' (e ▸ a) p')) (le (h.prod p p' e))
    · rw [zero (P.prod P') a, zero P a, zero P' (e ▸ a), add_zero]
  · by_cases a : lo ≤ P'.e
    exacts [le_of_tendsto_of_tendsto (lim _ a p') (lim _ (a.trans g.le) p) (le (h.onto g p p' o)), (zero _ a).trans_le (pos p)]
  by_cases a : lo ≤ e
  exacts [le_of_tendsto_of_tendsto (lim _ a p') (lim _ a p) (le (h.within a p p' x y z)), (zero _ a).trans_le (pos p)]

end FormsAsCovers.Summit.Robustness.Second
