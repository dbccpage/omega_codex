import Gln.Reciprocity.FontaineMazur.Zeros.FarGround.Defs
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.PartitionOfUnity
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Tensor
import Gln.Reciprocity.FontaineMazur.Ground.Product.DisjointFactors

open MetricLattice Set Topology
open Filter hiding map_sup map_inf map_top map_bot

namespace FontaineMazurTheory.Zeros

open Cover Bundle

section Paths

variable {K : Type} [Group K] [SheetGroup K] {x : Pt K} {p : (Pt K → ℝ) → Prop} {Ψ : Pt K → ℝ} {ε : ℝ}

def thinFunctionsFilter (x : Pt K) : Filter (Pt K → ℝ) where
  sets := {s | ∃ η > 0, ∀ ψ, ThinAt η x ψ → ψ ∈ s}
  univ_sets := ⟨1, one_pos, by simp⟩
  sets_of_superset := fun ⟨η, pos, h⟩ le => ⟨η, pos, fun ψ t => le (h ψ t)⟩
  inter_sets := fun ⟨η, pos, h⟩ ⟨η', pos', h'⟩ => ⟨min η η', lt_min pos pos', fun ψ t =>
    ⟨h ψ fun y hy => by have := t y hy; grind, h' ψ fun y hy => by have := t y hy; grind⟩⟩

theorem eventually_thinFunctionsFilter : (∀ᶠ ψ in thinFunctionsFilter x, p ψ) ↔ ∃ η > 0, ∀ ψ, ThinAt η x ψ → p ψ := .rfl

theorem thinFunctionsFilter_thin (pos : 0 < ε) : ∀ᶠ ψ in thinFunctionsFilter x, ThinAt ε x ψ := ⟨ε, pos, fun _ h => h⟩

theorem thinFunctionsFilter_near {g : Pt K → ℝ} (cont : Continuous g) (pos : 0 < ε) :
    ∀ᶠ ψ in thinFunctionsFilter x, ∀ z, 0 < ψ z → |g z - g x| ≤ ε := by
  obtain ⟨η, hη, h⟩ := Metric.continuous_iff.1 cont x ε pos
  exact ⟨η / 2, by positivity, fun ψ t z hz => (h z (by linarith [(t z hz.ne').1])).le⟩

theorem slabs_induction (Q : Form K) (hΨ : IsTestDivisor Ψ) (pos : 0 < ε) (zero : p 0)
    (step : ∀ x, ∀ᶠ ψ in thinFunctionsFilter x, ∀ L, IsTestDivisor L → IsTestDivisor ψ → L + ψ ≤ Ψ → ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ τ ∈ Icc (0 : ℝ) 1, ∀ z, 0 < ψ z → |Q L z + τ * Q ψ z - t * Q Ψ x| ≤ ε) → p L → p (L + ψ)) : p Ψ := by
  choose η hη step using fun x => eventually_thinFunctionsFilter.1 ((step x).and (thinFunctionsFilter_near (Q.continuous hΨ.1) (half_pos pos)))
  obtain ⟨r, hr, cover⟩ := lebesgue_number_lemma_of_metric (c := fun x => Metric.ball x (η x)) hΨ.hasCompactSupport
    (fun _ => Metric.isOpen_ball) fun x _ => mem_iUnion.2 ⟨x, Metric.mem_ball_self (hη x)⟩
  refine hΨ.path_induction hr zero fun B F y hB hF le hy near => ?_
  obtain ⟨x, hx⟩ := cover y (subset_tsupport _
    (((add_pos_of_nonneg_of_pos (hB.apply_nonneg y) hy).trans_le (le y)).ne'))
  obtain ⟨M, hM⟩ := hF.hasCompactSupport.isCompact.bddAbove_image (f := fun z => F z + |Q B z| + |Q F z|)
    ((hF.continuous.add (Q.continuous hB.1).abs).add (Q.continuous hF.1).abs).continuousOn
  have small : Tendsto (· * M) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    ((continuous_mul_const M).tendsto' 0 0 (zero_mul M)).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, small.eventually_le_const (hη x), small.eventually_le_const (half_pos pos)]
    with s (hs : 0 < s) s₁ s₂ t t₀ t₁ below
  have bound : ∀ z, (s • F) z ≠ 0 → s * F z + s * |Q B z| + s * |Q F z| ≤ s * M := fun z hz => by
    linear_combination s * hM ⟨z, subset_tsupport _ (right_ne_zero_of_mul hz), rfl⟩
  obtain ⟨step, close⟩ := step x (s • F) fun z hz => ⟨(Metric.mem_ball.1 (hx (near z (right_ne_zero_of_mul hz)))).le, by
    have : 0 ≤ s * |Q B z| + s * |Q F z| := by positivity
    change s * F z ≤ _
    linarith [bound z hz]⟩
  refine step _ ((hΨ.smul t₀).add (hB.smul hs.le)) (hF.smul hs.le) below t ⟨t₀, by linarith⟩ fun τ hτ z hz => ?_
  rw [Q.map_add (hΨ.1.smul t) (hB.1.smul s), Q.map_smul hΨ.1, Q.map_smul hB.1, Q.map_smul hF.1]
  calc _ = |t * (Q Ψ z - Q Ψ x) + s * Q B z + τ * (s * Q F z)| := by ring_nf
    _ ≤ t * |Q Ψ z - Q Ψ x| + s * |Q B z| + τ * (s * |Q F z|) := (abs_add_three ..).trans (by
      simp only [abs_mul, abs_of_nonneg t₀, abs_of_pos hs, abs_of_nonneg hτ.1, le_rfl])
    _ ≤ 1 * |Q Ψ z - Q Ψ x| + s * |Q B z| + 1 * (s * |Q F z|) := by gcongr; exacts [by linarith, hτ.2]
    _ ≤ ε := by linarith [close z hz, bound z hz.ne', show 0 < s * F z from hz]

end Paths

variable {Λ : DepthSpace} {ε : ℝ}

theorem exists_sections_le_of_relVal {E : Bundle Λ} {S Y : E.Sub} (le : S ≤ Y) (fin : Y.FinDeg) (e₁ : ℝ) (pos : 0 < ε) :
    ∃ δ > 0, ∀ Y', FinLE S Y' → relVal Y' Y ≤ δ → ∀ e ≤ e₁, sections S Y' e ≤ sections S Y e + ε := by
  obtain ⟨r, hr, near⟩ := IsDegree.exists_lt_of_dist_le Sub.deg (S := Y) (c := Y.deg + ε / 2) fun _ => by linarith
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt (half_pos pos) |e₁|
  refine ⟨min r δ, lt_min hr hδ, fun Y' h rel e he => slopeExcess_le h fun X hX h₁ h₂ => ?_⟩
  obtain ⟨r₁, r₂⟩ := le_min_iff.1 ((relVal_mono h₂ le_rfl).trans rel)
  have a := near (X ⊔ Y) (hX.sup fin) (by rwa [dist_comm, dist_of_le le_sup_right, ← relVal_eq_val_sup_sub])
  have b := le_slopeExcess Sub.deg (-e) (hX.inf fin) (le_inf h₁ le) inf_le_right
  have c := mul_le_mul (he.trans (le_abs_self e₁)) r₂ (relVal_nonneg X Y) (abs_nonneg _)
  rw [relVal] at c
  rw [sections]
  linarith [IsDegree.supermodular Sub.deg hX fin]

theorem sections_slab_le_val_sub_mul {E F P : Bundle Λ} (t : Tensor E F P) {S' S : E.Sub} {Y : F.Sub} {V : P.Sub} {a : ℝ}
    (hS : SlopesLE Sub.deg S' S a) (hY : Y.FinDeg) (hV : V.FinDeg) (le : V ≤ t.left S) (le' : V ≤ t.left S' ⊔ t.right Y)
    (e : ℝ) : sections (V ⊓ t.left S') V e ≤ (val S - val S') * sections ⊥ Y (e + a) := by
  have nested := t.left_mono hS.le
  have f₁ : FinLE (t.left S') (t.left S' ⊔ t.left S ⊓ t.right Y) := ⟨le_sup_left, by fin_deg, by fin_deg⟩
  have f₂ : FinLE (t.left S' ⊓ t.right Y) (t.left S ⊓ t.right Y) := ⟨by gcongr, by fin_deg, by fin_deg⟩
  have h₁ := slopeExcess_le_of_inf_eq Sub.deg hV f₁
    (by rw [t.left_sup_inf, sup_eq_right.2 hS.le]; exact le_inf le le') rfl (-e)
  have h₂ := slopeDeficit_le_of_sup_eq Sub.deg f₂ f₁.2 inf_le_left (sup_comm ..) (-e)
  have h₃ := t.slopeExcess_le Sub.deg Sub.deg hS.finLE (.bot hY) a (-(e + a))
  have h₄ := t.degree_sub Sub.deg Sub.deg hS.finLE (.top hY)
  have h₅ := t.deg_inf hS.finDeg_left (T := ⊤) .top
  rw [t.deg_inf hS.finDeg_right .top] at h₄
  rw [slopeDeficit_eq _ f₁, slopeDeficit_eq _ f₂, t.val_subquotientTensor, relVal_of_ge hS.le, t.deg_inf hS.finDeg_left hY,
    t.deg_inf hS.finDeg_right hY, t.val_left, t.val_inf, t.val_inf] at h₂
  rw [hS.slopeExcess_eq, show a + -(e + a) = -e by ring] at h₃
  simp only [map_bot, map_top, inf_bot_eq, sup_bot_eq, inf_top_eq] at h₃ h₄ h₅
  unfold sections
  linarith

end FontaineMazurTheory.Zeros
