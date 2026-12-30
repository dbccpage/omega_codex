import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.MartingaleDifferences
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.WholeProfile

noncomputable section
namespace FormsAsCovers.Summit.Prime.Weight
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Laurent Filter Topology Powers Closed MeasureTheory
open Grand (Arith thetaCode HasField Fld)
open Grand.Volume (Exact)
open FormsAsCovers.Close (flow Recurrence AreFrobenius)
open GaussianFoundations.Ideles (DegOne)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n))] [Graph.IsGauss (Fld n)] {Z : GaussianFoundations.Flow}
  {W : Integers.Cover (thetaCode L) Z} {Λ : LanglandsGroupTheory.Labels W (Fld n)} {Fr : DegOne (Fld n) → flow Λ}
variable {L' Ω : Lin} [World L'] [GaussianFoundations.Sheaves L'] [Places L'] [Tensor Ω] [Complete Ω] [Products Ω] {R : Realisation (absolute L) L'} {k : SubField Ω} [Exact k] [Wild k]
  {σ : SitedFieldEmbedding (CoverField.closure L).Sq Ω} (H : ContainsCurveConstants R k σ) (p : Weight Λ) {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared} (𝒞 : ℕ → LieCover Λ)
  {I : Type} [Countable I] {𝒰 : Ultrafilter I}

def functionsOnLevel (j : ℕ) : Set C(p.zone.Space, ℝ) := {u | u = 0 ∨ (𝒞 j).Carries p.ψ ∧ ∃ χ : _ → ℝ, Continuous χ ∧ ∀ v, u v = χ ((𝒞 j).q (p.graph v))}

def gapAt (D : ℝ) (j : ℕ) := (H.banded p.zone).gap (p.functionsOnLevel 𝒞) D j

variable {𝒞} (nested : ∀ i, ∀ᶠ j in atTop, 𝒞 i ≤ 𝒞 j)
include nested

theorem functionsOnLevel_mono (i) : ∀ᶠ j in atTop, p.functionsOnLevel 𝒞 i ⊆ p.functionsOnLevel 𝒞 j := (nested i).mono fun j le _ => .imp_right fun ⟨on, χ, cont, e⟩ => by
  obtain ⟨f, one, -, compact, -⟩ := exists_continuous_one_zero_of_isCompact (isCompact_range ((𝒞 i).q.2.comp p.graph.2)) isClosed_empty (Set.disjoint_empty _)
  obtain ⟨Ψ, x, -, same⟩ := LieCover.Carries.mono (C := 𝒞 i) ⟨χ * f, cont.mul f.2, compact.mul_left, rfl⟩ le
  exact ⟨on.mono le, Ψ, x, fun v => (e v).trans (((congrArg _ (one ⟨v, rfl⟩)).trans (mul_one _)).symm.trans (congrFun same (p.graph v)))⟩

theorem tendsto_gapAt (c : ((H.banded p.zone).ground count apart).Cell 𝒰) (D) : Tendsto (p.gapAt H 𝒞 D · c.slow) atTop (𝓝 0) := Banded.tendsto_gap c (p.functionsOnLevel_mono nested)

theorem eventually_mean (c : ((H.banded p.zone).ground count apart).Cell 𝒰) {g : ∀ j, flow (𝒞 j).labels → ℝ} {D δ : ℝ} (cont : ∀ j, Continuous (g j))
    (bound : ∀ j v, |g j ((𝒞 j).q (p.graph v))| ≤ D) (same : ∀ ⦃i j ψ⦄, (𝒞 i).Carries ψ → (𝒞 j).Carries ψ → 0 ≤ ψ → ∫ z, ψ z = 1 → (∀ z, ψ z ≠ 0 → p.ψ z ≠ 0) →
      ∫ z, ψ z * g i ((𝒞 i).q z) = ∫ z, ψ z * g j ((𝒞 j).q z)) {j} (on : (𝒞 j).Carries p.ψ) (pos : 0 < δ) : ∀ᶠ m in hyperfilter ℕ, ∀ᶠ k in atTop,
    |MeasureTheory.integral ((H.banded p.zone).length (c.slow m)) (g k <| (𝒞 k).q <| p.graph ·) - p.mean H (g j ∘ (𝒞 j).q) c.slow| ≤ p.gapAt H 𝒞 D j c.slow + 2 * δ := by
  classical
  have cq (j) : Continuous (𝒞 j).q := (𝒞 j).q.2
  let f (j) : C(p.zone.Space, ℝ) := if (𝒞 j).Carries p.ψ then ⟨_, (cont j).comp ((cq j).comp p.graph.2)⟩ else 0
  have val {j} (on : (𝒞 j).Carries p.ψ) : ⇑(f j) = (g j <| (𝒞 j).q <| p.graph ·) := by simp only [f, on, ↓reduceIte]; rfl
  have positive {i k} (on : (𝒞 i).Carries p.ψ) (le : 𝒞 i ≤ 𝒞 k) {χ : _ → ℝ} (smooth : Continuous χ) (one : 1 ≤ χ) :
      letI m k := ∫ v, χ ((𝒞 i).q (p.graph v)) * g k ((𝒞 k).q (p.graph v)) ∂p.zone.μ; m i = m k := by
    have e (k) := p.integral_graph (f := fun z => χ ((𝒞 i).q z) * g k ((𝒞 k).q z)) ((smooth.comp (cq i)).mul ((cont k).comp (cq k)))
    obtain ⟨s, total⟩ : ∃ s, ∫ z, p.ψ z * χ ((𝒞 i).q z) = s := ⟨_, rfl⟩
    have nonneg (z) : p.ψ z ≤ p.ψ z * χ ((𝒞 i).q z) := le_mul_of_one_le_right (p.nonneg z) (one _)
    have s0 : 0 < s := one_pos.trans_le (p.total ▸ total ▸ MeasureTheory.integral_mono_of_nonneg (.of_forall p.nonneg)
      ((p.continuous.mul (smooth.comp (cq i))).integrable_of_hasCompactSupport p.compact.mul_right) (.of_forall nonneg))
    have carries : (𝒞 i).Carries fun z => s⁻¹ * (p.ψ z * χ ((𝒞 i).q z)) :=
      let ⟨Ψ, x, y, e⟩ := on; ⟨fun z => s⁻¹ * (Ψ z * χ z), by fun_prop, (y.mul_right (f' := χ)).mul_left (f := fun _ => s⁻¹), by rw [e]; rfl⟩
    have := same carries (carries.mono le) (fun z => mul_nonneg (inv_pos.2 s0).le ((p.nonneg z).trans (nonneg z))) (by rw [MeasureTheory.integral_const_mul, total, inv_mul_cancel₀ s0.ne'])
      fun _ k => left_ne_zero_of_mul (right_ne_zero_of_mul k)
    simp only [mul_assoc, MeasureTheory.integral_const_mul] at this
    exact (e i).trans ((mul_left_cancel₀ (inv_pos.2 s0).ne' this).trans (e k).symm)
  have late {i u} (m : u ∈ p.functionsOnLevel 𝒞 i) : ∀ᶠ k in atTop, ∫ v, u v * f i v ∂p.zone.μ = ∫ v, u v * f k v ∂p.zone.μ := (nested i).mono fun k le => by
    obtain rfl | ⟨on, χ, smooth, e⟩ := m; · simp
    have := congrArg₂ (· - ·) (positive on le (χ := fun z => |χ z| + 1 + χ z) (by fun_prop) fun z => by dsimp; linarith only [neg_abs_le (χ z)])
      (positive on le (χ := fun z => |χ z| + 1) (by fun_prop) fun z => le_add_of_nonneg_left (abs_nonneg _))
    have _ := cq i; have _ := cq k; have _ := cont i; have _ := cont k
    beta_reduce at this
    rw [← MeasureTheory.integral_sub (Prime.integrable) (Prime.integrable), ← MeasureTheory.integral_sub (Prime.integrable) (Prime.integrable)] at this
    simpa only [e, val on, val (on.mono le), ← sub_mul, add_sub_cancel_left] using this
  filter_upwards [Banded.eventually_gap (l := pure ()) (g := fun _ => f) (D := D) c (p.functionsOnLevel_mono nested) (.of_forall fun _ => ⟨fun i => by
    by_cases on : (𝒞 i).Carries p.ψ; exacts [.inr ⟨on, _, cont i, congrFun (val on)⟩, .inl (by simp [f, on])],
    fun x y => ((late x).and (late y)).exists.elim fun _ k => k.2.trans k.1.symm⟩) (fun k => .of_forall fun _ v => by
    by_cases on : (𝒞 k).Carries p.ψ; exacts [val on ▸ bound k v, by simpa [f, on] using (abs_nonneg _).trans (bound k v)]) j pos] with m near
  filter_upwards [near, nested j] with k near le
  have := near.exists.choose_spec
  rwa [val on, val (on.mono le)] at this

end FormsAsCovers.Summit.Prime.Weight
