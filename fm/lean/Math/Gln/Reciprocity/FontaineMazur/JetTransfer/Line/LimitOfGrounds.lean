import Gln.Reciprocity.FontaineMazur.JetTransfer.Line.Bounds
import Gln.Reciprocity.FontaineMazur.Windows.LimitsAndExtensions
import Gln.Reciprocity.FontaineMazur.Windows.Height

open Finset Filter Topology MetricLattice CompleteMetricLattice ValuedModule RankModule ParabolicBundle
open RealFiltration (indicator lovasz)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Transfer

namespace LineFamily
open NumberField IsDedekindDomain Discrete CatZeroCone EuclideanCone ModP FiltrationCone FontaineMazurTheory.Window Plane
open Real (exp log)

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}

variable {ι : Type} {c : Scales ι} {Λ : ι → DepthSpace} {Λ' : DepthSpace} {D : c.DepthLimit Λ Λ'} {H : ∀ i, Ground (Λ i)}
  {G' : Ground Λ'} (L : c.GroundLimit D H G') [∀ i, Registers (H i)] [Registers G'] {P : ∀ i, PrimeDepths (Λ i)}
  {V : ∀ i, FieldDepths (P i) F} {P' : PrimeDepths Λ'} {V' : FieldDepths P' F} {W : ∀ i, ReceivesPaths X (H i) (V i)}
  {W' : ReceivesPaths X G' V'} {ℓ : ℕ} [Fact ℓ.Prime] {n v κ : ℝ}

def StepsTend (x : ∀ i, RealFiltration (H i).Sub) (x' : RealFiltration G'.Sub) : Prop :=
  ∀ a, L.SubLim (fun i => (x i).step (a * c.factor i)) (x'.step a)

variable {L}

section

omit [∀ i, Registers (H i)] [Registers G']

theorem StepsTend.zero {x x'} (h : StepsTend L x x') : L.SubLim (fun i => (x i).step 0) (x'.step 0) := by
  simpa only [zero_mul] using h 0

theorem stepsTend_of_filtLim {x y : ∀ i, RealFiltration (H i).Sub} {x'} (h : L.FiltLim x x') (cont : Continuous x'.step)
    (eq : ∀ i, y i = (c.factor i).toNNReal • x i) : StepsTend L y x' := fun a => by
  have same (i) : (y i).step (a * c.factor i) = (x i).step a := by
    rw [eq, ← step_smul_mul (x i) (Real.toNNReal_pos.2 (c.factor_pos i)) a, Real.coe_toNNReal _ (c.factor_pos i).le]
  simpa only [same] using h.step cont.continuousAt

variable {J : ∀ i, ℝ → (H i).Sub} {J' : ℝ → G'.Sub} (hJ : ∀ s, L.SubLim (fun i => J i (s * c.factor i)) (J' s))
include hJ

theorem subLim_jetsOn {Y Y'} (hY : L.SubLim Y Y') (τ : ℝ) :
    L.SubLim (fun i => jetsOn (J i) (τ * c.factor i) (Y i)) (jetsOn J' τ Y') :=
  L.sup (L.tensor.left (hJ τ)) (L.tensor.right hY)

theorem Descends.limit {S S' B B' x x'} (hS : L.SubLim S S') (hB : L.SubLim B B') (hx : StepsTend L x x')
    (h : ∀ i, Descends (n * c.factor i) v (J i) (S i) (B i) (x i)) : Descends n v J' S' B' x' := fun t τ ht hτ b N => by
  have stairs : L.SubLim (fun i => stair (fun τ => jetsOn (J i) (τ * c.factor i)) (fun a => (x i).step (a * c.factor i)) t τ b N)
      (stair (jetsOn J') x'.step t τ b N) :=
    L.inf (subLim_jetsOn hJ L.bot t) (Scales.BundleLimit.SubLim.finset_inf (range N) fun (j : ℕ) _ =>
      subLim_jetsOn hJ (hx (b - (j + 1) * τ)) (t + (j + 1) * τ))
  refine le_of_tendsto_of_tendsto' ((hS.tendsto_relVal stairs).const_mul n) (((tendsto_finsetSum (range N) fun (j : ℕ) _ =>
    (L.tendsto_val (L.inf hB (hx (b - j * τ)))).const_sub v).const_mul τ).const_add (t * v)) fun i => ?_
  have pos := c.factor_pos i
  have := h i (mul_nonneg ht pos.le) (mul_nonneg hτ pos.le) (b * c.factor i) N
  simp only [stair_mul, ← mul_assoc, ← sub_mul] at this
  exact le_of_mul_le_mul_right (by linarith) pos

end

variable (hW : ∀ {x}, IsTame x → L.FiltLim (fun i => (W i).point fun u => x (u + log (c.factor i))) (W'.point x))
include hW

variable (ℓ) in
theorem stepsTend_windows (pos : 0 < κ) (z : OnePoint (𝓞 F)) :
    StepsTend L (fun i => w (W i) ℓ (κ * c.factor i) z) (w W' ℓ κ z) ∧
    StepsTend L (fun i => w' (W i) ℓ (κ * c.factor i) z) (w' W' ℓ κ z) ∧
    StepsTend L (fun i => m (W i) ℓ (κ * c.factor i) z) (m W' ℓ κ z) := by
  have lim {a : DigitProfile} (ha : a.IsSupportedIn 1 1 ℓ) :
      L.FiltLim (fun i => (W i).window (fun _ => dilate (log (κ * c.factor i)) a) (form ℓ z))
        (W'.window (fun _ => dilate (log κ) a) (form ℓ z)) := by
    have full := alwaysFull_form (X := X) ha z
    have tame : IsTame (path X (fun _ => dilate (log κ) a) (form ℓ z)) :=
      AlwaysFull.isTame ⟨fun k => (full.oneDigit k).dilate _, fun u => by simpa only [dilate_dilate] using full.full (u + log κ)⟩
    refine (hW tame).congr (.of_forall fun i => congrArg (W i).point ?_)
    rw [← path_dilate, dilate_dilate, Real.log_mul pos.ne' (c.factor_pos i).ne', add_comm]
  have eq (i) : (κ * c.factor i).toNNReal = (c.factor i).toNNReal * κ.toNNReal := by rw [Real.toNNReal_mul pos.le, mul_comm]
  obtain ⟨h1, h2, h3⟩ := continuous_steps W' ℓ pos z
  have hw := (lim isSupportedIn_flat).smul κ.toNNReal
  exact ⟨stepsTend_of_filtLim hw h1 fun i => by rw [w, eq, mul_smul],
    stepsTend_of_filtLim (hw.coneAdd ((hW (isTame_opposite (isOppositeInfo_opposite X ℓ))).smul κ.toNNReal)) h2
      fun i => by rw [w', w, eq, mul_smul, mul_smul, smul_coneAdd],
    stepsTend_of_filtLim ((lim isSupportedIn_steep).smul κ.toNNReal) h3 fun i => by rw [m, eq, mul_smul]⟩

theorem HasBounds.limit {𝔩 : HeightOneSpectrum (𝓞 F)} (lim : D.Lim (fun i => c.factor i • V i 𝔩) (V' 𝔩))
    {J : ∀ i, Line (H i).toBundle (V i) (n * c.factor i)} {J' : Line G'.toBundle V' n}
    (hJ : ∀ z s, L.SubLim (fun i => (J i).sub z (s * c.factor i)) (J'.sub z s)) (h : ∀ i, HasBounds (W i) ℓ 𝔩 (J i)) :
    HasBounds W' ℓ 𝔩 J' := by
  intro κ σ n' v K hκ hσ hK hn hv z
  have pos := c.factor_pos
  have each (i) := h i (v := v) (mul_pos hκ (pos i)) (mul_pos hσ (pos i)) hK (mul_lt_mul_of_pos_right hn (pos i))
    (lt_of_eq_of_lt (by have := pos i; field_simp) hv) z
  have steps := stepsTend_windows ℓ hW hκ
  have fam : L.SubLim (fun i => family (W i) ℓ (J i) (κ * c.factor i) (σ * c.factor i) K) (family W' ℓ J' κ σ K) := by
    simpa only [family, neg_mul] using Scales.BundleLimit.SubLim.finset_inf univ fun (j : Fin K) _ =>
      subLim_jetsOn (hJ (.some j.1)) ((steps (.some j.1)).1 (-σ)) σ
  obtain ⟨hw, hw', hm⟩ := steps z
  refine ⟨.limit (hJ z) fam hw.zero hw fun i => (each i).1, .limit (hJ z) fam hw.zero hm fun i => (each i).2.1, fun δ hδ =>
    ge_of_tendsto' (fam.tendsto_lengthMod (L.tensor.right hw'.zero) (D.smul δ lim)) fun i => ?_⟩
  replace pos := pos i
  rw [smul_smul, le_div_iff₀ pos]
  refine le_of_eq_of_le ?_ ((each i).2.2 (δ * c.factor i) (by positivity))
  simp only [size_smul, FieldDepths.size_eq]
  field_simp

end LineFamily

end FontaineMazurTheory.Transfer
