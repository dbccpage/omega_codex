import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SmallForms.Conductors
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Hecke.Action
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Smooth
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup

noncomputable section
namespace AutomorphicGLn.Family.Small
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField Filter MeasureTheory MvPolynomial
open scoped ENNReal

variable {k : Type} [Field k] [NumberField k] {F : Forms k} {V : ∀ n, F.Form → Submodule ℂ (G k n → ℂ)} {r : ℕ}
  {e : Place k →₀ ℕ} {Z : ℤˣ → ℕ → List (Lie r) →₀ ℂ} {φ : G k r → ℂ}

theorem fixed_comp_invTranspose {S l} (h : Fixed (congruence r S l) φ) : Fixed (congruence r S l) (φ ∘ invTranspose₃) := fun a ha g => by
  simp only [Function.comp, map_mul]
  exact h _ (invTranspose_eq a ▸ transp_mem_Cong ((Cong k r S l).inv_mem ha)) _

theorem invTranspose_flow (X : Lie r) (t : ℝ) : invTranspose₃ (flow X t : G k r) = flow (-X.transpose) t := by
  have : (flow X t : G k r)⁻¹ = flow X (-t) := inv_eq_of_mul_eq_one_right (by rw [← flow_add]; simp)
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [invTranspose_eq, this, transp_apply, flow_apply, flow_apply, show t • -X.transpose = (-t • X).transpose by simp, Matrix.exp_transpose]
  simp [Matrix.one_apply, eq_comm]

theorem invTranspose_mul_flow (g : G k r) (X t) : invTranspose₃ (g * flow X t) = invTranspose₃ g * flow (-X.transpose) t := by rw [map_mul, invTranspose_flow]

theorem isSmooth_comp_invTranspose (h : IsSmooth φ) : IsSmooth (φ ∘ invTranspose₃) :=
  h.comp continuous_invTranspose invTranspose_mul_flow (h.level.imp fun _ => fixed_comp_invTranspose)

theorem tame_comp_invTranspose {d A} (h : Tame d A φ) : Tame d A (φ ∘ invTranspose₃) := fun L hL g => by
  rw [Function.comp_def, derivs_comp invTranspose_mul_flow]
  exact h _ ⟨by simpa using hL.1, by simpa using fun X hX i j => hL.2 X hX j i⟩ _

def Outside (e : Place k →₀ ℕ) (φ : G k r → ℂ) : Prop := ∀ v, e v = 0 → Fixed (congruence r {v} 0) φ

variable (F Z e) in
def DualActs (O : (G k r → ℂ) → G k r → ℂ) (t : Multiset (F.Form × ℝ) → ℂ) : Prop :=
  ∃ T, Acts F r Z e T t ∧ ∀ φ, Outside e φ → T (φ ∘ invTranspose₃) = O φ ∘ invTranspose₃

section
variable {O O' : (G k r → ℂ) → G k r → ℂ} {t t' : Multiset (F.Form × ℝ) → ℂ}

theorem DualActs.congr (h : DualActs F e Z O t) (hO : ∀ φ, Outside e φ → O φ = O' φ) (ht : ∀ τ, t τ = t' τ) :
    DualActs F e Z O' t' :=
  h.imp fun _ H => ⟨funext ht ▸ H.1, fun φ hφ => hO φ hφ ▸ H.2 φ hφ⟩

theorem DualActs.const (c : ℂ) : DualActs F e Z (c • ·) fun _ => c := ⟨_, .const c, fun _ _ => rfl⟩

theorem DualActs.add : DualActs F e Z O t → DualActs F e Z O' t' → DualActs F e Z (O + O') (t + t') :=
  fun ⟨_, a, h⟩ ⟨_, a', h'⟩ => ⟨_, a.add a', fun φ hφ => by rw [Pi.add_apply, h φ hφ, h' φ hφ]; rfl⟩

theorem DualActs.smul (c : ℂ) : DualActs F e Z O t → DualActs F e Z (c • O) (c • t) :=
  fun ⟨_, a, h⟩ => ⟨_, (Acts.const c).comp a, fun φ hφ => by rw [Function.comp_apply, h φ hφ]; rfl⟩

theorem DualActs.comp (out : ∀ φ, Outside e φ → Outside e (O' φ)) :
    DualActs F e Z O t → DualActs F e Z O' t' → DualActs F e Z (O ∘ O') (t * t') :=
  fun ⟨_, a, h⟩ ⟨_, a', h'⟩ => ⟨_, a.comp a', fun φ hφ => by rw [Function.comp_apply, h' φ hφ, h _ (out φ hφ)]; rfl⟩

theorem DualActs.sum {ι : Type} (s : Finset ι) {O : ι → (G k r → ℂ) → G k r → ℂ} {t : ι → Multiset (F.Form × ℝ) → ℂ}
    (h : ∀ i ∈ s, DualActs F e Z (O i) (t i)) : DualActs F e Z (∑ i ∈ s, O i) (∑ i ∈ s, t i) := by
  induction s using Finset.cons_induction with
  | empty => exact (DualActs.const 0).congr (by simp) (by simp)
  | cons i s hi ih => rw [Finset.sum_cons, Finset.sum_cons]; exact (h i (by simp)).add (ih fun i hi => h i (by simp [hi]))

end

theorem dualActs_heckeT {v : Place k} (hv : e v = 0) (j) : DualActs F e Z (heckeT v j) fun τ => hsym (params F τ v) j := by
  have ne : ((√(ResidueFieldSize v) : ℝ) : ℂ) ^ (j * (r - 1)) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (placeNorm_pos₈ v)).ne')
  refine DualActs.congr ⟨_, (Acts.const (((√(ResidueFieldSize v) : ℝ) : ℂ) ^ (j * (r - 1)))⁻¹).comp (.hecke v j hv), fun φ hφ => ?_⟩
    (fun _ _ => rfl) fun τ => inv_mul_cancel_left₀ ne _
  have := heckeT_comp_dual (ι := invTranspose₃) (hasOrder_one v) (fun g => by
    simp only [inv_one, Units.val_one, one_mul, mul_one]; rfl) (fixed_comp_invTranspose (hφ v hv)) j
  rw [show (φ ∘ invTranspose₃) ∘ invTranspose₃ = φ from funext fun g => by simp] at this
  ext g; simp [this]

theorem dualActs_heckeX {v : Place k} (hv : e v = 0) (j) (hj : 0 < j) :
    DualActs F e Z (heckeX v j) fun τ => ((params F τ v).map (· ^ j)).sum := by
  induction j using Nat.strong_induction_on with | _ j ih =>
  have := DualActs.sum (F := F) (Z := Z) (Finset.Ico 1 j) fun i hi => (ih i (Finset.mem_Ico.1 hi).2 (Finset.mem_Ico.1 hi).1).comp
    (fun φ hφ w hw => fixed_heckeT (hφ w hw) _ _) (dualActs_heckeT hv (j - i))
  refine (((dualActs_heckeT hv j).smul j).add (this.smul (-1))).congr (fun φ _ => ?_) fun τ => ?_
  · have z (φ : G k r → ℂ) : heckeX v 0 φ = 0 := by rw [heckeX]; simp
    rw [heckeX, Fin.sum_univ_eq_sum_range fun i => heckeX v i (heckeT v (j - i) φ), Finset.sum_range_eq_add_Ico _ hj, z]
    simp [sub_eq_add_neg]
  · rw [completeSymmetric_newton _ hj]; simp [sub_eq_add_neg]

theorem dualActs_act {b : Poly k} (hb : ∀ x ∈ b.vars, e x.1 = 0) :
    DualActs F e Z (act b) fun τ => eval (powerSums (params F τ)) b := by
  have un {b : Poly k} (h : b ∈ supported ℂ {x : Power k | e x.1 = 0}) {φ : G k r → ℂ} (hφ : Outside e φ) : Unram b φ :=
    fun x hx => hφ _ (mem_supported.1 h hx)
  replace hb : b ∈ supported ℂ {x : Power k | e x.1 = 0} := mem_supported.2 hb
  induction hb using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨x, hx, rfl⟩ := h
    exact (dualActs_heckeX hx x.2 x.2.pos).congr (fun _ _ => (act_X ..).symm) (by simp [powerSums])
  | algebraMap c => exact (DualActs.const c).congr (by simp) (by simp)
  | add _ _ _ _ h h' => exact (h.add h').congr (by simp [act_add]) (by simp)
  | mul _ _ m m' h h' =>
    exact (h.comp (fun φ hφ w hw => fixed_act (hφ w hw) _) h').congr (fun φ hφ => (act_mul (un m hφ) (un m' hφ)).symm) (by simp)

theorem exists_central_pow (hZ : ∀ ε l, ∀ L ∈ (Z ε l).support, L.length ≤ l) (n : ℕ) (ε l) : ∃ T, ∃ C ≥ (0 : ℝ),
    (∀ e, Acts F r Z e T fun τ => (exponents F τ ε).esymm l ^ n) ∧ ∀ φ : G k r → ℂ, IsSmooth φ → IsSmooth (T φ) ∧
    (∀ Ω, IsClosed Ω → φ.support ⊆ Ω → (T φ).support ⊆ Ω) ∧ ∀ A, Tame (l * n) A φ → Tame 0 (C * A) (T φ) := by
  induction n with
  | zero => exact ⟨((1 : ℂ) • ·), 1, zero_le_one, fun e => by simpa only [pow_zero] using Acts.const 1, by simp⟩
  | succ n ih =>
    obtain ⟨T, C, C0, acts, H⟩ := ih
    obtain ⟨C', C0', H'⟩ := exists_tame_diffOp (k := k) _ (hZ ε l)
    refine ⟨T ∘ diffOp (Z ε l), C * C', by positivity, fun e => (acts e).comp (.central ε l), fun φ sm => ?_⟩
    obtain ⟨h1, h2, h3⟩ := H _ (sm.diffOp (Z ε l))
    refine ⟨h1, fun Ω cl sub => h2 Ω cl fun g hg => ?_, fun A hA => mul_assoc C C' A ▸ h3 _ (H' _ _ _ sm hA)⟩
    by_contra out
    exact hg (by simp [diffOp, Finsupp.sum, fun L => Function.support_subset_iff'.1 (support_derivs_subset cl sub L) g out])

theorem eLpNorm_le_of_support {μ : Measure (G k r)} {Ω : Set (G k r)} {A : ℝ} (hφ : Continuous φ) (sub : φ.support ⊆ Ω)
    (le : ∀ g, ‖φ g‖ ≤ A) : eLpNorm φ 2 μ ≤ .ofReal A * μ Ω ^ (2⁻¹ : ℝ) := by
  rw [← eLpNorm_restrict_eq_of_support_subset hφ.aestronglyMeasurable sub]
  simpa [mul_comm] using eLpNorm_le_of_ae_bound (p := 2) (μ := μ.restrict Ω) hφ.aestronglyMeasurable (.of_forall le)

theorem eLpNorm_act_le (hF : F.ImaginaryQuadraticCuspFormHypotheses) (hV : Adelic.AdelicCuspFormHypotheses F V) (hr : 1 ≤ r) (n : ℕ) : ∃ C ≥ (0 : ℝ),
    ∀ (φ : G k r → ℂ) (e Ω) (A R S η M : ℝ) (b : Poly k), IsSmooth φ → HasLevel e φ →
    (∀ γ ∈ global k r, ∀ g, (φ ∘ invTranspose₃) (γ * g) = (φ ∘ invTranspose₃) g) → CompactMod (global k r) (φ ∘ invTranspose₃) →
    IsClosed Ω → (φ ∘ invTranspose₃).support ⊆ Ω → 1 ≤ R → 1 ≤ S → 0 ≤ η → 0 ≤ M → (∀ l ≤ r * n, Tame l (R ^ l * A) φ) →
    (∀ x ∈ b.vars, e x.1 = 0) → (∀ τ ∈ Adelic.spectrum F V r e, ‖eval (powerSums (params F τ)) b‖ ≤ M ∧
      ((∀ x ∈ τ, F.conductor x.1 ≤ (levelNorm e * ((2 + 2 * r) * (R * S)) ^ 2) ^ r) → ‖eval (powerSums (params F τ)) b‖ ≤ η)) →
    eLpNorm (act b φ ∘ invTranspose₃) 2 (quot (global k r) .univ) ≤
      .ofReal (η * A + C * (M * A / S ^ n)) * quot (global k r) .univ Ω ^ (2⁻¹ : ℝ) := by
  obtain ⟨Z, hZ, plancherel_addChar_sum_sq_le⟩ := hV.plancherel r hr
  choose T C C0 acts hT using fun i : ℤˣ × ℕ => exists_central_pow (F := F) hZ n i.1 i.2
  let I := (Finset.univ : Finset ℤˣ) ×ˢ Finset.Icc 1 r
  refine ⟨∑ i ∈ I, C i, Finset.sum_nonneg fun i _ => C0 i, ?_⟩
  intro φ e Ω A R S η M b sm lev aut cpt cl sub R1 S1 η0 M0 tame vars bound
  have sm' := isSmooth_comp_invTranspose sm
  obtain ⟨X, _, μ, τ, H⟩ := plancherel_addChar_sum_sq_le _ e sm' (fixed_comp_invTranspose lev) aut cpt
  obtain ⟨T₀, acts₀, eq⟩ := dualActs_act (F := F) (Z := Z) vars
  rw [← eq φ fun v hv a ha => lev a (Cong_mono (Set.subset_univ {v}) (e := 0) (by simp [hv]) ha), (H _ _ acts₀).2]
  have t0 : Tame 0 A (φ ∘ invTranspose₃) := by simpa using tame_comp_invTranspose (tame 0 (by simp))
  have A0 := t0.nonneg
  set W := quot (global k r : Set (G k r)) .univ Ω ^ (2⁻¹ : ℝ)
  have one {T t} (a : Acts F r Z e T t) {B c : ℝ} (hc : 0 ≤ c) (s : IsSmooth (T (φ ∘ invTranspose₃))) (sub : (T (φ ∘ invTranspose₃)).support ⊆ Ω)
      (le : Tame 0 B (T (φ ∘ invTranspose₃))) : eLpNorm (c • fun x => ‖t (τ x)‖) 2 μ ≤ .ofReal (c * B) * W := by
    rw [eLpNorm_const_smul, eLpNorm_norm _ (H _ _ a).1.aestronglyMeasurable, ← (H _ _ a).2, ENNReal.ofReal_mul hc, mul_assoc, Real.enorm_eq_ofReal hc]
    exact mul_le_mul_right (eLpNorm_le_of_support s.cont sub le.norm_le) _
  let u (i : ℤˣ × ℕ) := (M / ((R * S) ^ i.2) ^ n) • fun x => ‖(exponents F (τ x) i.1).esymm i.2 ^ n‖
  have u0 (i x) : 0 ≤ u i x := by simp only [u, Pi.smul_apply, smul_eq_mul]; positivity
  have pt (x) : ‖eval (powerSums (params F (τ x))) b‖ ≤ ((η • fun _ => ‖(1 : ℂ)‖) + ∑ i ∈ I, u i : X → ℝ) x := by
    simp only [Pi.add_apply, Pi.smul_apply, norm_one, smul_eq_mul, mul_one, Finset.sum_apply]
    by_cases! h : ∀ ε, ∀ l ∈ Finset.Icc 1 r, ‖(exponents F (τ x) ε).esymm l‖ ≤ (R * S) ^ l
    · exact le_add_of_le_of_nonneg ((bound _ (τ x).2).2 fun _ =>
        conductor_le hF hV (τ x).2 (one_le_mul_of_one_le_of_one_le R1 S1) h) (Finset.sum_nonneg fun i _ => u0 i x)
    · obtain ⟨ε, l, hl, lt⟩ := h
      refine le_add_of_nonneg_of_le η0 (le_trans ((bound _ (τ x).2).1.trans ?_)
        (Finset.single_le_sum (a := (ε, l)) (fun i _ => u0 i x) (Finset.mem_product.2 ⟨Finset.mem_univ _, hl⟩)))
      simp only [u, Pi.smul_apply, smul_eq_mul, norm_pow]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; gcongr
  have each : ∀ i ∈ I, eLpNorm (u i) 2 μ ≤ .ofReal (C i * (M * A / S ^ n)) * W := by
    intro i hi
    obtain ⟨l1, lr⟩ := Finset.mem_Icc.1 (Finset.mem_product.1 hi).2
    obtain ⟨h1, h2, h3⟩ := hT i _ sm'
    refine (one (acts i e) (by positivity) h1 (h2 Ω cl sub) (h3 _ (tame_comp_invTranspose (tame _ (by gcongr))))).trans ?_
    gcongr ENNReal.ofReal ?_ * _
    have := C0 i
    calc _ = C i * (M * A / (S ^ i.2) ^ n) := by rw [pow_mul, mul_pow, mul_pow]; field_simp
      _ ≤ _ := by gcongr; exact le_self_pow₀ S1 (by omega)
  have pos (i) : 0 ≤ C i * (M * A / S ^ n) := mul_nonneg (C0 i) (by positivity)
  refine (eLpNorm_mono_real (H _ _ acts₀).1.aestronglyMeasurable pt).trans ((eLpNorm_add_le one_le_two).trans ?_)
  rw [Finset.sum_mul, ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun i _ => pos i), add_mul,
    ENNReal.ofReal_sum_of_nonneg fun i _ => pos i, Finset.sum_mul]
  exact add_le_add (one (.const 1) η0 (by simpa using sm') (by simpa only [one_smul] using sub) (by simpa using t0))
    ((eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum each))

end AutomorphicGLn.Family.Small
