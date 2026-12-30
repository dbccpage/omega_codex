import Gln.GaussianModel.QuaternionForms.Zeros.Basic.ProperFunctions
import Gln.GaussianModel.QuaternionForms.Zeros.Limit.SymmetricMeasures

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace Zeros

variable {E B R : Type} [VField E] [NRing B] [NRing R] {a b : E} {C s s' : ℝ} {M : ℕ} {U : Set (Pt R)}

def Spread (C : ℝ) (a : E) : Prop := a = 0 ∨ ∃ L : ℝ≥0, len a = L ∧ rks (C * L) a = 1

theorem spread_of_within (w : Within s s' a) (p : 0 < s) : Spread (s' / s) a := by
  obtain ⟨L, e⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top w.len_le)
  have l : s ≤ L := ENNReal.ofReal_le_coe.1 ((le_len w.le).trans e.ge)
  refine .inr ⟨L, e.symm, w.rks_eq_one ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ p]; gcongr; exact p.le.trans w.le_bound

theorem Spread.le_lenTo (h : Spread C a) (c : 0 ≤ C) (i : 0 ≤ v a) (p : IsPow a M b) (σ : ℝ≥0) (l : σ ≤ len a) :
    σ * (M - C * √M) ≤ lenTo (M * σ) b := by
  obtain rfl | ⟨L, e, r⟩ := h
  · rw [lenTo_eq_self (by positivity) (p.le_v (by simp)), mul_comm]; gcongr; exact sub_le_self _ (by positivity)
  obtain rfl | q := eq_zero_or_pos σ
  · simp
  rw [e, ENNReal.coe_le_coe] at l
  have o : (0 : ℝ) < L := q.trans_le l
  have k := p.le_lenTo i (r := C * L) (by positivity) (M * L)
  rw [show lenTo (C * L) a = L by simpa [len_eq_lenTo r] using congrArg ENNReal.toReal e, min_self] at k
  have := (concaveOn_lenTo b).2 (show (0 : ℝ) ≤ M * L by positivity) self_mem_Ici (show (0 : ℝ) ≤ σ / L by positivity)
    (sub_nonneg.2 ((div_le_one o).2 (NNReal.coe_le_coe.2 l))) (by simp)
  simp only [lenTo_of_nonpos le_rfl, smul_eq_mul, mul_zero, add_zero] at this
  calc σ * (M - C * √M) = σ / L * (M * L - C * L * √M) := by field_simp
    _ ≤ σ / L * lenTo (M * L) b := by gcongr
    _ ≤ _ := this.trans_eq (by congr 1; field_simp)

theorem exists_row [HasConst R] {a b : R} {C'} (c : 0 ≤ C) (c' : 0 ≤ C') (h : ∀ x ∈ U, Spread C (x a) ∧ Spread C' (x b)) {q : ℝ≥0} (l : q < 1)
    (f : Frame) : ∃ M ≠ (0 : ℕ), ∃ γ, ∀ x ∈ U, x.len (standardTensorPower f M a + standardTensorPower f M b * γ) ∈ Icc (q * M * min (x.len a) (x.len b)) (M * min (x.len a) (x.len b)) := by
  obtain ⟨M, o, w⟩ := ((eventually_ne_atTop 0).and (((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
    (sub_pos.2 (NNReal.coe_lt_one.2 l))).eventually_ge_atTop (C + C'))).exists
  obtain ⟨γ, d⟩ := Pt.exists_row (standardTensorPower f M a) (standardTensorPower f M b)
  refine ⟨M, o, γ, fun x m => ?_⟩
  have r : IsRow (x (standardTensorPower f M a)) (x (standardTensorPower f M b)) (x (standardTensorPower f M a + standardTensorPower f M b * γ)) :=
    ⟨𝒪.coe_divides.2 (d _ x.hom).1, 𝒪.coe_divides.2 (d _ x.hom).2, 1, x γ, by simp⟩
  have p (a : R) : IsPow (x a) M (x (standardTensorPower f M a)) := (isPow_tensorPower f M a).map ((𝒪.incl _).comp x.hom)
  constructor
  · refine ENNReal.mul_le_of_forall_lt fun _ k σ s => (mul_le_mul_left k.le _).trans ?_
    lift σ to ℝ≥0 using s.ne_top
    refine le_trans ?_ (x.lenTo_le_len (M * σ) _)
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal, ← Pt.lenTo_hom]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₁ := (h x m).1.le_lenTo c (by simp) (p a) σ (by simpa using s.le.trans (min_le_left ..))
    have h₂ := (h x m).2.le_lenTo c' (by simp) (p b) σ (by simpa using s.le.trans (min_le_right ..))
    have h₃ := r.add_le_lenTo (s := M * σ) (by positivity)
    have h₄ := mul_le_mul_of_nonneg_right w (Real.sqrt_nonneg M)
    rw [comp_apply, mul_assoc, Real.mul_self_sqrt M.cast_nonneg] at h₄
    push_cast
    linarith [mul_le_mul_of_nonneg_left h₄ σ.coe_nonneg]
  · rw [mul_min, ← x.len_isPow (isPow_tensorPower f M a), ← x.len_isPow (isPow_tensorPower f M b)]
    simpa only [Pt.len_hom] using le_min r.left.len_le r.right.len_le

omit [NRing R] in
theorem rises_of_tendsto {X : Type} {U : Set X} {f : ℕ → X → ℝ≥0∞} {ψ} (m : ∀ x ∈ U, ∀ k, f k x ≤ f (k + 1) x)
    (t : ∀ x ∈ U, Tendsto (f · x) atTop (𝓝 (ψ x))) : Rises U f ψ := fun x s =>
  ⟨monotone_nat_of_le_succ (m x s), iSup_eq_of_tendsto (monotone_nat_of_le_succ (m x s)) (t x s)⟩

namespace Rises

variable {X : Type} {U : Set X} {f g : ℕ → X → ℝ≥0∞} {φ ψ : X → ℝ≥0∞} {x : X}

theorem tendsto (r : Rises U f φ) (m : x ∈ U) : Tendsto (f · x) atTop (𝓝 (φ x)) := (r x m).2 ▸ tendsto_atTop_iSup (r x m).1
theorem step (r : Rises U f φ) (m : x ∈ U) (k) : f k x ≤ f (k + 1) x := (r x m).1 k.le_succ
theorem congr (r : Rises U f φ) (e : EqOn φ ψ U) : Rises U f ψ := fun x m => e m ▸ r x m
protected theorem const : Rises U (fun _ => φ) φ := fun _ _ => ⟨monotone_const, iSup_const⟩

theorem add (r : Rises U f φ) (s : Rises U g ψ) : Rises U (fun k x => f k x + g k x) fun x => φ x + ψ x :=
  rises_of_tendsto (fun _ m k => add_le_add (r.step m k) (s.step m k)) fun _ m => (r.tendsto m).add (s.tendsto m)

protected theorem min (r : Rises U f φ) (s : Rises U g ψ) : Rises U (fun k x => min (f k x) (g k x)) fun x => min (φ x) (ψ x) :=
  rises_of_tendsto (fun _ m k => min_le_min (r.step m k) (s.step m k)) fun _ m => (r.tendsto m).min (s.tendsto m)

theorem mul (r : Rises U f φ) {c : ℕ → ℝ≥0} {d : ℝ≥0} (o : Monotone c) (t : Tendsto c atTop (𝓝 d)) (p : d ≠ 0) :
    Rises U (fun k x => c k * f k x) fun x => d * φ x :=
  rises_of_tendsto (fun _ m k => mul_le_mul' (ENNReal.coe_le_coe.2 (o k.le_succ)) (r.step m k)) fun _ m =>
    ENNReal.Tendsto.mul (ENNReal.tendsto_coe.2 t) (by simp [p]) (r.tendsto m) (by simp)

theorem const_mul (r : Rises U f φ) (c : ℝ≥0∞) : Rises U (fun k x => c * f k x) fun x => c * φ x := fun x m =>
  ⟨(r x m).1.const_mul' c, by rw [← ENNReal.mul_iSup, (r x m).2]⟩

theorem squeeze (r : Rises U f φ) (l : ∀ k, ∀ x ∈ U, g k x ∈ Icc (f k x) (f (k + 1) x)) : Rises U g φ :=
  rises_of_tendsto (fun x m k => (l k x m).2.trans (l _ x m).1) fun x m =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le (r.tendsto m) tendsto_const_nhds (fun k => (l k x m).1) fun k => (l k x m).2.trans (r.le _ m)

end Rises

theorem exists_rows [HasConst R] {φ : B →ᵣ R} {K} (anch : Pt.Anchored K) (sub : U ⊆ Pt.comap φ ⁻¹' K) {ξ : R} (hC : 0 ≤ C)
    (spread : ∀ x : Pt R, Spread C (x ξ)) {t ψ} {m n : ℝ≥0} (pos : 0 < m) (depth : ∀ x : Pt R, x.len ξ = m * t x) (h : IsProper U t n ψ) :
    ∃ δ > (0 : ℝ≥0), ∃ (M : ℕ → ℕ) (p d : ℕ → R) (ϖ : ℕ → B) (c : ℕ → ℝ≥0), Tendsto (fun k => c k * (M k * m)) atTop (𝓝 n) ∧
      Rises U (fun k x => c k * x.len (p k + φ (ϖ k) * d k)) ψ ∧ ∀ k, M k ≠ 0 ∧ IsPow ξ (M k) (p k) ∧ ∀ y ∈ K, (M k * δ : ℝ) ≤ v (y (ϖ k)) := by
  have := h.pos
  obtain ⟨-, ε, _, u, pot, e⟩ := h.const_mul (c := m / n) (by positivity)
  obtain ⟨a, bd, inc, sup⟩ := pot.exists_seq (anch.preimage φ) sub (ε := (ε / 2 : ℝ≥0)) (by positivity)
  obtain ⟨s, sm, si, st⟩ := exists_seq_strictMono_tendsto' (show 0 < ε / 2 by positivity)
  obtain ⟨θ, θm, θi, θt⟩ := exists_seq_strictMono_tendsto' (show 0 < n / m by positivity)
  choose ϖ w using fun k => anch (s k) (s (k + 1)) (s k).2 (sm k.lt_succ_self)
  have w' k x (h : x ∈ U) := (Pt.within_comap φ x).1 (w k _ (sub h))
  have r₁ : Rises U (fun k x => x.len (a k)) fun x => u x + (ε / 2 : ℝ≥0) := fun x h =>
    ⟨monotone_nat_of_le_succ fun k => le_self_add.trans ((inc k).choose_spec.2 x h), by rw [sup x h, ENNReal.ofReal_coe_nnreal]⟩
  have r₂ : Rises U (fun k x => x.len (φ (ϖ k))) fun _ => (ε / 2 : ℝ≥0) :=
    (rises_of_tendsto (f := fun k _ => s k) (fun _ _ k => ENNReal.coe_le_coe.2 (sm k.lt_succ_self).le) fun _ _ => ENNReal.tendsto_coe.2 st).squeeze
      fun k x h => by simpa using And.intro (le_len (w' k x h).le) (w' k x h).len_le
  have r := (Rises.const (φ := fun x : Pt R => x.len ξ)).min (r₂.add r₁)
  choose D bd using bd
  choose M o γ b using fun k => exists_row (U := U) (a := ξ) (b := φ (ϖ k) * a k) hC (C' := (s (k + 1) + |D k|) / s k) (by positivity)
    (fun x h => ⟨spread x, spread_of_within (by simpa using (w' k x h).mul ((bd k x (sub h)).mono le_rfl (le_abs_self _))) (si k).1⟩)
    ((div_lt_one (θi _).1).2 (θm k.lt_succ_self)) default
  refine ⟨s 0, (si 0).1, M, fun k => standardTensorPower default (M k) ξ, fun k => standardTensorPower default (M k) (a k) * γ k, fun k => standardTensorPower default (M k) (ϖ k),
    fun k => θ (k + 1) / M k, ?_, ((r.mul θm.monotone θt (by positivity)).congr fun x h => ?_).squeeze fun k x h => ?_,
    fun k => ⟨o k, isPow_tensorPower .., fun y h => ((isPow_tensorPower ..).map ((𝒪.incl _).comp y.hom)).le_v (le_v_of_le (w k y h).le (sm.monotone k.zero_le))⟩⟩
  · convert (θt.comp (tendsto_add_atTop_nat 1)).mul_const m using 2 with k
    · have := o k; simp only [comp_apply]; field_simp
    · field_simp
  · rw [div_mul_cancel₀ _ this.ne'] at e
    rw [depth, add_left_comm, ← ENNReal.coe_add, add_halves, add_comm, ← e x h, ← mul_assoc, ← ENNReal.coe_mul, show n / m * (m / n) = 1 by field_simp]
    simp
  have := b k x h
  rw [map_mul, mul_assoc, mul_assoc, ← map_tensorPower, x.len_mul] at this
  obtain ⟨lo, hi⟩ := this
  have := o k
  have := (θi (k + 1)).1
  dsimp only
  constructor
  · grw [← lo, ← mul_assoc, ← mul_assoc]
    gcongr; norm_cast; apply le_of_eq; simp only [Nat.succ_eq_add_one]; field_simp
  · grw [hi, ← mul_assoc]
    refine mul_le_mul' ?_ (r.step h k)
    norm_cast; apply le_of_eq; field_simp

end Zeros
end QuaternionForms
