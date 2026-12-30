import Gln.GaussianModel.SteinbergForms.FactorTheorem.Koszul.Defs
import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.Main

namespace SteinbergForms.Factor.Koszul

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam MeasureTheory Filter
open SteinbergRankThree (AdicField ℓ)
open scoped NNReal Pointwise

noncomputable section

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H : Type} [Leaf P] [TopologicalSpace H]
  [MeasureSpace H] {μ ν ρ τ : σ → H → P → ℝ≥0} {Y : Set P} {u v : ℤ}

def sz (u : ℤ) (i : σ) (_ : H) (_ : P) : ℝ≥0 := size u i

theorem isNef_sz (u) : IsNef (sz u : σ → H → P → ℝ≥0) := .size u

theorem le_congr {L : Cuts K P H} {s} (h : L.Le s ρ) (e : ∀ᶠ i in σ.𝒰, ∀ g z, ρ i g z ≤ τ i g z) : L.Le s τ :=
  h.mono fun _ => e.mono fun _ e _ _ _ _ => e ..

theorem one_le_ell_height (z : P) : 1 ≤ ℓ * height z := one_le_mul one_lt_ell.le (one_le_height z)

structure Poly (μ : σ → H → P → ℝ≥0) : Prop extends IsWeight μ where
  out : ∃ n : ℕ, ∀ᶠ i in σ.𝒰, ∀ g z, μ i g z ≤ (ℓ * height z) ^ (n * σ.N i)

namespace Poly

theorem mono (h : Poly μ) (w : IsWeight ν) (l : ∀ᶠ i in σ.𝒰, ∀ g z, ν i g z ≤ μ i g z) : Poly ν :=
  ⟨w, h.out.imp fun _ h => (h.and l).mono fun _ h g z => (h.2 g z).trans (h.1 g z)⟩

theorem mul : Poly μ → Poly ν → Poly (μ * ν) := fun ⟨a, n, h⟩ ⟨b, m, k⟩ =>
  ⟨a.mul b, n + m, (h.and k).mono fun _ h g z => by rw [add_mul, pow_add]; exact mul_le_mul' (h.1 g z) (h.2 g z)⟩

theorem sup : Poly μ → Poly ν → Poly (μ ⊔ ν) := fun ⟨a, n, h⟩ ⟨b, m, k⟩ => ⟨a.sup b, n + m, (h.and k).mono fun _ h g z => by
  have := one_le_ell_height z
  exact sup_le ((h.1 g z).trans (by gcongr; simp)) ((h.2 g z).trans (by gcongr; simp))⟩

theorem power {ω : P → ℝ≥0} {n : σ → ℕ} (c : IsCount n) (m : ℕ) (l : ∀ z, ω z ≤ (ℓ * height z) ^ m) :
    Poly fun i (_ : H) z => ω z ^ n i := by
  refine ⟨.power (.of_bounded fun R => ⟨(ℓ * ℓ ^ R) ^ m, fun z r => by grw [l, mem_region_iff_height.1 r]⟩) c, ?_⟩
  obtain ⟨a, c⟩ := c
  refine ⟨m * a, c.mono fun i c g z => ?_⟩
  have := one_le_ell_height z
  grw [l, ← pow_mul, c, mul_assoc]

protected theorem size (t) : Poly fun (i : σ) (_ : H) (_ : P) => size t i :=
  ⟨by ordinary, ⌈t⌉₊, .of_forall fun i _ z => by grw [← one_le_height z, mul_one, ← size_natCast, ← Nat.le_ceil]⟩

protected theorem growth (t) : Poly (growth t : σ → H → P → ℝ≥0) :=
  (Poly.size t).mul (power (.expo t) 1 fun z => by simpa using one_lt_ell.le)

theorem prod {ι : Type*} (s : Finset ι) {μ : ι → σ → H → P → ℝ≥0} (h : ∀ a, Poly (μ a)) : Poly fun i g z => ∏ a ∈ s, μ a i g z := by
  simpa only [Finset.prod_fn] using Finset.prod_induction (s := s) μ Poly (fun _ _ => mul) (by simpa [Pi.one_def] using Poly.size (σ := σ) (H := H) (P := P) 0) fun a _ => h a

end Poly

structure Tame (Y : Set P) (u : ℤ) (μ : σ → H → P → ℝ≥0) : Prop extends Poly μ where
  bound : ∀ᶠ i in σ.𝒰, ∀ g, ∀ z ∈ Y, μ i g z ≤ size u i

namespace Tame

theorem mono (h : Tame Y u μ) (l : u ≤ v) : Tame Y v μ := ⟨h.1, h.2.mono fun _ h g z m => (h g z m).trans (by simpa)⟩

theorem mul (a : Tame Y u μ) (b : Tame Y v ν) : Tame Y (u + v) (μ * ν) :=
  ⟨a.1.mul b.1, (a.2.and b.2).mono fun _ h g z m => by rw [Int.cast_add, size_add]; exact mul_le_mul' (h.1 g z m) (h.2 g z m)⟩

theorem sup (a : Tame Y u μ) (b : Tame Y u ν) : Tame Y u (μ ⊔ ν) :=
  ⟨a.1.sup b.1, (a.2.and b.2).mono fun _ h g z m => sup_le (h.1 g z m) (h.2 g z m)⟩

protected theorem sz (u) : Tame Y u (sz u : σ → H → P → ℝ≥0) := ⟨.size _, .of_forall fun _ _ _ _ => le_rfl⟩

end Tame

theorem Poly.tame (h : Poly μ) {R} (l : Y ⊆ region P R) : ∃ n : ℕ, Tame Y n μ :=
  let ⟨n, k⟩ := h.out
  ⟨(R + 1) * n, h, k.mono fun i k g z m => by
    grw [k, mem_region_iff_height.1 (l m), Int.cast_natCast, size_natCast, ← pow_succ', ← pow_mul, mul_assoc]⟩

variable [Group Γ] [MulAction Γ P] [MulAction Γ H] {p : Polarisation P Γ} {W : Set H} (C : Colouring p W) (c : Fin C.m)

def rel (z : P) : ℝ≥0 := ‖C.θ c z‖₊ / p.ω z

theorem rel_le_one (z) : rel C c z ≤ 1 := div_le_one_of_le₀ ((C.peak c).choose_spec.le z) (by simp)

theorem exists_rel_pow {r : ℝ≥0} (l : r < 1) : ∃ n, ∀ z x, x ≤ rel C c z → x ≤ r → x ^ n * (ℓ * height z) ≤ 1 := by
  rcases isEmpty_or_nonempty P with _ | ⟨⟨y⟩⟩; · simp
  obtain ⟨a, h⟩ := C.peak c
  have q : 0 < rel C c y ^ a := pow_pos (div_pos (nnnorm_pos.2 (h.ne_zero y)) (p.pos y)) _
  obtain ⟨b, k⟩ := (((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one l).mul_const (ℓ * ((ℓ * height y) ^ a / rel C c y ^ a))).eventually_le_const
    (u := 1) (by simp)).exists
  refine ⟨b + a, fun z x s t => le_trans ?_ k⟩
  rw [pow_add, mul_assoc, mul_left_comm (x ^ a)]; gcongr
  grw [le_div_iff₀' q, s, ← mul_assoc, ← mul_pow]; exact h.decay y z

theorem absorb (h : Poly μ) {r : ℝ≥0} (l : r < 1) (u : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ i in σ.𝒰, ∀ g z x, x ≤ rel C c z → x ≤ r → x ^ expo (k + 1) i * μ i g z ≤ size u i := by
  obtain ⟨a, s⟩ := exists_rel_pow C c l
  obtain ⟨n, h⟩ := (h.mul (.size (-u))).out
  filter_upwards [eventually_ge_atTop (a * n)] with k b
  filter_upwards [h, eventually_mul_lt_exponent (σ := σ) (s := (a * n : ℕ)) (t := k + 1) (mod_cast Nat.lt_succ_of_le b)] with i h e g z x v w
  have h := h g z
  simp only [Pi.mul_apply, size_neg] at h
  grw [← div_le_one (size_pos ..), mul_div_assoc, div_eq_mul_inv, h,
    pow_le_pow_of_le_one (by simp) (w.trans l.le) (show a * n * σ.N i ≤ expo (k + 1) i from mod_cast e.le), mul_assoc a, pow_mul x, ← mul_pow,
    s z x v w, one_pow]

theorem absorb_tame {r : ℝ≥0} (l : r < 1) (h : Tame {z | r < rel C c z} u μ) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ i in σ.𝒰, ∀ g z, rel C c z ^ expo (k + 1) i * μ i g z ≤ size u i :=
  (absorb C c h.1 l u).mono fun _ k => (k.and h.2).mono fun _ k g z =>
    (le_or_gt (rel C c z) r).elim (k.1 g z _ le_rfl) fun m => by grw [rel_le_one, k.2 g z m]; simp

theorem exists_rel_region {r : ℝ≥0} (l : 0 < r) : ∀ᶠ R in atTop, {z | r < rel C c z} ⊆ region P R :=
  ((C.peak c).choose_spec.eventually_mem l).mono fun _ h z m => h z ((lt_div_iff₀ (p.pos z)).1 m)

def peakPow (k : ℕ) (i : σ) (z : P) : Cl := C.θ c z ^ expo (k + 1) i

theorem isMult_peakPow (k) : IsMult (peakPow (σ := σ) C c k) := (C.peak c).choose_spec.isFn.isMult_pow (.expo _)

theorem nnnorm_peakPow (k) (i : σ) (g : H) (z) : ‖peakPow C c k i z‖₊ = rel C c z ^ expo (k + 1) i * p.weight (k + 1) i g z := by
  simp [peakPow, rel, Polarisation.weight, ← mul_pow]

variable (L : Label K P Γ H) (k : ℕ) (j : Cocycle σ P Γ)

def term : L.End := L.only (C.Z c) * L.mul (peakPow C c k)

def Lifts (φ s : L.Fun) : Prop := HasSum (fun γ : Γ => L.act (j * p.cocycle (k + 1)) γ (term C c L k φ)) s

def lift (φ : L.Fun) : L.Fun := L.series (j * p.cocycle (k + 1)) (term C c L k φ)

variable [IsLamination P Γ H]

def scalar : L.End := C.net.scalar L.toCuts (k + 1) c

theorem _root_.SteinbergRankThree.Lam.IsScalar.isForm {α : Type} {Z : α → Set H} {f} (h : IsScalar Z f) (q : j.Permutes Z f) (w : IsWeight μ)
    (l : ∀ a, ∀ᶠ i in σ.𝒰, ∀ g z, ‖f a i z‖₊ ≤ μ i g z) : IsForm L j μ (L.scalar Z f) := by
  lamination_instances P Γ H
  exact ⟨⟨h.continuous, fun m => (h.commute_only m).symm, fun m => (h.commute_mul m).symm, fun v =>
    h.le v (w.mul v) fun a _ => (l a).mono fun _ l g _ z _ => mul_le_mul_left (l g z) _⟩,
    fun _ _ => Label.act_scalar h q (.of_forall fun _ _ => mul_comm ..)⟩

theorem isForm_scalar : IsForm L (p.cocycle (k + 1)) (p.weight (k + 1)) (scalar C c L k) := by
  refine (C.net.isScalar (by positivity) c).isForm L _ ?_ (p.isNef _).1 fun γ => .of_forall fun i g z => ?_
  · convert (p.cocycle (σ := σ) (k + 1)).permutes_orbit (C.Z c) (peakPow C c k) using 1; ext; exact mul_pow ..
  · rw [nnnorm_pow]; exact pow_le_pow_left' (C.net.le c γ z) _

variable {C c L k j} {φ ψ s t : L.Fun}

theorem le_term (h : L.Le φ (μ * ρ)) (a : IsWeight μ) (b : IsWeight ρ) :
    L.Le (term C c L k φ) fun i g z => rel C c z ^ expo (k + 1) i * μ i g z * (ρ i g z * p.weight (k + 1) i g z) := by
  lamination_instances P Γ H
  refine (h.mul (a.mul b) (isMult_peakPow C c k)).only (C.measurable c) fun _ => .of_forall fun i g _ z _ => le_of_eq ?_
  simp only [nnnorm_peakPow C c k i g, Pi.mul_apply]; ring

variable (C c L) in
theorem lifts (a : Poly μ) : ∀ᶠ k in atTop, ∀ {j ρ φ}, IsWeight ρ → j.Keeps ρ → L.Le φ (μ * ρ) → Lifts C c L k j φ (lift C c L k j φ) := by
  obtain ⟨R, r⟩ := (exists_rel_region C c (r := 2⁻¹) (by simp)).exists
  obtain ⟨n, h⟩ := (a.mul (.power .N (ω := height) 1 fun z => by simpa using one_lt_ell.le)).tame r
  filter_upwards [absorb_tame C c (by norm_num) h] with k h j ρ φ b q l
  have w : IsWeight fun (i : σ) (_ : H) z => rel C c z ^ expo (k + 1) i := .power (.of_bounded fun _ => ⟨1, fun z _ => rel_le_one C c z⟩) (.expo _)
  have v := b.mul (p.isNef (k + 1)).1
  refine Label.Decays.hasSum <| Label.decays_of_le (le_term l a.1 b) ((q.mul (p.keeps_weight _)).decays v ((w.mul a.1).mul v) one_pos (t := n) (h.mono fun i h g z => ?_))
  gcongr ?_ * _
  rw [one_mul, NNReal.rpow_natCast, inv_pow, le_mul_inv_iff₀ (by simp), mul_assoc]; simpa using h g z

namespace Lifts

theorem le (h : Lifts C c L k j φ s) (l : L.Le φ (μ * ρ)) (a : IsWeight μ) (b : IsWeight ρ) (q : j.Keeps ρ)
    (r : ∀ᶠ i in σ.𝒰, ∀ g z, rel C c z ^ expo (k + 1) i * μ i g z ≤ size u i) : L.Le s (sz u * ρ * p.weight (k + 1)) := by
  rw [← HasSum.tsum_eq h, mul_assoc]
  exact Label.le_series (le_congr (le_term l a b) (r.mono fun _ r g z => mul_le_mul_left (r g z) _)) ((isNef_sz u).1.mul (b.mul (p.isNef _).1))
    ((q.mul (p.keeps_weight _)).mul_left (.const _))

omit [IsLamination P Γ H]

theorem zero : Lifts C c L k j 0 0 := by simp [Lifts]

theorem add (a : Lifts C c L k j φ s) (b : Lifts C c L k j ψ t) : Lifts C c L k j (φ + ψ) (s + t) := by simpa [Lifts] using HasSum.add a b

theorem sub (a : Lifts C c L k j φ s) (b : Lifts C c L k j ψ t) : Lifts C c L k j (φ - ψ) (s - t) := by simpa [Lifts] using HasSum.sub a b

theorem sum {ι : Type*} {S : Finset ι} {φ s : ι → L.Fun} (h : ∀ a ∈ S, Lifts C c L k j (φ a) (s a)) :
    Lifts C c L k j (∑ a ∈ S, φ a) (∑ a ∈ S, s a) := by simpa [Lifts] using hasSum_sum h

theorem zsmul (a : Lifts C c L k j φ s) (n : ℤ) : Lifts C c L k j (n • φ) (n • s) := by simpa [Lifts] using HasSum.const_smul n a

theorem map (a : Lifts C c L k j φ s) {j' Φ} (h : IsForm L j' μ Φ) : Lifts C c L k (j * j') (Φ φ) (Φ s) := by
  refine (HasSum.map a Φ h.continuous).congr_fun fun γ => ?_
  rw [Function.comp_apply, ← h.act, mul_right_comm]
  exact congrArg _ (LinearMap.congr_fun ((h.commute_only (C.measurable c)).mul_left (h.commute_mul (isMult_peakPow C c k))) φ)

end Lifts

theorem orbit_peakPow : (p.cocycle (σ := σ) (k + 1)).orbit (peakPow C c k) = fun γ i z => C.net.θ c γ z ^ expo (k + 1) i := by
  ext; exact (mul_pow ..).symm

theorem act_term (γ : Γ) (φ) : L.act (j * p.cocycle (k + 1)) γ (term C c L k φ) =
    L.only (γ • C.Z c) (L.mul (fun i z => C.net.θ c γ z ^ expo (k + 1) i) (L.act j γ φ)) := by
  rw [term, Module.End.mul_apply, Label.act_only _ (C.measurable c),
    Label.act_mul (j := j) (j' := p.cocycle (k + 1)) (.of_forall fun _ _ => mul_comm ..) (isMult_peakPow ..), orbit_peakPow]

theorem lifts_scalar (w : W ⊆ L.window) (m : s ∈ L.sections j) : Lifts C c L k j s (scalar C c L k s) := by
  lamination_instances P Γ H
  have h := C.net.isScalar (σ := σ) (w := k + 1) (by positivity) c
  refine (h.hasSum s).congr_fun fun (γ : Γ) => ?_
  rw [act_term, (Label.mem_sections.1 m).2, Cuts.only_mul _ (h.isMult γ), Cuts.only_mul _ (h.isMult γ),
    Cuts.only_only (h.measurable γ) (L.measurable_smul_window γ), Set.inter_eq_left.2 (Set.smul_set_mono ((C.subset c).trans w))]

end

end SteinbergForms.Factor.Koszul
