import Gln.GaussianModel.RationalPoints.Construction.Poincare.Volume
import Gln.GaussianModel.RationalPoints.Construction.Poincare.BellInequalityMaximum
import Gln.GaussianModel.RationalPoints.Construction.Poincare.Moments

noncomputable section
namespace GaussianFoundations.Points.Construction.Poincare
open Lin.Sub Zeros MeasureTheory Filter Topology Herm ComplexConjugate
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] [Ground k] [Uncountable k] {ι κ E Ω : Type} [Finite ι] [Finite κ] [MeasurableSpace Ω]
  [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E] {K : Lin} [Ranked K] [Module k K.M] [Linear k K]
  {W : FlatSheaf k (Fin 2 → E) K} {e : S.N} (P : Pair W e Ω) {B B' : Set Ω} {H : ℕ+} {s : Fin 2 → ℝ} {c r w : ℝ} {t : Params}
  {F P₁ P₂ : (Fin 2 → M k) → Submodule k (ι → k)} {a : Fin 2 → GaussianInt}

def second (a : Fin 2 → GaussianInt) (j : Four) : GaussianInt := if j.2 = 0 then 0 else a j.1

abbrev times (F : (Fin 2 → M k) → Submodule k (ι → k)) (T : (Four → M k) → Submodule k (Fin 2 → k)) (p : Four → M k) := tensor (F fun i => p (i, 0)) (T p)

abbrev secondPencil (a : Fin 2 → GaussianInt) (p : Four → M k) := pencil (M.row (second a) p)

omit [Uncountable k] in
theorem times_bundle {T} (b : Subbundle F) (b' : Subbundle T) : Subbundle (times F T) := (b.comp _).tensor b'

omit [Uncountable k] [Ground k] [Finite ι] in
theorem times_inf (T) : (fun p => times P₁ (fun _ => ⊤) p ⊓ times P₂ T p) = times (fun p => P₁ p ⊓ P₂ p) T := by ext; simp; tauto

structure Roomy (e : S.N) (s : Fin 2 → ℝ) (t : Params) (a : Fin 2 → GaussianInt) (c r : ℝ) : Prop where
  nonneg : 0 ≤ s
  combinationLeRadius (i) : c * s 0 + 4 * (a i).norm * s 1 ≤ r
  room : Room (t.φ • e) r
  le : 2 * r ≤ t.a ∧ t.a + 2 * r ≤ t.A ∧ 2 * r ≤ t.s ∧ t.s + 2 * r ≤ t.b

omit [Uncountable k] in
theorem of_times (b : Subbundle F) {n m : ℕ} (h : Vect.of F = (n : Vect (Fin 2 → M k)) * Vect.L k (-(m • square (Pi.single (1 : Fin 2) 1)))) (a) :
    Vect.of (times F (secondPencil a)) = (n : Vect (Four → M k)) * Vect.L k (-(m • square (Pi.single ((1, 0) : Four) 1) + square (second a))) := by
  rw [Vect.of_tensor (b.comp _) (pencil_bundle _), ← Vect.pull_of (by fun_prop) b, h, map_mul, ← Vect.L_push (·, (0 : Fin 2)), Vect.of_pencil, neg_add, Vect.L_add]
  simp [push_eq, pull_sq, mul_assoc]

namespace Pair

theorem sheaf_eq {T} (b : Subbundle F) (b' : Subbundle T) : P.sheaf B H F T = P.on B H (times F fun p => T fun i => (H : ℕ) • p (i, 1)) := by
  rw [sheaf, on_apply, P.z.div_apply 1 H (b'.comp _), one_mul, ← LPoint.tensor_eq _ (b.comp _) (b'.comp _)]

theorem sheaf_pencil (b : Subbundle F) : (P.sheaf B H F fun p => pencil (M.row a p)) = P.on B H (times F (secondPencil ((H : ℕ) • a))) := by
  rw [P.sheaf_eq b (pencil_bundle a)]; congr 2; ext1 p
  simp [secondPencil, M.row, Fintype.sum_prod_type, second, mul_smul, Nat.cast_smul_eq_nsmul, smul_comm (M := ℕ) (N := GaussianInt)]

theorem rk_times {T} (m : MeasurableSet B) (b : Subbundle F) (b' : Subbundle T) (p) :
    rk (P.on B H (times F T)) = Module.finrank k (F p) * Vect.rank (.of T) * P.Λ.law.real B := by
  rw [LPoint.rk_eq _ (times_bundle b b') 0, finrank_tensor, Vect.rank_of b' 0, b.rank_eq _ p, ← P.Λ.rk_eq m, Nat.cast_mul]; rfl

variable {P} [Complete K]

set_option maxHeartbeats 800000 in
theorem Bounded.test_eq (h : P.Bounded B s) (f : Bundles P₁ P₂ t H w c) (roomy : Roomy e s t a c r) (pos : 0 < t.A) :
    let Y₁ := P.on B H (times P₁ fun _ => ⊤)
    let T := secondPencil (k := k) ((H : ℕ) • a)
    (P.sections.on t.A pos).Ready (P.axis 1) t.a r r Y₁ (P.on B H (times P₂ T)) ∧
      t.A * (P.sections.on t.A pos).test (P.axis 1, t.φ • ⟨e, P.mem⟩) t.a t.s t.b Y₁ (P.on B H (times P₂ T)) =
        P.volume B H t (times P₂ T) - P.volume B H t (times (fun p => P₁ p ⊓ P₂ p) T) - t.s * t.A * rk Y₁ := by
  obtain ⟨z, fit, room, l⟩ := roomy
  replace fit i : c * H ^ 2 * s 0 + 4 * (((H : ℕ) • a) i).norm * s 1 ≤ H ^ 2 * r :=
    le_of_eq_of_le (by simp [-GaussianInt.intCast_real_norm]; ring) (mul_le_mul_of_nonneg_left (fit i) (by positivity))
  generalize (H : ℕ) • a = a at fit ⊢
  dsimp only
  have p := room.nonneg
  obtain ⟨m, small, low₁, low₀, high₁, high₂, high₃⟩ := f.small
  obtain ⟨n, m', small', cls⟩ := f.right
  let b := square (second a)
  let b' := square (second ![a 0, -a 1])
  let R : Herm Four := push (·, 0) 1
  let R' : Herm Four := square (Pi.single (1, 0) 1)
  let d (x : Fin 2 → ℕ) (y : ℕ) (j : Four) : ℤ := if j.2 = 0 then x j.1 else 2 * y * (a j.1).norm
  have fits x y (l : ∀ i, x i ≤ max m m') (l' : y ≤ 2) : Fits s H (d x y) r := fun i => le_trans (by
    have l : (x i : ℝ) ≤ c * H ^ 2 := le_trans (mod_cast l i) (max_le small small')
    have := z 0; have := z 1; have : (0 : ℝ) ≤ (a i).norm := mod_cast GaussianInt.norm_nonneg _
    simp [d, abs_of_nonneg this, -GaussianInt.intCast_real_norm]; gcongr; norm_cast; omega) (fit i)
  have sum (x : Fin 2 → ℕ) (y : ℕ) : diag (d x y) = x 0 • square (Pi.single (0, 0) 1) + x 1 • R' + y • (b + b') := ext' fun j l => by
    fin_cases j <;> fin_cases l <;> simp [d, R', b, b', second, Zsqrtd.norm_eq_mul_conj] <;> ring
  have one : R = square (Pi.single (0, 0) 1) + R' := by simp [R, R', one_eq, push_eq, pull_sq]
  have big := fits (fun _ => max m m') 2 (by simp) le_rfl
  have eff (x x' y y' : ℕ) (N) (l : x ≤ max m m' ∧ x' ≤ max m m' ∧ y ≤ 2 ∧ y' ≤ 2) (e : N = x • square (Pi.single (0, 0) 1) + x' • R' + y • b + y' • b') :
      Effective (diag (d (fun _ => max m m') 2) - N) := by
    have q {x y : ℕ} (l : x ≤ y) (a : Four → GaussianInt) : Effective (y • square a - x • square a) := by
      simpa [sub_nsmul _ l, sub_eq_add_neg] using (Effective.square a).nsmul (y - x)
    convert (((q l.1 (Pi.single (0, 0) 1)).add (q l.2.1 (Pi.single (1, 0) 1))).add (q l.2.2.1 (second a))).add (q l.2.2.2 (second ![a 0, -a 1])) using 1
    rw [e]; linear_combination (norm := module) sum (fun _ => max m m') 2
  have bT : Subbundle (secondPencil (k := k) a) := pencil_bundle _
  have b₁ := times_bundle f.fst (.const ⊤)
  have b₂ := times_bundle f.snd bT
  have b₀ : Subbundle fun p => times P₁ (fun _ => ⊤) p ⊓ times P₂ (secondPencil a) p := by rw [times_inf]; exact times_bundle f.inf bT
  have b₃ := b₁.sup_of_inf b₂ b₀
  have cov {F : _ → Submodule k (ι → k)} (b : Subbundle F) (l : (Vect.of F).Low m) : Covered (fun p : Four → M k => F fun i => p (i, 0)) (m • R) := by
    simpa [R, push_eq] using (Covered.of_low b l).comp (fun (p : Four → M k) i => p (i, 0)) (fun i => Pi.single (i, 0) 1) (by simp [M.row, Pi.single_apply])
  have cls₂ : Vect.of (times P₂ (secondPencil a)) = n * Vect.L k (-(m' • R' + b)) := of_times f.snd cls a
  have cov₁ := ((cov f.fst low₁).tensor (Covered.top (ι := Fin 2))).mono (eff m m 0 0 _ (by simp) (by rw [one]; module))
  have cov₂ := (Covered.of_eq b₂ cls₂).mono (eff 0 m' 1 0 _ (by simp) (by module))
  have cov₀ := ((cov f.inf low₀).tensor (.row (second a))).mono (eff m m 1 0 _ (by simp) (by rw [one]; module))
  have pull {F : _ → Submodule k (ι → k)} {b : Subbundle F} (l : (QuotientVectorBundle.quot b).cls.High m) :
      ∃ (n : ℕ) (w : _), Vect.Exact (QuotientVectorBundle.quot (b.comp fun (p : Four → M k) i => p (i, 0))).cls (n * Vect.L k (m • R)) w := by
    obtain ⟨n, w, x⟩ := l
    have := x.pull (φ := fun (p : Four → M k) i => p (i, 0)) (by fun_prop)
    rw [map_mul, map_natCast, ← Vect.L_push (·, (0 : Fin 2)), map_nsmul] at this; exact ⟨n, _, this⟩
  have cap {F : _ → Submodule k (ι → k)} {b : Subbundle F} (l : (QuotientVectorBundle.quot b).cls.High m) {T} (b' : Subbundle T) {i} (c : W.Capped (P.axis i) r (P.on B H T)) :
      W.Capped (P.axis i) r (P.on B H (times F T)) := by
    obtain ⟨n, w, x⟩ := pull l
    rw [LPoint.tensor_eq _ (b.comp _) b']
    exact (h.capped' big p (eff m m 0 0 _ (by simp) (by rw [one]; module)) _ x i).tens c
  have top i : W.Capped (P.axis i) r (P.on B H fun _ => (⊤ : Submodule k (Fin 2 → k))) :=
    .of_le (P.fin_on ..) (P.neutral B _) (P.on_le _) p (by rw [on_top, W.h0_self (W.fin_of_neutral (P.neutral ..))])
  have cap₂ := cap high₂ bT (h.capped_pencil big p (eff 0 0 1 0 _ (by simp) (by module)) 0)
  have cap₃ i : W.Capped (P.axis i) r (P.on B H fun p => times P₁ (fun _ => ⊤) p ⊔ times P₂ (secondPencil a) p) := by
    obtain ⟨n, w, x⟩ := pull high₁
    let V := (QuotientVectorBundle.quot (f.fst.comp fun (p : Four → M k) i => p (i, 0))).mul (.quot bT)
    have e p : times P₁ (fun _ => ⊤) p ⊔ times P₂ (secondPencil a) p = V.bot p ⊓ times (fun p => P₁ p ⊔ P₂ p) (fun _ => ⊤) p := by
      have (X : Submodule k (ι → k)) (Y : Submodule k (Fin 2 → k)) : tensor ⊤ Y ⊓ tensor X ⊤ = tensor X Y := by ext; simp; tauto
      simp only [V, times]
      rw [sup_inf_assoc_of_le _ (by rw [QuotientVectorBundle.sup_tensor]; exact le_sup_left), this, QuotientVectorBundle.sup_tensor, ← sup_assoc, ← QuotientVectorBundle.tensor_sup, top_sup_eq]
    simp only [e] at b₃ ⊢
    rw [LPoint.inf_eq _ V.bot_bundle (times_bundle f.sup (.const ⊤)) b₃]
    refine .inf (h.capped' (N := m • R + b) (n := n) (w := w * Vect.L k b) big p (eff m m 1 0 _ (by simp) (by rw [one]; module)) V.bot_bundle ?_ i)
      (cap high₃ (.const ⊤) (top i))
    convert x.mul (Vect.L k b) using 1
    · rw [← cls_quot_pencil, Vect.cls_mul]; exact QuotientVectorBundle.cls_eq_of_rename (.refl _) fun p => ⟨by ext; simp, SetLike.ext fun _ => QuotientVectorBundle.mem_rename⟩
    · rw [Vect.L_add, mul_assoc]
  have safe {F : _ → Submodule k (ι × Fin 2 → k)} (b : Subbundle F) cov cap := h.safe (a := t.a) (A := t.A) (m := r) big p b cov cap (by linarith) (by linarith)
  have s₁ := safe b₁ cov₁ (cap high₁ (.const ⊤) (top 0))
  have s₃ := safe b₃ (cov₁.sup cov₂) (cap₃ 0)
  have sup := (P.on B H).sup_eq b₁ b₂ b₃
  have inf := (P.on B H).inf_eq b₁ b₂ b₀
  have add : Additive k fun F => W.ht (P.axis 0) (P.on B H F) := fun _ _ _ _ g _ _ _ a b c x y => by
    simpa only [← LPoint.ker_eq _ g b a y] using (P.exact B H (P.axis 0)).ht_eq g b c x
  have neutral : W.Neutral (P.axis 1) (P.on B H (times P₁ fun _ => ⊤)) := by
    have : ((P.z.div H).map fun p => p (0, 0)).In (W.Neutral (P.axis 1)) := ⟨by simp, fun _ => by rw [LPoint.map_lines]; exact P.z.axis H 0 0 (by simp)⟩
    replace := this.mem fun q => times P₁ (fun _ => ⊤) fun _ => q
    rw [LPoint.map_apply _ _ (b₁.comp fun q _ => q)] at this
    exact Class.inf _ (by convert this using 2; ext1 p; exact congrArg (tensor · ⊤) (f.left _ _ rfl)) (P.neutral ..)
  have vol {F : _ → Submodule k (ι × Fin 2 → k)} (b : Subbundle F) (cov : Covered F (diag (d (fun _ => max m m') 2))) (s : W.Safe (P.axis 0) t.A t.a r (P.on B H F)) :
      -(t.A * (P.sections.on t.A pos).sheaf.ht (P.axis 1, 0) ((P.sections.on t.A pos).Ψ t.a (P.on B H F))) +
        2 * (W.form (P.on B H F)).bil (Probe.mul (P.axis 0) (t.φ • e)) (P.axis 1) - rk (P.on B H F) * ‖t.φ • e‖ ^ 2 -
        t.s * (t.a * rk (P.on B H F) - W.ht (P.axis 0) (P.on B H F)) = P.volume B H t F := by
    replace s := s.mono (a' := t.a) (m' := 0) (by linarith) (by linarith)
    rw [volume, ← h.defect_eq (big.mono (by linarith)) b cov pos s, defect, sec_eq _ s, W.ht_add (P.fin_on ..) (P.fin_on ..),
      show Probe.mul (P.axis 0) (t.φ • e) = t.φ • P.axis 0 by ext i; fin_cases i <;> simp [P.mul_u]]
    simp [norm_smul, mul_pow]; ring
  have ready : (P.sections.on t.A pos).Ready (P.axis 1) t.a r r (P.on B H (times P₁ fun _ => ⊤)) (P.on B H (times P₂ (secondPencil a))) :=
    ⟨p, p, inf ▸ h.h1_eq (big.mono (by linarith)) b₀ (by rwa [times_inf]) 0, s₁, safe b₂ cov₂ cap₂, sup ▸ s₃, sup ▸ inf ▸ add.modular b₁ b₂ b₀, neutral,
      P.fin_on .., sup ▸ cap₃ 1, fun a' mem => h.h1_sec (b := second ![a 0, -a 1]) big (fits ![0, m'] 1 (by simp) one_le_two) p b₂ cls₂ (by simp [sum, b', add_assoc])
        (eff 0 0 0 1 _ (by simp) (by module)) (eff 0 m' 1 2 _ (by simp) (by simp [sum]; module)) cap₂ pos (by linarith [mem.1]) (by linarith [mem.2])⟩
  refine ⟨ready, (ready.test_eq (φ := t.φ • ⟨e, P.mem⟩) room (by linarith) (by linarith)).trans ?_⟩
  rw [← times_inf, ← Additive.modular (h.additive H t) b₁ b₂ b₀, ← vol b₃ (cov₁.sup cov₂) s₃, ← vol b₁ cov₁ s₁, sup]; rfl

theorem IsTest.eq {β} (test : P.IsTest B t a c β) (h : P.Bounded B s) (roomy : Roomy e s t a c r) {x : Ω → ℝ × ℝ × ℂ} (i : Integrable x P.Λ.law)
    (eq : cross (P.poly B 1) (-square a) = ∫ ω in B, x ω ∂P.Λ.law) : IntegrableOn (fun ω => t.value (‖e‖ ^ 2) (a 0) (a 1) (P.η 0 ω) (P.η 1 ω) (x ω)) B P.Λ.law ∧
      β = ∫ ω in B, t.value (‖e‖ ^ 2) (a 0) (a 1) (P.η 0 ω) (P.η 1 ω) (x ω) ∂P.Λ.law := by
  obtain ⟨ι, _, P₁, P₂, H, w, pos, f, p, rfl⟩ := test
  let F := t.f₀ (‖e‖ ^ 2) (a 0) (a 1)
  have split η η' c : t.value (‖e‖ ^ 2) (a 0) (a 1) η η' c = F 0 + (F 1 - F 0) * η' + t.linear η c - η ^ 2 / 4 := by
    simp only [Params.value, F, Params.f₀, Params.X₀, Params.linear]; ring
  obtain ⟨i₂, lin⟩ := t.integral_linear ((P.integrable_η 0).restrict (s := B)) i.restrict
  have i₁ := ((P.integrable_η 1).restrict (s := B)).const_mul (F 1 - F 0)
  have i₃ : IntegrableOn (fun ω => P.η 0 ω ^ 2 / 4) B P.Λ.law := h.integrable fun m => (m 0 0).re ^ 2 / 4
  have i₀ := (integrable_const (F 0)).fun_add i₁
  simp only [split]
  refine ⟨(i₀.add i₂).sub i₃, ?_⟩
  obtain ⟨χ, adds, vb, sub⟩ := Vect.exists_adds (P.volume B H t) fun g => h.additive H t g
  let N' := (H : ℕ) ^ 2 • -square a
  have cls {F : _ → Submodule k (ι → k)} (b : Subbundle F) : P.volume B H t (times F (secondPencil ((H : ℕ) • a))) =
      χ (Vect.pull (fun (p : Four → M k) i => p (i, 0)) (by fun_prop) (.of F) * Vect.L k (push (·, 1) N')) := by
    rw [← sub (times_bundle b (pencil_bundle _)), Vect.of_tensor (b.comp _) (pencil_bundle _), Vect.of_pencil, Vect.pull_of _ b]
    congr 3; refine .trans (b := block 0 N') (ext' fun ⟨_, j⟩ ⟨_, l⟩ => ?_) (by simp [block])
    fin_cases j <;> fin_cases l <;> simp [block_apply, second, N']
    ring
  have ch := f.ch (fun w => χ (Vect.pull (fun (p : Four → M k) i => p (i, 0)) (by fun_prop) w * Vect.L k (push (·, 1) N')))
    (-(t.a * t.s + ‖e‖ ^ 2 * t.φ ^ 2) * P.Λ.law.real B - pairing (-t.s, t.a, -2 * t.φ) (square a) * ∫ ω in B, P.η 1 ω ∂P.Λ.law)
    (((∫ ω in B, x ω ∂P.Λ.law).1 - t.s * ∫ ω in B, P.η 0 ω ∂P.Λ.law) / H ^ 2) (((∫ ω in B, x ω ∂P.Λ.law).2.1 + t.a * ∫ ω in B, P.η 0 ω ∂P.Λ.law) / H ^ 2)
    (((H : ℝ) ^ 2)⁻¹ • ((∫ ω in B, x ω ∂P.Λ.law).2.2 - (2 * t.φ * ∫ ω in B, P.η 0 ω ∂P.Λ.law : ℝ))) ((∫ ω in B, P.η 0 ω ^ 2 ∂P.Λ.law) / H ^ 4)
    (fun _ _ _ x => adds ((x.pull _).mul _)) fun N => by
      rw [← Vect.L_push (·, (0 : Fin 2)), ← Vect.L_add, ← block, ← Vect.cls_out (Vect.L k _), vb, h.volume_eq t (Vect.cls_out _), eq, smul_mul_assoc, Complex.smul_re]
      simp [pairing]; ring
  rw [P.sheaf_eq f.fst (.const ⊤), P.sheaf_pencil f.snd, mul_assoc, (h.test_eq f roomy pos).2, cls f.snd, cls f.inf, ch, P.rk_times h.event f.fst (.const ⊤) 0,
    integral_sub (i₀.fun_add i₂) i₃, integral_add i₀ i₂, integral_add (integrable_const _) i₁, lin, integral_const_mul, integral_div, setIntegral_const,
    smul_mul_assoc, Complex.smul_re, mul_left_comm _ _ t.v, Complex.re_ofReal_mul, (eq_inv_mul_iff_mul_eq₀ p.ne').2 (f.rank 0)]
  simp [F, Params.f₀, Params.X₀, Params.linear, pairing, Complex.normSq_apply, map_ofNat]; field_simp; ring

end Pair
end GaussianFoundations.Points.Construction.Poincare
