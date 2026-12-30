import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open ShtukaTheory.Abelian Matrix Complex Filter Topology MvPolynomial
open AppellHumbert₂ (E Period lat Theta Principal)

namespace LevelCoverIrreducible

section Same
variable {ι : Type} {P Q R : ι → ℂ}

theorem same_symm (h : Same P Q) : Same Q P := by
  obtain ⟨h0, c, rfl⟩ := h
  have hc : c ≠ 0 := by rintro rfl; simp at h0
  refine ⟨?_, c⁻¹, by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]⟩
  rintro rfl; simp at h0

theorem same_trans (h : Same P Q) (h' : Same Q R) : Same P R := by
  obtain ⟨h0, c, rfl⟩ := h
  obtain ⟨-, c', rfl⟩ := h'
  exact ⟨h0, c * c', by rw [smul_smul]⟩
end Same

section Analytic
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem dense {U W : Set V} {h : V → ℂ} (hU : IsPreconnected U) (hh : AnalyticOnNhd ℂ h U) {a : V} (ha : a ∈ U)
    (h0 : h a ≠ 0) (hW : IsOpen W) (hWU : W ⊆ U) {b : V} (hb : b ∈ W) : ∃ c ∈ W, h c ≠ 0 := by
  by_contra hn
  refine h0 (hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU (hWU hb) ?_ ha)
  filter_upwards [hW.mem_nhds hb] with c hc
  by_contra hc'
  exact hn ⟨c, hc, hc'⟩

theorem isOpen_ne {U : Set V} {h : V → ℂ} (hU : IsOpen U) (hh : AnalyticOnNhd ℂ h U) : IsOpen (U ∩ {v | h v ≠ 0}) :=
  hh.continuousOn.isOpen_inter_preimage hU (t := {0}ᶜ) isOpen_compl_singleton

theorem meet (hC : StConn) {U : Set V} (hU : IsOpen U) (hU' : IsPreconnected U) {h₁ h₂ φ₁ φ₂ : V → ℂ}
    (a₁ : AnalyticOnNhd ℂ h₁ U) (a₂ : AnalyticOnNhd ℂ h₂ U) (b₁ : AnalyticOnNhd ℂ φ₁ (U ∩ {v | h₁ v ≠ 0}))
    (b₂ : AnalyticOnNhd ℂ φ₂ (U ∩ {v | h₂ v ≠ 0})) (c₁ : ∃ v ∈ U, h₁ v ≠ 0 ∧ φ₁ v ≠ 0) (c₂ : ∃ v ∈ U, h₂ v ≠ 0 ∧ φ₂ v ≠ 0) :
    ∃ v ∈ U, (h₁ v ≠ 0 ∧ φ₁ v ≠ 0) ∧ h₂ v ≠ 0 ∧ φ₂ v ≠ 0 := by
  obtain ⟨v₁, m₁, n₁, p₁⟩ := c₁
  obtain ⟨v₂, m₂, n₂, p₂⟩ := c₂
  have o₁ := isOpen_ne (isOpen_ne hU a₁) b₁
  obtain ⟨u, hu, hu'⟩ := dense hU' a₂ m₂ n₂ o₁ (fun _ h => h.1.1) (b := v₁) ⟨⟨m₁, n₁⟩, p₁⟩
  obtain ⟨w, hw, hw'⟩ := dense (hC V U h₂ hU hU' a₂) b₂ (a := v₂) ⟨m₂, n₂⟩ p₂ (o₁.inter (isOpen_ne hU a₂))
    (fun _ h => h.2) (b := u) ⟨hu, hu.1.1, hu'⟩
  exact ⟨w, hw.2.1, ⟨hw.1.1.2, hw.1.2⟩, hw.2.2, hw'⟩

theorem analyticAt_spec {m n : ℕ} {x : V → Fin m → ℂ} {P : V → Fin (n + 1) → ℂ} {a : V}
    (hx : ∀ i, AnalyticAt ℂ (x · i) a) (hP : ∀ i, AnalyticAt ℂ (P · i) a)
    (G : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin m) ℚ)) : AnalyticAt ℂ (fun v => eval (P v) (spec (x v) G)) a := by
  induction G using MvPolynomial.induction_on with
  | C c => simp only [spec, map_C, eval_C]; exact AnalyticAt.aeval_mvPolynomial hx c
  | add p q hp hq => simp only [spec, map_add]; exact hp.add hq
  | mul_X p i hp => simp only [spec, map_mul, map_X, eval_X]; exact hp.mul (hP i)

def lev {m n : ℕ} {ι κ : Type} (e : κ → Fin (n + 1) → ℕ)
    (G : κ → Fin (n + 1) → MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin m) ℚ)) (i : ι → Fin (n + 1)) (x : Fin m → ℂ)
    (P : ι → Fin (n + 1) → ℂ) : Fin m ⊕ ι × κ → ℂ :=
  Sum.elim x fun q => eval (P q.1) (spec x (G q.2 (i q.1))) / P q.1 (i q.1) ^ e q.2 (i q.1)

theorem analyticAt_lev {m n : ℕ} {ι κ : Type} (e : κ → Fin (n + 1) → ℕ)
    (G : κ → Fin (n + 1) → MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin m) ℚ)) (i : ι → Fin (n + 1))
    {x : V → Fin m → ℂ} {P : V → ι → Fin (n + 1) → ℂ} {a : V} (hx : ∀ i, AnalyticAt ℂ (x · i) a)
    (hP : ∀ q i, AnalyticAt ℂ (P · q i) a) (h0 : ∀ q, P a q (i q) ≠ 0) (F : MvPolynomial (Fin m ⊕ ι × κ) ℂ) :
    AnalyticAt ℂ (fun v => aeval (lev e G i (x v) (P v)) F) a := by
  refine AnalyticAt.aeval_mvPolynomial (f := fun v => lev e G i (x v) (P v)) ?_ F
  rintro (k | q)
  · exact hx k
  · exact (analyticAt_spec (P := fun v => P v q.1) hx (hP q.1) _).div ((hP q.1 _).pow _) (pow_ne_zero _ (h0 _))
end Analytic

theorem eval_smul {σ : Type} {G : MvPolynomial σ ℂ} {e : ℕ} (hG : G.IsHomogeneous e) (c : ℂ) (P : σ → ℂ) :
    eval (c • P) G = c ^ e * eval P G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have : ∑ i ∈ s.support, s i = e := by
    have := hG (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring

variable {g n d : ℕ}

theorem analyticAt_Pt (hS : StSeries) (hd : 0 < d) (a : HomologyBasisIndex g → ℝ) (i : Fin (n + 1)) {m : Par g n d} (hm : m ∈ dom g n d) :
    AnalyticAt ℂ (fun μ : Par g n d => Pt μ a i) m := by
  have h1 : ∀ k l, AnalyticAt ℂ (fun μ : Par g n d => μ.1.1 k l) m := fun k l =>
    analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (((sym g).subtypeL.analyticAt m.1).comp analyticAt_fst) k) l
  have h2 : AnalyticAt ℂ (fun μ : Par g n d => μ.2.1) m := analyticAt_fst.comp analyticAt_snd
  have h3 : AnalyticAt ℂ (fun μ : Par g n d => μ.2.2) m := analyticAt_snd.comp analyticAt_snd
  have h4 : AnalyticAt ℂ (fun μ : Par g n d => pos μ.1 a) m := analyticAt_pi_iff.mpr fun k =>
    (Finset.analyticAt_fun_sum _ fun l _ => (h1 k l).mul analyticAt_const).add analyticAt_const
  have h5 : AnalyticAt ℂ (fun μ : Par g n d => (μ.1, pos μ.1 a + μ.2.1)) m := analyticAt_fst.prod (h4.add h2)
  refine Finset.analyticAt_fun_sum _ fun c _ => (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp h3 i) c).mul ?_
  exact AnalyticAt.comp (g := fun p : sym g × (Fin g → ℂ) => classicalThetaSeries d c p.1 p.2)
    (f := fun μ : Par g n d => (μ.1, pos μ.1 a + μ.2.1)) (((hS g).2.2 d c hd).1 _ hm) h5

theorem chg_zero (Ω : Period g) (T : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ) : chg Ω T 0 = 0 := by simp [chg]

theorem tors_eq (F : Frame g n d) (N : ℕ) (T : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ) (a : HomologyBasisIndex g → ℤ) :
    F.tors N (T *ᵥ a) = F.θ (chg F.Ω T fun i => a i / N) := by
  have : (fun i => (((T *ᵥ a) i : ℤ) : ℝ) / N) = intMat ℝ T *ᵥ fun i => (a i : ℝ) / N := by
    funext i
    simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_div, mul_div_assoc, map_apply]
  simp only [Frame.tors, chg, this]

theorem equal (hS : StSeries) (hd : 0 < d) {F F' : Frame g n d} {m : Par g n d} {T T'} (h : F.Realises m T)
    (h' : F'.Realises m T') : F.Equal F' := by
  have key : ∀ {F F' : Frame g n d} {T T'}, F.Realises m T → F'.Realises m T' → ∀ w, ∃ w', Same (F.θ w) (F'.θ w') := by
    intro F F' T T' h h' w
    obtain ⟨L, hL⟩ := h.2.2.1.2
    obtain ⟨a, ha⟩ := (((hS g).2.2 d (fun _ => ⟨0, hd⟩) hd).2 _ h.1.1).1.2 (L.symm w)
    have : chg F.Ω T a = w := by rw [hL, ha]; simp
    exact ⟨_, this ▸ same_trans (same_symm (h.2.2.2 a)) (h'.2.2.2 a)⟩
  refine ⟨key h h', key h' h, ?_⟩
  have := same_trans (same_symm (h.2.2.2 0)) (h'.2.2.2 0)
  rwa [chg_zero, chg_zero] at this

theorem realises_of_equal (hH : StHom) (hd : 0 < d) {F F' : Frame g n d} {m : Par g n d} {T} (h : F.Realises m T)
    (he : F.Equal F') : ∃ T', F'.Realises m T' := by
  refine hH g n d F' m hd h.1 (fun a => ?_) ?_
  · obtain ⟨w, hw⟩ := he.1 (chg F.Ω T a)
    exact ⟨w, same_trans (h.2.2.2 a) hw⟩
  · have := h.2.2.2 0
    rw [chg_zero] at this
    exact same_trans this he.2.2

theorem exists_realises (hA : AppellHumbertInputs) (hR : StRealise) (hd : 0 < d) (F : Frame g n d) : ∃ m T, F.Realises m T := by
  obtain ⟨ψ, hdet, hψ⟩ := F.principal
  have hs : ψᵀ = -ψ := by
    ext i j
    have h1 := hψ (Pi.single i 1) (Pi.single j 1)
    have h2 := hψ (Pi.single j 1) (Pi.single i 1)
    rw [← inner_conj_symm, conj_im, h1] at h2
    simp at h2
    have : ((ψ j i : ℤ) : ℝ) = ((-ψ i j : ℤ) : ℝ) := by push_cast; linarith
    simpa using Int.cast_injective this
  obtain ⟨Q, hQ, hJ⟩ := hA.2.2.2.2.1 g ψ hs (hdet ▸ isUnit_one)
  have hJ' : (intMat ℝ Q)ᵀ * intMat ℝ ψ * intMat ℝ Q = J (Fin g) ℝ := by
    rw [← map_J (Fin g) (Int.castRingHom ℝ), ← hJ, Matrix.map_mul, Matrix.map_mul]
    rfl
  obtain ⟨m, -, hm, -⟩ := hR g n d F Q hd ((isUnit_iff_isUnit_det Q).mpr hQ) fun a b => by
    rw [chg, chg, hψ, ← hJ', ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
  exact ⟨m, Q, hm⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Family ℓ g} (M : Model X d) (j : ℕ) {ι : Type} (v : ι → HomologyBasisIndex g → ℤ)

def pt (z : Pts X) (T : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ) : Fin X.m ⊕ ι × Fin (M.tor j).κ → ℂ :=
  Sum.elim z.1 fun q => (M.tor j).w z (T *ᵥ v q.1) q.2

def tp (N : ℕ) (μ : Par g n d) (q : ι) : Fin (n + 1) → ℂ := Pt μ fun i => v q i / N

theorem formula : ∃ e G, ∀ (i : ι → Fin (X.n + 1)) (z : Pts X) (μ : Par g X.n d) (T), (M.fr z).Realises μ T →
    (∀ q, tp v (ℓ ^ j) μ q (i q) ≠ 0) → pt M j v z T = lev e G i z.1 (tp v (ℓ ^ j) μ) := by
  choose e G hG h using (M.tor j).ofPoint
  refine ⟨e, G, fun i z μ T hr h0 => ?_⟩
  funext s
  rcases s with k | ⟨q, k⟩
  · rfl
  · obtain ⟨-, c, hc⟩ := hr.2.2.2 fun i => v q i / (ℓ ^ j : ℕ)
    rw [← tors_eq] at hc
    have hc' : tp v (ℓ ^ j) μ q = c • (M.fr z).tors (ℓ ^ j) (T *ᵥ v q) := hc
    simp only [pt, lev, Sum.elim_inr]
    rw [eq_div_iff (pow_ne_zero _ (h0 q)), hc', eval_smul ((hG k (i q)).map _), ← h k (i q) z]
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
    ring

theorem exists_index {z : Pts X} {μ : Par g X.n d} {T} (h : (M.fr z).Realises μ T) :
    ∃ i : ι → Fin (X.n + 1), ∀ q, tp v (ℓ ^ j) μ q (i q) ≠ 0 := by
  have : ∀ q, ∃ i, tp v (ℓ ^ j) μ q i ≠ 0 := fun q => Function.ne_iff.mp (h.2.2.2 _).1
  choose i hi using this
  exact ⟨i, hi⟩

theorem deform [Finite ι] (hS : StSeries) (hD : StDeform) {z : Pts X} {m : Par g X.n d} {T} (hr : (M.fr z).Realises m T)
    {F : MvPolynomial (Fin X.m ⊕ ι × Fin (M.tor j).κ) ℂ} (hF : aeval (pt M j v z T) F ≠ 0) :
    ∃ h φ : Par g X.n d → ℂ, AnalyticOnNhd ℂ h (dom g X.n d) ∧ AnalyticOnNhd ℂ φ (dom g X.n d ∩ {μ | h μ ≠ 0}) ∧
      (∃ μ ∈ dom g X.n d, h μ ≠ 0 ∧ φ μ ≠ 0) ∧ ∀ μ ∈ dom g X.n d, h μ ≠ 0 → φ μ ≠ 0 →
        ∃ z' T', (M.fr z').Realises μ T' ∧ aeval (pt M j v z' T') F ≠ 0 := by
  have := Fintype.ofFinite ι
  have hd : 0 < d := by have := M.two; omega
  obtain ⟨e, G, hG⟩ := formula M j v
  obtain ⟨i, hi⟩ := exists_index M j v hr
  obtain ⟨h, x, ah, hm, xm, ax, hx⟩ := hD ℓ g d X M z m T hr
  have split : ∀ μ, h μ * ∏ q, tp v (ℓ ^ j) μ q (i q) ≠ 0 ↔ h μ ≠ 0 ∧ ∀ q, tp v (ℓ ^ j) μ q (i q) ≠ 0 := fun μ => by
    rw [mul_ne_zero_iff, Finset.prod_ne_zero_iff]; simp
  refine ⟨fun μ => h μ * ∏ q, tp v (ℓ ^ j) μ q (i q), fun μ => aeval (lev e G i (x μ) (tp v (ℓ ^ j) μ)) F,
    fun μ hμ => (ah μ hμ).mul (Finset.analyticAt_fun_prod _ fun q _ => analyticAt_Pt hS hd _ _ hμ), fun μ hμ => ?_,
    ⟨m, hr.1.1, (split m).mpr ⟨hm, hi⟩, ?_⟩, fun μ hμ h0 hφ => ?_⟩
  · have h0 := (split μ).mp hμ.2
    exact analyticAt_lev e G i (x := x) (P := fun μ => tp v (ℓ ^ j) μ) (analyticAt_pi_iff.mp (ax μ ⟨hμ.1, h0.1⟩))
      (fun q k => analyticAt_Pt hS hd _ k hμ.1) h0.2 F
  · rwa [hG i z m T hr hi, ← xm] at hF
  · have h0 := (split μ).mp h0
    obtain ⟨z', T', hz, hr'⟩ := hx μ hμ h0.1
    exact ⟨z', T', hr', by rwa [hG i z' μ T' hr' h0.2, ← hz]⟩

theorem fibre (hS : StSeries) (hH : StHom) (hC : StConn) {z₁ z₂ : Pts X} {μ : Par g X.n d} {T₁ T₂}
    (r₁ : (M.fr z₁).Realises μ T₁) (r₂ : (M.fr z₂).Realises μ T₂) {F₁ F₂ : MvPolynomial (Fin X.m ⊕ ι × Fin (M.tor j).κ) ℂ}
    (h₁ : aeval (pt M j v z₁ T₁) F₁ ≠ 0) (h₂ : aeval (pt M j v z₂ T₂) F₂ ≠ 0) :
    ∃ z T, (M.fr z).Realises μ T ∧ aeval (pt M j v z T) F₁ ≠ 0 ∧ aeval (pt M j v z T) F₂ ≠ 0 := by
  have hd : 0 < d := by have := M.two; omega
  obtain ⟨e, G, hG⟩ := formula M j v
  obtain ⟨i, hi⟩ := exists_index M j v r₁
  let B := M.fib
  let ξ : Fin (B.k + 1) → ℂ := z₂.1 ∘ B.e ∘ .inl
  let s : ℂ × (Fin B.r → ℂ) → ℂ := fun p => ∑ l, p.2 l * aeval (p.1 • ξ) (B.f l)
  let x : ℂ × (Fin B.r → ℂ) → Fin X.m → ℂ := fun p => Sum.elim (p.1 • ξ) (fun l => p.2 l / s p) ∘ B.e.symm
  have a0 : ∀ p k, AnalyticAt ℂ (fun p : ℂ × (Fin B.r → ℂ) => (p.1 • ξ) k) p := fun p k =>
    analyticAt_fst.mul (analyticAt_const (v := ξ k))
  have a1 : ∀ p l, AnalyticAt ℂ (fun p : ℂ × (Fin B.r → ℂ) => p.2 l) p := fun p l => analyticAt_pi_iff.mp analyticAt_snd l
  have a2 : ∀ p, AnalyticAt ℂ s p := fun p => Finset.analyticAt_fun_sum _ fun l _ =>
    (a1 p l).mul (AnalyticAt.aeval_mvPolynomial (f := fun p : ℂ × (Fin B.r → ℂ) => p.1 • ξ) (a0 p) _)
  have ah : AnalyticOnNhd ℂ (fun p => p.1 * s p) Set.univ := fun p _ => analyticAt_fst.mul (a2 p)
  have aφ : ∀ F : MvPolynomial (Fin X.m ⊕ ι × Fin (M.tor j).κ) ℂ, AnalyticOnNhd ℂ
      (fun p => aeval (lev e G i (x p) (tp v (ℓ ^ j) μ)) F) (Set.univ ∩ {p | p.1 * s p ≠ 0}) := fun F p hp => by
    refine analyticAt_lev e G i (P := fun _ => tp v (ℓ ^ j) μ) (fun k => ?_) (fun _ _ => analyticAt_const) hi F
    simp only [x, Function.comp_apply]
    rcases B.e.symm k with k | l
    · exact a0 p k
    · exact (a1 p l).div (a2 p) (right_ne_zero_of_mul hp.2)
  have hit : ∀ {z T F}, (M.fr z).Realises μ T → aeval (pt M j v z T) F ≠ 0 →
      ∃ p ∈ Set.univ, p.1 * s p ≠ 0 ∧ aeval (R := ℂ) (lev e G i (x p) (tp v (ℓ ^ j) μ)) F ≠ 0 := by
    intro z T F r h
    obtain ⟨h0, c, hc⟩ := B.unique z z₂ (equal hS hd r r₂)
    have hc0 : c ≠ 0 := by rintro rfl; exact h0 (by rw [hc, zero_smul])
    have hs : s (c, fun l => z.1 (B.e (.inr l))) = 1 := by
      have := B.rel z
      rwa [hc] at this
    have hx : x (c, fun l => z.1 (B.e (.inr l))) = z.1 := by
      funext k
      obtain ⟨k, rfl⟩ := B.e.surjective k
      simp only [x, Function.comp_apply, Equiv.symm_apply_apply, hs, div_one]
      rcases k with k | l
      · exact (congrFun hc k).symm
      · rfl
    exact ⟨(c, fun l => z.1 (B.e (.inr l))), trivial, by rw [hs, mul_one]; exact hc0, by rwa [hx, ← hG i z μ T r hi]⟩
  obtain ⟨p, -, ⟨hp, p₁⟩, -, p₂⟩ := meet hC isOpen_univ isPreconnected_univ ah ah (aφ F₁) (aφ F₂) (hit r₁ h₁) (hit r₂ h₂)
  obtain ⟨z, hz, he⟩ := B.move z₂ p.1 (fun l => p.2 l / s p) (left_ne_zero_of_mul hp) (by
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    exact div_self (right_ne_zero_of_mul hp))
  obtain ⟨T, r⟩ := realises_of_equal hH hd r₂ he
  have hx : x p = z.1 := by
    funext k
    have := congrFun hz (B.e.symm k)
    rw [Function.comp_apply, Equiv.apply_symm_apply] at this
    exact this.symm
  rw [hx, ← hG i z μ T r hi] at p₁ p₂
  exact ⟨z, T, r, p₁, p₂⟩

end LevelCoverIrreducible

open LevelCoverIrreducible in
theorem prime : AppellHumbertInputs → StSeries → StRealise → StHom → StConn → StDeform → StPrime := by
  intro hA hS hR hH hC hD ℓ _ g d X M hne j ι _ v
  have hd : 0 < d := by have := M.two; omega
  have mem : ∀ {F}, F ∈ vanishingIdeal ℂ (M.level j v) ↔
      ∀ z μ T, (M.fr z).Realises μ T → aeval (R := ℂ) (pt M j v z T) F = 0 :=
    ⟨fun h z μ T r => h _ ⟨z, μ, T, r, rfl⟩, fun h _ ⟨z, μ, T, r, hp⟩ => hp ▸ h z μ T r⟩
  constructor
  · obtain ⟨z⟩ := hne
    obtain ⟨m, T, r⟩ := exists_realises hA hR hd (M.fr z)
    rw [Ideal.ne_top_iff_one, mem]
    intro h
    simpa using h z m T r
  · intro F₁ F₂ h
    by_contra hn
    rw [not_or, mem, mem] at hn
    push Not at hn
    obtain ⟨⟨z₁, m₁, T₁, r₁, n₁⟩, z₂, m₂, T₂, r₂, n₂⟩ := hn
    obtain ⟨h₁, φ₁, a₁, b₁, c₁, d₁⟩ := deform M j v hS hD r₁ n₁
    obtain ⟨h₂, φ₂, a₂, b₂, c₂, d₂⟩ := deform M j v hS hD r₂ n₂
    have hdom : dom g X.n d = siegel g ×ˢ Set.univ := by ext; simp [dom]
    obtain ⟨μ, hμ, e₁, e₂⟩ := meet hC (hdom ▸ (hS g).1.prod isOpen_univ)
      (hdom ▸ (hS g).2.1.isPreconnected.prod isPreconnected_univ) a₁ a₂ b₁ b₂ c₁ c₂
    obtain ⟨y₁, S₁, s₁, k₁⟩ := d₁ μ hμ e₁.1 e₁.2
    obtain ⟨y₂, S₂, s₂, k₂⟩ := d₂ μ hμ e₂.1 e₂.2
    obtain ⟨z, T, r, p₁, p₂⟩ := fibre M j v hS hH hC s₁ s₂ k₁ k₂
    exact mul_ne_zero p₁ p₂ (by rw [← map_mul]; exact mem.mp h z μ T r)

end AbelianMotives.ClassicalResults₂.SiegelFamily
