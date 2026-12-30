import Gln.GaussianModel.RationalPoints.Construction.Restriction.Layer
import Gln.GaussianModel.RationalPoints.ProfileCalculus.ExactLeadingTerms

noncomputable section
namespace GaussianFoundations.Points.Construction.Cut
open Filter Topology MeasureTheory Rules Lin.Sub
open Finset (range)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {ι : Type} [Finite ι] {F : Axis c} {φ ψ b g₀ g₁ : Z → ℝ} {w : ℝ} {X : L.Sub ι}

variable (F w φ) in
def Leads (H : L.Sub ι) (A : Z → L.Sub ι) : Prop := ∀ z, ∀ ε > 0, ∃ δ > 0, ∀ χ β, Smooth χ → φ ≤ χ → Smooth β → Thin δ z β → mass χ + mass β < w →
  exc (H ⊓ (F.K χ ⊓ F.T w).pow ι) ((F.K (χ + β)).pow ι ⊔ A z) ≤ ε * mass β

variable (F w φ) in
structure Family (X : L.Sub ι) (n : ℝ → ℝ) : Prop where
  convex : ConvexOn ℝ .univ n
  rk_eq {χ} : Smooth χ → φ ≤ χ → mass χ < w → F.width * rk (X ⊓ (F.K χ).pow ι) = n (w - mass χ)

variable [c.Spectral]

variable (F w φ ψ) in
structure Room : Prop where
  twist : c.spectrum.Divisor φ
  cut : c.spectrum.Divisor ψ
  lt : mass φ + mass ψ < w
  le : w ≤ F.width

def weighted (H : ℕ → L.Sub ι) (t : ℕ → ℝ) (m : ℕ) (X : L.Sub ι) : ℝ := -ht X + t m * rk X + ∑ j ∈ range m, (t j - t (j + 1)) * rk (X ⊓ H j)

def pieces (A : ℕ → L.Sub ι) (t : ℕ → ℝ) (m : ℕ) (u : ℝ) : ℝ := h0 ⊥ (A 0) (u + t 0) + ∑ j ∈ range m, h0 (A j) (A (j + 1)) (u + t (j + 1))

theorem step_le {A : ℕ → L.Sub ι} {S : Set Site} {t : ℕ → ℝ} {m : ℕ} (a : ∀ j ≤ m, Bdl (A j) ∧ On Sᶜ (A j)) (mono : ∀ j < m, A j ≤ A (j + 1))
    (anti : ∀ j < m, t (j + 1) ≤ t j) (σ b : ℝ) {ε : ℝ} (p : 0 < ε) : ∃ C, ∀ {Q' Q X H η}, IsSubbundlePair Q' Q → On S Q → On S Q' → Bdl X → X ≤ Q.pow ι → X ≤ H m →
      h0 Q' Q (-σ) ≤ η → (∀ j ≤ m, exc (H j ⊓ Q.pow ι) (Q'.pow ι ⊔ A j ⊓ Q.pow ι) ≤ η) →
      weighted H t m X - weighted H t m (X ⊓ Q'.pow ι) + b * (rk X - rk (X ⊓ Q'.pow ι)) ≤ (rk Q - rk Q') * (pieces A t m (σ + b) + ε) + C * η := by
  obtain ⟨P, out⟩ := layer_outside (a m le_rfl).1 p
  refine ⟨Nat.card ι + |b + t m + σ - P| + ∑ j ∈ range m, (t j - t (j + 1)), fun {Q' Q X H η} q o o' x l sub thin near => ?_⟩
  have y : IsSubbundlePair (Q'.pow ι) (X ⊔ Q'.pow ι) := ⟨Bdl.pow q.1, Bdl.sup x (Bdl.pow q.1), le_sup_right⟩
  have h₁ := layer_le q o o' y (fun j => σ + b + t j) (-σ) m a mono
  have h₂ := out q o o' (a m le_rfl).2 y.2 (sup_le l (pow_mono q.3)) (-σ)
  have r (j) (k : j ≤ m) : rk (X ⊓ H j) - rk (X ⊓ Q'.pow ι ⊓ H j) ≤ rk ((X ⊔ Q'.pow ι) ⊓ (Q'.pow ι ⊔ A j ⊓ Q.pow ι)) - rk (Q'.pow ι) + η := by
    have e := (excess_sup_le₂ (X ⊓ H j) (Q'.pow ι) _).trans (add_le_add ((excess_mono₃ (le_inf inf_le_right (inf_le_of_left_le l)) le_rfl).trans (near j k))
      (excess_eq_zero₂.2 le_sup_left).le)
    have := rk_mono (inf_le_inf_right (Q'.pow ι ⊔ A j ⊓ Q.pow ι) (sup_le_sup_right (inf_le_left : X ⊓ H j ≤ X) (Q'.pow ι)))
    rw [excess_eq_rank_sub_rank_inf₂] at e; rw [inf_right_comm]; linarith [rk_sup_add_inf (X ⊓ H j) (Q'.pow ι)]
  have h₃ := Finset.sum_le_sum fun j (k : j ∈ range m) => mul_le_mul_of_nonneg_left (r j (Finset.mem_range.1 k).le) (sub_nonneg.2 (anti j (Finset.mem_range.1 k)))
  have last := r m le_rfl
  rw [inf_eq_left.2 sub, inf_eq_left.2 (inf_le_of_left_le sub)] at last
  have e := rk_sup_add_inf X (Q'.pow ι)
  have h₄ := mul_le_mul (le_abs_self (b + t m + σ - P)) (by linarith : rk (X ⊔ Q'.pow ι) - rk ((X ⊔ Q'.pow ι) ⊓ (Q'.pow ι ⊔ A m ⊓ Q.pow ι)) ≤ η)
    (sub_nonneg.2 (rk_mono inf_le_left)) (abs_nonneg _)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_sub _ (rk (X ⊓ H _)), Finset.sum_sub_distrib (fun j => _ * _)] at h₃
  simp only [add_sub_add_left_eq_sub] at h₁ h₂
  rw [weighted, weighted, pieces, eq_sub_of_add_eq' e]
  linarith [ht_sup_add_inf x y.1, mul_le_mul_of_nonneg_left thin (Nat.card ι).cast_nonneg]

theorem step_le' (prices : SmoothingHypothesisPrice L) {A : ℕ → L.Sub ι} {S : Set Site} {t : ℕ → ℝ} {m : ℕ} (a : ∀ j ≤ m, (m ≠ 0 → Bdl (A j)) ∧ On Sᶜ (A j)) (mono : ∀ j < m, A j ≤ A (j + 1))
    (anti : ∀ j < m, t (j + 1) ≤ t j) (σ b : ℝ) {ε : ℝ} (p : 0 < ε) : ∃ C, ∀ {Q' Q X H η}, IsSubbundlePair Q' Q → On S Q → On S Q' → Bdl X → X ≤ Q.pow ι → X ≤ H m →
      h0 Q' Q (-σ) ≤ η → (∀ j ≤ m, exc (H j ⊓ Q.pow ι) (Q'.pow ι ⊔ A j ⊓ Q.pow ι) ≤ η) →
      weighted H t m X - weighted H t m (X ⊓ Q'.pow ι) + b * (rk X - rk (X ⊓ Q'.pow ι)) ≤ (rk Q - rk Q') * (pieces A t m (σ + b) + ε) + C * η := by
  obtain n | rfl := ne_or_eq m 0; exact step_le (fun j l => (a j l).imp_left (· n)) mono anti σ b p
  obtain ⟨P, l⟩ := exists_hp_le (A 0) (σ + b + t 0) p
  refine ⟨Nat.card ι + |P|, fun {Q' Q X H η} q o o' x k sub thin near => ?_⟩
  have y : IsSubbundlePair (Q'.pow ι) (X ⊔ Q'.pow ι) := ⟨Bdl.pow q.1, Bdl.sup x (Bdl.pow q.1), le_sup_right⟩
  have := sub_nonneg.2 (rk_mono q.3)
  have h := (le_h0 y y.2 y.3 le_rfl _).trans
    (prices.pow q (On.indep_compl o' (a 0 le_rfl).2) (On.indep_compl o (a 0 le_rfl).2) y.3 (sup_le k (pow_mono q.3)) P (-σ) (σ + b + t 0))
  grw [thin, l, excess_sup_le₂, excess_eq_zero₂.2 le_sup_left, (excess_mono₃ (le_inf sub k) (sup_le_sup_left inf_le_left _)).trans (near 0 le_rfl)] at h
  simp only [weighted, pieces, Finset.sum_range_zero, eq_sub_of_add_eq' (rk_sup_add_inf X (Q'.pow ι))]
  linarith [ht_sup_add_inf x y.1]

omit [c.Spectral] in
theorem Leads.eventually {H : L.Sub ι} {A} (h : Leads F φ w H A) {z} (o : On F.sitesᶜ (A z)) {ε} (p : 0 < ε) : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ χ β, Smooth χ → φ ≤ χ →
    Smooth β → Thin δ z β → mass χ + mass β < w →
      exc (H ⊓ (F.K χ ⊓ F.T w).pow ι) ((F.K (χ + β) ⊓ F.T w).pow ι ⊔ A z ⊓ (F.K χ ⊓ F.T w).pow ι) ≤ ε * mass β := by
  obtain ⟨δ, q, h⟩ := h z ε p
  filter_upwards [Ioc_mem_nhdsGT q] with δ' m χ β s l s' t r
  refine le_trans ?_ (h χ β s l s' ⟨t.1, fun x => (t.2 x).trans m.2, fun x => (t.3 x).trans m.2⟩ r)
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; gcongr _ - rk ?_
  rw [← sup_inf_assoc_of_le _ (pow_mono (inf_le_inf_right _ (F.K_anti s.profile (s.add s').profile (le_add_of_nonneg_right s'.nonneg)))), sup_comm (pow ι (_ ⊓ _)),
    ← (On.indep_compl (F.on_K le_rfl) o).symm.sup_pow_inf (On.indep_compl (F.on_T le_rfl) o).symm, Lin.Sub.pow_inf]
  order

variable [c.spectrum.Growth]

theorem Room.chain (r : Room F φ ψ w) {H : ℕ → L.Sub ι} {A : ℕ → Z → L.Sub ι} {t : ℕ → ℝ} {m : ℕ}
    (leads : ∀ j ≤ m, Leads F φ w (H j) (A j)) (a : ∀ z, ∀ j ≤ m, (m ≠ 0 → Bdl (A j z)) ∧ On F.sitesᶜ (A j z)) (mono : ∀ z, ∀ j < m, A j z ≤ A (j + 1) z)
    (anti : ∀ j < m, t (j + 1) ≤ t j) (x : Bdl X) (sub : X ≤ H m) (amb : X ≤ (F.K φ ⊓ F.T w).pow ι)
    (family : b = 0 ∨ ∃ n, Family F φ w X n) (ib : Integrable fun z => ψ z * b z) (zero : ∫ z, ψ z * b z = 0)
    (i₀ : Integrable fun z => ψ z * g₀ z) (i₁ : Integrable fun z => ψ z * g₁ z)
    (l₀ : ∀ z, pieces (A · z) t m (slope c w φ z + b z) ≤ g₀ z) (l₁ : ∀ z, pieces (A · z) t m (slope c w (φ + ψ) z + b z) ≤ g₁ z) :
    F.width * (weighted H t m X - weighted H t m (X ⊓ (F.K (φ + ψ)).pow ι)) ≤ ((∫ z, ψ z * g₀ z) + ∫ z, ψ z * g₁ z) / 2 := by
  have W := F.width_pos
  have ⟨f, g⟩ := And.intro r.twist.smooth r.cut.smooth
  let Q (χ) := F.K χ ⊓ F.T w
  have e (χ) : X ⊓ (F.K χ).pow ι = X ⊓ (Q χ).pow ι := by have := amb.trans (pow_mono inf_le_right); rw [Lin.Sub.pow_inf]; order
  have q {χ β} (s : Smooth χ) (s' : Smooth β) : IsSubbundlePair (Q (χ + β)) (Q χ) :=
    ⟨F.bundle_kernel_inf_truncation (s.add s') w, F.bundle_kernel_inf_truncation s w, inf_le_inf_right _ (F.K_anti s.profile (s.add s').profile (le_add_of_nonneg_right s'.nonneg))⟩
  have e' {χ β} (s : Smooth χ) (s' : Smooth β) : X ⊓ (Q χ).pow ι ⊓ (Q (χ + β)).pow ι = X ⊓ (Q (χ + β)).pow ι := by
    rw [inf_assoc, inf_of_le_right (pow_mono (κ := ι) (q s s').3 :)]
  obtain ⟨n, conv, hn⟩ : ∃ n : ℝ → ℝ, ConvexOn ℝ .univ n ∧ ∀ z χ, Smooth χ → φ ≤ χ → mass χ < w → b z * n (mass χ) = b z * (F.width * rk (X ⊓ (Q χ).pow ι)) := by
    obtain rfl | ⟨n, h⟩ := family
    · exact ⟨0, convexOn_const _ convex_univ, by simp⟩
    · exact ⟨fun u => n (w - u), h.convex.comp_affineMap (AffineMap.const ℝ ℝ w - AffineMap.id ℝ ℝ), fun z χ s l k => by rw [← e, h.rk_eq s l k]⟩
  obtain ⟨C, tail⟩ := tail_layer (ι := ι) F f g r.lt r.le
  have := sum_layers (D := fun χ => F.width * weighted H t m (X ⊓ (Q χ).pow ι)) (C := C + (|t m| + ∑ j ∈ range m, (t j - t (j + 1))) * Nat.card ι)
    c.spectrum (Zeros.Spectrum.Growth.lie c.spectrum) f.test g conv ib zero i₀ i₁ (fun s ⟨s₀, s₁⟩ z ε p => ?_) fun s k β h l => ?_
  · rwa [inf_eq_left.2 amb, ← e, ← mul_sub] at this
  · have d := r.twist.add (r.cut.smul s₀)
    have room : mass (φ + s • ψ) < w := by rw [f.test.mass_add (g.test.smul s), mass_smul]; nlinarith [r.lt, g.profile.mass_nonneg]
    have bound : pieces (A · z) t m (slope c w (φ + s • ψ) z + b z) ≤ (1 - s) * g₀ z + s * g₁ z := by
      have := sub_nonneg.2 s₁
      have key {Y Y' : L.Sub ι} (h : Bdl Y) (l : Y ≤ Y') (u) : h0 Y Y' (slope c w (φ + s • ψ) z + b z + u) ≤
          (1 - s) * h0 Y Y' (slope c w φ z + b z + u) + s * h0 Y Y' (slope c w (φ + ψ) z + b z + u) :=
        ((convexOn_h0 h l).2 trivial trivial this s₀ (by ring)).trans_eq' (congrArg _ (by simp only [slope_add_smul f.test g.test, smul_eq_mul]; ring))
      grw [← l₀, ← l₁, pieces, key (Class.bot _) bot_le, Finset.sum_le_sum fun j k => key ((a z j (Finset.mem_range.1 k).le).1 (Finset.mem_range.1 k).ne_bot) (mono z j (Finset.mem_range.1 k)) _]
      simp only [pieces, Finset.sum_add_distrib, ← Finset.mul_sum]; linarith
    generalize φ + s • ψ = φ' at *
    obtain ⟨C, step⟩ := step_le' c.prices (a z) (mono z) anti (slope c w φ' z) (b z) (half_pos p)
    obtain ⟨η, pη, small⟩ := exists_pos_mul_lt (half_pos p) C
    obtain ⟨δ, near, pδ, le⟩ := (((Set.finite_le_nat m).eventually_all.2 fun j k => (leads j k).eventually (a z j k).2 (div_pos pη W)).and (Ioc_mem_nhdsGT pη)).exists
    obtain ⟨U, nU, thin⟩ := thin_layer F d room r.le z pδ
    refine ⟨U, nU, fun β ρ h k sup T above y lt => ?_⟩
    filter_upwards [thin β ρ h k sup T, above, self_mem_nhdsWithin, (((continuous_mul_const (mass ρ + mass β)).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds).eventually_lt_const (sub_pos.2 room)] with u ⟨th, slopes⟩ above (o : 0 < u) fits
    have hχ : Smooth (φ' + u • ρ) := ⟨d.test.add (T.smul u), f.nonneg.trans above⟩
    have hβ := h.smul o.le
    replace fits : mass (φ' + u • ρ) + mass (u • β) < w := by rw [d.test.mass_add (T.smul u), mass_smul, mass_smul]; linarith
    grw [← lt.le, ← mul_assoc, ← mass_smul (t := u)]
    generalize φ' + u • ρ = χ, u • β = γ at *
    have μ := hβ.profile.mass_nonneg
    have rank : F.width * (rk (Q χ) - rk (Q (χ + γ))) = mass γ := by
      rw [mul_sub, F.rk_K_T hχ.profile r.le, F.rk_K_T (hχ.add hβ).profile r.le, hχ.test.mass_add hβ.test, max_eq_left, max_eq_left] <;> linarith
    have := mul_le_mul_of_nonneg_left (step (H := H) (η := η / F.width * mass γ) (q hχ hβ) (by unfold Q; in_class) (by unfold Q; in_class) (Bdl.inf x (Bdl.pow (q hχ hβ).2))
      inf_le_right (inf_le_of_left_le sub) (by rw [div_mul_eq_mul_div, le_div_iff₀' W]; grw [← le]; exact slopes hχ.nonneg) fun j k => near j k χ γ hχ above hβ th fits) W.le
    rw [e' hχ hβ, mul_add _ (_ * _), ← mul_assoc, rank, show F.width * (C * (η / F.width * mass γ)) = C * η * mass γ by field_simp] at this
    grw [bound, small.le] at this
    rw [hn z χ hχ above (by linarith), hn z _ (hχ.add hβ) (le_add_of_le_of_nonneg above hβ.nonneg) (by rwa [hχ.test.mass_add hβ.test])]
    linarith
  · have hχ := f.add (g.smul k.1)
    replace tail := tail s k β h l
    generalize φ + s • ψ = χ at *
    have y := Bdl.inf x (Bdl.pow (κ := ι) (q hχ h).2)
    have k' := Bdl.pow (κ := ι) (q hχ h).1
    have top : X ⊓ (Q χ).pow ι ⊔ (Q (χ + β)).pow ι ≤ (Q χ).pow ι := sup_le inf_le_right (pow_mono (q hχ h).3)
    have ⟨μ, ν, E⟩ := And.intro h.profile.mass_nonneg (And.intro h.profile.comass_nonneg (c.spectrum.energy_nonneg β))
    have rank {Y} (l : Y ≤ (Q χ).pow ι) : F.width * (rk Y - rk (Y ⊓ (Q (χ + β)).pow ι)) ≤ Nat.card ι * (mass β + comass β + c.spectrum.energy β) := by
      grw [← excess_eq_rank_sub_rank_inf₂, l, excess_of_ge₂ (pow_mono (q hχ h).3), rk_pow, rk_pow, ← mul_sub, mul_left_comm]; gcongr
      rw [mul_sub, F.rk_K_T hχ.profile r.le, F.rk_K_T (hχ.add h).profile r.le, hχ.test.mass_add h.test]; grind
    have h₁ := tail _ ⟨k', Bdl.sup y k', le_sup_right⟩ top
    have h₂ := mul_le_mul_of_nonneg_left (ht_sup_add_inf y k') W.le
    have h₃ := mul_le_mul (le_abs_self (t m)) (rank (inf_le_right (a := X))) (mul_nonneg W.le (sub_nonneg.2 (rk_mono inf_le_left))) (abs_nonneg _)
    have h₄ := Finset.sum_le_sum fun j (k : j ∈ range m) => mul_le_mul_of_nonneg_left (rank (inf_le_of_left_le (b := H j) (inf_le_right (a := X))))
      (sub_nonneg.2 (anti j (Finset.mem_range.1 k)))
    simp only [inf_right_comm _ (H _), ← Finset.sum_mul, mul_left_comm _ F.width, ← Finset.mul_sum] at h₄
    simp only [mul_sub (t _ - _), Finset.sum_sub_distrib (fun j => _ * _), e' hχ h] at h₂ h₃ h₄
    simp only [weighted, Q] at h₂ h₃ h₄ ⊢; linarith

end GaussianFoundations.Points.Construction.Cut
