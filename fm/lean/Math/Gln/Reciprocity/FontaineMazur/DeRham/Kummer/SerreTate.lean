import Mathlib

namespace FontaineMazurTheory.DeRham.Kummer

theorem exists_eigen_relation {G C ι : Type} [Field C] (W : Submodule C (ι → C)) (σ : G → C →+* C)
    (χ : G → ι → C) (stable : ∀ g, ∀ c ∈ W, (fun k => χ g k * σ g (c k)) ∈ W) (s : Finset ι) :
    ∀ c ∈ W, c ≠ 0 → (∀ k ∉ s, c k = 0) → ∃ c' ∈ W, (∀ k ∉ s, c' k = 0) ∧
      ∃ k₀, c' k₀ = 1 ∧ ∀ g k, χ g k * σ g (c' k) = χ g k₀ * c' k := by
  classical
  induction s using Finset.strongInduction with | H s ih => ?_
  intro c hc ne supp
  obtain ⟨k₀, h₀⟩ : ∃ k, c k ≠ 0 := Function.ne_iff.1 ne
  have mem : k₀ ∈ s := by by_contra h; exact h₀ (supp _ h)
  obtain ⟨c, hc, supp, one⟩ : ∃ c' ∈ W, (∀ k ∉ s, c' k = 0) ∧ c' k₀ = 1 :=
    ⟨(c k₀)⁻¹ • c, W.smul_mem _ hc, fun k hk => by simp [supp k hk], by simp [h₀]⟩
  by_cases! h : ∀ g k, χ g k * σ g (c k) = χ g k₀ * c k
  · exact ⟨c, hc, supp, k₀, one, h⟩
  obtain ⟨g, k, hk⟩ := h
  obtain ⟨c', h1, h2, h3⟩ := ih _ (Finset.erase_ssubset mem) _
    (W.sub_mem (stable g c hc) (W.smul_mem (χ g k₀) hc)) (fun e => hk (sub_eq_zero.1 (congrFun e k)))
    fun k hk => by
      by_cases e : k = k₀
      · simp [e, one]
      · simp [supp k (by simpa [e] using hk)]
  exact ⟨c', h1, fun k hk => h2 k (by simp [hk]), h3⟩

variable {G D C M : Type} [Group G] [CommRing D] [IsDomain D] [Field C] [MulSemiringAction G C] [CommRing M]
  [Algebra D M]

structure TwoPeriodReadings (θ : D →+* C) (t : D) (χ : G →* D) (ψ : D →+* M) (π : G → M →ₐ[D] D) : Prop where
  ne_zero : t ≠ 0
  ker : ∀ x, θ x = 0 ↔ t ∣ x
  residue : ∀ g x, θ (π g (ψ x)) = g • θ x
  map_t : ∀ g, π g (ψ t) = χ g * t
  fixed : ∀ g g' : G, g • θ (χ g') = θ (χ g')
  tate : ∀ (c : C) (i j : ℕ), c ≠ 0 → (∀ g, θ (χ g⁻¹) ^ i * g • c = θ (χ g⁻¹) ^ j * c) → i = j
  lift : ∀ c : C, (∀ g : G, g • c = c) → ∃ e, θ e = c ∧ ψ e = algebraMap D M e

def productStep (t : D) (ψ : D →+* M) (m : ℕ) : Submodule D M :=
  .span D {v | ∃ i j a, i + j = m ∧ v = t ^ j • ψ (t ^ i * a)}

variable {θ : D →+* C} {t : D} {χ : G →* D} {ψ : D →+* M} {π : G → M →ₐ[D] D}

theorem TwoPeriodReadings.step (h : TwoPeriodReadings θ t χ ψ π) {m : ℕ} {v : M} (hv : v ∈ productStep t ψ m)
    (dvd : ∀ g, t ^ (m + 1) ∣ π g v) : v ∈ productStep t ψ (m + 1) := by
  obtain ⟨n, b, u, rfl⟩ := Submodule.mem_span_set'.1 hv
  choose i j a hij hu using fun k => (u k).2
  simp only [hu] at dvd ⊢
  let W : Submodule C (Fin n → C) :=
    ⨅ g : G, LinearMap.ker (Fintype.linearCombination C fun k => θ (χ g) ^ i k * g • θ (a k))
  have hW (c) : c ∈ W ↔ ∀ g : G, ∑ k, c k * (θ (χ g) ^ i k * g • θ (a k)) = 0 := by
    simp [W, Fintype.linearCombination_apply]
  have hb : (fun k => θ (b k)) ∈ W := (hW _).2 fun g => by
    have e : π g (∑ k, b k • t ^ j k • ψ (t ^ i k * a k)) =
        t ^ m * ∑ k, b k * (χ g ^ i k * π g (ψ (a k))) := by
      simp only [map_sum, map_smul, map_mul, map_pow, h.map_t, Finset.mul_sum, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ => by rw [← congrArg (t ^ ·) (hij k)]; ring
    have := dvd g
    rw [e, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ h.ne_zero), ← h.ker] at this
    simpa [h.residue] using this
  suffices ∀ (s : Finset (Fin n)) (b : Fin n → D), (∀ k ∉ s, θ (b k) = 0) → (fun k => θ (b k)) ∈ W →
    ∑ k, b k • t ^ j k • ψ (t ^ i k * a k) ∈ productStep t ψ (m + 1) from this .univ b (by simp) hb
  intro s
  induction s using Finset.strongInduction with | H s ih => ?_
  intro b supp hb
  by_cases zero : (fun k => θ (b k)) = 0
  · refine sum_mem fun k _ => ?_
    obtain ⟨b', e⟩ := (h.ker _).1 (congrFun zero k)
    rw [e, mul_comm, mul_smul, smul_smul t, ← pow_succ']
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, _, by have := hij k; omega, rfl⟩)
  obtain ⟨c, hc, hs, k₀, one, eig⟩ := exists_eigen_relation W (MulSemiringAction.toRingHom G C)
    (fun g k => θ (χ g⁻¹) ^ i k) (fun γ c hc => (hW _).2 fun g => by
      have := congrArg (γ • ·) ((hW c).1 hc (γ⁻¹ * g))
      simp only [Finset.smul_sum, smul_mul', smul_pow', h.fixed, smul_smul, mul_inv_cancel_left,
        smul_zero] at this
      rw [← this]
      exact Finset.sum_congr rfl fun k _ => by simp [mul_pow]; ring) s _ hb zero supp
  have lift (k) : ∃ e, θ e = c k ∧ ψ e = algebraMap D M e ∧ (e = 0 ∨ i k = i k₀) := by
    by_cases h0 : c k = 0
    · exact ⟨0, by simp [h0]⟩
    have e := h.tate _ _ _ h0 fun g => eig g k
    obtain ⟨x, h1, h2⟩ := h.lift (c k) fun g =>
      mul_left_cancel₀ (pow_ne_zero (i k₀) (((Group.isUnit g⁻¹).map χ).map θ).ne_zero) (by simpa [e] using eig g k)
    exact ⟨x, h1, h2, .inr e⟩
  choose e θe ψe same using lift
  have rel : ∑ k, e k • t ^ j k • ψ (t ^ i k * a k) ∈ productStep t ψ (m + 1) := by
    obtain ⟨a', ha⟩ := (h.ker (∑ k, e k * a k)).1 (by simpa [θe] using (hW c).1 hc 1)
    refine Submodule.subset_span ⟨i k₀ + 1, j k₀, a', by have := hij k₀; omega, ?_⟩
    rw [pow_succ, mul_assoc, ← ha, Finset.mul_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases same k with e0 | ei
    · simp [e0]
    · rw [ei, show j k = j k₀ by have := hij k; have := hij k₀; omega]
      simp only [map_mul, ψe, Algebra.smul_def]; ring
  have mem : k₀ ∈ s := by by_contra h; simp [hs _ h] at one
  have := ih _ (Finset.erase_ssubset mem) (fun k => b k - b k₀ * e k) (fun k hk => by
    by_cases e : k = k₀
    · simp [e, θe, one]
    · have : k ∉ s := by simpa [e] using hk
      simp [supp k this, θe, hs k this]) (by
    convert W.sub_mem hb (W.smul_mem (θ (b k₀)) hc) using 1
    ext k; simp [θe])
  simpa only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, sub_add_cancel] using
    add_mem this (Submodule.smul_mem _ (b k₀) rel)

theorem TwoPeriodReadings.mem_productStep (h : TwoPeriodReadings θ t χ ψ π) {m : ℕ} {v : M}
    (hv : v ∈ Algebra.adjoin D (Set.range ψ)) (dvd : ∀ g, t ^ m ∣ π g v) : v ∈ productStep t ψ m := by
  induction m with
  | zero =>
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span,
      show Set.range ψ = ψ.range.toSubmonoid from rfl, Submonoid.closure_eq] at hv
    refine Submodule.span_mono ?_ hv
    rintro _ ⟨a, rfl⟩
    exact ⟨0, 0, a, by simp⟩
  | succ m ih => exact h.step (ih fun g => (pow_dvd_pow t m.le_succ).trans (dvd g)) dvd

end FontaineMazurTheory.DeRham.Kummer
