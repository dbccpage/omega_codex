import Gln.GaussianModel.QuaternionForms.TheoremOfTheSquare.Defs
import Gln.GaussianModel.QuaternionForms.TheoremOfTheSquare.Disc.Cosets

namespace QuaternionForms.Square
open Finset
open scoped ENNReal

theorem square_real (n : ℕ) (s₀ : ℝ) : ∃ n₀ : ℕ, ∀ {F D G G' : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
    {S : Scaling F D} (Δ : Disc S) [Group G] [Fintype G] [Group G'] [Fintype G'] {P : G → Profile D} {P' : G' → Profile D} {A : Finset G} {σ τ : G}
    {ℓ : G → ℝ} {r s s' l : ℝ}, System P 1 → System P' #A → Fintype.card G ≤ n → n₀ ≤ Fintype.card G' → n₀ ≤ r →
    (∀ σ ≠ 1, Δ.G (P σ) (.id F) (.id F) = .ofReal (ℓ σ)) → (∀ σ ≠ 1, Δ.G (P' σ) (.id F) (.id F) = .ofReal r) →
    Δ.G (P' 1) (.id F) (.id F) = ∞ → ∑ σ, P' σ = (Fintype.card G' : ℝ) • ∑ σ ∈ A, P σ → Abelian A τ → σ ∈ A → (∀ σ, 0 ≤ ℓ σ) → (∀ ρ ∈ A, ℓ ρ ≤ ℓ 1) →
    ∑ ρ ∈ A, ℓ ρ ≤ #A * s → #A * s' ≤ ∑ ρ ∈ A, min (ℓ σ) (ℓ ρ) → #A * l ≤ ∑ ρ ∈ A, ℓ (τ⁻¹ * ρ) → s ≤ s₀ → 2 * n + 5 ≤ s' → s + 2 * n + 9 ≤ s' + l →
    τ * σ * τ⁻¹ = σ := by
  refine (square_system n ⌈n * (|s₀| + 2)⌉₊).imp ?_
  intro n₀ main F D G G' _ _ _ _ _ _ S Δ _ _ _ _ P P' A σ τ ℓ r s s' l h h' card card' big hd hr pole mean ab hσ pos top h₁ h₂ h₃ hs hs' hl
  have shift {ρ} (m : ρ ∈ A) (f : G → ℕ) : ∑ σ ∈ A, f (ρ⁻¹ * σ) = ∑ σ ∈ A, f σ := sum_equiv (.mulLeft ρ⁻¹)
    (fun σ => ⟨fun o => by simpa using ab.mem o ab.one (ab.mem ab.one m ab.one), fun o => by simpa using ab.mem o ab.one m⟩) (by simp)
  have pA : (0 : ℝ) < #A := mod_cast card_pos.2 ⟨σ, hσ⟩
  have hA := A.card_le_univ.trans card
  have hS : (∑ ρ ∈ A, (⌊ℓ ρ⌋₊ + 2) : ℕ) ≤ #A * (s + 2) := by
    push_cast; rw [sum_add_distrib, mul_add]; exact add_le_add ((sum_le_sum fun ρ _ => Nat.floor_le (pos ρ)).trans h₁) (by simp)
  have : s' ≤ ℓ σ := le_of_mul_le_mul_left (by simpa using h₂.trans (sum_le_card_nsmul _ _ _ fun _ _ => min_le_left ..)) pA
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le' (Nat.le_floor (n := 2 * n + 5) (mod_cast hs'.trans this))
  refine main Δ (d := (⌊ℓ ·⌋₊)) h h' card card' big (fun σ o => ?_) hr pole mean ab
    ⟨hA, fun p q => ?_, fun m => (shift m (⌊ℓ ·⌋₊ + 2)).le⟩ ?_ hσ hi.ge ?_
  · rw [hd σ o, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast]
    exact ⟨ENNReal.ofReal_le_ofReal (Nat.floor_le (pos σ)), ENNReal.ofReal_le_ofReal (by push_cast; linarith [Nat.lt_floor_add_one (ℓ σ)])⟩
  · exact Nat.floor_mono (by simpa using top _ (ab.mem p ab.one (ab.mem ab.one q ab.one)))
  · rw [← Nat.cast_le (α := ℝ)]; grw [hS, hs, le_abs_self s₀, hA]; exact Nat.le_ceil _
  have k₂ : ∑ ρ ∈ A, min (ℓ σ) (ℓ ρ) ≤ ∑ ρ ∈ A, (min (i : ℝ) ⌊ℓ ρ⌋₊ + (2 * n + 6)) := sum_le_sum fun ρ _ => by
    rify at hi; rw [← min_add_add_right]; gcongr <;> linarith [Nat.lt_floor_add_one (ℓ σ), Nat.lt_floor_add_one (ℓ ρ), n.cast_nonneg (α := ℝ)]
  have k₃ := sum_le_sum (s := A) fun ρ _ => (Nat.lt_floor_add_one (ℓ (τ⁻¹ * ρ))).le
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at k₂ k₃
  rw [shift hσ fun ρ => min i ⌊ℓ ρ⌋₊, ← Nat.cast_le (α := ℝ)]; grw [hS]; push_cast
  linarith only [h₂, h₃, k₂, k₃, mul_le_mul_of_nonneg_left hl pA.le]

end Square

open Subgroup Local

open Square Finset in
set_option maxHeartbeats 600000 in
theorem theorem_of_the_square (n : ℕ) (s₀ : ℝ) : ∃ n₀ : ℕ, ∀ {F D : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D]
    [Scaled D] [Scaled.Discrete D] {S : Scaling F D} {Δ : Disc S} {H A J : Subgroup D} {r s : ℝ} {τ : D}, Δ.Plain → SquareData Δ.ram n n₀ s₀ H A J →
    Below (up Δ.ram A) H s → τ ∈ J → τ ∈ Δ.ram r ⊔ A → Centralises τ (up Δ.ram A (max (s - psi Δ.ram A r) 0 + 10 * n)) H := by
  refine (square_real n (n * |s₀| + 1)).imp ?_
  intro n₀ main F D _ _ _ _ _ _ _ S Δ H A J r s τ p data below hτ contact a ha
  obtain ⟨W, b, nW, card, big, one⟩ := data.witness
  have f := p.isFiltration
  have h : Layer H J := ⟨data.isOpen, data.le_left.trans data.le_right, Δ.ram_zero ▸ data.le_inertia⟩
  have k : Layer A J := ⟨isOpen_mono data.le_left h.isOpen, data.le_right, h.inert⟩
  have hA : Layer H A := ⟨h.isOpen, data.le_left, k.le.trans k.inert⟩
  have hW : Layer W A := ⟨one.isOpen, one.le.trans up_le, hA.inert⟩
  have := (normal_subgroupOf_iff_le_normalizer h.le).2 data.normal_left
  have := (normal_subgroupOf_iff_le_normalizer hW.le).2 nW
  have := @Fintype.ofFinite _ h.finite; have := @Fintype.ofFinite _ hW.finite
  by_cases nτ : τ ∈ A; · exact data.abelian τ nτ a (up_le ha)
  lift τ to J using hτ; lift a to J using k.le (up_le ha)
  have comm {a b : J} : (a : Quo H J) * b * (a : Quo H J)⁻¹ = b ↔ (a * b * a⁻¹ * b⁻¹ : D) ∈ H := mul_inv_eq_one.symm.trans (QuotientGroup.eq_one_iff _)
  refine comm.1 ?_
  by_cases na : (a : Quo H J) = 1; · simp [na]
  have nH : ↑a ∉ H := fun m => na ((QuotientGroup.eq_one_iff _).2 m)
  have cn : Fintype.card (Quo H J) ≤ n := Fintype.card_eq_nat_card.trans_le data.index
  have two : (2 : ℝ) ≤ n := mod_cast (Fintype.one_lt_card_iff.2 ⟨_, _, na⟩).trans_le cn
  obtain ⟨t, ts, tn, below⟩ : ∃ t ≤ s, t ≤ n * |s₀| ∧ Below (Local.up Δ.ram A) H t := by
    obtain l | l := le_total s (n * |s₀|); · exact ⟨s, le_rfl, l, below⟩
    refine ⟨_, l, le_rfl, fun u lt => ?_⟩
    have o := isOpen_mono k.le k.isOpen; have g := f.up o data.le_inertia
    obtain ⟨u, rfl⟩ := g.psi_surjective k.isOpen u
    rw [← f.up_up o data.le_inertia k.isOpen k.le, g.up_psi k.isOpen]
    refine inf_le_right.trans (data.below u ((le_abs_self _).trans_lt ((g.psi_strictMono k.isOpen).lt_iff_lt.1 (lt_of_le_of_lt ?_ lt))))
    have le : A.relIndex J ≤ n := (relIndex_le_of_le_left hA.le Nat.card_pos.ne').trans data.index
    grw [← le]; simpa [f.up_zero o data.le_inertia, mul_comm] using g.psi_sub_le k.isOpen (abs_nonneg s₀)
  have le := below.le fun l => nH (l ha)
  have := le_max_left (s - psi Δ.ram A r) 0; have := le_max_right (s - psi Δ.ram A r) 0
  obtain ⟨r₁, e₁⟩ := f.psi_surjective k.isOpen (t + 1)
  obtain ⟨r₂, e₂⟩ := f.psi_surjective k.isOpen (max (s - psi Δ.ram A r) 0 + 10 * n)
  rw [← e₂, f.up_psi k.isOpen] at ha
  obtain ⟨B, hB⟩ : ∃ B : Finset (Quo H J), ∀ a : J, (a : Quo H J) ∈ B ↔ ↑a ∈ A := by
    refine ⟨(Set.toFinite (QuotientGroup.mk '' {a : J | ↑a ∈ A})).toFinset, fun a => (Set.Finite.mem_toFinset _).trans ⟨fun ⟨b, m, e⟩ => ?_, fun m => ⟨a, m, rfl⟩⟩⟩
    rw [QuotientGroup.eq, mem_subgroupOf] at e; simpa using A.mul_mem m (hA.le e)
  have pB : 0 < #B := card_pos.2 ⟨_, (hB 1).2 A.one_mem⟩
  obtain ⟨ℓ, pos, ℓ₁, hℓ⟩ : ∃ ℓ : Quo H J → ℝ, (∀ σ, 0 ≤ ℓ σ) ∧ ENNReal.ofReal (ℓ 1) = .ofReal (psi Δ.ram H r₁) ∧
      ∀ σ ≠ 1, Δ.G (sheet 1 σ) (.id F) (.id F) = .ofReal (ℓ σ) := by
    classical
    refine ⟨fun σ => (if σ = 1 then .ofReal (psi Δ.ram H r₁) else Δ.G (sheet 1 σ) (.id F) (.id F)).toReal, by simp, by simp, fun σ o => ?_⟩
    induction σ using QuotientGroup.induction_on with | _ x
    obtain ⟨u, e⟩ := f.psi_surjective (isOpen_mono k.le k.isOpen) (s₀ + 1)
    simp only [o, ite_false, h.G_sheet p, Nat.cast_one, one_mul]
    exact (ENNReal.ofReal_toReal (h.lower_lt p data.below (r := u) (by linarith) x.2 fun m => o ((QuotientGroup.eq_one_iff _).2 m)).ne_top).symm
  have ℓB (ρ) (m : ρ ∈ B) : .ofReal (ℓ ρ) = min (.ofReal (psi Δ.ram H r₁)) (Δ.G (sheet 1 ρ) (.id F) (.id F)) := by
    obtain rfl | o := eq_or_ne ρ 1; · simp [h.G_one one_pos, ℓ₁]
    induction ρ using QuotientGroup.induction_on with | _ x
    simpa [← hℓ _ o, h.G_sheet p] using (hA.lower_lt p below (r := r₁) (by linarith) ((hB _).1 m) fun m => o ((QuotientGroup.eq_one_iff _).2 m)).le
  have sum (r) : ∑ ρ ∈ B, min (.ofReal (psi Δ.ram H r)) (Δ.G (sheet 1 ρ) (.id F) (.id F)) = .ofReal (#B * psi Δ.ram A r) := by
    simpa [(k.mem_iff (r := r) p J.one_mem).1 (one_mem _)] using h.sum_min p k hB 1 r
  refine main Δ (r := #B * b) (s := t + 1) (s' := psi Δ.ram A r₂) (l := psi Δ.ram A r) (h.system one_pos) (hW.system pB) cn
    (card.trans_eq Nat.card_eq_fintype_card) (big.trans (le_mul_of_one_le_left (n₀.cast_nonneg.trans big) (mod_cast pB))) hℓ (fun σ o => ?_)
    (hW.G_one pB) (Profile.ext fun x => ?_) ⟨(hB 1).2 A.one_mem, ?_, ?_, ?_⟩ ((hB a).2 ha.1) pos (fun ρ m => ?_) ?_ ?_ ?_
    (by linarith) (by linarith) (by linarith)
  · induction σ using QuotientGroup.induction_on with | _ x
    simp [hW.G_sheet p, hW.lower_eq p one x.2 fun m => o ((QuotientGroup.eq_one_iff _).2 m)]
  · have u := iUnion_coset k.le hB 1; have u' := iUnion_coset (H := W) (le_refl A) (B := univ) (by simp) 1
    simp only [QuotientGroup.mk_one, one_mul] at u u'
    rw [Profile.smul_apply, h.sum_apply, hW.sum_apply, u, u', ← h.card_mul k hB, ← hW.card_mul ⟨k.isOpen, le_rfl, hA.inert⟩ (B := univ) (by simp)]
    simp only [Nat.cast_nonneg, max_eq_left, OneMemClass.coe_one, card_univ]; push_cast; ring
  · rintro ⟨x⟩ ⟨y⟩ ⟨z⟩ mx my mz
    exact (hB (z * x * y⁻¹)).2 (A.mul_mem (A.mul_mem ((hB z).1 mz) ((hB x).1 mx)) (A.inv_mem ((hB y).1 my)))
  · rintro ⟨x⟩ ⟨y⟩ mx my; exact mul_inv_eq_iff_eq_mul.1 (comm.2 (data.abelian x ((hB x).1 mx) y ((hB y).1 my)))
  · rintro ⟨x⟩; exact (hB x).trans ((data.normal_right τ.2 x).trans (hB (τ * x * τ⁻¹)).symm)
  · rw [← ENNReal.ofReal_le_ofReal_iff (pos _), ℓB ρ m, ℓ₁]; exact min_le_left ..
  · rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by simp) (by linarith)), ENNReal.ofReal_sum_of_nonneg fun _ _ => pos _, sum_congr rfl ℓB, sum, e₁]
  · have l₁ : psi Δ.ram H r₂ ≤ psi Δ.ram H r₁ := (f.psi_strictMono h.isOpen).monotone ((f.psi_strictMono k.isOpen).le_iff_le.1 (by linarith))
    have l₂ : ENNReal.ofReal (psi Δ.ram H r₂) ≤ .ofReal (ℓ a) := by simpa [← hℓ _ na, h.G_sheet p] using (h.mem_iff p a.2).1 (mem_sup_left ha.2)
    rw [← ENNReal.ofReal_le_ofReal_iff (sum_nonneg (by simp [pos])), ENNReal.ofReal_sum_of_nonneg (by simp [pos]), ← sum]
    refine sum_le_sum fun ρ m => ?_
    grw [ENNReal.ofReal_min, ℓB ρ m, ← l₁, ← l₂, ← min_assoc, min_self]
  · have := h.sum_min p k hB τ⁻¹ r
    rw [min_eq_left ((k.mem_iff p τ⁻¹.2).1 (inv_mem contact))] at this
    rw [← ENNReal.ofReal_le_ofReal_iff (sum_nonneg (by simp [pos])), ENNReal.ofReal_sum_of_nonneg (by simp [pos]), ENNReal.ofReal_mul (by simp),
      ENNReal.ofReal_natCast, ← this]
    refine sum_le_sum fun ρ m => (min_le_right ..).trans ?_
    rw [QuotientGroup.mk_inv, hℓ ((τ : Quo H J)⁻¹ * ρ) fun e => nτ ((hB τ).1 (by rwa [inv_mul_eq_one.1 e]))]

variable {F D : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Scaled.Discrete D] {S : Scaling F D}

theorem PreDisc.Plain.square {Δ : Disc S} (h : Δ.Plain) : ∀ n : ℕ, ∃ C : ℝ, ∀ s₀ : ℝ, ∃ n₀ : ℕ, ∀ H A J W : Subgroup D, IsOpen (H : Set D) → H ≤ A →
    A ≤ J → J ≤ Δ.ram 0 → J ≤ normalizer (H : Set D) → J ≤ normalizer (A : Set D) → A ≤ normalizer (W : Set D) → H.relIndex J ≤ n →
    Below (up Δ.ram J) H s₀ → (∀ a ∈ A, Centralises a A H) → n₀ ≤ W.relIndex A → ∀ b ≥ (n₀ : ℝ), OneBreak (up Δ.ram A) W b →
    ∀ s ≥ 1, Below (up Δ.ram A) H s → ∀ l ≥ 1, ∀ τ ∈ up Δ.ram J l, Centralises τ (up Δ.ram A (max (s - l) 0 + C)) H := fun n => by
  refine ⟨10 * n, fun s₀ => (theorem_of_the_square n s₀).imp ?_⟩
  intro n₀ main H A J W o l₁ l₂ l₃ n₁ n₂ n₃ index below ab card b big one s _ hs l hl τ m a ha
  have f := h.isFiltration; have oA := isOpen_mono l₁ o; have oJ := isOpen_mono l₂ oA
  obtain ⟨r, rfl⟩ := f.psi_surjective oJ l
  rw [f.up_psi oJ] at m
  have le := (f.up oJ l₃).le_psi oA (zero_le_one.trans hl); rw [f.psi_psi oJ l₃ oA l₂] at le
  exact main h ⟨o, l₁, l₂, l₃, n₁, n₂, index, below, ab, W, b, n₃, card, big, one⟩ hs m.1 (mem_sup_left m.2) a
    ((f.up oA (l₂.trans l₃)).anti (by gcongr) ha)

end QuaternionForms
