import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.Jets.Disc
import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.Jets.LatticeLength

noncomputable section

open Polynomial Finset

namespace FontaineMazurTheory.DeRham.Kummer.Jets

open Jet (orderSupportSubmodule IsSystem disc Covers copies)

variable {L B R β Γ : Type} [CommRing L] [CommRing B] [CommRing R] [Algebra L B] [Algebra L R]

theorem mem_orderSupportSubmodule_iff_exists {s : Set β} {j : ℕ} {f : β → L[X]} :
    f ∈ orderSupportSubmodule L s j ↔ ∃ f' : β → L[X], (∀ a ∉ s, f' a = 0) ∧ f = fun a => X ^ j * f' a := by
  rw [mem_orderSupportSubmodule_iff]
  refine ⟨fun ⟨h, zero⟩ => ?_, fun ⟨f', zero, e⟩ => by simp +contextual [e, zero]⟩
  choose f' e using h
  exact ⟨f', fun a ha => (monic_X_pow j).mul_right_eq_zero_iff.1 ((e a).symm.trans (zero a ha)), funext e⟩

variable [Fintype β] {ϖ r : L} {i : B →ₐ[L] R} {x : B} {y : R} {ω : β → R} {Δ N : ℕ}

variable (L) in
def chart (y : R) (ω : β → R) : (β → L[X]) →ₗ[L] R where
  toFun f := ∑ b, aeval y (f b) * ω b
  map_add' _ _ := by simp [add_mul, sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum]

theorem chart_apply (f : β → L[X]) : chart L y ω f = ∑ b, aeval y (f b) * ω b := rfl

theorem chart_mul (j : ℕ) (f : β → L[X]) : chart L y ω (fun b => X ^ j * f b) = y ^ j * chart L y ω f := by
  simp only [chart_apply, map_mul, aeval_X_pow, mul_sum, mul_assoc]

theorem isChart_chart (reg : IsLeftRegular y) (indep : ∀ a : β → L, y ∣ ∑ b, a b • ω b → ∀ b, a b = 0)
    (spans : ∀ g, ∃ a : β → L, y ∣ ∑ b, a b • ω b - g) : IsChart (chart L y ω) y where
  dvd_iff {n f} := by
    refine ⟨fun h => ?_, fun h => ?_⟩; swap
    · obtain ⟨f, -, rfl⟩ := mem_orderSupportSubmodule_iff_exists.1 h
      exact ⟨_, chart_mul ..⟩
    induction n with
    | zero => simp [mem_slab_univ_iff]
    | succ n ih =>
      obtain ⟨f, -, rfl⟩ := mem_orderSupportSubmodule_iff_exists.1 (ih ((pow_dvd_pow _ n.le_succ).trans h))
      rw [chart_mul, pow_succ, (reg.pow n).dvd_cancel_left] at h
      refine mem_slab_univ_iff.2 fun b => pow_succ (X : L[X]) n ▸ mul_dvd_mul_left _
        (X_dvd_iff.2 (indep (fun b => (f b).coeff 0) ((dvd_sub_right h).1 ?_) b))
      simp only [chart_apply, ← sum_sub_distrib, Algebra.smul_def, ← sub_mul]
      exact dvd_sum fun b _ => .mul_right (by simpa using _root_.map_dvd (aeval y) (X_dvd_sub_C (p := f b))) _
  exists_dvd n g := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨f, h, e⟩ := ih
      obtain ⟨a, h', e'⟩ := spans h
      refine ⟨f - fun b => X ^ n * C (a b), -h', ?_⟩
      rw [map_sub, chart_mul, chart_apply fun b => C (a b)]
      simp only [aeval_C, ← Algebra.smul_def]
      linear_combination e - y ^ n * e'

structure IsSmallDisc (ϖ : L) (i : B →ₐ[L] R) (x : B) (y : R) (ω : β → R) (Δ N : ℕ) : Prop extends
    IsChart (chart L y ω) y where
  regular : IsLeftRegular y
  map_x : i x = ϖ ^ Δ • y
  sat : ∀ n g, y ^ n ∣ i g → x ^ n ∣ g
  full : ∀ g : R, ∃ f, y ∣ ϖ ^ N • g - i f

theorem IsSmallDisc.isSystem (H : IsSmallDisc ϖ i x y ω Δ N) :
    IsSystem (Ideal.span {ϖ}) (N + Δ) Δ (jets (chart L y ω) i y) := by
  refine H.toIsChart.isSystem H.regular (v := 1) (fun _ => isCoprime_one_left) isCoprime_one_left
    (fun f => by simpa using chart_mul (y := y) (ω := ω) 1 f) (by rw [H.map_x, mul_one]) H.sat fun n => ?_
  induction n with
  | zero => simp
  | succ n ih =>
    intro g
    obtain ⟨f, g', e⟩ := H.full g
    obtain ⟨f', g'', e'⟩ := ih g'
    refine ⟨ϖ ^ ((N + Δ) * n + Δ) • f + x * f', ϖ ^ Δ • g'', ?_⟩
    simp only [map_add, map_mul, H.map_x, Algebra.smul_def, map_pow, AlgHom.commutes] at e e' ⊢
    linear_combination algebraMap L R ϖ ^ ((N + Δ) * n + Δ) * e + algebraMap L R ϖ ^ Δ * y * e'

variable [Fintype Γ] [DecidableEq Γ] {z : Γ → L} {A : ℕ}

structure IsPullback (ϖ : L) (i : B →ₐ[L] R) (y : R) (ω : β → R) (z : Γ → L) (r : L) (A : ℕ)
    (θ : (Γ → L[X]) →ₐ[L] R) (π : β → Γ) : Prop where
  map_X : ∃ U, IsCoprime U y ∧ θ (fun _ => X) = y * U
  single : ∀ g b, θ (Pi.single g 1) * ω b = if π b = g then ω b else 0
  poly : ∀ P, θ (expansion z r P) ∈ i.range
  param : ∀ t, ϖ ^ A • t = expansion z r (Lagrange.nodal univ z) → θ t ∈ i.range

namespace IsPullback

variable {θ : (Γ → L[X]) →ₐ[L] R} {π : β → Γ} (h : IsPullback ϖ i y ω z r A θ π)
include h

omit [Fintype β] in
theorem dvd_sub (f : Γ → L[X]) (b : β) : y ∣ θ f * ω b - aeval y (f (π b)) * ω b := by
  obtain ⟨U, -, hU⟩ := h.map_X
  have e : θ f * ω b = θ (aeval (fun _ => X) (f (π b))) * ω b := by
    rw [← (h.single (π b) b).trans (if_pos rfl), ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    congr 2
    funext g
    by_cases e : g = π b <;> simp [e, aeval_pi_apply₂]
  rw [e, ← aeval_algHom_apply, hU, ← sub_mul, ← eval_map_algebraMap, ← eval_map_algebraMap]
  exact (((dvd_mul_right ..).sub dvd_rfl).trans (sub_dvd_eval_sub ..)).mul_right _

theorem mul_chart (g : Γ) (k : β → L[X]) :
    θ (Pi.single g 1) * chart L y ω k = chart L y ω fun b => if π b = g then k b else 0 := by
  simp only [chart_apply, mul_sum, mul_left_comm (θ _), h.single]
  exact sum_congr rfl fun b _ => by split_ifs <;> simp

theorem exists_part (H : IsChart (chart L y ω) y) (g : Γ) (n : ℕ) (v : R) :
    ∃ k : β → L[X], (∀ b, π b ≠ g → k b = 0) ∧ y ^ n ∣ chart L y ω k - θ (Pi.single g 1) * v := by
  obtain ⟨k, hk⟩ := H.exists_dvd n v
  exact ⟨fun b => if π b = g then k b else 0, fun _ h => if_neg h, by
    rw [← h.mul_chart, ← mul_sub]; exact hk.mul_left _⟩

end IsPullback

theorem IsSmallDisc.covers [IsDomain L] [IsDiscreteValuationRing L] (H : IsSmallDisc ϖ i x y ω Δ N)
    (irr : Irreducible ϖ) {𝔡 b₀ : ℕ} (hz : IsCluster ϖ z r 𝔡 b₀) (sum : b₀ + 𝔡 = Δ + A)
    {θ : Γ → (Γ → L[X]) →ₐ[L] R} {π : Γ → β → Γ} (hθ : ∀ γ, IsPullback ϖ i y ω z r A (θ γ) (π γ))
    (bij : ∀ b, Function.Bijective (π · b)) :
    Covers (Ideal.span {ϖ}) A (disc (Ideal.span {ϖ}) z r) (jets (chart L y ω) i y) π := by
  choose w hw using fun b => H.full (ω b)
  choose U cop hU using fun γ => (hθ γ).map_X
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Γ → (β × Γ → L[X]) →ₗ[L] R, ∀ γ f, ψ γ f = ∑ b, θ γ (fun g => f (b, g)) * i (w b) :=
    ⟨fun γ => ∑ b, .mulRight L (i (w b)) ∘ₗ (θ γ).toLinearMap ∘ₗ .funLeft L L[X] (Prod.mk b),
      fun _ _ => LinearMap.sum_apply ..⟩
  have mul (γ) (h : Γ → L[X]) (f : β × Γ → L[X]) : ψ γ (fun p => h p.2 * f p) = θ γ h * ψ γ f := by
    simp only [hψ, mul_sum, ← mul_assoc, ← map_mul]; rfl
  have mulX (γ) (j : ℕ) (f : β × Γ → L[X]) : ψ γ (fun p => X ^ j * f p) = y ^ j * (U γ ^ j * ψ γ f) :=
    (mul γ ((fun _ => X) ^ j) f).trans (by rw [map_pow, hU]; ring)
  have lead (γ f) : y ∣ ψ γ f - ϖ ^ N • chart L y ω fun b => f (b, π γ b) := by
    rw [hψ, chart_apply, Finset.smul_sum, ← sum_sub_distrib]
    refine dvd_sum fun b _ => ?_
    convert (dvd_smul_of_dvd (ϖ ^ N) ((hθ γ).dvd_sub (fun g => f (b, g)) b)).sub
      ((hw b).mul_left (θ γ fun g => f (b, g))) using 1
    simp only [Algebra.smul_def]; ring
  refine ⟨bij, (b₀ + 𝔡 + N) * Fintype.card (β × Γ), fun n => ?_⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : (β × Γ → L[X]) →ₗ[L] Γ × β → L[X],
      ∀ γ f, y ^ n ∣ chart L y ω (fun b => φ f (γ, b)) - ψ γ f := by
    let q := (Ideal.Quotient.mkₐ L (Ideal.span {y ^ n})).toLinearMap
    have eq {u v} : q u = q v ↔ y ^ n ∣ u - v := Ideal.Quotient.eq.trans Ideal.mem_span_singleton
    choose φ e using fun γ => Module.projective_lifting_property (q ∘ₗ chart L y ω) (q ∘ₗ ψ γ) <|
      Ideal.Quotient.mk_surjective.forall.2 fun v => (H.exists_dvd n v).imp fun _ => eq.2
    exact ⟨.pi fun p => LinearMap.proj (φ := fun _ : β => L[X]) p.2 ∘ₗ φ p.1,
      fun γ f => eq.1 (LinearMap.congr_fun (e γ) f)⟩
  set Y := copies Γ (jets (chart L y ω) i y n)
  have mem (f) : φ f ∈ Y ↔ ∀ γ, ∃ g, y ^ n ∣ ψ γ f - i g := mem_copies.trans <| forall_congr' fun γ =>
    exists_congr fun g => dvd_iff_dvd_of_dvd_sub (by simpa using hφ γ f)
  have mem' (f : β × Γ → L[X]) (h : ∀ γ b, ∃ v ∈ i.range, y ^ n ∣ θ γ (fun g => f (b, g)) - v) : φ f ∈ Y :=
    (mem f).2 fun γ => by
      simp only [AlgHom.mem_range, exists_exists_eq_and] at h
      choose g hg using h γ
      refine ⟨∑ b, g b * w b, ?_⟩
      simp only [hψ, map_sum, map_mul, ← sum_sub_distrib, ← sub_mul]
      exact dvd_sum fun b _ => (hg b).mul_right _
  have near (g j f) (hf : f ∈ orderSupportSubmodule L {p : β × Γ | p.2 = g} j) : ∃ F ∈ orderSupportSubmodule L {p : Γ × β | π p.1 p.2 = g} j,
      φ f - F ∈ Y ∧ ∀ γ, y ^ n ∣ chart L y ω (fun b => F (γ, b)) - ψ γ f := by
    obtain ⟨f, zero, rfl⟩ := mem_orderSupportSubmodule_iff_exists.1 hf
    choose k supp hk using fun γ => (hθ γ).exists_part H.toIsChart g n (U γ ^ j * ψ γ f)
    have (γ : Γ) : y ^ n ∣ chart L y ω (fun b => X ^ j * k γ b) - ψ γ fun p => X ^ j * f p := by
      rw [chart_mul, mulX, ← mul_sub]
      convert (hk γ).mul_left (y ^ j) using 3
      rw [mul_left_comm, ← mul]
      congr 2
      funext p
      by_cases e : p.2 = g <;> simp [e, zero p]
    refine ⟨_, mem_orderSupportSubmodule_iff_exists.2 ⟨fun p => k p.1 p.2, fun p => supp p.1 p.2, rfl⟩,
      mem_copies.2 fun γ => H.orderSupportSubmodule_le_jets (H.dvd_iff.1 ?_), this⟩
    exact ((hφ γ _).sub (this γ)).trans ((sub_sub_sub_cancel_right ..).trans (map_sub (chart L y ω) ..).symm).dvd
  rw [hz.disc_eq]
  refine ⟨φ, fun f hf => mem' f fun γ b => ?_, ?_, fun g j => ⟨Submodule.map_le_iff_le_comap.2 fun f hf => ?_, ?_⟩⟩
  · obtain ⟨P, hP⟩ := mem_copies.1 hf b
    exact ⟨_, (hθ γ).poly P, (pow_dvd_pow_of_dvd ⟨_, hU γ⟩ n).trans
      (by simpa only [map_pow, map_sub] using! _root_.map_dvd (θ γ) hP)⟩
  · refine relLength_le_of_leading irr (fun f hf => mem_copies.2 fun b => isChart_id.orderSupportSubmodule_le_jets fun a => hf (b, a))
      fun j lt f hA low => ?_
    obtain ⟨f, hf, rfl⟩ := mem_pow_smul.1 hA
    obtain ⟨f, -, rfl⟩ := mem_orderSupportSubmodule_iff_exists (s := .univ) (j := j) (f := f).1 fun a m h => by
      simpa [irr.ne_zero] using low a m h
    have (b : β) (g : Γ) : ϖ ^ (Δ * j) ∣ ϖ ^ N * (f (b, g)).coeff 0 := by
      obtain ⟨γ, rfl⟩ := (bij b).2 g
      obtain ⟨v, hv⟩ := (mem _).1 hf γ
      rw [mulX] at hv
      obtain ⟨v, rfl⟩ := H.sat j v ((dvd_sub_right (dvd_mul_right ..)).1 ((pow_dvd_pow _ lt.le).trans hv))
      replace hv := (pow_dvd_pow y (Nat.succ_le_of_lt lt)).trans hv
      rw [map_mul, map_pow, H.map_x, _root_.smul_pow, ← pow_mul, smul_mul_assoc, ← mul_smul_comm, ← mul_sub,
        pow_succ, (H.regular.pow j).dvd_cancel_left] at hv
      obtain ⟨p, q, one⟩ := (cop γ).pow_left (m := j)
      obtain ⟨k, hk⟩ := H.exists_dvd 1 (p * i v)
      have : y ^ 1 ∣ chart L y ω (ϖ ^ N • (fun b => f (b, π γ b)) - ϖ ^ (Δ * j) • k) := by
        rw [pow_one] at hk ⊢
        rw [map_sub, map_smul, map_smul]
        convert (((hv.mul_left p).sub (lead γ f)).sub (dvd_smul_of_dvd (ϖ ^ (Δ * j)) hk)).add
          (dvd_mul_right y (q * ψ γ f)) using 1
        simp only [Algebra.smul_def]
        linear_combination -ψ γ f * one
      exact ⟨(k b).coeff 0, by simpa [sub_eq_zero] using H.dvd_iff.1 this b 0 (.inr one_pos)⟩
    choose a ha using this
    obtain ⟨v, unit, hv⟩ := hz.exists_nodal
    rw [sum, add_comm, pow_add, mul_smul] at hv
    obtain ⟨p, q, one⟩ := unit.pow_left (m := j)
    choose P hP using fun b => hz.bounded 1 fun g => C (a b g) * p g
    let G (b : β) := expansion z r (P b) * (ϖ ^ Δ • ((fun _ => X) * v)) ^ j
    refine ⟨_, mem_pow_smul.2 ⟨fun p => G p.1 p.2, mem' _ fun γ b => ⟨θ γ (G b), ?_, by simp⟩, rfl⟩,
      mem_copies.2 fun b => ⟨ϖ ^ (A * (n - j)) • (P b * Lagrange.nodal univ z ^ j), ?_⟩, ?_⟩
    · rw [map_mul, map_pow]
      exact mul_mem ((hθ γ).poly _) (pow_mem ((hθ γ).param _ hv.symm) _)
    · rw [map_smul, map_mul, map_pow, hv, _root_.smul_pow, mul_smul_comm, smul_smul, ← pow_mul, ← pow_add, ← mul_add,
        Nat.sub_add_cancel lt.le]
      exact (dvd_zero _).trans (sub_self _).symm.dvd
    rw [smul_comm, ← smul_sub]
    refine Submodule.smul_mem _ _ (mem_slab_univ_iff.2 fun ⟨b, g⟩ => ?_)
    obtain ⟨Q, e₁⟩ := pi_dvd_iff.1 (hP b) g
    have e₂ := congrFun one g
    have e₃ := congrArg C (ha b g)
    refine ⟨C ϖ ^ (b₀ + 𝔡) * (C ϖ ^ N * (f (b, g)).divX + C ϖ ^ (Δ * j) * C (a b g) * q g) +
      C ϖ ^ (Δ * j) * v g ^ j * Q, ?_⟩
    simp only [G, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, Pi.one_apply, smul_eq_C_mul,
      C_mul, C_pow] at e₁ e₂ e₃ ⊢
    linear_combination X ^ j * (C ϖ ^ (Δ * j) * v g ^ j * e₁ +
      C ϖ ^ (b₀ + 𝔡) * (e₃ - C ϖ ^ (Δ * j) * C (a b g) * e₂ - C ϖ ^ N * divX_mul_X_add (f (b, g))))
  · obtain ⟨F, hF, hY, -⟩ := near g j f hf
    exact Submodule.mem_sup.2 ⟨_, hF, _, hY, add_sub_cancel ..⟩
  refine (relLength_le_of_leading (C := N) (n := n) irr (le_sup_of_le_right fun f hf =>
    mem_copies.2 fun b => H.orderSupportSubmodule_le_jets fun a => hf (b, a)) fun m lt F hF low => ?_).trans
    (Nat.cast_le.2 (by rw [Fintype.card_congr (Equiv.prodComm Γ β)]; gcongr; omega))
  rcases lt_or_ge m j with h | le
  · exact ⟨0, zero_mem _, zero_mem _, sub_mem (Submodule.smul_mem _ _ (orderSupportSubmodule_mono₂ (Set.subset_univ _) h hF)) (zero_mem _)⟩
  obtain ⟨F, zero, rfl⟩ := mem_orderSupportSubmodule_iff_exists.1 (mem_orderSupportSubmodule_iff.2 ⟨mem_slab_univ_iff.1 low, (mem_orderSupportSubmodule_iff.1 hF).2⟩)
  choose p q one using fun γ => (cop γ).pow_left (m := m)
  choose k supp hk using fun γ => (hθ γ).exists_part H.toIsChart g 1 (p γ * chart L y ω fun b => F (γ, b))
  choose inv left right using fun b => Function.bijective_iff_has_inverse.1 (bij b)
  let f (p : β × Γ) := k (inv p.1 p.2) p.1
  have hf := mem_orderSupportSubmodule_iff_exists (s := {p : β × Γ | p.2 = g}) (j := m).2
    ⟨f, fun p hp => supp _ _ ((right p.1 p.2).trans_ne hp), rfl⟩
  obtain ⟨F', hF', hY, hn⟩ := near g m _ hf
  refine ⟨F', orderSupportSubmodule_mono₂ le_rfl le hF', sub_sub_cancel _ F' ▸
    Submodule.sub_mem_sup (Submodule.mem_map_of_mem (orderSupportSubmodule_mono₂ le_rfl le hf)) hY, mem_slab_univ_iff.2 fun ⟨γ, b⟩ => ?_⟩
  suffices y ^ (m + 1) ∣ chart L y ω (ϖ ^ N • (fun b => X ^ m * F (γ, b)) - fun b => F' (γ, b)) from
    mem_slab_univ_iff.1 (H.dvd_iff.1 this) b
  obtain ⟨u₁, e₁⟩ := (pow_dvd_pow y (Nat.succ_le_of_lt lt)).trans (hn γ)
  obtain ⟨u₂, e₂⟩ := lead γ f
  obtain ⟨u₃, e₃⟩ := hk γ
  rw [mulX, pow_succ] at e₁
  rw [show (fun b => f (b, π γ b)) = k γ from funext fun b => congrArg (k · b) (left b γ)] at e₂
  rw [mul_left_comm, (hθ γ).mul_chart, show (fun b => if π γ b = g then F (γ, b) else 0) = fun b => F (γ, b) from
    funext fun b => ite_eq_left_iff.2 fun h => (zero (γ, b) h).symm] at e₃
  rw [map_sub, map_smul, chart_mul]
  generalize chart L y ω (fun b => F (γ, b)) = v at e₃
  refine ⟨ϖ ^ N • (q γ * v - U γ ^ m * u₃) - u₁ - U γ ^ m * u₂, ?_⟩
  simp only [Algebra.smul_def] at e₂ ⊢
  linear_combination -e₁ - y ^ m * (U γ ^ m * e₂ + algebraMap L R (ϖ ^ N) * (U γ ^ m * e₃ + v * one γ))

end FontaineMazurTheory.DeRham.Kummer.Jets
