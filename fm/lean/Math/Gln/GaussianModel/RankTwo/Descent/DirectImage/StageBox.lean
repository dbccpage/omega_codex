import Gln.GaussianModel.RankTwo.Descent.DirectImage.Stage

noncomputable section
namespace RankTwoForms.Descent.Image.Stage
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls Filter Topology
variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [Complete k] [IsRich k] {S : GenericSurface Ω} {Y : Presented k S} {f : SitedFieldEmbedding S.const.lin k}
  {P : Set Site → k.Sub Unit → ℝ → k.Sub Unit → Prop} {d θ δ z h ε e : ℝ} {η : ℝ → ℝ} {as : Finset ℚ} {a : ℚ} {R : Set Site} {𝒜 : Finset (Ω.Sub Unit)}
  (s : Stage Y f P d η θ as R 𝒜) {N A : Ω.Sub Unit}

def used : Set Site := Y.sites ∪ s.C.T ∪ s.D.T ∪ s.D.T' ∪ (s.T₄ ∪ s.T₂) ∪ s.T₃

theorem countable_used : s.used.Countable :=
  (((s.C.sites.1.union s.C.countable).union s.D.countable).union s.D.countable').mono (by unfold used; sites [s.C.sites.2.1, s.C.sites.2.2, s.sites.2.1, s.sites.2.2])

def Serves (a : ℚ) (V : Sys Ω) (h ε : ℝ) : Prop := ∃ (N A : _) (T : Set Site) (h₀ δ : ℝ), sys N A = V ∧ Disjoint (Y.sites ∪ s.C.T ∪ s.D.T ∪ s.D.T' ∪ s.T₂ ∪ s.T₃) T ∧
  S.const N ∧ On T N ∧ On T A ∧ 0 ≤ h ∧ h₀ ≤ (1 - 8 * θ) * h ∧ θ ≤ δ ∧ 4 * δ ≤ ε ∧
    ∀ l, Spectates S (sys (s.D.N' l) (s.D.A' l)) (sys s.D.N s.D.A * sys ⊤ (s.B a)) ((1 + s.γ) * s.D.κ' l / s.D.κ) s.γ (s.γ * s.D.κ' l) →
      ∃ J, s.C.Common l N (A ⊔ s.B a) h₀ δ J

theorem serves (m : a ∈ as) (a0 : (0 : ℝ) ≤ a) (a1 : (a : ℝ) ≤ 1) (d0 : 0 ≤ d) (z1 : 1 ≤ z) (δ0 : 0 ≤ δ) (n : On s.usedᶜ N) (o : On s.usedᶜ A)
    (even : IsEvenLe S (z + a) (η δ) (sys ⊤ (s.B a) * sys N A)) (holds : s.C.Holds (s.T₄ ∪ s.T₂) (A ⊔ s.B a) (δ * exc N A * (1 - rk (s.B a))))
    (small : θ ≤ δ * exc N A) (δε : δ * (18 * ((2 + d) ^ 2 + 1)) ≤ ε) (big : (z + a + d) ^ 2 + ε * z ^ 2 ≤ h) : s.Serves a (sys N A) h ε := by
  obtain ⟨T, dT, cT, on⟩ := On.exists_countable_family (X := ![N, A]) (Fin.forall_fin_two.2 ⟨n, o⟩)
  have ⟨n, o⟩ : On T N ∧ On T A := ⟨on 0, on 1⟩
  obtain ⟨b, -, pure, -⟩ := s.box a m
  clear on
  unfold used at dT
  rw [mul_comm, sys_mul n o (by simp) (by sites), inf_top_eq] at even
  rw [mul_assoc, ← rankModulo_sup_eq_mul_corank (by sites) (by sites)] at holds
  have θδ : θ ≤ δ := small.trans (mul_le_of_le_one_right δ0 ((excess_le_rk₂ ..).trans (rk_le_one _)))
  have ε0 : 0 ≤ ε := le_trans (by positivity) δε
  refine ⟨N, A, T, _, _, rfl, by sites, (Sys.over_sys.1 even.over).1, n, o, le_trans (by positivity) big, ?_, ?_, ?_, fun l spec =>
    s.C.exists_common (s.relates δ θδ) s.C.sites.1 s.C.sites.2.1 (Set.union_subset s.sites.2.2 s.C.sites.2.2) Set.subset_union_right (by sites [s.sites.2.1])
      b cT (by sites) n o (by linarith) even holds pure spec δ0 small⟩
  · obtain ⟨-, θ0, θ1, -⟩ := s.C.small
    have γ := s.small.2
    have e₁ : (z + a + d) ^ 2 ≤ ((2 + d) * z) ^ 2 := by gcongr ?_ ^ 2; nlinarith
    have e₂ : (1 + s.γ) * (δ * (z + a) ^ 2) ≤ 2 * (δ * (2 * z) ^ 2) := by gcongr ?_ * (_ * ?_ ^ 2) <;> linarith
    linarith [mul_le_mul_of_nonneg_left big (by linarith : 0 ≤ 1 - 8 * θ), mul_le_mul (by linarith : s.γ + 8 * θ ≤ 9 * δ) e₁ (sq_nonneg _) (by linarith),
      mul_le_mul_of_nonneg_right δε (sq_nonneg z), mul_le_mul_of_nonneg_right θ1 (mul_nonneg ε0 (sq_nonneg z)), le_mul_of_one_le_right δ0 (one_le_pow₀ (n := 2) z1)]
  · linarith
  · linarith [mul_nonneg δ0 (sq_nonneg (2 + d))]

theorem shares {𝒱 : Finset (Sys Ω × ℝ × ℝ)} (m : a ∈ as) (le : 18 * θ ≤ e) (h : ∀ p ∈ 𝒱, s.Serves a p.1 p.2.1 p.2.2) (M : Y.Meaning f) (t) :
    ∃ O : s.C.copy.Side f t a e, ∀ p ∈ 𝒱, ∃ N A J, On (Y.sites ∪ s.C.copy.T ∪ O.T)ᶜ N ∧ On (Y.sites ∪ s.C.copy.T ∪ O.T)ᶜ A ∧ sys N A = p.1 ∧
      O.Common M.Takes N A p.2.1 p.2.2 J := by
  obtain ⟨l, pad, spec⟩ := s.late a m t
  replace pad := pad.mono (y := e) (by linarith [s.small.1, s.small.2])
  have s₃ : s.T₃ ⊆ s.T₀ \ (Y.sites ∪ s.T₂) := by sites [s.sites.2.1]
  refine ⟨s.C.side s₃ (s.box a m).1 pad le, fun p v => ?_⟩
  obtain ⟨N, A, T, _, δ, eq, dT, kN, n, o, h0, hh, θδ, δε, h⟩ := h p v
  obtain ⟨_, c⟩ := h l spec
  obtain ⟨J, c⟩ := s.C.exists_side s₃ (s.box a m).1 pad le c dT kN n o h0 hh θδ δε
  refine ⟨N, A, J, ?_, ?_, eq, c M⟩ <;> simp only [Term.side, Term.copy_T] <;> sites

theorem cost (m : a ∈ as) (le : 18 * θ ≤ e) (v : s.Serves a (sys N A) h ε) (t) : ∃ N' A' κ, IsPadAt S t a e (sys N' A') κ ∧ ∀ Λ ≥ 0,
    (s.C.Q * sys (fn S f N') (fn S f A') * sys (fn S f N) (fn S f A)).hull (consts k) (Λ * κ) ≤ (h + ε * Λ) * κ := by
  obtain ⟨l, pad, spec⟩ := s.late a m t
  obtain ⟨_, _, T, _, δ, eq, dT, -, n, o, h0, hh, θδ, δε, h⟩ := v
  obtain ⟨_, c⟩ := h l spec
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 eq
  refine ⟨_, _, _, pad.mono (by linarith [s.small.1, s.small.2]), fun Λ p => ?_⟩
  simp only [fn_eq]
  rw [SitedFieldEmbedding.map_perm, SitedFieldEmbedding.map_perm, sys_perm]
  exact s.C.cost (by sites [s.sites.2.1]) (s.box a m).1 c dT n o h0 hh θδ δε p

end RankTwoForms.Descent.Image.Stage
