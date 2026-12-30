import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.Solvability

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter Topology MeasureTheory MulOpposite
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H κ κ' : Type} [Leaf P] [TopologicalSpace H]
  [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsLamination P Γ H] {p : Polarisation P Γ} {j : Cocycle σ P Γ}
  {ρ : σ → H → P → ℝ≥0} {τ : κ → σ → H → P → ℝ≥0}

variable (L : Label K P Γ H) (p) [Fintype κ] {w : ℝ}

theorem Label.T_le_iSup (n : IsNef ρ) (k : j.Keeps ρ) (n' : ∀ b, IsNef (τ b)) (k' : ∀ b, j.Keeps (τ b))
    (l : ∀ b R, ∀ᶠ i in σ.𝒰, ∀ g ∈ L.window, ∀ z ∈ region P R, τ b i g z ≤ ρ i g z)
    (h : ∀ᶠ 𝕜 in atTop, ∀ R, ∀ g ∈ L.window, ∀ 𝓡 : Finset (P → ℝ≥0), (∀ θ ∈ 𝓡, NefOn 𝕜 (region P R) θ) → ∀ᶠ i in σ.𝒰,
      ∀ θ ∈ Submonoid.closure (𝓡 : Set (P → ℝ≥0)), ∀ η > (0 : ℝ≥0),
        Sec 𝕜 (region P R) (θ * ρ i g) ≤ (⨆ b, Sec 𝕜 (region P R) (θ * τ b i g)) ⊔ Sec 𝕜 (region P R) (η • (θ * ρ i g))) (pos : 0 < w) :
    L.T (j * p.cocycle w) (ρ * p.weight w) ≤ ⨆ b, L.T (j * p.cocycle w) (τ b * p.weight w) := by
  classical
  lamination_instances P Γ H
  have wd := p.isWide (σ := σ) (H := H) pos
  have key := L.solve (.pi fun _ : Unit => ∑ b : κ, .proj b) (M := .pi .univ fun _ => L.sections (j * p.cocycle w)) (fun _ => wd.mul_left n)
    (fun b => wd.mul_left (n' b)) (fun _ => k.mul (p.keeps_weight w)) (fun b => (k' b).mul (p.keeps_weight w))
    (continuous_pi fun _ => by simp; fun_prop) (fun s m a => m a trivial) (fun x m _ _ => by simpa using sum_mem fun b _ => m b)
    (fun μ _ x u _ => by
      simp only [LinearMap.pi_apply, LinearMap.sum_apply]
      exact Cuts.Le.sum fun b _ => (u b).mono fun R => (l b R).mono fun i l g a z r => by dsimp; grw [l g a z r]) <| by
    filter_upwards [wd.shade (Γ := Γ) p.ample] with ε tw μ sh _ s _ u
    replace tw := (tw μ sh).1
    simp only [mul_rotate _ (p.weight _ _ _ _)] at u ⊢
    obtain ⟨x, a, e⟩ := (u ()).split (tw.mul n).1 (fun b => (tw.mul (n' b)).1) (fun _ => .id) <| by
      filter_upwards [h, tw.eventually] with 𝕜 h nf R t δ d
      obtain ⟨𝓡, nf, mem⟩ := nf R _ L.bounded
      refine ⟨R, fun g m => ?_⟩
      obtain ⟨T, le⟩ := (tw.mul n).le R g
      filter_upwards [h R g m 𝓡 nf, mem, le] with i h mem le f hf
      obtain ⟨θ, k, e⟩ := mem g (subset_closure m)
      obtain ⟨_, a, y, b, rfl⟩ := Submodule.mem_sup.1 (h θ k _ (size_pos (t - T) i) (Sec_mono le_rfl (fun z r => by simp [← e r]) hf))
      obtain ⟨x, hx, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp ..).1 a
      refine ⟨x, fun b => Sec_mono le_rfl (fun z r => le_mul_of_one_le_of_le (one_le_size.2 d.le) (by simp [← e r])) (hx b), fun z r => ?_⟩
      simpa [Finsupp.sum_fintype, size_sub] using (b.2 z r).trans (mul_le_mul_right (c := size T i) (by simpa [← e r] using le z r) _)
    exact ⟨x, a, fun _ => by simp [← e, Cuts.Le.zero]⟩
  intro s m
  obtain ⟨m, t, u⟩ := (L.mem_T (wd.mul_left n).1).1 m
  obtain ⟨x, a, e⟩ := key (fun _ => op (dilate K (-t)) • s) (fun _ _ => Submodule.smul_mem _ _ m)
    fun _ => (Cuts.le_dilate.2 u).trans fun _ _ _ => by simp [size_neg]
  replace e : ∑ b, x b = op (dilate K (-t)) • s := by simpa using congrFun e ()
  rw [show s = op (dilate K t) • ∑ b, x b by rw [e, smul_smul, ← op_mul, ← dilate_add]; simp]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem_iSup fun b => ⟨(a b).1, Submodule.subset_span (a b).2⟩)

end SteinbergRankThree.Lam
