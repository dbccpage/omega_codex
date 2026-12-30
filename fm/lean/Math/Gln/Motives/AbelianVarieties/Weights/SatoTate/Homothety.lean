import Mathlib

noncomputable section
namespace Weights.SatoTate
open Module Matrix
variable {Γ : Type} [Group Γ] {F : Γ}

def shift (F : Γ) : End ℂ (Γ → ℂ) := LinearMap.funLeft ℂ ℂ (· * F)

theorem mul_maxGen {a b : ℂ} {f g : Γ → ℂ} (hf : f ∈ (shift F).maxGenEigenspace a)
    (hg : g ∈ (shift F).maxGenEigenspace b) : f * g ∈ (shift F).maxGenEigenspace (a * b) := by
  obtain ⟨m, hm⟩ := (End.mem_maxGenEigenspace _ _ _).1 hf
  clear hf
  induction m generalizing f g with
  | zero => rw [show f = 0 from hm, zero_mul]; exact zero_mem _
  | succ m ih =>
    obtain ⟨n, hn⟩ := (End.mem_maxGenEigenspace _ _ _).1 hg
    induction n generalizing g with
    | zero => rw [show g = 0 from hn, mul_zero]; exact zero_mem _
    | succ n ih' =>
      rw [pow_succ, End.mul_apply] at hm hn
      obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace _ _ _).1 (add_mem
        (ih (End.mapsTo_maxGenEigenspace_of_comm (Commute.refl _) b hg) hm)
        (Submodule.smul_mem _ a (ih' ((End.mem_maxGenEigenspace _ _ _).2 ⟨n, hn⟩) hn)))
      refine (End.mem_maxGenEigenspace _ _ _).2 ⟨k + 1, Eq.trans ?_ hk⟩
      rw [pow_succ, End.mul_apply]
      congr 1
      ext σ
      simp [shift]
      ring

def growth (F : Γ) (r : ℝ) : Submodule ℂ (Γ → ℂ) := ⨆ a ∈ {a : ℂ | ‖a‖ = r}, (shift F).maxGenEigenspace a

theorem mem_growth {a : ℂ} {r : ℝ} {f} (h : ‖a‖ = r) (hf : f ∈ (shift F).maxGenEigenspace a) : f ∈ growth F r :=
  Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem h hf)

theorem mem_growth_of_eq {a : ℂ} {r : ℝ} {f : Γ → ℂ} (h : ‖a‖ = r) (hf : ∀ σ, f (σ * F) = a * f σ) : f ∈ growth F r :=
  mem_growth h (End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.2 (funext hf)))

theorem mul_growth {r s : ℝ} {f g} (hf : f ∈ growth F r) (hg : g ∈ growth F s) : f * g ∈ growth F (r * s) := by
  refine (?_ : growth F r * growth F s ≤ growth F (r * s)) (Submodule.mul_mem_mul hf hg)
  conv_lhs => unfold growth
  simp only [Submodule.iSup_mul, iSup_le_iff]
  simp only [Submodule.mul_iSup, iSup_le_iff]
  exact fun a (ha : _ = _) b (hb : _ = _) => Submodule.mul_le.2 fun f hf g hg =>
    mem_growth (by rw [norm_mul, ha, hb]) (mul_maxGen hf hg)

theorem entry_growth {n : Type} [Fintype n] [DecidableEq n] (π : Γ →* Matrix n n ℂ) {r : ℝ}
    (h : ∀ a, (π F).charpoly.IsRoot a → ‖a‖ = r) (i j : n) : (fun σ => π σ i j) ∈ growth F r := by
  let T : End ℂ (n → ℂ) := (π F).toLin'
  let L : (n → ℂ) →ₗ[ℂ] Γ → ℂ := LinearMap.pi fun σ => LinearMap.proj i ∘ₗ (π σ).toLin'
  have : ⨆ a, T.maxGenEigenspace a ≤ (growth F r).comap L := iSup_le fun a v hv => by
    by_cases v0 : v = 0
    · exact v0 ▸ zero_mem _
    obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace _ _ _).1 hv
    have ev : T.HasEigenvalue a := End.hasEigenvalue_of_hasGenEigenvalue (k := k)
      ((Submodule.ne_bot_iff _).2 ⟨v, End.mem_genEigenspace_nat.2 hk, v0⟩)
    rw [End.hasEigenvalue_iff_isRoot_charpoly, charpoly_toLin'] at ev
    refine mem_growth (h a ev) ((End.mem_maxGenEigenspace _ _ _).2 ⟨k, ?_⟩)
    have c : (shift F - a • 1) ∘ₗ L = L ∘ₗ (T - a • 1) := LinearMap.ext fun v => funext fun σ => by
      simp [shift, L, T, mulVec_sub, mulVec_smul]
    have := LinearMap.congr_fun (End.commute_pow_left_of_commute c k) v
    rwa [LinearMap.comp_apply, LinearMap.comp_apply, hk, map_zero] at this
  have e : L (Pi.single j 1) = fun σ => π σ i j := by ext; simp [L]
  exact e ▸ this (by rw [End.iSup_maxGenEigenspace_eq_top]; trivial)

open Polynomial in
theorem homothety {ι : Type} {y : ι → Γ → ℂ} {wt : ι → ℕ} {r : ℝ} (hr : 1 < r) (hy : ∀ i, y i ∈ growth F (r ^ wt i))
    {P : MvPolynomial ι ℂ} (hP : ∀ σ, P.eval (y · σ) = 0) (σ : Γ) (t : ℂ) : P.eval (fun i => t ^ wt i * y i σ) = 0 := by
  classical
  obtain ⟨p, hp, e⟩ : ∃ p : (Γ → ℂ)[X], (∀ k, p.coeff k ∈ growth F (r ^ k)) ∧
      ∀ σ t, P.eval (fun i => t ^ wt i * y i σ) = p.eval (fun _ => t) σ := by
    clear hP
    induction P using MvPolynomial.induction_on with
    | C a =>
      refine ⟨C fun _ => a, fun k => ?_, by simp⟩
      rw [coeff_C]
      split_ifs with h
      exacts [mem_growth_of_eq (a := 1) (by simp [h]) (by simp), zero_mem _]
    | add P Q a b =>
      obtain ⟨p, hp, e⟩ := a
      obtain ⟨q, hq, e'⟩ := b
      exact ⟨p + q, fun k => by rw [coeff_add]; exact add_mem (hp k) (hq k), by simp [e, e']⟩
    | mul_X P i a =>
      obtain ⟨p, hp, e⟩ := a
      refine ⟨p * C (y i) * X ^ wt i, fun k => ?_, fun σ t => by simp [e]; ring⟩
      rw [coeff_mul_X_pow', coeff_mul_C]
      split_ifs with h
      exacts [pow_sub_mul_pow r h ▸ mul_growth (hp _) (hy i), zero_mem _]
  suffices p = 0 by simp [e, this]
  refine Polynomial.ext fun k => by_contra fun hk => hk ?_
  have s : ∑ k ∈ p.support, p.coeff k = 0 := funext fun σ => by
    simpa [hP, eval_eq_sum, Polynomial.sum] using (e σ 1).symm
  rw [← Finset.add_sum_erase _ _ (mem_support_iff.2 hk), add_eq_zero_iff_eq_neg] at s
  refine Submodule.disjoint_def.1 ((shift F).independent_maxGenEigenspace.disjoint_biSup_biSup
    (disjoint_compl_right (a := {a : ℂ | ‖a‖ = r ^ k}))) _ (hp k) ?_
  rw [s]
  refine neg_mem (sum_mem fun l hl => (biSup_mono ?_ : growth F (r ^ l) ≤ _) (hp l))
  exact fun a (ha : _ = _) (h : _ = _) => Finset.ne_of_mem_erase hl ((pow_right_strictMono₀ hr).injective (ha.symm.trans h))

end Weights.SatoTate
