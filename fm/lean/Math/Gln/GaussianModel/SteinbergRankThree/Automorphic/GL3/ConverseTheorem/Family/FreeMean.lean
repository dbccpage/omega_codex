import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.FreeMean.TestFunction

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField Filter MvPolynomial Real AutomorphicGLn.Family.Free

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {p₀ : ℕ} {ψ : AddChar (Adele k) Circle}

theorem flickerIntegral₂_act (hψ : IsChar p₀ ψ) {N : ℕ} {f : G k N → ℂ} (hf : IsTest p₀ ψ 0 f) {B : Poly k}
    (hB : ∀ x ∈ B.vars, below x.1 ≠ p₀ ∧ ¬(below x.1 : ℤ) ∣ discr k)
    (hN : ∀ a ∈ B.support, Finsupp.weight (fun x : Power k => (x.2 : ℕ)) a ≤ N) :
    flickerIntegral₂ (act B f) = gauss B * flickerIntegral₂ f := by
  refine test_mean hψ hf hB fun a ha v => le_trans ?_ (hN a ha)
  simp only [expo, Finsupp.weight_apply]
  exact Finsupp.sum_le_sum fun x _ => by split_ifs <;> simp

theorem flickerIntegral₂_act_normal_mul (hψ : IsChar p₀ ψ) {N : ℕ} {f : G k N → ℂ} (hf : IsTest p₀ ψ 0 f) {b B : Poly k} {y : ℝ}
    (hb : ∀ x ∈ b.vars, below x.1 ≠ p₀ ∧ ¬(below x.1 : ℤ) ∣ discr k ∧ 2 * y + 1 ≤ N * log (below x.1))
    (hB : ∀ x ∈ B.vars, below x.1 ≠ p₀ ∧ ¬(below x.1 : ℤ) ∣ discr k)
    (near : ∀ a ∈ b.support, |monomialDegree a - y| ≤ 1 / 4) (le : HasDegreeLE (y + 1 / 3) B) :
    flickerIntegral₂ (act (normal b * B) f) = gauss (normal b * B) * flickerIntegral₂ f := by
  have e : normal b * B = ∑ a ∈ b.support ×ˢ B.support, (b.coeff a.1 * B.coeff a.2) • (normal (monomial a.1 1) * monomial a.2 1) := by
    conv_lhs => rw [normal_eq_sum b, eq_sum_smul B]
    simp only [Finset.sum_product, Finset.sum_mul_sum, smul_mul_smul_comm]
  rw [e, flickerIntegral₂_act_sum (f := f) (hf.smooth.continuous []) hf.compactMod, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 ha
  have hb (x) (hx : x ∈ a.1.support) := hb x (support_subset_vars_of_mem_support h1 hx)
  rw [test_monomials hψ hf (fun x hx => hx.elim (fun h => ⟨(hb x h).1, (hb x h).2.1⟩)
    fun h => hB x (support_subset_vars_of_mem_support h2 h)) (fun x h => (hb x h).2.2) (near _ h1) (le _ h2),
    _root_.map_smul, smul_eq_mul, ← mul_assoc]

theorem flickerIntegral₂_act_normal_eq_zero (hψ : IsChar p₀ ψ) {n : ℕ} {f : G k n → ℂ} (hf : IsWhittaker ψ f) (cont : Continuous f)
    (cpt : CompactMod (Uni k n) f) (hK : Fixed (real k n ⊓ Kmax k n : Subgroup (G k n)) f) {a : Power k →₀ ℕ}
    (ha : ∀ x ∈ a.support, below x.1 ≠ p₀ ∧ ¬(below x.1 : ℤ) ∣ discr k ∧ 2 * monomialDegree a ≤ n * log (below x.1) ∧
      ∀ v, below v = below x.1 → Fixed (congruence n {v} 0) f)
    (low : ∀ g, f g ≠ 0 → (∀ i j : Fin n, i.1 + 1 = n → IsInt (g i j)) ∧ IsInt g.1.det ∧ exp (-monomialDegree a) < ‖g.1.det.2‖) :
    flickerIntegral₂ (act (normal (monomial a 1)) f) = 0 := by
  classical
  obtain ⟨S, hS, swap⟩ := exists_places a.support
  have lt {g} (z : f g ≠ 0) (S : Finset (Place k)) : ∑ v ∈ S, detOrd g v * log (ResidueFieldSize v) < monomialDegree a :=
    neg_lt_neg_iff.1 (exp_lt_exp.1 ((low g z).2.2.trans_le (norm_det_le (low g z).2.1 S)))
  have bound {g} (z : f g ≠ 0) (v) (hv : v ∈ S) : ∃ l : ℕ, detOrd g v = l ∧ l + expo v a ≤ n := by
    obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le (detOrd_nonneg (low g z).2.1 v)
    obtain ⟨x, hx, e⟩ := (hS v).1 hv
    have := lt z {v}
    rw [Finset.sum_singleton, hl] at this
    exact ⟨l, hl, le_of_log (v := v) (by rw [e]; push_cast at this ⊢; linarith [(ha x hx).2.2.1, exponent_mul_log_le_monomialDegree v a])⟩
  let F (l : S → ℤ) := {g : G k n | ∀ v : S, detOrd g v = l v}.indicator f
  have ne {l g} (z : F l g ≠ 0) : (∀ v : S, detOrd g v = l v) ∧ f g ≠ 0 := Set.indicator_apply_ne_zero.1 z
  have sum : f = ∑ l ∈ Fintype.piFinset fun _ => Finset.Icc (0 : ℤ) n, (1 : ℂ) • F l := by
    ext g
    simp only [one_smul, Finset.sum_apply]
    rw [Finset.sum_eq_single fun v : S => detOrd g v]
    · simp [F]
    · exact fun l _ h => by_contra fun z => h (funext (ne z).1).symm
    refine not_imp_comm.1 fun z => Fintype.mem_piFinset.2 fun v => Finset.mem_Icc.2 ?_
    obtain ⟨l, _⟩ := bound (ne z).2 v v.2; omega
  have fixed (l) {H : Set (G k n)} (hH : ∀ κ ∈ H, ∀ v, HasOrder κ v 0) (h : Fixed H f) : Fixed H (F l) := fun κ hκ g => by
    simp [F, Set.indicator_apply, h κ hκ g, detOrd_eq_iff, fun v => (hH κ hκ v).2]
  have nice (l) : Nice (F l) := by
    obtain ⟨C, hC, h⟩ := cpt
    refine ⟨IsClopen.continuous_indicator ?_ cont, ⟨C, hC, fun g z => h g (ne z).2⟩, fixed l (fun κ h => h.2.2) hK⟩
    simp only [Set.ofPred_forall, detOrd_eq_iff]
    exact isClopen_iInter_of_finite fun v => (isClopen_val_eq v.1 (-l v)).preimage Units.continuous_val.matrix_det
  rw [sum]
  simp only [act_sum_right, act_smul_right]
  rw [flickerIntegral₂_sum _ (fun l => continuous_act (nice l).cont _) fun l => (nice l).cpt.act _]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases! z : ∀ g, F l g = 0
  · simp [show F l = 0 from funext z, flickerIntegral₂]
  obtain ⟨g, z⟩ := z
  obtain ⟨hg, z⟩ := ne z
  have h := lt z S
  rw [← swap (detOrd g ·), monomialDegree_eq_sum fun x hx => (hS _).2 ⟨x, hx, rfl⟩] at h
  obtain ⟨v, hv, h⟩ := Finset.exists_lt_of_sum_lt h
  obtain ⟨x, hx, e⟩ := (hS v).1 hv
  have hb := (hS (bar v)).2 ⟨x, hx, by rwa [below_bar]⟩
  obtain ⟨m, hm, le⟩ := bound z _ hb
  have un (x) (hx : x ∈ a.support) (w) (e : below w = below x.1) := fixed l (fun κ h v => (h.2 v).1) ((ha x hx).2.2.2 w e)
  have W : IsWhittaker ψ (F l) := fun u hu g => by
    simp [F, Set.indicator_apply, hf u hu g, detOrd_eq_iff, det_of_mem_Uni hu]
  simpa using flickerIntegral₂_normal_mul_eq_zero (v := v) (a := a) (a' := 0) (l := m) (nice l) (e ▸ (ha x hx).2.1)
    (fun w c => whittakerAt_of hψ (c.trans e ▸ (ha x hx).1) W (un x hx w (c.trans e))) (fun g z => (low g (ne z).2).1)
    (fun g' z => by rw [val_det, (ne z).1 ⟨_, hb⟩, ← hg, hm]) (fun x hx => un x (hx.resolve_right (by simp)) _ rfl) (by simpa)
    (by simpa [hm] using lt_of_mul_lt_mul_right h (by positivity))

end AutomorphicGLn.Family
