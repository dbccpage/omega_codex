import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.LatticeShortVectors
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.ShortDualVectors
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.SmallTorus

noncomputable section
namespace AutomorphicGLn.Family.GeometricSide₂
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField MeasureTheory Filter Matrix Module

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}
  [IsImaginaryQuadratic k] {p₀ K N : ℕ} {ψ : AddChar (Adele k) Circle}

open Shear

theorem Shear.orbitSum_le_of_gap (hψ : IsChar p₀ ψ) (K N : ℕ) {η : ℝ} (hη : 0 < η) (c : ℝ) :
    ∃ d : ℕ, ∀ᶠ D : ℝ in atTop, ∀ f : G k N → ℂ, IsTest p₀ ψ (K * D) f → Tame d 1 f →
      ∀ q C (g : G k N) A B μ w, IsReduced q C g A B μ w → q ≠ 0 → ∀ (l : Fin N) (r : ℕ) (ρ σ : ℝ), l.1 + 1 = N → 0 < r →
      0 ≤ ρ → 0 ≤ σ → σ * ρ ≤ Real.exp (-η * D) → (∀ i : Fin N, r ≤ i → μ i ≤ ρ) →
      (∀ i : Fin N, i < r → C / μ i ≤ σ ∧ B l i = 0) → ‖orbitSum (MirabolicSubgroup₄ k N) f g‖ ≤ Real.exp (-c * D) := by
  obtain ⟨d, hd⟩ := orbitSum_slide_le hψ K N hη (Fin N) (Fin N) c
  refine ⟨d, hd.mono fun D hD f test tame q C g A B μ w h hq l r ρ σ hl r0 ρ0 σ0 le low high => ?_⟩
  have row : B l ᵥ* A = (1 : Matrix _ _ k) l := by rw [← mul_eq_one_comm.1 h.inv]; rfl
  obtain ⟨rN, β, comm, last⟩ := exists_lastRow (c := B l) (fun e => by simpa [e] using congrFun row l) (fun i hi => (high i hi).2) hl
  let δ : GL (Fin N) k := β * ⟨A, B, h.inv, mul_eq_one_comm.1 h.inv⟩
  have mem : ofGlobal δ ∈ global k N ⊓ MirabolicSubgroup₄ k N := by
    refine ⟨ofGlobal_mem _, fun i j hi => ?_⟩
    obtain rfl : i = l := by omega
    change principal k ((β.1 i ᵥ* A) j) = _
    simp [last, row, one_apply]
  refine norm_le_of_forall_mem_Rad hψ test.compactWhittaker r0 rN (g := ofGlobal δ * g) fun u hu => ?_
  rw [← orbitSum_mul (test.whittaker.isPeriodic hψ) (inv_mem mem)]
  refine hD f test tame g _ ((q : k) • B * (1 - Shear.proj k N r)) (Shear.proj k N r * A) (w * up (1 - Shear.proj k N r))
    (up ((q : k)⁻¹ • β⁻¹.1) * (u.1 - 1) * up β.1) ?_ (fun i j hi => ?_) ?_ (fun i j i' j' => small_mono (small_mul ?_ ?_) le) ?_
  · have : Shear.proj k N r * Shear.proj k N r = Shear.proj k N r := by simp +contextual [Shear.proj]
    rw [mul_assoc, ← mul_assoc A, Matrix.mul_smul, h.inv]
    simp [mul_sub, this]
  · obtain rfl : i = l := by omega
    rcases lt_or_ge j.1 r with e | e
    · simp [mul_sub, Shear.proj, (high j e).2]
    · simp [mul_sub, Shear.proj, e]
  · rw [← mul_assoc, h.dual, up_mul]
  · rw [up_sub, up_one, mul_sub]
    rcases lt_or_ge j.1 r with e | e
    · simpa [Shear.proj, up, e.not_ge] using small_mono (h.col i j) (high j e).1
    · simpa [Shear.proj, up, e] using small_zero σ0
  · rw [up_mul, mul_assoc, Shear.proj, up, diagonal_map (map_zero _), diagonal_mul]
    split_ifs with e
    · simpa using small_mono (h.row i' j') (low i' e)
    · simpa using small_zero ρ0
  · have e1 : (q : k) • B * (1 - Shear.proj k N r) * ((q : k)⁻¹ • β⁻¹.1) = δ⁻¹.1 * (1 - Shear.proj k N r) := by
      rw [Matrix.smul_mul, smul_mul_smul_comm, mul_inv_cancel₀ (by simpa), one_smul, mul_assoc,
        ← ((Commute.one_right _).sub_right comm).units_inv_left.eq, ← mul_assoc]; rfl
    have e2 : β.1 * (Shear.proj k N r * A) = Shear.proj k N r * δ.1 := comm.left_comm A
    calc _ = (1 + (ofGlobal δ)⁻¹.1 * (u.1 - 1) * (ofGlobal δ).1) * g.1 := by
          rw [mul_sub, mul_one, sub_mul, Units.inv_mul, add_sub_cancel]; simp only [Units.val_mul, mul_assoc]
      _ = (1 + up (δ⁻¹.1 * (1 - Shear.proj k N r)) * (u.1 - 1) * up (Shear.proj k N r * δ.1)) * g.1 := by
          conv_lhs => rw [← proj_radical hu]
          simp only [up_mul, mul_assoc]; rfl
      _ = _ := by rw [← e1, ← e2]; simp only [up_mul, mul_assoc]

theorem Shear.exists_scaleParameter_eq_exp (hK : 2 ≤ K) (hN : 100 * K ^ 3 ≤ N) :
    0 < N ∧ ∃ θ : ℝ, 0 < θ ∧ N * θ = 2 * K ∧ ∀ D, bigQ K N D = Real.exp (θ * D) := by
  have : 0 < N := lt_of_lt_of_le (by positivity) hN
  exact ⟨this, 2 * K / N, by positivity, by field_simp, fun D => by rw [bigQ]; ring_nf⟩

theorem orbitSum_le_of_mem_shortSpan (hψ : IsChar p₀ ψ) (hK : 2 ≤ K) (hN : 100 * K ^ 3 ≤ N) (c : ℝ) :
    ∃ d : ℕ, ∀ᶠ D : ℝ in atTop, ∀ f : G k N → ℂ, IsTest p₀ ψ (K * D) f → Tame d 1 f →
      ∀ g, lastVec k N ∈ shortSpan (bigQ K N D)⁻¹ g → ‖orbitSum (MirabolicSubgroup₄ k N) f g‖ ≤ Real.exp (-c * D) := by
  obtain ⟨N0, θ, θ0, Nθ, hQ⟩ := exists_scaleParameter_eq_exp hK hN
  obtain ⟨η, η0, hη⟩ : ∃ η > 0, θ = 8 * (N + 1) * η := ⟨θ / (8 * (N + 1)), by positivity, by field_simp⟩
  obtain ⟨q, C, hq, C0, red⟩ := exists_reduced k N
  obtain ⟨_, -, sup⟩ := exists_support k N
  obtain ⟨d, hd⟩ := orbitSum_le_of_gap hψ K N η0 c
  refine ⟨d, ?_⟩
  filter_upwards [hd, eventually_ge_atTop 0, Shear.eventually_le_exp η0 C, Shear.eventually_le_exp (η := θ / 4) (by positivity) (N + 1),
    Shear.eventually_le_exp (η := K / 2) (by positivity) (N.factorial + 1)] with D hD D0 hC hN' hfac f test tame g mem
  by_cases ne : orbitSum (MirabolicSubgroup₄ k N) f g = 0
  · rw [ne, norm_zero]; positivity
  obtain ⟨A, B, μ, w, h⟩ := red g
  obtain ⟨l, lN, r, gap⟩ := exists_gap h.anti (τ := fun l => Real.exp ((2 * η * l - 3 * θ / 4) * D)) fun a b le => by dsimp only; gcongr
  have high (i : Fin N) (hi : i < r) : C / μ i ≤ Real.exp ((3 * θ / 4 - 2 * η * l - η) * D) := by
    refine (div_le_div₀ (by positivity) hC (by positivity) ((gap i).2 hi)).trans_eq ?_
    rw [← Real.exp_sub]; push_cast; ring_nf
  obtain ⟨last, hl⟩ : ∃ l : Fin N, l.1 + 1 = N := ⟨⟨N - 1, by omega⟩, Nat.sub_add_cancel N0⟩
  refine hD f test tame q C g A B μ w h hq last r _ _ hl ?_ (Real.exp_nonneg _) (Real.exp_nonneg _) ?_
    (fun i => (gap i).1) fun i hi => ⟨high i hi, ?_⟩
  · by_contra! r0
    have le : (2 * η * l - 3 * θ / 4) ≤ -θ / 2 := by have : (l : ℝ) ≤ N := mod_cast lN
                                                     nlinarith
    have := (Real.sqrt_le_sqrt (sup _ f test.support g ne).2.2).trans (sqrt_absDet_le' (μ := fun _ => Real.exp (-θ / 2 * D))
      (det_ne_zero_of_right_inverse h.inv) fun i j => small_mono (h.row i j) (((gap i).1 (by omega)).trans (by gcongr)))
    rw [← Real.exp_half, Fin.prod_const, ← Real.exp_nat_mul, ← div_le_iff₀ (Real.exp_pos _), ← Real.exp_sub,
      show -(K * D) / 2 - N * (-θ / 2 * D) = K / 2 * D by linear_combination D / 2 * Nθ] at this
    linarith
  · rw [← Real.exp_add, Real.exp_le_exp]; linarith
  · suffices ∀ x ∈ shortSpan (bigQ K N D)⁻¹ g, (x ᵥ* ((q : k) • B)) i = 0 by simpa [Shear.lastVec_eq hl, hq] using this _ mem
    refine (Submodule.span_le (p := LinearMap.ker (LinearMap.proj i ∘ₗ vecMulLinear ((q : k) • B)))).2 fun x hx =>
      Shear.eq_zero_of_small (small_pairing hx h.dual fun j => small_mono (h.col j i) (high i hi)) ?_
    calc _ ≤ N / Real.exp (θ / 4 * D) := by
          rw [hQ, div_eq_mul_inv (N : ℝ), ← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add]
          gcongr
          linarith [show 0 ≤ (2 * η * l + η) * D by positivity]
      _ < 1 := (div_lt_one (Real.exp_pos _)).2 (by linarith)

theorem orbitSum_shear_sub_le (hψ : IsChar p₀ ψ) (hK : 2 ≤ K) (hN : 100 * K ^ 3 ≤ N) (e : r + (m + 1) = N) (c : ℝ) :
    ∃ d : ℕ, ∀ᶠ D : ℝ in atTop, ∀ f : G k N → ℂ, IsTest p₀ ψ (K * D) f → Tame d 1 f →
      ∀ ρ > 0, ρ * bigQ K N D ^ 2 ≤ 1 → ∀ h x g, shortSpan ρ h = ⊤ → shortSpan (ρ * bigQ K N D ^ 2) g = ⊥ → ∀ y,
      ‖orbitSum (MirabolicSubgroup₄ k N) f (shear e y * block e h x g) - orbitSum (MirabolicSubgroup₄ k N) f (block e h x g)‖ ≤ Real.exp (-c * D) := by
  obtain ⟨-, θ, θ0, -, hQ⟩ := exists_scaleParameter_eq_exp hK hN
  obtain ⟨q, C, hq, C0, red⟩ := exists_reduced k (m + 1)
  obtain ⟨_, -, sup⟩ := exists_support k N
  obtain ⟨L, -, lift⟩ := exists_lift k N
  have η0 : 0 < θ / 4 := by positivity
  obtain ⟨d, hd⟩ := orbitSum_slide_le hψ K N η0 (Fin (m + 1)) (Fin r) c
  obtain ⟨d', hd'⟩ := orbitSum_le_of_mem_shortSpan hψ hK hN (c + 1)
  refine ⟨max d d', ?_⟩
  filter_upwards [hd, hd', eventually_ge_atTop 0, Shear.eventually_le_exp η0 (4 * (m + 1) * C ^ 2), Shear.eventually_le_exp η0 L,
    Shear.eventually_le_exp one_pos 2] with D hD hD' D0 hC hL two f test tame ρ ρ0 le h x g top bot y
  have T1 : 1 ≤ Real.exp (θ / 4 * D) := Real.one_le_exp (by positivity)
  have QT : bigQ K N D = Real.exp (θ / 4 * D) ^ 4 := by rw [hQ, ← Real.exp_nat_mul]; ring_nf
  rw [neg_mul (θ / 4), Real.exp_neg] at hD
  rw [QT] at hD' le bot
  generalize Real.exp (θ / 4 * D) = T at hD hD' hC hL le bot T1
  obtain ⟨x', hx'⟩ : ∃ x', shear e y * block e h x g = block e h x' g := ⟨_, by rw [shear, block_mul, one_mul, one_mul]⟩
  have tail : (fun i => lastVec k N (split e (.inr i))) = lastVec k (m + 1) :=
    funext fun i => if_congr (by rw [val_split_inr]; omega) rfl rfl
  by_cases mem : lastVec k (m + 1) ∈ shortVecs 2 g
  swap
  · have zero (x) : orbitSum (MirabolicSubgroup₄ k N) f (block e h x g) = 0 := by
      by_contra ne
      exact mem fun j => by simpa only [vec_block_inr, tail] using (sup _ f test.support _ ne).1 (split e (.inr j))
    rw [hx', zero, zero, sub_zero, norm_zero]; positivity
  obtain ⟨A, B, μ, w, hg⟩ := red g
  obtain short | ⟨Λ, A', w', last, gw, inv, small⟩ := hg.dichotomy hq C0 (τ := (T ^ 6)⁻¹) (by positivity) (by positivity) bot mem
  · have ρle : ρ ≤ (T ^ 6)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by positivity)]
      refine le_trans ?_ le
      rw [← pow_mul]; gcongr; norm_num
    have key (x) := hD' f test (tame.mono (le_max_right _ _) le_rfl) _ (shortSpan_mono
      (show L * (T ^ 6)⁻¹ ≤ (T ^ 4)⁻¹ by field_simp; nlinarith) _
      (lift r _ e h x g _ (by positivity) (top_unique (top.ge.trans (shortSpan_mono ρle h))) _ (tail ▸ short)))
    rw [hx']
    refine (norm_sub_le_of_le (key x') (key x)).trans ?_
    rw [← two_mul, show -c * D = 1 * D + -(c + 1) * D by ring, Real.exp_add]
    gcongr
  · obtain ⟨Λ, X, w, α, h1, h2, h3, h4, h5⟩ := exists_shear_data e top x last gw inv small y
    refine hD f test (tame.mono (le_max_left _ _) le_rfl) _ _ Λ X w α h1 h2 h3
      (fun i j i' j' => small_mono (h4 i j i' j') ?_) (by rw [Units.val_mul, h5])
    field_simp; linarith

end AutomorphicGLn.Family.GeometricSide₂
