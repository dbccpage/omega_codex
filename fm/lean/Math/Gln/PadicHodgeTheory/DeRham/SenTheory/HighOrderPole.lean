import Gln.PadicHodgeTheory.DeRham.LocalIdentity.Statement
import Gln.PadicHodgeTheory.DeRham.LocallyAnalytic.FrobeniusTransport
import Gln.PadicHodgeTheory.DeRham.SenTheory.Pade
import Gln.PadicHodgeTheory.DeRham.SenTheory.FirstPole
import Gln.PadicHodgeTheory.DeRham.SenTheory.SenPolynomial

noncomputable section

namespace DeRhamLocal

open Matrix

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

variable {d : Type} [Fintype d] [DecidableEq d] {ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]}

open SenAux ExpansionAux in
theorem Transport.exists_series (T : Transport ρ) (cont : Continuous ρ) (h : ¬ IsDeRhamRepresentation ρ) (Δ₀ : ℕ) :
    ∃ (P Δ : ℕ) (ω : d → ExtendedRobbaInterval p) (k₀ : d) (S u : ℕ → d → ExtendedRobbaInterval p), Δ₀ ≤ Δ ∧ Δ ≤ P ∧ thetaI p (ω k₀) ≠ 0 ∧
      (∀ k < P, ∀ e, tI p ^ k ∣ S k e) ∧ S P = tI p ^ (P - Δ) • ω ∧
      ∀ k, S k = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, tI p ^ x.1 • (u x.1 ᵥ* T.c 0 x.2) := by
  classical
  have pos : (0 : ℝ) < 𝐪 ^ (T.b + 0 + 1) := pow_pos q_pos _
  have fix : ∀ g ∈ (chi p).ker, star ρ g (T.c 0 0) = T.c 0 0 := fun g hg => by
    have z : cyclotomicCharSubOne g = 0 := by rw [cyclotomicCharSubOne, MonoidHom.mem_ker.1 hg]; simp
    have s := T.hasSum 0 g (by rw [z, norm_zero]; exact pos.le)
    rw [z] at s
    have s' := hasSum_single (f := fun k => (0 : ℚ_[p]) ^ k • T.c 0 k) 0 fun k hk => by simp [hk]
    simpa using s.unique s'
  have ex : Expands ρ (T.c 0 0) (T.c 0) := ⟨(p : ℝ) ^ T.b, (p : ℝ) ^ (T.b + 0), _, pos,
    fun k => by rw [← pow_mul, ← pow_add]; exact T.norm_c 0 k, T.hasSum 0⟩
  obtain ⟨N, C, δ, hN⟩ := exists_nabla_span cont (T.inv 0) fix T.mem
  replace hN : IsNabla ρ N δ := ⟨C, hN⟩
  obtain ⟨b, ne, sen⟩ := hN.exists_sen (T.inv 0)
  have mem : T.c 0 0 ∈ span T.n (T.Q 0) := fun i j => by simpa only [star_one'] using T.mem 1 i j
  rcases pade_filtered_dichotomy N (fil T.n (T.Q 0)) fil_zero fil_anti hN.stable ne sen with ⟨a, w, H⟩ | H
  · exact (h ⟨a, w, hN.hasWeightsIn (y := ⟨_, mem⟩) (T.inv 0) fun k => H k _⟩).elim
  obtain ⟨W, P, o, z, le, zero, mid, last⟩ := H Δ₀
  have lb : ∀ j, ∃ e : ℕ → Matrix d d (ExtendedRobbaInterval p), ∀ k, tI p ^ W • (bin p N k (z j)).1 =
      ∑ y ∈ Finset.HasAntidiagonal.antidiagonal k, tI p ^ (y.1 + j) • (e y.1 * T.c 0 y.2) := fun j => by
    rcases le_or_gt j W with hj | hj
    · have h' := hN.expands (z j)
      rw [show Expands ρ (z j).1 = Expands ρ ((z j).1 * T.Q 0 * T.c 0 0) by rw [mul_assoc, T.inv, mul_one]] at h'
      obtain ⟨e, he⟩ := Expands.leibniz (z j).2 ex h'
      refine ⟨fun l => tI p ^ (W - j) • e l, fun k => ?_⟩
      rw [he k, Finset.smul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Matrix.smul_mul, smul_smul, smul_smul, ← pow_add, ← pow_add]
      congr 2
      omega
    · exact ⟨0, fun k => by simp [zero j hj]⟩
  choose e he using lb
  have key : ∀ k, tI p ^ W • (∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, bin p N x.1 (z x.2)).1 =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k,
        tI p ^ x.1 • ((∑ y ∈ Finset.HasAntidiagonal.antidiagonal x.1, e y.2 y.1) * T.c 0 x.2) := fun k => by
    rw [Submodule.coe_sum, Finset.smul_sum, Finset.sum_congr rfl fun x _ => he x.2 x.1,
      sum_antidiagonal_assoc fun l j m => tI p ^ (l + j) • (e j l * T.c 0 m)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun y hy => by rw [Finset.HasAntidiagonal.mem_antidiagonal.1 hy]
  obtain ⟨s, hs⟩ : ∃ s : ℕ → span T.n (T.Q 0),
      ∀ k, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, bin p N x.1 (z x.2) = s k := ⟨_, fun _ => rfl⟩
  simp only [hs] at mid last key
  have exo : ∃ o, s P ∉ fil T.n (T.Q 0) (o + 1) := ⟨o, last⟩
  have bad := Nat.find_spec exo
  have lo := Nat.find_min' exo last
  have good : s P ∈ fil T.n (T.Q 0) (Nat.find exo) := by
    have mn := fun m => Nat.find_min exo (m := m)
    generalize Nat.find exo = r at mn
    rcases r with _ | r
    · exact fil_zero (n := T.n) (Q := T.Q 0) ▸ Submodule.mem_top
    · exact not_not.1 (mn r r.lt_succ_self)
  generalize Nat.find exo = r at bad lo good
  obtain ⟨Ω, hΩ⟩ := exists_eq_smul good
  replace hΩ : (s P).1 = tI p ^ r • Ω := hΩ
  obtain ⟨i, j, hij⟩ : ∃ i j, thetaI p (Ω i j) ≠ 0 := by
    by_contra c
    refine bad fun i j => ?_
    change _ ∣ (s P).1 i j
    rw [hΩ, pow_succ]
    exact mul_dvd_mul_left _ (thetaI_eq_zero.1 (not_not.1 fun ne => c ⟨i, j, ne⟩))
  refine ⟨P, P - (W + r), Ω i, j, fun k => (tI p ^ W • (s k).1) i,
    fun l => (∑ y ∈ Finset.HasAntidiagonal.antidiagonal l, e y.2 y.1) i, by omega, by omega, hij,
    fun k hk c => ?_, ?_, fun k => ?_⟩
  · change _ ∣ tI p ^ W * (s k).1 i c
    rcases le_or_gt k W with hW | hW
    · exact (pow_dvd_pow _ hW).mul_right _
    · exact ((pow_dvd_pow _ hk.le).trans (mid k hW hk i c)).mul_left _
  · rw [show P - (P - (W + r)) = W + r by omega]
    beta_reduce
    rw [hΩ, smul_smul, ← pow_add]
    rfl
  · beta_reduce
    rw [key]
    ext c
    rw [Matrix.sum_apply, Finset.sum_apply]
    rfl

end DeRhamLocal
