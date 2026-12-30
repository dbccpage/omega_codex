import Gln.GaussianModel.MaassForms.Descent.RationalFrames

namespace Maass.Descent
open GaussianFoundations GaussianFoundations.Galois Filter Topology HaarGroup

theorem eq_of_zpow_le {l q a C : ℝ} (pl : 0 < l) (pq : 0 < q) (pa : 0 < a) (h : ∀ n : ℤ, l ^ n * a ≤ C * q ^ n) : l = q := by
  have key {l q : ℝ} (pq : 0 < q) (h : ∀ n : ℕ, l ^ n * a ≤ C * q ^ n) : l ≤ q := not_lt.1 fun o => by
    obtain ⟨n, b⟩ := pow_unbounded_of_one_lt (C / a) ((one_lt_div pq).2 o)
    rw [div_pow, div_lt_div_iff₀ pa (by positivity)] at b
    linarith [h n]
  refine (key pq fun n => by simpa using h n).antisymm ((inv_le_inv₀ pl pq).1 (key (by positivity) fun n => by simpa using h (-n)))

theorem eq_zpow_mul {f : ℤ → ℝ} {l : ℝ} (p : 0 < l) (h : ∀ n, f (n + 1) = l * f n) (n : ℤ) : f n = l ^ n * f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [h, ih, zpow_add_one₀ p.ne']; ring
  | pred n ih => refine mul_left_cancel₀ p.ne' ?_; rw [← h, sub_add_cancel, ih, zpow_sub_one₀ p.ne']; field_simp

variable {G : HaarGroup} {k₀ R : Lin} [Tensor k₀] [Complete k₀] [IsRich k₀] [Tensor R]

theorem profile_smul_ofEquiv (e : G ≃ₜ* G) {t r : ℝ} (p : 0 < t) (q : 0 < r) (ψ : Profile G) :
    (Level.ofEquiv e t p).profile (r • ψ) = (Level.ofEquiv e (t * r) (mul_pos p q)).profile ψ := by
  ext; simp [q.le, mul_assoc]

theorem scale_ofEquiv_eq (e : G ≃ₜ* G) {t : ℝ} (p : 0 < t) : (Level.ofEquiv e t p).scale = t * (Level.ofEquiv e 1 one_pos).scale := by
  obtain ⟨ψ, m⟩ := (thin_mass_pos (G := G)).exists
  have := congrArg Divisor.mass (profile_smul_ofEquiv e one_pos p ψ)
  simp only [Level.mass_profile, Divisor.mass_smul, max_eq_left p.le, one_mul] at this
  exact mul_right_cancel₀ m.ne' (by linarith)

theorem exists_profiles {P : Type} [MulAction G P] [Points G P] (x : P) {m m' : ℝ} (p : 0 ≤ m) (p' : 0 ≤ m') :
    ∃ (ψ : Profile G) (χ : ℕ → Profile G), ψ.mass = m ∧ (∀ a, (χ a).mass = m' ∧ Disjoint (ψ.about x) ((χ a).about x)) ∧
      Pairwise fun a b => Disjoint ((χ a).about x) ((χ b).about x) := by
  obtain ⟨ψ, e, -⟩ := (0 : Divisor G P).exists_disjoint x p
  obtain ⟨χ, e', -⟩ := (0 : Divisor G P).exists_disjoint x p'
  obtain ⟨y, h, d⟩ := Divisor.exists_disjoint_cells χ ((Points.unbounded (G := G) x).and_eventually (Divisor.eventually_disjoint χ (ψ.about x)))
  choose g o using fun a => MulAction.mem_orbit_iff.1 (h a).1
  refine ⟨ψ, fun a => χ.about (g a), e, fun a => ⟨by simpa, ?_⟩, ?_⟩ <;> simp only [Divisor.about_about, o]
  exacts [(h a).2.symm, d]

namespace Tame.Realises
variable [Counting] {𝒯 : Tame G k₀ R} {S : Scene G} {e : G ≃ₜ* G} {ρ : SitedFieldEmbedding R S.Ω}

theorem ht_frob (h : 𝒯.Realises S e ρ) {ι : Type} [Finite ι] (n : ℤ) (A : R.Sub ι) : ht (ρ (𝒯.frob.pow n A)) = 𝒯.frob.q ^ n * ht (ρ A) := by
  obtain ⟨l, p, s⟩ := Counting.scale h.tame (h.frob 1).tame
  have k {ι : Type} [Finite ι] (A : R.Sub ι) (n) : ht (ρ (𝒯.frob.pow n A)) = l ^ n * ht (ρ A) := by
    simpa only [𝒯.frob.pow_zero] using eq_zpow_mul (f := fun n => ht (ρ (𝒯.frob.pow n A))) p
      (fun n => by rw [← s, SitedFieldEmbedding.comp_apply, ← 𝒯.frob.pow_add, add_comm]) n
  obtain ⟨B, b⟩ := h.exists_moving
  obtain ⟨C, c⟩ := h.tame.ht_le B
  have f := h.realisation.bdl B
  rw [k, eq_of_zpow_le p (one_pos.trans 𝒯.frob.one_lt) ((ht_nonneg f).lt_of_ne' fun z => b ⟨f, z⟩) fun n => k B n ▸ c n]

variable [LargeSystems] [RationalDivisors]

theorem exists_system (h : 𝒯.Realises S (.refl G) ρ) {φ : Frobenius k₀}
    (hφ : ∀ n (X : k₀.Sub Unit), 𝒯.frob.pow n (𝒯.const X) = 𝒯.const (φ.pow n X)) {w ε : ℝ} (pw : 0 < w) (pε : 0 < ε) (s : Finset (Profile G)) :
    ∃ (N : k₀.Sub Unit) (A : R.Sub Unit) (K : Profile G → k₀.Sub Unit), (∀ ψ, K ψ ≤ N) ∧
      ∀ {S' : Scene G} {e ρ' t} (p : 0 < t), 𝒯.Realises S' e ρ' → let l := Level.ofEquiv e t p
        (∀ (ι : Type) [Finite ι] (A : R.Sub ι), ht (ρ' A) = l.scale * ht (ρ A)) → IsComplete (l.scale * w) ε (ρ' (𝒯.const N)) (ρ' A) ∧
          ∀ ψ ∈ s, IsKernel (l.scale * w) ε (ρ' (𝒯.const N)) (ρ' A) (S'.ord (l.profile ψ)) (ρ' (𝒯.const (K ψ))) := by
  classical
  obtain ⟨η, pη, η1, ηε⟩ : ∃ η > 0, η ≤ 1 ∧ 4 * η ≤ ε := ⟨min 1 (ε / 4), by positivity, min_le_left .., by linarith [min_le_right 1 (ε / 4)]⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (6 / η ^ 2)
  have pn : (0 : ℝ) < n := lt_trans (by positivity) hn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast pn
  obtain ⟨γ, pγ, hγ⟩ := exists_pos_mul_lt pη (16 * n)
  have γη : γ ^ 2 ≤ η := by have : γ ≤ η := (by nlinarith); nlinarith
  obtain ⟨ψ₀, χ, m₀, hχ, d⟩ := exists_profiles (G := G) S.x (m := (1 - η) * w) (m' := (η + γ) * w) (by nlinarith) (by positivity)
  let s' := insert ψ₀ (s ∪ (Finset.range n).image χ)
  obtain ⟨i, N, A, c, k⟩ := LargeSystems.out (J := fun ψ : s' => S.ord ψ) h.tame h.exists_moving (fun ψ => RationalDivisors.rational h ψ) pw (pow_pos pγ 2)
  have pr : 0 < 𝒯.frob.q ^ i := pow_pos (one_pos.trans 𝒯.frob.one_lt) i
  have inv : 𝒯.frob.q ^ (-i : ℤ) = (𝒯.frob.q ^ i)⁻¹ := by simp
  generalize 𝒯.frob.q ^ i = r at *
  have ex (ψ : Profile G) : ∃ K ≤ N, ψ ∈ s' → IsKernel (r * w) (γ ^ 2) (ρ (𝒯.const N)) (ρ A) (S.ord (r • ψ)) (ρ (𝒯.const K)) := by
    by_cases m : ψ ∈ s'
    · obtain ⟨K, k⟩ := k ⟨ψ, m⟩
      exact ⟨K, by simpa using k.le, fun _ => k.congr (S.ord_smul pr.le ψ).symm⟩
    · exact ⟨⊥, bot_le, fun z => (m z).elim⟩
  choose K le k using ex
  have mass (ψ) : ∫ p, S.ord (r • ψ) p = r * ψ.mass := by simp [pr.le]
  have dis {ψ χ : Profile G} (d : Disjoint (ψ.about S.x) (χ.about S.x)) : ∀ᵐ p, S.ord (r • ψ) p = 0 ∨ S.ord (r • χ) p = 0 :=
    S.ord_disjoint (Divisor.disjoint_def.2 fun y => by rcases Divisor.disjoint_def.1 d y with z | z <;> simp [Divisor.about_smul, z])
  have m₁ : ∫ p, S.ord (r • ψ₀) p = (1 - η) * (r * w) := by rw [mass, m₀]; ring
  have prw := mul_pos pr pw
  have k₀ := k ψ₀ (by simp [s'])
  have share := c.le_share (n := n) (I := fun a => S.ord (r • χ a)) (L := fun a => ρ (𝒯.const (K (χ a)))) prw pγ pη η1
    ((div_le_iff₀ (by positivity)).1 hn.le) hγ.le (S.isIdeal _) m₁ k₀ (fun _ => S.isIdeal _) (fun a => by rw [mass, (hχ a).1]; ring)
    (fun a l => k _ (by simp [s']; exact .inr (.inr ⟨a, l, rfl⟩))) (fun a => dis (hχ a).2) fun a b o => dis (d o)
  refine ⟨φ.pow (-i) N, 𝒯.frob.pow (-i) A, fun ψ => φ.pow (-i) (K ψ), by simpa using le, ?_⟩
  intro S' e ρ' t p h' l sc
  have p' : 0 < t / r := by positivity
  let l' := Level.ofEquiv e (t / r) p'
  have es : l'.scale = l.scale / r := by rw [scale_ofEquiv_eq e p', scale_ofEquiv_eq e p]; ring
  have ew : l'.scale * (r * w) = l.scale * w := by rw [es]; field_simp
  have ep (ψ) : l'.profile (r • ψ) = l.profile ψ := by simp only [l', l, profile_smul_ofEquiv e p' pr, div_mul_cancel₀ t pr.ne']
  have sc' (ι : Type) [Finite ι] (A : R.Sub ι) : ht (ρ'.comp (𝒯.frob.pow (-i)) A) = l'.scale * ht (ρ A) := by
    rw [SitedFieldEmbedding.comp_apply, h'.ht_frob, sc, es, inv]; ring
  have f := h'.frob (-i)
  have m := RationalDivisors.agree p' h f sc'
  have plw := (mul_pos l.scale_pos pw).le
  simp only [← hφ]
  refine ⟨IsComplete.mono (ε := 4 * η) ?_ plw ηε, fun ψ o => IsKernel.mono (ε := γ ^ 2) ?_ plw (by linarith)⟩
  · rw [← ew]
    exact (c.mono prw.le γη).transfer h.realisation f.realisation l'.scale_pos prw pη η1 (sc' _ A) (k₀.mono prw.le γη) (S'.isIdeal _) (m _) m₁
      (by simpa using share)
  · rw [← ew, ← ep]
    exact (k ψ (by simp [s', o])).transfer f.realisation l'.scale_pos (m _)

end Tame.Realises
end Maass.Descent
