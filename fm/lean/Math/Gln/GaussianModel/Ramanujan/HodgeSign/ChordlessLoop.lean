import Gln.GaussianModel.Ramanujan.HodgeSign.Bloch

namespace RamanujanBound.Sign

open Filter Topology Function

variable {Γ S : Type} [Group Γ] [MulAction Γ S] {R : S → S → Prop} {s t u : S} {m n : ℕ}

def Steps (R : S → S → Prop) : ℕ → S → S → Prop
  | 0, s, t => s = t
  | n + 1, s, t => ∃ u, Steps R n s u ∧ R u t

theorem Steps.trans (h : Steps R m s t) (h' : Steps R n t u) : Steps R (m + n) s u := by
  induction n generalizing u with
  | zero => exact h' ▸ h
  | succ n ih => obtain ⟨x, a, b⟩ := h'; exact ⟨x, ih a, b⟩

theorem Steps.one (h : R s t) : Steps R 1 s t := ⟨s, rfl, h⟩

theorem exists_steps (h : Relation.ReflTransGen R s t) : ∃ n, Steps R n s t := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ r ih => obtain ⟨n, h⟩ := ih; exact ⟨n + 1, _, h, r⟩

theorem Steps.exists_walk (h : Steps R n s t) : ∃ p : ℕ → S, p 0 = s ∧ p n = t ∧ ∀ i < n, R (p i) (p (i + 1)) := by
  induction n generalizing t with
  | zero => exact ⟨fun _ => s, rfl, h, by simp⟩
  | succ n ih =>
    obtain ⟨u, h, r⟩ := h
    obtain ⟨p, rfl, rfl, h⟩ := ih h
    exact ⟨fun i => if i ≤ n then p i else t, by simp, by simp, by grind⟩

variable (Γ R) in
structure Loop where
  b : ℕ
  pos : 0 < b
  γ : Γ
  ne_one : γ ≠ 1
  z : ℤ → S
  periodic (j k : ℤ) : z (j + b * k) = γ ^ k • z j
  adj (j) : R (z j) (z (j + 1))
  chordless {δ : Γ} {i j} : δ • z i = z j ∨ R (δ • z i) (z j) → ∃ k : ℤ, δ = γ ^ k ∧ |i + b * k - j| ≤ 1

theorem steps_path {z : ℤ → S} (adj : ∀ j, R (z j) (z (j + 1))) (i : ℤ) (n : ℕ) : Steps R n (z i) (z (i + n)) := by
  induction n with
  | zero => simp [Steps]
  | succ n ih => exact ⟨_, ih, by simpa [add_assoc] using adj (i + n)⟩

theorem exists_loop (symm : ∀ {s t}, R s t → R t s) (inv : ∀ (γ : Γ) {s t}, R s t → R (γ • s) (γ • t))
    (small : ∀ (γ : Γ) s, ∀ n ≤ 2, Steps R n s (γ • s) → γ = 1) (h : ∃ γ : Γ, γ ≠ 1 ∧ ∃ s, Relation.ReflTransGen R s (γ • s)) :
    Nonempty (Loop Γ R) := by
  classical
  have h : ∃ n, ∃ γ : Γ, γ ≠ 1 ∧ ∃ s, Steps R n s (γ • s) := by
    obtain ⟨γ, ne, s, h⟩ := h
    obtain ⟨n, h⟩ := exists_steps h
    exact ⟨n, γ, ne, s, h⟩
  obtain ⟨γ, ne, s, w⟩ := Nat.find_spec h
  have min (δ : Γ) s n (l : n < Nat.find h) (w : Steps R n s (δ • s)) : δ = 1 := by_contra fun ne => Nat.find_min h l ⟨δ, ne, s, w⟩
  generalize Nat.find h = b at w min
  have hb : 2 < b := by_contra fun l => ne (small γ s b (by omega) w)
  obtain ⟨p, rfl, pb, hp⟩ := w.exists_walk
  obtain ⟨z, per, ez⟩ : ∃ z : ℤ → S, (∀ j k : ℤ, z (j + b * k) = γ ^ k • z j) ∧ ∀ n < b, z (n : ℕ) = p n := by
    refine ⟨fun j => γ ^ (j / b) • p (j % b).toNat, fun j k => ?_, fun n l => ?_⟩
    · simp only [Int.add_mul_ediv_left _ _ (show (b : ℤ) ≠ 0 by omega), Int.add_mul_emod_self_left, add_comm _ k, zpow_add, mul_smul]
    · simp only [Int.ediv_eq_zero_of_lt (a := n) (b := b) (by omega) (by omega), Int.emod_eq_of_lt (a := n) (b := b) (by omega) (by omega)]; simp
  have div (j : ℤ) : ∃ n < b, ∃ k : ℤ, j = (n : ℕ) + b * k := by
    have h0 : 0 ≤ j % b := Int.emod_nonneg _ (by omega)
    have h1 : j % b < b := Int.emod_lt_of_pos _ (by omega)
    exact ⟨(j % b).toNat, by omega, j / b, by rw [Int.toNat_of_nonneg h0, Int.emod_add_mul_ediv]⟩
  have per1 j : z (j + b) = γ • z j := by simpa using per j 1
  have adj j : R (z j) (z (j + 1)) := by
    obtain ⟨n, l, k, rfl⟩ := div j
    have : z (n + 1 : ℕ) = p (n + 1) := by
      obtain rfl | l := eq_or_lt_of_le (Nat.succ_le_of_lt l)
      · rw [pb, ← ez 0 (by omega), ← per1]; simp
      · exact ez _ l
    rw [add_right_comm, per, per, ez n l, ← Nat.cast_succ, this]
    exact inv _ (hp n l)
  refine ⟨b, by omega, γ, ne, z, per, adj, fun {δ i j} h => ?_⟩
  obtain ⟨n, l, k, e⟩ := div (j - i)
  obtain rfl : j = i + n + b * k := by linarith
  obtain ⟨δ, rfl⟩ := mul_left_surjective (γ ^ k) δ
  obtain ⟨r, hr, w, w'⟩ : ∃ r ≤ 1, Steps R r (δ • z i) (z (i + n)) ∧ Steps R r (z (i + n)) (δ • z i) := by
    rw [per, mul_smul] at h
    obtain h | h := h
    · exact ⟨0, by simp, smul_left_cancel _ h, (smul_left_cancel _ h).symm⟩
    · have : R (δ • z i) (z (i + n)) := by simpa using inv (γ ^ k)⁻¹ h
      exact ⟨1, le_rfl, .one this, .one (symm this)⟩
  have h1 (l : n + r < b) : δ = 1 := min _ _ _ l ((steps_path adj i n).trans w')
  have h2 (l : r + (b - n) < b) : γ = δ := mul_inv_eq_one.1 <| min _ (δ • z i) _ l <| w.trans <| by
    convert steps_path adj (i + n) (b - n) using 1
    rw [mul_smul, inv_smul_smul, ← per1]; congr 1; omega
  by_cases c : n ≤ 1
  · exact ⟨k, by simp [h1 (by omega)], abs_le.2 (by omega)⟩
  · obtain rfl := h2 (by omega)
    have := mt h1 ne
    exact ⟨k + 1, (zpow_add_one ..).symm, by rw [mul_add]; exact abs_le.2 (by omega)⟩

namespace Loop

variable (L : Loop Γ R)

theorem periodic_one (j : ℤ) : L.z (j + L.b) = L.γ • L.z j := by simpa using L.periodic j 1

theorem sum_eq (free : ¬ IsOfFinOrder L.γ) {m : S → S → ℝ} (symm : ∀ s t, m s t = m t s) (supp : ∀ s t, m s t ≠ 0 → s = t ∨ R s t)
    {θ : ℂ} (hθ : θ ≠ 0) {v : ℤ → ℂ} (hv : Bloch L.b θ v) {M : Type*} [AddCommGroup M] [Module ℂ M] (g : Γ → M)
    (hg : ∀ k : ℤ, g (L.γ ^ k) = θ ^ k • g 1) (j : ℤ) :
    ∑ c : Fin L.b, ∑ᶠ δ : Γ, (m (δ • L.z c) (L.z j) * v c) • g δ =
      jacobi (fun j => m (L.z j) (L.z (j + 1))) (fun j => m (L.z j) (L.z j)) v j • g 1 := by
  classical
  have hb := L.pos
  let F (q : Fin L.b × Γ) := (m (q.2 • L.z q.1) (L.z j) * v q.1) • g q.2
  have h0 (i : ℤ) : 0 ≤ i % L.b := Int.emod_nonneg _ (by omega)
  let φ (i : ℤ) : Fin L.b × Γ := (⟨(i % L.b).toNat, by have := Int.emod_lt_of_pos i (b := L.b) (by omega); omega⟩, L.γ ^ (i / L.b))
  have inj : Injective φ := fun i i' e => by
    have e1 := congrArg (fun q => (q.1.1 : ℤ)) e
    have e2 := injective_zpow_iff_not_isOfFinOrder.2 free (congrArg Prod.snd e)
    simp only [φ, Int.toNat_of_nonneg (h0 _)] at e1
    rw [← Int.emod_add_mul_ediv i L.b, e1, e2, Int.emod_add_mul_ediv]
  have val i : F (φ i) = (m (L.z i) (L.z j) * v i) • g 1 := by
    simp only [F, φ, Int.toNat_of_nonneg (h0 _), ← L.periodic, Int.emod_add_mul_ediv, hg, smul_smul]
    rw [hv.eq_mod hθ i]; congr 1; ring
  have sub : support F ⊆ (({j - 1, j, j + 1} : Finset ℤ).image φ : Finset _) := by
    rintro ⟨c, δ⟩ h
    obtain ⟨k, rfl, l⟩ := L.chordless (supp (δ • L.z c) (L.z j) fun z => h (by simp [F, z]))
    refine Finset.mem_image.2 ⟨c + L.b * k, by have := abs_le.1 l; simp only [Finset.mem_insert, Finset.mem_singleton]; omega, ?_⟩
    have := c.2
    simp only [φ, Int.add_mul_ediv_left _ _ (show (L.b : ℤ) ≠ 0 by omega), Int.add_mul_emod_self_left,
      Int.ediv_eq_zero_of_lt (a := c) (b := L.b) (by omega) (by omega), Int.emod_eq_of_lt (a := c) (b := L.b) (by omega) (by omega)]
    simp
  rw [← finsum_eq_sum_of_fintype, ← finsum_curry F ((Finset.finite_toSet _).subset sub), finsum_eq_sum_of_support_subset _ sub,
    Finset.sum_image inj.injOn, Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]
  simp only [val, jacobi, sub_add_cancel, symm (L.z (j + 1)), add_smul, add_assoc]

theorem exists_eigenvector_of_mem_interval (free : ¬ IsOfFinOrder L.γ) {m : S → S → ℝ} (symm : ∀ s t, m s t = m t s) (supp : ∀ s t, m s t ≠ 0 → s = t ∨ R s t)
    (inv : ∀ s t, m (L.γ • s) (L.γ • t) = m s t) (ne : ∀ j, m (L.z j) (L.z (j + 1)) ≠ 0) :
    ∃ μ₀ : ℝ, ∀ᶠ μ : ℝ in 𝓝 μ₀, ∃ θ : ℂ, ‖θ‖ = 1 ∧ θ ≠ 1 ∧ ∃ v : Fin L.b → ℂ, v ≠ 0 ∧
      ∀ (M : Type) [AddCommGroup M] [Module ℂ M] (g : Γ → M), (∀ k : ℤ, g (L.γ ^ k) = θ ^ k • g 1) → ∀ j : Fin L.b,
        ∑ c : Fin L.b, ∑ᶠ δ : Γ, (m (δ • L.z c) (L.z j) * v c) • g δ = (μ * v j) • g 1 := by
  obtain ⟨μ₀, h⟩ := Sign.exists_band (d := fun j => m (L.z j) (L.z j)) ne L.pos
    (fun j => by simp only [add_right_comm j (L.b : ℤ), L.periodic_one, inv]) (fun j => by simp only [L.periodic_one, inv])
  refine ⟨μ₀, h.mono ?_⟩
  rintro μ ⟨θ, n, ne, v, z, hv, e⟩
  have hθ : θ ≠ 0 := by rintro rfl; simp at n
  refine ⟨θ, n, ne, fun c => v c, fun h => z (hv.eq_zero hθ L.pos fun n l => congrFun h ⟨n, l⟩), fun M _ _ g hg j => ?_⟩
  rw [L.sum_eq free symm supp hθ hv g hg, e]

end Loop

end RamanujanBound.Sign
