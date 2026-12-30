import Gln.Reciprocity.FontaineMazur.EllipticCurves.FiniteField.Defs

open WeierstrassCurve Polynomial Map
open scoped Classical

namespace FontaineMazurTheory.Elliptic

namespace Degree

variable {κ : Type} [Field κ] {W : WeierstrassCurve κ} {P Q : W.toAffine.Point} {a b a' b' c e f s t u : κ}

theorem abscissa_mul (h : Abscissa Q a b) (ne : c ≠ 0) : Abscissa Q (c * a) (c * b) := by
  unfold Abscissa at h ⊢
  split_ifs at h ⊢ <;> exact ⟨mul_ne_zero ne h.1, by rw [h.2]; ring⟩

theorem abscissa_unique (h : Abscissa Q a b) (h' : Abscissa Q a' b') : ∃ c ≠ 0, a = c * a' ∧ b = c * b' := by
  unfold Abscissa at h h'
  split_ifs at h h' <;> obtain ⟨ne, rfl⟩ := h <;> obtain ⟨ne', rfl⟩ := h' <;>
    exact ⟨_, div_ne_zero ne ne', by field, by field⟩

theorem abscissa_add_of_sub (hQ : Abscissa Q a b) (hP : Abscissa P a' b') (h : Abscissa (Q - P) e f)
    (hs : s = a * a') (ht : t = a * b' + a' * b) (hu : u = b * b') : ∃ c d, Abscissa (Q + P) c d ∧
      s * s - (W.b₄ * (s * u) + W.b₆ * (t * u) + W.b₈ * (u * u)) = c * e ∧
      2 * (s * t) + W.b₂ * (s * u) + W.b₄ * (t * u) + W.b₆ * (u * u) = e * d + c * f ∧ t * t - 4 * (s * u) = d * f := by
  subst hs ht hu
  rw [Abscissa] at hP
  split_ifs at hP with zero <;> obtain ⟨ne, rfl⟩ := hP
  · rw [zero, sub_zero] at h
    rw [zero, add_zero]
    obtain ⟨k, k0, rfl, rfl⟩ := abscissa_unique hQ h
    exact ⟨_, _, abscissa_mul hQ (mul_ne_zero k0 (pow_ne_zero 2 ne)), by ring, by ring, by ring⟩
  · obtain ⟨c, d, e', f', sum, difference, last, middle, first⟩ := abscissa_add zero hQ
    obtain ⟨k, k0, rfl, rfl⟩ := abscissa_unique difference h
    exact ⟨_, _, abscissa_mul sum (mul_ne_zero k0 (pow_ne_zero 2 ne)), by linear_combination b' ^ 2 * first,
      by linear_combination b' ^ 2 * middle, by linear_combination b' ^ 2 * last⟩

theorem degree_mul_lt {p q p' q' : κ[X]} (ne : p' ≠ 0) (le : p.degree ≤ p'.degree) (lt : q.degree < q'.degree) :
    (p * q).degree < (p' * q').degree := by
  rw [degree_mul, degree_mul]
  exact (add_le_add le le_rfl).trans_lt (WithBot.add_lt_add_left (degree_ne_bot.2 ne) lt)

theorem degree_add_lt {p q : κ[X]} {n : WithBot ℕ} (hp : p.degree < n) (hq : q.degree < n) : (p + q).degree < n :=
  (degree_add_le p q).trans_lt (max_lt hp hq)

theorem exists_cofactor {N D : κ[X]} (coprime : IsCoprime N D) (U V T : κ[X]) : ∃ N' D' : κ[X], ∀ x c d, U.eval x = c * N.eval x →
    V.eval x = N.eval x * d + c * D.eval x → T.eval x = d * D.eval x → N'.eval x = c ∧ D'.eval x = d := by
  obtain ⟨α, β, one⟩ := coprime
  refine ⟨α ^ 2 * N * U + 2 * α * β * D * U + β ^ 2 * (D * V - N * T), α ^ 2 * (N * V - D * U) + 2 * α * β * N * T + β ^ 2 * D * T,
    fun x c d hU hV hT => ?_⟩
  replace one := congrArg (fun p : κ[X] => p.eval x ^ 2) one
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_ofNat, eval_one, hU, hV, hT] at one ⊢
  exact ⟨by linear_combination c * one, by linear_combination d * one⟩

theorem congr {φ ψ : W.toAffine.Point →+ W.toAffine.Point} {d e : ℤ} (h : HasDegree φ d) (maps : φ = ψ) (degrees : d = e) : HasDegree ψ e :=
  maps ▸ degrees ▸ h

end Degree

variable {κ : Type} [Field κ] [IsAlgClosed κ] {W : WeierstrassCurve κ} [W.IsElliptic] {φ ψ : W.toAffine.Point →+ W.toAffine.Point} {d e f : ℤ}

theorem hasDegree_zero : HasDegree (0 : W.toAffine.Point →+ W.toAffine.Point) 0 :=
  ⟨1, 0, by simp, by simp, fun P _ => by simp [Abscissa]⟩

theorem hasDegree_id : HasDegree (.id W.toAffine.Point) 1 :=
  ⟨X, 1, by simp, by simp, fun P ne => by simp [Abscissa, ne]⟩

theorem HasDegree.neg (h : HasDegree φ d) : HasDegree (-φ) d := by
  simpa only [HasDegree, Abscissa, AddMonoidHom.neg_apply, neg_eq_zero, xCoord_neg₆] using h

open Degree in
theorem HasDegree.add (hφ : HasDegree φ d) (hψ : HasDegree ψ e) (h : HasDegree (φ - ψ) f) : HasDegree (φ + ψ) (2 * d + 2 * e - f) := by
  obtain ⟨N₁, D₁, rfl, lt₁, h₁⟩ := hφ
  obtain ⟨N₂, D₂, rfl, lt₂, h₂⟩ := hψ
  obtain ⟨N₃, D₃, rfl, lt₃, h₃⟩ := h
  have ne₁ := ne_zero_of_degree_gt lt₁
  have ne₂ := ne_zero_of_degree_gt lt₂
  have ne₃ := ne_zero_of_degree_gt lt₃
  obtain ⟨s, t, u, hs, ht, hu⟩ : ∃ s t u, s = N₁ * N₂ ∧ t = N₁ * D₂ + N₂ * D₁ ∧ u = D₁ * D₂ := ⟨_, _, _, rfl, rfl, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = s * s - (W.b₄ • (s * u) + W.b₆ • (t * u) + W.b₈ • (u * u)) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = (2 : κ) • (s * t) + W.b₂ • (s * u) + W.b₄ • (t * u) + W.b₆ • (u * u) := ⟨_, rfl⟩
  obtain ⟨N, D, cofactor⟩ := exists_cofactor (isCoprime_of_abscissa h₃) U V (t * t - 4 * (s * u))
  have each (P : W.toAffine.Point) (ne : P ≠ 0) : Abscissa ((φ + ψ) P) (N.eval (xc P)) (D.eval (xc P)) ∧
      U.eval (xc P) = (N * N₃).eval (xc P) ∧ V.eval (xc P) = (N₃ * D + N * D₃).eval (xc P) := by
    obtain ⟨c, d, sum, first, middle, last⟩ := abscissa_add_of_sub (s := s.eval (xc P)) (t := t.eval (xc P)) (u := u.eval (xc P))
      (h₁ P ne) (h₂ P ne) (h₃ P ne) (by simp [hs]) (by simp [ht]) (by simp [hu])
    simp only [hU, hV, eval_add, eval_sub, eval_mul, eval_smul, smul_eq_mul, eval_ofNat] at cofactor ⊢
    obtain ⟨rfl, rfl⟩ := cofactor _ _ _ first middle last
    exact ⟨sum, first, middle⟩
  have ext {p q : κ[X]} (h : ∀ P : W.toAffine.Point, P ≠ 0 → p.eval (xc P) = q.eval (xc P)) : p = q :=
    Polynomial.funext fun x => let ⟨P, ne, eq⟩ := exists_xCoord_eq (W := W) x; eq ▸ h P ne
  have first := ext fun P ne => (each P ne).2.1
  have middle := ext fun P ne => (each P ne).2.2
  have s0 : s ≠ 0 := hs ▸ mul_ne_zero ne₁ ne₂
  have ts : t.degree < s.degree := by
    rw [ht, hs]; exact degree_add_lt (degree_mul_lt ne₁ le_rfl lt₂) (mul_comm N₂ N₁ ▸ degree_mul_lt ne₂ le_rfl lt₁)
  have us : u.degree < s.degree := by rw [hu, hs]; exact degree_mul_lt ne₁ lt₁.le lt₂
  have small {c : κ} {p q : κ[X]} (le : p.degree ≤ s.degree) (lt : q.degree < s.degree) : (c • (p * q)).degree < (s * s).degree :=
    (degree_smul_le ..).trans_lt (degree_mul_lt s0 le lt)
  have top : (N * N₃).degree = (s * s).degree := by
    rw [← first, hU]
    exact degree_sub_eq_left_of_degree_lt (degree_add_lt (degree_add_lt (small le_rfl us) (small ts.le us)) (small us.le us))
  have lower : V.degree < (N * N₃).degree := by
    rw [top, hV]
    exact degree_add_lt (degree_add_lt (degree_add_lt (small le_rfl ts) (small le_rfl us)) (small ts.le us)) (small us.le us)
  have ne : N ≠ 0 := left_ne_zero_of_mul (ne_zero_of_degree_gt lower)
  refine ⟨N, D, ?_, ?_, fun P ne => (each P ne).1⟩
  · have := natDegree_eq_of_degree_eq top
    rw [natDegree_mul ne ne₃, natDegree_mul s0 s0, hs, natDegree_mul ne₁ ne₂] at this
    omega
  · have := (degree_sub_le ..).trans_lt (max_lt lower (degree_mul_lt ne le_rfl lt₃))
    rwa [middle, add_sub_cancel_right, mul_comm, degree_mul, degree_mul, WithBot.add_lt_add_iff_right (degree_ne_bot.2 ne₃)] at this

theorem HasDegree.add_zsmul (hφ : HasDegree φ d) (hψ : HasDegree ψ e) (h : HasDegree (φ - ψ) f) (v : ℤ) :
    HasDegree (φ + v • ψ) (d + (d + e - f) * v + e * v ^ 2) := by
  refine And.left (b := HasDegree (φ + v • ψ - ψ) (d + (d + e - f) * (v - 1) + e * (v - 1) ^ 2)) ?_
  induction v with
  | zero => exact ⟨Degree.congr hφ (by module) (by ring), Degree.congr h (by module) (by ring)⟩
  | succ v ih => exact ⟨Degree.congr (ih.1.add hψ ih.2) (by module) (by ring), Degree.congr ih.1 (by module) (by ring)⟩
  | pred v ih => exact ⟨Degree.congr ih.2 (by module) rfl,
      Degree.congr (ih.2.add hψ.neg (Degree.congr ih.1 (by module) rfl)) (by module) (by ring)⟩

theorem HasDegree.combination (hφ : HasDegree φ d) (hψ : HasDegree ψ e) (h : HasDegree (φ - ψ) f) (u v : ℤ) :
    HasDegree (u • φ + v • ψ) (d * u ^ 2 + (d + e - f) * u * v + e * v ^ 2) := by
  have multiple := hasDegree_zero.add_zsmul hφ (Degree.congr hφ.neg (by module) rfl) u
  have next := (hψ.add_zsmul hφ (Degree.congr h.neg (by module) rfl) (-u)).neg
  exact Degree.congr (multiple.add_zsmul hψ (Degree.congr next (by module) rfl) v) (by module) (by ring)

end FontaineMazurTheory.Elliptic
