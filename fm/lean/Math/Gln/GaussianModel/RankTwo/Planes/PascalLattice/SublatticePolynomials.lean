import Gln.GaussianModel.RankTwo.Planes.PascalLattice.MixedLattice

noncomputable section
namespace RankTwoForms.Planes.Pascal
open Finset Matrix
open GaussianFoundations.Motives (Qbar)
variable {Λ Λ' : Submodule FldInt Pt} {K K' : Subfield Qbar} {α α' x : Qbar} {S W S' W' : ℝ} {f g : Pt → Qbar} {u : FldInt} {A C : Matrix (Fin 2) (Fin 2) FldInt}

theorem intEmb_ne_zero (z : u ≠ 0) : intEmb u ≠ 0 := (map_ne_zero_iff _ injective_intEmb).2 z

theorem mu_pow_ne_zero (k : ℕ) : intEmb auxMu ^ k ≠ 0 := pow_ne_zero _ (intEmb_ne_zero auxMu_ne_zero)

theorem monom_smul (α m) (u : FldInt) (t) : monom α m (u • t) = intEmb u ^ (m.1 + m.2) * monom α m t := by
  simp only [monom, Pi.smul_apply, smul_eq_mul, map_mul, mul_left_comm α, ← mul_sub, mul_pow]; ring

theorem mem_polys : f ∈ polys α S W ↔ ∃ c : ℕ × ℕ → Qbar, ∀ t, f t = ∑ m ∈ triangle S W, c m * monom α m t := by
  simp only [polys_def, Submodule.mem_span_image_finset_iff_exists_fun', funext_iff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eq_comm]

theorem eq_of_smul (z : u ≠ 0) (a : f ∈ polys α S W) (b : g ∈ polys α S W) (h : ∀ t, f (u • t) = g (u • t)) : f = g := by
  obtain ⟨c, e⟩ := mem_polys.1 (sub_mem a b)
  have := linearIndependent_iff'.1 (independent_monom α) (triangle S W) (fun m => c m * intEmb u ^ (m.1 + m.2)) (funext fun t => by
    simpa only [Pi.sub_apply, h, sub_self, monom_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, Pi.zero_apply] using (e (u • t)).symm)
  exact funext fun t => sub_eq_zero.1 ((e t).trans (sum_eq_zero fun m k => mul_eq_zero_of_left (by simpa [intEmb_ne_zero z] using this m k) _))

theorem exists_smul (z : u ≠ 0) (a : f ∈ polys α S W) : ∃ g ∈ polys α S W, ∀ t, g (u • t) = f t :=
  let ⟨c, e⟩ := mem_polys.1 a
  ⟨_, mem_polys.2 ⟨fun m => c m / intEmb u ^ (m.1 + m.2), fun _ => rfl⟩, fun t => by
    simp only [e, monom_smul, ← mul_assoc _ (intEmb u ^ _), div_mul_cancel₀ _ (pow_ne_zero _ (intEmb_ne_zero z))]⟩

theorem polys_basis (s : 0 < S) (w : 0 < W) (l : W ≤ S ∨ A 1 0 = 0)
    (e : S ≤ W ∨ (intEmb (A 1 0) * α + intEmb (A 1 1)) * α' = intEmb (A 0 0) * α + intEmb (A 0 1)) (h : f ∈ polys α' S W) : (fun t => f (A *ᵥ t)) ∈ polys α S W := by
  rw [polys_eq s w] at h ⊢
  have k {f d d'} (c : Qbar) (h : f ∈ graded α S W d) (l : d ≤ d' ∨ c = 0) : c • f ∈ graded α S W d' :=
    l.elim (fun l => Submodule.smul_mem _ _ (graded.mono h l)) fun e => by simp [e]
  refine graded.comp (A *ᵥ ·) ?_ ?_ h
  · convert add_mem (k (intEmb (A 0 0) - α' * intEmb (A 1 0)) graded.fst (.inl le_rfl))
      (k _ graded.snd (e.imp (one_div_le_one_div_of_le s) fun e => sub_eq_zero.2 e.symm)) using 1
    ext t; simp [mulVec, dotProduct]; ring
  · convert add_mem (k (intEmb (A 1 0)) graded.fst (l.imp (one_div_le_one_div_of_le w) fun e => by simp [e]))
      (k (intEmb (A 1 0) * α + intEmb (A 1 1)) graded.snd (.inl le_rfl)) using 1
    ext t; simp [mulVec, dotProduct]; ring

theorem _root_.RankTwoForms.Planes.Board.Weights.polys {P Q : Board} (k : P.Weights Q A) {N : ℝ} (p : 0 < N) (h : f ∈ polys Q.α (Q.s * N) (Q.w * N)) :
    (fun t => f (A *ᵥ t)) ∈ polys P.α (P.s * N) (P.w * N) := by
  have s := mul_pos P.s.pos p; have w := mul_pos P.w.pos p
  obtain ⟨a, b, l, e⟩ | ⟨a, b, x, y, c, d⟩ | ⟨a, b, l, e⟩ := k <;> rw [← a, ← b] at h
  · exact polys_basis s w (l.imp_left fun l => by gcongr ?_ * _) (.inr e) h
  · rw [y, polys_eq w s] at h; rw [x, polys_eq s w]
    refine graded.comp (A *ᵥ ·) ?_ ?_ h
    · convert Submodule.smul_mem _ (intEmb (A 0 1)) graded.snd using 1; ext; simp [mulVec, dotProduct, c]
    · convert Submodule.smul_mem _ (intEmb (A 1 0)) graded.fst using 1; ext; simp [mulVec, dotProduct, d]
  · exact polys_basis s w (.inr e) (.inl (by gcongr ?_ * _)) h

theorem _root_.RankTwoForms.Planes.Board.Weights.symm {P Q : Board} (k : P.Weights Q A) (z : A.det ≠ 0) (e : A * C = u • 1) : Q.Weights P C := by
  replace e : A.det • C = u • !![A 1 1, -A 0 1; -A 1 0, A 0 0] := by
    rw [← adjugate_fin_two]; simpa [← mul_assoc, adjugate_mul] using congr(A.adjugate * $e)
  have zero (i j) := congr($e i j)
  simp [Fin.forall_fin_two] at zero
  obtain ⟨a, b, l, h⟩ | ⟨a, b, x, y, c, d⟩ | ⟨a, b, l, h⟩ := k
  · refine .basis a.symm b.symm (l.imp (a ▸ b ▸ ·) fun h => by simpa [h, z] using zero.2.1) (mul_left_cancel₀ (intEmb_ne_zero z) ?_)
    simp only [← injective_intEmb.eq_iff, map_mul, map_neg] at zero
    linear_combination Q.α * P.α * zero.2.1 + P.α * zero.2.2 - Q.α * zero.1.1 - zero.1.2 - intEmb u * h
  · exact .mirror b.symm a.symm y x (by simpa [d, z] using zero.1.1) (by simpa [c, z] using zero.2.2)
  · exact .flat a.symm b.symm (a ▸ b ▸ l) (by simpa [h, z] using zero.2.1)

theorem IsInt.on (h : IsInt K α S W f) (l : fldRange ≤ K) : IsIntOn Λ K α S W f := ⟨l, ⟨0, by simpa⟩, fun t _ => (h.2 t).2⟩

namespace IsIntOn

theorem poly (h : IsIntOn Λ K α S W f) : f ∈ polys α S W := h.2.elim fun k h => (Submodule.smul_mem_iff _ (mu_pow_ne_zero k)).1 h.1

theorem field (h : IsIntOn Λ K α S W f) (t) : f t ∈ K := h.2.elim fun k a =>
  mul_div_cancel_left₀ (f t) (mu_pow_ne_zero k) ▸ K.div_mem (a.2 t).1 (K.pow_mem (intEmb_mem h.1 _).1 k)

theorem mem (h : IsIntOn Λ K α S W f) {t} (m : t ∈ Λ) : f t ∈ subfieldIntegers₃ K := ⟨h.field t, h.3 t m⟩

theorem add (h : IsIntOn Λ K α S W f) (k : IsIntOn Λ K α S W g) : IsIntOn Λ K α S W (f + g) :=
  let ⟨i, a⟩ := h.2; let ⟨j, b⟩ := k.2; have m := pow_mem (intEmb_mem h.1 auxMu)
  ⟨h.1, ⟨i + j, by convert (a.smul (m j)).add (b.smul (m i)) using 1; module⟩, fun t m => (h.3 t m).add (k.3 t m)⟩

theorem smul (h : IsIntOn Λ K α S W f) (c : x ∈ subfieldIntegers₃ K) : IsIntOn Λ K α S W (x • f) :=
  ⟨h.1, h.2.imp fun _ a => smul_comm x (_ : Qbar) f ▸ a.smul c, fun t m => IsIntegral.mul c.2 (h.3 t m)⟩

theorem sub (h : IsIntOn Λ K α S W f) (k : IsIntOn Λ K α S W g) : IsIntOn Λ K α S W (f - g) := by
  simpa [sub_eq_add_neg] using h.add (k.smul (neg_mem (one_mem _)))

theorem of_poly (h : IsIntOn Λ K α S W f) (p : f ∈ polys α' S' W') : IsIntOn Λ K α' S' W' f :=
  ⟨h.1, h.2.imp fun _ a => a.of_poly (Submodule.smul_mem _ _ p), h.3⟩

theorem mono (h : IsIntOn Λ K α S W f) (s : 0 < S) (w : 0 < W) (a : S ≤ S') (b : W ≤ W') : IsIntOn Λ K α S' W' f := h.of_poly (polys_mono s w a b h.poly)

theorem enlarge (h : IsIntOn Λ K α S W f) (l : K ≤ K') : IsIntOn Λ K' α S W f := ⟨h.1.trans l, h.2.imp fun _ a => a.of_le l, h.3⟩

theorem rescale (h : IsIntOn Λ K α S W f) (s : 0 < S) (w : 0 < W) (u : FldInt) : IsIntOn Λ K α S W fun t => f (u • t) :=
  ⟨h.1, h.2.imp fun _ a => a.rescale s w u, fun _ m => h.3 _ (Λ.smul_mem u m)⟩

theorem top (h : IsIntOn ⊤ K α S W f) : IsInt K α S W f := by
  obtain ⟨k, i⟩ := h.2
  refine ⟨h.poly, fun _ => h.mem trivial, mem_mixed.2 fun 𝔭 n => ?_⟩
  have μ : auxMu ∉ 𝔭.asIdeal := fun μ => n <| by
    obtain ⟨c, -, L⟩ := 𝔭.isPrime.prod_le.1 (datum.span_mu.ge.trans ((Ideal.span_singleton_le_iff_mem _).2 μ))
    rw [← IsDedekindDomain.HeightOneSpectrum.ext ((datum.aux c).isMaximal.eq_of_le 𝔭.isPrime.ne_top L)]
    exact SplitPrime.exists_ideal_eq (datum.aux_prime c) (datum.aux_unramified c)
  rw [← inv_smul_smul₀ (mu_pow_ne_zero k) f]
  exact Subring.mul_mem _ (polyRing.const ⟨_, 𝔭.asIdeal.primeCompl.pow_mem μ k, by rw [map_pow, mul_inv_cancel₀ (mu_pow_ne_zero k)]; exact isIntegral_one⟩) (mem_mixed.1 i.3 𝔭 n)

theorem approx (h : IsIntOn Λ K α S W f) (c : IsCoprime u auxMu) : ∃ g, IsInt K α S W g ∧ ∀ t ∈ Λ, IsIntegral ℤ ((f t - g t) / intEmb u) := by
  obtain ⟨k, i⟩ := h.2
  obtain ⟨a, b, e⟩ := c.pow_right (n := k)
  refine ⟨_, i.smul (intEmb_mem h.1 b), fun t m => ?_⟩
  obtain z | z := eq_or_ne (intEmb u) 0
  · simp [z, isIntegral_zero]
  replace e := congrArg intEmb e
  convert (integral_map intEmb a).mul (h.3 t m) using 1
  simp [div_eq_iff z] at e ⊢; linear_combination -f t * e

theorem exists_isIntOn_smul_eq_pow_mul (h : IsIntOn Λ K α S W f) (s : 0 < S) (w : 0 < W) (u : FldInt) : ∃ (k : ℕ) (g : _), IsIntOn Λ K α S W g ∧ ∀ t, g (u • t) = intEmb u ^ k * f t := by
  obtain ⟨c, e⟩ := mem_polys.1 h.poly
  have o := pow_mem (intEmb_mem h.1 u)
  generalize triangle S W = T at e
  induction T using Finset.cons_induction generalizing f c with
  | empty => exact ⟨0, f, h, by simp [e]⟩
  | cons m T _ ih =>
    obtain ⟨k, g, i, E⟩ := ih ((h.rescale s w u).sub (h.smul (o (m.1 + m.2)))) (fun n => c n * (intEmb u ^ (n.1 + n.2) - intEmb u ^ (m.1 + m.2))) fun t => by
      rw [Pi.sub_apply, Pi.smul_apply, e, e, smul_sum, ← sum_sub_distrib, sum_cons, monom_smul, smul_eq_mul, mul_left_comm (c m), sub_self, zero_add]
      exact sum_congr rfl fun n _ => by rw [monom_smul, smul_eq_mul]; ring
    exact ⟨k + (m.1 + m.2), _, (h.smul (o k)).sub i, fun t => by simp only [Pi.sub_apply, Pi.smul_apply, E, smul_eq_mul]; ring⟩

theorem transport (h : IsIntOn Λ K α S W f) (s : 0 < S) (w : 0 < W) {k : ℕ} (p : ∀ f ∈ polys α S W, (fun t => f (C *ᵥ t)) ∈ polys α' S' W')
    (m : ∀ t ∈ Λ', ∃ a ∈ Λ, C *ᵥ t = auxMu ^ k • a) : ∃ g, IsIntOn Λ' K α' S' W' g ∧ ∀ t a, C *ᵥ t = auxMu ^ k • a → g t = f a := by
  obtain ⟨n, g, ⟨-, ⟨j, i⟩, -⟩, e⟩ := h.exists_isIntOn_smul_eq_pow_mul s w (auxMu ^ k)
  have E t a (c : C *ᵥ t = auxMu ^ k • a) : g (C *ᵥ t) / intEmb auxMu ^ (k * n) = f a := by
    rw [c, e, map_pow, ← pow_mul, mul_div_cancel_left₀ _ (mu_pow_ne_zero _)]
  refine ⟨_, ⟨h.1, ⟨j + k * n, ?_⟩, fun t k => let ⟨a, k, c⟩ := m t k; E t a c ▸ h.3 a k⟩, E⟩
  convert i.mulVec C (p _ i.1) using 2 with t
  simp only [Pi.smul_apply, smul_eq_mul, pow_add, mul_assoc, mul_div_cancel₀ _ (mu_pow_ne_zero _)]

end IsIntOn
end RankTwoForms.Planes.Pascal
