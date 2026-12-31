import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Basic

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open ShtukaTheory.Abelian MvPolynomial Pre
open AppellHumbert₂ (E Period)

namespace HasDoublingAux
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {n g : ℕ} {M : Pre R n} (s : M.Setup g)

theorem eval₂_smul_homog {ι : Type} [Fintype ι] {F : MvPolynomial ι R} {e : ℕ} (he : F.IsHomogeneous e) (φ : R →+* S) (c : S)
    (p : ι → S) : eval₂ φ (c • p) F = c ^ e * eval₂ φ p F := by
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : ∑ i, d i = e := by
    rw [← he (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd']
  ring

theorem map_Y {φ : R →+* S} {χ : R →+* T} {α : S →+* T} (h : α.comp φ = χ) (p : V n S) (i) :
    α (s.Y φ p i) = s.Y χ (α ∘ p) i := by
  rcases i with _ | i
  · exact map_lin h _ _
  · refine Fin.cases (map_lin h _ _) (fun k => ?_) i
    show α (p k - φ (s.o k) * lin φ s.σ p) = α (p k) - χ (s.o k) * lin χ s.σ (α ∘ p)
    rw [map_sub, map_mul, map_lin h, ← h]
    rfl

theorem Y_smul (φ : R →+* S) (c : S) (p : V n S) (i) : s.Y φ (c • p) i = c * s.Y φ p i := by
  rcases i with _ | i
  · exact lin_smul _ _ _ _
  · refine Fin.cases (lin_smul _ _ _ _) (fun k => ?_) i
    show c * p k - φ (s.o k) * lin φ s.σ (c • p) = c * (p k - φ (s.o k) * lin φ s.σ p)
    rw [lin_smul]
    ring

theorem Y_homog {ι : Type} {p : V n (MvPolynomial ι R)} {e : ℕ} (h : ∀ k, (p k).IsHomogeneous e) (i) :
    (s.Y C p i).IsHomogeneous e := by
  have hl : ∀ l, (lin C l p).IsHomogeneous e := fun l => IsHomogeneous.sum _ _ _ fun k _ => (h k).C_mul _
  rcases i with _ | i
  · exact hl _
  · exact Fin.cases (hl _) (fun k => (h k).sub ((hl _).C_mul _)) i

def coord (φ : R →+* S) (y : Option (Fin (n + 1 + 1)) → S) : V n S := fun k => y (some k.succ) + φ (s.o k) * y none

theorem coord_Y (φ : R →+* S) (p : V n S) : coord s φ (s.Y φ p) = p := funext fun _ => sub_add_cancel _ _

theorem coord_homog (k) : (coord s C (X : _ → MvPolynomial _ R) k).IsHomogeneous 1 :=
  (isHomogeneous_X _ _).add ((isHomogeneous_X _ _).C_mul _)

def inY (F : MvPolynomial (Fin (n + 1)) R) : MvPolynomial (Option (Fin (n + 1 + 1))) R := eval₂ C (coord s C X) F

theorem isHomogeneous_inY {F : MvPolynomial (Fin (n + 1)) R} {e : ℕ} (h : F.IsHomogeneous e) : (inY s F).IsHomogeneous e := by
  simpa [inY] using h.eval₂ C (coord s C X) (fun r => isHomogeneous_C _ r) (coord_homog s)

theorem eval₂_inY (φ : R →+* S) (y) (F : MvPolynomial (Fin (n + 1)) R) : eval₂ φ y (inY s F) = eval₂ φ (coord s φ y) F := by
  have := eval₂_comp_left (eval₂Hom φ y) C (coord s C X) F
  rw [coe_eval₂Hom] at this
  rw [inY, this]
  congr 1
  · ext r; simp
  · funext k; simp [coord]

theorem eval₂_Y {ι : Type} (φ : R →+* S) (y : ι → S) (p : V n (MvPolynomial ι R)) (i) :
    eval₂ φ y (s.Y C p i) = s.Y φ (fun k => eval₂ φ y (p k)) i :=
  map_Y s (α := eval₂Hom φ y) (by ext r; simp) p i

end HasDoublingAux
open HasDoublingAux

theorem hasDoubling_of {R : Type} [CommRing R] {n g : ℕ} {M : Pre R n} (hM : M.IsModel g) (hN : HomogeneousNullstellensatzInFamily) (hF : MulForms M g) :
    HasDoubling M g := by
  intro s Ω u φ₀ hn
  obtain ⟨f₁, Q, hf₁, hQ, H⟩ := hF s Ω u φ₀ 2 two_pos hn
  choose d hd using hM.homog
  let F : Option (Fin (n + 1 + 1)) ⊕ Option (Fin (n + 1 + 1)) ⊕ Fin M.k → MvPolynomial (Option (Fin (n + 1 + 1))) R :=
    Sum.elim (fun i => inY s (s.Y C Q i)) (Sum.elim (fun i => X i - inY s (s.Y C X i)) fun a => inY s (M.G a))
  let e : Option (Fin (n + 1 + 1)) ⊕ Option (Fin (n + 1 + 1)) ⊕ Fin M.k → ℕ := Sum.elim (fun _ => 4) (Sum.elim (fun _ => 1) d)
  have he : ∀ a, (F a).IsHomogeneous (e a) := by
    rintro (i | i | a)
    · exact isHomogeneous_inY s (Y_homog s hQ i)
    · exact (isHomogeneous_X _ _).sub (isHomogeneous_inY s (Y_homog s (isHomogeneous_X R) i))
    · exact isHomogeneous_inY s (hd a)
  have F1 : ∀ (φ : R →+* ℂ) y i, eval₂ φ y (F (.inl i)) = s.Y φ (fun k => eval₂ φ (coord s φ y) (Q k)) i := fun φ y i =>
    (eval₂_inY s φ y _).trans (eval₂_Y s φ _ Q i)
  have F2 : ∀ (φ : R →+* ℂ) y i, eval₂ φ y (F (.inr (.inl i))) = y i - s.Y φ (coord s φ y) i := fun φ y i => by
    show eval₂ φ y (X i - inY s (s.Y C X i)) = _
    simp only [eval₂_sub, eval₂_X, eval₂_inY, eval₂_Y]
  have F3 : ∀ (φ : R →+* ℂ) y a, eval₂ φ y (F (.inr (.inr a))) = eval₂ φ (coord s φ y) (M.G a) := fun φ y a =>
    eval₂_inY s φ y _
  obtain ⟨f₂, m, hf₂, hm⟩ := hN.near φ₀ F (fun a => ⟨_, he a⟩) (by
    intro y hy
    by_contra h
    push Not at h
    have hp : ∃ k, coord s φ₀ y k ≠ 0 := by
      by_contra h0
      push Not at h0
      refine hy (funext fun i => ?_)
      have := h (.inr (.inl i))
      rwa [F2, show coord s φ₀ y = (0 : ℂ) • coord s φ₀ y from funext fun k => by simp [h0], Y_smul, zero_mul, sub_zero] at this
    obtain ⟨k, hk⟩ := hp
    obtain ⟨P, hP⟩ := hM.exists_has φ₀ (p := coord s φ₀ y)
      (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨k, rfl⟩) hk.isUnit) fun a => (F3 φ₀ y a).symm.trans (h _)
    obtain ⟨z, rfl⟩ := (u φ₀).surj P
    obtain ⟨c, hc⟩ := (hM.has_iff ((u φ₀).has z) hP).1 rfl
    have h1 : ∀ k, eval₂ φ₀ (coord s φ₀ y) (Q k) = 0 := fun k => by
      refine (congrFun (coord_Y s φ₀ fun k => eval₂ φ₀ (coord s φ₀ y) (Q k)) k).symm.trans ?_
      rw [coord, ← F1, ← F1, h, h, mul_zero, add_zero]
    have h2 : ∀ k, (u φ₀).θ k (2 • z) = 0 := fun k => by
      have := h1 k
      rw [hc, Units.smul_def, eval₂_smul_homog (hQ k), ← H φ₀ hf₁] at this
      simpa [hf₁] using this
    have := (hM.has_on ((u φ₀).has (2 • z))).1
    rw [Ideal.span_eq_bot.2 (by rintro _ ⟨i, rfl⟩; exact h2 i)] at this
    exact bot_ne_top this)
  choose c hc hc' using fun i => hN.coeff F e (C f₂ * X i ^ (m + 4)) (m + 4) he (isHomogeneous_C_mul_X_pow f₂ i _)
    (by rw [pow_add, ← mul_assoc]; exact Ideal.mul_mem_right _ _ (hm i))
  refine ⟨f₁ * f₂, by simp [hf₁, hf₂], m, fun i => C f₂ * F (.inl i), fun i k => C (f₁ * f₁) * c i (.inl k),
    fun i => (he (.inl i)).C_mul _, fun i k => (hc i (.inl k)).1.C_mul _, fun φ hφ i z => ?_⟩
  intro Θ
  rw [map_mul, mul_ne_zero_iff] at hφ
  have hΘ : coord s φ (Θ z) = ((u φ).θ · z) := coord_Y s φ _
  have G1 : ∀ k, eval₂ φ (Θ z) (F (.inl k)) = φ f₁ * Θ (2 • z) k := fun k => by
    rw [F1, hΘ, ← Y_smul]
    congr 1
    exact funext fun j => (H φ hφ.1 j z).symm
  have G2 : ∀ a, eval₂ φ (Θ z) (F (.inr a)) = 0 := by
    rintro (k | a)
    · rw [F2, hΘ, sub_self]
    · rw [F3, hΘ]
      exact (hM.has_on ((u φ).has z)).2 a
  constructor
  · rw [eval₂_mul, eval₂_C, G1, map_mul]
    ring
  · have := congrArg (eval₂ φ (Θ z)) (hc' i)
    rw [Finsupp.sum_fintype _ _ (by simp), eval₂_sum, Fintype.sum_sum_type] at this
    simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, G1, G2, mul_zero, Finset.sum_const_zero, add_zero] at this
    rw [map_mul, mul_assoc, this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval₂_mul, eval₂_C, map_mul]
    ring

end AbelianMotives.ClassicalResults₂.Cv
