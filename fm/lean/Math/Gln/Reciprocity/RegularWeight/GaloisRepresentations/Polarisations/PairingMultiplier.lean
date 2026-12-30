import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Semisimple.StableSubspaces
section
open scoped Matrix Kronecker
open DworkFamily.St
noncomputable section
namespace RegularReciprocity
open St
namespace SchurPolarization
variable {p n : ℕ} [Fact p.Prime]

theorem cc_sq (hcm : FCm) {c : AbsGaloisRat} (h : IsComplexConjugationElement c) : c * c = 1 := (hcm.2.1 c h).1

theorem fin_of_nice {F : Fld} (h : Nice F) : IsFiniteOverRat F := by
  obtain ⟨_, _⟩ := h
  infer_instance

theorem cc_conj (hcm : FCm) {F : Fld} (hN : Nice F) {c : AbsGaloisRat} (h : IsComplexConjugationElement c) : ∀ g ∈ Gal F, c * g * c ∈ Gal F := by
  have hm := (((hcm.2.2.2.2 F (fin_of_nice hN)).2.2.2 hN).2 c h).1
  intro g hg
  rw [hm]
  have hci : c⁻¹ = c := inv_eq_of_mul_eq_one_right (cc_sq hcm h)
  rw [hci, show c * (c * g * c) * c = (c * c) * g * (c * c) by simp only [mul_assoc], cc_sq hcm h, one_mul, mul_one]
  exact hg

theorem cc_pair (hcm : FCm) {F : Fld} (hN : Nice F) {c c' : AbsGaloisRat} (h : IsComplexConjugationElement c) (h' : IsComplexConjugationElement c') : c * c' ∈ Gal F :=
  ((hcm.2.2.2.2 F (fin_of_nice hN)).1.mp hN) c c' h h'

theorem mem_gal_or_conj_mul_mem_gal_of_nice (hcm : FCm) {F : Fld} (hN : Nice F) {c : AbsGaloisRat} (h : IsComplexConjugationElement c) :
    ∀ g ∈ GalP F, g ∈ Gal F ∨ c * g ∈ Gal F :=
  (((hcm.2.2.2.2 F (fin_of_nice hN)).2.2.2 hN).2 c h).2

theorem chi_one {F : Fld} {ρ : Rep p n} {c : AbsGaloisRat} {χ : AbsGaloisRat → Ql p} {X : GL (Fin n) (Ql p)} (hn : 0 < n)
    (hρ : IsRep F ρ) (hc : c * c = 1) (hcF : ∀ g ∈ Gal F, c * g * c ∈ Gal F) (hE : PEq F ρ c χ X.val) : χ 1 = 1 := by
  have h := chi_mul hn hρ hc hcF hE (Gal F).one_mem (Gal F).one_mem
  rw [mul_one] at h
  have h0 := chi_ne hn hE (Gal F).one_mem
  exact (mul_eq_left₀ h0).mp h.symm



theorem clause1 (hcm : FCm) {F : Fld} {ρ : Rep p n} (hN : Nice F) (hn : 0 < n) (hρ : IsRep F ρ) (hi : Irr F ρ)
    (hP : Pol F ρ) :
    ∃ χ : AbsGaloisRat → (Ql p)ˣ, (∀ a ∈ GalP F, ∀ b ∈ GalP F, χ (a * b) = χ a * χ b) ∧ (∀ c c', IsComplexConjugationElement c → IsComplexConjugationElement c' → χ c = χ c') ∧
    IsRep F (chRep χ) ∧ ∀ c, IsComplexConjugationElement c → (∃ X : GL (Fin n) (Ql p), X.valᵀ = X.val ∧
      ∀ g ∈ Gal F, (ρ g).valᵀ * X.val * (ρ (c * g * c)).val = (χ g : Ql p) • X.val) ∧
      ∀ τ, IsTens (Gal F) ρ (conjugateRep c ρ) τ → ∃ (τ' : Rep p (n * n - 1)), IsSum (I := Bool) (d := fun b => cond b 1 (n * n - 1))
        (Gal F) τ fun b => match b with | true => chRep χ | false => τ' := by
  classical
  obtain ⟨χ0, hX⟩ := hP
  obtain ⟨c0, hc0⟩ := hcm.1
  choose! Xf hXs hXE using hX
  have hsq := fun c (h : IsComplexConjugationElement c) => cc_sq hcm h
  have hcj := fun c (h : IsComplexConjugationElement c) => cc_conj hcm hN h
  have hE : ∀ c, IsComplexConjugationElement c → PEq F ρ c χ0 (Xf c).val := hXE
  have hc0i : c0 * c0 = 1 := hsq c0 hc0
  have hmul : ∀ a ∈ Gal F, ∀ b ∈ Gal F, χ0 (a * b) = χ0 a * χ0 b := fun a ha b hb =>
    chi_mul hn hρ hc0i (hcj c0 hc0) (hE c0 hc0) ha hb
  have hcgc : ∀ g ∈ Gal F, χ0 (c0 * g * c0) = χ0 g := fun g hg =>
    multiplier_conj_eq hn hc0i (hcj c0 hc0) (hXs c0 hc0) (hE c0 hc0) hg
  have hne : ∀ g ∈ Gal F, χ0 g ≠ 0 := fun g hg => chi_ne hn (hE c0 hc0) hg
  have hcr : ∀ c c', IsComplexConjugationElement c → IsComplexConjugationElement c' → χ0 (c' * c) = 1 := fun c c' h h' =>
    chi_cross hn hi hρ (hsq c h) (hsq c' h') (hcj c h) (cc_pair hcm hN h' h) (cc_pair hcm hN h h') (hXs c h)
      (hXs c' h') (hE c h) (hE c' h')
  set χu : AbsGaloisRat → (Ql p)ˣ := fun g => if h : χ0 g = 0 then 1 else Units.mk0 (χ0 g) h with hχu
  have hu : ∀ g ∈ Gal F, (χu g : Ql p) = χ0 g := fun g hg => by
    simp only [χu, dif_neg (hne g hg), Units.val_mk0]
  set χ : AbsGaloisRat → (Ql p)ˣ := fun g => if g ∈ Gal F then χu g else χu (c0 * g) with hχ
  have hv1 : ∀ g ∈ Gal F, (χ g : Ql p) = χ0 g := fun g hg => by
    simp only [χ, if_pos hg]; exact hu g hg
  have hv2 : ∀ g, g ∉ Gal F → c0 * g ∈ Gal F → (χ g : Ql p) = χ0 (c0 * g) := fun g hg hg' => by
    simp only [χ, if_neg hg]; exact hu _ hg'
  have hmP : ∀ a ∈ GalP F, ∀ b ∈ GalP F, χ (a * b) = χ a * χ b := by
    intro a ha b hb
    apply Units.ext
    rw [Units.val_mul]
    by_cases ha1 : a ∈ Gal F <;> by_cases hb1 : b ∈ Gal F
    · rw [hv1 _ ((Gal F).mul_mem ha1 hb1), hv1 a ha1, hv1 b hb1, hmul a ha1 b hb1]
    · have hb2 := (mem_gal_or_conj_mul_mem_gal_of_nice hcm hN hc0 b hb).resolve_left hb1
      have hab : a * b ∉ Gal F := fun h => hb1 (by
        rw [show b = a⁻¹ * (a * b) by group]; exact (Gal F).mul_mem ((Gal F).inv_mem ha1) h)
      have he : c0 * (a * b) = (c0 * a * c0) * (c0 * b) := by
        rw [show (c0 * a * c0) * (c0 * b) = c0 * a * (c0 * c0) * b by simp only [mul_assoc], hc0i, mul_one, mul_assoc]
      have hab' : c0 * (a * b) ∈ Gal F := by rw [he]; exact (Gal F).mul_mem (hcj c0 hc0 a ha1) hb2
      rw [hv2 _ hab hab', he, hmul _ (hcj c0 hc0 a ha1) _ hb2, hcgc a ha1, hv1 a ha1, hv2 b hb1 hb2]
    · have ha2 := (mem_gal_or_conj_mul_mem_gal_of_nice hcm hN hc0 a ha).resolve_left ha1
      have hab : a * b ∉ Gal F := fun h => ha1 (by
        rw [show a = (a * b) * b⁻¹ by group]; exact (Gal F).mul_mem h ((Gal F).inv_mem hb1))
      have hab' : c0 * (a * b) ∈ Gal F := by rw [← mul_assoc]; exact (Gal F).mul_mem ha2 hb1
      rw [hv2 _ hab hab', ← mul_assoc, hmul _ ha2 _ hb1, hv2 a ha1 ha2, hv1 b hb1]
    · have ha2 := (mem_gal_or_conj_mul_mem_gal_of_nice hcm hN hc0 a ha).resolve_left ha1
      have hb2 := (mem_gal_or_conj_mul_mem_gal_of_nice hcm hN hc0 b hb).resolve_left hb1
      have he : a * b = (c0 * (c0 * a) * c0) * (c0 * b) := by
        rw [show (c0 * (c0 * a) * c0) * (c0 * b) = (c0 * c0) * a * (c0 * c0) * b by simp only [mul_assoc], hc0i,
          one_mul, mul_one]
      have hab : a * b ∈ Gal F := by rw [he]; exact (Gal F).mul_mem (hcj c0 hc0 _ ha2) hb2
      rw [hv1 _ hab, he, hmul _ (hcj c0 hc0 _ ha2) _ hb2, hcgc _ ha2, hv2 a ha1 ha2, hv2 b hb1 hb2]
  refine ⟨χ, hmP, fun c c' h h' => ?_, ⟨fun a ha b hb => ?_, ?_⟩, fun c h =>
    ⟨⟨Xf c, hXs c h, fun g hg => by rw [hv1 g hg]; exact hE c h g hg⟩,
      fun τ hτ => tens_split (X := Xf c) hn (hsq c h) (fun g hg => by
        show _ = (χ g : Ql p) • _
        rw [hv1 g hg]; exact hE c h g hg) τ hτ⟩⟩
  · apply Units.ext
    by_cases hcF : c ∈ Gal F
    · have hc'F : c' ∈ Gal F := by
        rw [show c' = c * (c * c') by rw [← mul_assoc, hsq c h, one_mul]]
        exact (Gal F).mul_mem hcF (cc_pair hcm hN h h')
      rw [hv1 c hcF, hv1 c' hc'F]
      have e1 : χ0 c' * χ0 c = χ0 c' * χ0 c' := by
        rw [← hmul c' hc'F c hcF, hcr c c' h h', ← hmul c' hc'F c' hc'F, hsq c' h',
          chi_one hn hρ hc0i (hcj c0 hc0) (hE c0 hc0)]
      exact mul_left_cancel₀ (hne c' hc'F) e1
    · have hc'F : c' ∉ Gal F := fun h2 => hcF (by
        rw [show c = (c * c') * c' by rw [mul_assoc, hsq c' h', mul_one]]
        exact (Gal F).mul_mem (cc_pair hcm hN h h') h2)
      rw [hv2 c hcF (cc_pair hcm hN hc0 h), hv2 c' hc'F (cc_pair hcm hN hc0 h'), hcr c c0 h hc0, hcr c' c0 h' hc0]
  · simp only [chRep]
    rw [hmP a (le_sup_left (b := Subgroup.closure {c | IsComplexConjugationElement c}) ha) b (le_sup_left (b := Subgroup.closure {c | IsComplexConjugationElement c}) hb), map_mul]
  · have hcont := chi_cont hn hρ (hcj c0 hc0) (hE c0 hc0)
    refine (hcont.smul continuousOn_const (g := fun _ => (1 : Matrix (Fin 1) (Fin 1) (Ql p)))).congr fun g hg => ?_
    simp only [chRep]
    show _ = χ0 g • (1 : Matrix (Fin 1) (Fin 1) (Ql p))
    rw [← hv1 g hg]
    ext i j
    simp [Matrix.one_apply, Matrix.diagonal_apply]

end SchurPolarization
end RegularReciprocity
end
end
section
open scoped Matrix Kronecker
open DworkFamily.St
noncomputable section
namespace RegularReciprocity
open St
namespace PolarisationSign
open SchurPolarization
variable {p n : ℕ} [Fact p.Prime]

theorem exists_multiplier_of_pairing (hcm : FCm) {F : Fld} {ρ : Rep p n} (hN : Nice F) (hn : 0 < n) (hρ : IsRep F ρ) {χ0 : AbsGaloisRat → Ql p}
    (hcgc0 : ∀ c, IsComplexConjugationElement c → ∀ g ∈ Gal F, χ0 (c * g * c) = χ0 g) (hcr0 : ∀ c c', IsComplexConjugationElement c → IsComplexConjugationElement c' → χ0 (c * c') = 1)
    {c1 : AbsGaloisRat} (hc1 : IsComplexConjugationElement c1) (X1 : GL (Fin n) (Ql p)) (hX1 : PEq F ρ c1 χ0 X1.val) :
    ∃ χ : AbsGaloisRat → (Ql p)ˣ, (∀ a ∈ GalP F, ∀ b ∈ GalP F, χ (a * b) = χ a * χ b) ∧ (∀ c c', IsComplexConjugationElement c → IsComplexConjugationElement c' → χ c = χ c') ∧
    IsRep F (chRep χ) ∧ (∀ g ∈ Gal F, (χ g : Ql p) = χ0 g) ∧ ∀ c, IsComplexConjugationElement c → (∃ X : GL (Fin n) (Ql p),
      ∀ g ∈ Gal F, (ρ g).valᵀ * X.val * (ρ (c * g * c)).val = (χ g : Ql p) • X.val) ∧
      ∀ τ, IsTens (Gal F) ρ (conjugateRep c ρ) τ → ∃ (τ' : Rep p (n * n - 1)), IsSum (I := Bool) (d := fun b => cond b 1 (n * n - 1))
        (Gal F) τ fun b => match b with | true => chRep χ | false => τ' := by
  classical
  have hsq := fun c (h : IsComplexConjugationElement c) => cc_sq hcm h
  have hcj := fun c (h : IsComplexConjugationElement c) => cc_conj hcm hN h
  let Xf : AbsGaloisRat → GL (Fin n) (Ql p) := fun c => X1 * ρ (c1 * c)
  have hE : ∀ c, IsComplexConjugationElement c → PEq F ρ c χ0 (Xf c).val := by
    intro c h g hg
    have h1c : c1 * c ∈ Gal F := cc_pair hcm hN hc1 h
    have e : c1 * c * (c * g * c) = (c1 * g * c1) * (c1 * c) := by
      rw [show c1 * c * (c * g * c) = c1 * (c * c) * g * c by simp only [mul_assoc], hsq c h, mul_one,
        show (c1 * g * c1) * (c1 * c) = c1 * g * (c1 * c1) * c by simp only [mul_assoc], hsq c1 hc1, mul_one]
    have e2 : (ρ (c1 * c)).val * (ρ (c * g * c)).val = (ρ (c1 * g * c1)).val * (ρ (c1 * c)).val := by
      rw [← Units.val_mul, ← Units.val_mul, ← hρ.1 _ h1c _ (hcj c h g hg), ← hρ.1 _ (hcj c1 hc1 g hg) _ h1c, e]
    simp only [Xf, Units.val_mul]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, e2, ← Matrix.mul_assoc X1.val, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc (ρ g).valᵀ, hX1 g hg, Matrix.smul_mul]
  have hc0i : c1 * c1 = 1 := hsq c1 hc1
  have hmul : ∀ a ∈ Gal F, ∀ b ∈ Gal F, χ0 (a * b) = χ0 a * χ0 b := fun a ha b hb =>
    chi_mul hn hρ hc0i (hcj c1 hc1) (hE c1 hc1) ha hb
  have hcgc : ∀ g ∈ Gal F, χ0 (c1 * g * c1) = χ0 g := fun g hg =>
    hcgc0 c1 hc1 g hg
  have hne : ∀ g ∈ Gal F, χ0 g ≠ 0 := fun g hg => chi_ne hn (hE c1 hc1) hg
  have hcr : ∀ c c', IsComplexConjugationElement c → IsComplexConjugationElement c' → χ0 (c' * c) = 1 := fun c c' h h' =>
    hcr0 c' c h' h
  set χu : AbsGaloisRat → (Ql p)ˣ := fun g => if h : χ0 g = 0 then 1 else Units.mk0 (χ0 g) h with hχu
  have hu : ∀ g ∈ Gal F, (χu g : Ql p) = χ0 g := fun g hg => by
    simp only [χu, dif_neg (hne g hg), Units.val_mk0]
  set χ : AbsGaloisRat → (Ql p)ˣ := fun g => if g ∈ Gal F then χu g else χu (c1 * g) with hχ
  have hv1 : ∀ g ∈ Gal F, (χ g : Ql p) = χ0 g := fun g hg => by
    simp only [χ, if_pos hg]; exact hu g hg
  have hv2 : ∀ g, g ∉ Gal F → c1 * g ∈ Gal F → (χ g : Ql p) = χ0 (c1 * g) := fun g hg hg' => by
    simp only [χ, if_neg hg]; exact hu _ hg'
  have hmP : ∀ a ∈ GalP F, ∀ b ∈ GalP F, χ (a * b) = χ a * χ b := by
    intro a ha b hb
    apply Units.ext
    rw [Units.val_mul]
    by_cases ha1 : a ∈ Gal F <;> by_cases hb1 : b ∈ Gal F
    · rw [hv1 _ ((Gal F).mul_mem ha1 hb1), hv1 a ha1, hv1 b hb1, hmul a ha1 b hb1]
    · have hb2 := (mem_gal_or_conj_mul_mem_gal_of_nice hcm hN hc1 b hb).resolve_left hb1
      have hab : a * b ∉ Gal F := fun h => hb1 (by
        rw [show b = a⁻¹ * (a * b) by group]; exact (Gal F).mul_mem ((Gal F).inv_mem ha1) h)
      have he : c1 * (a * b) = (c1 * a * c1) * (c1 * b) := by
        rw [show (c1 * a * c1) * (c1 * b) = c1 * a * (c1 * c1) * b by simp only [mul_assoc], hc0i, mul_one, mul_assoc]
      have hab' : c1 * (a * b) ∈ Gal F := by rw [he]; exact (Gal F).mul_mem (hcj c1 hc1 a ha1) hb2
      rw [hv2 _ hab hab', he, hmul _ (hcj c1 hc1 a ha1) _ hb2, hcgc a ha1, hv1 a ha1, hv2 b hb1 hb2]
    · have ha2 := (mem_gal_or_conj_mul_mem_gal_of_nice hcm hN hc1 a ha).resolve_left ha1
      have hab : a * b ∉ Gal F := fun h => ha1 (by
        rw [show a = (a * b) * b⁻¹ by group]; exact (Gal F).mul_mem h ((Gal F).inv_mem hb1))
      have hab' : c1 * (a * b) ∈ Gal F := by rw [← mul_assoc]; exact (Gal F).mul_mem ha2 hb1
      rw [hv2 _ hab hab', ← mul_assoc, hmul _ ha2 _ hb1, hv2 a ha1 ha2, hv1 b hb1]
    · have ha2 := (mem_gal_or_conj_mul_mem_gal_of_nice hcm hN hc1 a ha).resolve_left ha1
      have hb2 := (mem_gal_or_conj_mul_mem_gal_of_nice hcm hN hc1 b hb).resolve_left hb1
      have he : a * b = (c1 * (c1 * a) * c1) * (c1 * b) := by
        rw [show (c1 * (c1 * a) * c1) * (c1 * b) = (c1 * c1) * a * (c1 * c1) * b by simp only [mul_assoc], hc0i,
          one_mul, mul_one]
      have hab : a * b ∈ Gal F := by rw [he]; exact (Gal F).mul_mem (hcj c1 hc1 _ ha2) hb2
      rw [hv1 _ hab, he, hmul _ (hcj c1 hc1 _ ha2) _ hb2, hcgc _ ha2, hv2 a ha1 ha2, hv2 b hb1 hb2]
  refine ⟨χ, hmP, fun c c' h h' => ?_, ⟨fun a ha b hb => ?_, ?_⟩, hv1, fun c h =>
    ⟨⟨Xf c, fun g hg => by rw [hv1 g hg]; exact hE c h g hg⟩,
      fun τ hτ => tens_split (X := Xf c) hn (hsq c h) (fun g hg => by
        show _ = (χ g : Ql p) • _
        rw [hv1 g hg]; exact hE c h g hg) τ hτ⟩⟩
  · apply Units.ext
    by_cases hcF : c ∈ Gal F
    · have hc'F : c' ∈ Gal F := by
        rw [show c' = c * (c * c') by rw [← mul_assoc, hsq c h, one_mul]]
        exact (Gal F).mul_mem hcF (cc_pair hcm hN h h')
      rw [hv1 c hcF, hv1 c' hc'F]
      have e1 : χ0 c' * χ0 c = χ0 c' * χ0 c' := by
        rw [← hmul c' hc'F c hcF, hcr c c' h h', ← hmul c' hc'F c' hc'F, hsq c' h',
          chi_one hn hρ hc0i (hcj c1 hc1) (hE c1 hc1)]
      exact mul_left_cancel₀ (hne c' hc'F) e1
    · have hc'F : c' ∉ Gal F := fun h2 => hcF (by
        rw [show c = (c * c') * c' by rw [mul_assoc, hsq c' h', mul_one]]
        exact (Gal F).mul_mem (cc_pair hcm hN h h') h2)
      rw [hv2 c hcF (cc_pair hcm hN hc1 h), hv2 c' hc'F (cc_pair hcm hN hc1 h'), hcr c c1 h hc1, hcr c' c1 h' hc1]
  · simp only [chRep]
    rw [hmP a (le_sup_left (b := Subgroup.closure {c | IsComplexConjugationElement c}) ha) b (le_sup_left (b := Subgroup.closure {c | IsComplexConjugationElement c}) hb), map_mul]
  · have hcont := chi_cont hn hρ (hcj c1 hc1) (hE c1 hc1)
    refine (hcont.smul continuousOn_const (g := fun _ => (1 : Matrix (Fin 1) (Fin 1) (Ql p)))).congr fun g hg => ?_
    simp only [chRep]
    show _ = χ0 g • (1 : Matrix (Fin 1) (Fin 1) (Ql p))
    rw [← hv1 g hg]
    ext i j
    simp [Matrix.one_apply, Matrix.diagonal_apply]

end PolarisationSign
end RegularReciprocity
end
end
