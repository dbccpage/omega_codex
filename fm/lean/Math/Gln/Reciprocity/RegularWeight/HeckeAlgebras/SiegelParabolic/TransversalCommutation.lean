import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.StandardFlag
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.ReductionSystems
section
open scoped Classical
noncomputable section
namespace UnitaryCusps
namespace TransversalOperatorCommutation
open UnitaryVanishing
variable {G : Type} [Group G]

def Stab (U : Subgroup G) (μ : G) : Prop := ∀ w ∈ U, μ * w * μ⁻¹ ∈ U

def IsConjTransversal (U : Subgroup G) (μ : G) {I : Type} (t : I → G) : Prop :=
  (∀ i, t i ∈ U) ∧ ∀ w ∈ U, ∃! i, μ⁻¹ * ((t i)⁻¹ * w) * μ ∈ U

theorem stab_mul {U : Subgroup G} {μ μ' : G} (h : Stab U μ) (h' : Stab U μ') : Stab U (μ * μ') := by
  intro w hw
  have := h _ (h' w hw)
  simpa [mul_assoc, mul_inv_rev] using this

theorem isConjTransversal_mul {U : Subgroup G} {μ μ' : G} {I I' : Type} {t : I → G} {t' : I' → G}
    (hs : Stab U μ) (hs' : Stab U μ') (ht : IsConjTransversal U μ t) (ht' : IsConjTransversal U μ' t') :
    IsConjTransversal U (μ * μ') (fun p : I × I' => t p.1 * (μ * t' p.2 * μ⁻¹)) := by
  refine ⟨fun p => U.mul_mem (ht.1 p.1) (hs _ (ht'.1 p.2)), fun w hw => ?_⟩
  obtain ⟨i, hi, hu⟩ := ht.2 w hw
  obtain ⟨i', hi', hu'⟩ := ht'.2 _ hi
  refine ⟨(i, i'), ?_, ?_⟩
  · have e : (μ * μ')⁻¹ * ((t i * (μ * t' i' * μ⁻¹))⁻¹ * w) * (μ * μ') =
        μ'⁻¹ * ((t' i')⁻¹ * (μ⁻¹ * ((t i)⁻¹ * w) * μ)) * μ' := by group
    simpa only [e] using hi'
  · rintro ⟨k, k'⟩ hk
    have e1 : μ⁻¹ * ((t k)⁻¹ * w) * μ = t' k' * (μ' * ((μ * μ')⁻¹ * ((t k * (μ * t' k' * μ⁻¹))⁻¹ * w) *
        (μ * μ')) * μ'⁻¹) := by group
    have hk1 : k = i := hu k (by show μ⁻¹ * ((t k)⁻¹ * w) * μ ∈ U; rw [e1]; exact U.mul_mem (ht'.1 k') (hs' _ hk))
    subst hk1
    have e2 : (μ * μ')⁻¹ * ((t k * (μ * t' k' * μ⁻¹))⁻¹ * w) * (μ * μ') =
        μ'⁻¹ * ((t' k')⁻¹ * (μ⁻¹ * ((t k)⁻¹ * w) * μ)) * μ' := by group
    have hk2 : k' = i' := hu' k' (by show μ'⁻¹ * ((t' k')⁻¹ * (μ⁻¹ * ((t k)⁻¹ * w) * μ)) * μ' ∈ U; rw [← e2]; exact hk)
    rw [hk2]

section sums
variable {A : Type} [AddCommGroup A]

theorem sum_eq_sum_of_isConjTransversal {H U : Subgroup G} (hU : U ≤ H) {f : G → A} (hf : IsRightInvariantUnder H f) {ν : G} {I J : Type}
    [Fintype I] [Fintype J] {t : I → G} {s : J → G} (ht : IsConjTransversal U ν t) (hs : IsConjTransversal U ν s) (x : G) :
    ∑ i, f (x * (t i * ν)) = ∑ j, f (x * (s j * ν)) := by
  have ex : ∀ i, ∃! j, ν⁻¹ * ((s j)⁻¹ * t i) * ν ∈ U := fun i => hs.2 _ (ht.1 i)
  let φ : I → J := fun i => (ex i).exists.choose
  have hφ : ∀ i, ν⁻¹ * ((s (φ i))⁻¹ * t i) * ν ∈ U := fun i => (ex i).exists.choose_spec
  have hφu : ∀ i j, ν⁻¹ * ((s j)⁻¹ * t i) * ν ∈ U → j = φ i := fun i j h => (ex i).unique h (hφ i)
  refine Fintype.sum_bijective φ ⟨fun i₁ i₂ h => ?_, fun j => ?_⟩ _ _ fun i => ?_
  · have h1 := hφ i₁
    have h2 := hφ i₂
    rw [h] at h1
    have h3 : ν⁻¹ * ((t i₁)⁻¹ * t i₂) * ν ∈ U := by
      have := U.mul_mem (U.inv_mem h1) h2
      have e : (ν⁻¹ * ((s (φ i₂))⁻¹ * t i₁) * ν)⁻¹ * (ν⁻¹ * ((s (φ i₂))⁻¹ * t i₂) * ν) =
        ν⁻¹ * ((t i₁)⁻¹ * t i₂) * ν := by group
      rwa [e] at this
    have h4 : ν⁻¹ * ((t i₂)⁻¹ * t i₂) * ν ∈ U := by simp
    exact ((ht.2 _ (ht.1 i₂)).unique h3 h4)
  · obtain ⟨i, hi, -⟩ := ht.2 _ (hs.1 j)
    refine ⟨i, (hφu i j ?_).symm⟩
    have := U.inv_mem hi
    have e : (ν⁻¹ * ((t i)⁻¹ * s j) * ν)⁻¹ = ν⁻¹ * ((s j)⁻¹ * t i) * ν := by group
    rwa [e] at this
  · have e : x * (t i * ν) = x * (s (φ i) * ν) * (ν⁻¹ * ((s (φ i))⁻¹ * t i) * ν) := by group
    rw [e, hf _ _ (hU (hφ i))]

end sums

section ops
variable {A : Type} [AddCommGroup A]

theorem rInv_dcOp_of_rInv {H : Subgroup G} {f : G → A} (hf : IsRightInvariantUnder H f) (g : G) : IsRightInvariantUnder H (doubleCosetOperator₄ H H g f) := by
  intro x k hk
  unfold doubleCosetOperator₄
  refine finsum_mem_eq_of_bijOn (fun c => (⟨k, hk⟩ : H) • c) ⟨?_, ?_, ?_⟩ ?_
  · rintro c ⟨h, rfl⟩
    exact ⟨⟨k, hk⟩ * h, mul_smul _ _ _⟩
  · intro c _ d _ e
    exact smul_left_cancel _ e
  · rintro d ⟨h, rfl⟩
    refine ⟨(⟨k, hk⟩ : H)⁻¹ • (h • (g : G ⧸ H)), ⟨(⟨k, hk⟩ : H)⁻¹ * h, mul_smul _ _ _⟩, ?_⟩
    simp only [smul_inv_smul]
  · intro c _
    show f (x * k * c.out) = f (x * ((⟨k, hk⟩ : H) • c).out)
    obtain ⟨h, hh⟩ : ∃ h : H, ((⟨k, hk⟩ : H) • c).out = k * c.out * h := by
      have e : (⟨k, hk⟩ : H) • c = ((k * c.out : G) : G ⧸ H) := by
        conv_lhs => rw [← QuotientGroup.out_eq' c]
        rfl
      rw [e]
      exact QuotientGroup.mk_out_eq_mul H (k * c.out)
    rw [hh, ← mul_assoc, ← mul_assoc, hf _ _ h.2, mul_assoc]

theorem comm_forms {H U : Subgroup G} (hU : U ≤ H) {M M' : Type} [Fintype M] [Fintype M'] {m : M → G}
    {m' : M' → G} {J : M → Type} [∀ a, Fintype (J a)] {J' : M' → Type} [∀ b, Fintype (J' b)]
    {t : ∀ a, J a → G} {t' : ∀ b, J' b → G} (hm : ∀ a, Stab U (m a)) (hm' : ∀ b, Stab U (m' b))
    (ht : ∀ a, IsConjTransversal U (m a) (t a)) (ht' : ∀ b, IsConjTransversal U (m' b) (t' b)) (hc : ∀ a b, m a * m' b = m' b * m a)
    {f : G → A} (hf : IsRightInvariantUnder H f) (x : G) :
    ∑ a, ∑ k, ∑ b, ∑ k', f (x * (t a k * m a) * (t' b k' * m' b)) =
      ∑ b, ∑ k', ∑ a, ∑ k, f (x * (t' b k' * m' b) * (t a k * m a)) := by
  have key : ∀ a b, ∑ k, ∑ k', f (x * (t a k * m a) * (t' b k' * m' b)) =
      ∑ k', ∑ k, f (x * (t' b k' * m' b) * (t a k * m a)) := by
    intro a b
    have L : ∑ k, ∑ k', f (x * (t a k * m a) * (t' b k' * m' b)) =
        ∑ p : J a × J' b, f (x * ((t a p.1 * (m a * t' b p.2 * (m a)⁻¹)) * (m a * m' b))) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
      congr 1; group
    have R : ∑ k', ∑ k, f (x * (t' b k' * m' b) * (t a k * m a)) =
        ∑ p : J' b × J a, f (x * ((t' b p.1 * (m' b * t a p.2 * (m' b)⁻¹)) * (m a * m' b))) := by
      rw [Fintype.sum_prod_type, hc a b]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
      congr 1; group
    have h2 := isConjTransversal_mul (hm' b) (hm a) (ht' b) (ht a)
    rw [← hc a b] at h2
    rw [L, R]
    exact sum_eq_sum_of_isConjTransversal hU hf (isConjTransversal_mul (hm a) (hm' b) (ht a) (ht' b)) h2 x
  calc ∑ a, ∑ k, ∑ b, ∑ k', f (x * (t a k * m a) * (t' b k' * m' b))
      = ∑ a, ∑ b, ∑ k, ∑ k', f (x * (t a k * m a) * (t' b k' * m' b)) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ k', ∑ k, f (x * (t' b k' * m' b) * (t a k * m a)) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => key a b
    _ = ∑ b, ∑ a, ∑ k', ∑ k, f (x * (t' b k' * m' b) * (t a k * m a)) := Finset.sum_comm
    _ = ∑ b, ∑ k', ∑ a, ∑ k, f (x * (t' b k' * m' b) * (t a k * m a)) :=
        Finset.sum_congr rfl fun b _ => Finset.sum_comm

structure Form (H U : Subgroup G) (g : G) where
  M : Type
  fM : Fintype M
  m : M → G
  J : M → Type
  fJ : ∀ a, Fintype (J a)
  t : ∀ a, J a → G
  stab : ∀ a, Stab U (m a)
  isConjTransversal₂ : ∀ a, IsConjTransversal U (m a) (t a)
  eq : ∀ (A : Type) [AddCommGroup A] (f : G → A), IsRightInvariantUnder H f → ∀ x,
    doubleCosetOperator₄ H H g f x = ∑ a, ∑ k, f (x * (t a k * m a))

theorem doubleCosetOp_comm {H U : Subgroup G} (hU : U ≤ H) {g g' : G} (F : Form H U g) (F' : Form H U g')
    (hc : ∀ a b, F.m a * F'.m b = F'.m b * F.m a) {f : G → A} (hf : IsRightInvariantUnder H f) :
    doubleCosetOperator₄ H H g (doubleCosetOperator₄ H H g' f) = doubleCosetOperator₄ H H g' (doubleCosetOperator₄ H H g f) := by
  letI := F.fM; letI := F'.fM; letI := F.fJ; letI := F'.fJ
  funext x
  rw [F.eq A _ (rInv_dcOp_of_rInv hf g') x, F'.eq A _ (rInv_dcOp_of_rInv hf g) x]
  simp only [F.eq A f hf, F'.eq A f hf]
  exact comm_forms hU F.stab F'.stab F.isConjTransversal₂ F'.isConjTransversal₂ hc hf x

end ops
end TransversalOperatorCommutation
end UnitaryCusps
end
end
section
open scoped Classical Matrix
noncomputable section
namespace UnitaryCusps
namespace TransversalOperatorCommutation
open UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
section abs
variable {G : Type} [Group G]

theorem uniq_rep {H : Subgroup G} {g : G} {I : Type} [Fintype I] (r : I → G)
    (hr : ∀ f : G → ℤ, IsRightInvariantUnder H f → doubleCosetOperator₄ H H g f 1 = ∑ i, f (1 * r i)) (h : G) (hh : h ∈ H) :
    ∃! i, (r i)⁻¹ * (h * g) ∈ H := by
  set q : G ⧸ H := ((h * g : G) : G ⧸ H) with hqdef
  have hf : IsRightInvariantUnder H (fun y : G => if (y : G ⧸ H) = q then (1 : ℤ) else 0) := by
    intro x k hk
    simp only [QuotientGroup.mk_mul_of_mem x hk]
  have e := hr _ hf
  have hq : q ∈ MulAction.orbit H (g : G ⧸ H) := by
    refine ⟨⟨h, hh⟩, ?_⟩
    show h • (g : G ⧸ H) = q
    rw [MulAction.Quotient.smul_mk]; rfl
  have lhs : doubleCosetOperator₄ H H g (fun y : G => if (y : G ⧸ H) = q then (1 : ℤ) else 0) 1 = 1 := by
    unfold doubleCosetOperator₄
    simp only [one_mul, QuotientGroup.out_eq']
    rw [finsum_mem_def]
    rw [finsum_eq_single _ q]
    · simp [Set.indicator_of_mem hq]
    · intro c hc
      simp [hc]
  rw [lhs] at e
  simp only [one_mul] at e
  rw [Finset.sum_boole] at e
  have e' : (Finset.univ.filter fun i => ((r i : G) : G ⧸ H) = q).card = 1 := by exact_mod_cast e.symm
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 e'
  have conv : ∀ j, ((r j : G) : G ⧸ H) = q ↔ (r j)⁻¹ * (h * g) ∈ H := fun j => QuotientGroup.eq
  refine ⟨i, (conv i).1 ?_, fun j hj => ?_⟩
  · have : i ∈ Finset.univ.filter fun i => ((r i : G) : G ⧸ H) = q := by rw [hi]; simp
    simpa using this
  · have : j ∈ Finset.univ.filter fun i => ((r i : G) : G ⧸ H) = q := by simpa using (conv j).2 hj
    rw [hi] at this; simpa using this

theorem trv_inf_of_dcOp_eq_sum {H Z : Subgroup G} {g : G} {I : Type} [Fintype I] (t : I → G) (ht : ∀ i, t i ∈ H ⊓ Z)
    (hZ : ∀ z ∈ Z, g⁻¹ * z * g ∈ Z)
    (hr : ∀ f : G → ℤ, IsRightInvariantUnder H f → doubleCosetOperator₄ H H g f 1 = ∑ i, f (1 * (t i * g))) : IsConjTransversal (H ⊓ Z) g t := by
  refine ⟨ht, fun w hw => ?_⟩
  obtain ⟨i, hi, hu⟩ := uniq_rep (fun i => t i * g) hr w hw.1
  have e : ∀ j, (t j * g)⁻¹ * (w * g) = g⁻¹ * ((t j)⁻¹ * w) * g := fun j => by group
  have hz : ∀ j, g⁻¹ * ((t j)⁻¹ * w) * g ∈ Z := fun j => by
    have := hZ _ (Z.mul_mem (Z.inv_mem (ht j).2) hw.2)
    simpa [mul_assoc] using this
  refine ⟨i, ⟨by rw [← e]; exact hi, hz i⟩, fun j hj => hu j ?_⟩
  show (t j * g)⁻¹ * (w * g) ∈ H
  rw [e]; exact hj.1
end abs

section mat
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E}

def Up (P : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) : Prop := ∀ a b : Ixh, b < a → P a b = 0

theorem up_mul {P Q : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)} (hP : Up P) (hQ : Up Q) : Up (P * Q) := fun a b hab => by
  rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun c _ => ?_
  rcases lt_or_ge c a with h | h
  · rw [hP a c h, zero_mul]
  · rw [hQ c b (lt_of_lt_of_le hab h), mul_zero]

theorem mul_diag' {P Q : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)} (hP : Up P) (hQ : Up Q) (a : Ixh) :
    (P * Q) a a = P a a * Q a a := by
  rw [Matrix.mul_apply]; refine Finset.sum_eq_single a (fun c _ hc => ?_) (by simp)
  rcases lt_or_gt_of_ne hc with h | h
  · rw [hP a c h, zero_mul]
  · rw [hQ c a h, mul_zero]

theorem mul_sup {P Q : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)} (hP : Up P) (hQ : Up Q) {a b : Ixh}
    (hab : a.val + 1 = b.val) : (P * Q) a b = P a a * Q a b + P a b * Q b b := by
  rw [Matrix.mul_apply]
  have hne : a ≠ b := fun h => by rw [h] at hab; omega
  refine Fintype.sum_eq_add a b hne fun c ⟨h1, h2⟩ => ?_
  rcases lt_or_gt_of_ne h1 with h | h
  · rw [hP a c h, zero_mul]
  · have : b < c := by
      have : a.val < c.val := h
      have : c.val ≠ b.val := fun e => h2 (Fin.ext e)
      show b.val < c.val; omega
    rw [hQ c b this, mul_zero]

theorem up_inv (g : LocalGL₃ u) (h : Up g.val) : Up (g⁻¹).val := by
  have hb : Matrix.BlockTriangular g.val id := fun a b hab => h a b hab
  letI : Invertible g.val := Units.invertible g
  have h2 := Matrix.blockTriangular_inv_of_blockTriangular hb
  rw [← Matrix.coe_units_inv] at h2
  exact fun a b hab => h2 hab

variable (u) in
def CutUnitriangular (S : Set ℕ) : Subgroup (LocalGL₃ u) where
  carrier := {g | Up g.val ∧ (∀ a, g.val a a = 1) ∧ ∀ a b : Ixh, a.val + 1 = b.val → b.val ∉ S → g.val a b = 0}
  one_mem' := by
    refine ⟨fun a b h => ?_, fun a => ?_, fun a b h _ => ?_⟩
    · simp [Matrix.one_apply_ne (ne_of_gt h)]
    · simp
    · have : a ≠ b := fun e => by rw [e] at h; omega
      simp [Matrix.one_apply_ne this]
  mul_mem' := by
    rintro g g' ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    refine ⟨?_, fun a => ?_, fun a b hab hb => ?_⟩
    · rw [Units.val_mul]; exact up_mul h1 h1'
    · rw [Units.val_mul, mul_diag' h1 h1', h2, h2', one_mul]
    · rw [Units.val_mul, mul_sup h1 h1' hab, h3 a b hab hb, h3' a b hab hb]; simp
  inv_mem' := by
    rintro g ⟨h1, h2, h3⟩
    have hi := up_inv g h1
    have hm : g.val * (g⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    refine ⟨hi, fun a => ?_, fun a b hab hb => ?_⟩
    · have := congrFun (congrFun hm a) a
      rw [mul_diag' h1 hi, h2, one_mul] at this
      simpa using this
    · have := congrFun (congrFun hm a) b
      have hne : a ≠ b := fun e => by rw [e] at hab; omega
      rw [mul_sup h1 hi hab, h2, h3 a b hab hb, Matrix.one_apply_ne hne] at this
      simpa using this
end mat
end TransversalOperatorCommutation
end UnitaryCusps
end
end
section
open scoped Classical Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps
namespace TransversalOperatorCommutation
open UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
section vtx
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

theorem v_nat_le (n : ℕ) : Valued.v ((n : ℕ) : DefiniteUnitaryGroup.Ew E u) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact Valuation.map_add_le _ ih (by simp)

theorem conj_apply (e : Ixh → ℤ) (g : LocalGL₃ u) (a b : Ixh) :
    (diagonalPrimePowers u l hl e * g * (diagonalPrimePowers u l hl e)⁻¹).val a b = (l : DefiniteUnitaryGroup.Ew E u) ^ e a * g.val a b * (l : DefiniteUnitaryGroup.Ew E u) ^ (-e b) := by
  show ((Matrix.diagonal (fun i => (l : DefiniteUnitaryGroup.Ew E u) ^ e i) * g.val) * Matrix.diagonal (fun i => (l : DefiniteUnitaryGroup.Ew E u) ^ (-e i))) a b = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem conj_apply' (e : Ixh → ℤ) (g : LocalGL₃ u) (a b : Ixh) :
    ((diagonalPrimePowers u l hl e)⁻¹ * g * diagonalPrimePowers u l hl e).val a b = (l : DefiniteUnitaryGroup.Ew E u) ^ (-e a) * g.val a b * (l : DefiniteUnitaryGroup.Ew E u) ^ e b := by
  show ((Matrix.diagonal (fun i => (l : DefiniteUnitaryGroup.Ew E u) ^ (-e i)) * g.val) * Matrix.diagonal (fun i => (l : DefiniteUnitaryGroup.Ew E u) ^ e i)) a b = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem diagonal_conj_mem_cutUnitriangular (S : Set ℕ) (e : Ixh → ℤ) (z : LocalGL₃ u) (hz : z ∈ CutUnitriangular u S) :
    diagonalPrimePowers u l hl e * z * (diagonalPrimePowers u l hl e)⁻¹ ∈ CutUnitriangular u S ∧ (diagonalPrimePowers u l hl e)⁻¹ * z * diagonalPrimePowers u l hl e ∈ CutUnitriangular u S := by
  obtain ⟨h1, h2, h3⟩ := hz
  have hl' : (l : DefiniteUnitaryGroup.Ew E u) ≠ 0 := by exact_mod_cast hl
  refine ⟨⟨fun a b h => ?_, fun a => ?_, fun a b h hb => ?_⟩, ⟨fun a b h => ?_, fun a => ?_, fun a b h hb => ?_⟩⟩
  · rw [conj_apply, h1 a b h]; simp
  · rw [conj_apply, h2 a, mul_one, ← zpow_add₀ hl']; simp
  · rw [conj_apply, h3 a b h hb]; simp
  · rw [conj_apply', h1 a b h]; simp
  · rw [conj_apply', h2 a, mul_one, ← zpow_add₀ hl']; simp
  · rw [conj_apply', h3 a b h hb]; simp
end vtx

section vtx2
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

def fundamentalCocharExponent (j : ℕ) : Ixh → ℤ := fun i => if i.val < j then 1 else 0

theorem lam_eq (j : ℕ) : lam u l hl j = diagonalPrimePowers u l hl (fundamentalCocharExponent j) := rfl

theorem int_conj (j : ℕ) (w : LocalGL₃ u) (hw : UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ w.val) (hu : Up w.val) :
    UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ (lam u l hl j * w * (lam u l hl j)⁻¹).val := by
  have hl' : (l : DefiniteUnitaryGroup.Ew E u) ≠ 0 := by exact_mod_cast hl
  intro a b
  rw [lam_eq, conj_apply]
  by_cases hab : b < a
  · rw [hu a b hab]; simp
  have hab' : a.val ≤ b.val := by
    have : ¬ b.val < a.val := hab
    omega
  simp only [fundamentalCocharExponent]
  by_cases ha : a.val < j <;> by_cases hb : b.val < j
  · simp only [if_pos ha, if_pos hb, zpow_one, zpow_neg]
    rw [mul_comm (l : DefiniteUnitaryGroup.Ew E u), mul_inv_cancel_right₀ hl']; exact hw a b
  · simp only [if_pos ha, if_neg hb, zpow_one, neg_zero, zpow_zero, mul_one, map_mul]
    exact mul_le_one' (v_nat_le l) (hw a b)
  · omega
  · simp only [if_neg ha, if_neg hb, neg_zero, zpow_zero, mul_one, one_mul]; exact hw a b

variable (hl) in
theorem mem_par_of {S : Set ℕ}
    (hP : ∀ k : LocalGL₃ u, k ∈ ParahoricSubgroup u l hl S ↔ k ∈ KLf u ∧ ∀ b ∈ S, ∀ x y : Ixh, y.val < b → b ≤ x.val → Valued.v (k.val x y) < 1)
    (k : LocalGL₃ u) (h1 : UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ k.val) (h2 : UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ (k⁻¹).val) (hu : Up k.val) : k ∈ ParahoricSubgroup u l hl S := by
  refine (hP k).2 ⟨UnitarySimilitudeShimura.CC.mem_integralGL_iff.2 ⟨h1, h2⟩, fun b _ x y hy hx => ?_⟩
  rw [hu x y (by show y.val < x.val; omega)]; simp

theorem stab_lam {S : Set ℕ}
    (hP : ∀ k : LocalGL₃ u, k ∈ ParahoricSubgroup u l hl S ↔ k ∈ KLf u ∧ ∀ b ∈ S, ∀ x y : Ixh, y.val < b → b ≤ x.val → Valued.v (k.val x y) < 1)
    (j : ℕ) : Stab (ParahoricSubgroup u l hl S ⊓ CutUnitriangular u S) (lam u l hl j) := by
  rintro w ⟨hwP, hwZ⟩
  have hK := UnitarySimilitudeShimura.CC.mem_integralGL_iff.1 ((hP w).1 hwP).1
  have hZi := (CutUnitriangular u S).inv_mem hwZ
  have hc := (diagonal_conj_mem_cutUnitriangular (hl := hl) S (fundamentalCocharExponent j) w hwZ).1
  rw [← lam_eq] at hc
  refine ⟨mem_par_of hl hP _ (int_conj j w hK.1 hwZ.1) ?_ hc.1, hc⟩
  have e : (lam u l hl j * w * (lam u l hl j)⁻¹)⁻¹ = lam u l hl j * w⁻¹ * (lam u l hl j)⁻¹ := by group
  rw [e]; exact int_conj j _ hK.2 hZi.1
end vtx2

section vtx3
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

theorem cut_low (j : ℕ) (M : PairAcrossCut j → DefiniteUnitaryGroup.Ew E u) (a b : Ixh) (h : b.val ≤ a.val) : cutMatrix j M a b = 0 := by
  simp only [cutMatrix, Matrix.of_apply]; rw [dif_neg (fun h' => by omega)]

theorem cut_int (j : ℕ) (N : PairAcrossCut j → Fin l) (a b : Ixh) :
    Valued.v (cutMatrix j (fun x => ((N x).val : DefiniteUnitaryGroup.Ew E u)) a b) ≤ 1 := by
  simp only [cutMatrix, Matrix.of_apply]; split_ifs
  · exact v_nat_le _
  · simp

theorem integral_one_add_smul_cutMatrix (j : ℕ) (N : PairAcrossCut j → Fin l) (sg : DefiniteUnitaryGroup.Ew E u) (hs : sg = 1 ∨ sg = -1) :
    UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ (1 + sg • cutMatrix j (fun x => ((N x).val : DefiniteUnitaryGroup.Ew E u))) := by
  intro a b
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab; rw [cut_low j _ a a le_rfl]; simp
  · rw [Matrix.one_apply_ne hab, zero_add]
    rcases hs with rfl | rfl
    · rw [one_mul]; exact cut_int j N a b
    · rw [neg_one_mul, Valuation.map_neg]; exact cut_int j N a b

theorem cutUnipotent_mem_parahoric_inf_cutUnitriangular {S : Set ℕ}
    (hP : ∀ k : LocalGL₃ u, k ∈ ParahoricSubgroup u l hl S ↔ k ∈ KLf u ∧ ∀ b ∈ S, ∀ x y : Ixh, y.val < b → b ≤ x.val → Valued.v (k.val x y) < 1)
    (j : ℕ) (hj : ∀ b : ℕ, 1 ≤ b → b < 2 * Rank.r → b ∉ S → b ≠ j) (N : PairAcrossCut j → Fin l) :
    upU j (fun x => ((N x).val : DefiniteUnitaryGroup.Ew E u)) ∈ ParahoricSubgroup u l hl S ⊓ CutUnitriangular u S := by
  have hup : Up (upU j (fun x => ((N x).val : DefiniteUnitaryGroup.Ew E u))).val := by
    intro a b h
    show (1 + cutMatrix j _) a b = 0
    rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt h), cut_low j _ a b (le_of_lt h), add_zero]
  refine ⟨mem_par_of hl hP _ ?_ ?_ hup, hup, fun a => ?_, fun a b hab hb => ?_⟩
  · have := integral_one_add_smul_cutMatrix (u := u) j N 1 (Or.inl rfl)
    rwa [one_smul] at this
  · have := integral_one_add_smul_cutMatrix (u := u) j N (-1) (Or.inr rfl)
    rwa [neg_smul, one_smul, ← sub_eq_add_neg] at this
  · show (1 + cutMatrix j _) a a = 1
    rw [Matrix.add_apply, cut_low j _ a a le_rfl]; simp
  · show (1 + cutMatrix j _) a b = 0
    have hne : a ≠ b := fun e => by rw [e] at hab; omega
    rw [Matrix.add_apply, Matrix.one_apply_ne hne, zero_add]
    simp only [cutMatrix, Matrix.of_apply]
    rw [dif_neg]
    rintro ⟨h1, h2⟩
    exact hj b.val (by omega) b.isLt hb (by omega)

theorem exists_form_m_eq_lam {S : Set ℕ}
    (hP : ∀ k : LocalGL₃ u, k ∈ ParahoricSubgroup u l hl S ↔ k ∈ KLf u ∧ ∀ b ∈ S, ∀ x y : Ixh, y.val < b → b ≤ x.val → Valued.v (k.val x y) < 1)
    (j : ℕ) (hj : ∀ b : ℕ, 1 ≤ b → b < 2 * Rank.r → b ∉ S → b ≠ j)
    (hcos : ∀ (A : Type) [AddCommGroup A] (f : LocalGL₃ u → A), IsRightInvariantUnder (ParahoricSubgroup u l hl S) f → ∀ x,
      doubleCosetOperator₄ (ParahoricSubgroup u l hl S) (ParahoricSubgroup u l hl S) (lam u l hl j) f x = ∑ N : PairAcrossCut j → Fin l, f (x * upR u l hl j N)) :
    ∃ F : Form (ParahoricSubgroup u l hl S) (ParahoricSubgroup u l hl S ⊓ CutUnitriangular u S) (lam u l hl j), ∀ a, F.m a = lam u l hl j := by
  refine ⟨⟨Unit, inferInstance, fun _ => lam u l hl j, fun _ => (PairAcrossCut j → Fin l), fun _ => inferInstance,
    fun _ N => upU j (fun x => ((N x).val : DefiniteUnitaryGroup.Ew E u)), fun _ => stab_lam hP j, fun _ => ?_,
    fun A _ f hf x => ?_⟩, fun _ => rfl⟩
  · refine trv_inf_of_dcOp_eq_sum _ (fun N => cutUnipotent_mem_parahoric_inf_cutUnitriangular hP j hj N) (fun z hz => ?_) (fun f hf => ?_)
    · have := (diagonal_conj_mem_cutUnitriangular (hl := hl) S (fundamentalCocharExponent j) z hz).2
      rwa [← lam_eq] at this
    · rw [hcos ℤ f hf 1]; rfl
  · rw [hcos A f hf x]; exact (Fintype.sum_unique (ι := Unit) (M := A) (fun _ => ∑ N : PairAcrossCut j → Fin l, f (x * upR u l hl j N))).symm
end vtx3
end TransversalOperatorCommutation
end UnitaryCusps
end
end
section
open scoped Classical Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps
namespace TransversalOperatorCommutation
open UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
section mid
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

variable (u) in
def swp (i : ℕ) : LocalGL₃ u := localPermutationMatrix₂ u (adjacentTransposition i)

variable (u) in
def unipotentMiddleEntry (i : ℕ) (c : Fin l) : LocalGL₃ u := upU i (fun x => if Mid x then ((c : ℕ) : DefiniteUnitaryGroup.Ew E u) else 0)

variable (u) in
def unipotentWithoutMiddleEntry (i : ℕ) (N : {N : PairAcrossCut i → Fin l // NoMid N}) : LocalGL₃ u := upU i (fun x => ((N.1 x).val : DefiniteUnitaryGroup.Ew E u))

def ParahoricEntryCharacterisation (u : AutomorphyLiftingStatement.Pl E) (l : ℕ) (hl : l ≠ 0) (i : ℕ) : Prop :=
  ∀ k : LocalGL₃ u, k ∈ ParahoricSubgroup u l hl (indicesExcept i) ↔ k ∈ KLf u ∧ ∀ b ∈ indicesExcept i, ∀ x y : Ixh, y.val < b → b ≤ x.val →
    Valued.v (k.val x y) < 1


theorem swp_mul_self (i : ℕ) : swp u i * swp u i = 1 := by
  have h : (adjacentTransposition i)⁻¹ * (adjacentTransposition i)⁻¹ = 1 := by
    unfold adjacentTransposition; split_ifs <;> simp
  apply Units.ext
  show (adjacentTransposition i)⁻¹.permMatrix (DefiniteUnitaryGroup.Ew E u) * (adjacentTransposition i)⁻¹.permMatrix (DefiniteUnitaryGroup.Ew E u) = 1
  rw [← Matrix.permMatrix_mul, h]; simp

theorem mid_iff (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < 2 * Rank.r) (x : PairAcrossCut i) :
    Mid x ↔ x = ⟨(⟨i - 1, by omega⟩, ⟨i, hi2⟩), by simp; omega⟩ := by
  constructor
  · rintro ⟨h1, h2⟩
    apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp <;> omega
  · intro h; rw [h]; exact ⟨by show i - 1 + 1 = i; omega, rfl⟩

theorem mid_eq (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < 2 * Rank.r) {A : Type} [AddCommGroup A] (f : LocalGL₃ u → A) (x : LocalGL₃ u) :
    stT u l hl (fun _ => 1) i f x =
      ∑ N : {N : PairAcrossCut i → Fin l // NoMid N}, f (x * ((swp u i * unipotentWithoutMiddleEntry u i N * swp u i) * (swp u i * lam u l hl i * swp u i))) +
      ∑ c : Fin l, ∑ N : {N : PairAcrossCut i → Fin l // NoMid N}, f (x * (unipotentWithoutMiddleEntry u i N * (unipotentMiddleEntry u i c * lam u l hl i))) := by
  have hl0 : 0 < l := Nat.pos_of_ne_zero hl
  set mp : PairAcrossCut i := ⟨(⟨i - 1, by omega⟩, ⟨i, hi2⟩), by simp; omega⟩ with hmp
  have hmid : Mid mp := (mid_iff i hi1 hi2 mp).2 rfl
  rw [stT, add_comm]
  congr 1
  · unfold stS
    rw [Finset.sum_subtype (p := fun N => NoMid N)]
    · refine Finset.sum_congr rfl fun N _ => ?_
      congr 2
      have e := swp_mul_self (u := u) i
      unfold upR unipotentWithoutMiddleEntry swp at *
      calc localPermutationMatrix₂ u (adjacentTransposition i) * (upU i (fun x => ((N.1 x).val : DefiniteUnitaryGroup.Ew E u)) * lam u l hl i) * localPermutationMatrix₂ u (adjacentTransposition i)
          = localPermutationMatrix₂ u (adjacentTransposition i) * upU i (fun x => ((N.1 x).val : DefiniteUnitaryGroup.Ew E u)) * 1 * lam u l hl i * localPermutationMatrix₂ u (adjacentTransposition i) := by group
        _ = _ := by rw [← e]; group
    · intro N; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨fun x hx => absurd hx (lt_irrefl _), h⟩⟩
  · unfold stU
    rw [Finset.filter_true_of_mem (s := Finset.univ) (p := fun N : PairAcrossCut i → Fin l => IsUpperAdmissible (fun _ => (1 : Fin 3)) N)
      (fun N _ => fun y hy => absurd hy (lt_irrefl _))]
    rw [← Fintype.sum_prod_type']
    let e : Fin l × {N : PairAcrossCut i → Fin l // NoMid N} ≃ (PairAcrossCut i → Fin l) :=
      { toFun := fun p y => if Mid y then p.1 else p.2.1 y
        invFun := fun N => (N mp, ⟨fun y => if Mid y then ⟨0, hl0⟩ else N y, fun y hy => by simp [hy]⟩)
        left_inv := fun p => by
          obtain ⟨c, N0, hN0⟩ := p
          simp only [if_pos hmid]
          congr; funext y; by_cases hy : Mid y
          · simp only [if_pos hy]; exact Fin.ext (hN0 y hy).symm
          · simp [hy]
        right_inv := fun N => by
          funext y; by_cases hy : Mid y
          · simp only [if_pos hy]; rw [(mid_iff i hi1 hi2 y).1 hy]
          · simp [hy] }
    rw [← Fintype.sum_equiv e _ _ (fun p => rfl)]
    refine Fintype.sum_congr _ _ fun p => ?_
    congr 2
    unfold upR unipotentWithoutMiddleEntry unipotentMiddleEntry
    rw [← mul_assoc]
    congr 1
    apply Units.ext
    show 1 + cutMatrix i _ = (1 + cutMatrix i _) * (1 + cutMatrix i _)
    rw [add_mul, mul_add, mul_add, cutMatrix_mul_cutMatrix, add_zero, mul_one, one_mul, mul_one, add_assoc]
    congr 1
    refine Matrix.ext fun a b => ?_
    simp only [cutMatrix, Matrix.add_apply, Matrix.of_apply]
    by_cases h1 : a.val < i ∧ i ≤ b.val
    · rw [dif_pos h1, dif_pos h1, dif_pos h1]
      by_cases hy : Mid (⟨(a, b), h1⟩ : PairAcrossCut i)
      · have := p.2.2 _ hy
        simp only [e, Equiv.coe_fn_mk, if_pos hy, this, Nat.cast_zero, zero_add, add_zero]
      · simp only [e, Equiv.coe_fn_mk, if_neg hy, add_zero, zero_add]
    · rw [dif_neg h1, dif_neg h1, dif_neg h1, add_zero]


theorem unipotentMiddleEntry_par (i : ℕ) (hP : ParahoricEntryCharacterisation u l hl i) (c : Fin l) :
    unipotentMiddleEntry u i c ∈ ParahoricSubgroup u l hl (indicesExcept i) ∧ Up (unipotentMiddleEntry u i c).val ∧ Up (unipotentMiddleEntry u i c)⁻¹.val := by
  have hN : (fun x : PairAcrossCut i => if Mid x then ((c : ℕ) : DefiniteUnitaryGroup.Ew E u) else 0) =
      fun x => (((fun x : PairAcrossCut i => if Mid x then c else (⟨0, by have := c.isLt; omega⟩ : Fin l)) x).val : DefiniteUnitaryGroup.Ew E u) := by
    funext x; by_cases h : Mid x <;> simp [h]
  have hup : ∀ sg : DefiniteUnitaryGroup.Ew E u, Up (1 + sg • cutMatrix i (fun x : PairAcrossCut i => if Mid x then ((c : ℕ) : DefiniteUnitaryGroup.Ew E u) else 0)) := by
    intro sg a b h
    rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt h), Matrix.smul_apply, cut_low i _ a b (le_of_lt h)]; simp
  have h1 : Up (unipotentMiddleEntry u i c).val := by
    have := hup 1; rwa [one_smul] at this
  have h2 : Up (unipotentMiddleEntry u i c)⁻¹.val := by
    have := hup (-1); rwa [neg_smul, one_smul, ← sub_eq_add_neg] at this
  refine ⟨mem_par_of hl hP _ ?_ ?_ h1, h1, h2⟩
  · have := integral_one_add_smul_cutMatrix (u := u) i (fun x : PairAcrossCut i => if Mid x then c else (⟨0, by have := c.isLt; omega⟩ : Fin l)) 1 (Or.inl rfl)
    rw [one_smul, ← hN] at this; exact this
  · have := integral_one_add_smul_cutMatrix (u := u) i (fun x : PairAcrossCut i => if Mid x then c else (⟨0, by have := c.isLt; omega⟩ : Fin l)) (-1) (Or.inr rfl)
    rw [neg_smul, one_smul, ← sub_eq_add_neg, ← hN] at this; exact this

theorem stab_u (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < 2 * Rank.r) (hP : ParahoricEntryCharacterisation u l hl i) (c : Fin l) :
    Stab (ParahoricSubgroup u l hl (indicesExcept i) ⊓ CutUnitriangular u (indicesExcept i)) (unipotentMiddleEntry u i c * lam u l hl i) := by
  refine stab_mul ?_ (stab_lam hP i)
  obtain ⟨hm, h1, h2⟩ := unipotentMiddleEntry_par i hP c
  rintro w ⟨hwP, hw1, hw2, hw3⟩
  refine ⟨(ParahoricSubgroup u l hl (indicesExcept i)).mul_mem ((ParahoricSubgroup u l hl (indicesExcept i)).mul_mem hm hwP)
    ((ParahoricSubgroup u l hl (indicesExcept i)).inv_mem hm), ?_, fun a => ?_, fun a b hab hb => ?_⟩
  · rw [Units.val_mul, Units.val_mul]; exact up_mul (up_mul h1 hw1) h2
  · have hd1 : (unipotentMiddleEntry u i c).val a a = 1 := by
      show (1 + cutMatrix i _) a a = 1
      rw [Matrix.add_apply, cut_low i _ a a le_rfl]; simp
    have hd2 : (unipotentMiddleEntry u i c)⁻¹.val a a = 1 := by
      show (1 - cutMatrix i _) a a = 1
      rw [Matrix.sub_apply, cut_low i _ a a le_rfl]; simp
    rw [Units.val_mul, Units.val_mul, mul_diag' (up_mul h1 hw1) h2, mul_diag' h1 hw1, hd1, hd2, hw2]; simp
  · have hd1 : ∀ a, (unipotentMiddleEntry u i c).val a a = 1 := fun a => by
      show (1 + cutMatrix i _) a a = 1
      rw [Matrix.add_apply, cut_low i _ a a le_rfl]; simp
    have hd2 : (unipotentMiddleEntry u i c)⁻¹.val b b = 1 := by
      show (1 - cutMatrix i _) b b = 1
      rw [Matrix.sub_apply, cut_low i _ b b le_rfl]; simp
    have hne : a ≠ b := fun e => by rw [e] at hab; omega
    have e1 : (unipotentMiddleEntry u i c)⁻¹.val a b = - (unipotentMiddleEntry u i c).val a b := by
      show (1 - cutMatrix i _) a b = - (1 + cutMatrix i _) a b
      rw [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_ne hne]; simp
    rw [Units.val_mul, Units.val_mul, mul_sup (up_mul h1 hw1) h2 hab, mul_sup h1 hw1 hab,
      mul_diag' h1 hw1, hd1, hw2, hw2, hw3 a b hab hb, e1, hd2]; ring


theorem adjacentTransposition_inv (i : ℕ) : (adjacentTransposition i)⁻¹ = adjacentTransposition i := by
  unfold adjacentTransposition; split_ifs <;> simp [Equiv.swap_inv]

theorem adjacentTransposition_val₂ (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < 2 * Rank.r) (x : Ixh) :
    ((adjacentTransposition i) x).val = if x.val = i - 1 then i else if x.val = i then i - 1 else x.val := by
  unfold adjacentTransposition
  rw [dif_pos ⟨hi1, hi2⟩, Equiv.swap_apply_def]
  by_cases h1 : x.val = i - 1
  · rw [if_pos (Fin.ext h1), if_pos h1]
  · by_cases h2 : x.val = i
    · rw [if_neg (fun e => h1 (congrArg Fin.val e)), if_pos (Fin.ext h2), if_neg h1, if_pos h2]
    · rw [if_neg (fun e => h1 (congrArg Fin.val e)), if_neg (fun e => h2 (congrArg Fin.val e)), if_neg h1, if_neg h2]

theorem swp_mul_dgl_mul_swp (i : ℕ) (e : Ixh → ℤ) :
    swp u i * diagonalPrimePowers u l hl e * swp u i = diagonalPrimePowers u l hl (fun a => e (adjacentTransposition i a)) := by
  have hinv := adjacentTransposition_inv i
  have hσ : ∀ a, adjacentTransposition i (adjacentTransposition i a) = a := fun a => by
    have := congrArg (fun σ : Equiv.Perm Ixh => σ a) (inv_mul_cancel (adjacentTransposition i))
    simpa [hinv] using this
  apply Units.ext; refine Matrix.ext fun a b => ?_
  show ((adjacentTransposition i)⁻¹.permMatrix (DefiniteUnitaryGroup.Ew E u) * Matrix.diagonal (fun a => (l : DefiniteUnitaryGroup.Ew E u) ^ e a) *
    (adjacentTransposition i)⁻¹.permMatrix (DefiniteUnitaryGroup.Ew E u)) a b = Matrix.diagonal (fun a => (l : DefiniteUnitaryGroup.Ew E u) ^ e (adjacentTransposition i a)) a b
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
    Matrix.submatrix_apply, id, Matrix.diagonal_apply, hinv]
  by_cases hab : a = b
  · subst hab
    rw [if_pos, if_pos rfl]
    show adjacentTransposition i a = (adjacentTransposition i).symm a
    rw [← Equiv.Perm.inv_def, hinv]
  · rw [if_neg hab, if_neg]
    intro h
    apply hab
    have h' : adjacentTransposition i a = adjacentTransposition i b := by rw [h, ← Equiv.Perm.inv_def, hinv]
    rw [← hσ a, h', hσ b]

theorem int_conj' (e : Ixh → ℤ) (he : ∀ a, e a = 0 ∨ e a = 1) (w : LocalGL₃ u) (hw : UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ w.val)
    (hm : ∀ a b, w.val a b ≠ 0 → e b ≤ e a) : UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ (diagonalPrimePowers u l hl e * w * (diagonalPrimePowers u l hl e)⁻¹).val := by
  have hl' : (l : DefiniteUnitaryGroup.Ew E u) ≠ 0 := by exact_mod_cast hl
  intro a b
  rw [conj_apply]
  by_cases h0 : w.val a b = 0
  · rw [h0]; simp
  have := hm a b h0
  rcases he a with ha | ha <;> rcases he b with hb | hb <;> rw [ha, hb] at this ⊢
  · simp only [neg_zero, zpow_zero, mul_one, one_mul]; exact hw a b
  · omega
  · simp only [neg_zero, zpow_zero, mul_one, zpow_one, map_mul]
    exact mul_le_one' (v_nat_le l) (hw a b)
  · simp only [zpow_one, zpow_neg]
    rw [mul_comm (l : DefiniteUnitaryGroup.Ew E u), mul_inv_cancel_right₀ hl']; exact hw a b

theorem stab_s (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < 2 * Rank.r) (hP : ParahoricEntryCharacterisation u l hl i) :
    Stab (ParahoricSubgroup u l hl (indicesExcept i) ⊓ CutUnitriangular u (indicesExcept i)) (swp u i * lam u l hl i * swp u i) := by
  rw [lam_eq, swp_mul_dgl_mul_swp]
  set e : Ixh → ℤ := fun a => fundamentalCocharExponent i (adjacentTransposition i a) with he
  have h01 : ∀ a, e a = 0 ∨ e a = 1 := fun a => by
    simp only [he, fundamentalCocharExponent]; split_ifs <;> simp
  have hm : ∀ w ∈ CutUnitriangular u (indicesExcept i), ∀ a b, w.val a b ≠ 0 → e b ≤ e a := by
    rintro w ⟨h1, h2, h3⟩ a b hab
    have hle : a.val ≤ b.val := by
      by_contra hc; exact hab (h1 a b (by show b.val < a.val; omega))
    have hnm : ¬ (a.val + 1 = i ∧ b.val = i) := fun ⟨x1, x2⟩ =>
      hab (h3 a b (by omega) (fun ⟨_, _, x3⟩ => x3 x2))
    simp only [he, fundamentalCocharExponent]
    have va := adjacentTransposition_val₂ i hi1 hi2 a
    have vb := adjacentTransposition_val₂ i hi1 hi2 b
    split_ifs with k1 k2 k2 <;> first | omega | (split_ifs at va vb <;> omega)
  rintro w ⟨hwP, hwZ⟩
  have hK := UnitarySimilitudeShimura.CC.mem_integralGL_iff.1 ((hP w).1 hwP).1
  have hZi := (CutUnitriangular u (indicesExcept i)).inv_mem hwZ
  have hc := (diagonal_conj_mem_cutUnitriangular (hl := hl) (indicesExcept i) e w hwZ).1
  refine ⟨mem_par_of hl hP _ (int_conj' e h01 w hK.1 (hm w hwZ)) ?_ hc.1, hc⟩
  have eq : (diagonalPrimePowers u l hl e * w * (diagonalPrimePowers u l hl e)⁻¹)⁻¹ = diagonalPrimePowers u l hl e * w⁻¹ * (diagonalPrimePowers u l hl e)⁻¹ := by group
  rw [eq]; exact int_conj' e h01 _ hK.2 (hm _ hZi)

theorem lam_comm (j j' : ℕ) : lam u l hl j * lam u l hl j' = lam u l hl j' * lam u l hl j := by
  apply Units.ext
  show Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext a; exact mul_comm _ _

theorem mul_dgl_comm (g : LocalGL₃ u) (e : Ixh → ℤ) (he : ∀ a b, g.val a b ≠ 0 → e a = e b) :
    g * diagonalPrimePowers u l hl e = diagonalPrimePowers u l hl e * g := by
  apply Units.ext
  refine Matrix.ext fun a b => ?_
  show (g.val * Matrix.diagonal (fun a => (l : DefiniteUnitaryGroup.Ew E u) ^ e a) : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) a b =
    (Matrix.diagonal (fun a => (l : DefiniteUnitaryGroup.Ew E u) ^ e a) * g.val : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : g.val a b = 0
  · simp [h]
  · rw [he a b h, mul_comm]

theorem fundamentalCocharExponent_eq_of_adjacent (i j : ℕ) (hj : j ≠ i) (a b : Ixh) (h : a.val + 1 = i ∧ b.val = i ∨ a = b ∨ b.val + 1 = i ∧ a.val = i) :
    fundamentalCocharExponent j a = fundamentalCocharExponent j b := by
  simp only [fundamentalCocharExponent]
  rcases h with ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩
  · by_cases h3 : a.val < j <;> by_cases h4 : b.val < j <;> simp [h3, h4] <;> omega
  · rfl
  · by_cases h3 : a.val < j <;> by_cases h4 : b.val < j <;> simp [h3, h4] <;> omega

theorem swp_mul_lam_comm (i j : ℕ) (hj : j ≠ i) : swp u i * lam u l hl j = lam u l hl j * swp u i := by
  rw [lam_eq]
  refine mul_dgl_comm _ _ fun a b hab => fundamentalCocharExponent_eq_of_adjacent i j hj a b ?_
  have hab' : ((adjacentTransposition i)⁻¹.permMatrix (DefiniteUnitaryGroup.Ew E u)) a b ≠ 0 := hab
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
    Option.some.injEq] at hab'
  have hb : (adjacentTransposition i)⁻¹ a = b := by
    by_contra hc; exact hab' (if_neg hc)
  rw [← hb]
  unfold adjacentTransposition
  split_ifs with hi
  · simp only [Equiv.swap_inv, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · left; rw [h1]; simp; omega
    · right; right; rw [h2]; simp; omega
    · right; left; rfl
  · right; left; simp

theorem unipotentMiddleEntry_comm (i j : ℕ) (hj : j ≠ i) (c : Fin l) : unipotentMiddleEntry u i c * lam u l hl j = lam u l hl j * unipotentMiddleEntry u i c := by
  rw [lam_eq]
  refine mul_dgl_comm _ _ fun a b hab => fundamentalCocharExponent_eq_of_adjacent i j hj a b ?_
  by_cases h : a = b
  · exact Or.inr (Or.inl h)
  left
  have hab' : (1 + cutMatrix i (fun x => if Mid x then ((c : ℕ) : DefiniteUnitaryGroup.Ew E u) else 0)) a b ≠ 0 := hab
  rw [Matrix.add_apply, Matrix.one_apply_ne h, zero_add] at hab'
  simp only [cutMatrix, Matrix.of_apply] at hab'
  split_ifs at hab' with h1 h2
  · exact h2
  · exact absurd rfl hab'
  · exact absurd rfl hab'

theorem comm_u (i j : ℕ) (hj : j ≠ i) (c : Fin l) :
    unipotentMiddleEntry u i c * lam u l hl i * lam u l hl j = lam u l hl j * (unipotentMiddleEntry u i c * lam u l hl i) := by
  rw [mul_assoc, lam_comm i j, ← mul_assoc, unipotentMiddleEntry_comm i j hj c, mul_assoc]

theorem comm_s (i j : ℕ) (hj : j ≠ i) :
    swp u i * lam u l hl i * swp u i * lam u l hl j = lam u l hl j * (swp u i * lam u l hl i * swp u i) := by
  rw [mul_assoc, swp_mul_lam_comm i j hj, ← mul_assoc, mul_assoc (swp u i), lam_comm i j, ← mul_assoc,
    swp_mul_lam_comm i j hj, mul_assoc, mul_assoc, mul_assoc]

end mid
end TransversalOperatorCommutation
end UnitaryCusps
end
end
section
open scoped Classical Matrix
open IsDedekindDomain IsLocalRing
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryCusps
namespace TransversalOperatorCommutation
open UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
section deg
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ}

theorem max_le_exp (hd : DegOne u l) (x : u.adicCompletionIntegers E) (hx : x ∈ maximalIdeal (u.adicCompletionIntegers E)) :
    Valued.v (x : DefiniteUnitaryGroup.Ew E u) ≤ WithZero.exp (-1 : ℤ) := by
  rw [(IwahoriModel.DegreeOnePlaceValuation.lam_irr hd).maximalIdeal_eq, Ideal.mem_span_singleton'] at hx
  obtain ⟨a, rfl⟩ := hx
  rw [show ((a * IwahoriModel.DegreeOnePlaceValuation.primeUniformiser hd : u.adicCompletionIntegers E) : DefiniteUnitaryGroup.Ew E u) =
      (a : DefiniteUnitaryGroup.Ew E u) * ((IwahoriModel.DegreeOnePlaceValuation.primeUniformiser hd : u.adicCompletionIntegers E) : DefiniteUnitaryGroup.Ew E u) from rfl,
    map_mul, IwahoriModel.DegreeOnePlaceValuation.lam_coe, hd.2]
  exact mul_le_of_le_one_left' a.2

theorem max_of_lt (x : u.adicCompletionIntegers E) (hx : Valued.v (x : DefiniteUnitaryGroup.Ew E u) < 1) :
    x ∈ maximalIdeal (u.adicCompletionIntegers E) := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have := (HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one).1 hu
  rw [this] at hx; exact lt_irrefl _ hx

theorem dvd_of_small (hd : DegOne u l) (n : ℕ) (hn : Valued.v ((n : ℕ) : DefiniteUnitaryGroup.Ew E u) < 1) : l ∣ n := by
  haveI := DefiniteUnitaryGroup.res_fin u
  letI := Fintype.ofFinite (ResidueField (u.adicCompletionIntegers E))
  have hc : Nat.card (ResidueField (u.adicCompletionIntegers E)) = l := by
    rw [AutomorphyLiftingStatement.card_res u, ← hd.1, UnitarySimilitudeShimura.qw, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  obtain ⟨p, hchar⟩ := CharP.exists (ResidueField (u.adicCompletionIntegers E))
  obtain ⟨f, -, hcard⟩ := FiniteField.card (ResidueField (u.adicCompletionIntegers E)) p
  have hpz : ((p : u.adicCompletionIntegers E)) ∈ maximalIdeal (u.adicCompletionIntegers E) := by
    rw [← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]
  have hvp := max_le_exp hd _ hpz
  have hl : (l : DefiniteUnitaryGroup.Ew E u) = (p : DefiniteUnitaryGroup.Ew E u) ^ (f : ℕ) := by
    rw [← hc, Nat.card_eq_fintype_card, hcard]; push_cast; rfl
  have h1 : WithZero.exp (-1 : ℤ) ≤ WithZero.exp (-((f : ℕ) : ℤ)) := by
    rw [← hd.2, hl, map_pow]
    calc Valued.v (p : DefiniteUnitaryGroup.Ew E u) ^ (f : ℕ) ≤ (WithZero.exp (-1 : ℤ)) ^ (f : ℕ) :=
          pow_le_pow_left₀ zero_le (by simpa using hvp) _
      _ = _ := by rw [← WithZero.exp_nsmul]; simp
  have hf : (f : ℕ) = 1 := by
    have := WithZero.exp_le_exp.1 h1; have := f.pos; omega
  have hlp : l = p := by rw [← hc, Nat.card_eq_fintype_card, hcard, hf, pow_one]
  have hnz := max_of_lt (n : u.adicCompletionIntegers E) (by simpa using hn)
  rw [← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero_iff _ p] at hnz
  rwa [hlp]

theorem fin_eq_of (hd : DegOne u l) (c c' : Fin l)
    (h : Valued.v (((c : ℕ) : DefiniteUnitaryGroup.Ew E u) - ((c' : ℕ) : DefiniteUnitaryGroup.Ew E u)) < 1) : c = c' := by
  have hc := c.isLt; have hc' := c'.isLt
  rcases le_total (c : ℕ) c' with h1 | h1
  · have := dvd_of_small hd (c' - c) (by rw [Nat.cast_sub h1, Valuation.map_sub_swap]; exact h)
    have := Nat.eq_zero_of_dvd_of_lt this (by omega)
    ext; omega
  · have := dvd_of_small hd (c - c') (by rw [Nat.cast_sub h1]; exact h)
    have := Nat.eq_zero_of_dvd_of_lt this (by omega)
    ext; omega
end deg

section mat
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

theorem mem_cutUnitriangular_univ {S : Set ℕ} {g : LocalGL₃ u} (h : g ∈ CutUnitriangular u S) : g ∈ CutUnitriangular u Set.univ :=
  ⟨h.1, h.2.1, fun _ _ _ hb => absurd (Set.mem_univ _) hb⟩

theorem sup_add {g h : LocalGL₃ u} (hg : g ∈ CutUnitriangular u Set.univ) (hh : h ∈ CutUnitriangular u Set.univ) {a b : Ixh}
    (hab : a.val + 1 = b.val) : (g * h).val a b = g.val a b + h.val a b := by
  rw [Units.val_mul, mul_sup hg.1 hh.1 hab, hg.2.1, hh.2.1]; ring

theorem sup_inv {g : LocalGL₃ u} (hg : g ∈ CutUnitriangular u Set.univ) {a b : Ixh} (hab : a.val + 1 = b.val) :
    (g⁻¹).val a b = - g.val a b := by
  have := sup_add hg ((CutUnitriangular u Set.univ).inv_mem hg) hab
  have hne : a ≠ b := fun e => by rw [e] at hab; omega
  rw [mul_inv_cancel, Units.val_one, Matrix.one_apply_ne hne] at this
  linear_combination -this

theorem conj_mem_cutUnitriangular {S : Set ℕ} {g z : LocalGL₃ u} (hg : g ∈ CutUnitriangular u Set.univ) (hz : z ∈ CutUnitriangular u S) :
    g * z * g⁻¹ ∈ CutUnitriangular u S := by
  have hgi := (CutUnitriangular u Set.univ).inv_mem hg
  have hz' := mem_cutUnitriangular_univ hz
  have h1 := (CutUnitriangular u Set.univ).mul_mem hg hz'
  have m1 := (CutUnitriangular u Set.univ).mul_mem h1 hgi
  refine ⟨m1.1, m1.2.1, fun a b hab hb => ?_⟩
  rw [sup_add h1 hgi hab, sup_add hg hz' hab, hz.2.2 a b hab hb, sup_inv hg hab]; ring

theorem cutUnipotent_mem_cutUnitriangular_univ (j : ℕ) (M : PairAcrossCut j → DefiniteUnitaryGroup.Ew E u) : upU j M ∈ CutUnitriangular u Set.univ := by
  refine ⟨fun a b h => ?_, fun a => ?_, fun _ _ _ hb => absurd (Set.mem_univ _) hb⟩
  · show (1 + cutMatrix j M) a b = 0
    rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt h), cut_low j M a b (le_of_lt h), add_zero]
  · show (1 + cutMatrix j M) a a = 1
    rw [Matrix.add_apply, cut_low j M a a le_rfl]; simp

theorem cutUnipotent_offDiagonal (j : ℕ) (M : PairAcrossCut j → DefiniteUnitaryGroup.Ew E u) {a b : Ixh} (h : a ≠ b) : (upU j M).val a b = cutMatrix j M a b := by
  show (1 + cutMatrix j M) a b = _
  rw [Matrix.add_apply, Matrix.one_apply_ne h, zero_add]

theorem unm_mem_ZS (i : ℕ) (N : {N : PairAcrossCut i → Fin l // NoMid N}) : unipotentWithoutMiddleEntry u i N ∈ CutUnitriangular u (indicesExcept i) := by
  have h0 := cutUnipotent_mem_cutUnitriangular_univ (u := u) i (fun x => ((N.1 x).val : DefiniteUnitaryGroup.Ew E u))
  refine ⟨h0.1, h0.2.1, fun a b hab hb => ?_⟩
  have hne : a ≠ b := fun e => by rw [e] at hab; omega
  rw [unipotentWithoutMiddleEntry, cutUnipotent_offDiagonal i _ hne]
  simp only [cutMatrix, Matrix.of_apply]
  split_ifs with h
  · have hbi : b.val = i := by
      by_contra hc; exact hb ⟨by omega, b.isLt, hc⟩
    rw [N.2 _ ⟨by show a.val + 1 = i; omega, hbi⟩]; simp
  · rfl

theorem noMidUnipotent_mem_parahoric (i : ℕ) (hP : ParahoricEntryCharacterisation u l hl i) (N : {N : PairAcrossCut i → Fin l // NoMid N}) : unipotentWithoutMiddleEntry u i N ∈ ParahoricSubgroup u l hl (indicesExcept i) := by
  have h1 := integral_one_add_smul_cutMatrix (u := u) i N.1 1 (Or.inl rfl)
  rw [one_smul] at h1
  have h2 := integral_one_add_smul_cutMatrix (u := u) i N.1 (-1) (Or.inr rfl)
  rw [neg_smul, one_smul, ← sub_eq_add_neg] at h2
  exact mem_par_of hl hP _ h1 h2 (unm_mem_ZS i N).1

theorem int_of {i : ℕ} (hP : ParahoricEntryCharacterisation u l hl i) {k : LocalGL₃ u} (hk : k ∈ ParahoricSubgroup u l hl (indicesExcept i)) : UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ k.val :=
  (UnitarySimilitudeShimura.CC.mem_integralGL_iff.1 ((hP k).1 hk).1).1

theorem mid_small (hd : DegOne u l) (i : ℕ) (X : LocalGL₃ u)
    (hX : UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ ((lam u l hl i)⁻¹ * X * lam u l hl i).val) (a b : Ixh) (ha : a.val + 1 = i) (hb : b.val = i) :
    Valued.v (X.val a b) < 1 := by
  have h := hX a b
  rw [lam_eq, conj_apply'] at h
  simp only [fundamentalCocharExponent, if_pos (show a.val < i by omega), if_neg (show ¬ b.val < i by omega), zpow_neg, zpow_one,
    zpow_zero, mul_one, map_mul, map_inv₀, hd.2] at h
  calc Valued.v (X.val a b) = WithZero.exp (-1 : ℤ) * ((WithZero.exp (-1 : ℤ))⁻¹ * Valued.v (X.val a b)) := by
        rw [← mul_assoc, mul_inv_cancel₀ (by simp), one_mul]
    _ ≤ WithZero.exp (-1 : ℤ) * 1 := by gcongr
    _ < 1 := by rw [mul_one, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num)
end mat

section trv
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

theorem swp_inv_eq_self (i : ℕ) : (swp u i)⁻¹ = swp u i := inv_eq_of_mul_eq_one_right (swp_mul_self i)

theorem swp_mul_swp_mul_cancel (i : ℕ) (z : LocalGL₃ u) : swp u i * (swp u i * z) = z := by rw [← mul_assoc, swp_mul_self, one_mul]

theorem swp_mul_val_apply (i : ℕ) (M : LocalGL₃ u) (a b : Ixh) : (swp u i * M).val a b = M.val (adjacentTransposition i a) b := by
  rw [Units.val_mul]
  show ((adjacentTransposition i)⁻¹.permMatrix (DefiniteUnitaryGroup.Ew E u) * M.val) a b = _
  rw [adjacentTransposition_inv]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, Matrix.submatrix_apply, id]

theorem mul_swp_val_apply (i : ℕ) (M : LocalGL₃ u) (a b : Ixh) : (M * swp u i).val a b = M.val a (adjacentTransposition i b) := by
  rw [Units.val_mul]
  show (M.val * (adjacentTransposition i)⁻¹.permMatrix (DefiniteUnitaryGroup.Ew E u)) a b = _
  simp only [Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_apply, id]
  rw [← Equiv.Perm.inv_def, inv_inv]

theorem swap_mem_parahoric (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < 2 * Rank.r) (hP : ParahoricEntryCharacterisation u l hl i) : swp u i ∈ ParahoricSubgroup u l hl (indicesExcept i) := by
  have hone : ∀ x y, (swp u i).val x y = (1 : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) (adjacentTransposition i x) y := fun x y => by
    have := swp_mul_val_apply (u := u) i 1 x y
    rwa [mul_one, Units.val_one] at this
  have hint : UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ (swp u i).val := by
    intro a b
    rw [hone, Matrix.one_apply]; split_ifs <;> simp
  refine (hP _).2 ⟨UnitarySimilitudeShimura.CC.mem_integralGL_iff.2 ⟨hint, by rw [swp_inv_eq_self]; exact hint⟩, fun b hb x y hy hx => ?_⟩
  obtain ⟨hb1, hb2, hb3⟩ := hb
  rw [hone, Matrix.one_apply_ne]
  · simp
  intro h
  have hv := adjacentTransposition_val₂ i hi1 hi2 x
  rw [h] at hv
  split_ifs at hv <;> omega

theorem swp_mul_unm_mul_swp_mem_ZS (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < 2 * Rank.r) (N : {N : PairAcrossCut i → Fin l // NoMid N}) :
    swp u i * unipotentWithoutMiddleEntry u i N * swp u i ∈ CutUnitriangular u (indicesExcept i) := by
  have key : ∀ a b, (swp u i * unipotentWithoutMiddleEntry u i N * swp u i).val a b = (unipotentWithoutMiddleEntry u i N).val (adjacentTransposition i a) (adjacentTransposition i b) := fun a b => by
    rw [mul_swp_val_apply, swp_mul_val_apply]
  have hz := unm_mem_ZS (u := u) i N
  refine ⟨fun a b hab => ?_, fun a => ?_, fun a b hab hb => ?_⟩
  · rw [key]
    have va := adjacentTransposition_val₂ i hi1 hi2 a
    have vb := adjacentTransposition_val₂ i hi1 hi2 b
    have hab' : b.val < a.val := hab
    by_cases hm : a.val = i ∧ b.val = i - 1
    · have hne : adjacentTransposition i a ≠ adjacentTransposition i b := fun e => by rw [e] at va; split_ifs at va vb <;> omega
      rw [unipotentWithoutMiddleEntry, cutUnipotent_offDiagonal i _ hne]
      simp only [cutMatrix, Matrix.of_apply]
      split_ifs with h
      · rw [N.2 _ ⟨by show (adjacentTransposition i a).val + 1 = i; split_ifs at va vb <;> omega,
          by show (adjacentTransposition i b).val = i; split_ifs at va vb <;> omega⟩]; simp
      · rfl
    · exact hz.1 _ _ (by show (adjacentTransposition i b).val < (adjacentTransposition i a).val; split_ifs at va vb <;> omega)
  · rw [key]; exact hz.2.1 _
  · rw [key]
    have hbi : b.val = i := by
      by_contra hc; exact hb ⟨by omega, b.isLt, hc⟩
    have va := adjacentTransposition_val₂ i hi1 hi2 a
    have vb := adjacentTransposition_val₂ i hi1 hi2 b
    exact hz.1 _ _ (by show (adjacentTransposition i b).val < (adjacentTransposition i a).val; split_ifs at va vb <;> omega)

theorem swap_conj_noMidUnipotent_mem_parahoric (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < 2 * Rank.r) (hP : ParahoricEntryCharacterisation u l hl i) (N : {N : PairAcrossCut i → Fin l // NoMid N}) :
    swp u i * unipotentWithoutMiddleEntry u i N * swp u i ∈ ParahoricSubgroup u l hl (indicesExcept i) :=
  (ParahoricSubgroup u l hl (indicesExcept i)).mul_mem ((ParahoricSubgroup u l hl (indicesExcept i)).mul_mem (swap_mem_parahoric i hi1 hi2 hP) (noMidUnipotent_mem_parahoric i hP N))
    (swap_mem_parahoric i hi1 hi2 hP)

theorem unipotentMiddleEntry_mem_ZS (i : ℕ) (c : Fin l) : unipotentMiddleEntry u i c ∈ CutUnitriangular u Set.univ := cutUnipotent_mem_cutUnitriangular_univ i _

theorem unipotentMiddleEntry_mid (i : ℕ) (c : Fin l) (x y : Ixh) (hx : x.val + 1 = i) (hy : y.val = i) :
    (unipotentMiddleEntry u i c).val x y = ((c : ℕ) : DefiniteUnitaryGroup.Ew E u) := by
  have hne : x ≠ y := fun e => by rw [e] at hx; omega
  rw [unipotentMiddleEntry, cutUnipotent_offDiagonal i _ hne]
  simp only [cutMatrix, Matrix.of_apply]
  rw [dif_pos ⟨by omega, by omega⟩, if_pos ⟨hx, hy⟩]

variable (u l hl) in
def parahoricDoubleCosetRep (i : ℕ) (p : Option (Fin l) × {N : PairAcrossCut i → Fin l // NoMid N}) : LocalGL₃ u :=
  p.1.elim (swp u i * unipotentWithoutMiddleEntry u i p.2 * swp u i * (swp u i * lam u l hl i * swp u i))
    (fun c => unipotentWithoutMiddleEntry u i p.2 * (unipotentMiddleEntry u i c * lam u l hl i))

variable (u l hl) in
def CosMid (i : ℕ) : Prop := ∀ (A : Type) [AddCommGroup A] (f : LocalGL₃ u → A), IsRightInvariantUnder (ParahoricSubgroup u l hl (indicesExcept i)) f → ∀ x,
  doubleCosetOperator₄ (ParahoricSubgroup u l hl (indicesExcept i)) (ParahoricSubgroup u l hl (indicesExcept i)) (lam u l hl i) f x = stT u l hl (fun _ => 1) i f x

theorem rep_uniq (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < 2 * Rank.r) (hcos : CosMid u l hl i) (w : LocalGL₃ u)
    (hw : w ∈ ParahoricSubgroup u l hl (indicesExcept i)) : ∃! p, (parahoricDoubleCosetRep u l hl i p)⁻¹ * (w * lam u l hl i) ∈ ParahoricSubgroup u l hl (indicesExcept i) :=
  uniq_rep (parahoricDoubleCosetRep u l hl i) (fun f hf => by
    rw [hcos ℤ f hf 1, mid_eq i hi1 hi2, Fintype.sum_prod_type, Fintype.sum_option]; rfl) w hw
end trv

section main
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

theorem mid_pos (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < 2 * Rank.r) : ∃ x y : Ixh, x.val + 1 = i ∧ y.val = i :=
  ⟨⟨i - 1, by omega⟩, ⟨i, hi2⟩, by simp; omega, rfl⟩

theorem trv_unipotentMiddleEntry_mul_lam (hd : DegOne u l) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < 2 * Rank.r) (hP : ParahoricEntryCharacterisation u l hl i)
    (hcos : CosMid u l hl i) (c : Fin l) :
    IsConjTransversal (ParahoricSubgroup u l hl (indicesExcept i) ⊓ CutUnitriangular u (indicesExcept i)) (unipotentMiddleEntry u i c * lam u l hl i) (unipotentWithoutMiddleEntry (l := l) u i) := by
  have hs := swap_mem_parahoric i hi1 hi2 hP
  have hum := (unipotentMiddleEntry_par i hP c).1
  have humz := unipotentMiddleEntry_mem_ZS (u := u) i c
  refine ⟨fun N => ⟨noMidUnipotent_mem_parahoric i hP N, unm_mem_ZS i N⟩, fun w hw => ?_⟩
  obtain ⟨⟨a, N⟩, hp, hu⟩ := rep_uniq i hi1 hi2 hcos (w * unipotentMiddleEntry u i c) ((ParahoricSubgroup u l hl (indicesExcept i)).mul_mem hw.1 hum)
  have e : ∀ N, (parahoricDoubleCosetRep u l hl i (some c, N))⁻¹ * (w * unipotentMiddleEntry u i c * lam u l hl i) =
      (unipotentMiddleEntry u i c * lam u l hl i)⁻¹ * ((unipotentWithoutMiddleEntry u i N)⁻¹ * w) * (unipotentMiddleEntry u i c * lam u l hl i) := fun N => by
    simp only [parahoricDoubleCosetRep, Option.elim]; group
  have hz : ∀ N : {N : PairAcrossCut i → Fin l // NoMid N}, (unipotentMiddleEntry u i c * lam u l hl i)⁻¹ * ((unipotentWithoutMiddleEntry u i N)⁻¹ * w) * (unipotentMiddleEntry u i c * lam u l hl i) ∈
      CutUnitriangular u (indicesExcept i) := by
    intro N
    have hY := (CutUnitriangular u (indicesExcept i)).mul_mem ((CutUnitriangular u (indicesExcept i)).inv_mem (unm_mem_ZS i N)) hw.2
    have h1 := conj_mem_cutUnitriangular ((CutUnitriangular u Set.univ).inv_mem humz) hY
    have h2 := (diagonal_conj_mem_cutUnitriangular (hl := hl) (indicesExcept i) (fundamentalCocharExponent i) _ h1).2
    rw [← lam_eq, inv_inv] at h2
    have e2 : (unipotentMiddleEntry u i c * lam u l hl i)⁻¹ * ((unipotentWithoutMiddleEntry u i N)⁻¹ * w) * (unipotentMiddleEntry u i c * lam u l hl i) =
        (lam u l hl i)⁻¹ * ((unipotentMiddleEntry u i c)⁻¹ * ((unipotentWithoutMiddleEntry u i N)⁻¹ * w) * unipotentMiddleEntry u i c) * lam u l hl i := by group
    rw [e2]; exact h2
  have hpc : ∀ q, (parahoricDoubleCosetRep u l hl i q)⁻¹ * (w * unipotentMiddleEntry u i c * lam u l hl i) ∈ ParahoricSubgroup u l hl (indicesExcept i) →
      q.1 = some c := by
    rintro ⟨a, N⟩ hq
    obtain ⟨x, y, hx, hy⟩ := mid_pos i hi1 hi2
    have hxy : x.val + 1 = y.val := by omega
    cases a with
    | none =>
      exfalso
      set Y := (swp u i * unipotentWithoutMiddleEntry u i N * swp u i)⁻¹ * (w * unipotentMiddleEntry u i c) with hY
      have hYz : Y ∈ CutUnitriangular u Set.univ := (CutUnitriangular u Set.univ).mul_mem
        ((CutUnitriangular u Set.univ).inv_mem (mem_cutUnitriangular_univ (swp_mul_unm_mul_swp_mem_ZS i hi1 hi2 N))) ((CutUnitriangular u Set.univ).mul_mem (mem_cutUnitriangular_univ hw.2) humz)
      have e3 : swp u i * ((parahoricDoubleCosetRep u l hl i (none, N))⁻¹ * (w * unipotentMiddleEntry u i c * lam u l hl i)) =
          (lam u l hl i)⁻¹ * (swp u i * Y) * lam u l hl i := by
        simp only [parahoricDoubleCosetRep, Option.elim, hY, mul_inv_rev, swp_inv_eq_self, mul_assoc, swp_mul_swp_mul_cancel]
      have hm := mid_small hd i (swp u i * Y)
        (by rw [← e3]; exact int_of hP ((ParahoricSubgroup u l hl (indicesExcept i)).mul_mem hs hq)) x y hx hy
      rw [swp_mul_val_apply] at hm
      have hsx : adjacentTransposition i x = y := by
        apply Fin.ext; rw [adjacentTransposition_val₂ i hi1 hi2 x, if_pos (by omega)]; omega
      rw [hsx, hYz.2.1, map_one] at hm
      exact lt_irrefl _ hm
    | some c' =>
      have e3 : (parahoricDoubleCosetRep u l hl i (some c', N))⁻¹ * (w * unipotentMiddleEntry u i c * lam u l hl i) =
          (lam u l hl i)⁻¹ * ((unipotentMiddleEntry u i c')⁻¹ * ((unipotentWithoutMiddleEntry u i N)⁻¹ * (w * unipotentMiddleEntry u i c))) * lam u l hl i := by
        simp only [parahoricDoubleCosetRep, Option.elim]; group
      have hm := mid_small hd i _ (by rw [← e3]; exact int_of hP hq) x y hx hy
      have hc' := unipotentMiddleEntry_mem_ZS (u := u) i c'
      have hu1 := (CutUnitriangular u Set.univ).inv_mem hc'
      have hn := mem_cutUnitriangular_univ (unm_mem_ZS (u := u) i N)
      have hu2 := (CutUnitriangular u Set.univ).inv_mem hn
      have hu3 := (CutUnitriangular u Set.univ).mul_mem (mem_cutUnitriangular_univ hw.2) humz
      have hyS : y.val ∉ indicesExcept i := fun h => h.2.2 hy
      rw [sup_add hu1 ((CutUnitriangular u Set.univ).mul_mem hu2 hu3) hxy, sup_add hu2 hu3 hxy, sup_add (mem_cutUnitriangular_univ hw.2) humz hxy,
        sup_inv hc' hxy, sup_inv hn hxy, (unm_mem_ZS i N).2.2 x y hxy hyS, hw.2.2.2 x y hxy hyS,
        unipotentMiddleEntry_mid i c' x y hx hy, unipotentMiddleEntry_mid i c x y hx hy] at hm
      have := fin_eq_of hd c c' (by convert hm using 2; ring)
      show some c' = some c
      rw [this]
  have ha := hpc _ hp
  simp only at ha
  subst ha
  refine ⟨N, ⟨by rw [← e]; exact hp, hz N⟩, fun N' hN' => ?_⟩
  have := hu (some c, N') (by
    show (parahoricDoubleCosetRep u l hl i (some c, N'))⁻¹ * (w * unipotentMiddleEntry u i c * lam u l hl i) ∈ _
    rw [e]; exact hN'.1)
  exact congrArg Prod.snd this

theorem trv_swp_mul_lam_mul_swp (hd : DegOne u l) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < 2 * Rank.r) (hP : ParahoricEntryCharacterisation u l hl i)
    (hcos : CosMid u l hl i) :
    IsConjTransversal (ParahoricSubgroup u l hl (indicesExcept i) ⊓ CutUnitriangular u (indicesExcept i)) (swp u i * lam u l hl i * swp u i)
      (fun N : {N : PairAcrossCut i → Fin l // NoMid N} => swp u i * unipotentWithoutMiddleEntry u i N * swp u i) := by
  have hs := swap_mem_parahoric i hi1 hi2 hP
  refine ⟨fun N => ⟨swap_conj_noMidUnipotent_mem_parahoric i hi1 hi2 hP N, swp_mul_unm_mul_swp_mem_ZS i hi1 hi2 N⟩, fun w hw => ?_⟩
  obtain ⟨⟨a, N⟩, hp, hu⟩ := rep_uniq i hi1 hi2 hcos (w * swp u i) ((ParahoricSubgroup u l hl (indicesExcept i)).mul_mem hw.1 hs)
  have e : ∀ N, (parahoricDoubleCosetRep u l hl i (none, N))⁻¹ * (w * swp u i * lam u l hl i) * swp u i =
      (swp u i * lam u l hl i * swp u i)⁻¹ * ((swp u i * unipotentWithoutMiddleEntry u i N * swp u i)⁻¹ * w) *
        (swp u i * lam u l hl i * swp u i) := fun N => by
    simp only [parahoricDoubleCosetRep, Option.elim]; group
  have hz : ∀ N : {N : PairAcrossCut i → Fin l // NoMid N}, (swp u i * lam u l hl i * swp u i)⁻¹ * ((swp u i * unipotentWithoutMiddleEntry u i N * swp u i)⁻¹ * w) *
      (swp u i * lam u l hl i * swp u i) ∈ CutUnitriangular u (indicesExcept i) := by
    intro N
    have hY := (CutUnitriangular u (indicesExcept i)).mul_mem ((CutUnitriangular u (indicesExcept i)).inv_mem (swp_mul_unm_mul_swp_mem_ZS i hi1 hi2 N)) hw.2
    rw [lam_eq, swp_mul_dgl_mul_swp]
    exact (diagonal_conj_mem_cutUnitriangular (hl := hl) (indicesExcept i) _ _ hY).2
  have hpn : ∀ q, (parahoricDoubleCosetRep u l hl i q)⁻¹ * (w * swp u i * lam u l hl i) ∈ ParahoricSubgroup u l hl (indicesExcept i) → q.1 = none := by
    rintro ⟨a, N⟩ hq
    cases a with
    | none => rfl
    | some c' =>
      exfalso
      obtain ⟨x, y, hx, hy⟩ := mid_pos i hi1 hi2
      set Y := (unipotentMiddleEntry u i c')⁻¹ * ((unipotentWithoutMiddleEntry u i N)⁻¹ * w) with hY
      have hYz : Y ∈ CutUnitriangular u Set.univ := (CutUnitriangular u Set.univ).mul_mem ((CutUnitriangular u Set.univ).inv_mem (unipotentMiddleEntry_mem_ZS i c'))
        ((CutUnitriangular u Set.univ).mul_mem ((CutUnitriangular u Set.univ).inv_mem (mem_cutUnitriangular_univ (unm_mem_ZS i N))) (mem_cutUnitriangular_univ hw.2))
      have e3 : (parahoricDoubleCosetRep u l hl i (some c', N))⁻¹ * (w * swp u i * lam u l hl i) =
          (lam u l hl i)⁻¹ * (Y * swp u i) * lam u l hl i := by
        simp only [parahoricDoubleCosetRep, Option.elim, hY]; group
      have hm := mid_small hd i (Y * swp u i) (by rw [← e3]; exact int_of hP hq) x y hx hy
      rw [mul_swp_val_apply] at hm
      have hsy : adjacentTransposition i y = x := by
        apply Fin.ext; rw [adjacentTransposition_val₂ i hi1 hi2 y, if_neg (by omega), if_pos hy]; omega
      rw [hsy, hYz.2.1, map_one] at hm
      exact lt_irrefl _ hm
  have ha := hpn _ hp
  simp only at ha
  subst ha
  refine ⟨N, ⟨by rw [← e]; exact (ParahoricSubgroup u l hl (indicesExcept i)).mul_mem hp hs, hz N⟩, fun N' hN' => ?_⟩
  have h1 : (parahoricDoubleCosetRep u l hl i (none, N'))⁻¹ * (w * swp u i * lam u l hl i) ∈ ParahoricSubgroup u l hl (indicesExcept i) := by
    have := (ParahoricSubgroup u l hl (indicesExcept i)).mul_mem hN'.1 hs
    rwa [← e, mul_assoc _ (swp u i) (swp u i), swp_mul_self, mul_one] at this
  exact congrArg Prod.snd (hu _ h1)

theorem form_mid (hd : DegOne u l) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < 2 * Rank.r)
    (hP : ∀ k : LocalGL₃ u, k ∈ ParahoricSubgroup u l hl (indicesExcept i) ↔ k ∈ KLf u ∧ ∀ b ∈ indicesExcept i, ∀ x y : Ixh, y.val < b → b ≤ x.val →
      Valued.v (k.val x y) < 1)
    (hcos : ∀ (A : Type) [AddCommGroup A] (f : LocalGL₃ u → A), IsRightInvariantUnder (ParahoricSubgroup u l hl (indicesExcept i)) f → ∀ x,
      doubleCosetOperator₄ (ParahoricSubgroup u l hl (indicesExcept i)) (ParahoricSubgroup u l hl (indicesExcept i)) (lam u l hl i) f x = stT u l hl (fun _ => 1) i f x) :
    ∃ F : Form (ParahoricSubgroup u l hl (indicesExcept i)) (ParahoricSubgroup u l hl (indicesExcept i) ⊓ CutUnitriangular u (indicesExcept i)) (lam u l hl i),
      ∀ a, ∀ j', j' ≠ i → F.m a * lam u l hl j' = lam u l hl j' * F.m a := by
  refine ⟨⟨Option (Fin l), inferInstance,
    fun a => a.elim (swp u i * lam u l hl i * swp u i) (fun c => unipotentMiddleEntry u i c * lam u l hl i),
    fun _ => {N : PairAcrossCut i → Fin l // NoMid N}, fun _ => inferInstance,
    fun a N => a.elim (swp u i * unipotentWithoutMiddleEntry u i N * swp u i) (fun _ => unipotentWithoutMiddleEntry u i N),
    fun a => ?_, fun a => ?_, fun A _ f hf x => ?_⟩, fun a j' hj => ?_⟩
  · cases a with
    | none => exact stab_s i hi1 hi2 hP
    | some c => exact stab_u i hi1 hi2 hP c
  · cases a with
    | none => exact trv_swp_mul_lam_mul_swp hd i hi1 hi2 hP hcos
    | some c => exact trv_unipotentMiddleEntry_mul_lam hd i hi1 hi2 hP hcos c
  · rw [hcos A f hf x, mid_eq i hi1 hi2, Fintype.sum_option]; rfl
  · cases a with
    | none => exact comm_s i j' hj
    | some c => exact comm_u i j' hj c
end main
end TransversalOperatorCommutation
end UnitaryCusps
end
end
section
open scoped Classical Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps
namespace TransversalOperatorCommutation
open UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

end TransversalOperatorCommutation
end UnitaryCusps
namespace UnitaryVanishing
open UnitaryCusps.TransversalOperatorCommutation
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
variable [Rank]

theorem uOperatorsCommute_of_cosets (h : UnitaryVanishing.LevelDoubleCosetDecomposition) (hT : UnitaryVanishing.ParahoricDoubleCosetDecomposition) : UnitaryVanishing.UOperatorsCommute := by
  intro E _ _ u l hl hd S hS A _ f j j' hj hj' hf
  refine ⟨rInv_dcOp_of_rInv hf _, ?_⟩
  by_cases hjj : j = j'
  · subst hjj; rfl
  have hP := (h E u l hl hd S).1
  have vtx : ∀ k, k ≤ 2 * Rank.r → (∀ b : ℕ, 1 ≤ b → b < 2 * Rank.r → b ∉ S → b ≠ k) →
      ∃ F : Form (ParahoricSubgroup u l hl S) (ParahoricSubgroup u l hl S ⊓ CutUnitriangular u S) (lam u l hl k), ∀ a, F.m a = lam u l hl k := by
    intro k hk hb
    have hv : IsLevelVertex S k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · exact Or.inl h0
      rcases lt_or_eq_of_le hk with h1 | h1
      · by_cases hkS : k ∈ S
        · exact Or.inr (Or.inr ⟨hkS, h1⟩)
        · exact absurd rfl (hb k h0 h1 hkS)
      · exact Or.inr (Or.inl h1)
    exact exists_form_m_eq_lam hP k hb fun A _ f hf x => ((h E u l hl hd S).2.2 A f k hv hf x).1
  have vt : ∀ k, k ≤ 2 * Rank.r → (S = sAll ∨ ∃ i, S = indicesExcept i ∧ k ≠ i) →
      (∀ b : ℕ, 1 ≤ b → b < 2 * Rank.r → b ∉ S → b ≠ k) := by
    rintro k _ (rfl | ⟨i, rfl, hki⟩) b h1 h2 hbS
    · exact absurd ⟨h1, h2⟩ hbS
    · intro e; subst e
      exact hbS ⟨h1, h2, hki⟩
  rcases hS with rfl | ⟨i, hi1, hi2, rfl⟩
  · obtain ⟨F, hF⟩ := vtx j hj (vt j hj (Or.inl rfl))
    obtain ⟨F', hF'⟩ := vtx j' hj' (vt j' hj' (Or.inl rfl))
    exact doubleCosetOp_comm inf_le_left F F' (fun a b => by rw [hF, hF']; exact lam_comm j j') hf
  · by_cases hji : j = i
    · subst hji
      obtain ⟨F, hF⟩ := form_mid hd j hi1 hi2 hP fun A _ f hf x => ((hT E u l hl hd A f j hi1 hi2 hf x)).1
      obtain ⟨F', hF'⟩ := vtx j' hj' (vt j' hj' (Or.inr ⟨j, rfl, Ne.symm hjj⟩))
      exact doubleCosetOp_comm inf_le_left F F' (fun a b => by rw [hF']; exact hF a j' (Ne.symm hjj)) hf
    by_cases hji' : j' = i
    · subst hji'
      obtain ⟨F, hF⟩ := vtx j hj (vt j hj (Or.inr ⟨j', rfl, hji⟩))
      obtain ⟨F', hF'⟩ := form_mid hd j' hi1 hi2 hP fun A _ f hf x => ((hT E u l hl hd A f j' hi1 hi2 hf x)).1
      exact doubleCosetOp_comm inf_le_left F F' (fun a b => by rw [hF]; exact (hF' b j hji).symm) hf
    obtain ⟨F, hF⟩ := vtx j hj (vt j hj (Or.inr ⟨i, rfl, hji⟩))
    obtain ⟨F', hF'⟩ := vtx j' hj' (vt j' hj' (Or.inr ⟨i, rfl, hji'⟩))
    exact doubleCosetOp_comm inf_le_left F F' (fun a b => by rw [hF, hF']; exact lam_comm j j') hf

end UnitaryVanishing
end
end
