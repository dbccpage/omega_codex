import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.SchemeStatements

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open Matrix NumberField
open ShtukaTheory.Abelian (HomologyBasisIndex intMat)

namespace KeyAux

section cast
variable (R : Type) [Field R] [CharZero R] {l m n : Type}

theorem rat_mul [Fintype m] (a : Matrix l m ℚ) (b : Matrix m n ℚ) : rat R (a * b) = rat R a * rat R b :=
  Matrix.map_mul (f := Rat.castHom R)

theorem rat_add (a b : Matrix m n ℚ) : rat R (a + b) = rat R a + rat R b := Matrix.ext fun _ _ => Rat.cast_add _ _

theorem rat_smul (c : ℚ) (a : Matrix m n ℚ) : rat R (c • a) = (c : R) • rat R a := Matrix.ext fun _ _ => Rat.cast_mul _ _

omit [CharZero R] in
theorem rat_zero : rat R (0 : Matrix m n ℚ) = 0 := Matrix.ext fun _ _ => Rat.cast_zero

omit [CharZero R] in
theorem rat_one [DecidableEq n] : rat R (1 : Matrix n n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one

omit [CharZero R] in
theorem rat_int (a : Matrix m n ℤ) : rat R (intMat ℚ a) = intMat R a := Matrix.ext fun _ _ => Rat.cast_intCast _

def inter [Fintype m] [Fintype n] (x : Matrix n n R) (y : Matrix m m R) : Submodule ℚ (Matrix m n ℚ) where
  carrier := {a | rat R a * x = y * rat R a}
  zero_mem' := by
    change rat R 0 * x = y * rat R 0
    rw [rat_zero, Matrix.zero_mul, Matrix.mul_zero]
  add_mem' {a b} (h : rat R a * x = y * rat R a) (h' : rat R b * x = y * rat R b) := by
    change rat R (a + b) * x = y * rat R (a + b)
    rw [rat_add, Matrix.add_mul, Matrix.mul_add, h, h']
  smul_mem' c a (h : rat R a * x = y * rat R a) := by
    change rat R (c • a) * x = y * rat R (c • a)
    rw [rat_smul, Matrix.smul_mul, Matrix.mul_smul, h]
end cast

theorem up_mul {g : ℕ} (u v : GL (HomologyBasisIndex g) ℤ_[2]) (h : u * v = 1) : up u * up v = 1 := by
  have e : up (u * v) = up u * up v := Matrix.map_mul (f := PadicInt.Coe.ringHom)
  rw [← e, h]
  exact Matrix.map_one _ PadicInt.coe_zero PadicInt.coe_one

theorem hom_all (hH : StHom) {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {j : Matrix n n ℝ}
    {j' : Matrix n' n' ℝ} (T : Tor j) (T' : Tor j') : ∃ c : Finset ℂ, ∀ σ ∈ fix (c : Set ℂ), ∀ w w', T.Gal σ w → T'.Gal σ w' →
      ∀ m : Matrix n' n ℚ, rat ℝ m * j = j' * rat ℝ m → rat ℚ_[2] m * w = w' * rat ℚ_[2] m := by
  classical
  obtain ⟨s, hs⟩ : (inter ℝ j j').FG := IsNoetherian.noetherian _
  have hm : ∀ m : s, m.1 ∈ inter ℝ j j' := fun m => hs ▸ Submodule.subset_span m.2
  choose c hc using fun m : s => (hH n n' j j' T T' m.1 (hm m)).2
  refine ⟨Finset.univ.biUnion c, fun σ hσ w w' h h' m hj => ?_⟩
  have le : inter ℝ j j' ≤ inter ℚ_[2] w w' := by
    rw [← hs, Submodule.span_le]
    intro m hm
    refine hc ⟨m, hm⟩ σ (fixingSubgroup_antitone _ _ ?_ hσ) w w' h h'
    exact Finset.coe_subset.2 (Finset.subset_biUnion_of_mem c (Finset.mem_univ _))
  exact le hj

theorem exists_gal (hG : StGal) {n : Type} [Fintype n] [DecidableEq n] {j : Matrix n n ℝ} (T : Tor j) :
    ∃ c : Finset ℂ, ∀ σ ∈ fix (c : Set ℂ), ∃ w, T.Gal σ w := by
  obtain ⟨c, hc⟩ := T.M.gen
  obtain ⟨_, -, -, -, h⟩ := hG n j T
  exact ⟨c, fun σ hσ => (h σ (hc σ hσ)).elim fun _ h => ⟨_, h⟩⟩

section blocks
variable {k m n : Type} [Field k] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

structure Split (i₀ i₁ : Matrix m n k) (p₀ p₁ : Matrix n m k) : Prop where
  h00 : p₀ * i₀ = 1
  h01 : p₀ * i₁ = 0
  h10 : p₁ * i₀ = 0
  h11 : p₁ * i₁ = 1
  sum : i₀ * p₀ + i₁ * p₁ = 1

theorem Split.map (R : Type) [Field R] [CharZero R] {i₀ i₁ : Matrix m n ℚ} {p₀ p₁ : Matrix n m ℚ} (h : Split i₀ i₁ p₀ p₁) :
    Split (rat R i₀) (rat R i₁) (rat R p₀) (rat R p₁) where
  h00 := by rw [← rat_mul, h.h00, rat_one]
  h01 := by rw [← rat_mul, h.h01, rat_zero]
  h10 := by rw [← rat_mul, h.h10, rat_zero]
  h11 := by rw [← rat_mul, h.h11, rat_one]
  sum := by rw [← rat_mul, ← rat_mul, ← rat_add, h.sum, rat_one]

variable {i₀ i₁ : Matrix m n k} {p₀ p₁ : Matrix n m k} (h : Split i₀ i₁ p₀ p₁)
include h

theorem Split.proj {U : Matrix m m k} {w w' : Matrix n n k} (e : i₀ * w = U * i₀) (e' : i₁ * w' = U * i₁) : p₀ * U = w * p₀ := by
  rw [← Matrix.mul_one U, ← h.sum, Matrix.mul_add, ← Matrix.mul_assoc U, ← Matrix.mul_assoc U, ← e, ← e', Matrix.mul_add]
  simp only [← Matrix.mul_assoc, h.h00, h.h01, Matrix.one_mul, Matrix.zero_mul, add_zero]

theorem Split.left {γ : Matrix m m k} (c : Commute γ (i₀ * p₀)) : p₀ * γ * i₀ * p₀ = p₀ * γ := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, c.eq]
  simp only [← Matrix.mul_assoc, h.h00, Matrix.one_mul]

theorem Split.right {γ : Matrix m m k} {i : Matrix m n k} (c : Commute γ (i * p₀)) : i * (p₀ * γ * i₀) = γ * i := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← c.eq]
  simp only [Matrix.mul_assoc, h.h00, Matrix.mul_one]

theorem Split.corner {γ X : Matrix m m k} (c₀ : Commute γ (i₀ * p₀)) (c₁ : Commute γ (i₁ * p₀)) (c : Commute γ X) :
    Commute (p₀ * X * i₁) (p₀ * γ * i₀) := by
  change _ * _ = _ * _
  rw [Matrix.mul_assoc (p₀ * X), h.right c₁, ← Matrix.mul_assoc (p₀ * γ * i₀), ← Matrix.mul_assoc (p₀ * γ * i₀), h.left c₀,
    Matrix.mul_assoc p₀ γ, c.eq]
  simp only [Matrix.mul_assoc]

theorem Split.extend {γ : Matrix m m k} {c : Matrix n n k} (c₀ : Commute γ (i₀ * p₀)) (hc : Commute c (p₀ * γ * i₀)) :
    Commute γ (i₀ * c * p₀) := by
  change _ * _ = _ * _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h.right c₀, Matrix.mul_assoc i₀ _ c, ← hc.eq, Matrix.mul_assoc (i₀ * c), ← h.left c₀,
    h.left c₀, Matrix.mul_assoc i₀, Matrix.mul_assoc c, h.left c₀, Matrix.mul_assoc i₀]

theorem Split.restrict {r c : Matrix n n k} (hc : Commute (i₀ * r * p₀ + i₁ * r * p₁) (i₀ * c * p₀)) : Commute r c := by
  have e : (i₀ * r * p₀ + i₁ * r * p₁) * i₀ = i₀ * r := by
    simp only [Matrix.add_mul, Matrix.mul_assoc, h.h00, h.h10, Matrix.mul_one, Matrix.mul_zero, add_zero]
  have e' := congrArg (fun x => p₀ * (x * i₀)) hc.eq
  beta_reduce at e'
  rw [Matrix.mul_assoc (i₀ * c * p₀), e, ← Matrix.mul_assoc _ (i₀ * c), ← Matrix.mul_assoc _ i₀ c, e, Matrix.mul_assoc _ p₀ i₀,
    Matrix.mul_assoc _ p₀ (i₀ * r), ← Matrix.mul_assoc p₀ i₀ r, h.h00] at e'
  change r * c = c * r
  simpa only [← Matrix.mul_assoc, h.h00, Matrix.one_mul, Matrix.mul_one] using e'

theorem Split.quot {U V : Matrix m m k} {w w' : Matrix n n k} (e : i₀ * w = U * i₀) (e' : i₁ * w' = U * i₁) (hU : U * V = 1) :
    w * (p₀ * (V * (i₀ * p₁) * U) * i₁) = w' ∧ ∀ d, Commute w d → Commute w' d → Commute (p₀ * (V * (i₀ * p₁) * U) * i₁) d := by
  have e₁ : p₀ * (V * (i₀ * p₁) * U) * i₁ = p₀ * V * i₀ * w' := by
    simp only [Matrix.mul_assoc, ← e']
    rw [← Matrix.mul_assoc p₁, h.h11, Matrix.one_mul]
  have e₂ : w * (p₀ * V * i₀) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h.proj e e', Matrix.mul_assoc p₀, hU, Matrix.mul_one, h.h00]
  rw [e₁]
  refine ⟨by rw [← Matrix.mul_assoc, e₂, Matrix.one_mul], fun d hd hd' => Commute.mul_left ?_ hd'⟩
  exact Commute.units_inv_left (u := ⟨w, _, e₂, mul_eq_one_comm.1 e₂⟩) hd
end blocks

end KeyAux

open KeyAux in
theorem key (hPB : DelignePrincipleBCompactBase) (hN : StN) (hG : StGal) (hH : StHom) (hL : StLarge) (hD : StDatum) (hF : StFixed) (hS : StScalar)
    (hSp : StSpan) : Key := by
  intro F _ _ _ N z ψ ψ' j j' T T' tw
  obtain ⟨lf, li, -⟩ := hL ℂ
  obtain ⟨c₁, h₁⟩ := exists_gal hG T
  obtain ⟨c₂, h₂⟩ := exists_gal hG T'
  obtain ⟨c₃, h₃⟩ := hom_all hH T T
  obtain ⟨c₄, h₄⟩ := hom_all hH T' T'
  have l₀ := li _ _ (li _ _ (lf c₁) (lf c₂)) (li _ _ (lf c₃) (lf c₄))
  by_cases hj : j' = j
  · obtain ⟨c₅, h₅⟩ := hom_all hH T T'
    refine ⟨_, li _ _ l₀ (lf c₅), ?_⟩
    rintro σ ⟨⟨⟨s₁, s₂⟩, s₃, -⟩, s₅⟩
    obtain ⟨w, hw⟩ := h₁ σ s₁
    obtain ⟨w', hw'⟩ := h₂ σ s₂
    refine ⟨w, w', hw, hw', fun a => (h₃ σ s₃ w w hw hw _ (tw.herm.comm a).eq.symm).symm, 1,
      Submodule.subset_span ⟨1, by beta_reduce; rw [map_one, rat_one]⟩, ?_⟩
    have := h₅ σ s₅ w w' hw hw' 1 (by rw [hj, rat_one, Matrix.one_mul, Matrix.mul_one])
    rw [rat_one, Matrix.one_mul, Matrix.mul_one] at this
    rw [this, Matrix.mul_one]
  obtain ⟨g, D, i, p, hpi, hsum, hi₀, hi₁, hA, hX⟩ := hD F N z ψ ψ' j j' tw hj
  have sp : Split (i 0) (i 1) (p 0) (p 1) :=
    ⟨by simpa using hpi 0 0, by simpa using hpi 0 1, by simpa using hpi 1 0, by simpa using hpi 1 1, by rwa [Fin.sum_univ_two] at hsum⟩
  obtain ⟨T₀, c₅, h₅⟩ := hN.1 g D.τ₀ D.mem
  obtain ⟨c₆, h₆⟩ := hom_all hH T T₀
  obtain ⟨c₇, h₇⟩ := hom_all hH T' T₀
  obtain ⟨H, lH, hH'⟩ := hPB g D
  refine ⟨_, li _ _ l₀ (li _ _ (li _ _ (lf c₅) lH) (li _ _ (lf c₆) (lf c₇))), ?_⟩
  rintro σ ⟨⟨⟨s₁, s₂⟩, s₃, s₄⟩, ⟨s₅, sH⟩, s₆, s₇⟩
  obtain ⟨w, hw⟩ := h₁ σ s₁
  obtain ⟨w', hw'⟩ := h₂ σ s₂
  obtain ⟨u, hu, hu'⟩ := h₅ σ s₅
  obtain ⟨Γ', fi, hΓ⟩ := hH' σ sH u hu
  obtain ⟨q₁, q₂⟩ := (sp.map ℚ_[2]).quot (h₆ σ s₆ w _ hw hu' _ hi₀) (h₇ σ s₇ w' _ hw' hu' _ hi₁) (up_mul u u⁻¹ (mul_inv_cancel u))
  refine ⟨w, w', hw, hw', fun a => (h₃ σ s₃ w w hw hw _ (tw.herm.comm a).eq.symm).symm, _, ?_, q₁.symm⟩
  have cast : ∀ (R : Type) [Field R] [CharZero R] (γ : D.Γ) (f : Mx g ℚ), Commute (intMat ℚ γ.1.1) f → Commute (intMat R γ.1.1) (rat R f) :=
    fun R _ _ γ f h => by
      have := congrArg (rat R) h.eq
      rwa [rat_mul, rat_mul, rat_int] at this
  refine Submodule.span_mono ?_ (hSp ℚ_[2] N {d | ((∀ a, Commute d (z a)) ∧ Commute j (rat ℝ d)) ∨
    ∃ γ ∈ Γ', d = p 0 * intMat ℚ γ.1.1 * i 0} _ ?_)
  · rintro _ ⟨c, hc, rfl⟩
    obtain ⟨a, rfl⟩ := hS F N z ψ j c tw.herm (fun d h h' => hc d (.inl ⟨h, h'⟩)) fun j₁ hj₁ => by
      obtain ⟨τ, hτ, e⟩ := hX j₁ hj₁
      have := hF g D Γ' (rat ℝ (i 0 * c * p 0)) fi
        (fun γ hγ => cast ℝ γ _ (sp.extend (γ.2.2 _ (hA 0 0)) (hc _ (.inr ⟨γ, hγ, rfl⟩)))) τ hτ
      rw [e, Fin.sum_univ_two, rat_mul, rat_mul] at this
      exact (sp.map ℝ).restrict this
    exact ⟨a, rfl⟩
  · rintro d (⟨h, h'⟩ | ⟨γ, hγ, rfl⟩)
    · have h'' : Commute (j' - j) (rat ℝ d) := by
        refine Submodule.span_induction (p := fun x _ => Commute x (rat ℝ d)) ?_ (Commute.zero_left _) (fun _ _ _ _ => Commute.add_left)
          (fun r _ _ hx => hx.smul_left r) tw.sub
        rintro _ ⟨a, rfl⟩
        have := congrArg (rat ℝ) (h a).eq
        rw [rat_mul, rat_mul] at this
        exact this.symm
      have h''' := h''.add_left h'
      rw [sub_add_cancel] at h'''
      exact q₂ _ (h₃ σ s₃ w w hw hw d h'.eq.symm).symm (h₄ σ s₄ w' w' hw' hw' d h'''.eq.symm).symm
    · have a₀ := cast ℚ_[2] γ _ (γ.2.2 _ (hA 0 0))
      have a₁ := cast ℚ_[2] γ _ (γ.2.2 _ (hA 1 0))
      have a₂ := hΓ _ (hA 0 1) γ hγ
      rw [rat_mul] at a₀ a₁ a₂
      rw [rat_mul, rat_mul, rat_int]
      exact (sp.map ℚ_[2]).corner a₀ a₁ a₂

end AbelianMotives.ClassicalResults₂.HalfTwist₂
