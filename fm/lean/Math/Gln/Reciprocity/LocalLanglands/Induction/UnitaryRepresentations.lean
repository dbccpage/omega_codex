import Gln.Reciprocity.LocalLanglands.Compatibility.GroupPropositions
import Gln.Reciprocity.LocalLanglands.Induction.Burnside

open Matrix
open scoped Classical ComplexConjugate ComplexOrder Kronecker

noncomputable section
namespace LocalLanglandsTheory
namespace Reps

variable {D : Datum} {K : Type} [Field K] {ε : K →+* Qb}

def sub (D : Datum) (ε : K →+* Qb) : Subgroup D.Z where
  carrier := {g | D.H ε g}
  one_mem' := fun a => by simp
  mul_mem' := fun {g h} hg hh a => by rw [map_mul, AlgEquiv.mul_apply, hh a, hg a]
  inv_mem' := fun {g} hg a => by
    conv_lhs => rw [← hg a]
    rw [← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, AlgEquiv.one_apply]

theorem H_one : D.H ε 1 := (sub D ε).one_mem
theorem H_mul {g h : D.Z} (hg : D.H ε g) (hh : D.H ε h) : D.H ε (g * h) := (sub D ε).mul_mem hg hh
theorem H_inv {g : D.Z} (hg : D.H ε g) : D.H ε g⁻¹ := (sub D ε).inv_mem hg

theorem rep_inv {n : ℕ} {ρ : D.Z → Mat n} (h : D.IsRep ε ρ) {g : D.Z} (hg : D.H ε g) : ρ g⁻¹ = (ρ g)ᴴ := by
  have h1 : ρ g * ρ g⁻¹ = 1 := by rw [← h.mul _ _ hg (H_inv hg), mul_inv_cancel, h.one]
  rw [← one_mul (ρ g⁻¹), ← h.unitary g hg, mul_assoc, h1, mul_one]

def hom {n : ℕ} {ρ : D.Z → Mat n} (h : D.IsRep ε ρ) : sub D ε →* Mat n where
  toFun g := ρ g
  map_one' := h.one
  map_mul' g k := h.mul _ _ g.2 k.2

theorem isChar_of {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (hn : Fintype.card ι = n) (ρ : D.Z → Matrix ι ι ℂ) (f : D.Z → ℂ)
    (h1 : ρ 1 = 1) (hm : ∀ g h, D.H ε g → D.H ε h → ρ (g * h) = ρ g * ρ h) (hu : ∀ g, D.H ε g → (ρ g)ᴴ * ρ g = 1)
    (hc : ∀ i j, ContinuousOn (fun g => ρ g i j) {g | D.H ε g}) (ht : ∀ g, D.H ε g → (ρ g).trace = f g) : D.IsChar ε n f := by
  let e := (Fintype.equivFinOfCardEq hn).symm
  refine ⟨fun g => (ρ g).submatrix e e, ⟨?_, fun g h hg hh => ?_, fun g hg => ?_, ?_⟩, fun g hg => ?_⟩
  · rw [h1, submatrix_one_equiv]
  · rw [hm g h hg hh, submatrix_mul_equiv]
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, hu g hg, submatrix_one_equiv]
  · exact continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => hc _ _
  · rw [← ht g hg]; exact Equiv.sum_comp e fun i => ρ g i i

theorem entry {n : ℕ} {ρ : D.Z → Mat n} (h : D.IsRep ε ρ) (i j : Fin n) : ContinuousOn (fun g => ρ g i j) {g | D.H ε g} :=
  continuousOn_pi.1 (continuousOn_pi.1 h.cont i) j

theorem add (n m : ℕ) (f g : D.Z → ℂ) (hf : D.IsChar ε n f) (hg : D.IsChar ε m g) : D.IsChar ε (n + m) (f + g) := by
  obtain ⟨ρ, hρ, h1⟩ := hf
  obtain ⟨σ, hσ, h2⟩ := hg
  refine isChar_of (ι := Fin n ⊕ Fin m) (by simp) (fun x => fromBlocks (ρ x) 0 0 (σ x)) _ ?_ (fun x y hx hy => ?_) (fun x hx => ?_) ?_ fun x hx => ?_
  · rw [hρ.one, hσ.one, fromBlocks_one]
  · simp [fromBlocks_multiply, hρ.mul x y hx hy, hσ.mul x y hx hy]
  · simp [fromBlocks_conjTranspose, fromBlocks_multiply, hρ.unitary x hx, hσ.unitary x hx]
  · rintro (i | i) (j | j)
    · exact entry hρ i j
    · exact continuousOn_const
    · exact continuousOn_const
    · exact entry hσ i j
  · rw [Pi.add_apply, ← h1 x hx, ← h2 x hx]; simp [trace]

theorem mul (n m : ℕ) (f g : D.Z → ℂ) (hf : D.IsChar ε n f) (hg : D.IsChar ε m g) : D.IsChar ε (n * m) (f * g) := by
  obtain ⟨ρ, hρ, h1⟩ := hf
  obtain ⟨σ, hσ, h2⟩ := hg
  refine isChar_of (ι := Fin n × Fin m) (by simp) (fun x => ρ x ⊗ₖ σ x) _ ?_ (fun x y hx hy => ?_) (fun x hx => ?_) ?_ fun x hx => ?_
  · rw [hρ.one, hσ.one, one_kronecker_one]
  · rw [hρ.mul x y hx hy, hσ.mul x y hx hy, mul_kronecker_mul]
  · rw [conjTranspose_kronecker, ← mul_kronecker_mul, hρ.unitary x hx, hσ.unitary x hx, one_kronecker_one]
  · rintro ⟨i, k⟩ ⟨j, l⟩
    exact (entry hρ i j).mul (entry hσ k l)
  · rw [Pi.mul_apply, ← h1 x hx, ← h2 x hx, trace_kronecker]

theorem inv (n : ℕ) (f : D.Z → ℂ) (hf : D.IsChar ε n f) :
    D.IsChar ε n (fun g => f g⁻¹) ∧ (∀ g, D.H ε g → f g⁻¹ = conj (f g)) ∧ ∀ g h, D.H ε g → D.H ε h → f (h⁻¹ * g * h) = f g := by
  obtain ⟨ρ, hρ, h1⟩ := hf
  refine ⟨isChar_of (ι := Fin n) (by simp) (fun x => (ρ x⁻¹)ᵀ) _ ?_ (fun x y hx hy => ?_) (fun x hx => ?_) (fun i j => ?_) fun x hx => ?_,
    fun g hg => ?_, fun g h hg hh => ?_⟩
  · rw [inv_one, hρ.one, transpose_one]
  · rw [_root_.mul_inv_rev, hρ.mul _ _ (H_inv hy) (H_inv hx), transpose_mul]
  · have : (ρ x⁻¹)ᵀᴴ = (ρ x⁻¹)ᴴᵀ := rfl
    rw [this, ← transpose_mul, mul_eq_one_comm.1 (hρ.unitary _ (H_inv hx)), transpose_one]
  · exact (entry hρ j i).comp continuous_inv.continuousOn fun x hx => H_inv hx
  · rw [trace_transpose, h1 _ (H_inv hx)]
  · rw [← h1 _ (H_inv hg), rep_inv hρ hg, trace_conjTranspose, h1 g hg]; rfl
  · rw [← h1 _ (H_mul (H_mul (H_inv hh) hg) hh), hρ.mul _ _ (H_mul (H_inv hh) hg) hh, trace_mul_comm, ← hρ.mul _ _ hh (H_mul (H_inv hh) hg),
      mul_inv_cancel_left, h1 g hg]

theorem ind (E : Type) [Field E] (ε' : E →+* Qb) (T : Type) [Fintype T] (y : T → D.Z) (n : ℕ) (f : D.Z → ℂ) (ho : IsOpen {g | D.H ε' g})
    (hy : ∀ t, D.H ε (y t)) (hu : ∀ g, D.H ε g → ∃! t, D.H ε' ((y t)⁻¹ * g)) (hf : D.IsChar ε' n f) :
    D.IsChar ε (Fintype.card T * n) fun g => ∑ t, if D.H ε' ((y t)⁻¹ * g * y t) then f ((y t)⁻¹ * g * y t) else 0 := by
  obtain ⟨ρ, hρ, h1⟩ := hf
  let r : D.Z → Mat n := fun g => if D.H ε' g then ρ g else 0
  have r1 : ∀ g, D.H ε' g → r g = ρ g := fun g hg => if_pos hg
  have r0 : ∀ g, ¬ D.H ε' g → r g = 0 := fun g hg => if_neg hg
  have rm : ∀ g h, D.H ε' h → r (g * h) = r g * r h := by
    intro g h hh
    by_cases hg : D.H ε' g
    · rw [r1 _ (H_mul hg hh), r1 _ hg, r1 _ hh, hρ.mul _ _ hg hh]
    · rw [r0 g hg, zero_mul, r0]
      intro h'; apply hg; simpa using H_mul h' (H_inv hh)
  have ri : ∀ g, r g⁻¹ = (r g)ᴴ := by
    intro g
    by_cases hg : D.H ε' g
    · rw [r1 _ hg, r1 _ (H_inv hg), rep_inv hρ hg]
    · rw [r0 g hg, conjTranspose_zero, r0]
      intro h'; apply hg; simpa using H_inv h'
  have rc : Continuous r := by
    have hcl : IsClosed {g | D.H ε' g} := (sub D ε').isClosed_of_isOpen ho
    rw [continuous_iff_continuousAt]
    intro g
    by_cases hg : D.H ε' g
    · exact (hρ.cont.congr r1).continuousAt (ho.mem_nhds hg)
    · exact (continuousOn_const.congr (s := {g | D.H ε' g}ᶜ) r0).continuousAt (hcl.isOpen_compl.mem_nhds hg)
  let R : D.Z → Matrix (T × Fin n) (T × Fin n) ℂ := fun g => Matrix.of fun p q => r ((y p.1)⁻¹ * g * y q.1) p.2 q.2
  have R1 : R 1 = 1 := by
    ext ⟨t, i⟩ ⟨s, j⟩
    by_cases h : t = s
    · subst h
      simp [R, r1 1 H_one, hρ.one, one_apply]
    · have : ¬ D.H ε' ((y t)⁻¹ * y s) := fun h' => h ((hu _ (hy s)).unique h' (by simpa using H_one))
      simp [R, r0 _ this, one_apply, h]
  have Rm : ∀ g h, D.H ε h → R (g * h) = R g * R h := by
    intro g h hh
    ext ⟨t, i⟩ ⟨u, j⟩
    obtain ⟨s, hs, hs'⟩ := hu _ (H_mul hh (hy u))
    rw [mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single s]
    · have : (y t)⁻¹ * (g * h) * y u = ((y t)⁻¹ * g * y s) * ((y s)⁻¹ * (h * y u)) := by group
      simp only [R, of_apply]
      rw [this, rm _ _ hs, mul_apply, mul_assoc (y s)⁻¹]
    · intro s' _ hne
      have : ¬ D.H ε' ((y s')⁻¹ * h * y u) := fun h' => hne (hs' s' (by rwa [mul_assoc] at h'))
      simp [R, r0 _ this]
    · simp
  have Ri : ∀ g, (R g)ᴴ = R g⁻¹ := by
    intro g
    ext ⟨t, i⟩ ⟨u, j⟩
    have : (y t)⁻¹ * g⁻¹ * y u = ((y u)⁻¹ * g * y t)⁻¹ := by group
    simp only [R, of_apply, conjTranspose_apply]
    rw [this, ri, conjTranspose_apply]
  refine isChar_of (ι := T × Fin n) (by simp) R _ R1 (fun g h _ hh => Rm g h hh) (fun g hg => by rw [Ri, ← Rm _ _ hg, inv_mul_cancel, R1])
    (fun p q => ?_) fun g _ => ?_
  · have : Continuous fun g => r ((y p.1)⁻¹ * g * y q.1) := rc.comp (by fun_prop)
    exact (this.matrix_elem p.2 q.2).continuousOn
  · rw [trace, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    change (r ((y t)⁻¹ * g * y t)).trace = _
    split_ifs with h
    · rw [r1 _ h, h1 _ h]
    · rw [r0 _ h, trace_zero]

theorem ker (n : ℕ) (ρ : D.Z → Mat n) (g : D.Z) (hρ : D.IsRep ε ρ) (hg : D.H ε g) (ht : (ρ g).trace = n) : ρ g = 1 := by
  rw [← sub_eq_zero, ← trace_conjTranspose_mul_self_eq_zero_iff]
  simp [conjTranspose_sub, sub_mul, mul_sub, hρ.unitary g hg, ht]

theorem isChar_frame {n a : ℕ} {ρ : D.Z → Mat n} (hρ : D.IsRep ε ρ) (U : Matrix (Fin n) (Fin a) ℂ) (h1 : Uᴴ * U = 1)
    (h2 : ∀ g, D.H ε g → U * (Uᴴ * (ρ g * U)) = ρ g * U) : D.IsChar ε a fun g => (ρ g * (U * Uᴴ)).trace := by
  refine ⟨fun g => Uᴴ * (ρ g * U), ⟨?_, fun g h hg hh => ?_, fun g hg => ?_, ?_⟩, fun g _ => ?_⟩
  · rw [hρ.one, Matrix.one_mul, h1]
  · simp only [Matrix.mul_assoc, h2 h hh, hρ.mul g h hg hh]
  · simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, h2 g hg]
    rw [← Matrix.mul_assoc (ρ g)ᴴ, hρ.unitary g hg, Matrix.one_mul, h1]
  · have : Continuous fun X : Mat n => Uᴴ * (X * U) := continuous_const.matrix_mul (continuous_id.matrix_mul continuous_const)
    exact this.comp_continuousOn hρ.cont
  · rw [trace_mul_comm, Matrix.mul_assoc]

theorem irr (n : ℕ) (ρ : D.Z → Mat n) (hρ : D.IsRep ε ρ) :
    (∀ V : Submodule ℂ (Fin n → ℂ), (∀ g, D.H ε g → ∀ y ∈ V, ρ g *ᵥ y ∈ V) → V = ⊥ ∨ V = ⊤) ↔
    ¬ ∃ a b f g, 0 < a ∧ 0 < b ∧ D.IsChar ε a f ∧ D.IsChar ε b g ∧ ∀ h, D.H ε h → (ρ h).trace = f h + g h := by
  constructor
  · rintro h ⟨a, b, f, g, ha, hb, ⟨σ, hσ, h1⟩, ⟨τ, hτ, h2⟩, ht⟩
    exact not_sum ha hb (hom hρ) (hom hσ) (hom hτ) (fun V hV => h V fun x hx => hV ⟨x, hx⟩) fun x => by
      have := ht x x.2
      rw [← h1 x x.2, ← h2 x x.2] at this
      exact this
  · intro h V hV
    by_contra hc
    rw [not_or] at hc
    obtain ⟨a, b, U, W, ha, hb, u, w, uw, hX⟩ := exists_frames (ρ '' {g | D.H ε g})
      (by rintro _ ⟨g, hg, rfl⟩; exact ⟨g⁻¹, H_inv hg, rep_inv hρ hg⟩) V (by rintro _ ⟨g, hg, rfl⟩; exact hV g hg) hc.1 hc.2
    refine h ⟨a, b, _, _, ha, hb, isChar_frame hρ U u fun g hg => (hX _ ⟨g, hg, rfl⟩).1,
      isChar_frame hρ W w fun g hg => (hX _ ⟨g, hg, rfl⟩).2, fun x _ => ?_⟩
    rw [← trace_add, ← mul_add, uw, mul_one]

end Reps

theorem s_reps : St_reps := fun _ _ _ _ =>
  ⟨Reps.add, Reps.mul, Reps.inv, fun E _ ε' T _ y n f ho _ hy hu hf => Reps.ind E ε' T y n f ho hy hu hf, Reps.ker, Reps.irr⟩

end LocalLanglandsTheory
