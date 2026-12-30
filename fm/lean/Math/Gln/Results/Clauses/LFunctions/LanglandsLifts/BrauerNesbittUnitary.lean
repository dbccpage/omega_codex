import Gln.Results.Clauses.LFunctions.LanglandsLifts.Steps
import Gln.Reciprocity.LocalLanglands.Induction.Burnside
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix
open scoped Classical ComplexOrder

noncomputable section
namespace MainClauses.ArithmeticGeometry.Lift
namespace UnitaryBrauerNesbitt
open WeilDeligneTheory (Mat Irred trc IrreducibleCharacters)
variable {G : Type} [Group G] {n a b : ℕ}

def IsUnitaryMatrixRep (ρ : G →* Mat n ℂ) : Prop := ∀ g, (ρ g)ᴴ = ρ g⁻¹

theorem compress {ρ : G →* Mat n ℂ} (h : IsUnitaryMatrixRep ρ) {W : Matrix (Fin n) (Fin a) ℂ} (w : Wᴴ * W = 1) (i : ∀ g, W * (Wᴴ * (ρ g * W)) = ρ g * W) :
    ∃ τ : G →* Mat a ℂ, IsUnitaryMatrixRep τ ∧ ∀ g, ρ g * W = W * τ g := by
  refine ⟨⟨⟨fun g => Wᴴ * (ρ g * W), by simp [w]⟩, fun g g' => ?_⟩, fun g => ?_, fun g => (i g).symm⟩
  · show Wᴴ * (ρ (g * g') * W) = Wᴴ * (ρ g * W) * (Wᴴ * (ρ g' * W))
    simp only [map_mul, Matrix.mul_assoc, i]
  · show (Wᴴ * (ρ g * W))ᴴ = Wᴴ * (ρ g⁻¹ * W)
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, h g, Matrix.mul_assoc]

theorem adj {ρ : G →* Mat n ℂ} {σ : G →* Mat a ℂ} (h : IsUnitaryMatrixRep ρ) (h' : IsUnitaryMatrixRep σ) {X : Matrix (Fin n) (Fin a) ℂ} (i : ∀ g, ρ g * X = X * σ g) (g : G) :
    Xᴴ * ρ g = σ g * Xᴴ := by
  have := congrArg conjTranspose (i g⁻¹)
  rwa [conjTranspose_mul, conjTranspose_mul, h, h', inv_inv] at this

theorem tr_add {ρ : G →* Mat n ℂ} {σ : G →* Mat a ℂ} {τ : G →* Mat b ℂ} {X : Matrix (Fin n) (Fin a) ℂ} {W : Matrix (Fin n) (Fin b) ℂ}
    (x : Xᴴ * X = 1) (w : Wᴴ * W = 1) (s : X * Xᴴ + W * Wᴴ = 1) (i : ∀ g, ρ g * X = X * σ g) (j : ∀ g, ρ g * W = W * τ g) :
    trc ρ = trc σ + trc τ := by
  funext g
  show (ρ g).trace = (σ g).trace + (τ g).trace
  have e : ρ g = X * σ g * Xᴴ + W * τ g * Wᴴ := by
    rw [← i, ← j, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, s, Matrix.mul_one]
  rw [e, trace_add, trace_mul_cycle X, trace_mul_cycle W, x, w, Matrix.one_mul, Matrix.one_mul]

theorem tr_one (ρ : G →* Mat n ℂ) : trc ρ 1 = n := by simp [trc]

theorem dim_add {ρ : G →* Mat n ℂ} {σ : G →* Mat a ℂ} {τ : G →* Mat b ℂ} (h : trc ρ = trc σ + trc τ) : n = a + b := by
  have := congrFun h 1
  rw [Pi.add_apply, tr_one, tr_one, tr_one] at this
  exact_mod_cast this

theorem compl {X : Matrix (Fin n) (Fin a) ℂ} (x : Xᴴ * X = 1) :
    ∃ (b : ℕ) (W : Matrix (Fin n) (Fin b) ℂ), Wᴴ * W = 1 ∧ Xᴴ * W = 0 ∧ Wᴴ * X = 0 ∧ X * Xᴴ + W * Wᴴ = 1 := by
  let V : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := (LinearMap.ker Xᴴ.mulVecLin).comap (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toLinearMap
  have hm : ∀ y, y ∈ V ↔ Xᴴ *ᵥ y.ofLp = 0 := fun y => Iff.rfl
  obtain ⟨W, w1, w2, w3, -⟩ := LocalLanglandsTheory.Reps.exists_frame V
  have o : Xᴴ * W = 0 := by
    rw [ext_iff_mulVec]
    intro c
    rw [← mulVec_mulVec, zero_mulVec]
    exact (hm _).1 (w2 c)
  have o' : Wᴴ * X = 0 := by simpa using congrArg conjTranspose o
  have p : W * (Wᴴ * (1 - X * Xᴴ)) = 1 - X * Xᴴ := by
    rw [ext_iff_mulVec]
    intro y
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    refine w3 (WithLp.toLp 2 ((1 - X * Xᴴ) *ᵥ y)) ((hm _).2 ?_)
    show Xᴴ *ᵥ ((1 - X * Xᴴ) *ᵥ y) = 0
    rw [mulVec_mulVec, Matrix.mul_sub, ← Matrix.mul_assoc, x, Matrix.mul_one, Matrix.one_mul, sub_self, zero_mulVec]
  rw [Matrix.mul_sub, ← Matrix.mul_assoc Wᴴ, o', Matrix.zero_mul, sub_zero, Matrix.mul_one] at p
  exact ⟨_, W, w1, o, o', by rw [p, add_sub_cancel]⟩

theorem split {ρ : G →* Mat n ℂ} {σ : G →* Mat a ℂ} (h : IsUnitaryMatrixRep ρ) (h' : IsUnitaryMatrixRep σ) {X : Matrix (Fin n) (Fin a) ℂ} (x : Xᴴ * X = 1) (i : ∀ g, ρ g * X = X * σ g) :
    ∃ (b : ℕ) (W : Matrix (Fin n) (Fin b) ℂ) (τ : G →* Mat b ℂ), Wᴴ * W = 1 ∧ Xᴴ * W = 0 ∧ Wᴴ * X = 0 ∧ X * Xᴴ + W * Wᴴ = 1 ∧ IsUnitaryMatrixRep τ ∧
      (∀ g, ρ g * W = W * τ g) ∧ trc ρ = trc σ + trc τ := by
  obtain ⟨b, W, w, o, o', s⟩ := compl x
  obtain ⟨τ, t, j⟩ := compress h w fun g => by
    rw [← Matrix.mul_assoc, eq_sub_of_add_eq' s, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ, adj h h' i,
      Matrix.mul_assoc, o, Matrix.mul_zero, Matrix.mul_zero, sub_zero]
  exact ⟨b, W, τ, w, o, o', s, t, j, tr_add x w s i j⟩

def IsConstituentCharacter (ρ : G →* Mat n ℂ) (θ : G → ℂ) : Prop :=
  ∃ (a : ℕ) (σ : G →* Mat a ℂ) (X : Matrix (Fin n) (Fin a) ℂ), Irred σ ∧ IsUnitaryMatrixRep σ ∧ θ = trc σ ∧ Xᴴ * X = 1 ∧ ∀ g, ρ g * X = X * σ g

theorem IsConstituentCharacter.up {ρ : G →* Mat n ℂ} {τ : G →* Mat b ℂ} {W : Matrix (Fin n) (Fin b) ℂ} (w : Wᴴ * W = 1) (j : ∀ g, ρ g * W = W * τ g) {θ : G → ℂ}
    (h : IsConstituentCharacter τ θ) : IsConstituentCharacter ρ θ := by
  obtain ⟨a, σ, X, h1, h2, h3, x, i⟩ := h
  refine ⟨a, σ, W * X, h1, h2, h3, ?_, fun g => ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, w, Matrix.one_mul, x]
  · rw [← Matrix.mul_assoc, j, Matrix.mul_assoc, i, Matrix.mul_assoc]

theorem dec (n : ℕ) : ∀ ρ : G →* Mat n ℂ, IsUnitaryMatrixRep ρ → ∃ M : Multiset (IrreducibleCharacters ℂ G), (M.map fun θ => θ.1).sum = trc ρ ∧ ∀ θ ∈ M, IsConstituentCharacter ρ θ.1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ρ h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, by funext g; simp [trc, trace], by simp⟩
    by_cases hi : Irred ρ
    · refine ⟨{⟨trc ρ, n, ρ, hi, rfl⟩}, by simp, fun θ hθ => ?_⟩
      rw [Multiset.mem_singleton.1 hθ]
      exact ⟨n, ρ, 1, hi, h, rfl, by simp, by simp⟩
    obtain ⟨V, hV, h0, h1⟩ : ∃ V : Submodule ℂ (Fin n → ℂ), (∀ g, ∀ v ∈ V, ρ g *ᵥ v ∈ V) ∧ V ≠ ⊥ ∧ V ≠ ⊤ := by
      by_contra c
      refine hi ⟨hn, fun V hV => ?_⟩
      by_contra d
      exact c ⟨V, hV, fun e => d (.inl e), fun e => d (.inr e)⟩
    obtain ⟨a, b, X, W, ha, hb, x, w, s, i⟩ := LocalLanglandsTheory.Reps.exists_frames (Set.range ρ) (by rintro _ ⟨g, rfl⟩; exact ⟨g⁻¹, (h g).symm⟩) V
      (by rintro _ ⟨g, rfl⟩; exact hV g) h0 h1
    obtain ⟨σ, s1, s2⟩ := compress h x fun g => (i _ ⟨g, rfl⟩).1
    obtain ⟨τ, t1, t2⟩ := compress h w fun g => (i _ ⟨g, rfl⟩).2
    have e := tr_add x w s s2 t2
    have d := dim_add e
    obtain ⟨M, m1, m2⟩ := ih a (by omega) σ s1
    obtain ⟨N, n1, n2⟩ := ih b (by omega) τ t1
    refine ⟨M + N, by rw [Multiset.map_add, Multiset.sum_add, m1, n1, e], fun θ hθ => ?_⟩
    rcases Multiset.mem_add.1 hθ with c | c
    · exact (m2 θ c).up x s2
    · exact (n2 θ c).up w t2

theorem irr {σ : G →* Mat a ℂ} {σ' : G →* Mat b ℂ} (h : Irred σ) (h' : Irred σ') (u : IsUnitaryMatrixRep σ) (u' : IsUnitaryMatrixRep σ') (e : trc σ = trc σ') :
    ∃ A : Matrix (Fin a) (Fin b) ℂ, Aᴴ * A = 1 ∧ ∀ g, σ g * A = A * σ' g := by
  obtain ⟨A, B, -, ba, i⟩ := WeilDeligneTheory.bn' h h' e
  obtain ⟨c, hc⟩ := h'.scalar (Aᴴ * A) fun g => by
    rw [← Matrix.mul_assoc, ← adj u u' i, Matrix.mul_assoc, i, Matrix.mul_assoc]
  let j : Fin b := ⟨0, h'.1⟩
  have c0 : 0 ≤ c := by
    have := (posSemidef_conjTranspose_mul_self A).diag_nonneg (i := j)
    rw [hc] at this
    simpa using this
  have c1 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul, conjTranspose_mul_self_eq_zero] at hc
    rw [hc, Matrix.mul_zero] at ba
    simpa using congrFun (congrFun ba j) j
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, c = r := ⟨c.re, Complex.ext rfl (by simpa using (Complex.le_def.1 c0).2.symm)⟩
  have r0 : 0 ≤ r := by exact_mod_cast c0
  have q : ((√r : ℝ) : ℂ) * (√r : ℝ) = r := by exact_mod_cast Real.mul_self_sqrt r0
  refine ⟨((√r : ℝ) : ℂ)⁻¹ • A, ?_, fun g => by rw [Matrix.mul_smul, Matrix.smul_mul, i]⟩
  rw [conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, hc, smul_smul, smul_smul, star_inv₀, Complex.star_def, Complex.conj_ofReal,
    ← mul_inv, q, inv_mul_cancel₀ c1, one_smul]

theorem main (n : ℕ) : ∀ ρ ρ' : G →* Mat n ℂ, IsUnitaryMatrixRep ρ → IsUnitaryMatrixRep ρ' → trc ρ = trc ρ' → ∃ A : Mat n ℂ, A * Aᴴ = 1 ∧ ∀ g, ρ g * A = A * ρ' g := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ρ ρ' h h' e
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨1, Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
    obtain ⟨M, m1, m2⟩ := dec n ρ h
    obtain ⟨N, n1, n2⟩ := dec n ρ' h'
    obtain rfl : M = N := WeilDeligneTheory.multiset_map_sum_injective (WeilDeligneTheory.linearIndependent_irreducibleCharacters (E := ℂ) (H := G)) (m1.trans (e.trans n1.symm))
    obtain ⟨θ, hθ⟩ := Multiset.exists_mem_of_ne_zero (s := M) (by
      rintro rfl
      have := congrFun m1 1
      rw [tr_one, Multiset.map_zero, Multiset.sum_zero, Pi.zero_apply] at this
      exact hn.ne' (Nat.cast_eq_zero.1 this.symm))
    obtain ⟨a₀, σ₀, X₀, i₀, u₀, e₀, x₀, j₀⟩ := m2 θ hθ
    obtain ⟨a, σ, Y, i, u, e₁, y, jy⟩ := n2 θ hθ
    obtain ⟨B, b1, b2⟩ := irr i₀ i u₀ u (e₀.symm.trans e₁)
    obtain ⟨X, x, jx⟩ : ∃ X : Matrix (Fin n) (Fin a) ℂ, Xᴴ * X = 1 ∧ ∀ g, ρ g * X = X * σ g :=
      ⟨X₀ * B, by rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc X₀ᴴ, x₀, Matrix.one_mul, b1],
        fun g => by rw [← Matrix.mul_assoc, j₀, Matrix.mul_assoc, b2, Matrix.mul_assoc]⟩
    obtain ⟨b, W, τ, -, -, -, s, t, j, d⟩ := split h u x jx
    obtain ⟨b', W', τ', w', o, o', -, t', j', d'⟩ := split h' u y jy
    have f := dim_add d
    have f' := dim_add d'
    have ha := i.1
    obtain rfl : b = b' := by omega
    obtain ⟨C, c1, c2⟩ := ih b (by omega) τ τ' t t' (add_left_cancel (d.symm.trans (e.trans d')))
    refine ⟨X * Yᴴ + W * (C * W'ᴴ), ?_, fun g => ?_⟩
    · simp only [conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Yᴴ Y, ← Matrix.mul_assoc Yᴴ W', ← Matrix.mul_assoc W'ᴴ Y, ← Matrix.mul_assoc W'ᴴ W', y, w', o, o', Matrix.one_mul,
        Matrix.one_mul, ← Matrix.mul_assoc C Cᴴ, c1]
      simpa using s
    · simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      rw [adj h' u jy, adj h' t' j', ← Matrix.mul_assoc (ρ g), ← Matrix.mul_assoc (ρ g), jx, j, ← Matrix.mul_assoc C, ← c2]
      simp only [Matrix.mul_assoc]

end UnitaryBrauerNesbitt

theorem s_unitary : St_unitary := by
  intro G _ n ρ ρ' h
  have u : ∀ ρ : G →* U n, UnitaryBrauerNesbitt.IsUnitaryMatrixRep ((unitaryGroup (Fin n) ℂ).subtype.comp ρ) := fun ρ g => by
    show (ρ g).valᴴ = (ρ g⁻¹).val
    rw [map_inv]; rfl
  obtain ⟨A, a, i⟩ := UnitaryBrauerNesbitt.main n _ _ (u ρ') (u ρ) (funext fun g => (h g).symm)
  refine ⟨⟨A, mem_unitaryGroup_iff.2 a⟩, fun g => ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  exact Subtype.ext (i g)

end MainClauses.ArithmeticGeometry.Lift
