import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.ClosedAndOpen
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.TorsionFreeQuotient
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Statements
section

open scoped Matrix

namespace PeriodModule
namespace BlockDiagonalCompound
variable {R : Type} [CommRing R] {m m' : ℕ}

def bsize (s : Finset (Fin (m + m'))) : ℕ := (s.filter fun a => m ≤ a.val).card

def blockTwistDiagonal (c : R) : Matrix (Fin (m + m')) (Fin (m + m')) R :=
  Matrix.diagonal fun a => if m ≤ a.val then c else 1

def bdiag (P : Matrix (Fin m) (Fin m) R) (Q : Matrix (Fin m') (Fin m') R) :
    Matrix (Fin (m + m')) (Fin (m + m')) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks P 0 0 Q)

theorem val_inl (a : Fin m) : (finSumFinEquiv (Sum.inl a : Fin m ⊕ Fin m')).val = a.val := by simp
theorem val_inr (a : Fin m') : (finSumFinEquiv (Sum.inr a : Fin m ⊕ Fin m')).val = m + a.val := by simp

theorem blockDiag_smul_right (c : R) (P : Matrix (Fin m) (Fin m) R) (Q : Matrix (Fin m') (Fin m') R) :
    bdiag P (c • Q) = blockTwistDiagonal c * bdiag P Q := by
  ext a b
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective b
  rw [blockTwistDiagonal, Matrix.diagonal_mul]
  rcases x with x | x <;> rcases y with y | y <;> simp [bdiag, not_le.2 x.2]

theorem blockTwistDiagonal_commute_blockDiag (c : R) (P : Matrix (Fin m) (Fin m) R) (Q : Matrix (Fin m') (Fin m') R) :
    blockTwistDiagonal c * bdiag P Q = bdiag P Q * blockTwistDiagonal c := by
  ext a b
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective b
  rw [blockTwistDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rcases x with x | x <;> rcases y with y | y <;> simp [bdiag, not_le.2 x.2, not_le.2 y.2, mul_comm]

theorem compound_blockTwistDiagonal (i : ℕ) (c : R) :
    cmp i (blockTwistDiagonal (m := m) (m' := m') c) = Matrix.diagonal fun s : Sub (m + m') i => c ^ bsize s.1 := by
  rw [blockTwistDiagonal, compound_laws.diag]
  congr 1; funext s
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, bsize]

theorem compound_blockDiag_eq_zero [IsDomain R] (c : R) (hc : ∀ a b : ℕ, c ^ a = c ^ b → a = b) (i : ℕ)
    (P : Matrix (Fin m) (Fin m) R) (Q : Matrix (Fin m') (Fin m') R) (s u : Sub (m + m') i)
    (h : bsize s.1 ≠ bsize u.1) : cmp i (bdiag P Q) s u = 0 := by
  have e : cmp i (blockTwistDiagonal (m := m) (m' := m') c) * cmp i (bdiag P Q) = cmp i (bdiag P Q) * cmp i (blockTwistDiagonal c) := by
    rw [← compound_laws.mul, blockTwistDiagonal_commute_blockDiag, compound_laws.mul]
  have e2 := congrFun (congrFun e s) u
  rw [compound_blockTwistDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal] at e2
  have e3 : cmp i (bdiag P Q) s u * (c ^ bsize s.1 - c ^ bsize u.1) = 0 := by linear_combination e2
  rcases mul_eq_zero.1 e3 with h3 | h3
  · exact h3
  · exact absurd (hc _ _ (sub_eq_zero.1 h3)) h

theorem compound_blockDiag_smul (i : ℕ) (c : R) (P : Matrix (Fin m) (Fin m) R) (Q : Matrix (Fin m') (Fin m') R) :
    cmp i (bdiag P (c • Q)) = (Matrix.diagonal fun s : Sub (m + m') i => c ^ bsize s.1) * cmp i (bdiag P Q) := by
  rw [blockDiag_smul_right, compound_laws.mul, compound_blockTwistDiagonal]

end BlockDiagonalCompound
end PeriodModule
end
section

open scoped Matrix
open PadicHodge

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace BlockWedgeComponents
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem fin_set (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (hH : IsOpen (H : Set (Γ p)))
    {ι : Type} [Fintype ι] [DecidableEq ι] (V : Γ p → Matrix ι ι (OE E)) :
    ∃ S : Finset ℤ, ∀ (e g : ℕ) (u : ι → BmaxPlusWithCoefficients p (OE E)), u ≠ 0 →
      (∀ q, BreuilKisin.fB (OE E) (u q) = (p : BmaxPlusWithCoefficients p (OE E)) ^ e * u q) →
      (∀ h ∈ H, (V h).map (BreuilKisin.aB (OE E)) *ᵥ (fun q => BreuilKisin.gB (OE E) h (u q)) =
        W.zB p (OE E) (chi h) ^ g • u) → (e : ℤ) - g ∈ S := by
  classical
  have hA : Coef p (OE E) := ((PadicHodge.nat (p := p)).fin E inferInstance).1
  have hM := PadicHodge.max (p := p) (OE E) hA
  set eq := Fintype.equivFin ι
  obtain ⟨r, hr⟩ := PeriodRingRankBound.fin_eig E H hH (Fintype.card ι) fun h => (V h).submatrix eq.symm eq.symm
  set S0 : Set ℤ := {z | ∃ (e g : ℕ) (u : ι → BmaxPlusWithCoefficients p (OE E)), u ≠ 0 ∧
      (∀ q, BreuilKisin.fB (OE E) (u q) = (p : BmaxPlusWithCoefficients p (OE E)) ^ e * u q) ∧
      (∀ h ∈ H, (V h).map (BreuilKisin.aB (OE E)) *ᵥ (fun q => BreuilKisin.gB (OE E) h (u q)) =
        W.zB p (OE E) (chi h) ^ g • u) ∧ (e : ℤ) - g = z} with hS0
  have hfin : S0.Finite := by
    by_contra hinf
    set f := Set.Infinite.natEmbedding S0 hinf
    choose e g u hu0 hf hg hz using fun l : Fin (r + 1) => (f l.val).2
    set G := Finset.univ.sup g with hG
    have hgG : ∀ l, g l ≤ G := fun l => Finset.le_sup (Finset.mem_univ l)
    set v : Fin (r + 1) → ι → BmaxPlusWithCoefficients p (OE E) := fun l q => tB p (OE E) ^ (G - g l) * u l q with hv
    have vf : ∀ l q, BreuilKisin.fB (OE E) (v l q) = (p : BmaxPlusWithCoefficients p (OE E)) ^ (e l + (G - g l)) * v l q := by
      intro l q
      simp only [hv]
      rw [map_mul, map_pow, hM.t_phi, hf l q]; ring
    have vg : ∀ l, ∀ h ∈ H, (V h).map (BreuilKisin.aB (OE E)) *ᵥ (fun q => BreuilKisin.gB (OE E) h (v l q)) =
        W.zB p (OE E) (chi h) ^ G • v l := by
      intro l h hh
      have tσ : BreuilKisin.gB (OE E) h (tB p (OE E)) = W.zB p (OE E) (chi h) * tB p (OE E) := hM.t_σ h
      funext q
      have h1 := congrFun (hg l h hh) q
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
      simp only [hv, map_mul, map_pow, tσ]
      rw [show W.zB p (OE E) (chi h) ^ G = W.zB p (OE E) (chi h) ^ (G - g l) * W.zB p (OE E) (chi h) ^ g l by
        rw [← pow_add, Nat.sub_add_cancel (hgG l)]]
      rw [Finset.sum_congr rfl fun w _ => show BreuilKisin.aB (OE E) (V h q w) * ((W.zB p (OE E) (chi h) * tB p (OE E)) ^
          (G - g l) * BreuilKisin.gB (OE E) h (u l w)) = (W.zB p (OE E) (chi h) * tB p (OE E)) ^ (G - g l) *
          (BreuilKisin.aB (OE E) (V h q w) * BreuilKisin.gB (OE E) h (u l w)) by ring, ← Finset.mul_sum, h1]
      ring
    have vinj : Function.Injective fun l : Fin (r + 1) => e l + (G - g l) := by
      intro a b hab
      have h1 : ((e a : ℕ) : ℤ) - g a = (e b : ℤ) - g b := by
        have := hgG a; have := hgG b; simp only at hab; omega
      rw [hz a, hz b] at h1
      exact Fin.ext (f.injective (Subtype.ext h1))
    have := hr G (r + 1) (fun l => e l + (G - g l)) vinj (fun l => v l ∘ eq.symm)
      (fun l h0 => hu0 l (funext fun q => by
        have h1 := congrFun h0 (eq q)
        simp only [Function.comp_apply, Equiv.symm_apply_apply, Pi.zero_apply, hv] at h1
        exact (mul_left_mem_nonZeroDivisors_eq_zero_iff (pow_mem hM.t_nzd _)).1 h1))
      (fun l i => vf l _) (fun l h hh => by
        funext i
        have h1 := congrFun (vg l h hh) (eq.symm i)
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply, Function.comp_apply,
          Pi.smul_apply] at h1 ⊢
        rw [← h1]
        exact Equiv.sum_comp eq.symm (fun q => BreuilKisin.aB (OE E) (V h (eq.symm i) q) * BreuilKisin.gB (OE E) h (v l q)))
    omega
  exact ⟨hfin.toFinset, fun e g u h0 hf hg => hfin.mem_toFinset.2 ⟨e, g, u, h0, hf, hg, rfl⟩⟩

theorem aB_alg {A : Type} [CommRing A] [Algebra ℤ_[p] A] (z : ℤ_[p]) :
    BreuilKisin.aB A (algebraMap ℤ_[p] A z) = W.zB p A z := by
  simp only [BreuilKisin.aB, RingHom.comp_apply, aR_alg]; rfl

theorem p_pow_inj (E : PadicCoeffField p) (a b : ℕ) (h : (p : OE E) ^ a = (p : OE E) ^ b) : a = b := by
  have h1 := congrArg (fun z : OE E => (z : Qp p)) h
  have h2 : ((p ^ a : ℕ) : Qp p) = ((p ^ b : ℕ) : Qp p) := by simpa using h1
  exact Nat.pow_right_injective (Fact.out : p.Prime).two_le (Nat.cast_injective h2)

theorem wedge_blockDiag_eq_zero (E : PadicCoeffField p) {m m' : ℕ} (i : ℕ) (ρ : Γ p → Matrix (Fin m) (Fin m) (OE E))
    (ρ' : Γ p → Matrix (Fin m') (Fin m') (OE E)) (η : Γ p → (OE E)ˣ) (h : Γ p) (q w : Sub (m + m') i)
    (hq : BlockDiagonalCompound.bsize q.1 ≠ BlockDiagonalCompound.bsize w.1) : twistedExteriorPower₂ i (fun h => BlockDiagonalCompound.bdiag (ρ h) (ρ' h)) η h q w = 0 := by
  rw [twistedExteriorPower₂, Matrix.smul_apply, BlockDiagonalCompound.compound_blockDiag_eq_zero (p : OE E) (p_pow_inj E) i _ _ q w hq, smul_zero]

theorem wedge_blockDiag_twist (E : PadicCoeffField p) {m m' : ℕ} (i : ℕ) (ρ : Γ p → Matrix (Fin m) (Fin m) (OE E))
    (ρ' : Γ p → Matrix (Fin m') (Fin m') (OE E)) (η : Γ p → (OE E)ˣ) (j : ℕ) (h : Γ p) (q w : Sub (m + m') i) :
    twistedExteriorPower₂ i (fun h => Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (ρ h) 0 0 (cyclotomicTwist₂ (j : ℤ) ρ' h))) η h q w =
    algebraMap ℤ_[p] (OE E) (chi h) ^ (j * BlockDiagonalCompound.bsize q.1) *
      twistedExteriorPower₂ i (fun h => BlockDiagonalCompound.bdiag (ρ h) (ρ' h)) η h q w := by
  have e1 : Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (ρ h) 0 0 (cyclotomicTwist₂ (j : ℤ) ρ' h)) =
      BlockDiagonalCompound.bdiag (ρ h) (algebraMap ℤ_[p] (OE E) (chi h ^ j) • ρ' h) := by
    rw [BlockDiagonalCompound.bdiag, cyclotomicTwist₂, zpow_natCast, Units.val_pow_eq_pow_val]; rfl
  simp only [twistedExteriorPower₂, e1, BlockDiagonalCompound.compound_blockDiag_smul, Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul, map_pow, ← pow_mul]
  ring

theorem wedge_blockDiag_cyclotomic_twist (E : PadicCoeffField p) {m m' : ℕ} (i : ℕ) (ρ : Γ p → Matrix (Fin m) (Fin m) (OE E))
    (ρ' : Γ p → Matrix (Fin m') (Fin m') (OE E)) (η : Γ p → (OE E)ˣ) (n : ℕ) (h : Γ p) (q w : Sub (m + m') i) :
    twistedExteriorPower₂ i (fun h => Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (ρ h) 0 0 (cyclotomicTwist₂ (-(n : ℤ)) ρ' h))) η h q w =
    algebraMap ℤ_[p] (OE E) (((chU h ^ n)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ BlockDiagonalCompound.bsize q.1 *
      twistedExteriorPower₂ i (fun h => BlockDiagonalCompound.bdiag (ρ h) (ρ' h)) η h q w := by
  have e1 : Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (ρ h) 0 0 (cyclotomicTwist₂ (-(n : ℤ)) ρ' h)) =
      BlockDiagonalCompound.bdiag (ρ h) (algebraMap ℤ_[p] (OE E) (((chU h ^ n)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • ρ' h) := by
    rw [BlockDiagonalCompound.bdiag, cyclotomicTwist₂, zpow_neg, zpow_natCast]
  simp only [twistedExteriorPower₂, e1, BlockDiagonalCompound.compound_blockDiag_smul, Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul]
  ring

end
end BlockWedgeComponents

theorem w2m (p : ℕ) [Fact p.Prime] : W2m p := by
  intro E _ H m m' i g ρ ρ' η k _ hρ _ _
  classical
  have hA : Coef p (OE E) := ((PadicHodge.nat (p := p)).fin E inferInstance).1
  have hM := PadicHodge.max (p := p) (OE E) hA
  set V0 : Γ p → Matrix (Sub (m + m') i) (Sub (m + m') i) (OE E) :=
    twistedExteriorPower₂ i (fun h => BlockDiagonalCompound.bdiag (ρ h) (ρ' h)) η with hV0
  obtain ⟨S, hS⟩ := BlockWedgeComponents.fin_set E H hρ.op V0
  set M := S.sup Int.natAbs with hMdef
  have hSM : ∀ z ∈ S, z.natAbs ≤ M := fun z hz => Finset.le_sup (f := Int.natAbs) hz
  refine ⟨Finset.Icc (-(M : ℤ)) M, fun j hj x hx s hs => ?_⟩
  have hjM : M < j.natAbs := by
    by_contra h0
    exact hj (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  by_contra hxs
  set b := BlockDiagonalCompound.bsize (m := m) (m' := m') s.1 with hb_def
  have hb : 1 ≤ b := by
    obtain ⟨a, ha, ha'⟩ := hs
    exact Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨ha, ha'⟩⟩
  have tσ : ∀ h, BreuilKisin.gB (OE E) h (tB p (OE E)) = W.zB p (OE E) (chi h) * tB p (OE E) := fun h => hM.t_σ h
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  ·
    set u : Sub (m + m') i → BmaxPlusWithCoefficients p (OE E) := fun q =>
      if BlockDiagonalCompound.bsize q.1 = b then tB p (OE E) ^ (n * b) * x q else 0 with hu
    have key := hS (g + n * b) g u ?_ ?_ ?_
    · have h1 := hSM _ key
      have h2 : ((g + n * b : ℕ) : ℤ) - g = ((n * b : ℕ) : ℤ) := by push_cast; ring
      rw [h2, Int.natAbs_natCast] at h1
      have h3 : n ≤ n * b := Nat.le_mul_of_pos_right n hb
      rw [Int.natAbs_natCast] at hjM
      omega
    · intro h0
      have h1 := congrFun h0 s
      simp only [hu, Pi.zero_apply] at h1
      rw [if_pos hb_def.symm] at h1
      exact hxs ((mul_left_mem_nonZeroDivisors_eq_zero_iff (pow_mem hM.t_nzd _)).1 h1)
    · intro q
      by_cases hq : BlockDiagonalCompound.bsize q.1 = b
      · simp only [hu, if_pos hq]
        rw [map_mul, map_pow, hM.t_phi, hx.1 q]; ring
      · simp [hu, if_neg hq]
    · intro h hh
      funext q
      have hper := congrFun (hx.2.1 h hh) q
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
        BlockWedgeComponents.wedge_blockDiag_twist E i ρ ρ' η n h q, map_mul, map_pow, BlockWedgeComponents.aB_alg, mul_assoc] at hper
      rw [← Finset.mul_sum] at hper
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hq : BlockDiagonalCompound.bsize q.1 = b
      · have terms : ∀ w, BreuilKisin.aB (OE E) (V0 h q w) * BreuilKisin.gB (OE E) h (u w) =
            (W.zB p (OE E) (chi h) * tB p (OE E)) ^ (n * b) *
              (BreuilKisin.aB (OE E) (V0 h q w) * BreuilKisin.gB (OE E) h (x w)) := by
          intro w
          by_cases hw : BlockDiagonalCompound.bsize w.1 = b
          · simp only [hu, if_pos hw]
            rw [map_mul, map_pow, tσ]; ring
          · rw [hV0, BlockWedgeComponents.wedge_blockDiag_eq_zero E i ρ ρ' η h q w (by rw [hq]; exact Ne.symm hw)]
            simp
        rw [Finset.sum_congr rfl fun w _ => terms w, ← Finset.mul_sum]
        simp only [hu, if_pos hq]
        rw [hq] at hper
        linear_combination tB p (OE E) ^ (n * b) * hper
      · simp only [hu, if_neg hq, mul_zero]
        refine Finset.sum_eq_zero fun w _ => ?_
        by_cases hw : BlockDiagonalCompound.bsize w.1 = b
        · rw [hV0, BlockWedgeComponents.wedge_blockDiag_eq_zero E i ρ ρ' η h q w (by rw [hw]; exact hq), map_zero, zero_mul]
        · simp [if_neg hw]
  ·
    set u : Sub (m + m') i → BmaxPlusWithCoefficients p (OE E) := fun q => if BlockDiagonalCompound.bsize q.1 = b then x q else 0 with hu
    have key := hS g (g + n * b) u ?_ ?_ ?_
    · have h1 := hSM _ key
      have h2 : (g : ℤ) - ((g + n * b : ℕ) : ℤ) = -((n * b : ℕ) : ℤ) := by push_cast; ring
      rw [h2, Int.natAbs_neg, Int.natAbs_natCast] at h1
      have h3 : n ≤ n * b := Nat.le_mul_of_pos_right n hb
      rw [Int.natAbs_neg, Int.natAbs_natCast] at hjM
      omega
    · intro h0
      have h1 := congrFun h0 s
      simp only [hu, Pi.zero_apply] at h1
      rw [if_pos hb_def.symm] at h1
      exact hxs h1
    · intro q
      by_cases hq : BlockDiagonalCompound.bsize q.1 = b
      · simp only [hu, if_pos hq]
        exact hx.1 q
      · simp [hu, if_neg hq]
    · intro h hh
      funext q
      have hper := congrFun (hx.2.1 h hh) q
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
        BlockWedgeComponents.wedge_blockDiag_cyclotomic_twist E i ρ ρ' η n h q, map_mul, map_pow, BlockWedgeComponents.aB_alg, mul_assoc] at hper
      rw [← Finset.mul_sum] at hper
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hq : BlockDiagonalCompound.bsize q.1 = b
      · have terms : ∀ w, BreuilKisin.aB (OE E) (V0 h q w) * BreuilKisin.gB (OE E) h (u w) =
            BreuilKisin.aB (OE E) (V0 h q w) * BreuilKisin.gB (OE E) h (x w) := by
          intro w
          by_cases hw : BlockDiagonalCompound.bsize w.1 = b
          · simp only [hu, if_pos hw]
          · rw [hV0, BlockWedgeComponents.wedge_blockDiag_eq_zero E i ρ ρ' η h q w (by rw [hq]; exact Ne.symm hw)]
            simp
        rw [Finset.sum_congr rfl fun w _ => terms w]
        simp only [hu, if_pos hq]
        rw [hq] at hper
        have hu1 : (((chU h ^ n)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ b * chi h ^ (n * b) = 1 := by
          rw [pow_mul, show chi h ^ n = ((chU h ^ n : ℤ_[p]ˣ) : ℤ_[p]) from (Units.val_pow_eq_pow_val _ _).symm,
            ← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow]
        have hu2 := congrArg (W.zB p (OE E)) hu1
        rw [map_mul, map_pow, map_pow, map_one] at hu2
        linear_combination W.zB p (OE E) (chi h) ^ (n * b) * hper -
          (∑ w, BreuilKisin.aB (OE E) (V0 h q w) * BreuilKisin.gB (OE E) h (x w)) * hu2
      · simp only [hu, if_neg hq, mul_zero]
        refine Finset.sum_eq_zero fun w _ => ?_
        by_cases hw : BlockDiagonalCompound.bsize w.1 = b
        · rw [hV0, BlockWedgeComponents.wedge_blockDiag_eq_zero E i ρ ρ' η h q w (by rw [hw]; exact hq), map_zero, zero_mul]
        · simp [if_neg hw]

end PeriodModule
end
section

open scoped TensorProduct Matrix Kronecker
open PadicHodge

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace DiagonalSubsetCharacters
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

theorem inv_diag {ι : Type} [Fintype ι] [DecidableEq ι] (H : Subgroup (Γ p)) (V : Γ p → Matrix ι ι (OE E))
    (ψ : ι → Γ p → (OE E)ˣ) (hV : ∀ h ∈ H, V h = Matrix.diagonal fun j => ((ψ j h : (OE E)ˣ) : OE E)) (g : ℕ)
    (x : ι → BmaxPlusWithCoefficients p (OE E)) :
    (∀ h ∈ H, (V h).map (BreuilKisin.aB (OE E)) *ᵥ (fun i => BreuilKisin.gB (OE E) h (x i)) = (PadicHodge.W.zB p (OE E) (chi h) ^ g) • x) ↔
      ∀ j, IsTwistedInvariantPeriod p H (ψ j) g (x j) := by
  constructor
  · intro hx j h hh
    have := congrFun (hx h hh) j
    rw [hV h hh, Matrix.diagonal_map (map_zero _), Matrix.mulVec_diagonal] at this
    simpa using this
  · intro hx h hh
    funext j
    rw [hV h hh, Matrix.diagonal_map (map_zero _), Matrix.mulVec_diagonal]
    simpa using hx j h hh

def subsetProductCharacter {m : ℕ} (χ : Fin m → Γ p → (OE E)ˣ) (η : Γ p → (OE E)ˣ) (s : Finset (Fin m)) : Γ p → (OE E)ˣ :=
  (∏ a ∈ s, χ a) * η⁻¹

theorem wdg_dgG_eq_diagonal {m : ℕ} (χ : Fin m → Γ p → (OE E)ˣ) (η : Γ p → (OE E)ˣ) (i : ℕ) (h : Γ p) :
    twistedExteriorPower₂ i (fun h => (dgG χ h).val) η h =
      Matrix.diagonal fun s : Sub m i => ((subsetProductCharacter χ η s.1 h : (OE E)ˣ) : OE E) := by
  have hd : (dgG χ h).val = Matrix.diagonal fun l => ((χ l h : (OE E)ˣ) : OE E) := rfl
  rw [twistedExteriorPower₂, hd, compound_laws.diag]
  ext s u
  simp only [Matrix.smul_apply, Matrix.diagonal_apply, subsetProductCharacter, Pi.mul_apply, Pi.inv_apply, Finset.prod_apply,
    Units.val_mul, Units.coe_prod, smul_eq_mul]
  split_ifs <;> simp [mul_comm]

def integralCyclotomicCharacter (E : PadicCoeffField p) : Γ p → (OE E)ˣ := fun h => Units.map (algebraMap ℤ_[p] (OE E)).toMonoidHom (chU h)

def ratioCyclotomicCharacter {m : ℕ} (χ : Fin m → Γ p → (OE E)ˣ) (ab : Fin m × Fin m) : Γ p → (OE E)ˣ :=
  χ ab.1 * (χ ab.2)⁻¹ * integralCyclotomicCharacter E

theorem twc_adR_dgG_eq_diagonal {m : ℕ} (χ : Fin m → Γ p → (OE E)ˣ) (h : Γ p) :
    cyclotomicTwist₂ 1 (adR (dgG χ)) h = Matrix.diagonal fun ab => ((ratioCyclotomicCharacter χ ab h : (OE E)ˣ) : OE E) := by
  have hd : (dgG χ h).val = Matrix.diagonal fun l => ((χ l h : (OE E)ˣ) : OE E) := rfl
  have hi : (dgG χ h)⁻¹.val = Matrix.diagonal fun l => (((χ l h)⁻¹ : (OE E)ˣ) : OE E) := rfl
  rw [cyclotomicTwist₂, adR, hd, hi, Matrix.diagonal_transpose, Matrix.diagonal_kronecker_diagonal]
  ext s u
  simp only [Matrix.smul_apply, Matrix.diagonal_apply, ratioCyclotomicCharacter, integralCyclotomicCharacter, Pi.mul_apply, Pi.inv_apply, Units.val_mul,
    smul_eq_mul, zpow_one, Units.coe_map]
  split_ifs <;> simp [mul_comm]

end
end DiagonalSubsetCharacters
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace DiagonalExactPeriod
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem iota_zero {A : Type} [CommRing A] [Algebra ℤ_[p] A] : iota p A 0 = 0 := by
  unfold iota; split_ifs with h
  · exact map_zero _
  · rfl

theorem cmp_ex {E : PadicCoeffField p} (σ : Sg E) : ∃ δ : Γ p, Cmp δ σ := by
  let τ : Γ p := AlgEquiv.ofBijective (σ.liftNormal (Qp p)) (AlgHom.normal_bijective _ _ _ _)
  refine ⟨τ⁻¹, fun a => ?_⟩
  rw [inv_inv]
  exact (σ.liftNormal_commutes (Qp p) a).symm

theorem isUnit_nat {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n : ℕ} (hn : n ≠ 0) : IsUnit (n : BmaxPlusWithCoefficients p A) := by
  have h0 : (n : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hn
  have e := PadicInt.unitCoeff_spec h0
  have : (n : BmaxPlusWithCoefficients p A) = PadicHodge.W.zB p A (n : ℤ_[p]) := (map_natCast _ n).symm
  rw [this, e, map_mul, map_pow, map_natCast]
  exact ((PadicInt.unitCoeff h0).isUnit.map _).mul (isUnit_p_bmaxPlus.pow _)

theorem iterate_eq_of_jordan_block {R : Type} [CommRing R] (F : R →+* R) (q x y : R) (hq : F q = q) (hx : F x = q * x)
    (hy : F y = q * (y + x)) (n : ℕ) : F^[n] y = q ^ n * (y + n * x) ∧ F^[n] x = q ^ n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1, ih.2]
    simp only [map_mul, map_pow, map_add, map_natCast, hq, hx, hy]
    constructor <;> push_cast <;> ring

section
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {ι : Type} [Fintype ι] [DecidableEq ι] (hP : PerChr p)
  {H : Subgroup (Γ p)} {f : ℕ} (hB : Big H E) (hH : IsOpen (H : Set (Γ p))) (hR : RDx H f)
  {ψ : ι → Γ p → (OE E)ˣ} {β : ι → Qp p} {w : ι → Γ p → ℤ} (hC : ∀ j, CharacterGroupOperations.IsCrystallineCharacter₂ H f (ψ j) (β j) (w j))
  {V : Γ p → Matrix ι ι (OE E)} (hV : ∀ h ∈ H, V h = Matrix.diagonal fun j => ((ψ j h : (OE E)ˣ) : OE E))
include hP hB hH hR hC

omit [Fintype ι] [DecidableEq ι] in
theorem vanish (g : ℕ) (j : ι) (hj : β j ≠ 1) (z : BmaxPlusWithCoefficients p (OE E)) (hI : IsTwistedInvariantPeriod p H (ψ j) g z)
    (hφ : BreuilKisin.fB _ z = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * z) : z = 0 :=
  (hP E H f g (ψ j) (β j) (w j) hB hH hR (hC j).1 (hC j).2.1 (hC j).2.2).1 hj z hI hφ

include hV

theorem per_van (g : ℕ) (k : Sg E → ℕ) (x : ι → BmaxPlusWithCoefficients p (OE E)) (hx : Per H V (AlgHom.id ℤ_[p] (OE E)) g k x)
    (j : ι) (hj : β j ≠ 1) : x j = 0 :=
  vanish hP hB hH hR hC g j hj (x j) ((DiagonalSubsetCharacters.inv_diag H V ψ hV g x).1 hx.2.1 j) (hx.1 j)

theorem per_line (g : ℕ) (j₀ : ι) (h₀ : β j₀ = 1) (hne : ∀ j, j ≠ j₀ → β j ≠ 1) (x x' : ι → BmaxPlusWithCoefficients p (OE E))
    (hx : Per H V (AlgHom.id ℤ_[p] (OE E)) g 0 x) (hx' : Per H V (AlgHom.id ℤ_[p] (OE E)) g 0 x') :
    ∃ a b : OE E, (a ≠ 0 ∨ b ≠ 0) ∧ (fun j => BreuilKisin.aB _ a * x j) = fun j => BreuilKisin.aB _ b * x' j := by
  obtain ⟨a, b, hab, e⟩ := (hP E H f g (ψ j₀) (β j₀) (w j₀) hB hH hR (hC j₀).1 (hC j₀).2.1 (hC j₀).2.2).2.2.1
    (x j₀) (x' j₀) ((DiagonalSubsetCharacters.inv_diag H V ψ hV g x).1 hx.2.1 j₀) ((DiagonalSubsetCharacters.inv_diag H V ψ hV g x').1 hx'.2.1 j₀)
    (hx.1 j₀) (hx'.1 j₀)
  refine ⟨a, b, hab, funext fun j => ?_⟩
  by_cases hj : j = j₀
  · subst hj; exact e
  · rw [per_van hP hB hH hR hC hV g 0 x hx j (hne j hj), per_van hP hB hH hR hC hV g 0 x' hx' j (hne j hj),
      mul_zero, mul_zero]

theorem not_isFrobeniusJordanBlock_of_unique_one (g : ℕ) (j₀ : ι) (h₀ : β j₀ = 1) (hne : ∀ j, j ≠ j₀ → β j ≠ 1) : ¬ IsFrobeniusJordanBlock H V g := by
  rintro ⟨x, y, hx0, hxφ, hyφ, hxI, hyI⟩
  have iX := (DiagonalSubsetCharacters.inv_diag H V ψ hV g x).1 hxI
  have iY := (DiagonalSubsetCharacters.inv_diag H V ψ hV g y).1 hyI
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx0
  have hjj : j = j₀ := by
    by_contra hc
    exact hj (vanish hP hB hH hR hC g j (hne j hc) (x j) (iX j) (hxφ j))
  subst hjj
  have hb := (hP E H f g (ψ j) (β j) (w j) hB hH hR (hC j).1 (hC j).2.1 (hC j).2.2).2.1 h₀ (y j) (iY j)
  have hq : BreuilKisin.fB (OE E) ((p : BmaxPlusWithCoefficients p (OE E)) ^ g) = (p : BmaxPlusWithCoefficients p (OE E)) ^ g := by
    rw [map_pow, map_natCast]
  have it := (iterate_eq_of_jordan_block (BreuilKisin.fB (OE E)) _ (x j) (y j) hq (hxφ j) (hyφ j) f).1
  rw [hb, ← pow_mul, mul_comm g f] at it
  have h2 : (p : BmaxPlusWithCoefficients p (OE E)) ^ (f * g) * ((f : BmaxPlusWithCoefficients p (OE E)) * x j) = 0 := by linear_combination it.symm
  have hf : f ≠ 0 := hR.1.1.ne'
  apply hj
  have u := (isUnit_p_bmaxPlus (p := p) (A := OE E)).pow (f * g) |>.mul (isUnit_nat (p := p) (A := OE E) hf)
  rw [← mul_assoc] at h2
  exact (u.mul_right_eq_zero).1 h2

theorem per_ex (g : ℕ) (k : Sg E → ℕ) (j₀ : ι) (h₀ : β j₀ = 1) (hw : ∀ δ, 0 ≤ (g : ℤ) + w j₀ δ)
    (hk : ∀ σ δ, Cmp δ σ → (k σ : ℤ) ≤ g + w j₀ δ) : HasPer H V (AlgHom.id ℤ_[p] (OE E)) g k := by
  have PC := hP E H f g (ψ j₀) (β j₀) (w j₀) hB hH hR (hC j₀).1 (hC j₀).2.1 (hC j₀).2.2
  obtain ⟨z, hz0, hzI, hzφ⟩ := PC.2.2.2.2 h₀ hw
  refine ⟨fun j => if j = j₀ then z else 0, ⟨fun j => ?_, (DiagonalSubsetCharacters.inv_diag H V ψ hV g _).2 fun j => ?_,
    fun σ j => ?_⟩, fun h => hz0 (by simpa using congrFun h j₀)⟩
  · dsimp only
    split_ifs
    · exact hzφ
    · simp
  · split_ifs with hj
    · subst hj; exact hzI
    · intro h _; simp
  · dsimp only
    split_ifs with hj
    · obtain ⟨δ, hδ⟩ := cmp_ex σ
      have d := PC.2.2.2.1 z hz0 hzI hzφ δ σ hδ
      have := hk σ δ hδ
      exact (pow_dvd_pow _ (by omega)).trans d.2.1
    · rw [iota_zero, mul_zero]; exact dvd_zero _

open scoped Classical in
theorem per_exact (g : ℕ) (k : Sg E → ℕ) (j₀ : ι) (hne : ∀ j, j ≠ j₀ → β j ≠ 1) (δ : Γ p) (σ : Sg E)
    (hδ : Cmp δ σ) (hk : (k σ : ℤ) = g + w j₀ δ) :
    ¬ HasPer H V (AlgHom.id ℤ_[p] (OE E)) g (Function.update k σ (k σ + 1)) := by
  rintro ⟨x, hx, hx0⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx0
  have hjj : j = j₀ := by
    by_contra hc
    exact hj (per_van hP hB hH hR hC hV g _ x hx j (hne j hc))
  subst hjj
  have d := (hP E H f g (ψ j) (β j) (w j) hB hH hR (hC j).1 (hC j).2.1 (hC j).2.2).2.2.2.1 (x j) hj
    ((DiagonalSubsetCharacters.inv_diag H V ψ hV g x).1 hx.2.1 j) (hx.1 j) δ σ hδ
  have hdv := hx.2.2 σ j
  rw [Function.update_self] at hdv
  have e : ((g : ℤ) + w j δ).toNat = k σ := by omega
  rw [e] at d
  exact d.2.2 hdv

theorem per_none (g : ℕ) (k : Sg E → ℕ) (hne : ∀ j, β j ≠ 1) : ¬ HasPer H V (AlgHom.id ℤ_[p] (OE E)) g k :=
  fun ⟨x, hx, hx0⟩ => hx0 (funext fun j => per_van hP hB hH hR hC hV g k x hx j (hne j))

end

end
end DiagonalExactPeriod
end PeriodModule
end
section

open scoped TensorProduct Matrix Classical
open PadicHodge

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace DiagonalWedgePeriods
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ne_zero_of_frobeniusMatrix_scalar (hL : EichlerShimuraIwahori.Laws p) {H : Subgroup (Γ p)} {ρ : LRep p 1} {f : ℕ} {c : Qp p}
    (h : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f (Matrix.scalar (Fin 1) c)) : c ≠ 0 := by
  have u := (Matrix.isUnit_iff_isUnit_det _).1 (hL.unit 1 H ρ f _ h)
  rw [Matrix.det_unique] at u
  simpa [CharacterGroupOperations.scalar_fin_one_apply] using u.ne_zero

def sFirst (m i : ℕ) (hi : i ≤ m) : Sub m i := ⟨Finset.univ.filter (fun a : Fin m => a.val < i), by
  rw [Fin.card_filter_val_lt]; omega⟩

theorem prod_s0 {m i : ℕ} (hi : i ≤ m) (α : Fin m → Qp p) :
    ∏ a ∈ (sFirst m i hi).1, α a = ∏ l : Fin m, if l.val < i then α l else 1 := by
  rw [sFirst, Finset.prod_filter]

theorem sum_s0 {m i : ℕ} (hi : i ≤ m) (v : Fin m → ℤ) : ∑ a ∈ (sFirst m i hi).1, v a = partialWeightSum v i := by
  rw [sFirst, Finset.sum_filter, partialWeightSum]

theorem wedge (hP : PerChr p) (hL : EichlerShimuraIwahori.Laws p) (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p))
    (m g f : ℕ) (χ : Fin m → Γ p → (OE E)ˣ) (α : Fin m → Qp p) (η : ℕ → Γ p → (OE E)ˣ) (wt : Γ p → Fin m → ℤ)
    (ew : ℕ → Γ p → ℤ) (k : ℕ → Sg E → ℕ) (hB : Big H E) (hH : IsOpen (H : Set (Γ p))) (hR : RDx H f)
    (hχ : ∀ l, Rp H (fun h => (dgG χ h).val) ∧ Crys H (chL (χ l)) ∧
      EichlerShimuraIwahori.HasFrobeniusMatrix H (chL (χ l)) f (Matrix.scalar (Fin 1) (α l)) ∧ ∀ δ, PhiModuleTheory.T.DBs (chL (χ l)) δ ![wt δ l])
    (hη : ∀ i, Crys H (chL (η i)) ∧
      EichlerShimuraIwahori.HasFrobeniusMatrix H (chL (η i)) f (Matrix.scalar (Fin 1) (∏ l : Fin m, if l.val < i then α l else 1)) ∧
      ∀ δ, PhiModuleTheory.T.DBs (chL (η i)) δ ![ew i δ])
    (hdist : ∀ s t : Finset (Fin m), s.card = t.card → ∏ l ∈ s, α l = ∏ l ∈ t, α l → s = t)
    (hk : ∀ i δ σ, 1 ≤ i → i ≤ m → Cmp δ σ → (k i σ : ℤ) ≤ g + partialWeightSum (wt δ) i - ew i δ)
    (hew : ∀ i δ, 1 ≤ i → i ≤ m → ew i δ ≤ g + partialWeightSum (wt δ) i) (i : ℕ) (hi1 : 1 ≤ i) (him : i ≤ m) :
    HasPer H (twistedExteriorPower₂ i (fun h => (dgG χ h).val) (η i)) (AlgHom.id ℤ_[p] (OE E)) g (k i) ∧
    (∀ x x', Per H (twistedExteriorPower₂ i (fun h => (dgG χ h).val) (η i)) (AlgHom.id ℤ_[p] (OE E)) g 0 x →
      Per H (twistedExteriorPower₂ i (fun h => (dgG χ h).val) (η i)) (AlgHom.id ℤ_[p] (OE E)) g 0 x' →
      ∃ a b : OE E, (a ≠ 0 ∨ b ≠ 0) ∧ (fun j => BreuilKisin.aB _ a * x j) = fun j => BreuilKisin.aB _ b * x' j) ∧
    ¬ IsFrobeniusJordanBlock H (twistedExteriorPower₂ i (fun h => (dgG χ h).val) (η i)) g ∧
    ∀ δ σ, Cmp δ σ → StrictMono (wt δ) → (k i σ : ℤ) = g + partialWeightSum (wt δ) i - ew i δ →
      ¬ HasPer H (twistedExteriorPower₂ i (fun h => (dgG χ h).val) (η i)) (AlgHom.id ℤ_[p] (OE E)) g
        (Function.update (k i) σ (k i σ + 1)) := by
  set cI := ∏ l : Fin m, if l.val < i then α l else 1 with hcI_def
  have hα : ∀ l, α l ≠ 0 := fun l => ne_zero_of_frobeniusMatrix_scalar hL (hχ l).2.2.1
  have hcI : cI ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => by
    split_ifs
    · exact hα l
    · exact one_ne_zero
  have hCχ : ∀ l, CharacterGroupOperations.IsCrystallineCharacter₂ H f (χ l) (α l) (fun δ => wt δ l) :=
    fun l => ⟨(hχ l).2.1, (hχ l).2.2.1, (hχ l).2.2.2⟩
  have hCη : CharacterGroupOperations.IsCrystallineCharacter₂ H f (η i) cI (ew i) := ⟨(hη i).1, (hη i).2.1, (hη i).2.2⟩
  let ψ : Sub m i → Γ p → (OE E)ˣ := fun s => DiagonalSubsetCharacters.subsetProductCharacter χ (η i) s.1
  let β : Sub m i → Qp p := fun s => (∏ a ∈ s.1, α a) * cI⁻¹
  let w : Sub m i → Γ p → ℤ := fun s => (∑ a ∈ s.1, fun δ => wt δ a) + -(ew i)
  have hC : ∀ s, CharacterGroupOperations.IsCrystallineCharacter₂ H f (ψ s) (β s) (w s) := fun s =>
    CharacterGroupOperations.isCrystallineCharacter_mul (CharacterGroupOperations.isCrystallineCharacter_prod H f hH χ α (fun a δ => wt δ a) hCχ s.1) (CharacterGroupOperations.isCrystallineCharacter_inv hCη)
  have hV : ∀ h ∈ H, twistedExteriorPower₂ i (fun h => (dgG χ h).val) (η i) h =
      Matrix.diagonal fun s => ((ψ s h : (OE E)ˣ) : OE E) := fun h _ => DiagonalSubsetCharacters.wdg_dgG_eq_diagonal χ (η i) i h
  have h0 : β (sFirst m i him) = 1 := by
    simp only [β]; rw [prod_s0, mul_inv_cancel₀ hcI]
  have hne : ∀ s, s ≠ sFirst m i him → β s ≠ 1 := fun s hs e =>
    hs (Subtype.ext (hdist _ _ (s.2.trans (sFirst m i him).2.symm)
      (((mul_inv_eq_one₀ hcI).1 e).trans (prod_s0 him α).symm)))
  have hw0 : ∀ δ, w (sFirst m i him) δ = partialWeightSum (wt δ) i - ew i δ := fun δ => by
    simp only [w, Pi.add_apply, Pi.neg_apply, Finset.sum_apply]
    rw [sum_s0 him (wt δ)]; ring
  refine ⟨?_, DiagonalExactPeriod.per_line hP hB hH hR hC hV g _ h0 hne, DiagonalExactPeriod.not_isFrobeniusJordanBlock_of_unique_one hP hB hH hR hC hV g _ h0 hne, ?_⟩
  · refine DiagonalExactPeriod.per_ex hP hB hH hR hC hV g (k i) _ h0 (fun δ => ?_) (fun σ δ hδ => ?_)
    · rw [hw0]; have := hew i δ hi1 him; omega
    · rw [hw0]; have := hk i δ σ hi1 him hδ; omega
  · intro δ σ hδ _ hkk
    exact DiagonalExactPeriod.per_exact hP hB hH hR hC hV g (k i) _ hne δ σ hδ (by rw [hw0]; omega)

theorem adj_none (hP : PerChr p) (hL : EichlerShimuraIwahori.Laws p) (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p))
    (m f : ℕ) (χ : Fin m → Γ p → (OE E)ˣ) (α : Fin m → Qp p) (wt : Γ p → Fin m → ℤ) (hB : Big H E)
    (hH : IsOpen (H : Set (Γ p))) (hR : RDx H f)
    (hχ : ∀ l, Rp H (fun h => (dgG χ h).val) ∧ Crys H (chL (χ l)) ∧
      EichlerShimuraIwahori.HasFrobeniusMatrix H (chL (χ l)) f (Matrix.scalar (Fin 1) (α l)) ∧ ∀ δ, PhiModuleTheory.T.DBs (chL (χ l)) δ ![wt δ l])
    (hα : ∀ a b, α a ≠ (p : Qp p) ^ f * α b) (wc : Γ p → ℤ)
    (hcyc : CharacterGroupOperations.IsCrystallineCharacter₂ H f (DiagonalSubsetCharacters.integralCyclotomicCharacter E) ((p : Qp p) ^ f)⁻¹ wc) (g' : ℕ) :
    ¬ HasPer H (cyclotomicTwist₂ 1 (adR (dgG χ))) (AlgHom.id ℤ_[p] (OE E)) g' 0 := by
  have hα0 : ∀ l, α l ≠ 0 := fun l => ne_zero_of_frobeniusMatrix_scalar hL (hχ l).2.2.1
  have hp : (p : Qp p) ^ f ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hCχ : ∀ l, CharacterGroupOperations.IsCrystallineCharacter₂ H f (χ l) (α l) (fun δ => wt δ l) :=
    fun l => ⟨(hχ l).2.1, (hχ l).2.2.1, (hχ l).2.2.2⟩
  let β : Fin m × Fin m → Qp p := fun ab => α ab.1 * (α ab.2)⁻¹ * ((p : Qp p) ^ f)⁻¹
  have hC : ∀ ab, CharacterGroupOperations.IsCrystallineCharacter₂ H f (DiagonalSubsetCharacters.ratioCyclotomicCharacter χ ab) (β ab)
      ((fun δ => wt δ ab.1) + -(fun δ => wt δ ab.2) + wc) := fun ab =>
    CharacterGroupOperations.isCrystallineCharacter_mul (CharacterGroupOperations.isCrystallineCharacter_mul (hCχ ab.1) (CharacterGroupOperations.isCrystallineCharacter_inv (hCχ ab.2))) hcyc
  have hV : ∀ h ∈ H, cyclotomicTwist₂ 1 (adR (dgG χ)) h = Matrix.diagonal fun ab => ((DiagonalSubsetCharacters.ratioCyclotomicCharacter χ ab h : (OE E)ˣ) : OE E) :=
    fun h _ => DiagonalSubsetCharacters.twc_adR_dgG_eq_diagonal χ h
  refine DiagonalExactPeriod.per_none hP hB hH hR hC hV g' 0 fun ab e => hα ab.1 ab.2 ?_
  have e' : α ab.1 = ((α ab.2)⁻¹ * ((p : Qp p) ^ f)⁻¹)⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [← mul_assoc]; exact e)
  rw [e', mul_inv, inv_inv, inv_inv, mul_comm]

end
end DiagonalWedgePeriods
end PeriodModule
end
section

open scoped TensorProduct Matrix Classical
open PadicHodge

namespace PeriodModule
namespace CyclotomicCharacterFrobenius
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem charRep_cyclotomic (E : PadicCoeffField p) : chL (DiagonalSubsetCharacters.integralCyclotomicCharacter E) = dgL fun _ : Fin 1 => epsL := by
  funext g; apply Units.ext; rfl

theorem cyc_chr (hD : PhiModuleTheory.T.DeRhamBasisLaws p) (E : PadicCoeffField p) (H : Subgroup (Γ p)) (f : ℕ) (hH : IsOpen (H : Set (Γ p)))
    (hF : EichlerShimuraIwahori.HasFrobeniusMatrix H (dgL fun _ : Fin 1 => epsL) f (Matrix.scalar (Fin 1) ((p : Qp p) ^ f)⁻¹)) :
    CharacterGroupOperations.IsCrystallineCharacter₂ H f (DiagonalSubsetCharacters.integralCyclotomicCharacter E) ((p : Qp p) ^ f)⁻¹ fun _ => -1 := by
  have one := CharacterGroupOperations.isCrystallineCharacter_one (E := E) H f hH
  have e : ∀ g ∈ (⊤ : Subgroup (Γ p)), (chL (DiagonalSubsetCharacters.integralCyclotomicCharacter E) g).val =
      ((epsL g ^ (1 : ℤ) : (Qp p)ˣ) : Qp p) • (chL (1 : Γ p → (OE E)ˣ) g).val := fun g _ => by
    rw [charRep_cyclotomic, zpow_one]
    ext i j; fin_cases i; fin_cases j; simp [dgL, CharacterGroupOperations.charRep_val]
  refine ⟨⟨W.rep_twist (fun g _ => e g trivial) one.1.1, ?_⟩, by rw [charRep_cyclotomic]; exact hF, fun δ => ?_⟩
  · obtain ⟨W, hW, _⟩ := hF
    exact ⟨W, by rw [charRep_cyclotomic]; exact hW⟩
  · have := hD.twist 1 ⊤ _ _ 1 δ _ isOpen_univ e (one.2.2 δ)
    convert this using 1
    funext l; fin_cases l; simp

def CyclotomicCrystallineFrobenius (p : ℕ) [Fact p.Prime] : Prop := ∀ (H : Subgroup (Γ p)) (f : ℕ),
  EichlerShimuraIwahori.HasFrobeniusMatrix H (dgL fun _ : Fin 1 => epsL) f (Matrix.scalar (Fin 1) ((p : Qp p) ^ f)⁻¹)

end
end CyclotomicCharacterFrobenius

theorem diagonalPointGenericity_of_laws (p : ℕ) [Fact p.Prime] (hP : PerChr p) (hL : EichlerShimuraIwahori.Laws p) (hD : PhiModuleTheory.T.DeRhamBasisLaws p)
    (hF : CyclotomicCharacterFrobenius.CyclotomicCrystallineFrobenius p) : DiagonalPointGenericity p := by
  intro E _ H m g f χ α η wt ew k hB hH hR hχ hη hdist hα hk hew
  exact ⟨fun i hi1 him => DiagonalWedgePeriods.wedge hP hL E H m g f χ α η wt ew k hB hH hR hχ hη hdist hk hew i hi1 him,
    fun g' => DiagonalWedgePeriods.adj_none hP hL E H m f χ α wt hB hH hR hχ hα _ (CyclotomicCharacterFrobenius.cyc_chr hD E H f hH (hF H f)) g'⟩

end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge

namespace PeriodModule

theorem cycFAll (p : ℕ) [Fact p.Prime] : CyclotomicCharacterFrobenius.CyclotomicCrystallineFrobenius p := by
  intro H f
  obtain ⟨u, hu⟩ := CrisCyclotomicPeriodFrobenius.lt_unit (p := p)
  let W : GL (Fin 1) (EichlerShimuraIwahori.BQ p) :=
    Units.map (Matrix.scalar (Fin 1) : EichlerShimuraIwahori.BQ p →+* Matrix (Fin 1) (Fin 1) (EichlerShimuraIwahori.BQ p)).toMonoidHom u⁻¹
  refine ⟨W, fun g _ => ?_, ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    simp [W, act, dgL, Matrix.mul_apply]
    exact CrisCyclotomicPeriodFrobenius.inv_sig g u hu
  · ext i j
    fin_cases i; fin_cases j
    simp [W, Matrix.mul_apply]
    rw [← AlgHom.coe_pow]
    exact CrisCyclotomicPeriodFrobenius.inv_phi f u hu

end PeriodModule
end
section

open scoped Matrix
open PadicHodge

namespace PeriodModule
namespace EmbeddingClassBound
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isContinuousRep_of_le {A : Type} [CommRing A] {ι : Type} [Fintype ι] [DecidableEq ι] {H H' : Subgroup (Γ p)}
    {V : Γ p → Matrix ι ι A} (hV : Rp H V) (hle : H' ≤ H) (hH' : IsOpen (H' : Set (Γ p))) : Rp H' V where
  op := hH'
  one := hV.one
  mul a ha b hb := hV.mul a (hle ha) b (hle hb)
  cts k := (hV.cts k).imp fun _ hU => ⟨hU.1, fun g hg gH => hU.2 g hg (hle gH)⟩

theorem crystallineChar_of_le {E : PadicCoeffField p} {H H' : Subgroup (Γ p)} {f : ℕ} {η : Γ p → (OE E)ˣ} {A : Qp p} {e : Γ p → ℤ}
    (h : Classicality.IsCrystallineCharacter H f η A e) (hle : H' ≤ H) (hH' : IsOpen (H' : Set (Γ p))) : Classicality.IsCrystallineCharacter H' f η A e := by
  obtain ⟨h1, ⟨⟨_, hm, hc⟩, W, hW⟩, ⟨F, hF, hF2⟩, h4⟩ := h
  exact ⟨isContinuousRep_of_le h1 hle hH', ⟨⟨hH', fun a ha b hb => hm a (hle ha) b (hle hb), hc.mono fun _ hx => hle hx⟩,
    W, fun g hg => hW g (hle hg)⟩, ⟨F, fun g hg => hF g (hle hg), hF2⟩, h4⟩

theorem isCrystallineCharacter_of_crystallineChar {E : PadicCoeffField p} {H : Subgroup (Γ p)} {f : ℕ} {η : Γ p → (OE E)ˣ} {A : Qp p} {e : Γ p → ℤ}
    (h : Classicality.IsCrystallineCharacter H f η A e) : CharacterGroupOperations.IsCrystallineCharacter₂ H f η A e := h.2

theorem isContinuousRep_diagonal {E : PadicCoeffField p} {H : Subgroup (Γ p)} {m : ℕ} (χ : Fin m → Γ p → (OE E)ˣ)
    (h : ∀ l, Rp H (fun g => Matrix.diagonal fun _ : Fin 1 => ((χ l g : (OE E)ˣ) : OE E))) (hH : IsOpen (H : Set (Γ p))) :
    Rp H (fun g => (dgG χ g).val) := by
  have e1 : ∀ l, ((χ l 1 : (OE E)ˣ) : OE E) = 1 := fun l => by
    simpa using congrFun (congrFun (h l).one 0) 0
  have em : ∀ l, ∀ a ∈ H, ∀ b ∈ H, ((χ l (a * b) : (OE E)ˣ) : OE E) = (χ l a : OE E) * (χ l b : OE E) :=
    fun l a ha b hb => by simpa [Matrix.diagonal_mul_diagonal] using congrFun (congrFun ((h l).mul a ha b hb) 0) 0
  refine ⟨hH, ?_, fun a ha b hb => ?_, fun k => ?_⟩
  · show Matrix.diagonal _ = 1
    rw [← Matrix.diagonal_one]; congr 1; funext l; exact e1 l
  · show Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext l; exact em l a ha b hb
  · choose U hUo hU using fun l => (h l).cts k
    refine ⟨⨅ l, U l, ?_, fun g hg gH a b => ?_⟩
    · rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite hUo
    · have hd : (dgG χ g).val = Matrix.diagonal fun l => ((χ l g : (OE E)ˣ) : OE E) := rfl
      rw [hd]
      by_cases hab : a = b
      · subst hab
        have := hU a g (Subgroup.mem_iInf.1 hg a) gH 0 0
        simpa [Matrix.sub_apply] using this
      · simp [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]

theorem partialSum_castAdd_shift {m m' : ℕ} (w : Fin (m + m') → ℤ) (w₁ : Fin m → ℤ) (n : ℤ) (hw : ∀ l, w (Fin.castAdd m' l) = w₁ l + n)
    {i : ℕ} (hi : i ≤ m) : partialWeightSum w i = partialWeightSum w₁ i + n * i := by
  unfold partialWeightSum
  rw [Fin.sum_univ_add]
  have h2 : ∑ l : Fin m', (if (Fin.natAdd m l).val < i then w (Fin.natAdd m l) else 0) = 0 :=
    Finset.sum_eq_zero fun l _ => by simp only [Fin.val_natAdd]; rw [if_neg (by omega)]
  rw [h2, add_zero]
  simp only [Fin.val_castAdd, hw]
  have h3 : ∀ l : Fin m, (if l.val < i then w₁ l + n else 0) = (if l.val < i then w₁ l else 0) + (if l.val < i then n else 0) :=
    fun l => by split_ifs <;> simp
  rw [Finset.sum_congr rfl fun l _ => h3 l, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_filter, Finset.sum_const, Fin.card_filter_val_lt, nsmul_eq_mul, min_eq_right hi, mul_comm]

theorem sameEmbedding_mono₃ {H H' : Subgroup (Γ p)} (hle : H' ≤ H) {δ δ' : Γ p} (h : Classicality.SameFixedFieldEmbedding H' δ δ') : Classicality.SameFixedFieldEmbedding H δ δ' :=
  fun a ha => h a fun g hg => ha g (hle hg)

theorem sameEmbedding_mul {H : Subgroup (Γ p)} (δ : Γ p) {g : Γ p} (hg : g ∈ H) : Classicality.SameFixedFieldEmbedding H δ (δ * g) :=
  fun a ha => by rw [AlgEquiv.mul_apply, ha g hg]

theorem bound {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) (c : Γ p → ℤ)
    (hc : ∀ δ δ', Classicality.SameFixedFieldEmbedding H δ δ' → c δ = c δ') : ∃ g : ℕ, ∀ δ, c δ ≤ g := by
  have : Finite (Γ p ⧸ H) := Subgroup.quotient_finite_of_isOpen _ hH
  have := Fintype.ofFinite (Γ p ⧸ H)
  refine ⟨∑ q : Γ p ⧸ H, (c q.out).toNat, fun δ => ?_⟩
  obtain ⟨g, hg⟩ := QuotientGroup.mk_out_eq_mul H δ
  have e : c δ = c (QuotientGroup.mk δ : Γ p ⧸ H).out := by rw [hg]; exact hc _ _ (sameEmbedding_mul δ g.2)
  rw [e]
  refine (Int.self_le_toNat _).trans ?_
  exact_mod_cast Finset.single_le_sum (f := fun q : Γ p ⧸ H => (c q.out).toNat) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ (QuotientGroup.mk δ : Γ p ⧸ H))

end
end EmbeddingClassBound
end PeriodModule
end
