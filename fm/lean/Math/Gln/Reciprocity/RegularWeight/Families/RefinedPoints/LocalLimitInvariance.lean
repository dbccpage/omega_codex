import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.LimitConjugation
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.RefinedLimits
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.RefinedBlockLimits
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamFamilies.HodgeTateOperations
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.CharacterLimits
section

open scoped Matrix
open PadicHodge

noncomputable section
namespace ChangeOfWeight
namespace ConjugateRefinedLimit
variable {p : ℕ} [Fact p.Prime]

def cyclotomicCharZPow (g : Γ p) (c : ℤ) : Qp p := algebraMap ℤ_[p] (Qp p) ((PeriodModule.chU g ^ c : ℤ_[p]ˣ) : ℤ_[p])

theorem twistedBlock_eq_smul_fromBlocks {E : PadicCoeffField p} {m m' : ℕ} (n j : ℤ) (V : Γ p → Matrix (Fin m) (Fin m) (OE E))
    (V' : Γ p → Matrix (Fin m') (Fin m') (OE E)) (g : Γ p) :
    PeriodModule.twistedBlockSum n j V V' g = cyclotomicCharZPow g (-n) • Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks ((V g).map (OE E).val) 0 0 (cyclotomicCharZPow g j • (V' g).map (OE E).val)) := by
  ext a b
  simp only [PeriodModule.twistedBlockSum, PeriodModule.cyclotomicTwist₂, cyclotomicCharZPow, Matrix.map_apply, Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases finSumFinEquiv.symm a with a' | a' <;> rcases finSumFinEquiv.symm b with b' | b' <;>
    (simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.zero_apply, Matrix.map_apply]; simp)

def blkDiag {m : ℕ} (X : GL (Fin m) (Qp p)) : GL (Fin (m + m)) (Qp p) where
  val := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks X.val 0 0 1)
  inv := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (X⁻¹).val 0 0 1)
  val_inv := by
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp
  inv_val := by
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp

theorem blockDiag_conj_fromBlocks {m : ℕ} (X : GL (Fin m) (Qp p)) (t : Qp p) (A C : Matrix (Fin m) (Fin m) (Qp p)) :
    (blkDiag X).val * (t • Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 C)) * ((blkDiag X)⁻¹).val =
      t • Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (X.val * A * (X⁻¹).val) 0 0 C) := by
  change Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks X.val 0 0 1) * _ *
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (X⁻¹).val 0 0 1) = _
  simp only [Matrix.reindex_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_multiply]
  simp

theorem twistedBlock_conj {E₁ E₂ : PadicCoeffField p} {m : ℕ} (n j : ℤ) (V₁ W₁ : Γ p → Matrix (Fin m) (Fin m) (OE E₁))
    (V₂ W₂ : Γ p → Matrix (Fin m) (Fin m) (OE E₂)) (X : GL (Fin m) (Qp p)) (g : Γ p)
    (h1 : (V₂ g).map (OE E₂).val = X.val * (V₁ g).map (OE E₁).val * (X⁻¹).val)
    (h2 : (W₂ g).map (OE E₂).val = (W₁ g).map (OE E₁).val) :
    PeriodModule.twistedBlockSum n j V₂ W₂ g = (blkDiag X).val * PeriodModule.twistedBlockSum n j V₁ W₁ g * ((blkDiag X)⁻¹).val := by
  rw [twistedBlock_eq_smul_fromBlocks, twistedBlock_eq_smul_fromBlocks, blockDiag_conj_fromBlocks, h1, h2]

theorem norm_twistedBlock_le_one {E : PadicCoeffField p} {m m' : ℕ} (n j : ℤ) (V : Γ p → Matrix (Fin m) (Fin m) (OE E))
    (W : Γ p → Matrix (Fin m') (Fin m') (OE E)) (g : Γ p) (a b : Fin (m + m')) : ‖PeriodModule.twistedBlockSum n j V W g a b‖ ≤ 1 := by
  have key : ∀ x : OE E, ‖(x : Qp p)‖ ≤ 1 := fun x => x.2.2
  simp only [PeriodModule.twistedBlockSum, Matrix.map_apply]; exact key _

def extendCoeffGL {E₁ E₂ : PadicCoeffField p} (hle : E₁ ≤ E₂) {m : ℕ} (ρ : Γ p → GL (Fin m) (OE E₁)) (g : Γ p) : GL (Fin m) (OE E₂) :=
  Matrix.GeneralLinearGroup.map (inc hle).toRingHom (ρ g)

theorem extendCoeffGL_map_val {E₁ E₂ : PadicCoeffField p} (hle : E₁ ≤ E₂) {m : ℕ} (ρ : Γ p → GL (Fin m) (OE E₁)) (g : Γ p) :
    (extendCoeffGL hle ρ g).val.map (OE E₂).val = (ρ g).val.map (OE E₁).val := by
  ext; rfl

theorem toL_extendCoeffGL {E₁ E₂ : PadicCoeffField p} (hle : E₁ ≤ E₂) {m : ℕ} (ρ : Γ p → GL (Fin m) (OE E₁)) :
    toL (extendCoeffGL hle ρ) = toL ρ :=
  funext fun g => Units.ext (extendCoeffGL_map_val hle ρ g)

theorem isRep_extendCoeffGL {E₁ E₂ : PadicCoeffField p} (hle : E₁ ≤ E₂) {m : ℕ} {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin m) (OE E₁)}
    (h : PeriodModule.Rp H (fun g => (ρ g).val)) : PeriodModule.Rp H (fun g => (extendCoeffGL hle ρ g).val) :=
  rp_of_conj (V₁ := fun g => (ρ g).val) (V₂ := fun g => (extendCoeffGL hle ρ g).val) 1
    (fun g _ => by rw [extendCoeffGL_map_val, Units.val_one, inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]) h

theorem limLoc_of_conj {H : Subgroup (Γ p)} {f : ℕ} {T : Finset (Γ p)} {π : Γ p → Qp p} {E₁ E₂ : PadicCoeffField p} (hle : E₁ ≤ E₂)
    {m : ℕ} {ρ₁ : Γ p → GL (Fin m) (OE E₁)} {ρ₂ : Γ p → GL (Fin m) (OE E₂)} {w₁ : Γ p → Fin m → ℤ} {a : ℕ → Qp p}
    (X : GL (Fin m) (Qp p))
    (hc : ∀ h ∈ H, (ρ₂ h).val.map (OE E₂).val = X.val * (ρ₁ h).val.map (OE E₁).val * (X⁻¹).val)
    (hL : LimLoc H f T π ρ₁ w₁ a) : LimLoc H f T π ρ₂ w₁ a := by
  obtain ⟨ρ', wt, wt', hR1, hR', hD, hlim⟩ := hL
  have hR2 : PeriodModule.Rp H (fun h => (ρ₂ h).val) := rp_of_conj X hc hR1
  have hD2 : ∀ δ, PhiModuleTheory.T.DBs (toL ρ₂) δ (wt δ) := fun δ => dbs_conj_of_isOpen hR1.op X
    (fun g hg => Units.ext (by rw [Units.val_mul, Units.val_mul]; exact hc g hg)) (hD δ).1
  have hD2' : ∀ δ, PhiModuleTheory.T.DBs (toL (extendCoeffGL hle ρ')) δ (wt' δ) := fun δ => by rw [toL_extendCoeffGL]; exact (hD δ).2
  have hP : ∀ (n j : ℤ) (M : ℕ) (w s : Γ p → Fin (m + m) → ℤ) (A' : ℕ → Qp p),
      Classicality.LimPts H f T π m M (PeriodModule.twistedBlockSum n j (fun h => (ρ₁ h).val) fun h => (ρ' h).val) w s A' →
      Classicality.LimPts H f T π m M (PeriodModule.twistedBlockSum n j (fun h => (ρ₂ h).val) fun h => (extendCoeffGL hle ρ' h).val) w s A' :=
    fun n j M w s A' h5 => limPts_conj₂ (blkDiag X)
      (fun g hg => twistedBlock_conj n j (fun h => (ρ₁ h).val) (fun h => (ρ' h).val) (fun h => (ρ₂ h).val)
        (fun h => (extendCoeffGL hle ρ' h).val) X g (hc g hg) (extendCoeffGL_map_val hle ρ' g))
      (fun g _ a b => norm_twistedBlock_le_one n j _ _ g a b) h5
  refine ⟨extendCoeffGL hle ρ', wt, wt', hR2, isRep_extendCoeffGL hle hR', fun δ => ⟨hD2 δ, hD2' δ⟩, fun M₀ hM₀ Z => ?_⟩
  obtain ⟨j, hj, n, M, w, s, A', h1, h2, h3, h4, h5, h6⟩ := hlim M₀ hM₀ Z
  exact ⟨j, hj, n, M, w, s, A', h1, h2, h3, h4, hP n j M w s A' h5, h6⟩

end ConjugateRefinedLimit
end ChangeOfWeight
end
end
section

open scoped Matrix
open PadicHodge

noncomputable section
namespace ChangeOfWeight
namespace RefinedLimitAtPlace
variable {p : ℕ} [Fact p.Prime]

def contragredientGL {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (A : GL ι R) : GL ι R where
  val := (A⁻¹).valᵀ
  inv := A.valᵀ
  val_inv := by rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.transpose_one]

theorem contragredientGL_val {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (A : GL ι R) :
    (contragredientGL A).val = (A⁻¹).valᵀ := rfl

theorem rp_dualG {E : PadicCoeffField p} {m : ℕ} {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin m) (OE E)}
    (h : PeriodModule.Rp H (fun g => (ρ g).val)) : PeriodModule.Rp H (fun g => (contragredientGL (ρ g)).val) where
  op := h.op
  one := by
    have h1 : ρ 1 = 1 := Units.ext h.one
    simp [contragredientGL, h1]
  mul := fun a ha b hb => by
    have e : ρ (a * b) = ρ a * ρ b := Units.ext (by rw [Units.val_mul]; exact h.mul a ha b hb)
    simp only [contragredientGL, e, mul_inv_rev, Units.val_mul, Matrix.transpose_mul]
  cts := fun k => (h.cts k).imp fun U hU => ⟨hU.1, fun g hg gH i j => by
    have e : (contragredientGL (ρ g)).val - 1 = (((ρ g)⁻¹).val * (1 - (ρ g).val))ᵀ := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.transpose_sub,
        Matrix.transpose_one]
      rfl
    rw [e, Matrix.transpose_apply, Matrix.mul_apply]
    refine Finset.dvd_sum fun l _ => Dvd.dvd.mul_left ?_ _
    have := hU.2 g hg gH l i
    rw [← neg_sub, Matrix.neg_apply]
    exact (dvd_neg).2 this⟩

theorem rp_conj_of_isOpen {A : Type} [CommRing A] {ι : Type} [Fintype ι] [DecidableEq ι] {H H' : Subgroup (Γ p)}
    {V : Γ p → Matrix ι ι A} (γ : Γ p) (hH : IsOpen (H : Set (Γ p))) (hc : ∀ h ∈ H, γ * h * γ⁻¹ ∈ H')
    (h : PeriodModule.Rp H' V) : PeriodModule.Rp H (fun g => V (γ * g * γ⁻¹)) where
  op := hH
  one := by simp only [mul_one, mul_inv_cancel]; exact h.one
  mul := fun a ha b hb => by
    rw [show γ * (a * b) * γ⁻¹ = (γ * a * γ⁻¹) * (γ * b * γ⁻¹) by group]
    exact h.mul _ (hc a ha) _ (hc b hb)
  cts := fun k => by
    obtain ⟨U, hU, hUc⟩ := h.cts k
    refine ⟨U.comap (MulAut.conj γ).toMonoidHom, ?_, fun g hg gH => hUc _ hg (hc g gH)⟩
    exact hU.preimage ((continuous_const.mul continuous_id).mul continuous_const)

theorem limPts_congr {H : Subgroup (Γ p)} {f : ℕ} {T : Finset (Γ p)} {π π' : Γ p → Qp p} {m M N : ℕ}
    {ρ : Γ p → Matrix (Fin N) (Fin N) (Qp p)} {w s : Γ p → Fin N → ℤ} {A : ℕ → Qp p}
    (hπ : ∀ δ ∈ T, π δ = π' δ) (h : Classicality.LimPts H f T π m M ρ w s A) : Classicality.LimPts H f T π' m M ρ w s A := by
  obtain ⟨r, k, α, h1, h2, h3, h4⟩ := h
  refine ⟨r, k, α, h1, h2, h3, fun i hi => ?_⟩
  have e : (fun n => (∏ l : Fin N, if l.val < i then α n l else 1) /
      ∏ δ ∈ T, π' δ ^ ((M * p ^ k n : ℕ) * PeriodModule.partialWeightSum (s δ) i)) = (fun n => (∏ l : Fin N, if l.val < i then α n l else 1) /
      ∏ δ ∈ T, π δ ^ ((M * p ^ k n : ℕ) * PeriodModule.partialWeightSum (s δ) i)) := funext fun n => by
    congr 1
    exact Finset.prod_congr rfl fun δ hδ => by rw [hπ δ hδ]
  rw [e]
  exact h4 i hi

theorem limLoc2_congr {H : Subgroup (Γ p)} {f : ℕ} {T : Finset (Γ p)} {π π' : Γ p → Qp p} {E' : PadicCoeffField p} {m : ℕ}
    {ρ₁ ρ' : Γ p → GL (Fin m) (OE E')} {w₁ : Γ p → Fin m → ℤ} {a : ℕ → Qp p}
    (hπ : ∀ δ ∈ T, π δ = π' δ) (h : LimLoc2 H f T π ρ₁ ρ' w₁ a) : LimLoc2 H f T π' ρ₁ ρ' w₁ a := by
  obtain ⟨wt, wt', h1, h2, h3, h4⟩ := h
  refine ⟨wt, wt', h1, h2, h3, fun M₀ hM₀ Z => ?_⟩
  obtain ⟨j, hj, n, M, w, s, A', e1, e2, e3, e4, e5, e6⟩ := h4 M₀ hM₀ Z
  exact ⟨j, hj, n, M, w, s, A', e1, e2, e3, e4, limPts_congr hπ e5, e6⟩

theorem limAt2_conj {H : Subgroup (Γ p)} {f : ℕ} {T : Finset (Γ p)} {π π' : Γ p → Qp p} {m : ℕ}
    {ρ ρ₂ σ σ₂ : Γ p → Matrix (Fin m) (Fin m) (Qp p)} {w₁ : Γ p → Fin m → ℤ} {a : ℕ → Qp p}
    (X Y : GL (Fin m) (Qp p)) (hX : ∀ h ∈ H, σ h * X.val = X.val * ρ h) (hY : ∀ h ∈ H, σ₂ h * Y.val = Y.val * ρ₂ h)
    (hπ : ∀ δ ∈ T, π δ = π' δ) (hL : LimAt2 H f T π ρ ρ₂ w₁ a) : LimAt2 H f T π' σ σ₂ w₁ a := by
  obtain ⟨E', fd, ρ₁, ρ', β, β', h1, h2, h3⟩ := hL
  refine ⟨E', fd, ρ₁, ρ', X * β, Y * β', fun h hh => ?_, fun h hh => ?_, limLoc2_congr hπ h3⟩
  · rw [Units.val_mul, ← Matrix.mul_assoc, hX h hh, Matrix.mul_assoc, h1 h hh, ← Matrix.mul_assoc]
  · rw [Units.val_mul, ← Matrix.mul_assoc, hY h hh, Matrix.mul_assoc, h2 h hh, ← Matrix.mul_assoc]

theorem limAt2_cast {H : Subgroup (Γ p)} {f : ℕ} {T : Finset (Γ p)} {π : Γ p → Qp p} {m r : ℕ} (hrm : m = r)
    {ρ ρ₂ : Γ p → Matrix (Fin r) (Fin r) (Qp p)} {w₁ : Γ p → Fin r → ℤ} {a : ℕ → Qp p}
    (hL : LimAt2 H f T π ρ ρ₂ w₁ a) :
    LimAt2 H f T π (fun g => (ρ g).submatrix (Fin.cast hrm) (Fin.cast hrm))
      (fun g => (ρ₂ g).submatrix (Fin.cast hrm) (Fin.cast hrm)) (fun δ k => w₁ δ (Fin.cast hrm k)) a := by
  subst hrm
  exact hL

end RefinedLimitAtPlace
end ChangeOfWeight
end
end
section

open scoped Matrix
open PadicHodge

noncomputable section
namespace ChangeOfWeight
namespace RefinedLimitAtPlace
variable {p : ℕ} [Fact p.Prime]

theorem contragredientGL_mul {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (A B : GL ι R) :
    contragredientGL (A * B) = contragredientGL A * contragredientGL B :=
  Units.ext (by simp only [contragredientGL_val, mul_inv_rev, Units.val_mul, Matrix.transpose_mul])

theorem contragredientGL_one {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] : contragredientGL (1 : GL ι R) = 1 :=
  Units.ext (by simp only [contragredientGL_val, inv_one, Units.val_one, Matrix.transpose_one])

theorem contragredientGL_map {ι R S : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S] (f : R →+* S) (A : GL ι R) :
    contragredientGL (Matrix.GeneralLinearGroup.map f A) = Matrix.GeneralLinearGroup.map f (contragredientGL A) := by
  apply Units.ext
  rw [contragredientGL_val, ← map_inv]
  rfl

theorem conj_inv {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] {A B : Matrix ι ι R} (β : GL ι R)
    (h : A * β.val = β.val * B) : B * (β⁻¹).val = (β⁻¹).val * A :=
  calc B * (β⁻¹).val = (β⁻¹).val * β.val * B * (β⁻¹).val := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    _ = (β⁻¹).val * (β.val * B) * (β⁻¹).val := by rw [Matrix.mul_assoc (β⁻¹).val]
    _ = (β⁻¹).val * (A * β.val) * (β⁻¹).val := by rw [h]
    _ = (β⁻¹).val * A := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]

theorem conj_eq {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] {B : Matrix ι ι R} (A β : GL ι R)
    (h : A.val * β.val = β.val * B) : B = (β⁻¹ * A * β).val :=
  calc B = (β⁻¹).val * (β.val * B) := by
        rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    _ = (β⁻¹).val * (A.val * β.val) := by rw [h]
    _ = (β⁻¹ * A * β).val := by rw [Units.val_mul, Units.val_mul, Matrix.mul_assoc]

theorem dual_conj {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (A B β : GL ι R)
    (h : A.val * β.val = β.val * B.val) : (contragredientGL A).val * (contragredientGL β).val = (contragredientGL β).val * (contragredientGL B).val := by
  have e : A * β = β * B := Units.ext (by rw [Units.val_mul, Units.val_mul]; exact h)
  rw [← Units.val_mul, ← Units.val_mul, ← contragredientGL_mul, ← contragredientGL_mul, e]

theorem endHyp {H : Subgroup (Γ p)} {m r : ℕ} (hrm : m = r)
    {X X2 : Γ p → GL (Fin r) (Qp p)} {Y1 Y2 : Γ p → Matrix (Fin m) (Fin m) (Qp p)}
    (β₁ β₂ : GL (Fin m) (Qp p))
    (h1 : ∀ g ∈ H, (X g).val.submatrix (Fin.cast hrm) (Fin.cast hrm) * β₁.val = β₁.val * Y1 g)
    (h2 : ∀ g ∈ H, (X2 g).val.submatrix (Fin.cast hrm) (Fin.cast hrm) * β₂.val = β₂.val * Y2 g)
    {E₁ E₂ : PadicCoeffField p} [FiniteDimensional ℚ_[p] E₁] [FiniteDimensional ℚ_[p] E₂]
    {ρ₁ : Γ p → GL (Fin m) (OE E₁)} {ρ₂ : Γ p → GL (Fin m) (OE E₂)}
    (γ₁ γ₂ : GL (Fin m) (Qp p)) (e1 : ∀ g ∈ H, Y1 g * γ₁.val = γ₁.val * (ρ₁ g).val.map (OE E₁).val)
    (e2 : ∀ g ∈ H, Y2 g * γ₂.val = γ₂.val * (ρ₂ g).val.map (OE E₂).val)
    (r1 : PeriodModule.Rp H (fun h => (ρ₁ h).val)) (r2 : PeriodModule.Rp H (fun h => (ρ₂ h).val))
    (d1 : ∀ δ, ∃ wt, PhiModuleTheory.T.DBs (toL ρ₁) δ wt) (d2 : ∀ δ, ∃ wt, PhiModuleTheory.T.DBs (toL ρ₂) δ wt) :
    ∃ (E₃ : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E₃) (σ₁ σ₂ : Γ p → GL (Fin r) (OE E₃)) (β β' : GL (Fin r) (Qp p)),
      PeriodModule.Rp H (fun h => (σ₁ h).val) ∧ PeriodModule.Rp H (fun h => (σ₂ h).val) ∧
      (∀ δ, ∃ wt wt' : Fin r → ℤ, PhiModuleTheory.T.DBs (toL σ₁) δ wt ∧ PhiModuleTheory.T.DBs (toL σ₂) δ wt') ∧
      (∀ h ∈ H, (X h).val * β.val = β.val * (σ₁ h).val.map (OE E₃).val) ∧
      ∀ h ∈ H, ((X2 h)⁻¹).val.transpose * β'.val = β'.val * (σ₂ h).val.map (OE E₃).val := by
  subst hrm
  have hl1 : E₁ ≤ E₁ ⊔ E₂ := le_sup_left
  have hl2 : E₂ ≤ E₁ ⊔ E₂ := le_sup_right
  have hd : ∀ g, toL (fun g => contragredientGL (ρ₂ g)) g = contragredientGL (toL ρ₂ g) := fun g => (contragredientGL_map _ _).symm
  refine ⟨E₁ ⊔ E₂, inferInstance, ConjugateRefinedLimit.extendCoeffGL hl1 ρ₁, ConjugateRefinedLimit.extendCoeffGL hl2 (fun g => contragredientGL (ρ₂ g)), β₁ * γ₁, contragredientGL (β₂ * γ₂),
    ConjugateRefinedLimit.isRep_extendCoeffGL hl1 r1, ConjugateRefinedLimit.isRep_extendCoeffGL hl2 (rp_dualG r2), fun δ => ?_, fun h hh => ?_, fun h hh => ?_⟩
  · obtain ⟨w, hw⟩ := d1 δ
    obtain ⟨w', hw'⟩ := d2 δ
    refine ⟨w, fun l => -w' l, by rw [ConjugateRefinedLimit.toL_extendCoeffGL]; exact hw, ?_⟩
    rw [ConjugateRefinedLimit.toL_extendCoeffGL]
    exact (PhiModuleTheory.T.deRhamBasis_laws p).dual _ H (toL ρ₂) _ δ w' r2.op (fun g _ => by rw [hd g]; rfl) hw'
  · have h1' : (X h).val * β₁.val = β₁.val * Y1 h := h1 h hh
    rw [ConjugateRefinedLimit.extendCoeffGL_map_val, Units.val_mul, ← Matrix.mul_assoc, h1', Matrix.mul_assoc, e1 h hh, ← Matrix.mul_assoc]
  · have h2' : (X2 h).val * β₂.val = β₂.val * Y2 h := h2 h hh
    have hc : (X2 h).val * (β₂ * γ₂).val = (β₂ * γ₂).val * (toL ρ₂ h).val := by
      change _ = _ * (ρ₂ h).val.map (OE E₂).val
      rw [Units.val_mul, ← Matrix.mul_assoc, h2', Matrix.mul_assoc, e2 h hh, ← Matrix.mul_assoc]
    have := dual_conj (X2 h) (toL ρ₂ h) (β₂ * γ₂) hc
    have e : (contragredientGL (ρ₂ h)).val.map (OE E₂).val = (contragredientGL (toL ρ₂ h)).val := by rw [← hd h]; rfl
    rw [ConjugateRefinedLimit.extendCoeffGL_map_val, e]
    exact this

theorem limTr {H : Subgroup (Γ p)} {f : ℕ} {T : Finset (Γ p)} {π π' : Γ p → Qp p} {m r : ℕ} (hrm : m = r)
    {X X2 : Γ p → GL (Fin r) (Qp p)} {Y1 Y2 : Γ p → Matrix (Fin m) (Fin m) (Qp p)} (β₁ β₂ : GL (Fin m) (Qp p))
    (h1 : ∀ g ∈ H, (X g).val.submatrix (Fin.cast hrm) (Fin.cast hrm) * β₁.val = β₁.val * Y1 g)
    (h2 : ∀ g ∈ H, (X2 g).val.submatrix (Fin.cast hrm) (Fin.cast hrm) * β₂.val = β₂.val * Y2 g)
    {w₁ : Γ p → Fin r → ℤ} {a : ℕ → Qp p} (hπ : ∀ δ ∈ T, π δ = π' δ)
    (hL : LimAt2 H f T π (fun g => (X g).val) (fun g => ((X2 g)⁻¹).val.transpose) w₁ a) :
    LimAt2 H f T π' Y1 (fun g => (Y2 g)⁻¹ᵀ) (fun δ k => w₁ δ (Fin.cast hrm k)) a := by
  subst hrm
  refine limAt2_conj β₁⁻¹ (contragredientGL β₂⁻¹) (fun h hh => conj_inv β₁ (h1 h hh)) (fun h hh => ?_) hπ hL
  rw [conj_eq (X2 h) β₂ (h2 h hh), ← Matrix.coe_units_inv]
  change (contragredientGL (β₂⁻¹ * X2 h * β₂)).val * (contragredientGL β₂⁻¹).val = (contragredientGL β₂⁻¹).val * (contragredientGL (X2 h)).val
  rw [← Units.val_mul, ← Units.val_mul, contragredientGL_mul, contragredientGL_mul, mul_assoc, ← contragredientGL_mul β₂, mul_inv_cancel, contragredientGL_one,
    mul_one]

end RefinedLimitAtPlace
end ChangeOfWeight
end
end
section

open scoped Matrix
open PadicHodge

noncomputable section
namespace ChangeOfWeight
namespace ConjugateRefinedLimit
variable {p : ℕ} [Fact p.Prime]

theorem eq_conj_of_common_intertwiner {n : Type} [Fintype n] [DecidableEq n] (Y D R : Matrix n n (Qp p)) (β β₁ : GL n (Qp p))
    (hv : Y * β.val = β.val * D) (h1 : Y * β₁.val = β₁.val * R) :
    D = (β⁻¹ * β₁).val * R * ((β⁻¹ * β₁)⁻¹).val := by
  have hY : Y = β₁.val * R * (β₁⁻¹).val := by rw [← h1, mul_assoc, Units.mul_inv, mul_one]
  have hD : D = (β⁻¹).val * Y * β.val := by rw [mul_assoc, hv, ← mul_assoc, Units.inv_mul, one_mul]
  rw [hD, hY, mul_inv_rev, inv_inv]; simp only [Units.val_mul, mul_assoc]

theorem eq_conj_of_intertwiner_trans {n : Type} [Fintype n] [DecidableEq n] (Y' Y R : Matrix n n (Qp p)) (β₂ β₁ : GL n (Qp p))
    (hx : Y' * β₂.val = β₂.val * Y) (h1 : Y * β₁.val = β₁.val * R) :
    Y' = (β₂ * β₁).val * R * ((β₂ * β₁)⁻¹).val := by
  have hY : Y = β₁.val * R * (β₁⁻¹).val := by rw [← h1, mul_assoc, Units.mul_inv, mul_one]
  have hY' : Y' = β₂.val * Y * (β₂⁻¹).val := by rw [← hx, mul_assoc, Units.mul_inv, mul_one]
  rw [hY', hY, mul_inv_rev]; simp only [Units.val_mul, mul_assoc]

theorem crystallineChar_liftU {E₁ E₂ : PadicCoeffField p} (hle : E₁ ≤ E₂) {H : Subgroup (Γ p)} {f : ℕ} {η : Γ p → (OE E₁)ˣ} {A : Qp p}
    {e : Γ p → ℤ} (h : Classicality.IsCrystallineCharacter H f η A e) : Classicality.IsCrystallineCharacter H f (PeriodModule.UnitValueMap.extendCharacterValues hle η) A e := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨rp_of_conj 1 (fun g _ => ?_) h1, ?_, ?_, ?_⟩
  · rw [Units.val_one, inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]
    ext a b; simp only [Matrix.map_apply, Matrix.diagonal_apply]; split_ifs <;> rfl
  · rw [PeriodModule.UnitValueMap.charRep_extendCharacterValues]; exact h2
  · rw [PeriodModule.UnitValueMap.charRep_extendCharacterValues]; exact h3
  · rw [PeriodModule.UnitValueMap.charRep_extendCharacterValues]; exact h4

theorem big_mono {H : Subgroup (Γ p)} {E E' : PadicCoeffField p} (hle : E ≤ E') (h : PeriodModule.Big H E) : PeriodModule.Big H E' :=
  fun a ha γ => hle (h a ha γ)

theorem pi_ne {H : Subgroup (Γ p)} {f : ℕ} {T : Finset (Γ p)} {π : Γ p → Qp p} (h : Classicality.EmbeddingRepresentatives H f T π) :
    ∀ δ ∈ T, π δ ≠ 0 := by
  intro δ hδ h0
  have := h.abs δ hδ
  rw [h0, norm_zero, zero_pow (Finset.card_ne_zero_of_mem hδ)] at this
  exact (pow_pos (norm_prime_pos (p := p)) f).ne this

end ConjugateRefinedLimit
end ChangeOfWeight
end
end
section

open scoped Matrix
open PadicHodge

noncomputable section
namespace ChangeOfWeight
namespace ConjugateRefinedLimit
variable {p : ℕ} [Fact p.Prime]

theorem pNeZero : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero

theorem normalizedEigenvalue_ne_zero {m : ℕ} {R Em Tp : Type} [CommRing R] {Pd : PlacesOverPData p m R Em Tp} {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]
    (hOk : Pd.Ok E) (lam : Em → Fin m → ℤ) {u : Tp → Qp p} (hu : ∀ v, ∀ i ≤ m, u (Pd.tU v i) ≠ 0) (v : Pd.V) :
    ∀ i, 1 ≤ i → i ≤ m → Pd.aU lam u v i ≠ 0 := fun i _ hi => by
  simp only [ChangeOfWeight.PlacesOverPData.aU]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ pNeZero)) (hu v i hi))
    (Finset.prod_ne_zero_iff.2 fun δ hδ => zpow_ne_zero _ (pi_ne (hOk.emb v) δ hδ))

theorem weight_eq_of_same_embedding {m : ℕ} {R Em Tp : Type} [CommRing R] {Pd : PlacesOverPData p m R Em Tp} {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]
    (hOk : Pd.Ok E) (w : Em → Fin m → ℤ) (v : Pd.V) :
    ∀ δ δ', Classicality.SameFixedFieldEmbedding (Pd.H v) δ δ' → Pd.hw w v δ = Pd.hw w v δ' := fun δ δ' hs =>
  funext fun l => by simp only [ChangeOfWeight.PlacesOverPData.hw, hOk.same v δ δ' hs]

theorem identLoc_of (h : PeriodModule.IdentL p) : ChangeOfWeight.T.IdentLoc p := by
  intro E _ m R Em Tp _ Pd Φ lam y u χ α wt hOk hLR hu hχ hβ v i hi1 him
  obtain ⟨w, -, hLA⟩ := hLR
  obtain ⟨Ea, hEa, ρ₁, β₁, hβ₁, hLL⟩ := hLA v
  obtain ⟨β, hβv⟩ := hβ v
  have hle1 : E ≤ E ⊔ Ea := le_sup_left
  have hle2 : Ea ≤ E ⊔ Ea := le_sup_right
  let χ' : Fin m → Γ p → (OE (E ⊔ Ea))ˣ := fun l => PeriodModule.UnitValueMap.extendCharacterValues hle1 (χ v l)
  have hc : ∀ g ∈ Pd.H v, (PeriodModule.dgG χ' g).val.map (OE (E ⊔ Ea)).val =
      (β⁻¹ * β₁).val * (ρ₁ g).val.map (OE Ea).val * ((β⁻¹ * β₁)⁻¹).val := by
    intro g hg
    have e1 : (PeriodModule.dgG χ' g).val.map (OE (E ⊔ Ea)).val =
        Matrix.diagonal fun l => (((χ v l g : (OE E)ˣ) : OE E) : Qp p) := by
      ext a b; simp only [PeriodModule.dgG, Matrix.map_apply, Matrix.diagonal_apply]; split_ifs <;> rfl
    rw [e1]; exact eq_conj_of_common_intertwiner _ _ _ β β₁ (hβv g hg) (hβ₁ g hg)
  obtain ⟨ρ', wt1, wt1', hRd, hR', hD, hlim⟩ := limLoc_of_conj hle2 (β⁻¹ * β₁) hc hLL
  obtain ⟨M₀, hM₀, hM⟩ := h (E ⊔ Ea) (Pd.H v) (Pd.f v) (Pd.T v) (Pd.π v) (big_mono hle1 (hOk.big v)) (hOk.emb v)
    (fun δ hδ => hle1 (hOk.mem v δ hδ))
  obtain ⟨Z, hZ⟩ := hM m m χ' (α v) (wt v) (Pd.hw w v) (fun g => (ρ' g).val) (Pd.aU lam u v)
    (fun l => crystallineChar_liftU hle1 (hχ v l)) hR' (weight_eq_of_same_embedding hOk w v) (normalizedEigenvalue_ne_zero hOk lam hu v)
  obtain ⟨j, hj, n, M, w', s, A', h1, h2, h3, -, h5, h6⟩ := hlim M₀ hM₀ Z
  exact hZ j hj n M w' s A' h1 (fun δ δ' hs => (h2 δ δ' hs).2) h3 h5 h6 i hi1 him

end ConjugateRefinedLimit
end ChangeOfWeight
end
end
