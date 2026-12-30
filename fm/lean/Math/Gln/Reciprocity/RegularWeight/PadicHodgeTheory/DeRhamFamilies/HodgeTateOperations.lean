import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.ResiduesAndInertia
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodData.AbstractPeriodRings
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.PowerExpansions
section

open scoped Matrix
open PadicHodge PadicHodge.G PadicHodge.W Matrix

namespace PhiModuleTheory.T
namespace HodgeTateReduction
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem hodgeTateBasis_of_deRhamBasis {ρ : LRep p n} {δ w} (h : DBs ρ δ w) : W.HasWeightEigenbasis₂ ρ δ w := by
  obtain ⟨U, M, hU, h⟩ := h
  refine ⟨U, GeneralLinearGroup.map (thD p) M, hU, fun g hg => ?_⟩
  have := congrArg (·.map (thD p)) (h g hg)
  simp only [Matrix.map_mul, Matrix.map_map, Function.comp_def, diagonal_map (map_zero _), thetaBdR_algClosureToBdRPlus,
    thetaBdR_galois, coe_epsL_zpow_eq_eC_zpow] at this
  exact this

theorem eps_fix (s g : Γ p) (i : ℤ) : s ((epsL g ^ i : (Qp p)ˣ) : Qp p) = ((epsL g ^ i : (Qp p)ˣ) : Qp p) := by
  have h : Units.map (s : Qp p →* Qp p) (epsL g) = epsL g := Units.ext (galois_apply_algebraMap_padicInt s _)
  have := congrArg Units.val (congrArg (· ^ i) h)
  simp only [← map_zpow] at this
  exact this

theorem eps_conj (s g : Γ p) : epsL (s⁻¹ * g * s) = epsL g := by
  rw [cyclotomicCharacter_map_mul, cyclotomicCharacter_map_mul, mul_comm (epsL s⁻¹), mul_assoc, ← cyclotomicCharacter_map_mul, inv_mul_cancel, cyclotomicCharacter_map_one, mul_one]

def rr (δ : Γ p) : Qp p →+* BdRPlus p := (fD p).comp (δ⁻¹ : Γ p).toRingEquiv.toRingHom
theorem twistedEmbedding_apply₄ (δ : Γ p) (a) : rr δ a = fD p (δ⁻¹ a) := rfl
theorem galois_twistedEmbedding_mul (s δ : Γ p) (a) : σDp s (rr (δ * s) a) = rr δ a := by
  rw [twistedEmbedding_apply₄, galois_algClosureToBdRPlus, twistedEmbedding_apply₄, ← AlgEquiv.mul_apply, show s * (δ * s)⁻¹ = δ⁻¹ by group]

theorem res_of {U : Subgroup (Γ p)} {ρ ρ' : LRep p n} {X : GL (Fin n) (Qp p)} {s δ : Γ p} {w}
    (ho : IsOpen (U : Set (Γ p))) (e : ∀ g ∈ U, ρ' g = X * ρ (s⁻¹ * g * s) * X⁻¹)
    (h : DBs ρ (δ * s) w) : DBs ρ' δ w := by
  obtain ⟨U₀, A, hU, h⟩ := h
  replace h : ∀ g ∈ U₀, (ρ g).val.map (rr (δ * s)) * A.val.map (σDp g) *
    diagonal (fun l => fD p ((epsL g ^ w l : (Qp p)ˣ) : Qp p)) = A.val := h
  obtain ⟨V, v1, v2⟩ := fix_mat (X.val.map (δ⁻¹ : Γ p))
  refine ⟨U ⊓ V ⊓ U₀.comap (MulAut.conj s⁻¹).toMonoidHom,
    GeneralLinearGroup.map (rr δ) X * GeneralLinearGroup.map (σDp s) A, (ho.inter v1).inter
      (hU.preimage ((continuous_const.mul continuous_id).mul continuous_const)), fun g hg => ?_⟩
  have h1 := congrArg (·.map (σDp s)) (h (s⁻¹ * g * s) (by simpa using hg.2))
  have h2 : (X.val.map (rr δ)).map (σDp g) = X.val.map (rr δ) := by
    ext i j
    simp only [Matrix.map_apply, twistedEmbedding_apply₄, galois_algClosureToBdRPlus]
    exact congrArg _ (v2 g hg.1.2 i j)
  simp only [Matrix.map_mul, Matrix.map_map, Function.comp_def, galois_twistedEmbedding_mul, diagonal_map (map_zero _),
    galois_algClosureToBdRPlus, eps_fix, eps_conj, ← σDp_mul] at h1
  change (ρ' g).val.map (rr δ) * (X.val.map (rr δ) * A.val.map (σDp s)).map (σDp g) * _ =
    X.val.map (rr δ) * A.val.map (σDp s)
  rw [e g hg.1.1, Matrix.map_mul, h2]
  conv_rhs => rw [← h1]
  simp only [Units.val_mul, Matrix.map_mul, Matrix.map_map, Function.comp_def, ← σDp_mul, mul_assoc]
  rw [← mul_assoc (X⁻¹.val.map _), ← Matrix.map_mul]; simp

theorem twist_of {U : Subgroup (Γ p)} {ρ τ : LRep p n} {c : ℤ} {δ w} (ho : IsOpen (U : Set (Γ p)))
    (e : ∀ g ∈ U, (τ g).val = ((epsL g ^ c : (Qp p)ˣ) : Qp p) • (ρ g).val) (h : DBs ρ δ w) :
    DBs τ δ fun l => w l - c := by
  obtain ⟨U₀, A, hU, h⟩ := h
  refine ⟨U ⊓ U₀, A, ho.inter hU, fun g hg => ?_⟩
  conv_rhs => rw [← h g hg.2]
  rw [e g hg.1]
  ext i j
  have k : ∀ l, fD p ((epsL g ^ c : (Qp p)ˣ) : Qp p) * fD p ((epsL g ^ (w l - c) : (Qp p)ˣ) : Qp p) =
      fD p ((epsL g ^ w l : (Qp p)ˣ) : Qp p) := fun l => by
    rw [← map_mul, ← Units.val_mul, ← _root_.zpow_add, add_sub_cancel]
  have k2 : δ⁻¹ ((epsL g ^ c : (Qp p)ˣ) : Qp p) = ((epsL g ^ c : (Qp p)ˣ) : Qp p) := eps_fix _ _ _
  rw [mul_diagonal, mul_diagonal]
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
    k2, ← k j, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem dual_of {U : Subgroup (Γ p)} {ρ τ : LRep p n} {δ w} (ho : IsOpen (U : Set (Γ p)))
    (e : ∀ g ∈ U, (τ g).val = (ρ g)⁻¹.valᵀ) (h : DBs ρ δ w) : DBs τ δ fun l => -w l := by
  obtain ⟨U₀, A, hU, h⟩ := h
  refine ⟨U ⊓ U₀, inverseTransposeGL A, ho.inter hU, fun g hg => ?_⟩
  rw [e g hg.1, transpose_map]
  refine dual_eq (σDp g) (map_inv_mul (rr δ) (ρ g)) A.mul_inv ?_ (h g hg.2)
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext l
  change fD p _ * fD p ((epsL g ^ (-w l) : (Qp p)ˣ) : Qp p) = _
  rw [← map_mul, ← Units.val_mul, _root_.zpow_neg, mul_inv_cancel]; simp

section
variable {T T' : Type} [CommRing T] [CommRing T'] {a b : ℕ}
def bd (X : Matrix (Fin a) (Fin a) T) (Y : Matrix (Fin b) (Fin b) T) :
    Matrix (Fin (a + b)) (Fin (a + b)) T := reindex finSumFinEquiv finSumFinEquiv (fromBlocks X 0 0 Y)
theorem bd_mul (X X' : Matrix (Fin a) (Fin a) T) (Y Y' : Matrix (Fin b) (Fin b) T) :
    bd X Y * bd X' Y' = bd (X * X') (Y * Y') := by
  simp [bd, fromBlocks_multiply]
theorem bd_map (f : T →+* T') (X : Matrix (Fin a) (Fin a) T) (Y : Matrix (Fin b) (Fin b) T) :
    (bd X Y).map f = bd (X.map f) (Y.map f) := by
  ext i j
  simp only [bd, reindex_apply, Matrix.map_apply, submatrix_apply]
  rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp
theorem bd_one : bd (1 : Matrix (Fin a) (Fin a) T) (1 : Matrix (Fin b) (Fin b) T) = 1 := by
  simp [bd]
theorem bd_diag (x : Fin a → T) (y : Fin b → T) :
    bd (diagonal x) (diagonal y) = diagonal (Fin.append x y) := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j <;> simp [bd, diagonal_apply, Fin.ext_iff]
  · intro h; have := i.2; omega
  · intro h; have := j.2; omega
def bdG (X : GL (Fin a) T) (Y : GL (Fin b) T) : GL (Fin (a + b)) T :=
  ⟨bd X.val Y.val, bd X⁻¹.val Y⁻¹.val, by simp [bd_mul, bd_one], by simp [bd_mul, bd_one]⟩
end

theorem sum_of {n₁ n₂ : ℕ} {U : Subgroup (Γ p)} {ρ : LRep p (n₁ + n₂)} {ρ₁ : LRep p n₁} {ρ₂ : LRep p n₂}
    {δ w₁ w₂} (ho : IsOpen (U : Set (Γ p))) (e : ∀ g ∈ U, (ρ g).val = bd (ρ₁ g).val (ρ₂ g).val)
    (h₁ : DBs ρ₁ δ w₁) (h₂ : DBs ρ₂ δ w₂) : DBs ρ δ (Fin.append w₁ w₂) := by
  obtain ⟨U₁, A₁, o₁, h₁⟩ := h₁
  obtain ⟨U₂, A₂, o₂, h₂⟩ := h₂
  refine ⟨U ⊓ U₁ ⊓ U₂, bdG A₁ A₂, (ho.inter o₁).inter o₂, fun g hg => ?_⟩
  have k₁ : (ρ₁ g).val.map (rr δ) * A₁.val.map (σDp g) *
    diagonal (fun l => fD p ((epsL g ^ w₁ l : (Qp p)ˣ) : Qp p)) = A₁.val := h₁ g hg.1.2
  have k₂ : (ρ₂ g).val.map (rr δ) * A₂.val.map (σDp g) *
    diagonal (fun l => fD p ((epsL g ^ w₂ l : (Qp p)ˣ) : Qp p)) = A₂.val := h₂ g hg.2
  have k₃ : (fun l => fD p ((epsL g ^ Fin.append w₁ w₂ l : (Qp p)ˣ) : Qp p)) =
      Fin.append (fun l => fD p ((epsL g ^ w₁ l : (Qp p)ˣ) : Qp p))
        (fun l => fD p ((epsL g ^ w₂ l : (Qp p)ˣ) : Qp p)) := by
    funext l
    obtain ⟨l, rfl⟩ := finSumFinEquiv.surjective l
    rcases l with l | l <;> simp
  change (ρ g).val.map (rr δ) * (bd A₁.val A₂.val).map (σDp g) * _ = bd A₁.val A₂.val
  rw [e g hg.1.1, k₃, ← bd_diag, bd_map, bd_map, bd_mul, bd_mul, k₁, k₂]

end
end HodgeTateReduction
end PhiModuleTheory.T
end
section

open scoped Matrix TensorProduct
open PadicHodge PadicHodge.G PadicHodge.W Matrix PhiModuleTheory.T.HodgeTateReduction

namespace PhiModuleTheory.T
namespace DeRhamEigenbasisOfInvariant
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem t_σ (g : Γ p) (i : ℤ) :
    σD g (tU p ^ i).val = dD p (fD p (epsL g ^ i).val) * (tU p ^ i).val := by
  have : Units.map (σD g).toMonoidHom (tU p) = Units.map (fZ p).toMonoidHom (epsL g) * tU p :=
    Units.ext ((sD_d g _).trans (by rw [galois_tBdRPlus, map_mul]; rfl))
  have := congrArg (fun x => (x ^ i).val) this
  simp only [mul_zpow, ← map_zpow] at this
  exact this

theorem exists_eigenbasis_of_invariant_basis {ρ : LRep p n} {δ : Γ p} {V : Subgroup (Γ p)} (hV : IsOpen (V : Set (Γ p)))
    (W0 : GL (Fin n) (BdR p))
    (h2 : ∀ g ∈ V, ((ρ g).val.map (rr δ)).map (dD p) * W0.val.map (σD g) = W0.val) :
    ∃ a, DBs ρ δ a := by
  have cl : ∀ X : Matrix (Fin n) (Fin n) (BdR p), ∃ (d : ℕ) (P : Matrix (Fin n) (Fin n) (BdRPlus p)),
      P.map (dD p) = (tU p).val ^ d • X := fun X => by
    choose k y hy using fun z : Fin n × Fin n => D_rep (X z.1 z.2)
    refine ⟨∑ z, k z, of fun i j => tD p ^ (∑ z, k z - k (i, j)) * y (i, j), ?_⟩
    ext i j
    simp only [map_apply, map_mul, map_pow, hy, ← tUnit_bdR_val, of_apply, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, ← pow_add]
    rw [Nat.sub_add_cancel (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))]
  obtain ⟨d, P, hP⟩ := cl W0.val
  obtain ⟨e, Q, hQ⟩ := cl W0⁻¹.val
  obtain ⟨u, hu⟩ := tBdRPlus_associated_xi (p := p)
  have inj := Matrix.map_injective (m := Fin n) (n := Fin n) (dD_injective (p := p))
  obtain ⟨G, M, lam, ⟨G, rfl⟩, h3, h4, ⟨M, rfl⟩⟩ := core_aux _ tBdRPlus_associated_xi galois_tBdRPlus n (d + e) V P
    (u.val ^ (d + e) • Q) hV (inj (by
      simp only [Matrix.mul_smul, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_mul, hP, hQ,
        Matrix.smul_mul, smul_smul, Units.mul_inv, ← hu, tUnit_bdR_val, map_mul, map_pow]
      rw [Matrix.map_one _ (map_zero _) (map_one _)]; congr 1; ring)) fun g hg =>
    ⟨Units.map (algebraMap _ (Matrix _ _ _)).toMonoidHom (Units.map (fD p).toMonoidHom (epsL g ^ (d : ℤ)))⁻¹ *
      GeneralLinearGroup.map (rr δ) (ρ g), by
      rw [Units.val_mul, mul_assoc, map_inv, Units.inv_mul_eq_iff_eq_mul]
      refine Eq.trans (inj ?_) (Algebra.smul_def _ _)
      have : (P.map (σDp g)).map (dD p) = (P.map (dD p)).map (σD g) := by ext; exact (sD_d _ _).symm
      have t1 := t_σ g d
      simp only [zpow_natCast, Units.val_pow_eq_pow_val] at t1
      simp only [Matrix.map_mul, this, hP, Matrix.map_smul' _ _ _ (map_mul _), Matrix.mul_smul, t1, smul_smul]
      exact congr(_ • $(h2 g hg))⟩
  have h5 : W0.val * G⁻¹.val.map (fZ p) =
      M⁻¹.val.map (dD p) * diagonal (fun l => (tU p ^ ((lam l : ℤ) - d)).val) := by
    have a := congrArg (·.map (dD p)) (show P * G⁻¹.val.map (fD p) = M⁻¹.val * diagonal (fun l => tD p ^ lam l) by
      rw [Units.eq_inv_mul_iff_mul_eq, ← mul_assoc, h4, mul_assoc, PadicHodge.W.map_inv_mul, mul_one])
    simp only [Matrix.map_mul, hP, Matrix.smul_mul, diagonal_map (map_zero _), map_pow, ← tUnit_bdR_val] at a
    refine ((tU p).isUnit.pow d).smul_left_cancel.1 (a.trans ?_)
    rw [← Matrix.mul_smul, ← diagonal_smul]
    congr 2; funext l
    simp only [Pi.smul_apply, smul_eq_mul, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
      ← _root_.zpow_add, add_sub_cancel]
  refine ⟨fun l => (lam l : ℤ) - d, V, M⁻¹, hV, fun g hg => ?_⟩
  have h6 : (G⁻¹.val.map (fZ p)).map (σD g) = G⁻¹.val.map (fZ p) := by
    have h1 := PadicHodge.W.map_inv_mul (g : Qp p →+* Qp p) G
    simp only [RingHom.coe_coe, h3 g hg] at h1
    conv_rhs => rw [Units.inv_eq_of_mul_eq_one_right h1]
    ext; exact fZ_σ _ _
  have h7 := congrArg (fun X => ((ρ g).val.map (rr δ)).map (dD p) * X.map (σD g)) h5
  simp only [Matrix.map_mul, h6, ← mul_assoc, h2 g hg, diagonal_map (map_zero _), t_σ] at h7
  rw [h5] at h7
  change (ρ g).val.map (rr δ) * M⁻¹.val.map (σDp g) *
      diagonal (fun l => fD p (epsL g ^ ((lam l : ℤ) - d)).val) = M⁻¹.val
  refine inj ?_
  ext i j
  have := congrFun (congrFun h7 i) j
  rw [mul_diagonal, mul_diagonal, ← mul_assoc, Units.mul_left_inj] at this
  have e : (M⁻¹.val.map (σDp g)).map (dD p) = (M⁻¹.val.map (dD p)).map (σD g) := by
    ext; exact (sD_d _ _).symm
  simp only [Matrix.map_mul, diagonal_map (map_zero _), mul_diagonal, e]
  exact this.symm

theorem exists_dBs_of_deR {H : Subgroup (Γ p)} {ρ : LRep p n} (h : DeR H ρ) (δ : Γ p) : ∃ a, DBs ρ δ a := by
  obtain ⟨hρ, W, hW⟩ := h
  obtain ⟨U, hU, h1⟩ := open_fin (ι := Fin n × Fin n) (P := fun z u => ∀ δ,
    nz (fZ p) (δ * u) (W.val z.1 z.2) = nz (fZ p) δ (W.val z.1 z.2)) fun z => (nz_spec (fZ p)).2.1 _
  let V := H ⊓ U.comap (MulAut.conj δ).toMonoidHom
  have hV : IsOpen (V : Set (Γ p)) :=
    hρ.1.inter (hU.preimage ((continuous_const.mul continuous_id).mul continuous_const))
  refine exists_eigenbasis_of_invariant_basis hV (GeneralLinearGroup.map (nz (fZ p) δ⁻¹) W) fun g hg => ?_
  have := congrArg (·.map (nz (fZ p) δ⁻¹)) (hW g hg.1)
  simp only [act, Matrix.map_mul, Matrix.map_map, Function.comp_def, nz_alg, nz_tmap_eq_nz_inv_mul _ (fZ_σ g)] at this
  refine Eq.trans ?_ this
  congr 1
  ext i j
  refine congrArg (σD g) ?_
  rw [show g⁻¹ * δ⁻¹ = δ⁻¹ * (δ * g * δ⁻¹)⁻¹ by group]
  exact (h1 _ (inv_mem hg.2) (i, j) _).symm

theorem lift_mat (Z : Subgroup (Γ p)) [hN : Z.Normal] (ho : IsOpen (Z : Set (Γ p)))
    (F : Γ p ⧸ Z → Matrix (Fin n) (Fin n) (BdR p)) :
    ∃ X : Matrix (Fin n) (Fin n) (Qp p ⊗[ℤ_[p]] BdR p), ∀ δ : Γ p,
      X.map (nz (fZ p) δ⁻¹) = F (δ : Γ p ⧸ Z) := by
  choose x hx using fun z : Fin n × Fin n => (nz_spec (fZ p)).2.2
    (fun δ => F ((δ⁻¹ : Γ p) : Γ p ⧸ Z) z.1 z.2) Z ho fun u hu δ => by
      have : (((δ * u)⁻¹ : Γ p) : Γ p ⧸ Z) = ((δ⁻¹ : Γ p) : Γ p ⧸ Z) := by
        refine QuotientGroup.eq.2 ?_
        simpa [mul_assoc] using hN.conj_mem _ hu δ
      simp only [this]
  refine ⟨of fun i j => x (i, j), fun δ => ?_⟩
  ext i j
  simpa using hx (i, j) δ⁻¹

theorem mat_ext {X Y : Matrix (Fin n) (Fin n) (Qp p ⊗[ℤ_[p]] BdR p)}
    (h : ∀ δ : Γ p, X.map (nz (fZ p) δ⁻¹) = Y.map (nz (fZ p) δ⁻¹)) : X = Y := by
  ext i j
  refine (nz_spec (fZ p)).1 _ _ fun δ => ?_
  simpa using congrFun (congrFun (h δ⁻¹) i) j

theorem inv_step {ρ : LRep p n} {δ : Γ p} {w : Fin n → ℤ} {M : GL (Fin n) (BdRPlus p)} {g : Γ p}
    (h : (ρ g).val.map (rr δ) * M.val.map (σDp g) *
      diagonal (fun l => fD p ((epsL g ^ w l : (Qp p)ˣ) : Qp p)) = M.val) :
    ((ρ g).val.map (rr δ)).map (dD p) *
      (M.val.map (dD p) * diagonal (fun l => (tU p ^ w l).val)).map (σD g) =
      M.val.map (dD p) * diagonal (fun l => (tU p ^ w l).val) := by
  conv_rhs => rw [← h]
  have e : (M.val.map (σDp g)).map (dD p) = (M.val.map (dD p)).map (σD g) := by
    ext; exact (sD_d _ _).symm
  simp only [Matrix.map_mul, diagonal_map (map_zero _), t_σ, e]
  rw [← diagonal_mul_diagonal]
  simp only [mul_assoc]

theorem deR_of_forall_exists_dBs {H : Subgroup (Γ p)} {ρ : LRep p n} (hρ : IsRepL H ρ) (h : ∀ δ, ∃ w, DBs ρ δ w) :
    DeR H ρ := by
  obtain ⟨U₀, o₀, f₀⟩ := fix_fld hρ
  have := U₀.quotient_finite_of_isOpen o₀
  have : U₀.FiniteIndex := U₀.finiteIndex_of_finite_quotient
  have ho : IsOpen (U₀.normalCore : Set (Γ p)) :=
    U₀.normalCore.isOpen_of_isClosed_of_finiteIndex (U₀.normalCore_isClosed (U₀.isClosed_of_isOpen o₀))
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = U₀.normalCore := ⟨_, rfl⟩
  rw [← hZ] at ho
  have hN : Z.Normal := hZ ▸ inferInstance
  have hle : Z ≤ U₀ := hZ ▸ U₀.normalCore_le
  have : Finite (Γ p ⧸ Z) := Z.quotient_finite_of_isOpen ho
  have := Fintype.ofFinite (Γ p ⧸ Z)
  choose w Ub Mb ob hb using fun q : Γ p ⧸ Z => h q.out
  let F : Γ p ⧸ Z → Matrix (Fin n) (Fin n) (BdR p) := fun q =>
    (Mb q).val.map (dD p) * diagonal (fun l => (tU p ^ w q l).val)
  let F' : Γ p ⧸ Z → Matrix (Fin n) (Fin n) (BdR p) := fun q =>
    diagonal (fun l => (tU p ^ (-w q l)).val) * (Mb q)⁻¹.val.map (dD p)
  have hF : ∀ q, F q * F' q = 1 := fun q => by
    have : diagonal (fun l => (tU p ^ w q l).val) * diagonal (fun l => (tU p ^ (-w q l)).val) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext l
      rw [← Units.val_mul, _root_.zpow_neg, mul_inv_cancel]; rfl
    simp only [F, F']
    rw [mul_assoc, ← mul_assoc (diagonal _), this, one_mul, PadicHodge.W.map_inv_mul]
  obtain ⟨X, hX⟩ := lift_mat Z ho F
  obtain ⟨X', hX'⟩ := lift_mat Z ho F'
  have hXX : X * X' = 1 := mat_ext fun δ => by
    rw [Matrix.map_mul, hX, hX', hF, Matrix.map_one _ (map_zero _) (map_one _)]
  let V : Subgroup (Γ p) := H ⊓ Z ⊓ ⨅ q, Ub q
  have oI : IsOpen ((⨅ q, Ub q : Subgroup (Γ p)) : Set (Γ p)) := by
    rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite ob
  have oV : IsOpen (V : Set (Γ p)) := (hρ.1.inter ho).inter oI
  refine ((local_admissibility_laws p).desc n H V ρ (fun g hg => hg.1.1) hρ).1 ⟨⟨oV, fun a ha b hb => hρ.2.1 a ha.1.1 b hb.1.1,
    hρ.2.2.mono fun g hg => hg.1.1⟩, ⟨X, X', hXX, mul_eq_one_comm.1 hXX⟩, fun g hg => ?_⟩
  refine mat_ext (X := act σD ρ g X) (Y := X) fun δ => ?_
  obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul Z δ
  have e1 : ((ρ g).val.map (algebraMap _ _)).map (nz (fZ p) δ⁻¹) =
      ((ρ g).val.map (rr (δ : Γ p ⧸ Z).out)).map (dD p) := by
    ext i j
    simp only [Matrix.map_apply, nz_alg]
    change dD p (fD p _) = dD p (fD p _)
    congr 2
    rw [hz, show (δ * z.1)⁻¹ = δ⁻¹ * (δ * z.1⁻¹ * δ⁻¹) by group]
    change _ = (δ⁻¹ * (δ * z.1⁻¹ * δ⁻¹)) _
    rw [AlgEquiv.mul_apply]
    exact congrArg _ (congrFun (congrFun (f₀ _ (hle (hN.conj_mem _ (inv_mem z.2) δ)) g hg.1.1) i) j).symm
  have e2 : (X.map (algClosureTensorMap (σD g))).map (nz (fZ p) δ⁻¹) = (F (δ : Γ p ⧸ Z)).map (σD g) := by
    have k := hX (δ * g)
    rw [QuotientGroup.mk_mul_of_mem δ hg.1.2, _root_.mul_inv_rev] at k
    rw [← k]
    ext i j
    simp only [Matrix.map_apply]
    exact nz_tmap_eq_nz_inv_mul _ (fZ_σ g) _ _
  rw [act, Matrix.map_mul, e1, e2, hX]
  exact inv_step (hb _ g (Subgroup.mem_iInf.1 hg.2 _))

end
end DeRhamEigenbasisOfInvariant
end PhiModuleTheory.T
end
section

open scoped Matrix
open PadicHodge PadicHodge.G PadicHodge.W Matrix PhiModuleTheory.T.HodgeTateReduction PhiModuleTheory.T.DeRhamEigenbasisOfInvariant PhiModuleTheory.T.TriangularSelection

namespace PhiModuleTheory.T
namespace DeRhamInvariantBasisBlock
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₁ n₂ n : ℕ}

theorem isField_bdR : IsField (BdR p) := by
  refine ⟨(dD_injective (p := p)).nontrivial.exists_pair_ne, mul_comm, fun {x} hx => ?_⟩
  obtain ⟨k, y, hy⟩ := D_rep x
  have y0 : y ≠ 0 := fun e => by
    rw [e, map_zero] at hy
    exact hx (((tU p).isUnit.pow k).mul_right_eq_zero.1 hy.symm)
  obtain ⟨m, u, rfl⟩ := D_fac y0
  have h1 : IsUnit ((tU p).val ^ k * x) := by
    rw [← hy, map_mul, map_pow]
    exact (isUnit_dD_xB.pow m).mul (u.isUnit.map (dD p))
  obtain ⟨z, hz⟩ := (isUnit_of_mul_isUnit_right h1).exists_right_inv
  exact ⟨z, hz⟩

theorem inv_basis {ρ : LRep p n} {δ w} (h : DBs ρ δ w) : ∃ (U : Subgroup (Γ p)) (W0 : GL (Fin n) (BdR p)),
    IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, ((ρ g).val.map (rr δ)).map (dD p) * W0.val.map (σD g) = W0.val := by
  obtain ⟨U, M, oU, h⟩ := h
  let Dg : GL (Fin n) (BdR p) := ⟨diagonal (fun l => (tU p ^ w l).val), diagonal (fun l => (tU p ^ (-w l)).val),
    by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext l
      rw [← Units.val_mul, _root_.zpow_neg, mul_inv_cancel]; rfl,
    by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext l
      rw [← Units.val_mul, _root_.zpow_neg, inv_mul_cancel]; rfl⟩
  exact ⟨U, GeneralLinearGroup.map (dD p) M * Dg, oU, fun g hg => inv_step (h g hg)⟩

theorem exists_deRhamBasis_snd_block {H : Subgroup (Γ p)} {ρ : LRep p (n₁ + n₂)} {ρ₁ : LRep p n₁} {ρ₂ : LRep p n₂} {δ}
    (ho : IsOpen (H : Set (Γ p))) (hB : Blk H ρ ρ₁ ρ₂) {U : Subgroup (Γ p)} (W0 : GL (Fin (n₁ + n₂)) (BdR p))
    (oU : IsOpen (U : Set (Γ p)))
    (hW : ∀ g ∈ U, ((ρ g).val.map (rr δ)).map (dD p) * W0.val.map (σD g) = W0.val) : ∃ a, DBs ρ₂ δ a := by
  have hC : (rt W0⁻¹.val)ᵀ * (lo (a := n₁) W0.val)ᵀ = 1 := by
    rw [← transpose_mul, lowerRows_mul_rightCols_eq_one W0.mul_inv, transpose_one]
  obtain ⟨f, hf⟩ := sel' isField_bdR hC
  have hf' : IsUnit ((lo (a := n₁) W0.val).submatrix id f) := by
    rw [isUnit_iff_isUnit_det] at hf ⊢
    rw [← det_transpose]; exact hf
  obtain ⟨u, hu⟩ := hf'
  refine exists_eigenbasis_of_invariant_basis (V := H ⊓ U) (ho.inter oU) u fun g hg => ?_
  obtain ⟨Y, hY⟩ := hB g hg.1
  have k := hW g hg.2
  rw [show (ρ g).val = tri (ρ₁ g).val Y (ρ₂ g).val from hY, tri_map, tri_map] at k
  have k2 := congrArg lo k
  rw [lo_tri] at k2
  rw [hu]
  exact congrArg (·.submatrix id f) k2

theorem exists_deRhamBasis_fst_block {H : Subgroup (Γ p)} {ρ : LRep p (n₁ + n₂)} {ρ₁ : LRep p n₁} {ρ₂ : LRep p n₂} {δ}
    (ho : IsOpen (H : Set (Γ p))) (hB : Blk H ρ ρ₁ ρ₂) {U : Subgroup (Γ p)} (W0 : GL (Fin (n₁ + n₂)) (BdR p))
    (oU : IsOpen (U : Set (Γ p)))
    (hW : ∀ g ∈ U, ((ρ g).val.map (rr δ)).map (dD p) * W0.val.map (σD g) = W0.val) : ∃ a, DBs ρ₁ δ a := by
  obtain ⟨f, hf⟩ := sel' isField_bdR (upperRows_mul_leftCols_eq_one (a := n₁) W0.mul_inv)
  obtain ⟨u, hu⟩ := hf
  refine exists_eigenbasis_of_invariant_basis (V := H ⊓ U) (ho.inter oU) u⁻¹ fun g hg => ?_
  obtain ⟨Y, hY⟩ := hB g hg.1
  have k := hW g hg.2
  rw [show (ρ g).val = tri (ρ₁ g).val Y (ρ₂ g).val from hY, tri_map, tri_map] at k
  set R₁ := ((ρ₁ g).val.map (rr δ)).map (dD p) with hR₁
  have k1 := inv_eq (σD g : BdR p →+* BdR p) (d := 1) (by rw [Matrix.mul_one]; exact k) W0.mul_inv
  have k2 : u.val.map (σD g) = u.val * R₁ := by
    rw [hu]
    have k3 := congrArg (fun X => (lf (a := n₁) X).submatrix f id) k1
    simp only [Matrix.one_mul, lf_mul_tri] at k3
    exact k3
  have k4 : u⁻¹.val.map (σD g) * (u.val * R₁) = 1 := by
    rw [← k2, ← Matrix.map_mul]; simp
  have k5 : R₁ * u⁻¹.val.map (σD g) * u.val = 1 := by
    rw [Matrix.mul_assoc]
    refine mul_eq_one_comm.1 ?_
    rw [Matrix.mul_assoc]; exact k4
  exact Units.mul_eq_one_iff_eq_inv.1 k5

theorem tate_step {V : Subgroup (Γ p)} (oV : IsOpen (V : Set (Γ p))) {x : ℂ_[p]} {i j : ℤ}
    (h : ∀ g ∈ V, σC g x * eC g ^ i = eC g ^ j * x) (hx : x ≠ 0) : i = j := by
  by_contra ne
  refine hx ((tate V oV x).2 (j - i) (sub_ne_zero.2 (Ne.symm ne)) fun g hg => ?_)
  rw [coe_epsL_zpow_eq_eC_zpow, zpow_sub₀ (cyclotomicCharacter_padicComplex_ne_zero g), div_mul_eq_mul_div, eq_div_iff (zpow_ne_zero _ (cyclotomicCharacter_padicComplex_ne_zero g))]
  exact h g hg

theorem hodgeTate_weights_eq_add {H : Subgroup (Γ p)} {ρ : LRep p (n₁ + n₂)} {ρ₁ : LRep p n₁} {ρ₂ : LRep p n₂} {δ w w₁ w₂}
    (ho : IsOpen (H : Set (Γ p))) (hB : Blk H ρ ρ₁ ρ₂) (h : W.HasWeightEigenbasis₂ ρ δ w) (h₁ : W.HasWeightEigenbasis₂ ρ₁ δ w₁)
    (h₂ : W.HasWeightEigenbasis₂ ρ₂ δ w₂) : Finset.univ.val.map w = Finset.univ.val.map w₁ + Finset.univ.val.map w₂ := by
  obtain ⟨U, A, oU, h⟩ := h
  obtain ⟨U₁, A₁, o₁, h₁⟩ := h₁
  obtain ⟨U₂, A₂, o₂, h₂⟩ := h₂
  let V := H ⊓ U ⊓ U₁ ⊓ U₂
  have oV : IsOpen (V : Set (Γ p)) := ((ho.inter oU).inter o₁).inter o₂
  have hp : ∀ g ∈ V, (A₂⁻¹.val * lo A.val).map (σC g) * diagonal (fun l => eC g ^ w l) =
        diagonal (fun l => eC g ^ w₂ l) * (A₂⁻¹.val * lo A.val) ∧
      (lf A⁻¹.val * A₁.val).map (σC g) * diagonal (fun l => eC g ^ w₁ l) =
        diagonal (fun l => eC g ^ w l) * (lf A⁻¹.val * A₁.val) := fun g hg => by
    obtain ⟨Y, hY⟩ := hB g hg.1.1.1
    have k := h g hg.1.1.2
    rw [show (ρ g).val = tri (ρ₁ g).val Y (ρ₂ g).val from hY, tri_map] at k
    exact pat (σC g) A.mul_inv A₂.mul_inv k (h₁ g hg.1.2) (h₂ g hg.2)
  refine multiset_weights_eq_add_of_support (D := A₂⁻¹.val * lo A.val) (E := lf A⁻¹.val * A₁.val) (T₁ := A₁⁻¹.val * up A.val)
    (D' := rt A⁻¹.val * A₂.val) ?_ ?_ ?_ (fun k l hz => ?_) (fun l k hz => ?_)
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (up A.val), upperRows_mul_leftCols_eq_one A.mul_inv, Matrix.one_mul]; simp
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (lo A.val), lowerRows_mul_rightCols_eq_one A.mul_inv, Matrix.one_mul]; simp
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (lo A.val), lowerRows_mul_leftCols_eq_zero A.mul_inv]; simp
  · refine tate_step oV (fun g hg => ?_) hz
    have := congrFun (congrFun (hp g hg).1 k) l
    rw [mul_diagonal, diagonal_mul] at this
    exact this
  · refine (tate_step oV (fun g hg => ?_) hz).symm
    have := congrFun (congrFun (hp g hg).2 l) k
    rw [mul_diagonal, diagonal_mul] at this
    exact this

theorem blk_of {H : Subgroup (Γ p)} {ρ : LRep p (n₁ + n₂)} {ρ₁ : LRep p n₁} {ρ₂ : LRep p n₂} {δ w}
    (ho : IsOpen (H : Set (Γ p))) (hB : Blk H ρ ρ₁ ρ₂) (h : DBs ρ δ w) : ∃ w₁ w₂, DBs ρ₁ δ w₁ ∧ DBs ρ₂ δ w₂ ∧
      Finset.univ.val.map w = Finset.univ.val.map w₁ + Finset.univ.val.map w₂ := by
  obtain ⟨U, W0, oU, hW⟩ := inv_basis h
  obtain ⟨w₁, h₁⟩ := exists_deRhamBasis_fst_block ho hB W0 oU hW
  obtain ⟨w₂, h₂⟩ := exists_deRhamBasis_snd_block ho hB W0 oU hW
  exact ⟨w₁, w₂, h₁, h₂, hodgeTate_weights_eq_add ho hB (hodgeTateBasis_of_deRhamBasis h) (hodgeTateBasis_of_deRhamBasis h₁) (hodgeTateBasis_of_deRhamBasis h₂)⟩

end
end DeRhamInvariantBasisBlock
end PhiModuleTheory.T
end
section

open PadicHodge

namespace PhiModuleTheory.T
noncomputable section

theorem deRhamBasis_laws (p : ℕ) [Fact p.Prime] : DeRhamBasisLaws p where
  dR n H ρ := ⟨fun h => ⟨h.1, DeRhamEigenbasisOfInvariant.exists_dBs_of_deR h⟩, fun h => DeRhamEigenbasisOfInvariant.deR_of_forall_exists_dBs h.1 h.2⟩
  hb _ _ _ _ h := HodgeTateReduction.hodgeTateBasis_of_deRhamBasis h
  res n U ρ ρ' X s δ w ho e _ h := HodgeTateReduction.res_of ho e h
  dep n H ρ δ w hρ s hs := by
    have c : ∀ s ∈ H, ∀ g ∈ H, ρ g = ρ s * ρ (s⁻¹ * g * s) * (ρ s)⁻¹ := fun s hs g hg => by
      rw [← hρ.2.1 s hs _ (mul_mem (mul_mem (inv_mem hs) hg) hs), eq_mul_inv_iff_mul_eq,
        ← hρ.2.1 g hg s hs]
      congr 1; group
    exact ⟨fun h => HodgeTateReduction.res_of (X := ρ s) (s := s) hρ.1 (c s hs) h,
      fun h => HodgeTateReduction.res_of (X := ρ s⁻¹) (s := s⁻¹) hρ.1 (c _ (inv_mem hs)) (by simpa using h)⟩
  twist n U ρ τ c δ w ho e h := HodgeTateReduction.twist_of ho e h
  dual n U ρ τ δ w ho e h := HodgeTateReduction.dual_of ho e h
  blk n₁ n₂ H ρ ρ₁ ρ₂ δ w hρ hB h := DeRhamInvariantBasisBlock.blk_of hρ.1 hB h
  sum n₁ n₂ U ρ ρ₁ ρ₂ δ w₁ w₂ ho e h₁ h₂ := HodgeTateReduction.sum_of ho e h₁ h₂

end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix Filter

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace SenOperatorIntertwining
open SmallSequenceLimit FixedMatricesTower

abbrev padicAlgClosureEmbedding : Qp p →+* ℂ_[p] := algebraMap (Qp p) ℂ_[p]

theorem padicAlgClosureEmbedding_eq_coe (x : Qp p) : padicAlgClosureEmbedding x = (x : ℂ_[p]) := rfl

theorem norm_padicAlgClosureEmbedding (x : Qp p) : ‖padicAlgClosureEmbedding x‖ = ‖x‖ := PadicComplex.norm_extends p x

theorem padicAlgClosureEmbedding_injective : Function.Injective (padicAlgClosureEmbedding (p := p)) := (padicAlgClosureEmbedding (p := p)).injective

theorem norm_cyclotomicComplex_sub_one (g : Γ p) : ‖chC g - 1‖ = ‖chi g - 1‖ := by
  have e : chC g - 1 = padicAlgClosureEmbedding (algebraMap ℚ_[p] (Qp p) ((chi g - 1 : ℤ_[p]) : ℚ_[p])) := by
    simp [chC, G.eC, cyclotomicCharacter_val_eq_algebraMap]
    rfl
  rw [e, norm_padicAlgClosureEmbedding, PadicAlgCl.norm_extends, PadicInt.padic_norm_e_of_padicInt]

structure IsSenMatrixPair {n : ℕ} (U : Subgroup (Γ p)) (V : Γ p → Matrix (Fin n) (Fin n) ℂ_[p])
    (Θ : Matrix (Fin n) (Fin n) ℂ_[p]) : Prop where
  op : IsOpen (U : Set (Γ p))
  fx : ∀ g ∈ U, ∀ h ∈ U, (V g).map (σC h) = V g
  ap : ∀ ε : ℝ, 0 < ε → ∃ U' : Subgroup (Γ p), IsOpen (U' : Set (Γ p)) ∧ ∀ g ∈ U',
    EntriesNormLe₃ (ε * ‖chC g - 1‖) (V g - 1 - (chC g - 1) • Θ)

section
variable {a b : Type}

theorem entriesNormLe_smul₄ {r : ℝ} {X : Matrix a b ℂ_[p]} (c : ℂ_[p]) (h : EntriesNormLe₃ r X) : EntriesNormLe₃ (‖c‖ * r) (c • X) :=
  fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (h i j) (norm_nonneg _)

theorem exists_entriesNormLe₂ [Fintype a] [Fintype b] (X : Matrix a b ℂ_[p]) : ∃ K : ℝ, 0 ≤ K ∧ EntriesNormLe₃ K X := by
  refine ⟨∑ i, ∑ j, ‖X i j‖, by positivity, fun i j => ?_⟩
  refine (Finset.single_le_sum (f := fun j => ‖X i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans ?_
  exact Finset.single_le_sum (f := fun i => ∑ j, ‖X i j‖) (fun _ _ => by positivity) (Finset.mem_univ i)
end

theorem small_chi {s L : ℝ} (hs : 0 < s) (hL : 0 ≤ L) :
    ∃ m : ℕ, ∀ g ∈ CyclotomicLevelSubgroup₂ p m, L * ‖chC g - 1‖ ≤ s := by
  have hp : (1 : ℝ) < p := CyclotomicGenerator.one_lt_p
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < s / (L + 1) by positivity) (inv_lt_one_of_one_lt₀ hp)
  refine ⟨m, fun g hg => ?_⟩
  rw [norm_cyclotomicComplex_sub_one]
  have h1 : ‖chi g - 1‖ ≤ s / (L + 1) := by
    refine le_trans hg ?_
    rw [_root_.zpow_neg, zpow_natCast, ← inv_pow]
    exact hm.le
  have h2 : (L + 1) * ‖chi g - 1‖ ≤ s := by
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  nlinarith [norm_nonneg (chi g - 1)]

variable {n : ℕ} {U : Subgroup (Γ p)} {V : Γ p → Matrix (Fin n) (Fin n) ℂ_[p]}
  {Θ : Matrix (Fin n) (Fin n) ℂ_[p]}

theorem IsSenMatrixPair.near (h : IsSenMatrixPair U V Θ) {s : ℝ} (hs : 0 < s) : ∃ U' : Subgroup (Γ p),
    IsOpen (U' : Set (Γ p)) ∧ U' ≤ U ∧ (∀ g ∈ U', EntriesNormLe₃ s (V g - 1)) ∧ ∀ g ∈ U', chi g = 1 → V g = 1 := by
  obtain ⟨U₁, o₁, h₁⟩ := h.ap 1 one_pos
  obtain ⟨K, hK, hΘ⟩ := exists_entriesNormLe₂ Θ
  obtain ⟨m, hm⟩ := small_chi (p := p) hs (show 0 ≤ max 1 K by positivity)
  have key : ∀ g ∈ U₁, EntriesNormLe₃ (max 1 K * ‖chC g - 1‖) (V g - 1) := fun g hg => by
    have e : V g - 1 = (V g - 1 - (chC g - 1) • Θ) + (chC g - 1) • Θ := by abel
    rw [e]
    refine entriesNormLe_add₂ (entriesNormLe_mono₂ (h₁ g hg) ?_) (entriesNormLe_mono₂ (entriesNormLe_smul₄ _ hΘ) ?_)
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  refine ⟨U ⊓ U₁ ⊓ CyclotomicLevelSubgroup₂ p m, (h.op.inter o₁).inter (CyclotomicGenerator.isOpen_cyclotomicLevelSubgroup₂ m), fun g hg => hg.1.1,
    fun g hg => entriesNormLe_mono₂ (key g hg.1.2) (hm g hg.2), fun g hg e => ?_⟩
  have z : chC g - 1 = 0 := by
    have := norm_cyclotomicComplex_sub_one g
    rw [e, sub_self, norm_zero] at this
    exact norm_eq_zero.1 this
  have := key g hg.1.2
  rw [z, norm_zero, mul_zero] at this
  exact sub_eq_zero.1 (eq_zero_of_forall_small fun ε hε => entriesNormLe_mono₂ this hε.le)

theorem chi_ne (hC : NormalisedTracesExist p) {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) :
    ∃ g ∈ H, chC g - 1 ≠ 0 := by
  obtain ⟨C, -, h⟩ := hC
  obtain ⟨m₀, h⟩ := h H hH
  obtain ⟨γ, R, hT⟩ := h m₀ le_rfl
  refine ⟨γ, Hmm_le H m₀ hT.mem, fun e => ?_⟩
  have := norm_cyclotomicComplex_sub_one γ
  rw [e, norm_zero, hT.gen] at this
  have hp : (0 : ℝ) < p := CyclotomicGenerator.one_lt_p.trans' one_pos
  exact (zpow_pos hp _).ne this

theorem senOperator_mul_eq_mul_of_intertwiner (hC : NormalisedTracesExist p) (hW : TwistPerturbation p) {a b : ℕ} {U U' : Subgroup (Γ p)}
    {V : Γ p → Matrix (Fin a) (Fin a) ℂ_[p]} {V' : Γ p → Matrix (Fin b) (Fin b) ℂ_[p]}
    {Θ : Matrix (Fin a) (Fin a) ℂ_[p]} {Θ' : Matrix (Fin b) (Fin b) ℂ_[p]}
    (h : IsSenMatrixPair U V Θ) (h' : IsSenMatrixPair U' V' Θ') {Z : Subgroup (Γ p)} (hZ : IsOpen (Z : Set (Γ p)))
    (B : Matrix (Fin a) (Fin b) ℂ_[p]) (hB : ∀ g ∈ Z, V g * B.map (σC g) = B * V' g) :
    Θ * B = B * Θ' := by
  obtain ⟨C, hC1, hTS⟩ := id hC
  set c : ℝ := 1 / (2 * C) with hc
  have hc0 : 0 < c := by positivity
  have hcC : c * C < 1 := by
    rw [hc]; field_simp; norm_num
  have hc1 : c < 1 := by nlinarith
  obtain ⟨W₁, o₁, l₁, n₁, e₁⟩ := h.near hc0
  obtain ⟨W₂, o₂, l₂, n₂, e₂⟩ := h'.near hc0
  set H : Subgroup (Γ p) := W₁ ⊓ W₂ ⊓ Z with hHd
  have hH : IsOpen (H : Set (Γ p)) := (o₁.inter o₂).inter hZ
  obtain ⟨m, hm⟩ := hTS H hH
  obtain ⟨γ, R, hT⟩ := hm m le_rfl
  have hγ : γ ∈ H := Hmm_le H m hT.mem
  have hsub : ∀ {g}, g ∈ Hmm H m → g ∈ W₁ ∧ g ∈ W₂ ∧ g ∈ Z := fun hg =>
    have := Hmm_le H m hg
    ⟨this.1.1, this.1.2, this.2⟩
  obtain ⟨G, gv, gi⟩ := gl_near (Λ := ℂ_[p]) (n := b) (by simp) hc0.le hc1 (n₂ γ hγ.1.2)
  have gv' : G.val = V' γ := by rw [gv]; abel
  have fix1 : ∀ i j, Fxd σC (Hmm H m) (V γ i j) := fun i j g hg =>
    congrFun (congrFun (h.fx γ (l₁ hγ.1.1) g (l₁ (hsub hg).1)) i) j
  have fix2 : ∀ i j, Fxd σC (Hmm H m) (V' γ i j) := fun i j g hg =>
    congrFun (congrFun (h'.fx γ (l₂ hγ.1.2) g (l₂ (hsub hg).2.1)) i) j
  have fix3 : ∀ i j, Fxd σC (Hmm H m) (G⁻¹.val i j) := by
    have : Mfx σC (Hmm H m) G.val := by
      rw [gv']; exact fix2
    exact matrixFixed_inv this
  have hBf : ∀ i j, Fxd σC (Hmm H m) (B i j) := by
    refine (hW ℂ_[p] σC H m γ C c R a b (V γ) G⁻¹.val (isSemilinearAction_padicComplex p) hT hC1 hc0.le hcC fix1 fix3 (n₁ γ hγ.1.1) gi).1 B
      (fun i j g hg => ?_) fun i j => ?_
    · have hg' := mem_cyclotomicKernelSubgroup_iff.1 hg
      have hh := hsub (Hinf_le_Hmm_level H m hg)
      have := hB g hh.2.2
      rw [e₁ g hh.1 hg'.2, e₂ g hh.2.1 hg'.2, Matrix.one_mul, Matrix.mul_one] at this
      exact congrFun (congrFun this i) j
    · have e : V γ * B.map (σC γ) * G⁻¹.val - B = 0 := by
        rw [hB γ hγ.2, ← gv', Matrix.mul_assoc]
        simp
      rw [e]
      exact fun g _ => map_zero _
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_small fun ε hε => ?_
  obtain ⟨K, hK, hBK⟩ := exists_entriesNormLe₂ B
  have hε' : 0 < ε / (K + 1) := by positivity
  obtain ⟨U₁, u₁, a₁⟩ := h.ap _ hε'
  obtain ⟨U₂, u₂, a₂⟩ := h'.ap _ hε'
  obtain ⟨g, hg, hne⟩ := chi_ne hC (H := Hmm H m ⊓ U₁ ⊓ U₂) (((CyclotomicGenerator.Hmm_open hH m).inter u₁).inter u₂)
  have hg0 : g ∈ Hmm H m := hg.1.1
  have hVB : V g * B = B * V' g := by
    have := hB g (hsub hg0).2.2
    rwa [show B.map (σC g) = B from by
      ext i j; exact hBf i j g hg0] at this
  set e := chC g - 1 with he
  have hid : e • (Θ * B - B * Θ') = B * (V' g - 1 - e • Θ') - (V g - 1 - e • Θ) * B := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub, hVB, Matrix.mul_one, Matrix.one_mul]
    abel
  have hb : EntriesNormLe₃ (K * (ε / (K + 1) * ‖e‖)) (e • (Θ * B - B * Θ')) := by
    rw [hid]
    refine entriesNormLe_sub₂ (entriesNormLe_mul₂ hK (by positivity) hBK (a₂ g hg.2)) ?_
    rw [mul_comm K]
    exact entriesNormLe_mul₂ (by positivity) hK (a₁ g hg.1.2) hBK
  intro i j
  have hb' := hb i j
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul] at hb'
  have hpos : 0 < ‖e‖ := norm_pos_iff.2 hne
  have h3 : ‖(Θ * B - B * Θ') i j‖ ≤ K * (ε / (K + 1)) := by
    refine le_of_mul_le_mul_left ?_ hpos
    calc _ ≤ _ := hb'
      _ = _ := by ring
  refine h3.trans ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

end SenOperatorIntertwining
end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology Polynomial
open PadicHodge Matrix Filter

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace SenDataBlock
open SmallSequenceLimit SenOperatorIntertwining

def SenDat {n : ℕ} (R : Γ p → Matrix (Fin n) (Fin n) ℂ_[p]) (M : GL (Fin n) ℂ_[p])
    (Θ : Matrix (Fin n) (Fin n) ℂ_[p]) : Prop :=
  ∃ (U : Subgroup (Γ p)) (V : Γ p → Matrix (Fin n) (Fin n) ℂ_[p]), IsSenMatrixPair U V Θ ∧
    ∀ g ∈ U, R g * M.val.map (σC g) = M.val * V g

variable {n : ℕ}

theorem map_embedding_sub_one_sub_cyclotomic_smul (V Θ : Matrix (Fin n) (Fin n) (Qp p)) (g : Γ p) :
    (V - 1 - ((epsL g : Qp p) - 1) • Θ).map padicAlgClosureEmbedding = V.map padicAlgClosureEmbedding - 1 - (chC g - 1) • Θ.map padicAlgClosureEmbedding := by
  ext i j
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_mul]
  congr 1
  · congr 1
    by_cases e : i = j
    · subst e; simp
    · simp [Matrix.one_apply_ne e]

theorem norm_eps (g : Γ p) : ‖(epsL g : Qp p) - 1‖ = ‖chC g - 1‖ := by
  rw [← norm_padicAlgClosureEmbedding, map_sub, map_one]
  rfl

theorem isSenMatrixPair_map_embedding_iff {U : Subgroup (Γ p)} {V : Γ p → Matrix (Fin n) (Fin n) (Qp p)}
    {Θ : Matrix (Fin n) (Fin n) (Qp p)} (ho : IsOpen (U : Set (Γ p))) :
    IsSenMatrixPair U (fun g => (V g).map padicAlgClosureEmbedding) (Θ.map padicAlgClosureEmbedding) ↔ (∀ g ∈ U, ∀ h ∈ U, (V g).map h = V g) ∧
    ∀ ε : ℝ, 0 < ε → ∃ U' : Subgroup (Γ p), IsOpen (U' : Set (Γ p)) ∧ ∀ g ∈ U', ∀ i j,
      ‖(V g - 1 - ((epsL g : Qp p) - 1) • Θ) i j‖ ≤ ε * ‖(epsL g : Qp p) - 1‖ := by
  have key : ∀ (g : Γ p) (r : ℝ), EntriesNormLe₃ r ((V g).map padicAlgClosureEmbedding - 1 - (chC g - 1) • Θ.map padicAlgClosureEmbedding) ↔
      ∀ i j, ‖(V g - 1 - ((epsL g : Qp p) - 1) • Θ) i j‖ ≤ r := fun g r => by
    rw [← map_embedding_sub_one_sub_cyclotomic_smul]
    exact forall_congr' fun i => forall_congr' fun j => by rw [Matrix.map_apply, norm_padicAlgClosureEmbedding]
  have key2 : ∀ g h, ((V g).map padicAlgClosureEmbedding).map (σC h) = (V g).map padicAlgClosureEmbedding ↔ (V g).map h = V g := fun g h => by
    have e : ((V g).map padicAlgClosureEmbedding).map (σC h) = ((V g).map h).map padicAlgClosureEmbedding := by
      ext i j; exact σC_coe h _
    rw [e]
    exact (Matrix.map_injective padicAlgClosureEmbedding_injective).eq_iff
  constructor
  · intro s
    refine ⟨fun g hg k hk => (key2 g k).1 (s.fx g hg k hk), fun ε hε => ?_⟩
    obtain ⟨U', o, a⟩ := s.ap ε hε
    exact ⟨U', o, fun g hg => by rw [norm_eps]; exact (key g _).1 (a g hg)⟩
  · rintro ⟨s, t⟩
    refine ⟨ho, fun g hg k hk => (key2 g k).2 (s g hg k hk), fun ε hε => ?_⟩
    obtain ⟨U', o, a⟩ := t ε hε
    exact ⟨U', o, fun g hg => (key g _).2 (by rw [← norm_eps]; exact a g hg)⟩

theorem senOp_iff {ρ : LRep p n} {δ : Γ p} {Θ : Matrix (Fin n) (Fin n) (Qp p)} :
    SenOp ρ δ Θ ↔ ∃ (U : Subgroup (Γ p)) (M : GL (Fin n) ℂ_[p]) (V : Γ p → Matrix (Fin n) (Fin n) (Qp p)),
      IsSenMatrixPair U (fun g => (V g).map padicAlgClosureEmbedding) (Θ.map padicAlgClosureEmbedding) ∧
      ∀ g ∈ U, (ρ g).val.map (W.cI δ) * M.val.map (σC g) = M.val * (V g).map padicAlgClosureEmbedding := by
  constructor
  · rintro ⟨U, M, V, ho, e, f, a⟩
    exact ⟨U, M, V, (isSenMatrixPair_map_embedding_iff ho).2 ⟨f, a⟩, e⟩
  · rintro ⟨U, M, V, s, e⟩
    have := (isSenMatrixPair_map_embedding_iff s.op).1 s
    exact ⟨U, M, V, s.op, e, this.1, this.2⟩

theorem exists_senDatum_of_senOperator {ρ : LRep p n} {δ : Γ p} {Θ : Matrix (Fin n) (Fin n) (Qp p)} (h : SenOp ρ δ Θ) :
    ∃ M, SenDat (fun g => (ρ g).val.map (W.cI δ)) M (Θ.map padicAlgClosureEmbedding) := by
  obtain ⟨U, M, V, s, e⟩ := senOp_iff.1 h
  exact ⟨M, U, _, s, e⟩

theorem intertwiner_commutes_sen_operators (hC : NormalisedTracesExist p) (hW : TwistPerturbation p) {a b : ℕ} {R : Γ p → Matrix (Fin a) (Fin a) ℂ_[p]}
    {R' : Γ p → Matrix (Fin b) (Fin b) ℂ_[p]} {M : GL (Fin a) ℂ_[p]} {M' : GL (Fin b) ℂ_[p]}
    {Θ : Matrix (Fin a) (Fin a) ℂ_[p]} {Θ' : Matrix (Fin b) (Fin b) ℂ_[p]}
    (h : SenDat R M Θ) (h' : SenDat R' M' Θ') (X : Matrix (Fin a) (Fin b) ℂ_[p]) {Z : Subgroup (Γ p)}
    (hZ : IsOpen (Z : Set (Γ p))) (hX : ∀ g, X.map (σC g) = X) (e : ∀ g ∈ Z, R g * X = X * R' g) :
    M.val * Θ * M⁻¹.val * X = X * (M'.val * Θ' * M'⁻¹.val) := by
  obtain ⟨U, V, s, d⟩ := h
  obtain ⟨U', V', s', d'⟩ := h'
  have m1 : M.val * M⁻¹.val = 1 := by simp
  have m2 : M⁻¹.val * M.val = 1 := by simp
  have m3 : M'⁻¹.val * M'.val = 1 := by simp
  have m4 : M'.val * M'⁻¹.val = 1 := by simp
  have key := senOperator_mul_eq_mul_of_intertwiner hC hW s s' (Z := Z ⊓ U ⊓ U') ((hZ.inter s.op).inter s'.op) (M⁻¹.val * X * M'.val)
    fun g hg => by
    have hS : M.val.map (σC g) * M⁻¹.val.map (σC g) = 1 := by
      rw [← Matrix.map_mul, m1]; exact Matrix.map_one _ (map_zero _) (map_one _)
    rw [Matrix.map_mul, Matrix.map_mul, hX]
    calc V g * (M⁻¹.val.map (σC g) * X * M'.val.map (σC g))
        = M⁻¹.val * (M.val * V g) * (M⁻¹.val.map (σC g) * X * M'.val.map (σC g)) := by
          rw [← Matrix.mul_assoc M⁻¹.val, m2, Matrix.one_mul]
      _ = M⁻¹.val * (R g * M.val.map (σC g)) * (M⁻¹.val.map (σC g) * X * M'.val.map (σC g)) := by
          rw [d g hg.1.2]
      _ = M⁻¹.val * R g * ((M.val.map (σC g) * M⁻¹.val.map (σC g)) * X * M'.val.map (σC g)) := by
          simp only [Matrix.mul_assoc]
      _ = M⁻¹.val * (R g * X) * M'.val.map (σC g) := by
          rw [hS, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = M⁻¹.val * X * (R' g * M'.val.map (σC g)) := by
          rw [e g hg.1.1]; simp only [Matrix.mul_assoc]
      _ = M⁻¹.val * X * M'.val * V' g := by
          rw [d' g hg.2]; simp only [Matrix.mul_assoc]
  calc M.val * Θ * M⁻¹.val * X = M.val * (Θ * (M⁻¹.val * X * M'.val)) * M'⁻¹.val := by
        simp only [Matrix.mul_assoc, m4, Matrix.mul_one]
    _ = M.val * M⁻¹.val * X * M'.val * Θ' * M'⁻¹.val := by
        rw [key]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [m1, Matrix.one_mul]; simp only [Matrix.mul_assoc]

theorem charpoly_neg_conj (M : GL (Fin n) ℂ_[p]) (Θ : Matrix (Fin n) (Fin n) ℂ_[p]) :
    (-(M.val * Θ * M⁻¹.val)).charpoly = (-Θ).charpoly := by
  rw [← Matrix.charpoly_units_conj M (-Θ)]
  congr 1
  simp

theorem charpoly_neg_eq_of_senDat (hC : NormalisedTracesExist p) (hW : TwistPerturbation p) {R : Γ p → Matrix (Fin n) (Fin n) ℂ_[p]}
    {M M' : GL (Fin n) ℂ_[p]} {Θ Θ' : Matrix (Fin n) (Fin n) ℂ_[p]} (h : SenDat R M Θ) (h' : SenDat R M' Θ') :
    (-Θ).charpoly = (-Θ').charpoly := by
  have := intertwiner_commutes_sen_operators hC hW h h' (1 : Matrix _ _ _) (Z := ⊤) isOpen_univ
    (fun g => Matrix.map_one _ (map_zero _) (map_one _)) fun g _ => by
    rw [Matrix.mul_one, Matrix.one_mul]
  rw [Matrix.mul_one, Matrix.one_mul] at this
  rw [← charpoly_neg_conj M Θ, ← charpoly_neg_conj M' Θ', this]

theorem charpoly_neg_map_embedding (Θ : Matrix (Fin n) (Fin n) (Qp p)) :
    (-(Θ.map padicAlgClosureEmbedding)).charpoly = (-Θ).charpoly.map padicAlgClosureEmbedding := by
  rw [← Matrix.charpoly_map]
  congr 1
  ext i j; simp

theorem senPolynomial_unique (hC : NormalisedTracesExist p) (hW : TwistPerturbation p) (ρ : LRep p n) (δ : Γ p) (P P' : (Qp p)[X])
    (h : IsSen ρ δ P) (h' : IsSen ρ δ P') : P = P' := by
  obtain ⟨Θ, s, rfl⟩ := h
  obtain ⟨Θ', s', rfl⟩ := h'
  obtain ⟨M, d⟩ := exists_senDatum_of_senOperator s
  obtain ⟨M', d'⟩ := exists_senDatum_of_senOperator s'
  have := charpoly_neg_eq_of_senDat hC hW d d'
  rw [charpoly_neg_map_embedding, charpoly_neg_map_embedding] at this
  rw [Polynomial.map_injective _ padicAlgClosureEmbedding_injective this]

section blk
variable {n₁ n₂ : ℕ}

def fstBlockIndex (n₁ n₂ : ℕ) : Fin n₁ → Fin (n₁ + n₂) := fun i => finSumFinEquiv (Sum.inl i)
def sndBlockIndex (n₁ n₂ : ℕ) : Fin n₂ → Fin (n₁ + n₂) := fun i => finSumFinEquiv (Sum.inr i)
def fstBlockInclusionMatrix (n₁ n₂ : ℕ) : Matrix (Fin (n₁ + n₂)) (Fin n₁) ℂ_[p] := (1 : Matrix _ _ ℂ_[p]).submatrix id (fstBlockIndex n₁ n₂)
def projP (n₁ n₂ : ℕ) : Matrix (Fin n₂) (Fin (n₁ + n₂)) ℂ_[p] := (1 : Matrix _ _ ℂ_[p]).submatrix (sndBlockIndex n₁ n₂) id

theorem fstBlockIndex_injective : Function.Injective (fstBlockIndex n₁ n₂) := fun _ _ h => Sum.inl_injective (finSumFinEquiv.injective h)
theorem sndBlockIndex_injective : Function.Injective (sndBlockIndex n₁ n₂) := fun _ _ h => Sum.inr_injective (finSumFinEquiv.injective h)
theorem fst_ne_snd (i : Fin n₁) (j : Fin n₂) : fstBlockIndex n₁ n₂ i ≠ sndBlockIndex n₁ n₂ j := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
theorem f_cases (r : Fin (n₁ + n₂)) : (∃ i, r = fstBlockIndex n₁ n₂ i) ∨ ∃ j, r = sndBlockIndex n₁ n₂ j := by
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective r
  rcases s with i | i
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr ⟨i, rfl⟩

theorem mul_J {a : Type} (T : Matrix a (Fin (n₁ + n₂)) ℂ_[p]) (r j) :
    (T * fstBlockInclusionMatrix (p := p) n₁ n₂) r j = T r (fstBlockIndex n₁ n₂ j) := by
  simp [fstBlockInclusionMatrix, Matrix.mul_apply, Matrix.one_apply]
theorem P_mul {b : Type} (T : Matrix (Fin (n₁ + n₂)) b ℂ_[p]) (i c) :
    (projP (p := p) n₁ n₂ * T) i c = T (sndBlockIndex n₁ n₂ i) c := by
  simp [projP, Matrix.mul_apply, Matrix.one_apply]
theorem J_mul₁ (T : Matrix (Fin n₁) (Fin n₁) ℂ_[p]) (i j) :
    (fstBlockInclusionMatrix (p := p) n₁ n₂ * T) (fstBlockIndex n₁ n₂ i) j = T i j := by
  simp [fstBlockInclusionMatrix, Matrix.mul_apply, Matrix.one_apply, fstBlockIndex_injective.eq_iff]
theorem J_mul₂ (T : Matrix (Fin n₁) (Fin n₁) ℂ_[p]) (i j) :
    (fstBlockInclusionMatrix (p := p) n₁ n₂ * T) (sndBlockIndex n₁ n₂ i) j = 0 := by
  simp [fstBlockInclusionMatrix, Matrix.mul_apply, (fst_ne_snd _ _).symm]
theorem mul_P₂ (T : Matrix (Fin n₂) (Fin n₂) ℂ_[p]) (i j) :
    (T * projP (p := p) n₁ n₂) i (sndBlockIndex n₁ n₂ j) = T i j := by
  simp [projP, Matrix.mul_apply, Matrix.one_apply, sndBlockIndex_injective.eq_iff]
theorem mul_P₁ (T : Matrix (Fin n₂) (Fin n₂) ℂ_[p]) (i j) :
    (T * projP (p := p) n₁ n₂) i (fstBlockIndex n₁ n₂ j) = 0 := by
  simp [projP, Matrix.mul_apply, (fst_ne_snd _ _).symm]

theorem J_map (g : Γ p) : (fstBlockInclusionMatrix (p := p) n₁ n₂).map (σC g) = fstBlockInclusionMatrix n₁ n₂ := by
  ext i j
  simp only [fstBlockInclusionMatrix, Matrix.map_apply, Matrix.submatrix_apply, Matrix.one_apply]
  split_ifs <;> simp
theorem P_map (g : Γ p) : (projP (p := p) n₁ n₂).map (σC g) = projP n₁ n₂ := by
  ext i j
  simp only [projP, Matrix.map_apply, Matrix.submatrix_apply, Matrix.one_apply]
  split_ifs <;> simp

structure TriBlk {A : Type} [Zero A] (T : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) A)
    (T₁ : Matrix (Fin n₁) (Fin n₁) A) (T₂ : Matrix (Fin n₂) (Fin n₂) A) : Prop where
  a : ∀ i j, T (fstBlockIndex n₁ n₂ i) (fstBlockIndex n₁ n₂ j) = T₁ i j
  b : ∀ i j, T (sndBlockIndex n₁ n₂ i) (fstBlockIndex n₁ n₂ j) = 0
  c : ∀ i j, T (sndBlockIndex n₁ n₂ i) (sndBlockIndex n₁ n₂ j) = T₂ i j

theorem tri_of {A : Type} [Zero A] {T₁ : Matrix (Fin n₁) (Fin n₁) A} {T₂ : Matrix (Fin n₂) (Fin n₂) A}
    (Y) : TriBlk (reindex finSumFinEquiv finSumFinEquiv (fromBlocks T₁ Y 0 T₂)) T₁ T₂ where
  a i j := by simp [fstBlockIndex]
  b i j := by simp [fstBlockIndex, sndBlockIndex]
  c i j := by simp [sndBlockIndex]

theorem TriBlk.map {A B : Type} [Zero A] [Zero B] {T : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) A}
    {T₁ : Matrix (Fin n₁) (Fin n₁) A} {T₂ : Matrix (Fin n₂) (Fin n₂) A} (h : TriBlk T T₁ T₂) (f : A → B)
    (f0 : f 0 = 0) : TriBlk (T.map f) (T₁.map f) (T₂.map f) where
  a i j := by simp [h.a]
  b i j := by simp [h.b, f0]
  c i j := by simp [h.c]

theorem TriBlk.eq₁ {T : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ_[p]} {T₁ : Matrix (Fin n₁) (Fin n₁) ℂ_[p]}
    {T₂ : Matrix (Fin n₂) (Fin n₂) ℂ_[p]} (h : TriBlk T T₁ T₂) :
    T * fstBlockInclusionMatrix (p := p) n₁ n₂ = fstBlockInclusionMatrix (p := p) n₁ n₂ * T₁ := by
  ext r j
  rw [mul_J]
  rcases f_cases r with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [J_mul₁, h.a]
  · rw [J_mul₂, h.b]

theorem TriBlk.eq₂ {T : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ_[p]} {T₁ : Matrix (Fin n₁) (Fin n₁) ℂ_[p]}
    {T₂ : Matrix (Fin n₂) (Fin n₂) ℂ_[p]} (h : TriBlk T T₁ T₂) :
    T₂ * projP (p := p) n₁ n₂ = projP (p := p) n₁ n₂ * T := by
  ext i c
  rw [P_mul]
  rcases f_cases c with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [mul_P₁, h.b]
  · rw [mul_P₂, h.c]

theorem tri_mk {T : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ_[p]} {T₁ : Matrix (Fin n₁) (Fin n₁) ℂ_[p]}
    {T₂ : Matrix (Fin n₂) (Fin n₂) ℂ_[p]}
    (h₁ : T * fstBlockInclusionMatrix (p := p) n₁ n₂ = fstBlockInclusionMatrix (p := p) n₁ n₂ * T₁) (h₂ : T₂ * projP (p := p) n₁ n₂ = projP (p := p) n₁ n₂ * T) : TriBlk T T₁ T₂ where
  a i j := by
    have := congrFun (congrFun h₁ (fstBlockIndex n₁ n₂ i)) j
    rwa [mul_J, J_mul₁] at this
  b i j := by
    have := congrFun (congrFun h₁ (sndBlockIndex n₁ n₂ i)) j
    rwa [mul_J, J_mul₂] at this
  c i j := by
    have := congrFun (congrFun h₂ i) (sndBlockIndex n₁ n₂ j)
    rw [P_mul, mul_P₂] at this
    exact this.symm

theorem charpoly_neg_blockTriangular {T : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ_[p]} {T₁ : Matrix (Fin n₁) (Fin n₁) ℂ_[p]}
    {T₂ : Matrix (Fin n₂) (Fin n₂) ℂ_[p]} (h : TriBlk T T₁ T₂) :
    (-T).charpoly = (-T₁).charpoly * (-T₂).charpoly := by
  have e : reindex finSumFinEquiv.symm finSumFinEquiv.symm (-T) =
      fromBlocks (-T₁) (of fun i j => -T (fstBlockIndex n₁ n₂ i) (sndBlockIndex n₁ n₂ j)) 0 (-T₂) := by
    ext s t
    rcases s with i | i <;> rcases t with j | j
    · simpa [fstBlockIndex] using h.a i j
    · simp [fstBlockIndex, sndBlockIndex]
    · simpa [fstBlockIndex, sndBlockIndex] using h.b i j
    · simpa [sndBlockIndex] using h.c i j
  rw [← Matrix.charpoly_reindex finSumFinEquiv.symm, e, Matrix.charpoly_fromBlocks_zero₂₁]

theorem blk_cpoly (hC : NormalisedTracesExist p) (hW : TwistPerturbation p) {Z : Subgroup (Γ p)} (hZ : IsOpen (Z : Set (Γ p)))
    {R : Γ p → Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ_[p]} {R₁ : Γ p → Matrix (Fin n₁) (Fin n₁) ℂ_[p]}
    {R₂ : Γ p → Matrix (Fin n₂) (Fin n₂) ℂ_[p]} (h : ∀ g ∈ Z, TriBlk (R g) (R₁ g) (R₂ g)) {M M₁ M₂ Θ Θ₁ Θ₂}
    (d : SenDat R M Θ) (d₁ : SenDat R₁ M₁ Θ₁) (d₂ : SenDat R₂ M₂ Θ₂) :
    (-Θ).charpoly = (-Θ₁).charpoly * (-Θ₂).charpoly := by
  have e₁ := intertwiner_commutes_sen_operators hC hW d d₁ (fstBlockInclusionMatrix n₁ n₂) hZ J_map fun g hg => (h g hg).eq₁
  have e₂ := intertwiner_commutes_sen_operators hC hW d₂ d (projP n₁ n₂) hZ P_map fun g hg => (h g hg).eq₂
  rw [← charpoly_neg_conj M Θ, ← charpoly_neg_conj M₁ Θ₁, ← charpoly_neg_conj M₂ Θ₂]
  exact charpoly_neg_blockTriangular (tri_mk e₁ e₂)

theorem law_blk (hC : NormalisedTracesExist p) (hW : TwistPerturbation p) (H : Subgroup (Γ p)) (ρ : LRep p (n₁ + n₂)) (ρ₁ : LRep p n₁)
    (ρ₂ : LRep p n₂) (δ : Γ p) (P P₁ P₂ : (Qp p)[X]) (hρ : IsRepL H ρ) (hB : Blk H ρ ρ₁ ρ₂)
    (h : IsSen ρ δ P) (h₁ : IsSen ρ₁ δ P₁) (h₂ : IsSen ρ₂ δ P₂) : P = P₁ * P₂ := by
  obtain ⟨Θ, s, rfl⟩ := h
  obtain ⟨Θ₁, s₁, rfl⟩ := h₁
  obtain ⟨Θ₂, s₂, rfl⟩ := h₂
  obtain ⟨M, d⟩ := exists_senDatum_of_senOperator s
  obtain ⟨M₁, d₁⟩ := exists_senDatum_of_senOperator s₁
  obtain ⟨M₂, d₂⟩ := exists_senDatum_of_senOperator s₂
  have := blk_cpoly hC hW hρ.1 (fun g hg => by
    obtain ⟨Y, e⟩ := hB g hg
    rw [e]
    exact (tri_of Y).map _ (map_zero _)) d d₁ d₂
  rw [charpoly_neg_map_embedding, charpoly_neg_map_embedding, charpoly_neg_map_embedding, ← Polynomial.map_mul] at this
  rw [Polynomial.map_injective _ padicAlgClosureEmbedding_injective this, Polynomial.map_mul]
end blk

end SenDataBlock
end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology Polynomial
open PadicHodge Matrix Filter

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace SenMatrixLift
open SmallSequenceLimit FixedMatricesTower SenOperatorIntertwining SenDataBlock

variable {n : ℕ}

theorem norm_twistedComplexEmbedding (δ : Γ p) (a : Qp p) : ‖W.cI δ a‖ = ‖a‖ := by
  change ‖padicAlgClosureEmbedding (δ⁻¹ a)‖ = _
  rw [norm_padicAlgClosureEmbedding, norm_gal]

theorem continuous_twistedComplexEmbedding (δ : Γ p) : Continuous (W.cI δ) :=
  (AddMonoidHomClass.isometry_of_norm (W.cI δ) (norm_twistedComplexEmbedding δ)).continuous

theorem σ_cont (g : Γ p) : Continuous (σC g) :=
  (AddMonoidHomClass.isometry_of_norm (σC g) (norm_σC g)).continuous

theorem map_σ_mul {a b : Type} (X : Matrix a b ℂ_[p]) (g h : Γ p) :
    X.map (σC (g * h)) = (X.map (σC h)).map (σC g) := by
  ext i j; exact σC_mul g h _

theorem con_mul {S : Set (Γ p)} {A B : Γ p → Matrix (Fin n) (Fin n) ℂ_[p]} (ha : ContinuousOn A S)
    (hb : ContinuousOn B S) : ContinuousOn (fun g => A g * B g) S := by
  refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
  simp only [Matrix.mul_apply]
  refine continuousOn_finsetSum _ fun k _ => ?_
  exact (continuousOn_pi.1 (continuousOn_pi.1 ha i) k).mul (continuousOn_pi.1 (continuousOn_pi.1 hb k) j)

theorem rep_one {H : Subgroup (Γ p)} {ρ : LRep p n} (hρ : IsRepL H ρ) : ρ 1 = 1 := by
  have := hρ.2.1 1 H.one_mem 1 H.one_mem
  rw [mul_one] at this
  exact (left_eq_mul.1 this)

theorem exists_sub {A : Set (Γ p)} (h : A ∈ 𝓝 (1 : Γ p)) :
    ∃ N : Subgroup (Γ p), IsOpen (N : Set (Γ p)) ∧ (N : Set (Γ p)) ⊆ A := by
  obtain ⟨E, hE, hs⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 h
  exact ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen, hs⟩

theorem small_rep {H : Subgroup (Γ p)} {ρ : LRep p n} (hρ : IsRepL H ρ) (δ : Γ p) {r : ℝ} (hr : 0 < r) :
    ∃ N : Subgroup (Γ p), IsOpen (N : Set (Γ p)) ∧ ∀ g ∈ N, EntriesNormLe₃ r ((ρ g).val.map (W.cI δ) - 1) := by
  have hc : ContinuousAt (fun g => (ρ g).val) (1 : Γ p) := hρ.2.2.continuousAt (hρ.1.mem_nhds H.one_mem)
  have h1 : ∀ i j, ∀ᶠ g in 𝓝 (1 : Γ p), ‖(ρ g).val i j - (1 : Matrix (Fin n) (Fin n) (Qp p)) i j‖ < r :=
    fun i j => by
    have t : Tendsto (fun g => (ρ g).val i j) (𝓝 1) (𝓝 ((1 : Matrix (Fin n) (Fin n) (Qp p)) i j)) := by
      have := (continuous_id.matrix_elem i j).continuousAt.tendsto.comp hc.tendsto
      simpa [rep_one hρ, Function.comp_def] using this
    have := (Metric.tendsto_nhds.1 t) r hr
    simpa [dist_eq_norm] using this
  obtain ⟨N, o, s⟩ := exists_sub (eventually_all.2 fun i => eventually_all.2 (h1 i))
  refine ⟨N, o, fun g hg i j => ?_⟩
  have := s hg i j
  have e : ((ρ g).val.map (W.cI δ) - 1) i j = W.cI δ (((ρ g).val - 1) i j) := by
    by_cases q : i = j
    · subst q; simp
    · simp [Matrix.one_apply_ne q]
  rw [e, norm_twistedComplexEmbedding]
  exact this.le

theorem lift_mat {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) {X : Matrix (Fin n) (Fin n) ℂ_[p]}
    (h : ∀ i j, ∀ g ∈ U, σC g (X i j) = X i j) : ∃ Y : Matrix (Fin n) (Fin n) (Qp p), X = Y.map padicAlgClosureEmbedding := by
  choose Y hY using fun i j => (tate U hU (X i j)).1 (h i j)
  exact ⟨of Y, by ext i j; exact (hY i j).2⟩

theorem law_ex (hC : NormalisedTracesExist p) (hD : DecompletionOverLambda p) (hL : SenDerivativeAtOne p) (H : Subgroup (Γ p)) (ρ : LRep p n) (δ : Γ p)
    (hρ : IsRepL H ρ) : ∃ P, IsSen ρ δ P := by
  obtain ⟨C, hC1, hTS⟩ := hC
  obtain ⟨c, c0, cC, hDec⟩ := hD C hC1
  obtain ⟨F, Fo, Ff⟩ := W.fix_fld hρ
  obtain ⟨N, No, Ns⟩ := small_rep hρ δ (mul_pos c0 c0)
  set R : Γ p → Matrix (Fin n) (Fin n) ℂ_[p] := fun g => (ρ g).val.map (W.cI δ) with hR
  set F' : Subgroup (Γ p) := F.comap (MulAut.conj δ).toMonoidHom with hF'
  have F'o : IsOpen (F' : Set (Γ p)) :=
    Fo.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  set H1 : Subgroup (Γ p) := H ⊓ F' ⊓ N with hH1
  have H1o : IsOpen (H1 : Set (Γ p)) := (hρ.1.inter F'o).inter No
  have fixR : ∀ g ∈ H1, ∀ u ∈ H, (R u).map (σC g) = R u := fun g hg u hu => by
    ext i j
    have h1 : (δ * g * δ⁻¹) ((ρ u).val i j) = (ρ u).val i j :=
      congrFun (congrFun (Ff _ hg.1.2 u hu) i) j
    have h2 : g (δ⁻¹ ((ρ u).val i j)) = δ⁻¹ ((ρ u).val i j) := by
      have := congrArg (δ⁻¹ : Γ p) h1
      simpa [AlgEquiv.mul_apply] using this
    have h3 : σC g ((δ⁻¹ ((ρ u).val i j) : Qp p) : ℂ_[p]) = ((δ⁻¹ ((ρ u).val i j) : Qp p) : ℂ_[p]) := by
      rw [σC_coe, h2]
    exact h3
  have Rmul : ∀ g ∈ H1, ∀ h ∈ H1, R (g * h) = R g * (R h).map (σC g) := fun g hg h hh => by
    rw [fixR g hg h hh.1.1]
    simp only [hR, hρ.2.1 g hg.1.1 h hh.1.1, Units.val_mul, Matrix.map_mul]
  have Rcont : ContinuousOn R H1 :=
    ((continuous_id.matrix_map (continuous_twistedComplexEmbedding δ)).comp_continuousOn hρ.2.2).mono fun g hg => hg.1.1
  have coc : IsContinuousMatrixOneCocycle σC H1 R := ⟨by simp [hR, rep_one hρ], Rmul, Rcont⟩
  obtain ⟨m, hm⟩ := hTS H1 H1o
  obtain ⟨γ, Rr, hT⟩ := hm m le_rfl
  obtain ⟨M, V, e1, e2, e3, -⟩ := hDec ℂ_[p] σC H1 m γ Rr n R c (isSemilinearAction_padicComplex p) hT coc c0 le_rfl
    fun g hg => Ns g hg.2
  set U₂ := Hmm H1 m with hU₂
  have U₂o : IsOpen (U₂ : Set (Γ p)) := CyclotomicGenerator.Hmm_open H1o m
  have le1 : ∀ {g}, g ∈ U₂ → g ∈ H1 := fun hg => Hmm_le H1 m hg
  have fixV : ∀ g ∈ U₂, ∀ h ∈ U₂, (V g).map (σC h) = V g := fun g hg h hh => by
    ext i j; exact e3 g hg i j h hh
  have Vmul : ∀ g ∈ U₂, ∀ h ∈ U₂, V (g * h) = V g * V h := fun g hg h hh => by
    have hgh : g * h ∈ H1 := H1.mul_mem (le1 hg) (le1 hh)
    have a := e1 _ hgh
    rw [map_σ_mul, Rmul g (le1 hg) h (le1 hh), Matrix.mul_assoc, ← Matrix.map_mul, e1 h (le1 hh),
      Matrix.map_mul, fixV h hh g hg, ← Matrix.mul_assoc, e1 g (le1 hg), Matrix.mul_assoc] at a
    exact (M.isUnit.mul_left_cancel a).symm
  have Vcont : ContinuousOn V U₂ := by
    have e : ∀ g ∈ U₂, V g = M⁻¹.val * (R g * M.val.map (σC g)) := fun g hg => by
      rw [e1 g (le1 hg), ← Matrix.mul_assoc]; simp
    refine ContinuousOn.congr ?_ e
    refine con_mul continuousOn_const (con_mul (Rcont.mono fun g hg => le1 hg) ?_)
    refine Continuous.continuousOn (continuous_matrix fun i j => ?_)
    exact (isSemilinearAction_padicComplex p).cont _
  have hinf : ∀ h ∈ CyclotomicKernelSubgroup₃ U₂, V h = 1 := fun h hh => e2 h (CyclotomicGenerator.Hinf_le_Hinf_of_le (Hmm_le H1 m) hh)
  obtain ⟨Θ, ap, clo⟩ := hL ℂ_[p] U₂ n V (by simp) U₂o Vmul Vcont hinf
  let Fx : Subring ℂ_[p] :=
    { carrier := {x | ∀ g ∈ U₂, σC g x = x}
      mul_mem' := fun {a b} ha hb g hg => by rw [map_mul, ha g hg, hb g hg]
      one_mem' := fun g _ => map_one _
      add_mem' := fun {a b} ha hb g hg => by rw [map_add, ha g hg, hb g hg]
      zero_mem' := fun g _ => map_zero _
      neg_mem' := fun {a} ha g hg => by rw [map_neg, ha g hg] }
  have Fxc : IsClosed (Fx : Set ℂ_[p]) := by
    have : (Fx : Set ℂ_[p]) = ⋂ g ∈ U₂, {x | σC g x = x} := by
      ext x; simp [Fx]
    rw [this]
    exact isClosed_biInter fun g _ => isClosed_eq (σ_cont g) continuous_id
  have fixΘ := clo Fx Fxc (fun a g _ => (σCa g).commutes a) fun g hg i j h hh => e3 g hg i j h hh
  obtain ⟨Θq, hΘ⟩ := lift_mat U₂o (X := Θ) fun i j => fixΘ i j
  have hV := fun g (hg : g ∈ U₂) => lift_mat U₂o (X := V g) fun i j => e3 g hg i j
  choose! Vq hVq using hV
  refine ⟨_, Θq, senOp_iff.2 ⟨U₂, M, Vq, ⟨U₂o, fun g hg h hh => ?_, fun ε hε => ?_⟩, fun g hg => ?_⟩, rfl⟩
  · rw [← hVq g hg]; exact fixV g hg h hh
  · obtain ⟨U', o, l, a⟩ := ap ε hε
    refine ⟨U', o, fun g hg => ?_⟩
    rw [← hVq g (l hg), ← hΘ]
    exact a g hg
  · rw [← hVq g hg]
    exact e1 g (le1 hg)

end SenMatrixLift
end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology Polynomial
open PadicHodge Matrix Filter

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace SenRestriction
open SmallSequenceLimit FixedMatricesTower SenOperatorIntertwining SenDataBlock SenMatrixLift

variable {n : ℕ}

theorem cyclotomicComplex_conj (s g : Γ p) : chC (s⁻¹ * g * s) = chC g := W.eC_inv_mul_mul s g

theorem galois_cyclotomicComplex (s g : Γ p) : σC s (chC g) = chC g := G.galois_cyclotomicCharacter_padicComplex s g

theorem cyclotomicComplex_mul (g h : Γ p) : chC (g * h) = chC g * chC h := G.eC_map_mul g h

theorem norm_cyclotomicComplex (g : Γ p) : ‖chC g‖ = 1 := by
  have e : chC g = padicAlgClosureEmbedding (algebraMap ℚ_[p] (Qp p) ((chi g : ℤ_[p]) : ℚ_[p])) := rfl
  rw [e, norm_padicAlgClosureEmbedding, PadicAlgCl.norm_extends, PadicInt.padic_norm_e_of_padicInt]
  exact PadicInt.isUnit_iff.1 (cyclotomicCharacter (Qp p) p g.toRingEquiv).isUnit

theorem norm_zpow_sub_one_le_and_le_sq {a : ℂ_[p]} (ha : ‖a‖ = 1) (k : ℤ) :
    ‖a ^ k - 1‖ ≤ ‖a - 1‖ ∧ ‖a ^ k - 1 - k * (a - 1)‖ ≤ ‖a - 1‖ ^ 2 := by
  have a0 : a ≠ 0 := by
    rintro rfl; simp at ha
  have hi : ‖a⁻¹‖ = 1 := by simp [ha]
  have hz : ∀ k : ℤ, ‖a ^ k‖ = 1 := fun k => by simp [ha]
  have hd : ‖a⁻¹ - 1‖ = ‖a - 1‖ := by
    rw [show a⁻¹ - 1 = a⁻¹ * (1 - a) by field_simp, norm_mul, hi, one_mul, norm_sub_rev]
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    obtain ⟨i1, i2⟩ := ih
    have e1 : a ^ ((k : ℤ) + 1) - 1 = a * (a ^ (k : ℤ) - 1) + (a - 1) := by
      rw [zpow_add_one₀ a0]; ring
    have b1 : ‖a ^ ((k : ℤ) + 1) - 1‖ ≤ ‖a - 1‖ := by
      rw [e1]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ le_rfl)
      rwa [norm_mul, ha, one_mul]
    refine ⟨b1, ?_⟩
    have e2 : a ^ ((k : ℤ) + 1) - 1 - (((k : ℤ) + 1 : ℤ) : ℂ_[p]) * (a - 1) =
        (a ^ (k : ℤ) - 1 - (k : ℤ) * (a - 1)) + (a - 1) * (a ^ (k : ℤ) - 1) := by
      rw [zpow_add_one₀ a0]; push_cast; ring
    rw [e2]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le i2 ?_)
    rw [norm_mul, sq]
    exact mul_le_mul_of_nonneg_left i1 (norm_nonneg _)
  | pred k ih =>
    obtain ⟨i1, i2⟩ := ih
    have e1 : a ^ (-(k : ℤ) - 1) - 1 = a⁻¹ * (a ^ (-(k : ℤ)) - 1) + (a⁻¹ - 1) := by
      rw [zpow_sub_one₀ a0]; ring
    have b1 : ‖a ^ (-(k : ℤ) - 1) - 1‖ ≤ ‖a - 1‖ := by
      rw [e1]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hd.le)
      rwa [norm_mul, hi, one_mul]
    refine ⟨b1, ?_⟩
    have e2 : a ^ (-(k : ℤ) - 1) - 1 - ((-(k : ℤ) - 1 : ℤ) : ℂ_[p]) * (a - 1) =
        (a ^ (-(k : ℤ)) - 1 - (-(k : ℤ) : ℤ) * (a - 1)) + (a - 1) * (1 - a ^ (-(k : ℤ) - 1)) := by
      rw [zpow_sub_one₀ a0]; push_cast; field_simp; ring
    rw [e2]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le i2 ?_)
    rw [norm_mul, sq, norm_sub_rev 1]
    exact mul_le_mul_of_nonneg_left b1 (norm_nonneg _)

theorem isSenMatrixPair_galois_conj {U : Subgroup (Γ p)} {V : Γ p → Matrix (Fin n) (Fin n) ℂ_[p]}
    {Θ : Matrix (Fin n) (Fin n) ℂ_[p]} (h : IsSenMatrixPair U V Θ) (s : Γ p) :
    IsSenMatrixPair (U.comap (MulAut.conj s⁻¹).toMonoidHom) (fun g => (V (s⁻¹ * g * s)).map (σC s)) (Θ.map (σC s)) := by
  have cc : ∀ {A : Subgroup (Γ p)}, IsOpen (A : Set (Γ p)) →
      IsOpen (A.comap (MulAut.conj s⁻¹).toMonoidHom : Set (Γ p)) := fun o =>
    o.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have cm : ∀ {A : Subgroup (Γ p)} {g}, g ∈ A.comap (MulAut.conj s⁻¹).toMonoidHom → s⁻¹ * g * s ∈ A :=
    fun {A g} hg => by simpa using hg
  refine ⟨cc h.op, fun g hg k hk => ?_, fun ε hε => ?_⟩
  · rw [← map_σ_mul, show k * s = s * (s⁻¹ * k * s) by group, map_σ_mul, h.fx _ (cm hg) _ (cm hk)]
  · obtain ⟨U', o, a⟩ := h.ap ε hε
    refine ⟨_, cc o, fun g hg => ?_⟩
    have := entriesNormLe_map_of_norm_eq (σC s) (norm_σC s) (a _ (cm hg))
    rw [cyclotomicComplex_conj] at this
    have e : (V (s⁻¹ * g * s) - 1 - (chC g - 1) • Θ).map (σC s) =
        (V (s⁻¹ * g * s)).map (σC s) - 1 - (chC g - 1) • Θ.map (σC s) := by
      ext i j
      simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_mul,
        map_one, galois_cyclotomicComplex]
      congr 2
      by_cases q : i = j
      · subst q; simp
      · simp [Matrix.one_apply_ne q]
    rwa [e] at this

theorem polynomial_map_galois_mul (P : (Qp p)[X]) (δ s : Γ p) :
    P.map ((δ * s : Γ p) : Qp p →+* Qp p) = (P.map (s : Qp p →+* Qp p)).map (δ : Qp p →+* Qp p) := by
  rw [Polynomial.map_map]
  rfl

theorem law_res (U : Subgroup (Γ p)) (ρ ρ' : LRep p n) (X : GL (Fin n) (Qp p)) (s δ : Γ p) (P : (Qp p)[X])
    (hU : IsOpen (U : Set (Γ p))) (e : ∀ g ∈ U, ρ' g = X * ρ (s⁻¹ * g * s) * X⁻¹)
    (h : IsSen ρ (δ * s) P) : IsSen ρ' δ P := by
  obtain ⟨Θ, so, rfl⟩ := h
  obtain ⟨U₀, M, V, sv, d⟩ := senOp_iff.1 so
  obtain ⟨F, Fo, Ff⟩ := W.fix_mat (X.val.map (δ⁻¹ : Γ p))
  have sr := isSenMatrixPair_galois_conj sv s
  set Xc : GL (Fin n) ℂ_[p] := GeneralLinearGroup.map (W.cI δ) X with hXc
  set M' : GL (Fin n) ℂ_[p] := Xc * GeneralLinearGroup.map (σC s) M with hM'
  have fixX : ∀ g ∈ F, Xc.val.map (σC g) = Xc.val := fun g hg => by
    ext i j; exact (σC_coe g _).trans (congrArg _ (Ff g hg i j))
  have e1 : (Θ.map s).map padicAlgClosureEmbedding = (Θ.map padicAlgClosureEmbedding).map (σC s) := by
    ext i j; exact (σC_coe s _).symm
  have e2 : ∀ g, ((V (s⁻¹ * g * s)).map s).map padicAlgClosureEmbedding = ((V (s⁻¹ * g * s)).map padicAlgClosureEmbedding).map (σC s) := fun g => by
    ext i j; exact (σC_coe s _).symm
  have so' : SenOp ρ' δ (Θ.map s) := senOp_iff.2 ⟨U ⊓ F ⊓ U₀.comap (MulAut.conj s⁻¹).toMonoidHom, M',
    fun g => (V (s⁻¹ * g * s)).map s, ?_, fun g hg => ?_⟩
  · refine ⟨_, so', ?_⟩
    rw [polynomial_map_galois_mul]
    congr 1
    rw [← Matrix.charpoly_map]
    congr 1
    ext i j; simp
  · refine ⟨(hU.inter Fo).inter sr.op, fun g hg k hk => ?_, fun ε hε => ?_⟩
    · simp only [e2]
      exact sr.fx g hg.2 k hk.2
    · rw [e1]
      simp only [e2]
      exact sr.ap ε hε
  · have hg' : s⁻¹ * g * s ∈ U₀ := by simpa using hg.2
    set g' := s⁻¹ * g * s with hg'd
    have d1 : (ρ g').val.map (W.cI δ) * (M.val.map (σC g')).map (σC s) =
        M.val.map (σC s) * ((V g').map padicAlgClosureEmbedding).map (σC s) := by
      have := congrArg (·.map (σC s)) (d _ hg')
      simp only [Matrix.map_mul] at this
      rwa [show ((ρ g').val.map (W.cI (δ * s))).map (σC s) = (ρ g').val.map (W.cI δ) by
        ext i j; exact W.galois_complexEmbedding_mul s δ _] at this
    have xi : Xc⁻¹.val = X⁻¹.val.map (W.cI δ) := by
      rw [hXc, ← map_inv]; rfl
    have x1 : (ρ' g).val.map (W.cI δ) = Xc.val * (ρ g').val.map (W.cI δ) * Xc⁻¹.val := by
      rw [e g hg.1.1, Units.val_mul, Units.val_mul, Matrix.map_mul, Matrix.map_mul, xi]
      rfl
    have hMv : M'.val = Xc.val * M.val.map (σC s) := rfl
    have x2 : (M.val.map (σC s)).map (σC g) = (M.val.map (σC g')).map (σC s) := by
      rw [← map_σ_mul, ← map_σ_mul, hg'd]
      congr 2
      group
    have x3 : Xc⁻¹.val * Xc.val = 1 := by simp
    change _ * _ = _ * ((V g').map s).map padicAlgClosureEmbedding
    rw [x1, hMv, Matrix.map_mul, fixX g hg.1.2, e2 g, x2]
    calc Xc.val * (ρ g').val.map (W.cI δ) * Xc⁻¹.val * (Xc.val * (M.val.map (σC g')).map (σC s))
        = Xc.val * (ρ g').val.map (W.cI δ) * (Xc⁻¹.val * Xc.val) * (M.val.map (σC g')).map (σC s) := by
          simp only [Matrix.mul_assoc]
      _ = Xc.val * ((ρ g').val.map (W.cI δ) * (M.val.map (σC g')).map (σC s)) := by
          rw [x3, Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by rw [d1, Matrix.mul_assoc]

theorem law_dep (H : Subgroup (Γ p)) (ρ : LRep p n) (δ : Γ p) (P : (Qp p)[X]) (hρ : IsRepL H ρ) (s : Γ p)
    (hs : s ∈ H) : IsSen ρ (δ * s) P ↔ IsSen ρ δ P := by
  have key : ∀ (δ : Γ p) (t : Γ p), t ∈ H → IsSen ρ (δ * t) P → IsSen ρ δ P := fun δ t ht h =>
    law_res H ρ ρ (ρ t) t δ P hρ.1 (fun g hg => by
      have h1 : t⁻¹ * g * t ∈ H := H.mul_mem (H.mul_mem (H.inv_mem ht) hg) ht
      have h2 := hρ.2.1 t ht _ h1
      rw [show t * (t⁻¹ * g * t) = g * t by group, hρ.2.1 g hg t ht] at h2
      rw [← h2]
      simp) h
  refine ⟨key δ s hs, fun h => key (δ * s) s⁻¹ (H.inv_mem hs) ?_⟩
  rwa [mul_inv_cancel_right]

end SenRestriction
end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology Polynomial
open PadicHodge Matrix Filter

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace SenDualCharpoly
open SmallSequenceLimit FixedMatricesTower SenOperatorIntertwining SenDataBlock SenMatrixLift SenRestriction

variable {n : ℕ}

theorem twistedComplexEmbedding_cyclotomic_zpow (δ g : Γ p) (c : ℤ) : W.cI δ ((epsL g ^ c : (Qp p)ˣ) : Qp p) = chC g ^ c := by
  change G.cA (δ⁻¹ ((epsL g ^ c : (Qp p)ˣ) : Qp p)) = _
  rw [← G.coe_epsL_zpow_eq_eC_zpow, Units.val_zpow_eq_zpow_val, map_zpow₀, cyclotomicCharacter_val_eq_algebraMap, galois_apply_algebraMap_padicInt]
  rfl

theorem padicAlgClosureEmbedding_cyclotomic_zpow (g : Γ p) (c : ℤ) : padicAlgClosureEmbedding ((epsL g ^ c : (Qp p)ˣ) : Qp p) = chC g ^ c := G.coe_epsL_zpow_eq_eC_zpow g c

theorem isSenMatrixPair_of_le {U U' : Subgroup (Γ p)} {V V' : Γ p → Matrix (Fin n) (Fin n) ℂ_[p]}
    {Θ : Matrix (Fin n) (Fin n) ℂ_[p]} (h : IsSenMatrixPair U V Θ) (ho : IsOpen (U' : Set (Γ p))) (hl : U' ≤ U)
    (e : ∀ g ∈ U', V g = V' g) : IsSenMatrixPair U' V' Θ := by
  refine ⟨ho, fun g hg k hk => ?_, fun ε hε => ?_⟩
  · rw [← e g hg]; exact h.fx g (hl hg) k (hl hk)
  · obtain ⟨A, o, a⟩ := h.ap ε hε
    refine ⟨A ⊓ U', o.inter ho, fun g hg => ?_⟩
    rw [← e g hg.2]
    exact a g hg.1

variable {U : Subgroup (Γ p)} {V : Γ p → Matrix (Fin n) (Fin n) ℂ_[p]} {Θ : Matrix (Fin n) (Fin n) ℂ_[p]}

theorem isSenMatrixPair_twist (h : IsSenMatrixPair U V Θ) (c : ℤ) :
    IsSenMatrixPair U (fun g => chC g ^ c • V g) (Θ + (c : ℂ_[p]) • (1 : Matrix (Fin n) (Fin n) ℂ_[p])) := by
  refine ⟨h.op, fun g hg k hk => ?_, fun ε hε => ?_⟩
  · ext i j
    have := congrFun (congrFun (h.fx g hg k hk) i) j
    rw [Matrix.map_apply] at this
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_zpow₀, galois_cyclotomicComplex, this]
  · obtain ⟨K, hK, hΘ⟩ := exists_entriesNormLe₂ Θ
    obtain ⟨U', o, a⟩ := h.ap ε hε
    obtain ⟨m, hm⟩ := small_chi (p := p) hε (show 0 ≤ 1 + K by positivity)
    refine ⟨U' ⊓ CyclotomicLevelSubgroup₂ p m, o.inter (CyclotomicGenerator.isOpen_cyclotomicLevelSubgroup₂ m), fun g hg => ?_⟩
    have h2 := hm g hg.2
    obtain ⟨d1, d2⟩ := norm_zpow_sub_one_le_and_le_sq (norm_cyclotomicComplex g) c
    set A := chC g with hA
    set e := A - 1 with he
    have ne : 0 ≤ ‖e‖ := norm_nonneg _
    have hz : ‖A ^ c‖ = 1 := by simp [hA, norm_cyclotomicComplex]
    have id1 : A ^ c • V g - 1 - e • (Θ + (c : ℂ_[p]) • (1 : Matrix (Fin n) (Fin n) ℂ_[p])) =
        A ^ c • (V g - 1 - e • Θ) + (A ^ c - 1 - c * e) • (1 : Matrix (Fin n) (Fin n) ℂ_[p]) +
          (e * (A ^ c - 1)) • Θ := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, he]
      ring
    rw [id1]
    refine entriesNormLe_add₂ (entriesNormLe_add₂ ?_ ?_) ?_
    · have := entriesNormLe_smul₄ (A ^ c) (a g hg.1)
      rwa [hz, one_mul] at this
    · refine entriesNormLe_mono₂ (entriesNormLe_smul₄ _ (entriesNormLe_one₂ (a := Fin n) (Λ := ℂ_[p]) (by simp))) ?_
      rw [mul_one]
      refine d2.trans ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by nlinarith) ne
    · refine entriesNormLe_mono₂ (entriesNormLe_smul₄ _ hΘ) ?_
      rw [norm_mul]
      have : ‖e‖ * ‖A ^ c - 1‖ * K ≤ ‖e‖ * (‖e‖ * K) :=
        by nlinarith [mul_le_mul_of_nonneg_left d1 ne, mul_nonneg ne hK,
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d1 ne) hK]
      refine this.trans ?_
      rw [mul_comm ε]
      exact mul_le_mul_of_nonneg_left (by nlinarith) ne

theorem law_twist (U : Subgroup (Γ p)) (ρ τ : LRep p n) (c : ℤ) (δ : Γ p) (P : (Qp p)[X])
    (hU : IsOpen (U : Set (Γ p)))
    (e : ∀ g ∈ U, (τ g).val = ((epsL g ^ c : (Qp p)ˣ) : Qp p) • (ρ g).val) (h : IsSen ρ δ P) :
    IsSen τ δ (P.comp (Polynomial.X + Polynomial.C (c : Qp p))) := by
  obtain ⟨Θ, so, rfl⟩ := h
  obtain ⟨U₀, M, V, sv, d⟩ := senOp_iff.1 so
  have so' : SenOp τ δ (Θ + (c : Qp p) • (1 : Matrix (Fin n) (Fin n) (Qp p))) := by
    refine senOp_iff.2 ⟨U ⊓ U₀, M, fun g => ((epsL g ^ c : (Qp p)ˣ) : Qp p) • V g, ?_, fun g hg => ?_⟩
    · have e1 : (Θ + (c : Qp p) • (1 : Matrix (Fin n) (Fin n) (Qp p))).map padicAlgClosureEmbedding =
          Θ.map padicAlgClosureEmbedding + (c : ℂ_[p]) • (1 : Matrix (Fin n) (Fin n) ℂ_[p]) := by
        ext i j
        by_cases q : i = j
        · subst q; simp
        · simp [Matrix.one_apply_ne q]
      rw [e1]
      refine isSenMatrixPair_of_le (isSenMatrixPair_twist sv c) (hU.inter sv.op) inf_le_right fun g _ => ?_
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, padicAlgClosureEmbedding_cyclotomic_zpow]
    · have t1 : (τ g).val.map (W.cI δ) = chC g ^ c • (ρ g).val.map (W.cI δ) := by
        rw [e g hg.1]
        ext i j
        simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, twistedComplexEmbedding_cyclotomic_zpow]
      have t2 : (((epsL g ^ c : (Qp p)ˣ) : Qp p) • V g).map padicAlgClosureEmbedding = chC g ^ c • (V g).map padicAlgClosureEmbedding := by
        ext i j
        simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, padicAlgClosureEmbedding_cyclotomic_zpow]
      rw [t1, t2, Matrix.smul_mul, d g hg.2, Matrix.mul_smul]
  refine ⟨_, so', ?_⟩
  have e2 : -(Θ + (c : Qp p) • (1 : Matrix (Fin n) (Fin n) (Qp p))) = -Θ - Matrix.scalar (Fin n) (c : Qp p) := by
    rw [neg_add', Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  rw [e2, Matrix.charpoly_sub_scalar, Polynomial.map_comp]
  simp

theorem inv_map_padicAlgClosureEmbedding {A : Matrix (Fin n) (Fin n) (Qp p)} (h : IsUnit (A.map padicAlgClosureEmbedding).det) :
    (A⁻¹).map padicAlgClosureEmbedding = (A.map padicAlgClosureEmbedding)⁻¹ := by
  have h0 : A.det ≠ 0 := fun e => by
    have : (A.map padicAlgClosureEmbedding).det = padicAlgClosureEmbedding A.det := (RingHom.map_det padicAlgClosureEmbedding A).symm
    rw [this, e, map_zero] at h
    exact not_isUnit_zero h
  have h1 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 h0)
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← Matrix.map_mul, h1]
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem exists_isSenMatrixPair_dual (h : IsSenMatrixPair U V Θ) : ∃ W' : Subgroup (Γ p), W' ≤ U ∧ (∀ g ∈ W', IsUnit (V g).det) ∧
    IsSenMatrixPair W' (fun g => ((V g)⁻¹)ᵀ) (-Θᵀ) := by
  have hG : ∀ {s : ℝ} (g), 0 ≤ s → s < 1 → EntriesNormLe₃ s (V g - 1) → ∃ G : GL (Fin n) ℂ_[p], G.val = V g ∧
      G⁻¹.val = (V g)⁻¹ ∧ EntriesNormLe₃ s ((V g)⁻¹ - 1) := fun g s0 s1 k => by
    obtain ⟨G, gv, gi⟩ := gl_near (Λ := ℂ_[p]) (n := n) (by simp) s0 s1 k
    have e : G.val = V g := by rw [gv]; abel
    have e2 : G⁻¹.val = (V g)⁻¹ := by rw [← e]; exact Matrix.coe_units_inv G
    exact ⟨G, e, e2, by rwa [← e2]⟩
  obtain ⟨W₀, o₀, l₀, n₀, -⟩ := h.near (s := 1 / 2) (by norm_num)
  refine ⟨W₀, l₀, fun g hg => ?_, o₀, fun g hg k hk => ?_, fun ε hε => ?_⟩
  · obtain ⟨G, e, -, -⟩ := hG g (by norm_num) (by norm_num) (n₀ g hg)
    rw [← e]
    exact (Matrix.isUnit_iff_isUnit_det _).1 G.isUnit
  · obtain ⟨G, e, e2, -⟩ := hG g (by norm_num) (by norm_num) (n₀ g hg)
    have : Mfx σC W₀ G.val := fun i j k hk => by
      rw [e]; exact congrFun (congrFun (h.fx g (l₀ hg) k (l₀ hk)) i) j
    have := matrixFixed_inv this
    rw [e2] at this
    ext i j
    exact this j i k hk
  · obtain ⟨K, hK, hΘ⟩ := exists_entriesNormLe₂ Θ
    obtain ⟨U₁, u₁, a₁⟩ := h.ap ε hε
    set s := min (1 / 2) (ε / (K + 1)) with hs
    have s0 : 0 < s := lt_min (by norm_num) (by positivity)
    have s1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have sK : s * K ≤ ε := by
      have : s * (K + 1) ≤ ε := by
        have := (le_div_iff₀ (by positivity : 0 < K + 1)).1 (min_le_right (1 / 2 : ℝ) (ε / (K + 1)))
        exact this
      nlinarith
    obtain ⟨W₁, o₁, l₁, n₁, -⟩ := h.near s0
    refine ⟨W₁ ⊓ U₁, o₁.inter u₁, fun g hg => ?_⟩
    obtain ⟨G, e, e2, b⟩ := hG g s0.le s1 (n₁ g hg.1)
    set Vi := (V g)⁻¹ with hVi
    set c := chC g - 1 with hc
    have hv : Vi * V g = 1 := by
      rw [← e2, ← e]; simp
    have hb1 : EntriesNormLe₃ 1 Vi := entriesNormLe_one_of_sub_one (by simp) s1.le b
    have i1 : Vi * (V g - 1 - c • Θ) = 1 - Vi - c • (Vi * Θ) := by
      rw [Matrix.mul_sub, Matrix.mul_sub, hv, Matrix.mul_one, Matrix.mul_smul]
    have i2 : Vi * ((V g - 1) * Θ) = Θ - Vi * Θ := by
      rw [← Matrix.mul_assoc, Matrix.mul_sub, hv, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul]
    have id1 : Vi - 1 + c • Θ = -(Vi * (V g - 1 - c • Θ)) + c • (Vi * ((V g - 1) * Θ)) := by
      rw [i1, i2, smul_sub]
      abel
    have S : EntriesNormLe₃ (ε * ‖c‖) (Vi - 1 + c • Θ) := by
      rw [id1]
      refine entriesNormLe_add₂ (entriesNormLe_neg ?_) ?_
      · simpa using entriesNormLe_mul₂ zero_le_one (by positivity) hb1 (a₁ g hg.2)
      · refine entriesNormLe_mono₂ (entriesNormLe_smul₄ c (entriesNormLe_mul₂ zero_le_one (mul_nonneg s0.le hK) hb1
          (entriesNormLe_mul₂ s0.le hK (n₁ g hg.1) hΘ))) ?_
        rw [mul_comm ε, one_mul]
        exact mul_le_mul_of_nonneg_left sK (norm_nonneg _)
    have id2 : Viᵀ - 1 - c • -Θᵀ = (Vi - 1 + c • Θ)ᵀ := by
      simp [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul]
    rw [id2]
    exact fun i j => S j i

theorem charpoly_neg_eq_comp_neg_X {R : Type} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    (-A).charpoly = (-1) ^ n * A.charpoly.comp (-Polynomial.X) := by
  have e : A.charpoly.comp (-Polynomial.X) =
      ((Polynomial.compRingHom (-Polynomial.X : R[X])).mapMatrix A.charmatrix).det :=
    RingHom.map_det (Polynomial.compRingHom (-Polynomial.X : R[X])) A.charmatrix
  have e2 : (Polynomial.compRingHom (-Polynomial.X : R[X])).mapMatrix A.charmatrix = -(-A).charmatrix := by
    ext i j
    by_cases q : i = j
    · subst q; simp [Matrix.charmatrix_apply_eq]; ring
    · simp [Matrix.charmatrix_apply_ne _ _ _ q]
  rw [e, e2, Matrix.det_neg, Fintype.card_fin, ← mul_assoc, ← mul_pow]
  simp [Matrix.charpoly]

end SenDualCharpoly
end
end PhiModuleTheory.T
end
