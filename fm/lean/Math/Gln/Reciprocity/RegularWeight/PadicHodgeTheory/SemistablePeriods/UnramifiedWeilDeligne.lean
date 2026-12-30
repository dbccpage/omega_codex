import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.FontaineLaffailleStatements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.CyclotomicCharacter
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z Polynomial

namespace SemistableCompatibility.SemistableOfTrivialInertia
open W
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem desc_S {H U : Subgroup (Γ p)} {ρ : LRep p n} (hρ : IsRepL H ρ) (hU : IsOpen (U : Set (Γ p)))
    (hI : ∀ g ∈ H, Deg g 0 0 → g ∈ U) (h : Adm σS U ρ) : Adm σS H ρ := by
  have ho : IsOpen (((H ⊓ U).normalCore : Subgroup (Γ p)) : Set (Γ p)) := by
    have := (H ⊓ U).quotient_finite_of_isOpen (hρ.1.inter hU)
    have := (H ⊓ U).finiteIndex_of_finite_quotient
    exact Subgroup.isOpen_of_isClosed_of_finiteIndex _
      (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ (hρ.1.inter hU)))
  have ho' := Subgroup.isOpen_mono (le_sup_left (a := (H ⊓ U).normalCore) (b := InertiaSubgroup₂ p)) ho
  have := Subgroup.quotient_finite_of_isOpen _ ho'
  have := Fintype.ofFinite (Γ p ⧸ ((H ⊓ U).normalCore ⊔ InertiaSubgroup₂ p))
  obtain ⟨e, e1, e2⟩ := idem_B _ ho' le_sup_right
  let f : Bcris p →ₐ[ℤ_[p]] Bst p := IsScalarTower.toAlgHom ℤ_[p] (Bcris p) (Bst p)
  have hf : ∀ g x, f (σB g x) = σS g (f x) := fun g x => (galois_bst_C g x).symm
  refine IsAdmissibleOver.desc (σ := fun g => algClosureTensorMap (σS g)) (algClosureTensorMap_mul galois_bst_mul) _ (fun q => coeffTensorMap _ f (e q))
    (e1.map (coeffTensorMap (Qp p) f).toRingHom) (fun g q => ?_) hρ (h.imp fun W hW g hg => hW g ?_)
  · change algClosureTensorMap (σS g) (coeffTensorMap _ f (e q)) = coeffTensorMap _ f (e (g * q))
    rw [← cmap_tmap_eq_tmap_cmap (hf g), e2]
  · obtain ⟨v, hv, i, hi, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 hg.2
    have hv := Subgroup.normalCore_le _ hv
    exact mul_mem hv.2 (hI i ((H.mul_mem_cancel_left hv.1).1 hg.1) hi)

theorem weilDeligne_semistable {H : Subgroup (Γ p)} {ρ : LRep p n} {r N} (h : IsWeilDeligneRepOf H ρ r N)
    (hr : ∀ g ∈ H, Deg g 0 0 → r g = 1) : SSt H ρ := by
  obtain ⟨hρ, H', W, h1, h2, h3, -, h5⟩ := h
  have mul : ∀ a ∈ H, ∀ b ∈ H, act σS ρ (a * b) W.val = act σS ρ a (act σS ρ b W.val) := fun a ha b hb =>
    semilinearAction_mul (σ := fun g => algClosureTensorMap (σS g)) (algClosureTensorMap_mul galois_bst_mul) (hρ.2.1 a ha b hb) _
  let F : Subgroup (Γ p) :=
    { carrier := {g | g ∈ H ∧ act σS ρ g W.val = W.val}
      one_mem' := ⟨one_mem _, h3 _ (one_mem _)⟩
      mul_mem' := fun a b => ⟨mul_mem a.1 b.1, by rw [mul _ a.1 _ b.1, b.2, a.2]⟩
      inv_mem' := fun {g} a => ⟨inv_mem a.1, by
        conv_lhs => rw [← a.2, ← mul _ (inv_mem a.1) _ a.1, inv_mul_cancel, h3 _ (one_mem _)]⟩ }
  refine ⟨hρ, desc_S (U := F) hρ (Subgroup.isOpen_mono (H₁ := H') (fun g hg => ⟨h2 hg, h3 g hg⟩) h1)
    (fun g hg hd => ⟨hg, ?_⟩) ⟨W, fun g hg => hg.2⟩⟩
  have e := h5 g hg 0 0 hd
  rw [hr g hg hd, Matrix.map_one _ (map_zero _) (map_one _), mul_one] at e
  exact e
end
end SemistableCompatibility.SemistableOfTrivialInertia
end
section

open Matrix

namespace SemistableCompatibility
namespace NilpotentIntegralJordanForm
variable {F : Type} [Field F] {n : ℕ}

theorem rank_pow_jordanShape (μ : TameTaylorWilesSystems.TameRingJordanTypes.Sh n) (i : ℕ) : rkJ (μ.J ℤ 1) i = μ.r i := by
  rw [rkJ, TameTaylorWilesSystems.TameRingJordanTypes.Sh.J_map, TameTaylorWilesSystems.TameRingJordanTypes.Sh.J_pow, TameTaylorWilesSystems.TameRingJordanTypes.Sh.rank_J]

theorem rank_int [CharZero F] (J : Matrix (Fin n) (Fin n) ℤ) (i : ℕ) :
    ((J.map (Int.castRingHom F)) ^ i).rank = rkJ J i := by
  have k : ∀ (K : Type) [Field K] [CharZero K], RingHom.ker (Int.castRingHom K) = ⊥ := fun K _ _ =>
    (RingHom.injective_iff_ker_eq_bot _).1 Int.cast_injective
  rw [rkJ, ← Matrix.map_pow, ← Matrix.map_pow]
  exact le_antisymm (TameTaylorWilesSystems.TameRingJordanTypes.rank_mono (Int.castRingHom ℚ) (Int.castRingHom F) (by rw [k ℚ]; exact bot_le) _)
    (TameTaylorWilesSystems.TameRingJordanTypes.rank_mono (Int.castRingHom F) (Int.castRingHom ℚ) (by rw [k F]; exact bot_le) _)

theorem rkLe_iff (J : Matrix (Fin n) (Fin n) ℤ) (N : Matrix (Fin n) (Fin n) F) :
    RkLe J N ↔ ∀ i, (N ^ i).rank ≤ rkJ J i :=
  ⟨fun h i => (TameTaylorWilesSystems.TameRingJordanTypes.rkLe_iff (N ^ i)).1 (h i), fun h i => (TameTaylorWilesSystems.TameRingJordanTypes.rkLe_iff (N ^ i)).2 (h i)⟩

theorem conj_of (N N' : Matrix (Fin n) (Fin n) F) (hN : IsNilpotent N)
    (h : ∀ i, (N ^ i).rank = (N' ^ i).rank) : ∃ Y : GL (Fin n) F, N' * Y.val = Y.val * N := by
  obtain ⟨e, he⟩ := hN
  obtain ⟨μ, hμ⟩ := TameTaylorWilesSystems.TameRingJordanTypes.jordan N he
  obtain ⟨g', hg', h2⟩ := TameTaylorWilesSystems.TameRingJordanTypes.conj_jordan_of_rank_pow_eq μ N' fun m => by rw [← h m, hμ.rank]
  obtain ⟨g, hg, h1⟩ := hμ
  obtain ⟨u, rfl⟩ := hg
  obtain ⟨u', rfl⟩ := hg'
  refine ⟨u' * u⁻¹, ?_⟩
  have h3 : (u⁻¹ : GL (Fin n) F).val * N = μ.J F 1 * (u⁻¹ : GL (Fin n) F).val := by
    rw [← one_mul (μ.J F 1 * _), ← Units.inv_mul u, mul_assoc, ← mul_assoc (u : Matrix (Fin n) (Fin n) F),
      ← h1, mul_assoc, Units.mul_inv, mul_one]
  rw [Units.val_mul, ← mul_assoc, h2, mul_assoc, ← h3, mul_assoc]
theorem rkLe_iff_rank_pow_le_and_rank_map_pow : ∀ (F : Type) [Field F] [CharZero F] n (N N' : Matrix (Fin n) (Fin n) F), IsNilpotent N →
    (∃ J : Matrix (Fin n) (Fin n) ℤ, ∀ i, (N ^ i).rank = rkJ J i) ∧
    ((∀ i, (N ^ i).rank = (N' ^ i).rank) → ∃ Y : GL (Fin n) F, N' * Y.val = Y.val * N) ∧
    ∀ J : Matrix (Fin n) (Fin n) ℤ, (RkLe J N ↔ ∀ i, (N ^ i).rank ≤ rkJ J i) ∧
      ∀ i, ((J.map (Int.castRingHom F)) ^ i).rank = rkJ J i := by
  intro F _ _ n N N' hN
  refine ⟨?_, conj_of N N' hN, fun J => ⟨rkLe_iff J N, rank_int J⟩⟩
  obtain ⟨e, he⟩ := hN
  obtain ⟨μ, hμ⟩ := TameTaylorWilesSystems.TameRingJordanTypes.jordan N he
  exact ⟨μ.J ℤ 1, fun i => by rw [hμ.rank, rank_pow_jordanShape]⟩
end NilpotentIntegralJordanForm
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix Kronecker
open Matrix PadicHodge PadicHodge.W

namespace SemistableCompatibility
namespace MonodromyLeibnizDual
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n n' : ℕ}

theorem monodromy_baseChange_leibniz₂ (x y : Qp p ⊗[ℤ_[p]] Bst p) :
    BstMonodromy.baseChange (Qp p) (x * y) = BstMonodromy.baseChange (Qp p) x * y + x * BstMonodromy.baseChange (Qp p) y := by
  induction x with
  | zero => simp
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']; ring
  | tmul a b =>
    induction y with
    | zero => simp
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']; ring
    | tmul c d =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.baseChange_tmul, BstMonodromy, LinearMap.neg_apply,
        LinearMap.coe_restrictScalars, Polynomial.derivative_mul, neg_add, ← TensorProduct.tmul_add, neg_mul,
        mul_neg]

section gen
variable {T : Type} [CommRing T]
theorem leib_one (D : T →+ T) (hD : ∀ x y, D (x * y) = D x * y + x * D y) : D 1 = 0 := by
  have := hD 1 1
  simp only [mul_one, one_mul] at this
  exact left_eq_add.1 this

theorem mat_leib (D : T →+ T) (hD : ∀ x y, D (x * y) = D x * y + x * D y) (X Y : Matrix (Fin n) (Fin n) T) :
    (X * Y).map D = X.map D * Y + X * Y.map D := by
  ext i j
  simp [mul_apply, map_sum, hD, Finset.sum_add_distrib]

theorem kro_map_derivation (D : T →+ T) (hD : ∀ x y, D (x * y) = D x * y + x * D y) (X : Matrix (Fin n) (Fin n) T)
    (Y : Matrix (Fin n') (Fin n') T) : (reindexedKronecker₂ X Y).map D = reindexedKronecker₂ (X.map D) Y + reindexedKronecker₂ X (Y.map D) := by
  ext i j
  simp [reindexedKronecker₂, hD]

theorem kro_eq_kr (X : Matrix (Fin n) (Fin n) T) (Y : Matrix (Fin n') (Fin n') T) : reindexedKronecker₂ X Y = kr X Y := rfl

theorem blockSum_map₆ {S : Type} [CommRing S] (f : T →+* S) (X : Matrix (Fin n) (Fin n) T)
    (Y : Matrix (Fin n') (Fin n') T) : (reindexedBlockSum X Y).map f = reindexedBlockSum (X.map f) (Y.map f) := by
  ext i j
  simp only [reindexedBlockSum, map_apply, reindex_apply, submatrix_apply]
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b <;> simp

theorem bsum_map_addMonoidHom (D : T →+ T) (X : Matrix (Fin n) (Fin n) T)
    (Y : Matrix (Fin n') (Fin n') T) : (reindexedBlockSum X Y).map D = reindexedBlockSum (X.map D) (Y.map D) := by
  ext i j
  simp only [reindexedBlockSum, map_apply, reindex_apply, submatrix_apply]
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b <;> simp

theorem blockSum_mul₅ (X X' : Matrix (Fin n) (Fin n) T) (Y Y' : Matrix (Fin n') (Fin n') T) :
    reindexedBlockSum X Y * reindexedBlockSum X' Y' = reindexedBlockSum (X * X') (Y * Y') := by
  simp [reindexedBlockSum, fromBlocks_multiply]

theorem blockSum_one₅ : reindexedBlockSum (1 : Matrix (Fin n) (Fin n) T) (1 : Matrix (Fin n') (Fin n') T) = 1 := by
  simp [reindexedBlockSum]

theorem bsum_add_bsum (X X' : Matrix (Fin n) (Fin n) T) (Y Y' : Matrix (Fin n') (Fin n') T) :
    reindexedBlockSum X Y + reindexedBlockSum X' Y' = reindexedBlockSum (X + X') (Y + Y') := by
  ext i j
  simp only [reindexedBlockSum, Matrix.add_apply, reindex_apply, submatrix_apply]
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b <;> simp

theorem inv_map_fld {K : Type} [Field K] (f : K →+* T) (M : Matrix (Fin n) (Fin n) K) :
    (M.map f)⁻¹ = M⁻¹.map f := by
  by_cases h : IsUnit M.det
  · refine inv_eq_right_inv ?_
    rw [← Matrix.map_mul, mul_nonsing_inv _ h, Matrix.map_one _ (map_zero f) (map_one f)]
  · have h0 : M.det = 0 := by simpa using h
    by_cases h1 : IsUnit (M.map f).det
    · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero, isUnit_zero_iff] at h1
      have := subsingleton_of_zero_eq_one h1
      exact Subsingleton.elim _ _
    · rw [nonsing_inv_apply_not_isUnit _ h, nonsing_inv_apply_not_isUnit _ h1]
      ext; simp

theorem dual_frob {K : Type} [Field K] (f f' : T →+* T) (al : K →+* T)
    (A A' W W' : Matrix (Fin n) (Fin n) T) (R : Matrix (Fin n) (Fin n) K) (hA : A * A' = 1)
    (hW : W * W' = 1) (h : A.map f = W.map f' * R.map al) : A'.map f = R⁻¹.map al * W'.map f' := by
  have e1 : A.map f * A'.map f = 1 := by
    rw [← Matrix.map_mul, hA, Matrix.map_one _ (map_zero f) (map_one f)]
  have e2 : W.map f' * W'.map f' = 1 := by
    rw [← Matrix.map_mul, hW, Matrix.map_one _ (map_zero f') (map_one f')]
  rw [h] at e1
  rw [← inv_eq_right_inv e1, Matrix.mul_inv_rev, inv_map_fld, inv_eq_right_inv e2]
end gen
end
end MonodromyLeibnizDual
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix Kronecker
open Matrix PadicHodge PadicHodge.W

namespace SemistableCompatibility
namespace WeilDeligneTensorSum
open MonodromyLeibnizDual
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n n' : ℕ}

abbrev monodromyDerivationBaseChange : Qp p ⊗[ℤ_[p]] Bst p →+ Qp p ⊗[ℤ_[p]] Bst p := (BstMonodromy.baseChange (Qp p)).toAddMonoidHom
abbrev frobeniusPowBst (k : ℕ) : Qp p ⊗[ℤ_[p]] Bst p →+* Qp p ⊗[ℤ_[p]] Bst p := (algClosureTensorMap (p := p) φS ^ k).toRingHom

theorem coe_frobeniusPowBst (k : ℕ) : ⇑(frobeniusPowBst (p := p) k) = (⇑(algClosureTensorMap (p := p) φS))^[k] := AlgHom.coe_pow _ _

theorem monodromyDerivationBaseChange_mul (x y : Qp p ⊗[ℤ_[p]] Bst p) : monodromyDerivationBaseChange (x * y) = monodromyDerivationBaseChange x * y + x * monodromyDerivationBaseChange y := monodromy_baseChange_leibniz₂ x y

def blockSumGL {T : Type} [CommRing T] (X : GL (Fin n) T) (Y : GL (Fin n') T) : GL (Fin (n + n')) T :=
  ⟨reindexedBlockSum X.val Y.val, reindexedBlockSum X⁻¹.val Y⁻¹.val, by simp [blockSum_mul₅, blockSum_one₅], by simp [blockSum_mul₅, blockSum_one₅]⟩

theorem rep_sum {H : Subgroup (Γ p)} {ρ : LRep p n} {ρ' : LRep p n'} {τ : LRep p (n + n')}
    (e : IsSum H ρ ρ' τ) (h : IsRepL H ρ) (h' : IsRepL H ρ') : IsRepL H τ := by
  refine ⟨h.1, fun a ha b hb => Units.ext ?_, ContinuousOn.congr (f := fun g => reindexedBlockSum (ρ g).val (ρ' g).val) ?_ e⟩
  · rw [Units.val_mul, e _ (mul_mem ha hb), e a ha, e b hb, blockSum_mul₅, h.2.1 a ha b hb, h'.2.1 a ha b hb]
    rfl
  · refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    simp only [reindexedBlockSum, reindex_apply, submatrix_apply]
    rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply]
    · exact continuousOn_pi.1 (continuousOn_pi.1 h.2.2 a) b
    · exact continuousOn_const
    · exact continuousOn_const
    · exact continuousOn_pi.1 (continuousOn_pi.1 h'.2.2 a) b

theorem act_kronecker₂ {ρ : LRep p n} {ρ' : LRep p n'} {τ : LRep p (n * n')} {g : Γ p}
    (e : (τ g).val = reindexedKronecker₂ (ρ g).val (ρ' g).val) (W : Matrix (Fin n) (Fin n) (Qp p ⊗[ℤ_[p]] Bst p))
    (W' : Matrix (Fin n') (Fin n') (Qp p ⊗[ℤ_[p]] Bst p)) :
    act σS τ g (kr W W') = kr (act σS ρ g W) (act σS ρ' g W') := by
  simp only [act]
  rw [e, kro_eq_kr, finKronecker_map, finKronecker_map, finKronecker_mul₃]

theorem act_blockSum {ρ : LRep p n} {ρ' : LRep p n'} {τ : LRep p (n + n')} {g : Γ p}
    (e : (τ g).val = reindexedBlockSum (ρ g).val (ρ' g).val) (W : Matrix (Fin n) (Fin n) (Qp p ⊗[ℤ_[p]] Bst p))
    (W' : Matrix (Fin n') (Fin n') (Qp p ⊗[ℤ_[p]] Bst p)) :
    act σS τ g (reindexedBlockSum W W') = reindexedBlockSum (act σS ρ g W) (act σS ρ' g W') := by
  simp only [act]
  rw [e, blockSum_map₆, show (reindexedBlockSum W W').map (algClosureTensorMap (σS g)) = reindexedBlockSum (W.map (algClosureTensorMap (σS g))) (W'.map (algClosureTensorMap (σS g)))
    from blockSum_map₆ (algClosureTensorMap (σS g)).toRingHom W W', blockSum_mul₅]

theorem isWD_tensor : ∀ n n' (H : Subgroup (Γ p)) (ρ : LRep p n) (ρ' : LRep p n') τ r N r' N', IsTensorOn H ρ ρ' τ →
    IsWeilDeligneRepOf H ρ r N → IsWeilDeligneRepOf H ρ' r' N' → IsWeilDeligneRepOf H τ (fun g => reindexedKronecker₂ (r g) (r' g)) (reindexedKronecker₂ N 1 + reindexedKronecker₂ 1 N') := by
  intro n n' H ρ ρ' τ r N r' N' e h h'
  obtain ⟨hρ, U, W, hU, hUH, a1, a2, a3⟩ := h
  obtain ⟨hρ', U', W', hU', -, b1, b2, b3⟩ := h'
  refine ⟨rep_tens e hρ hρ', U ⊓ U', krG W W', hU.inter hU', inf_le_left.trans hUH, fun g hg => ?_, ?_,
    fun g hg a b hd => ?_⟩
  · rw [krG, act_kronecker₂ (e g (hUH hg.1)), a1 g hg.1, b1 g hg.2]
  · have m1 : W.val.map monodromyDerivationBaseChange = W.val * N.map (algebraMap _ _) := a2
    have m2 : W'.val.map monodromyDerivationBaseChange = W'.val * N'.map (algebraMap _ _) := b2
    change (kr W.val W'.val).map monodromyDerivationBaseChange = kr W.val W'.val * (kr N 1 + kr 1 N').map (algebraMap (Qp p) _)
    rw [show (kr W.val W'.val).map monodromyDerivationBaseChange = kr (W.val.map monodromyDerivationBaseChange) W'.val + kr W.val (W'.val.map monodromyDerivationBaseChange) from
      kro_map_derivation monodromyDerivationBaseChange monodromyDerivationBaseChange_mul _ _, m1, m2, Matrix.map_add _ (map_add _), finKronecker_map, finKronecker_map,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _), mul_add, finKronecker_mul₃,
      finKronecker_mul₃, mul_one, mul_one]
  · have c1 := a3 g hg a b hd
    have c2 := b3 g hg a b hd
    rw [← coe_frobeniusPowBst b, ← coe_frobeniusPowBst a] at c1 c2
    rw [← coe_frobeniusPowBst b, ← coe_frobeniusPowBst a]
    change (act σS τ g (kr W.val W'.val)).map (frobeniusPowBst b) =
      (kr W.val W'.val).map (frobeniusPowBst a) * (kr (r g) (r' g)).map (algebraMap (Qp p) _)
    rw [act_kronecker₂ (e g hg), finKronecker_map, c1, c2, finKronecker_map, finKronecker_map, finKronecker_mul₃]

theorem isWD_directSum : ∀ n n' (H : Subgroup (Γ p)) (ρ : LRep p n) (ρ' : LRep p n') τ r N r' N', IsSum H ρ ρ' τ →
    IsWeilDeligneRepOf H ρ r N → IsWeilDeligneRepOf H ρ' r' N' → IsWeilDeligneRepOf H τ (fun g => reindexedBlockSum (r g) (r' g)) (reindexedBlockSum N N') := by
  intro n n' H ρ ρ' τ r N r' N' e h h'
  obtain ⟨hρ, U, W, hU, hUH, a1, a2, a3⟩ := h
  obtain ⟨hρ', U', W', hU', -, b1, b2, b3⟩ := h'
  refine ⟨rep_sum e hρ hρ', U ⊓ U', blockSumGL W W', hU.inter hU', inf_le_left.trans hUH, fun g hg => ?_, ?_,
    fun g hg a b hd => ?_⟩
  · rw [blockSumGL, act_blockSum (e g (hUH hg.1)), a1 g hg.1, b1 g hg.2]
  · have m1 : W.val.map monodromyDerivationBaseChange = W.val * N.map (algebraMap _ _) := a2
    have m2 : W'.val.map monodromyDerivationBaseChange = W'.val * N'.map (algebraMap _ _) := b2
    change (reindexedBlockSum W.val W'.val).map monodromyDerivationBaseChange = reindexedBlockSum W.val W'.val * (reindexedBlockSum N N').map (algebraMap (Qp p) _)
    rw [bsum_map_addMonoidHom, m1, m2, blockSum_map₆, blockSum_mul₅]
  · have c1 := a3 g hg a b hd
    have c2 := b3 g hg a b hd
    rw [← coe_frobeniusPowBst b, ← coe_frobeniusPowBst a] at c1 c2
    rw [← coe_frobeniusPowBst b, ← coe_frobeniusPowBst a]
    change (act σS τ g (reindexedBlockSum W.val W'.val)).map (frobeniusPowBst b) =
      (reindexedBlockSum W.val W'.val).map (frobeniusPowBst a) * (reindexedBlockSum (r g) (r' g)).map (algebraMap (Qp p) _)
    rw [act_blockSum (e g hg), blockSum_map₆, c1, c2, blockSum_map₆, blockSum_map₆, blockSum_mul₅]
end
end WeilDeligneTensorSum
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix Kronecker
open Matrix PadicHodge PadicHodge.W

namespace SemistableCompatibility
namespace WeilDeligneDual
open MonodromyLeibnizDual WeilDeligneTensorSum
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem mon_inv (W : GL (Fin n) (Qp p ⊗[ℤ_[p]] Bst p)) (N : Matrix (Fin n) (Fin n) (Qp p))
    (m1 : W.val.map monodromyDerivationBaseChange = W.val * N.map (algebraMap _ _)) :
    W⁻¹.val.map monodromyDerivationBaseChange = -(N.map (algebraMap _ _) * W⁻¹.val) := by
  have z : (W.val * W⁻¹.val).map monodromyDerivationBaseChange = 0 := by
    rw [Units.mul_inv]
    ext i j
    by_cases h : i = j
    · simp only [h, one_apply_eq, map_apply]; exact leib_one monodromyDerivationBaseChange monodromyDerivationBaseChange_mul
    · simp [one_apply_ne h]
  rw [mat_leib monodromyDerivationBaseChange monodromyDerivationBaseChange_mul, m1] at z
  have := congrArg (W⁻¹.val * ·) z
  simp only [mul_add, mul_zero, ← mul_assoc, Units.inv_mul, one_mul] at this
  rw [← sub_eq_zero, sub_neg_eq_add, add_comm]
  exact this

theorem isWD_dual : ∀ n (H : Subgroup (Γ p)) (ρ τ : LRep p n) r N, (∀ g ∈ H, (τ g).val = (ρ g)⁻¹.valᵀ) →
    IsWeilDeligneRepOf H ρ r N → IsWeilDeligneRepOf H τ (fun g => (r g)⁻¹ᵀ) (-Nᵀ) := by
  intro n H ρ τ r N e h
  obtain ⟨hρ, U, W, hU, hUH, a1, a2, a3⟩ := h
  refine ⟨rep_dual e hρ, U, inverseTransposeGL W, hU, hUH, fun g hg => ?_, ?_, fun g hg a b hd => ?_⟩
  · have := dual_eq (algClosureTensorMap (σS g)) (d := 1) (d' := 1)
      (map_inv_mul (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p)) (ρ g)) W.mul_inv (by simp)
      (by simpa [act] using a1 g hg)
    simp only [act]
    rw [e g (hUH hg), transpose_map]
    simpa [inverseTransposeGL] using this
  · have k := mon_inv W N a2
    change (W⁻¹.valᵀ).map monodromyDerivationBaseChange = W⁻¹.valᵀ * (-Nᵀ).map (algebraMap (Qp p) _)
    rw [transpose_map, k, transpose_neg, transpose_mul,
      show (-Nᵀ).map (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p)) = -(N.map (algebraMap (Qp p) _))ᵀ by
        ext; simp [TensorProduct.neg_tmul]]
    exact (Matrix.mul_neg _ _).symm
  · have c1 := a3 g hg a b hd
    rw [← coe_frobeniusPowBst b, ← coe_frobeniusPowBst a] at c1
    rw [← coe_frobeniusPowBst b, ← coe_frobeniusPowBst a]
    have hA : act σS ρ g W.val * (W⁻¹.val.map (algClosureTensorMap (σS g)) * (ρ g)⁻¹.val.map (algebraMap (Qp p) _)) = 1 := by
      simp only [act]
      rw [mul_assoc, ← mul_assoc (W.val.map _), map_inv_mul (algClosureTensorMap (σS g)) W, one_mul,
        map_inv_mul (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p)) (ρ g)]
    have key := dual_frob (frobeniusPowBst b) (frobeniusPowBst a) (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p)) _ _ _ _ (r g) hA
      W.mul_inv c1
    have ha : act σS τ g (inverseTransposeGL W).val =
        (W⁻¹.val.map (algClosureTensorMap (σS g)) * (ρ g)⁻¹.val.map (algebraMap (Qp p) _))ᵀ := by
      simp only [act, inverseTransposeGL]
      rw [e g hg, transpose_mul, transpose_map, transpose_map]
    change (act σS τ g (inverseTransposeGL W).val).map (frobeniusPowBst b) =
      (W⁻¹.valᵀ).map (frobeniusPowBst a) * ((r g)⁻¹ᵀ).map (algebraMap (Qp p) _)
    rw [ha, transpose_map, key, transpose_map, transpose_map, transpose_mul]
end
end WeilDeligneDual
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix Nat Kronecker
open PadicHodge PadicHodge.Z BreuilKisin Polynomial

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem wd_tens : ∀ n n' (H : Subgroup (Γ p)) (ρ : LRep p n) (ρ' : LRep p n') τ r N r' N', IsTensorOn H ρ ρ' τ →
    IsWeilDeligneRepOf H ρ r N → IsWeilDeligneRepOf H ρ' r' N' → IsWeilDeligneRepOf H τ (fun g => reindexedKronecker₂ (r g) (r' g)) (reindexedKronecker₂ N 1 + reindexedKronecker₂ 1 N') :=
  WeilDeligneTensorSum.isWD_tensor

theorem wd_sum : ∀ n n' (H : Subgroup (Γ p)) (ρ : LRep p n) (ρ' : LRep p n') τ r N r' N', IsSum H ρ ρ' τ →
    IsWeilDeligneRepOf H ρ r N → IsWeilDeligneRepOf H ρ' r' N' → IsWeilDeligneRepOf H τ (fun g => reindexedBlockSum (r g) (r' g)) (reindexedBlockSum N N') :=
  WeilDeligneTensorSum.isWD_directSum

theorem wd_dual : ∀ n (H : Subgroup (Γ p)) (ρ τ : LRep p n) r N, (∀ g ∈ H, (τ g).val = (ρ g)⁻¹.valᵀ) →
    IsWeilDeligneRepOf H ρ r N → IsWeilDeligneRepOf H τ (fun g => (r g)⁻¹ᵀ) (-Nᵀ) :=
  WeilDeligneDual.isWD_dual

theorem jordan_rkLe_iff_and_rank_map_pow_eq_rkJ : ∀ (F : Type) [Field F] [CharZero F] n (N N' : Matrix (Fin n) (Fin n) F), IsNilpotent N →
    (∃ J : Matrix (Fin n) (Fin n) ℤ, ∀ i, (N ^ i).rank = rkJ J i) ∧
    ((∀ i, (N ^ i).rank = (N' ^ i).rank) → ∃ Y : GL (Fin n) F, N' * Y.val = Y.val * N) ∧
    ∀ J : Matrix (Fin n) (Fin n) ℤ, (RkLe J N ↔ ∀ i, (N ^ i).rank ≤ rkJ J i) ∧
      ∀ i, ((J.map (Int.castRingHom F)) ^ i).rank = rkJ J i :=
  NilpotentIntegralJordanForm.rkLe_iff_rank_pow_le_and_rank_map_pow

example (x : T.WeilDeligneLaws p) : T.WeilDeligneLaws p := ⟨x.ex, x.uq, x.conj, x.str, x.sst, wd_tens, wd_sum, wd_dual, jordan_rkLe_iff_and_rank_map_pow_eq_rkJ⟩
end
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge SemistableCompatibility.UniformSmallnessBound SemistableCompatibility.ApproximateSolutionFiniteness SemistableCompatibility.ApproximateSolutionLimit SemistableCompatibility.SolutionLatticeBasis SemistableCompatibility.RelativeIntegralBasis SemistableCompatibility.RelativeApproximateDecomposition

namespace SemistableCompatibility
namespace NearSolutionLattice
noncomputable section
variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1000000 in
theorem near_L (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] {σ : Type} [Fintype σ] {H : Subgroup (Γ p)}
    (h1 : (1 : Γ p) ∈ H) (ρ : Γ p → Matrix σ σ (OE E)) {a : OE E} (ha : a ≠ 0)
    (hc : ∀ L, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ U ≤ H ∧
      ∀ g ∈ U, (p : ℤ_[p]) ^ L ∣ chi g - 1 ∧ ∀ s t, (p : OE E) ^ L ∣ ρ g s t - ρ 1 s t)
    {J : Type} [Fintype J] (y : J → σ → BmaxPlusWithCoefficients p (OE E))
    (hspan : ∀ x, (∀ m, IsApproximateSolution H ρ a m x) → ∃ c : J → OE E, x = ∑ j, fun s => BreuilKisin.aB _ (c j) * y j s)
    (k : ℕ) : ∃ m, ∀ (E' : PadicCoeffField p) (h : E ≤ E'), FiniteDimensional ℚ_[p] E' → ∀ x : σ → BmaxPlusWithCoefficients p (OE E'),
      (∀ s, IsPowMultipleOfAmax p _ 0 (x s)) →
      (∀ g ∈ H, ∀ s, IsPowMultipleOfAmax p _ m ((((ρ g).map (inc h)).map (BreuilKisin.aB _) *ᵥ fun t => BreuilKisin.gB _ g (x t)) s - x s)) →
      (∀ s, IsPowMultipleOfAmax p _ m (BreuilKisin.fB _ (x s) - BreuilKisin.aB _ (inc h a) * x s)) →
      ∃ lam : J → OE E', ∀ s, IsPowMultipleOfAmax p _ k (x s - ∑ j, BreuilKisin.aB _ (lam j) * bx h (y j s)) := by
  classical
  obtain ⟨hA, d, e, hF⟩ := exists_basis_periodRing_coordinates (p := p) E
  obtain ⟨n, b, hb⟩ := dvd_pow_of_ne ha
  obtain ⟨m, hm⟩ := exists_exact_solution_near_approxSolution hA hF h1 (a := a) (b := b) (e' := n) hb.symm hc k
  refine ⟨m, fun E' h fd x hx hres hphi => ?_⟩
  obtain ⟨r, f, -, -, hsurj, hinj⟩ := rel E E' h
  choose u hu0 hux using fun s => rel_dec h hsurj (hx s)
  let U : Fin r → σ → BmaxPlusWithCoefficients p (OE E) := fun j s => u s j
  have hres' : ∀ g ∈ H, ∀ s, IsPowMultipleOfAmax p _ m ((((ρ g).map (inc h)).map (BreuilKisin.aB _) *ᵥ
      fun t => BreuilKisin.gB _ g (∑ j, BreuilKisin.aB _ (f j) * bx h (U j t))) s - ∑ j, BreuilKisin.aB _ (f j) * bx h (U j s)) :=
    fun g hg s => by
      have := hres g hg s
      rwa [show (fun t => BreuilKisin.gB _ g (x t)) = fun t => BreuilKisin.gB _ g (∑ j, BreuilKisin.aB _ (f j) * bx h (U j t)) from
        funext fun t => by rw [hux t], hux s] at this
  have hphi' : ∀ s, IsPowMultipleOfAmax p _ m (BreuilKisin.fB _ (∑ j, BreuilKisin.aB _ (f j) * bx h (U j s)) -
      BreuilKisin.aB _ (inc h a) * ∑ j, BreuilKisin.aB _ (f j) * bx h (U j s)) := fun s => by
    have := hphi s; rwa [hux s] at this
  have hUa : ∀ j, IsApproximateSolution H ρ a m (U j) := approximateSolution_relativeCoordinates h hsurj hinj (fun j s => hu0 s j) hres' hphi'
  choose X hX hUX using fun j => hm (U j) (hUa j)
  choose c hc using fun j => hspan (X j) (hX j)
  refine ⟨fun i => ∑ j, inc h (c j i) * f j, fun s => ?_⟩
  have e1 : x s - ∑ i, BreuilKisin.aB _ (∑ j, inc h (c j i) * f j) * bx h (y i s) =
      ∑ j, BreuilKisin.aB _ (f j) * bx h (U j s - X j s) := by
    have hXs : ∀ j, X j s = ∑ i, BreuilKisin.aB _ (c j i) * y i s := fun j => by
      rw [hc j, Finset.sum_apply]
    simp only [map_sub, hXs, map_sum, map_mul, bx_aB_eq_aB_inc, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
      Finset.sum_mul]
    rw [hux s, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    congr 1
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [e1]
  exact primePowDivisible_sum _ _ fun j _ => primePowDivisible_coeff_mul _ (primePowDivisible_baseChange h (hUX j s))
end
end NearSolutionLattice
end SemistableCompatibility
end
section

open PadicHodge BreuilKisin.LimitsOfData

namespace SemistableCompatibility
namespace SeparatingFunctionals
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ex_l : ∃ (I : Type) (l : I → AmaxWithCoefficients p ℤ_[p] → ℤ_[p]), (∀ j a b, l j (a + b) = l j a + l j b) ∧
    (∀ j z a, l j (BreuilKisin.LimitsOfData.zM z * a) = z * l j a) ∧ ∀ a, (∀ j, l j a = 0) → a = 0 := by
  let _ : Algebra ℤ_[p] (AmaxWithCoefficients p ℤ_[p]) := (BreuilKisin.LimitsOfData.zM (p := p)).toAlgebra
  have hC : Coef p (AmaxWithCoefficients p ℤ_[p]) := ⟨fun a h => amax_eq_zero_of_p_mul_eq_zero₃ a (by simpa using h), by simpa using isAdicComplete_MA_span_p (p := p) (A := ℤ_[p])⟩
  obtain ⟨I, e, l, hl⟩ := coord' hC
  refine ⟨I, fun j => l j, fun j a b => map_add _ _ _, fun j z a => ?_, fun a ha => ?_⟩
  · show l j (BreuilKisin.LimitsOfData.zM z * a) = z * l j a
    have : BreuilKisin.LimitsOfData.zM z * a = z • a := (Algebra.smul_def z a).symm
    rw [this, map_smul, smul_eq_mul]
  · refine M_haus fun k => ?_
    obtain ⟨F, -, hF⟩ := hl a k
    simpa [ha] using hF F le_rfl

variable {A : Type} [CommRing A] [Algebra ℤ_[p] A] {d : ℕ} {e : Module.Basis (Fin d) ℤ_[p] A}
  (hF : BreuilKisin.T.FiniteFlatCoefficientCoordinates p A e)

def co (z : AmaxWithCoefficients p A) : Fin d → AmaxWithCoefficients p ℤ_[p] := (Equiv.ofBijective _ hF.M).symm z

theorem co_spec (z : AmaxWithCoefficients p A) :
    z = ∑ i, aM p A (aR p A (e i)) * (mx (Algebra.ofId ℤ_[p] A)).M (co hF z i) :=
  ((Equiv.ofBijective _ hF.M).apply_symm_apply z).symm
theorem co_unique {z : AmaxWithCoefficients p A} {b : Fin d → AmaxWithCoefficients p ℤ_[p]}
    (h : z = ∑ i, aM p A (aR p A (e i)) * (mx (Algebra.ofId ℤ_[p] A)).M (b i)) : co hF z = b := by
  rw [h]; exact (Equiv.ofBijective _ hF.M).symm_apply_apply b
theorem co_add (z w : AmaxWithCoefficients p A) : co hF (z + w) = co hF z + co hF w := by
  refine co_unique hF ?_
  conv_lhs => rw [co_spec hF z, co_spec hF w]
  simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
theorem mx_zM_eq_aM_aR_algebraMap (z : ℤ_[p]) : (mx (Algebra.ofId ℤ_[p] A)).M (BreuilKisin.LimitsOfData.zM z) = aM p A (aR p A (algebraMap ℤ_[p] A z)) := by
  unfold BreuilKisin.LimitsOfData.zM
  simp only [RingHom.comp_apply, Mor.M_alg, Mor.morphism_map_coeff]; rfl
def mc (c : A) (i k : Fin d) : ℤ_[p] := e.repr (c * e k) i
theorem co_mul (c : A) (w : AmaxWithCoefficients p A) (i : Fin d) :
    co hF (aM p A (aR p A c) * w) i = ∑ k, BreuilKisin.LimitsOfData.zM (mc (e := e) c i k) * co hF w k := by
  have h1 : ∀ k, c * e k = ∑ i, algebraMap ℤ_[p] A (mc (e := e) c i k) * e i := fun k => by
    conv_lhs => rw [← e.sum_repr (c * e k)]
    simp [mc, Algebra.smul_def]
  refine congrFun (co_unique hF (b := fun i => ∑ k, BreuilKisin.LimitsOfData.zM (mc (e := e) c i k) * co hF w k) ?_) i
  conv_lhs => rw [co_spec hF w]
  rw [Finset.mul_sum]
  simp only [map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, ← map_mul, ← map_mul, h1 k, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, mx_zM_eq_aM_aR_algebraMap]; ring

theorem mc_spec (c : A) (k : Fin d) : c * e k = ∑ i, algebraMap ℤ_[p] A (mc (e := e) c i k) * e i := by
  conv_lhs => rw [← e.sum_repr (c * e k)]
  simp [mc, Algebra.smul_def]

variable {I : Type} (l : I → AmaxWithCoefficients p ℤ_[p] → ℤ_[p])
def ell (n : I) (w : AmaxWithCoefficients p A) : A := ∑ i, algebraMap ℤ_[p] A (l n (co hF w i)) * e i

variable {l} (hadd : ∀ j a b, l j (a + b) = l j a + l j b)
  (hlin : ∀ j z a, l j (BreuilKisin.LimitsOfData.zM z * a) = z * l j a)
include hadd hlin in
theorem l_sum (j : I) {α : Type} (S : Finset α) (f : α → AmaxWithCoefficients p ℤ_[p]) :
    l j (∑ x ∈ S, f x) = ∑ x ∈ S, l j (f x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have := hlin j 0 0
    simpa using this
  | insert x S hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, hadd, ih]
include hadd in
theorem ell_add (n : I) (z w : AmaxWithCoefficients p A) : ell hF l n (z + w) = ell hF l n z + ell hF l n w := by
  simp only [ell, co_add, Pi.add_apply, hadd, map_add, add_mul, Finset.sum_add_distrib]
include hadd hlin in
theorem ell_mul (n : I) (c : A) (w : AmaxWithCoefficients p A) : ell hF l n (aM p A (aR p A c) * w) = c * ell hF l n w := by
  simp only [ell, co_mul, l_sum hadd hlin, hlin, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show c * ((algebraMap ℤ_[p] A) (l n (co hF w k)) * e k) =
    (algebraMap ℤ_[p] A) (l n (co hF w k)) * (c * e k) by ring, mc_spec c k, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
include hadd hlin in
theorem ell_dvd (n : I) {k : ℕ} {w : AmaxWithCoefficients p A} (h : (p : AmaxWithCoefficients p A) ^ k ∣ w) : (p : A) ^ k ∣ ell hF l n w := by
  obtain ⟨w', rfl⟩ := h
  have : (p : AmaxWithCoefficients p A) ^ k = aM p A (aR p A ((p : A) ^ k)) := by simp
  rw [this, ell_mul hF hadd hlin]; exact dvd_mul_right _ _
theorem ell_sep (hsep : ∀ a, (∀ j, l j a = 0) → a = 0) {w : AmaxWithCoefficients p A} (h : ∀ n, ell hF l n w = 0) :
    w = 0 := by
  have h1 : ∀ n i, l n (co hF w i) = 0 := fun n => by
    have := h n
    simp only [ell, ← Algebra.smul_def] at this
    exact Fintype.linearIndependent_iff.1 e.linearIndependent _ this
  rw [co_spec hF w]
  simp [hsep _ fun n => h1 n _]
end
end SeparatingFunctionals
end SemistableCompatibility
end
section

open PadicHodge MvPolynomial

namespace SemistableCompatibility
namespace WeightedPolynomialEvaluation
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {V W ι : Type} [Fintype W] (Y : V → W → AmaxWithCoefficients p (OE E))

def sub (v : V) : MvPolynomial W (AmaxWithCoefficients p (OE E)) := ∑ w, X w * C (Y v w)
def SubstitutedPolynomial (F : MvPolynomial V ℤ) : MvPolynomial W (AmaxWithCoefficients p (OE E)) := aeval (sub Y) F

theorem eval_substituted_polynomial {E' : PadicCoeffField p} (h : E ≤ E') (lam : W → OE E') (F : MvPolynomial V ℤ) :
    aeval (fun v => ∑ w, aM p _ (aR p _ (lam w)) * (mx (inc h)).M (Y v w)) F =
      ∑ μ ∈ (SubstitutedPolynomial Y F).support, aM p _ (aR p _ (μ.prod fun w k => lam w ^ k)) *
        (mx (inc h)).M ((SubstitutedPolynomial Y F).coeff μ) := by
  let φ : MvPolynomial W (AmaxWithCoefficients p (OE E)) →+* AmaxWithCoefficients p (OE E') :=
    eval₂Hom (mx (inc h)).M fun w => aM p _ (aR p _ (lam w))
  have h1 : ∀ v, φ (sub Y v) = ∑ w, aM p _ (aR p _ (lam w)) * (mx (inc h)).M (Y v w) := fun v => by
    simp [φ, sub]
  have h2 := congrArg (fun ψ : MvPolynomial V ℤ →ₐ[ℤ] AmaxWithCoefficients p (OE E') => ψ F)
    (comp_aeval (R := ℤ) (sub Y) φ.toIntAlgHom)
  simp only [AlgHom.comp_apply, RingHom.toIntAlgHom_apply, h1] at h2
  rw [← h2]
  change eval₂ _ _ (SubstitutedPolynomial Y F) = _
  rw [eval₂_eq]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finsupp.prod, map_prod, map_prod, mul_comm]
  simp only [map_pow]

variable (ellf : AmaxWithCoefficients p (OE E) → OE E)
def CoeffFunctionalPoly (F : MvPolynomial V ℤ) : MvPolynomial W (OE E) :=
  ∑ μ ∈ (SubstitutedPolynomial Y F).support, monomial μ (ellf ((SubstitutedPolynomial Y F).coeff μ))

theorem eval_coeffFunctionalPoly {K : Type} [CommRing K] (φ : OE E →+* K) (pt : W → K) (F : MvPolynomial V ℤ) :
    eval₂ φ pt (CoeffFunctionalPoly Y ellf F) = ∑ μ ∈ (SubstitutedPolynomial Y F).support, φ (ellf ((SubstitutedPolynomial Y F).coeff μ)) *
      μ.prod fun w k => pt w ^ k := by
  simp only [CoeffFunctionalPoly]
  rw [← coe_eval₂Hom, map_sum]
  simp only [coe_eval₂Hom, eval₂_monomial]

variable {Y} (vgrp : V → ι) (grp : W → ι)
theorem isWeightedHomogeneous_substituted_polynomial (hY : ∀ v w, grp w ≠ vgrp v → Y v w = 0) {F : MvPolynomial V ℤ} {d : ι →₀ ℕ}
    (hF : IsWeightedHomogeneous (fun v => Finsupp.single (vgrp v) 1) F d) :
    IsWeightedHomogeneous (fun w => Finsupp.single (grp w) 1) (SubstitutedPolynomial Y F) d := by
  classical
  have hs : ∀ v, IsWeightedHomogeneous (fun w => Finsupp.single (grp w) 1) (sub Y v)
      (Finsupp.single (vgrp v) 1) := fun v => by
    refine IsWeightedHomogeneous.sum _ _ _ fun w _ => ?_
    by_cases hw : grp w = vgrp v
    · rw [← hw, mul_comm]
      exact (isWeightedHomogeneous_X (AmaxWithCoefficients p (OE E)) (fun w => Finsupp.single (grp w) 1) w).C_mul _
    · rw [hY v w hw, map_zero, mul_zero]; exact isWeightedHomogeneous_zero _ _ _
  rw [SubstitutedPolynomial, F.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun μ hμ => ?_
  rw [aeval_monomial, IsScalarTower.algebraMap_apply ℤ (AmaxWithCoefficients p (OE E)) (MvPolynomial W (AmaxWithCoefficients p (OE E))),
    MvPolynomial.algebraMap_eq]
  have hμd := hF (Finsupp.mem_support_iff.1 hμ)
  have := IsWeightedHomogeneous.prod μ.support (fun v => sub Y v ^ μ v)
    (fun v => μ v • Finsupp.single (vgrp v) 1) (w := fun w => Finsupp.single (grp w) 1)
    (fun v _ => (hs v).pow _)
  rw [← hμd, Finsupp.weight_apply]
  exact this.C_mul _

theorem isWeightedHomogeneous_coeffFunctionalPoly (hY : ∀ v w, grp w ≠ vgrp v → Y v w = 0) {F : MvPolynomial V ℤ} {d : ι →₀ ℕ}
    (hF : IsWeightedHomogeneous (fun v => Finsupp.single (vgrp v) 1) F d) :
    IsWeightedHomogeneous (fun w => Finsupp.single (grp w) 1) (CoeffFunctionalPoly Y ellf F) d :=
  IsWeightedHomogeneous.sum _ _ _ fun μ hμ =>
    isWeightedHomogeneous_monomial _ _ _ (isWeightedHomogeneous_substituted_polynomial vgrp grp hY hF (Finsupp.mem_support_iff.1 hμ))

theorem prod_weight {K : Type} [CommRing K] (c : ι → K) (μ : W →₀ ℕ) :
    (μ.prod fun w k => c (grp w) ^ k) =
      (Finsupp.weight (fun w => Finsupp.single (grp w) 1) μ).prod fun i k => c i ^ k := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum, ← Finsupp.prod_finsetSum_index (fun i => pow_zero _)
    (fun i a b => pow_add _ _ _), Finsupp.prod]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Finsupp.smul_single_one]
  exact (Finsupp.prod_single_index (h := fun i k => c i ^ k) (pow_zero _)).symm

theorem eval_hom {R K : Type} [CommRing R] [CommRing K] (φ : R →+* K) {G : MvPolynomial W R}
    {d : ι →₀ ℕ} (hG : IsWeightedHomogeneous (fun w => Finsupp.single (grp w) 1) G d)
    (c : ι → K) (pt : W → K) :
    eval₂ φ (fun w => c (grp w) * pt w) G = (d.prod fun i k => c i ^ k) * eval₂ φ pt G := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have h1 := hG (mem_support_iff.1 hμ)
  have h2 := prod_weight grp c μ
  rw [h1] at h2
  rw [← h2]
  simp only [mul_pow, Finset.prod_mul_distrib, Finsupp.prod]
  ring
end
end WeightedPolynomialEvaluation
end SemistableCompatibility
end
section

open PadicHodge MvPolynomial

namespace SemistableCompatibility
namespace ApproximateNullstellensatzEstimate
noncomputable section
variable {p : ℕ} [Fact p.Prime] {W ι : Type} [Fintype W] [Fintype ι]

theorem eval_bound (h : MvPolynomial W (Qp p)) {Rb : ℝ} (q : W → Qp p)
    (hq : ∀ w, ‖q w‖ ≤ Rb) :
    ‖eval q h‖ ≤ ∑ μ ∈ h.support, ‖h.coeff μ‖ * Rb ^ (μ.sum fun _ k => k) := by
  rw [eval_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [norm_prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hq w) _

theorem approx_null (Gs : Set (MvPolynomial W (Qp p))) (sel : ι → W)
    (hyp : ∀ N : ℕ, ∃ q : W → Qp p, (∀ w, ‖q w‖ ≤ 1) ∧ (∀ i, ‖(p : Qp p)‖ < ‖q (sel i)‖) ∧
      ∀ G ∈ Gs, ‖eval q G‖ ≤ ‖(p : Qp p)‖ ^ N) :
    ∃ q : W → Qp p, (∀ G ∈ Gs, eval q G = 0) ∧ ∀ i, q (sel i) ≠ 0 := by
  classical
  let emb : MvPolynomial W (Qp p) →ₐ[Qp p] MvPolynomial (Option W) (Qp p) := rename some
  let Tp : MvPolynomial (Option W) (Qp p) := 1 - X none * ∏ i, X (some (sel i))
  let S : Set (MvPolynomial (Option W) (Qp p)) := emb '' Gs ∪ {Tp}
  have hp0 : 0 < ‖(p : Qp p)‖ := norm_pos_iff.2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hp1 : ‖(p : Qp p)‖ < 1 := by rw [npQ]; exact norm_p_lt
  set Rb : ℝ := (‖(p : Qp p)‖⁻¹) ^ Fintype.card ι with hRb
  have hR1 : 1 ≤ Rb := one_le_pow₀ (one_le_inv₀ hp0 |>.2 hp1.le)
  have hJ : Ideal.span S ≠ ⊤ := by
    intro hJ
    have h1 : (1 : MvPolynomial (Option W) (Qp p)) ∈ Ideal.span S := hJ ▸ Submodule.mem_top
    obtain ⟨T, hTS, h1T⟩ := Submodule.mem_span_finite_of_mem_span h1
    obtain ⟨a, -, ha⟩ := (Submodule.mem_span_finset).1 h1T
    set B := ∑ s ∈ T, ∑ μ ∈ (a s).support, ‖(a s).coeff μ‖ * Rb ^ (μ.sum fun _ k => k) with hB
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    have hB1 : (0 : ℝ) < B + 1 := by linarith
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hB1) hp1
    obtain ⟨q, hq1, hqs, hqG⟩ := hyp N
    have hq0 : ∀ i, q (sel i) ≠ 0 := fun i => norm_pos_iff.1 (hp0.trans (hqs i))
    let qq : Option W → Qp p := fun o => o.elim (∏ i, q (sel i))⁻¹ q
    have hqq : ∀ o, ‖qq o‖ ≤ Rb := by
      rintro (_ | w)
      · simp only [qq, Option.elim_none, norm_inv, norm_prod, hRb]
        rw [← Finset.prod_inv_distrib, ← Finset.card_univ, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ =>
          inv_anti₀ hp0 (hqs i).le
      · exact (hq1 w).trans hR1
    have hTp : eval qq Tp = 0 := by
      simp only [Tp, qq, map_sub, map_one, map_mul, map_prod, eval_X, Option.elim_none, Option.elim_some]
      rw [inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun i _ => hq0 i), sub_self]
    have hev : ∀ s ∈ T, ‖eval qq s‖ ≤ ‖(p : Qp p)‖ ^ N := fun s hs => by
      rcases hTS hs with ⟨G, hG, rfl⟩ | hs'
      · have : eval qq (emb G) = eval q G := by simp [emb, eval_rename, qq, Function.comp_def]
        rw [this]; exact hqG G hG
      · rw [Set.mem_singleton_iff.1 hs', hTp, norm_zero]; positivity
    have := congrArg (eval qq) ha
    rw [map_sum, map_one] at this
    have h2 : (1 : ℝ) ≤ B * ‖(p : Qp p)‖ ^ N := by
      calc (1 : ℝ) = ‖(1 : Qp p)‖ := norm_one.symm
        _ = ‖∑ s ∈ T, eval qq (a s • s)‖ := by rw [this]
        _ ≤ ∑ s ∈ T, ‖eval qq (a s)‖ * ‖eval qq s‖ := (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun s _ => by rw [smul_eq_mul, map_mul, norm_mul])
        _ ≤ ∑ s ∈ T, (∑ μ ∈ (a s).support, ‖(a s).coeff μ‖ * Rb ^ (μ.sum fun _ k => k)) *
              ‖(p : Qp p)‖ ^ N :=
            Finset.sum_le_sum fun s hs => mul_le_mul (eval_bound _ qq hqq) (hev s hs)
              (norm_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)
        _ = B * ‖(p : Qp p)‖ ^ N := by rw [hB, Finset.sum_mul]
    have h3 : B * ‖(p : Qp p)‖ ^ N < 1 := by
      calc B * ‖(p : Qp p)‖ ^ N ≤ B * (B + 1)⁻¹ := mul_le_mul_of_nonneg_left hN.le hB0
        _ < 1 := by rw [mul_inv_lt_iff₀ hB1]; linarith
    linarith
  obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal _ hJ
  obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal (Qp p) hM
  have hz : ∀ s ∈ S, aeval x s = 0 := fun s hs => by
    have : s ∈ M := hJM (Ideal.subset_span hs)
    rw [hx] at this
    exact (mem_vanishingIdeal_iff.1 this) x rfl
  refine ⟨x ∘ some, fun G hG => ?_, fun i => ?_⟩
  · have := hz (emb G) (Or.inl ⟨G, hG, rfl⟩)
    simpa [emb, aeval_rename, coe_aeval_eq_eval] using this
  · have := hz Tp (Or.inr rfl)
    simp only [Tp, map_sub, map_one, map_mul, map_prod, aeval_X] at this
    have hne : ∏ i, x (some (sel i)) ≠ 0 := fun h0 => by rw [h0, mul_zero, sub_zero] at this; exact one_ne_zero this
    exact Finset.prod_ne_zero_iff.1 hne i (Finset.mem_univ _)
end
end ApproximateNullstellensatzEstimate
end SemistableCompatibility
end
section

open PadicHodge MvPolynomial SemistableCompatibility.RelativeIntegralBasis SemistableCompatibility.SeparatingFunctionals SemistableCompatibility.WeightedPolynomialEvaluation

namespace SemistableCompatibility
namespace RelativeCoordinateIdentity
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E E' : PadicCoeffField p} (h : E ≤ E') {r : ℕ} {f : Fin r → OE E'}
  (hsurj : ∀ z : AmaxWithCoefficients p (OE E'), ∃ w : Fin r → AmaxWithCoefficients p (OE E),
    z = ∑ j, aM p _ (aR p _ (f j)) * (mx (inc h)).M (w j))
  (hinj : ∀ w : Fin r → AmaxWithCoefficients p (OE E), ∑ j, aM p _ (aR p _ (f j)) * (mx (inc h)).M (w j) = 0 → w = 0)

include hsurj hinj in
set_option maxHeartbeats 1000000 in
theorem prime_pow_dvd_coord_of_dvd_sum {k : ℕ} {w : Fin r → AmaxWithCoefficients p (OE E)}
    (hk : (p : AmaxWithCoefficients p (OE E')) ^ k ∣ ∑ j, aM p _ (aR p _ (f j)) * (mx (inc h)).M (w j)) (j : Fin r) :
    (p : AmaxWithCoefficients p (OE E)) ^ k ∣ w j := by
  obtain ⟨Z, hZ⟩ := hk
  obtain ⟨w', hw'⟩ := hsurj Z
  obtain ⟨pm, hpm⟩ : ∃ pm : AmaxWithCoefficients p (OE E), pm = (p : AmaxWithCoefficients p (OE E)) ^ k := ⟨_, rfl⟩
  have hpm' : (mx (inc h)).M pm = (p : AmaxWithCoefficients p (OE E')) ^ k := by rw [hpm, map_pow, map_natCast]
  let u : Fin r → AmaxWithCoefficients p (OE E) := fun j => w j - pm * w' j
  have hu : ∀ j, u j = w j - pm * w' j := fun j => rfl
  have h0 : u = 0 := hinj u (by
    simp only [hu, map_sub, map_mul, hpm', mul_sub, Finset.sum_sub_distrib]
    rw [hZ, hw', Finset.mul_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => by ring)
  have := congrFun h0 j
  rw [hu, Pi.zero_apply, sub_eq_zero] at this
  exact ⟨w' j, by rw [this, hpm]⟩

variable {V W : Type} [Fintype W] (Y : V → W → AmaxWithCoefficients p (OE E))
  {d : ℕ} {e : Module.Basis (Fin d) ℤ_[p] (OE E)} (hF : BreuilKisin.T.FiniteFlatCoefficientCoordinates p (OE E) e)
  {I : Type} {l : I → AmaxWithCoefficients p ℤ_[p] → ℤ_[p]} (hadd : ∀ j a b, l j (a + b) = l j a + l j b)
  (hlin : ∀ j z a, l j (BreuilKisin.LimitsOfData.zM z * a) = z * l j a)

include hadd hlin in
theorem ell_sum (n : I) {α : Type} (S : Finset α) (g : α → AmaxWithCoefficients p (OE E)) :
    ell hF l n (∑ x ∈ S, g x) = ∑ x ∈ S, ell hF l n (g x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have := ell_mul hF hadd hlin n 0 0
    simpa using this
  | insert x S hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ell_add hF hadd, ih]

include hadd hlin in
set_option maxHeartbeats 1000000 in
theorem eval_coeffFunctionalPoly₂ (hcoef : ∀ c : OE E', ∃ w : Fin r → OE E, c = ∑ j, inc h (w j) * f j) (lam : W → OE E')
    (F : MvPolynomial V ℤ) : ∃ w : Fin r → AmaxWithCoefficients p (OE E),
      aeval (fun v => ∑ x, aM p _ (aR p _ (lam x)) * (mx (inc h)).M (Y v x)) F =
        ∑ j, aM p _ (aR p _ (f j)) * (mx (inc h)).M (w j) ∧
      ∀ n, eval₂ (inc h).toRingHom lam (CoeffFunctionalPoly Y (ell hF l n) F) = ∑ j, inc h (ell hF l n (w j)) * f j := by
  classical
  choose c hc using fun μ : W →₀ ℕ => hcoef (μ.prod fun x k => lam x ^ k)
  refine ⟨fun j => ∑ μ ∈ (SubstitutedPolynomial Y F).support, aM p _ (aR p _ (c μ j)) * (SubstitutedPolynomial Y F).coeff μ, ?_, fun n => ?_⟩
  · rw [eval_substituted_polynomial Y h lam F]
    simp only [map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [hc μ, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_mul, M_aM]; ring
  · rw [eval_coeffFunctionalPoly Y _ (inc h).toRingHom lam F]
    simp only [ell_sum hF hadd hlin, ell_mul hF hadd hlin, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [hc μ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]; ring
end
end RelativeCoordinateIdentity
end SemistableCompatibility
end
section

open PadicHodge MvPolynomial SemistableCompatibility.SolutionLatticeBasis SemistableCompatibility.RelativeIntegralBasis SemistableCompatibility.SeparatingFunctionals SemistableCompatibility.WeightedPolynomialEvaluation SemistableCompatibility.ApproximateNullstellensatzEstimate SemistableCompatibility.RelativeCoordinateIdentity

namespace SemistableCompatibility
namespace ValuationEstimateZero
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem val_inc {E E' : PadicCoeffField p} (h : E ≤ E') (c : OE E) : ((inc h c : OE E') : Qp p) = (c : Qp p) := rfl

set_option maxHeartbeats 2000000 in
theorem est (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] {V W : Type} [Fintype W] (Y : V → W → AmaxWithCoefficients p (OE E))
    {d : ℕ} {e : Module.Basis (Fin d) ℤ_[p] (OE E)} (hF : BreuilKisin.T.FiniteFlatCoefficientCoordinates p (OE E) e)
    {I : Type} {l : I → AmaxWithCoefficients p ℤ_[p] → ℤ_[p]} (hadd : ∀ j a b, l j (a + b) = l j a + l j b)
    (hlin : ∀ j z a, l j (BreuilKisin.LimitsOfData.zM z * a) = z * l j a)
    {E' : PadicCoeffField p} (h : E ≤ E') [FiniteDimensional ℚ_[p] E'] (lam : W → OE E') {k : ℕ} (F : MvPolynomial V ℤ)
    (hk : (p : AmaxWithCoefficients p (OE E')) ^ k ∣ aeval (fun v => ∑ x, aM p _ (aR p _ (lam x)) * (mx (inc h)).M (Y v x)) F)
    (n : I) : ‖eval (fun w => (lam w : Qp p)) ((CoeffFunctionalPoly Y (ell hF l n) F).map (OE E).val.toRingHom)‖ ≤
      ‖(p : Qp p)‖ ^ k := by
  obtain ⟨r, f, hcoef, -, hsurj, hinj⟩ := rel E E' h
  obtain ⟨w, hw1, hw2⟩ := eval_coeffFunctionalPoly₂ h Y hF hadd hlin hcoef lam F
  rw [hw1] at hk
  have hd : (p : OE E') ^ k ∣ eval₂ (inc h).toRingHom lam (CoeffFunctionalPoly Y (ell hF l n) F) := by
    rw [hw2 n]
    refine Finset.dvd_sum fun j _ => Dvd.dvd.mul_right ?_ _
    have := ell_dvd hF hadd hlin n (prime_pow_dvd_coord_of_dvd_sum h hsurj hinj hk j)
    simpa using map_dvd (inc h) this
  have e1 : eval (fun w => (lam w : Qp p)) ((CoeffFunctionalPoly Y (ell hF l n) F).map (OE E).val.toRingHom) =
      ((eval₂ (inc h).toRingHom lam (CoeffFunctionalPoly Y (ell hF l n) F) : OE E') : Qp p) := by
    rw [eval_map]
    have := eval₂_comp_left (OE E').val.toRingHom (inc h).toRingHom lam (CoeffFunctionalPoly Y (ell hF l n) F)
    exact this.symm
  rw [e1, npQ]
  exact (p_pow_dvd_integers_iff_norm_le E' k _).1 hd

set_option maxHeartbeats 2000000 in
theorem zer (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] {V W : Type} [Fintype W] (Y : V → W → AmaxWithCoefficients p (OE E))
    {d : ℕ} {e : Module.Basis (Fin d) ℤ_[p] (OE E)} (hF : BreuilKisin.T.FiniteFlatCoefficientCoordinates p (OE E) e)
    {I : Type} {l : I → AmaxWithCoefficients p ℤ_[p] → ℤ_[p]} (hadd : ∀ j a b, l j (a + b) = l j a + l j b)
    (hlin : ∀ j z a, l j (BreuilKisin.LimitsOfData.zM z * a) = z * l j a) (hsep : ∀ a, (∀ j, l j a = 0) → a = 0)
    {E' : PadicCoeffField p} (h : E ≤ E') [FiniteDimensional ℚ_[p] E'] (lam : W → OE E') (F : MvPolynomial V ℤ)
    (h0 : ∀ n, eval₂ (inc h).toRingHom lam (CoeffFunctionalPoly Y (ell hF l n) F) = 0) :
    aeval (fun v => ∑ x, aM p _ (aR p _ (lam x)) * (mx (inc h)).M (Y v x)) F = 0 := by
  obtain ⟨r, f, hcoef, hcinj, -, -⟩ := rel E E' h
  obtain ⟨w, hw1, hw2⟩ := eval_coeffFunctionalPoly₂ h Y hF hadd hlin hcoef lam F
  have hz : ∀ n j, ell hF l n (w j) = 0 := fun n => by
    have := hcinj (fun j => ell hF l n (w j)) (by rw [← hw2 n]; exact h0 n)
    exact fun j => congrFun this j
  have hw0 : ∀ j, w j = 0 := fun j => ell_sep hF hsep fun n => hz n j
  rw [hw1]; simp [hw0]
end
end ValuationEstimateZero
end SemistableCompatibility
end
section

open PadicHodge MvPolynomial SemistableCompatibility.SolutionLatticeBasis SemistableCompatibility.SeparatingFunctionals SemistableCompatibility.WeightedPolynomialEvaluation SemistableCompatibility.ApproximateNullstellensatzEstimate SemistableCompatibility.ValuationEstimateZero

namespace SemistableCompatibility
namespace ApproximateNullstellensatz
noncomputable section
variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 2000000 in
theorem nst (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] {V W ι : Type} [Fintype W] [DecidableEq W] [Fintype ι]
    (vgrp : V → ι) (grp : W → ι) (Y : V → W → AmaxWithCoefficients p (OE E)) (hY : ∀ v w, grp w ≠ vgrp v → Y v w = 0)
    (𝓕 : Set (MvPolynomial V ℤ))
    (hhom : ∀ F ∈ 𝓕, ∃ d, IsWeightedHomogeneous (fun v => Finsupp.single (vgrp v) 1) F d)
    (hyp : ∀ k : ℕ, ∃ (E' : PadicCoeffField p) (h : E ≤ E') (lam : W → OE E'), FiniteDimensional ℚ_[p] E' ∧
      (∀ i, ∃ w, grp w = i ∧ ¬ (p : OE E') ∣ lam w) ∧
      ∀ F ∈ 𝓕, (p : AmaxWithCoefficients p (OE E')) ^ k ∣
        aeval (fun v => ∑ x, aM p _ (aR p _ (lam x)) * (mx (inc h)).M (Y v x)) F) :
    ∃ (E' : PadicCoeffField p) (h : E ≤ E') (lam : W → OE E'), FiniteDimensional ℚ_[p] E' ∧
      (∀ i, ∃ w, grp w = i ∧ lam w ≠ 0) ∧
      ∀ F ∈ 𝓕, aeval (fun v => ∑ x, aM p _ (aR p _ (lam x)) * (mx (inc h)).M (Y v x)) F = 0 := by
  classical
  obtain ⟨I, l, hadd, hlin, hsep⟩ := ex_l (p := p)
  obtain ⟨-, d, e, hF⟩ := exists_basis_periodRing_coordinates (p := p) E
  let val : OE E →+* Qp p := (OE E).val.toRingHom
  let Gs : Set (MvPolynomial W (Qp p)) := {G | ∃ F ∈ 𝓕, ∃ n, G = (CoeffFunctionalPoly Y (ell hF l n) F).map val}
  choose E' h lam fd hprim hdiv using hyp
  choose sel hsel hsp using hprim
  obtain ⟨s0, hs0⟩ := Finite.exists_infinite_fiber sel
  have hs0' : (sel ⁻¹' {s0}).Infinite := Set.infinite_coe_iff.1 hs0
  have hp0 : 0 < ‖(p : Qp p)‖ := norm_pos_iff.2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hp1 : ‖(p : Qp p)‖ < 1 := by rw [npQ]; exact norm_p_lt
  have hyp' : ∀ N : ℕ, ∃ q : W → Qp p, (∀ w, ‖q w‖ ≤ 1) ∧ (∀ i, ‖(p : Qp p)‖ < ‖q (s0 i)‖) ∧
      ∀ G ∈ Gs, ‖eval q G‖ ≤ ‖(p : Qp p)‖ ^ N := fun N => by
    obtain ⟨k, hk, hkN⟩ := hs0'.exists_gt N
    have hk' : sel k = s0 := hk
    have := fd k
    refine ⟨fun w => (lam k w : Qp p), fun w => (lam k w).2.2, fun i => ?_, ?_⟩
    · rw [← hk']
      have hnd := hsp k i
      rw [← pow_one ((p : OE (E' k))), p_pow_dvd_integers_iff_norm_le (E' k) 1, pow_one, ← npQ] at hnd
      exact lt_of_not_ge hnd
    · rintro G ⟨F, hF𝓕, n, rfl⟩
      exact (est E Y hF hadd hlin (h k) (lam k) F (hdiv k F hF𝓕) n).trans
        (pow_le_pow_of_le_one hp0.le hp1.le hkN.le)
  obtain ⟨q, hqG, hq0⟩ := approx_null Gs s0 hyp'
  let K := IntermediateField.adjoin ℚ_[p] (Set.range q)
  have : FiniteDimensional ℚ_[p] K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let E'' : PadicCoeffField p := E ⊔ K
  have hE : E ≤ E'' := le_sup_left
  have hqE : ∀ w, q w ∈ E'' := fun w =>
    le_sup_right (a := E) (IntermediateField.subset_adjoin _ _ (Set.mem_range_self w))
  have hS : 0 < 1 + ∑ w, ‖q w‖ := by
    have := Finset.sum_nonneg (fun w (_ : w ∈ Finset.univ) => norm_nonneg (q w)); linarith
  obtain ⟨N0, hN0⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hS) hp1
  have hsc : ∀ w, ‖(p : Qp p) ^ N0 * q w‖ ≤ 1 := fun w => by
    have h1 : ‖q w‖ ≤ 1 + ∑ w, ‖q w‖ := by
      have := Finset.single_le_sum (f := fun w => ‖q w‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ w)
      linarith
    rw [norm_mul, norm_pow]
    calc ‖(p : Qp p)‖ ^ N0 * ‖q w‖ ≤ (1 + ∑ w, ‖q w‖)⁻¹ * (1 + ∑ w, ‖q w‖) :=
          mul_le_mul hN0.le h1 (norm_nonneg _) (inv_pos.2 hS).le
      _ = 1 := inv_mul_cancel₀ hS.ne'
  let lam' : W → OE E'' := fun w => ⟨(p : Qp p) ^ N0 * q w,
    mul_mem (pow_mem (by exact_mod_cast E''.natCast_mem p) N0) (hqE w), hsc w⟩
  refine ⟨E'', hE, lam', inferInstance, fun i => ⟨s0 i, ?_, ?_⟩, fun F hF𝓕 => ?_⟩
  · obtain ⟨k, hk⟩ := hs0'.nonempty
    have hk' : sel k = s0 := hk
    rw [← hk']; exact hsel k i
  · intro h0
    have := congrArg Subtype.val h0
    simp only [lam', ZeroMemClass.coe_zero, mul_eq_zero, pow_eq_zero_iff', Nat.cast_eq_zero] at this
    rcases this with h1 | h1
    · exact (Fact.out : p.Prime).ne_zero h1.1
    · exact hq0 i h1
  · refine zer E Y hF hadd hlin hsep hE lam' F fun n => ?_
    obtain ⟨dF, hdF⟩ := hhom F hF𝓕
    have hG := isWeightedHomogeneous_coeffFunctionalPoly (Y := Y) (ellf := ell hF l n) (vgrp := vgrp) (grp := grp) hY hdF
    set G := CoeffFunctionalPoly Y (ell hF l n) F with hGdef
    have e1 : ((eval₂ (inc hE).toRingHom lam' G : OE E'') : Qp p) =
        eval₂ val (fun w => (fun _ : ι => (p : Qp p) ^ N0) (grp w) * q w) G :=
      eval₂_comp_left (OE E'').val.toRingHom (inc hE).toRingHom lam' G
    have e2 := eval_hom grp val hG (fun _ => (p : Qp p) ^ N0) q
    have e3 : eval₂ val q G = 0 := by
      rw [← eval_map]; exact hqG _ ⟨F, hF𝓕, n, rfl⟩
    rw [e3, mul_zero] at e2
    exact Subtype.ext (e1.trans e2)
end
end ApproximateNullstellensatz
end SemistableCompatibility
end
section

open scoped Topology
open PadicHodge

namespace SemistableCompatibility
namespace OpenSubgroupContinuity
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isOpen_Hn (L : ℕ) : IsOpen (CyclotomicLevelSubgroup₂ p L : Set (Γ p)) := by
  obtain ⟨ζ, hζ⟩ := exists_prim (p := p) L
  have : (CyclotomicLevelSubgroup₂ p L : Set (Γ p)) = MulAction.stabilizer (Γ p) ζ := by
    ext g; exact (fix_iff hζ g).symm
  rw [this]; exact stabilizer_isOpen_of_isIntegral ζ

theorem cont_sub {E : PadicCoeffField p} {σ : Type} [Fintype σ] {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p)))
    (ρ : Γ p → Matrix σ σ (OE E)) (hρ : ContinuousOn ρ H) (L : ℕ) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ U ≤ H ∧
      ∀ g ∈ U, (p : ℤ_[p]) ^ L ∣ chi g - 1 ∧ ∀ s t, (p : OE E) ^ L ∣ ρ g s t - ρ 1 s t := by
  have h1 : (1 : Γ p) ∈ H := H.one_mem
  have hε : 0 < ‖(p : ℂ_[p])‖ ^ L := pow_pos (norm_pos_iff.2 p_ne_zero) L
  have hev : ∀ᶠ g in 𝓝[(H : Set (Γ p))] 1, ∀ s t, dist (ρ g s t) (ρ 1 s t) ≤ ‖(p : ℂ_[p])‖ ^ L := by
    refine Filter.eventually_all.2 fun s => Filter.eventually_all.2 fun t => ?_
    have hm : Continuous (fun M : Matrix σ σ (OE E) => M s t) := Continuous.matrix_elem continuous_id s t
    have hc : ContinuousWithinAt (fun g => ρ g s t) H 1 := hm.continuousAt.comp_continuousWithinAt (hρ 1 h1)
    exact hc.eventually (Metric.closedBall_mem_nhds _ hε)
  obtain ⟨O, hO, hOH⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hev
  obtain ⟨E0, hE0, hE0O⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (Qp p) O).1 hO
  refine ⟨E0.fixingSubgroup ⊓ H ⊓ CyclotomicLevelSubgroup₂ p L, ((IntermediateField.fixingSubgroup_isOpen E0).inter hH).inter
    (isOpen_Hn L), fun g hg => hg.1.2, fun g hg => ⟨?_, fun s t => ?_⟩⟩
  · have := hg.2
    change ‖chi g - 1‖ ≤ (p : ℝ) ^ (-L : ℤ) at this
    have h2 := (PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 this
    rwa [Ideal.mem_span_singleton] at h2
  · have hgO := hOH ⟨hE0O hg.1.1, hg.1.2⟩ s t
    rw [Subtype.dist_eq, dist_eq_norm] at hgO
    exact (p_pow_dvd_integers_iff_norm_le E L _).2 (by simpa using hgO)
end
end OpenSubgroupContinuity
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge SemistableCompatibility.UniformSmallnessBound SemistableCompatibility.ApproximateSolutionFiniteness SemistableCompatibility.ApproximateSolutionLimit SemistableCompatibility.SolutionLatticeBasis SemistableCompatibility.RelativeIntegralBasis SemistableCompatibility.RelativeApproximateDecomposition

namespace SemistableCompatibility
namespace ExactCombination
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E E' : PadicCoeffField p} {σ : Type} [Fintype σ] {H : Subgroup (Γ p)}
  {ρ : Γ p → Matrix σ σ (OE E)} {a : OE E}

theorem exact_eq {y : σ → BmaxPlusWithCoefficients p (OE E)} (hy : ∀ m, IsApproximateSolution H ρ a m y) :
    (∀ g ∈ H, (ρ g).map (BreuilKisin.aB _) *ᵥ (fun t => BreuilKisin.gB _ g (y t)) = y) ∧
      ∀ s, BreuilKisin.fB _ (y s) = BreuilKisin.aB _ a * y s := by
  refine ⟨fun g hg => funext fun s => sub_eq_zero.1 (integral_zero ?_ fun m => (hy m).2.1 g hg s),
    fun s => sub_eq_zero.1 (integral_zero ?_ fun m => (hy m).2.2 s)⟩
  · exact primePowDivisible_sub (primePowDivisible_mulVec _ (fun t => primePowDivisible_galoisAction g ((hy 0).1 t)) s) ((hy 0).1 s)
  · exact primePowDivisible_sub (primePowDivisible_frobenius ((hy 0).1 s)) (primePowDivisible_coeff_mul _ ((hy 0).1 s))

variable (h : E ≤ E') {J : Type} [Fintype J] {y : J → σ → BmaxPlusWithCoefficients p (OE E)}

set_option maxHeartbeats 1000000 in
theorem comb_exact (hy : ∀ j m, IsApproximateSolution H ρ a m (y j)) (lam : J → OE E') :
    (∀ g ∈ H, ((ρ g).map (inc h)).map (BreuilKisin.aB _) *ᵥ
      (fun t => BreuilKisin.gB _ g (∑ j, BreuilKisin.aB _ (lam j) * bx h (y j t))) = fun s => ∑ j, BreuilKisin.aB _ (lam j) * bx h (y j s)) ∧
    ∀ s, BreuilKisin.fB _ (∑ j, BreuilKisin.aB _ (lam j) * bx h (y j s)) =
      BreuilKisin.aB _ (inc h a) * ∑ j, BreuilKisin.aB _ (lam j) * bx h (y j s) := by
  refine ⟨fun g hg => funext fun s => ?_, fun s => ?_⟩
  · have e := fun j => congrFun ((exact_eq (hy j)).1 g hg) s
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at e ⊢
    simp only [map_sum, map_mul, gB_bx_comm, ApproximateSolutionFiniteness.galoisAction_apply_coeff, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← e j, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul, bx_aB_eq_aB_inc]; ring
  · simp only [map_sum, map_mul, fB_bx_comm, frobenius_apply_coeff, (exact_eq (hy _)).2, bx_aB_eq_aB_inc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

set_option maxHeartbeats 1000000 in
theorem comb_ne [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E']
    (hy0 : ∀ j s, IsPowMultipleOfAmax p _ 0 (y j s))
    (hind : ∀ c : J → OE E, (∑ j, fun s => BreuilKisin.aB _ (c j) * y j s) = 0 → c = 0)
    {lam : J → OE E'} (hl : ∃ j, lam j ≠ 0) :
    (fun s => ∑ j, BreuilKisin.aB _ (lam j) * bx h (y j s)) ≠ 0 := by
  intro h0
  obtain ⟨r, f, hcoef, -, hsurj, hinj⟩ := rel E E' h
  choose c hc using fun j => hcoef (lam j)
  have hz : ∀ s, ∑ q, BreuilKisin.aB _ (f q) * bx h (∑ j, BreuilKisin.aB _ (c j q) * y j s) = 0 := fun s => by
    have := congrFun h0 s
    simp only [Pi.zero_apply] at this
    rw [← this]
    simp only [hc, map_sum, map_mul, bx_aB_eq_aB_inc, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun j _ => by ring
  have hint : ∀ s q, IsPowMultipleOfAmax p _ 0 (∑ j, BreuilKisin.aB _ (c j q) * y j s) := fun s q =>
    primePowDivisible_sum _ _ fun j _ => primePowDivisible_coeff_mul _ (hy0 j s)
  have hq : ∀ q, (fun j => c j q) = 0 := fun q => hind _ (funext fun s => by
    rw [Finset.sum_apply]
    exact integral_zero (hint s q) fun m => primePowDivisible_relative_coords h hsurj hinj (hint s ·) (by rw [hz s]; exact primePowDivisible_zero m) q)
  obtain ⟨j, hj⟩ := hl
  exact hj (by rw [hc j]; simp [fun q => congrFun (hq q) j])
end
end ExactCombination
end SemistableCompatibility
end
section

open PadicHodge MvPolynomial SemistableCompatibility.UniformSmallnessBound SemistableCompatibility.ApproximateSolutionLimit SemistableCompatibility.SolutionLatticeBasis

namespace SemistableCompatibility
namespace PolynomialScalingCongruence
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem aeval_scale {V ι S : Type} [Fintype V] [CommRing S] (vgrp : V → ι) {F : MvPolynomial V ℤ}
    {d : ι →₀ ℕ} (hF : IsWeightedHomogeneous (fun v => Finsupp.single (vgrp v) 1) F d) (u : ι → S)
    (x : V → S) : aeval (fun v => u (vgrp v) * x v) F = (d.prod fun i k => u i ^ k) * aeval x F := by
  rw [aeval_def, aeval_def]
  exact WeightedPolynomialEvaluation.eval_hom vgrp _ hF u x

theorem aeval_cong {V R : Type} [CommRing R] (π : R) {K : ℕ} {a b : V → R}
    (h : ∀ v, π ^ K ∣ a v - b v) (F : MvPolynomial V ℤ) : π ^ K ∣ aeval a F - aeval b F := by
  let I : Ideal R := Ideal.span {π ^ K}
  have e : ∀ c : V → R, Ideal.Quotient.mk I (aeval c F) = aeval (fun v => Ideal.Quotient.mk I (c v)) F :=
    fun c => by
      have := congrArg (fun φ : MvPolynomial V ℤ →ₐ[ℤ] R ⧸ I => φ F)
        (comp_aeval (R := ℤ) c (Ideal.Quotient.mkₐ ℤ I))
      simpa using this
  have h2 : (fun v => Ideal.Quotient.mk I (a v)) = fun v => Ideal.Quotient.mk I (b v) :=
    funext fun v => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (h v))
  have h3 : Ideal.Quotient.mk I (aeval a F) = Ideal.Quotient.mk I (aeval b F) := by rw [e, e, h2]
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h3)

theorem aeval_hom {V R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (a : V → R)
    (F : MvPolynomial V ℤ) : φ (aeval a F) = aeval (fun v => φ (a v)) F := by
  have := congrArg (fun ψ : MvPolynomial V ℤ →ₐ[ℤ] S => ψ F) (comp_aeval (R := ℤ) a φ.toIntAlgHom)
  simpa using this

theorem prim {σ : Type} [Fintype σ] {x : σ → BmaxPlusWithCoefficients p A} (hx : x ≠ 0) :
    ∃ u : (BmaxPlusWithCoefficients p A)ˣ, (∃ a b : ℕ, (u : BmaxPlusWithCoefficients p A) * (p : BmaxPlusWithCoefficients p A) ^ a = (p : BmaxPlusWithCoefficients p A) ^ b) ∧
      (∀ s, IsPowMultipleOfAmax p A 0 (u * x s)) ∧ ¬ ∀ s, IsPowMultipleOfAmax p A 1 (u * x s) := by
  classical
  choose n z hz using fun s => exists_p_pow_mul_eq_mB (x s)
  set c := Finset.univ.sup n
  have hc : ∀ s, IsPowMultipleOfAmax p A 0 ((p : BmaxPlusWithCoefficients p A) ^ c * x s) := fun s => by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := n) (Finset.mem_univ s))
    refine ⟨(p : AmaxWithCoefficients p A) ^ k * z s, ?_⟩
    rw [show c = n s + k from hk, pow_add, map_mul, map_pow, map_natCast, mul_comm ((p : BmaxPlusWithCoefficients p A) ^ n s),
      mul_assoc, hz s]; ring
  have hex : ∃ k, ¬ ∀ s, IsPowMultipleOfAmax p A (k + 1) ((p : BmaxPlusWithCoefficients p A) ^ c * x s) := by
    by_contra hne
    simp only [not_exists, not_not] at hne
    apply hx; funext s
    have h0 := integral_zero (hc s) fun k => by
      cases k with
      | zero => exact hc s
      | succ k => exact hne k s
    exact ((isUnit_p_bmaxPlusWithCoefficients (p := p) (A := A)).pow c).mul_right_eq_zero.1 h0
  set K := Nat.find hex
  have hK : ∀ s, IsPowMultipleOfAmax p A K ((p : BmaxPlusWithCoefficients p A) ^ c * x s) := by
    rcases hK0 : K with _ | K'
    · exact hc
    · have := Nat.find_min hex (show K' < K by omega)
      simpa using this
  obtain ⟨v, hv⟩ := (isUnit_p_bmaxPlusWithCoefficients (p := p) (A := A)).pow K
  obtain ⟨w, hw⟩ := (isUnit_p_bmaxPlusWithCoefficients (p := p) (A := A)).pow c
  refine ⟨v⁻¹ * w, ⟨K, c, by rw [← hv, ← hw, Units.val_mul, mul_comm, ← mul_assoc, Units.mul_inv, one_mul]⟩,
    fun s => ?_, fun h => Nat.find_spec hex fun s => ?_⟩
  · refine primePowDivisible_of_prime_pow_mul (j := K) ?_
    rw [zero_add, ← hv, Units.val_mul, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, hw]
    exact hK s
  · have := primePowDivisible_prime_pow_mul K (h s)
    rwa [show 1 + K = K + 1 by ring, ← hv, Units.val_mul, ← mul_assoc, ← mul_assoc,
      Units.mul_inv, one_mul, hw] at this

theorem unit_fix {u : BmaxPlusWithCoefficients p A} {a b : ℕ} (hu : u * (p : BmaxPlusWithCoefficients p A) ^ a = (p : BmaxPlusWithCoefficients p A) ^ b) (g : Γ p) :
    BreuilKisin.gB A g u = u ∧ BreuilKisin.fB A u = u := by
  have hp := (isUnit_p_bmaxPlusWithCoefficients (p := p) (A := A)).pow a
  constructor
  · refine hp.mul_right_cancel ?_
    have := congrArg (BreuilKisin.gB A g) hu
    rw [map_mul, map_pow, map_pow, map_natCast] at this
    rw [this, hu]
  · refine hp.mul_right_cancel ?_
    have := congrArg (BreuilKisin.fB A) hu
    rw [map_mul, map_pow, map_pow, map_natCast] at this
    rw [this, hu]
end
end PolynomialScalingCongruence
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge SemistableCompatibility.UniformSmallnessBound SemistableCompatibility.ApproximateSolutionFiniteness

namespace SemistableCompatibility
namespace RestrictionScalingPeriods
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {σ : Type} [Fintype σ]

theorem res_rho {ρ ρ' : Matrix σ σ A} {g : Γ p} {m : ℕ} (hρ : ∀ s t, (p : A) ^ m ∣ ρ' s t - ρ s t)
    {x : σ → BmaxPlusWithCoefficients p A} (hx0 : ∀ s, IsPowMultipleOfAmax p A 0 (x s))
    (hex : ρ'.map (BreuilKisin.aB A) *ᵥ (fun s => BreuilKisin.gB A g (x s)) = x) (s : σ) :
    IsPowMultipleOfAmax p A m ((ρ.map (BreuilKisin.aB A) *ᵥ fun t => BreuilKisin.gB A g (x t)) s - x s) := by
  have hxs := (congrFun hex s).symm
  have e : (ρ.map (BreuilKisin.aB A) *ᵥ fun t => BreuilKisin.gB A g (x t)) s - x s =
      ∑ t, BreuilKisin.aB A (ρ s t - ρ' s t) * BreuilKisin.gB A g (x t) := by
    calc (ρ.map (BreuilKisin.aB A) *ᵥ fun t => BreuilKisin.gB A g (x t)) s - x s =
        (ρ.map (BreuilKisin.aB A) *ᵥ fun t => BreuilKisin.gB A g (x t)) s - (ρ'.map (BreuilKisin.aB A) *ᵥ fun s => BreuilKisin.gB A g (x s)) s := by
          rw [← hxs]
      _ = _ := by
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
  rw [e]
  exact primePowDivisible_sum _ _ fun t _ => primePowDivisible_coeff_mul_of_dvd ((dvd_sub_comm).1 (hρ s t)) (primePowDivisible_galoisAction g (hx0 t))

theorem res_phi {a a' : A} {m : ℕ} (ha : (p : A) ^ m ∣ a' - a) {x : BmaxPlusWithCoefficients p A} (hx0 : IsPowMultipleOfAmax p A 0 x)
    (hex : BreuilKisin.fB A x = BreuilKisin.aB A a' * x) : IsPowMultipleOfAmax p A m (BreuilKisin.fB A x - BreuilKisin.aB A a * x) := by
  rw [hex, ← sub_mul, ← map_sub]; exact primePowDivisible_coeff_mul_of_dvd ha hx0

theorem scale_exact {ρ' : Matrix σ σ A} {g : Γ p} {x : σ → BmaxPlusWithCoefficients p A} {u : BmaxPlusWithCoefficients p A} (hu : BreuilKisin.gB A g u = u)
    (hex : ρ'.map (BreuilKisin.aB A) *ᵥ (fun s => BreuilKisin.gB A g (x s)) = x) :
    ρ'.map (BreuilKisin.aB A) *ᵥ (fun s => BreuilKisin.gB A g (u * x s)) = fun s => u * x s := by
  funext s
  have := congrFun hex s
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_mul, hu] at this ⊢
  rw [← this, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem scale_phi {a' : A} {x u : BmaxPlusWithCoefficients p A} (hu : BreuilKisin.fB A u = u) (hex : BreuilKisin.fB A x = BreuilKisin.aB A a' * x) :
    BreuilKisin.fB A (u * x) = BreuilKisin.aB A a' * (u * x) := by
  rw [map_mul, hu, hex]; ring
end
end RestrictionScalingPeriods
end SemistableCompatibility
end
section

open PadicHodge

namespace SemistableCompatibility
namespace PeriodSumDecomposition
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {ι : Type} [DecidableEq ι] {σ J : ι → Type}

def BlockCoeffMatrix (Yint : ∀ i, J i → σ i → AmaxWithCoefficients p (OE E)) (v : Σ i, σ i) (w : Σ i, J i) : AmaxWithCoefficients p (OE E) :=
  if h : w.1 = v.1 then Yint v.1 (h ▸ w.2) v.2 else 0

theorem Yd_eq_zero_of_fst_ne (Yint : ∀ i, J i → σ i → AmaxWithCoefficients p (OE E)) (v : Σ i, σ i) (w : Σ i, J i) (h : w.1 ≠ v.1) :
    BlockCoeffMatrix Yint v w = 0 := by unfold BlockCoeffMatrix; exact dif_neg h

theorem sumY [Fintype ι] [∀ i, Fintype (J i)] {E'' : PadicCoeffField p} (h : E ≤ E'') (Yint : ∀ i, J i → σ i → AmaxWithCoefficients p (OE E))
    (lam : (Σ i, J i) → OE E'') (i : ι) (s : σ i) :
    ∑ w, aM p _ (aR p _ (lam w)) * (mx (inc h)).M (BlockCoeffMatrix Yint ⟨i, s⟩ w) =
      ∑ j : J i, aM p _ (aR p _ (lam ⟨i, j⟩)) * (mx (inc h)).M (Yint i j s) := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun j _ => by simp [BlockCoeffMatrix]
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun j _ => by rw [Yd_eq_zero_of_fst_ne Yint _ _ hi', map_zero, mul_zero]
  · intro h'; exact absurd (Finset.mem_univ i) h'

theorem mB_sum_eq_sum_aB_mul_bx {E'' : PadicCoeffField p} (h : E ≤ E'') {J' : Type} [Fintype J'] (lam : J' → OE E'')
    (Z : J' → AmaxWithCoefficients p (OE E)) :
    mB p _ (∑ j, aM p _ (aR p _ (lam j)) * (mx (inc h)).M (Z j)) =
      ∑ j, BreuilKisin.aB _ (lam j) * RelativeApproximateDecomposition.bx h (mB p _ (Z j)) := by
  simp only [map_sum, map_mul, RelativeApproximateDecomposition.bx_mB_eq_mB_mx]; rfl
end
end PeriodSumDecomposition
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge MvPolynomial SemistableCompatibility.UniformSmallnessBound SemistableCompatibility.ApproximateSolutionFiniteness SemistableCompatibility.SolutionLatticeBasis SemistableCompatibility.RelativeApproximateDecomposition

namespace SemistableCompatibility
namespace ApproximatePeriodHypothesis
noncomputable section
variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 4000000 in
theorem hypothesis_of_approximatePeriods (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] {H : Subgroup (Γ p)} {ι : Type} [Fintype ι]
    [DecidableEq ι] {σ : ι → Type} [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)]
    {ρ : ∀ i, Γ p → Matrix (σ i) (σ i) (OE E)} {a : ι → OE E} {𝓕 : Set (MvPolynomial (Σ i, σ i) ℤ)}
    (hhom : ∀ F ∈ 𝓕, ∃ d, IsWeightedHomogeneous (fun v : Σ i, σ i => Finsupp.single v.1 1) F d)
    {J : ι → Type} [∀ i, Fintype (J i)] (y : ∀ i, J i → σ i → BmaxPlusWithCoefficients p (OE E))
    (hyL : ∀ i j m, IsApproximateSolution H (ρ i) (a i) m (y i j)) (Yint : ∀ i, J i → σ i → AmaxWithCoefficients p (OE E))
    (hYint : ∀ i j s, y i j s = mB p _ (Yint i j s)) (mk : ι → ℕ → ℕ)
    (hmk : ∀ i k, ∀ (E' : PadicCoeffField p) (h : E ≤ E'), FiniteDimensional ℚ_[p] E' → ∀ x : σ i → BmaxPlusWithCoefficients p (OE E'),
      (∀ s, IsPowMultipleOfAmax p _ 0 (x s)) →
      (∀ g ∈ H, ∀ s, IsPowMultipleOfAmax p _ (mk i k) ((((ρ i g).map (inc h)).map (BreuilKisin.aB _) *ᵥ
        fun t => BreuilKisin.gB _ g (x t)) s - x s)) →
      (∀ s, IsPowMultipleOfAmax p _ (mk i k) (BreuilKisin.fB _ (x s) - BreuilKisin.aB _ (inc h (a i)) * x s)) →
      ∃ lam : J i → OE E', ∀ s, IsPowMultipleOfAmax p _ k (x s - ∑ j, BreuilKisin.aB _ (lam j) * bx h (y i j s)))
    (hyp : ∀ m : ℕ, ∃ (E' : PadicCoeffField p) (h : E ≤ E') (ρ' : ∀ i, Γ p → Matrix (σ i) (σ i) (OE E')) (a' : ι → OE E')
      (x : ∀ i, σ i → BmaxPlusWithCoefficients p (OE E')), FiniteDimensional ℚ_[p] E' ∧
      (∀ i, ∀ g ∈ H, ∀ s t, (p : OE E') ^ m ∣ ρ' i g s t - inc h (ρ i g s t)) ∧
      (∀ i, (p : OE E') ^ m ∣ a' i - inc h (a i)) ∧ (∀ i, x i ≠ 0) ∧
      (∀ i, ∀ g ∈ H, (ρ' i g).map (BreuilKisin.aB _) *ᵥ (fun s => BreuilKisin.gB _ g (x i s)) = x i) ∧
      (∀ i s, BreuilKisin.fB _ (x i s) = BreuilKisin.aB _ (a' i) * x i s) ∧
      ∀ F ∈ 𝓕, MvPolynomial.aeval (fun v : Σ i, σ i => x v.1 v.2) F = 0) (k : ℕ) :
    ∃ (E' : PadicCoeffField p) (h : E ≤ E') (lam : (Σ i, J i) → OE E'), FiniteDimensional ℚ_[p] E' ∧
      (∀ i, ∃ w : Σ i, J i, w.1 = i ∧ ¬ (p : OE E') ∣ lam w) ∧
      ∀ F ∈ 𝓕, (p : AmaxWithCoefficients p (OE E')) ^ k ∣
        aeval (fun v => ∑ w, aM p _ (aR p _ (lam w)) * (mx (inc h)).M (PeriodSumDecomposition.BlockCoeffMatrix Yint v w)) F := by
  classical
  set M := Finset.univ.sup fun i => mk i (k + 1) with hM
  have hm : ∀ i, mk i (k + 1) ≤ M := fun i => Finset.le_sup (f := fun i => mk i (k + 1)) (Finset.mem_univ i)
  obtain ⟨E', h, ρ', a', x, fd', hρ', ha', hx0, hxρ, hxφ, hxF⟩ := hyp M
  choose u hu hu0 hu1 using fun i => PolynomialScalingCongruence.prim (hx0 i)
  have hfix : ∀ i g, BreuilKisin.gB _ g (u i : BmaxPlusWithCoefficients p (OE E')) = u i ∧ BreuilKisin.fB _ (u i : BmaxPlusWithCoefficients p (OE E')) = u i :=
    fun i g => by obtain ⟨a0, b0, hab⟩ := hu i; exact PolynomialScalingCongruence.unit_fix hab g
  let x' : ∀ i, σ i → BmaxPlusWithCoefficients p (OE E') := fun i s => u i * x i s
  have hlam : ∀ i, ∃ lam : J i → OE E', ∀ s, IsPowMultipleOfAmax p _ (k + 1) (x' i s - ∑ j, BreuilKisin.aB _ (lam j) * bx h (y i j s)) :=
    fun i => hmk i (k + 1) E' h fd' (x' i) (hu0 i)
      (fun g hg s => primePowDivisible_mono (RestrictionScalingPeriods.res_rho (fun s t => hρ' i g hg s t) (hu0 i)
        (RestrictionScalingPeriods.scale_exact (hfix i g).1 (hxρ i g hg)) s) (hm i))
      (fun s => primePowDivisible_mono (RestrictionScalingPeriods.res_phi (ha' i) (hu0 i s)
        (RestrictionScalingPeriods.scale_phi (hfix i 1).2 (hxφ i s))) (hm i))
  choose lam hlam using hlam
  refine ⟨E', h, fun w => lam w.1 w.2, fd', fun i => ?_, fun F hF => ?_⟩
  · by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    apply hu1 i
    intro s
    have h2 : IsPowMultipleOfAmax p _ 1 (∑ j, BreuilKisin.aB _ (lam i j) * bx h (y i j s)) :=
      primePowDivisible_sum _ _ fun j _ => primePowDivisible_coeff_mul_of_dvd (by rw [pow_one]; exact hcon ⟨i, j⟩ rfl)
        (primePowDivisible_baseChange h ((hyL i j 0).1 s))
    have := primePowDivisible_add (primePowDivisible_mono (hlam i s) (by omega)) h2
    rwa [sub_add_cancel] at this
  · let b : (Σ i, σ i) → AmaxWithCoefficients p (OE E') := fun v =>
      ∑ j, aM p _ (aR p _ (lam v.1 j)) * (mx (inc h)).M (Yint v.1 j v.2)
    have hfun : (fun v => ∑ w : Σ i, J i, aM p _ (aR p _ (lam w.1 w.2)) *
        (mx (inc h)).M (PeriodSumDecomposition.BlockCoeffMatrix Yint v w)) = b :=
      funext fun v => PeriodSumDecomposition.sumY h Yint (fun w => lam w.1 w.2) v.1 v.2
    rw [hfun]
    choose zx hzx using fun v : Σ i, σ i => hu0 v.1 v.2
    simp only [pow_zero, one_mul] at hzx
    have hb : ∀ v, mB p _ (b v) = ∑ j, BreuilKisin.aB _ (lam v.1 j) * bx h (y v.1 j v.2) := fun v => by
      simp only [b, PeriodSumDecomposition.mB_sum_eq_sum_aB_mul_bx, hYint]
    have h3 : ∀ v, (p : AmaxWithCoefficients p (OE E')) ^ (k + 1) ∣ zx v - b v := fun v => by
      have := hlam v.1 v.2
      rw [show x' v.1 v.2 = mB p _ (zx v) from hzx v, ← hb v] at this
      exact (ApproximateSolutionLimit.primePowDivisible_sub_iff_dvd _ _).1 this
    have h4 := PolynomialScalingCongruence.aeval_cong (p : AmaxWithCoefficients p (OE E')) h3 F
    have h5 : aeval zx F = 0 := by
      obtain ⟨d, hd⟩ := hhom F hF
      refine amax_to_bmaxPlus_injective ?_
      rw [PolynomialScalingCongruence.aeval_hom, map_zero]
      have e1 : (fun v : Σ i, σ i => mB p _ (zx v)) = fun v => (u v.1 : BmaxPlusWithCoefficients p (OE E')) * x v.1 v.2 :=
        funext fun v => (hzx v).symm
      rw [e1, PolynomialScalingCongruence.aeval_scale Sigma.fst hd (fun i => (u i : BmaxPlusWithCoefficients p (OE E'))) (fun v => x v.1 v.2),
        hxF F hF, mul_zero]
    rw [h5, zero_sub, dvd_neg] at h4
    exact (pow_dvd_pow _ (Nat.le_succ k)).trans h4
end
end ApproximatePeriodHypothesis

variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 4000000 in
theorem integralPeriodLimit_holds : T.IntegralPeriodLimit p := by
  intro E H ι _ σ _ _ ρ a 𝓕 fdE hH ha _ hcont hhom hyp
  classical
  have h1 : (1 : Γ p) ∈ H := H.one_mem
  have hc : ∀ i L, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ U ≤ H ∧
      ∀ g ∈ U, (p : ℤ_[p]) ^ L ∣ chi g - 1 ∧ ∀ s t, (p : OE E) ^ L ∣ ρ i g s t - ρ i 1 s t :=
    fun i L => OpenSubgroupContinuity.cont_sub hH (ρ i) (hcont i) L
  choose J fJ y hyL hspan hind using fun i => SolutionLatticeBasis.basis_L E h1 (ρ i) (ha i) (hc i)
  letI : ∀ i, Fintype (J i) := fJ
  choose Yint hYint using fun i j s => (hyL i j 0).1 s
  simp only [pow_zero, one_mul] at hYint
  choose mk hmk using fun i k => NearSolutionLattice.near_L E h1 (ρ i) (ha i) (hc i) (y i) (hspan i) k
  obtain ⟨E'', h'', lam, fd'', hne, hzero⟩ := ApproximateNullstellensatz.nst E (V := Σ i, σ i) (W := Σ i, J i)
    Sigma.fst Sigma.fst (PeriodSumDecomposition.BlockCoeffMatrix Yint) (fun v w hw => PeriodSumDecomposition.Yd_eq_zero_of_fst_ne Yint v w hw) 𝓕 hhom
    (ApproximatePeriodHypothesis.hypothesis_of_approximatePeriods E hhom y hyL Yint hYint mk hmk hyp)
  refine ⟨E'', h'', fun i s => ∑ j, BreuilKisin.aB _ (lam ⟨i, j⟩) * bx h'' (y i j s), fd'', fun i => ?_,
    fun i g hg => (ExactCombination.comb_exact h'' (hyL i) (fun j => lam ⟨i, j⟩)).1 g hg,
    fun i s => (ExactCombination.comb_exact h'' (hyL i) (fun j => lam ⟨i, j⟩)).2 s, fun F hF => ?_⟩
  · obtain ⟨⟨i', j⟩, hi', hl⟩ := hne i
    simp only at hi'
    subst hi'
    exact ExactCombination.comb_ne h'' (fun j s => (hyL i' j 0).1 s) (hind i') ⟨j, hl⟩
  · have e : (fun v : Σ i, σ i => ∑ j, BreuilKisin.aB _ (lam ⟨v.1, j⟩) * bx h'' (y v.1 j v.2)) = fun v =>
        mB p _ (∑ w : Σ i, J i, aM p _ (aR p _ (lam w)) * (mx (inc h'')).M (PeriodSumDecomposition.BlockCoeffMatrix Yint v w)) :=
      funext fun v => by
        rw [PeriodSumDecomposition.sumY h'' Yint lam v.1 v.2, PeriodSumDecomposition.mB_sum_eq_sum_aB_mul_bx]; simp only [hYint]
    rw [e, ← PolynomialScalingCongruence.aeval_hom, hzero F hF, map_zero]
end SemistableCompatibility
end
