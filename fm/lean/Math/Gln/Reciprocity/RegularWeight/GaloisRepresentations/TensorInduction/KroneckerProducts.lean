import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.TransportAtP
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.SymmetricPowerMatrix
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.FrobeniusFlagSummand
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.UnramifiedWeilDeligne
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.RepeatedBlocks
section

open scoped Matrix
open PadicHodge
open DeRhamReciprocity DeRhamReciprocity.F

noncomputable section
namespace SemistableCompatibility
namespace IteratedKroneckerRank

def dimR : (s : ℕ) → (Fin (s + 1) → ℕ) → ℕ
  | 0, m => m 0
  | s + 1, m => m 0 * dimR s (Fin.tail m)

def eR : (s : ℕ) → (m : Fin (s + 1) → ℕ) → Fin (dimR s m) ≃ ∀ t, Fin (m t)
  | 0, m => { toFun := fun u t => Fin.cases (motive := fun t => Fin (m t)) u (fun i => i.elim0) t
              invFun := fun f => f 0
              left_inv := fun _ => rfl
              right_inv := fun _ => funext fun t => Fin.cases rfl (fun i => i.elim0) t }
  | s + 1, m => finProdFinEquiv.symm.trans
      (((Equiv.refl _).prodCongr (eR s (Fin.tail m))).trans (Fin.consEquiv fun t => Fin (m t)))

def PTr {R : Type} [CommRing R] : (s : ℕ) → {m : Fin (s + 1) → ℕ} →
    (∀ t, Matrix (Fin (m t)) (Fin (m t)) R) → Matrix (Fin (dimR s m)) (Fin (dimR s m)) R
  | 0, _, A => A 0
  | s + 1, _, A => reindexedKronecker₂ (A 0) (PTr s (fun t => A t.succ))

theorem tensorIndexEquiv_zero {s : ℕ} {m : Fin (s + 2) → ℕ} (u : Fin (dimR (s + 1) m)) :
    eR (s + 1) m u 0 = (finProdFinEquiv.symm u).1 := rfl

theorem eR_succ_eq_eR_tail {s : ℕ} {m : Fin (s + 2) → ℕ} (u : Fin (dimR (s + 1) m)) (t : Fin (s + 1)) :
    eR (s + 1) m u t.succ = eR s (Fin.tail m) (finProdFinEquiv.symm u).2 t := rfl

theorem iteratedKronecker_apply {R : Type} [CommRing R] : ∀ (s : ℕ) {m : Fin (s + 1) → ℕ}
    (A : ∀ t, Matrix (Fin (m t)) (Fin (m t)) R) (u v : Fin (dimR s m)),
    PTr s A u v = ∏ t, A t (eR s m u t) (eR s m v t)
  | 0, m, A, u, v => by simp [PTr]; rfl
  | s + 1, m, A, u, v => by
    rw [Fin.prod_univ_succ]
    exact congrArg (A 0 _ _ * ·) (iteratedKronecker_apply s (m := Fin.tail m) (fun t => A t.succ) _ _)

variable {p : ℕ} [Fact p.Prime]

def ptL : (s : ℕ) → {m : Fin (s + 1) → ℕ} → (∀ t, LRep p (m t)) → LRep p (dimR s m)
  | 0, _, S => S 0
  | s + 1, m, S => fun γ => KroneckerProductRank.kroneckerUnit (S 0 γ) (ptL s (m := Fin.tail m) (fun t => S t.succ) γ)

theorem iteratedTensorRep_val : ∀ (s : ℕ) {m : Fin (s + 1) → ℕ} (S : ∀ t, LRep p (m t)) (γ : Γ p),
    (ptL s S γ).val = PTr s (fun t => (S t γ).val)
  | 0, _, _, _ => rfl
  | s + 1, m, S, γ => by
    exact congrArg (reindexedKronecker₂ (S 0 γ).val) (iteratedTensorRep_val s (m := Fin.tail m) (fun t => S t.succ) γ)

def JT : (s : ℕ) → {m : Fin (s + 1) → ℕ} → (∀ t, Matrix (Fin (m t)) (Fin (m t)) ℤ) →
    Matrix (Fin (dimR s m)) (Fin (dimR s m)) ℤ
  | 0, _, J => J 0
  | s + 1, m, J => reindexedKronecker₂ (J 0) 1 + reindexedKronecker₂ 1 (JT s (m := Fin.tail m) fun t => J t.succ)

theorem weilDeligne_iteratedTensorRep (hW : T.WeilDeligneLaws p) : ∀ (s : ℕ) {m : Fin (s + 1) → ℕ} (H : Subgroup (Γ p)) (S : ∀ t, LRep p (m t))
    (r : ∀ t, Γ p → Matrix (Fin (m t)) (Fin (m t)) (Qp p)) (J : ∀ t, Matrix (Fin (m t)) (Fin (m t)) ℤ),
    (∀ t, IsWeilDeligneRepOf H (S t) (r t) ((J t).map (Int.castRingHom _))) →
    IsWeilDeligneRepOf H (ptL s S) (fun γ => PTr s (fun t => r t γ)) ((JT s J).map (Int.castRingHom _))
  | 0, _, _, _, _, _, h => h 0
  | s + 1, m, H, S, r, J, h => by
    have ih := weilDeligne_iteratedTensorRep hW s (m := Fin.tail m) H (fun t => S t.succ) (fun t => r t.succ) (fun t => J t.succ)
      (fun t => h t.succ)
    have := hW.tens _ _ H (S 0) (ptL s (m := Fin.tail m) (fun t => S t.succ)) (ptL (s + 1) S) _ _ _ _
      (fun g _ => rfl) (h 0) ih
    have e : (reindexedKronecker₂ (J 0) 1 + reindexedKronecker₂ 1 (JT s (m := Fin.tail m) fun t => J t.succ)).map (Int.castRingHom (Qp p)) =
        reindexedKronecker₂ ((J 0).map (Int.castRingHom (Qp p))) 1 +
          reindexedKronecker₂ 1 ((JT s (m := Fin.tail m) fun t => J t.succ).map (Int.castRingHom (Qp p))) := by
      rw [Matrix.map_add _ (map_add _), KroneckerProductRank.kronecker_map, KroneckerProductRank.kronecker_map, Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.map_one _ (map_zero _) (map_one _)]
    have e1 : (fun γ => PTr (s + 1) (fun t => r t γ)) =
        fun γ => reindexedKronecker₂ (r 0 γ) (PTr s (m := Fin.tail m) fun t => r t.succ γ) := rfl
    have e2 : JT (s + 1) J = reindexedKronecker₂ (J 0) 1 + reindexedKronecker₂ 1 (JT s (m := Fin.tail m) fun t => J t.succ) := rfl
    rw [e1, e2]; exact (congrArg (IsWeilDeligneRepOf H (ptL (s + 1) S) _) e).mpr this

theorem iteratedKronecker_one {R : Type} [CommRing R] : ∀ (s : ℕ) {m : Fin (s + 1) → ℕ},
    PTr s (fun t => (1 : Matrix (Fin (m t)) (Fin (m t)) R)) = 1
  | 0, _ => rfl
  | s + 1, m => by
    have e : PTr (s + 1) (fun t => (1 : Matrix (Fin (m t)) (Fin (m t)) R)) =
        reindexedKronecker₂ 1 (PTr s (m := Fin.tail m) fun t => (1 : Matrix (Fin (m t.succ)) (Fin (m t.succ)) R)) := rfl
    rw [e]; exact (congrArg (reindexedKronecker₂ 1) (iteratedKronecker_one s (m := Fin.tail m))).trans KroneckerProductRank.kronecker_one_one

theorem semistable_tensorProduct_of_trivial_on_inertia (hW : T.WeilDeligneLaws p) (s : ℕ) {m : Fin (s + 1) → ℕ} (H : Subgroup (Γ p)) (S : ∀ t, LRep p (m t))
    (r : ∀ t, Γ p → Matrix (Fin (m t)) (Fin (m t)) (Qp p)) (J : ∀ t, Matrix (Fin (m t)) (Fin (m t)) ℤ)
    (h : ∀ t, IsWeilDeligneRepOf H (S t) (r t) ((J t).map (Int.castRingHom _)))
    (hr : ∀ t, ∀ g ∈ H, Deg g 0 0 → r t g = 1) : SSt H (ptL s S) := by
  refine hW.sst _ H _ _ _ (weilDeligne_iteratedTensorRep hW s H S r J h) fun g hg hd => ?_
  have e : (fun t => r t g) = fun t => 1 := funext fun t => hr t g hg hd
  show PTr s (fun t => r t g) = 1
  rw [e]; exact iteratedKronecker_one s

theorem pure_zeroMonodromy_iteratedTensorRep (hP : T.PurityLaws p) (ι : Qp p ≃+* ℂ) : ∀ (s : ℕ) {m : Fin (s + 1) → ℕ} (H : Subgroup (Γ p))
    (S : ∀ t, LRep p (m t)) (w : Fin (s + 1) → ℤ), (∀ t, IsWeilDelignePureZeroMonodromy ι (w t) H (S t)) →
    IsWeilDelignePureZeroMonodromy ι (∑ t, w t) H (ptL s S)
  | 0, _, _, _, _, h => by rw [Fin.sum_univ_one]; exact h 0
  | s + 1, m, H, S, w, h => by
    have ih := pure_zeroMonodromy_iteratedTensorRep hP ι s (m := Fin.tail m) H (fun t => S t.succ) (fun t => w t.succ) (fun t => h t.succ)
    rw [Fin.sum_univ_succ]
    exact (hP.tens ι (w 0) _ _ _ H (S 0) (ptL s (m := Fin.tail m) fun t => S t.succ) (ptL (s + 1) S)
      (fun g _ => rfl)).2.2 (h 0) ih

theorem pure_iteratedTensorRep (hP : T.PurityLaws p) (ι : Qp p ≃+* ℂ) : ∀ (s : ℕ) {m : Fin (s + 1) → ℕ} (H : Subgroup (Γ p))
    (S : ∀ t, LRep p (m t)) (w : Fin (s + 1) → ℤ) (t₀ : Fin (s + 1)), IsWeilDelignePure ι (w t₀) H (S t₀) →
    (∀ t, t ≠ t₀ → IsWeilDelignePureZeroMonodromy ι (w t) H (S t)) → IsWeilDelignePure ι (∑ t, w t) H (ptL s S)
  | 0, _, _, _, _, t₀, h₀, _ => by
    obtain rfl : t₀ = 0 := Fin.fin_one_eq_zero t₀
    rw [Fin.sum_univ_one]; exact h₀
  | s + 1, m, H, S, w, t₀, h₀, h => by
    rw [Fin.sum_univ_succ]
    have ten := hP.tens ι (w 0) (∑ t : Fin (s + 1), w t.succ) _ _ H (S 0)
      (ptL s (m := Fin.tail m) fun t => S t.succ) (ptL (s + 1) S) (fun g _ => rfl)
    refine Fin.cases (motive := fun t₀ => IsWeilDelignePure ι (w t₀) H (S t₀) → (∀ t, t ≠ t₀ → IsWeilDelignePureZeroMonodromy ι (w t) H (S t)) →
      IsWeilDelignePure ι (w 0 + ∑ t : Fin (s + 1), w t.succ) H (ptL (s + 1) S)) ?_ ?_ t₀ h₀ h
    · intro h₀ h
      exact ten.1 h₀ (pure_zeroMonodromy_iteratedTensorRep hP ι s (m := Fin.tail m) H _ _ fun t => h t.succ (Fin.succ_ne_zero t))
    · intro u h₀ h
      exact ten.2.1 (h 0 (Fin.succ_ne_zero u).symm)
        (pure_iteratedTensorRep hP ι s (m := Fin.tail m) H (fun t => S t.succ) (fun t => w t.succ) u h₀
          fun t ht => h t.succ fun e => ht (Fin.succ_injective _ e))

def HTm : (s : ℕ) → (Fin (s + 1) → Multiset ℤ) → Multiset ℤ
  | 0, M => M 0
  | s + 1, M => PolarisedDeformation.multisetSumset (M 0) (HTm s fun t => M t.succ)

theorem deRham_hodgeTate_iteratedTensorRep (hL : PadicHodge.T.HodgeTateDeRhamProperties p) : ∀ (s : ℕ) {m : Fin (s + 1) → ℕ} (H : Subgroup (Γ p))
    (S : ∀ t, LRep p (m t)) (γ : Γ p) (M : Fin (s + 1) → Multiset ℤ),
    (∀ t, DeR H (S t) ∧ HasHT H (S t) γ (M t)) → DeR H (ptL s S) ∧ HasHT H (ptL s S) γ (HTm s M)
  | 0, _, _, _, _, _, h => h 0
  | s + 1, m, H, S, γ, M, h => by
    obtain ⟨d', h'⟩ := deRham_hodgeTate_iteratedTensorRep hL s (m := Fin.tail m) H (fun t => S t.succ) γ (fun t => M t.succ) fun t => h t.succ
    have ten := hL.tens _ _ H (S 0) (ptL s (m := Fin.tail m) fun t => S t.succ) (ptL (s + 1) S) (fun g _ => rfl)
    exact ⟨ten.2.1 (h 0).1 d', (ten.2.2 (hL.hodgeTateOfDeRham _ _ _ (h 0).1) (hL.hodgeTateOfDeRham _ _ _ d')).2 γ _ _ (h 0).2 h'⟩

theorem kronecker_zero_left_fin {R : Type} [CommRing R] {n n' : ℕ} (A : Matrix (Fin n') (Fin n') R) :
    reindexedKronecker₂ (0 : Matrix (Fin n) (Fin n) R) A = 0 := by
  ext i j; simp [KroneckerProductRank.kro_apply_finProdFinEquiv]

theorem JT_eq_zero_of_forall_eq_zero : ∀ (s : ℕ) {m : Fin (s + 1) → ℕ} (J : ∀ t, Matrix (Fin (m t)) (Fin (m t)) ℤ),
    (∀ t, J t = 0) → JT s J = 0
  | 0, _, _, h => h 0
  | s + 1, m, J, h => by
    have e : JT (s + 1) J = reindexedKronecker₂ (J 0) 1 + reindexedKronecker₂ 1 (JT s (m := Fin.tail m) fun t => J t.succ) := rfl
    rw [e]
    show reindexedKronecker₂ (J 0) 1 + reindexedKronecker₂ 1 (JT s (m := Fin.tail m) fun t => J t.succ) =
      (0 : Matrix (Fin (m 0 * dimR s (Fin.tail m))) (Fin (m 0 * dimR s (Fin.tail m))) ℤ)
    rw [JT_eq_zero_of_forall_eq_zero s (m := Fin.tail m) _ fun t => h t.succ, h 0, kronecker_zero_left_fin, KroneckerProductRank.kronecker_zero_right₂, add_zero]

theorem rkJ_kronecker_one_eq_mul {n n' : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (d : ℕ) :
    rkJ (reindexedKronecker₂ A (1 : Matrix (Fin n') (Fin n') ℤ)) d = n' * rkJ A d := by
  unfold rkJ
  rw [KroneckerProductRank.kronecker_map, Matrix.map_one _ (map_zero _) (map_one _), KroneckerProductRank.kronecker_one_right_pow, reindexedKronecker₂, Matrix.rank_reindex,
    KroneckerProductRank.rank_kron_one]

theorem rkJ_one_kronecker_eq_mul {n n' : ℕ} (A : Matrix (Fin n') (Fin n') ℤ) (d : ℕ) :
    rkJ (reindexedKronecker₂ (1 : Matrix (Fin n) (Fin n) ℤ) A) d = n * rkJ A d := by
  unfold rkJ
  rw [KroneckerProductRank.kronecker_map, Matrix.map_one _ (map_zero _) (map_one _), KroneckerProductRank.kronecker_one_left_pow, reindexedKronecker₂, Matrix.rank_reindex,
    KroneckerProductRank.rank_one_kron]

theorem rank_pow_tensor_monodromy : ∀ (s : ℕ) {m : Fin (s + 1) → ℕ} (J : ∀ t, Matrix (Fin (m t)) (Fin (m t)) ℤ) (t₀ : Fin (s + 1)),
    (∀ t, t ≠ t₀ → J t = 0) → ∀ d, rkJ (JT s J) d * m t₀ = dimR s m * rkJ (J t₀) d
  | 0, _, J, t₀, _, d => by
    obtain rfl : t₀ = 0 := Fin.fin_one_eq_zero t₀
    exact Nat.mul_comm _ _
  | s + 1, m, J, t₀, h, d => by
    show rkJ (reindexedKronecker₂ (J 0) 1 + reindexedKronecker₂ 1 (JT s (m := Fin.tail m) fun t => J t.succ) :
      Matrix (Fin (m 0 * dimR s (Fin.tail m))) (Fin (m 0 * dimR s (Fin.tail m))) ℤ) d * m t₀ =
        m 0 * dimR s (Fin.tail m) * rkJ (J t₀) d
    refine Fin.cases (motive := fun t₀ => (∀ t, t ≠ t₀ → J t = 0) →
      rkJ (reindexedKronecker₂ (J 0) 1 + reindexedKronecker₂ 1 (JT s (m := Fin.tail m) fun t => J t.succ)) d * m t₀ =
        m 0 * dimR s (Fin.tail m) * rkJ (J t₀) d) ?_ ?_ t₀ h
    · intro h
      rw [JT_eq_zero_of_forall_eq_zero s (m := Fin.tail m) _ fun t => h t.succ (Fin.succ_ne_zero t), KroneckerProductRank.kronecker_zero_right₂, add_zero,
        rkJ_kronecker_one_eq_mul]
      ring
    · intro u h
      have ih := rank_pow_tensor_monodromy s (m := Fin.tail m) (fun t => J t.succ) u
        (fun t ht => h t.succ fun e => ht (Fin.succ_injective _ e)) d
      have ih' : rkJ (JT s (m := Fin.tail m) fun t => J t.succ) d * m u.succ =
          dimR s (Fin.tail m) * rkJ (J u.succ) d := ih
      rw [h 0 (Fin.succ_ne_zero u).symm, kronecker_zero_left_fin, zero_add, rkJ_one_kronecker_eq_mul, mul_assoc, ih']
      ring

end IteratedKroneckerRank
end SemistableCompatibility
end
end
section

open scoped Matrix
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement
open DeRhamReciprocity DeRhamReciprocity.F

noncomputable section
namespace SemistableCompatibility
namespace JordanShapeProductWeights
open IteratedKroneckerRank

def jordanBlockShape (m : ℕ) (hm : 0 < m) : TameTaylorWilesSystems.TameRingJordanTypes.Sh m where
  κ := Unit
  ν := fun _ => m
  pos := fun _ => hm
  blk := fun _ => ()
  lev := Fin.val
  lt := fun x => x.isLt
  inj := fun _ _ _ h => Fin.ext h
  ex := fun _ j hj => ⟨⟨j, hj⟩, rfl, rfl⟩

theorem jordanShape_J_eq_jordanBlock (m : ℕ) (hm : 0 < m) : (jordanBlockShape m hm).J ℤ 1 = jordanBlock₂ m := by
  ext x y
  simp only [TameTaylorWilesSystems.TameRingJordanTypes.Sh.J, jordanBlockShape, jordanBlock₂, true_and]
  by_cases h : x.val + 1 = y.val
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg fun e => h e.symm]

theorem rkJ_jordanBlock_eq_sub (m : ℕ) (hm : 0 < m) (d : ℕ) : rkJ (jordanBlock₂ m) d = m - d := by
  rw [← jordanShape_J_eq_jordanBlock m hm, NilpotentIntegralJordanForm.rank_pow_jordanShape]
  show (Finset.univ.filter fun x : Fin m => d ≤ x.val).card = m - d
  have : (Finset.univ.filter fun x : Fin m => d ≤ x.val).map Fin.valEmbedding = Finset.Ico d m := by
    ext i
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_Ico]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨hx, x.isLt⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨i, h2⟩, h1, rfl⟩
  rw [← Finset.card_map, this, Nat.card_Ico]

theorem rank_pow_zero_matrix (m d : ℕ) : rkJ (0 : Matrix (Fin m) (Fin m) ℤ) d = if d = 0 then m else 0 := by
  unfold rkJ
  split_ifs with h
  · subst h; simp
  · rw [Matrix.map_zero _ (map_zero _), zero_pow h]; simp

section wt
variable {p : ℕ} [Fact p.Prime]

theorem range_fin (n : ℕ) : Multiset.range n = (Finset.univ : Finset (Fin n)).val.map Fin.val := by
  have h := congrArg Finset.val (Fin.map_valEmbedding_univ (n := n))
  rw [Finset.map_val, Nat.Iio_eq_range, Finset.range_val] at h
  exact h.symm

theorem univ_cons {s : ℕ} (k : Fin (s + 1) → ℕ) : (Finset.univ : Finset (∀ t : Fin (s + 1), Fin (k t + 1))).val =
    (Finset.univ : Finset (Fin (k 0 + 1))).val.bind fun i =>
      (Finset.univ : Finset (∀ t : Fin s, Fin (k t.succ + 1))).val.map
        fun x => Fin.cons (α := fun t => Fin (k t + 1)) i x := by
  rw [← Finset.map_univ_equiv (Fin.consEquiv fun t => Fin (k t + 1)), Finset.map_val,
    ← Finset.univ_product_univ, Finset.product_val]
  simp only [SProd.sprod, Multiset.product, Multiset.map_bind, Multiset.map_map]
  rfl

theorem symPowerProductWeights₂_cons {s : ℕ} (aθ : (Qb →+* Ql p) → ℤ) (a b : Fin (s + 1) → (Qb →+* Ql p) → ℤ) (k : Fin (s + 1) → ℕ)
    (j : Qb →+* Ql p) : symPowerProductWeights₂ aθ a b k j = PolarisedDeformation.multisetSumset (symPowerWeights (k 0) (a 0 j) (b 0 j))
      (symPowerProductWeights₂ aθ (fun t => a t.succ) (fun t => b t.succ) (fun t => k t.succ) j) := by
  simp only [symPowerProductWeights₂, PolarisedDeformation.multisetSumset, symPowerWeights]
  rw [univ_cons, Multiset.map_bind, range_fin, Multiset.map_map, Multiset.bind_map]
  congr 1
  funext i
  rw [Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun x _ => ?_
  simp only [Function.comp_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

theorem symPowerProductWeights₂_nil (aθ : (Qb →+* Ql p) → ℤ) (a b : Fin 0 → (Qb →+* Ql p) → ℤ) (k : Fin 0 → ℕ)
    (j : Qb →+* Ql p) : symPowerProductWeights₂ aθ a b k j = {aθ j} := by
  simp only [symPowerProductWeights₂, Finset.univ_unique, Finset.sum_empty, Finset.univ_eq_empty, add_zero]
  rfl

theorem HTm_symPowerProductWeights₂ : ∀ (s : ℕ) (a b : Fin (s + 1) → (Qb →+* Ql p) → ℤ) (k : Fin (s + 1) → ℕ) (j : Qb →+* Ql p),
    HTm s (fun t => symPowerWeights (k t) (a t j) (b t j)) = symPowerProductWeights₂ 0 a b k j
  | 0, a, b, k, j => by
    rw [symPowerProductWeights₂_cons, symPowerProductWeights₂_nil]
    simp only [HTm, PolarisedDeformation.multisetSumset, Pi.zero_apply, Multiset.map_singleton, add_zero]
    rw [Multiset.bind_singleton, Multiset.map_id']
  | s + 1, a, b, k, j => by
    rw [symPowerProductWeights₂_cons, ← HTm_symPowerProductWeights₂ s]
    rfl

end wt

end JordanShapeProductWeights
end SemistableCompatibility
end
end
section

open scoped Matrix
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement
open DeRhamReciprocity DeRhamReciprocity.F

noncomputable section
namespace SemistableCompatibility
namespace LocalTensorProductAgreement
open IteratedKroneckerRank JordanShapeProductWeights
variable {p : ℕ} [Fact p.Prime]

theorem agree (hLL : PadicHodge.T.HodgeTateDeRhamProperties p) (hP : T.PurityLaws p) (ι₀ : Qp p ≃+* ℂ) {n : ℕ} {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p)))
    {ρ ρ' : LRep p n} (X : GL (Fin n) (Qp p)) (h : ∀ g ∈ H, ρ' g = X * ρ g * X⁻¹) :
    (SSt H ρ → SSt H ρ') ∧ (∀ J, TyL J H ρ → TyL J H ρ') ∧ (∀ ι w, IsWeilDelignePure ι w H ρ → IsWeilDelignePure ι w H ρ') ∧
      (DeR H ρ → DeR H ρ') ∧ (∀ M, IsHodgeTateLocal H ρ → HasHT H ρ 1 M → HasHT H ρ' 1 M) ∧ (Crys H ρ → Crys H ρ') ∧
      (∀ ι w, IsWeilDelignePureZeroMonodromy ι w H ρ → IsWeilDelignePureZeroMonodromy ι w H ρ') := by
  have hs : ∀ g ∈ H, (1 : Γ p)⁻¹ * g * 1 ∈ H := fun g hg => by simpa using hg
  have he : ∀ g ∈ H, ρ' g = X * ρ ((1 : Γ p)⁻¹ * g * 1) * X⁻¹ :=
    fun g hg => by simp [h g hg]
  have r1 := hLL.res n H H ρ ρ' X 1 hH hs he
  refine ⟨r1.2.1, fun J => (hP.res ι₀ 0 n H H ρ ρ' X 1 hH hs he).2.2 J,
    fun ι w => (hP.res ι w n H H ρ ρ' X 1 hH hs he).1, r1.2.2.1, fun M hI hM => ?_, r1.1,
    fun ι w => (hP.res ι w n H H ρ ρ' X 1 hH hs he).2.1⟩
  exact ((r1.2.2.2.1 hI).2 1 M).1 (by simpa using hM)

theorem tensor_symPowers_semistable_pure_deRham (hW : T.WeilDeligneLaws p) (hP : T.PurityLaws p) (hSy : T.SymL p) (hLL : PadicHodge.T.HodgeTateDeRhamProperties p) (hLW : PadicHodge.T.WeilDeligneProperties p)
    (ι : Qp p ≃+* ℂ) {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) (s : ℕ) (k : Fin (s + 1) → ℕ)
    (ρ : Fin (s + 1) → LRep p 2) (a b : Fin (s + 1) → ℤ) (w : Fin (s + 1) → ℤ) (t₀ : Fin (s + 1)) (st : Prop) [Decidable st]
    (hY : ∀ t, SSt H (ρ t) ∧ DeR H (ρ t) ∧ HasHT H (ρ t) 1 {a t, b t})
    (hc : ∀ t, t ≠ t₀ → Crys H (ρ t) ∧ IsWeilDelignePureZeroMonodromy ι (w t) H (ρ t))
    (h₀ : (st ∧ TyL (jordanBlock₂ 2) H (ρ t₀) ∧ IsWeilDelignePure ι (w t₀) H (ρ t₀)) ∨ (¬ st ∧ Crys H (ρ t₀) ∧ IsWeilDelignePureZeroMonodromy ι (w t₀) H (ρ t₀)))
    (Z : LRep p (dimR s fun t => k t + 1)) (X : GL (Fin (dimR s fun t => k t + 1)) (Qp p))
    (hZ : ∀ γ ∈ H, (Z γ).val = X.val * PTr s (fun t => symMat (k t) (ρ t γ).val) * X⁻¹.val) :
    ∃ JX : Matrix (Fin (dimR s fun t => k t + 1)) (Fin (dimR s fun t => k t + 1)) ℤ,
      SSt H Z ∧ TyL JX H Z ∧ IsWeilDelignePure ι (∑ t, (k t : ℤ) * w t) H Z ∧ DeR H Z ∧
      HasHT H Z 1 (HTm s fun t => symPowerWeights (k t) (a t) (b t)) ∧
      ∀ d, rkJ JX d * (k t₀ + 1) = dimR s (fun t => k t + 1) *
        rkJ (if st then jordanBlock₂ (k t₀ + 1) else (0 : Matrix (Fin (k t₀ + 1)) (Fin (k t₀ + 1)) ℤ)) d := by
  classical
  let S : ∀ t, LRep p (k t + 1) := fun t γ => PhiModuleTheory.G.SymmetricPowerMatrixProperties.symPowerGL (k t) (ρ t γ)
  have sy : ∀ t, _ := fun t => hSy (k t) H (ρ t) (S t) (fun g _ => rfl)
  have sS : ∀ t, SSt H (S t) := fun t => (sy t).1 (hY t).1
  have crysT : ∀ t, ¬ (t = t₀ ∧ st) → Crys H (ρ t) := by
    intro t ht
    by_cases e : t = t₀
    · subst e
      rcases h₀ with h | h
      · exact absurd ⟨rfl, h.1⟩ ht
      · exact h.2.1
    · exact (hc t e).1
  let Jt : ∀ t, Matrix (Fin (k t + 1)) (Fin (k t + 1)) ℤ := fun t => if t = t₀ ∧ st then jordanBlock₂ (k t + 1) else 0
  have wd : ∀ t, ∃ r : Γ p → Matrix (Fin (k t + 1)) (Fin (k t + 1)) (Qp p),
      IsWeilDeligneRepOf H (S t) r ((Jt t).map (Int.castRingHom _)) ∧ ∀ g ∈ H, Deg g 0 0 → r g = 1 := by
    intro t
    by_cases e : t = t₀ ∧ st
    · have hJ : Jt t = jordanBlock₂ (k t + 1) := if_pos e
      obtain ⟨e1, e2⟩ := e
      subst e1
      have ty : TyL (jordanBlock₂ 2) H (ρ t) := by
        rcases h₀ with h | h
        · exact h.2.1
        · exact absurd e2 h.1
      obtain ⟨r, hr⟩ := (sy t).2.2.2.2.2.1 ty
      rw [hJ]
      exact ⟨r, hr, ((hLW.cris _ H (S t) r _ hr).2.1 (sS t))⟩
    · have hJ : Jt t = 0 := if_neg e
      have cS : Crys H (S t) := (sy t).2.1 (crysT t e)
      obtain ⟨r, J, hr⟩ := hW.ex _ H H (S t) (sS t).1 le_rfl (sS t)
      have h0 : J.map (Int.castRingHom (Qp p)) = 0 := (hLW.cris _ H (S t) r _ hr).1.1 ⟨H, le_rfl, cS⟩
      have hJ0 : J = 0 := by
        ext x y
        have := congrFun (congrFun h0 x) y
        simpa using this
      rw [hJ, ← hJ0]
      exact ⟨r, hr, (hLW.cris _ H (S t) r _ hr).2.1 (sS t)⟩
  choose r hr hrI using wd
  have chosenPlaceAbove₂ : IsWeilDelignePure ι (w t₀) H (ρ t₀) := by
    rcases h₀ with h | h
    · exact h.2.2
    · exact hP.of0 ι _ _ H _ h.2.2
  have hPL : IsWeilDelignePure ι (∑ t, (k t : ℤ) * w t) H (ptL s S) :=
    pure_iteratedTensorRep hP ι s H S (fun t => (k t : ℤ) * w t) t₀ ((sy t₀).2.2.2.1 ι (w t₀) chosenPlaceAbove₂)
      (fun t ht => (sy t).2.2.2.2.1 ι (w t) (hc t ht).2)
  have hDR := deRham_hodgeTate_iteratedTensorRep hLL s H S 1 (fun t => symPowerWeights (k t) (a t) (b t)) fun t =>
    ⟨((sy t).2.2.1 (hY t).2.1).1, ((sy t).2.2.1 (hY t).2.1).2 1 (a t) (b t) (hY t).2.2⟩
  have hag : ∀ γ ∈ H, Z γ = X * ptL s S γ * X⁻¹ := fun γ hγ => Units.ext (by
    rw [hZ γ hγ, Units.val_mul, Units.val_mul, iteratedTensorRep_val]; rfl)
  have A := agree hLL hP ι hH X hag
  refine ⟨JT s Jt, A.1 (semistable_tensorProduct_of_trivial_on_inertia hW s H S r Jt hr hrI), A.2.1 _ ⟨_, weilDeligne_iteratedTensorRep hW s H S r Jt hr⟩, A.2.2.1 ι _ hPL,
    A.2.2.2.1 hDR.1, A.2.2.2.2.1 _ (hLL.hodgeTateOfDeRham _ _ _ hDR.1) hDR.2, fun d => ?_⟩
  have := rank_pow_tensor_monodromy s Jt t₀ (fun t ht => if_neg fun e => ht e.1) d
  rw [this]
  by_cases e : st
  · simp only [Jt, e, and_self, if_true]
  · simp only [Jt, e, and_false, if_false]

end LocalTensorProductAgreement
end SemistableCompatibility
end
end
section

open scoped Matrix
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement
open DeRhamReciprocity DeRhamReciprocity.F

noncomputable section
namespace SemistableCompatibility
namespace PermutedTensorPullback
open IteratedKroneckerRank
variable {p : ℕ} [Fact p.Prime]

def permMatrixGL₂ {R : Type} [CommRing R] {n : ℕ} (π : Equiv.Perm (Fin n)) : GL (Fin n) R :=
  ⟨π.toPEquiv.toMatrix, π.symm.toPEquiv.toMatrix,
    by rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.self_trans_symm, Equiv.toPEquiv_refl,
      PEquiv.toMatrix_refl],
    by rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.symm_trans_self, Equiv.toPEquiv_refl,
      PEquiv.toMatrix_refl]⟩

theorem permMatrixGL_conj {R : Type} [CommRing R] {n : ℕ} (π : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) R) :
    (permMatrixGL₂ π : GL (Fin n) R).val * A * (permMatrixGL₂ π)⁻¹.val = A.submatrix π π := by
  show π.toPEquiv.toMatrix * A * π.symm.toPEquiv.toMatrix = _
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, Equiv.symm_symm]
  rfl

theorem iteratedKronecker_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : ∀ (s : ℕ) {m : Fin (s + 1) → ℕ}
    (A : ∀ t, Matrix (Fin (m t)) (Fin (m t)) R), (PTr s A).map f = PTr s (fun t => (A t).map f)
  | 0, _, _ => rfl
  | s + 1, m, A => by
    have e : PTr (s + 1) A = reindexedKronecker₂ (A 0) (PTr s (m := Fin.tail m) fun t => A t.succ) := rfl
    rw [e]
    exact (KroneckerProductRank.kronecker_map f _ _).trans
      (congrArg (reindexedKronecker₂ ((A 0).map f)) (iteratedKronecker_map f s (m := Fin.tail m) fun t => A t.succ))

theorem localPullback_eq_perm_conj_iteratedKronecker {M : Fld} {s : ℕ} {k : Fin (s + 1) → ℕ} {Y : Fin (s + 1) → Rep 2 (Ol p)}
    (eZ : Fin (dimR s fun t => k t + 1) ≃ ∀ t, Fin (k t + 1)) {Z₀ : Rep (dimR s fun t => k t + 1) (Ol p)}
    (hZ : IsPrd (Gal M) 1 Y k eZ Z₀) {σ : G} {j : Qb →+* Ql p} {γ : Γ p}
    (hγ : σ⁻¹ * res j γ * σ ∈ Gal M) :
    (localPullbackRep j (cjR σ Z₀) γ).val = (permMatrixGL₂ (eZ.trans (eR s fun t => k t + 1).symm) : GL _ (Qp p)).val *
      PTr s (fun t => symMat (k t) (localPullbackRep j (cjR σ (Y t)) γ).val) *
      (permMatrixGL₂ (eZ.trans (eR s fun t => k t + 1).symm))⁻¹.val := by
  rw [permMatrixGL_conj]
  ext u v
  have h1 := hZ _ hγ u v
  simp only [Pi.one_apply, Units.val_one, one_mul] at h1
  show ((Z₀ (σ⁻¹ * res j γ * σ)).val.map (algebraMap (Ol p) (Ql p))) u v = _
  rw [Matrix.map_apply, h1, Matrix.submatrix_apply, iteratedKronecker_apply]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply, map_prod]
  refine Finset.prod_congr rfl fun t _ => ?_
  show _ = symMat (k t) ((Y t (σ⁻¹ * res j γ * σ)).val.map (algebraMap (Ol p) (Ql p))) _ _
  rw [PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_map, Matrix.map_apply]

end PermutedTensorPullback
end SemistableCompatibility
end
end
section

open scoped Matrix
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement
open DeRhamReciprocity DeRhamReciprocity.F

noncomputable section
namespace SemistableCompatibility
namespace ConjugateTensorAtP
open IteratedKroneckerRank JordanShapeProductWeights LocalTensorProductAgreement PermutedTensorPullback
variable {p : ℕ} [Fact p.Prime]

theorem conj_tensor_local_at_embedding (hS : T.SemistableLocalLaws) (hLL : PadicHodge.T.HodgeTateDeRhamProperties p) (hLW : PadicHodge.T.WeilDeligneProperties p) (ι : Ql p ≃+* ℂ) {L M : Fld}
    [FiniteDimensional ℚ L] {s : ℕ} {k : Fin (s + 1) → ℕ} {Yb : Fin (s + 1) → Rep 2 (Ol p)} {w : Fin (s + 1) → ℤ}
    {a b' : Fin (s + 1) → (Qb →+* Ql p) → ℤ} (eZ : Fin (dimR s fun t => k t + 1) ≃ ∀ t, Fin (k t + 1))
    {Z₀ : Rep (dimR s fun t => k t + 1) (Ol p)} (baseProduct : IsPrd (Gal M) 1 Yb k eZ Z₀) {P : Ideal Zb}
    {j : Qb →+* Ql p} (hj : PadicHodge.Ind j P) {σ : G} (hloc : ∀ g ∈ loc L P, σ⁻¹ * g * σ ∈ Gal M) (typeSubgroupTransport : ℕ)
    (hY : ∀ t, PadicHodge.SSt (localGaloisComap j L P) (localPullbackRep j (cjR σ (Yb t))) ∧ PadicHodge.DeR (localGaloisComap j L P) (localPullbackRep j (cjR σ (Yb t))) ∧
      PadicHodge.HasHT (localGaloisComap j L P) (localPullbackRep j (cjR σ (Yb t))) 1 {a t (j.comp (σ : Qb →+* Qb)), b' t (j.comp (σ : Qb →+* Qb))})
    (o : Option (Fin (s + 1))) (hty : typeSubgroupTransport = o.elim 1 (fun t => k t + 1))
    (hsome : ∀ t, o = some t → TyL (jordanBlock₂ 2) (localGaloisComap j L P) (localPullbackRep j (cjR σ (Yb t))) ∧
      IsWeilDelignePure ι (w t) (localGaloisComap j L P) (localPullbackRep j (cjR σ (Yb t))))
    (hnone : ∀ t, o ≠ some t → PadicHodge.Crys (localGaloisComap j L P) (localPullbackRep j (cjR σ (Yb t))) ∧
      IsWeilDelignePureZeroMonodromy ι (w t) (localGaloisComap j L P) (localPullbackRep j (cjR σ (Yb t)))) :
    ∃ JX : Matrix (Fin (dimR s fun t => k t + 1)) (Fin (dimR s fun t => k t + 1)) ℤ,
      PadicHodge.SSt (localGaloisComap j L P) (localPullbackRep j (cjR σ Z₀)) ∧ PadicHodge.IsIntegralRepOn (localGaloisComap j L P) (localPullbackRep j (cjR σ Z₀)) ∧
      TyL JX (localGaloisComap j L P) (localPullbackRep j (cjR σ Z₀)) ∧ IsWeilDelignePure ι (∑ t, (k t : ℤ) * w t) (localGaloisComap j L P) (localPullbackRep j (cjR σ Z₀)) ∧
      PadicHodge.DeR (localGaloisComap j L P) (localPullbackRep j (cjR σ Z₀)) ∧
      PadicHodge.HasHT (localGaloisComap j L P) (localPullbackRep j (cjR σ Z₀)) 1 (symPowerProductWeights₂ 0 a b' k (j.comp (σ : Qb →+* Qb))) ∧
      ∀ d, rkJ JX d * typeSubgroupTransport = (dimR s fun t => k t + 1) * (typeSubgroupTransport - d) := by
  classical
  have hH : IsOpen (localGaloisComap j L P : Set (Γ p)) := LarsenPink.isOpen_localGaloisSubgroup hj L
  have hZ : ∀ γ ∈ localGaloisComap j L P, (localPullbackRep j (cjR σ Z₀) γ).val =
      (permMatrixGL₂ (eZ.trans (eR s fun t => k t + 1).symm) : GL _ (Qp p)).val *
        PTr s (fun t => symMat (k t) (localPullbackRep j (cjR σ (Yb t)) γ).val) *
        (permMatrixGL₂ (eZ.trans (eR s fun t => k t + 1).symm))⁻¹.val :=
    fun γ hγ => localPullback_eq_perm_conj_iteratedKronecker eZ baseProduct (hloc _ hγ)
  have hS' := hS p
  have hW := hS'.2.1
  have hP := hS'.2.2.2.1
  have hSy := hS'.2.2.2.2.2.1
  have hT := HTm_symPowerProductWeights₂ s a b' k (j.comp (σ : Qb →+* Qb))
  cases o with
  | none =>
    obtain ⟨JX, h1, h2, h3, h4, h5, h6⟩ := tensor_symPowers_semistable_pure_deRham hW hP hSy hLL hLW ι hH s k (fun t => localPullbackRep j (cjR σ (Yb t)))
      (fun t => a t (j.comp (σ : Qb →+* Qb))) (fun t => b' t (j.comp (σ : Qb →+* Qb))) w 0 False hY
      (fun t _ => hnone t (by simp)) (Or.inr ⟨not_false, hnone 0 (by simp)⟩) _ _ hZ
    refine ⟨JX, h1, integral_pullback₅ _ _, h2, h3, h4, hT ▸ h5, fun d => ?_⟩
    have e := h6 d
    simp only [if_false, JordanShapeProductWeights.rank_pow_zero_matrix] at e
    subst hty
    simp only [Option.elim_none, mul_one]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp only [if_true] at e; simp only [Nat.sub_zero, mul_one]
      exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) (by rw [e])
    · rw [if_neg hd.ne'] at e
      rw [Nat.sub_eq_zero_of_le hd, mul_zero]
      simpa using e
  | some t₀ =>
    obtain ⟨JX, h1, h2, h3, h4, h5, h6⟩ := tensor_symPowers_semistable_pure_deRham hW hP hSy hLL hLW ι hH s k (fun t => localPullbackRep j (cjR σ (Yb t)))
      (fun t => a t (j.comp (σ : Qb →+* Qb))) (fun t => b' t (j.comp (σ : Qb →+* Qb))) w t₀ True hY
      (fun t ht => hnone t fun e => ht (Option.some_injective _ e).symm)
      (Or.inl ⟨trivial, hsome t₀ rfl⟩) _ _ hZ
    refine ⟨JX, h1, integral_pullback₅ _ _, h2, h3, h4, hT ▸ h5, fun d => ?_⟩
    have e := h6 d
    simp only [if_true, JordanShapeProductWeights.rkJ_jordanBlock_eq_sub (k t₀ + 1) (Nat.succ_pos _)] at e
    subst hty
    exact e

theorem tensor_local_properties_over_p (hS : T.SemistableLocalLaws) (hLL : PadicHodge.T.HodgeTateDeRhamProperties p) (hLW : PadicHodge.T.WeilDeligneProperties p) (ι : Ql p ≃+* ℂ) {n s D : ℕ} (hpos : 0 < s)
    {L M : Fld} [FiniteDimensional ℚ L] {r : Rep n (Ol p)} {σM : Fin (2 * n) → G} {Yb : Fin s → Rep 2 (Ol p)}
    {w : Fin s → ℤ} {a b' : Fin s → (Qb →+* Ql p) → ℤ} {k : Fin s → ℕ} (eZ : Fin D ≃ ∀ t, Fin (k t + 1))
    {Z₀ : Rep D (Ol p)} (baseProduct : IsPrd (Gal M) 1 Yb k eZ Z₀) (ty : Ideal Zb → Fin (2 * n) → ℕ)
    (atb : ∀ (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
      ∃ J : Matrix (Fin n) (Fin n) ℤ,
        PadicHodge.SSt (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j r) ∧ PadicHodge.IsIntegralRepOn (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j r) ∧
        TyL J (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j r) ∧ (∀ i, 1 ≤ ty P i) ∧
        (∀ d : ℕ, (2 * rkJ J d : ℚ) = ∑ i, ((ty P i - d : ℕ) : ℚ) / ty P i) ∧
        ∀ i, (∀ t, PadicHodge.SSt (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j (cjR (σM i) (Yb t))) ∧
            PadicHodge.DeR (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j (cjR (σM i) (Yb t))) ∧
            PadicHodge.HasHT (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j (cjR (σM i) (Yb t))) 1
              {a t (j.comp (σM i : Qb →+* Qb)), b' t (j.comp (σM i : Qb →+* Qb))}) ∧
          ∃ o : Option (Fin s), ty P i = o.elim 1 (fun t => k t + 1) ∧
            (∀ t, o = some t → TyL (jordanBlock₂ 2) (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j (cjR (σM i) (Yb t))) ∧
              IsWeilDelignePure ι (w t) (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j (cjR (σM i) (Yb t)))) ∧
            ∀ t, o ≠ some t → PadicHodge.Crys (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j (cjR (σM i) (Yb t))) ∧
              IsWeilDelignePureZeroMonodromy ι (w t) (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j (cjR (σM i) (Yb t))))
    (locM : ∀ (P : Ideal Zb) i, P.IsMaximal → (p : Zb) ∈ P → ∀ g ∈ loc L P, (σM i)⁻¹ * g * σM i ∈ Gal M) :
    ∀ (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
      ∃ (J : Matrix (Fin n) (Fin n) ℤ) (JX : Fin (2 * n) → Matrix (Fin D) (Fin D) ℤ),
        PadicHodge.SSt (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j r) ∧ PadicHodge.IsIntegralRepOn (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j r) ∧
        TyL J (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j r) ∧ (∀ d, 2 * D * rkJ J d = ∑ i, rkJ (JX i) d) ∧
        ∀ i, PadicHodge.SSt (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j (cjR (σM i) Z₀)) ∧
          PadicHodge.IsIntegralRepOn (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j (cjR (σM i) Z₀)) ∧ TyL (JX i) (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j (cjR (σM i) Z₀)) ∧
          IsWeilDelignePure ι (∑ t, (k t : ℤ) * w t) (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j (cjR (σM i) Z₀)) ∧
          PadicHodge.DeR (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j (cjR (σM i) Z₀)) ∧
          PadicHodge.HasHT (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j (cjR (σM i) Z₀)) 1 (symPowerProductWeights₂ 0 a b' k (j.comp (σM i : Qb →+* Qb))) := by
  intro P j hP hp hj
  obtain ⟨J, sr, ir, tr, ty1, hrk, hb⟩ := atb P j hP hp hj
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have hD : D = dimR s' (fun t => k t + 1) := by
    have := (Fintype.card_congr eZ).trans (Fintype.card_congr (eR s' fun t => k t + 1)).symm
    simpa using this
  subst hD
  have key : ∀ i, ∃ JX : Matrix (Fin (dimR s' fun t => k t + 1)) (Fin (dimR s' fun t => k t + 1)) ℤ,
      PadicHodge.SSt (localGaloisComap j L P) (localPullbackRep j (cjR (σM i) Z₀)) ∧ PadicHodge.IsIntegralRepOn (localGaloisComap j L P) (localPullbackRep j (cjR (σM i) Z₀)) ∧
      TyL JX (localGaloisComap j L P) (localPullbackRep j (cjR (σM i) Z₀)) ∧
      IsWeilDelignePure ι (∑ t, (k t : ℤ) * w t) (localGaloisComap j L P) (localPullbackRep j (cjR (σM i) Z₀)) ∧
      PadicHodge.DeR (localGaloisComap j L P) (localPullbackRep j (cjR (σM i) Z₀)) ∧
      PadicHodge.HasHT (localGaloisComap j L P) (localPullbackRep j (cjR (σM i) Z₀)) 1 (symPowerProductWeights₂ 0 a b' k (j.comp (σM i : Qb →+* Qb))) ∧
      ∀ d, rkJ JX d * ty P i = (dimR s' fun t => k t + 1) * (ty P i - d) := fun i => by
    obtain ⟨hY, o, hty, hs, hn⟩ := hb i
    exact conj_tensor_local_at_embedding hS hLL hLW ι eZ baseProduct hj (locM P i hP hp) (ty P i) hY o hty hs hn
  choose JX hJX using key
  refine ⟨J, JX, sr, ir, tr, fun d => ?_, fun i => ⟨(hJX i).1, (hJX i).2.1, (hJX i).2.2.1, (hJX i).2.2.2.1,
    (hJX i).2.2.2.2.1, (hJX i).2.2.2.2.2.1⟩⟩
  have hq : ∀ i, (rkJ (JX i) d : ℚ) = (dimR s' fun t => k t + 1) * (((ty P i - d : ℕ) : ℚ) / ty P i) := by
    intro i
    have h := (hJX i).2.2.2.2.2.2 d
    have hne : (ty P i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by have := ty1 i; omega)
    rw [← mul_div_assoc, eq_div_iff hne]
    exact_mod_cast h
  apply Nat.cast_injective (R := ℚ)
  push_cast
  rw [Finset.sum_congr rfl fun i _ => hq i, ← Finset.mul_sum, ← hrk d]
  ring

end ConjugateTensorAtP
end SemistableCompatibility
end
end
section

open scoped Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace SemistableCompatibility
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F
namespace GaloisSupCyclotomic

theorem gal_sup (K N : Fld) : Gal (K ⊔ N) = Gal K ⊓ Gal N := IntermediateField.fixingSubgroup_sup

theorem mem_gal_sup {K N : Fld} {g : G} : g ∈ Gal (K ⊔ N) ↔ g ∈ Gal K ∧ g ∈ Gal N := by
  rw [gal_sup]; rfl

theorem field_le_of_tower {K K' : Fld} (h : FieldTower₃ K K') : K ≤ K' := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => obtain ⟨d, hd⟩ := hs; exact ih.trans hd.2.2.2.1

theorem eps_mul (p : ℕ) [Fact p.Prime] (g h : G) : eps p (g * h) = eps p g * eps p h := by
  simp only [eps]
  rw [← map_mul]
  congr 1
  have : (g * h).toRingEquiv = g.toRingEquiv * h.toRingEquiv := rfl
  rw [this, map_mul]
  push_cast
  rfl

theorem hInf_mul_mem {p : ℕ} [Fact p.Prime] {K : Fld} {g h : G} (hg : g ∈ CyclotomicTowerGalois p K) (hh : h ∈ CyclotomicTowerGalois p K) :
    g * h ∈ CyclotomicTowerGalois p K :=
  ⟨mul_mem hg.1 hh.1, by rw [eps_mul, hg.2, hh.2, one_mul]⟩

theorem cycUp_of (hF : FrattiniAvoidFieldKeepsJointImage) : T.CycUp := by
  intro p _ L M hL fM _ hcyc
  obtain ⟨Z, hZ, hMZ, hZp⟩ := hF p L (Fin 0) (fun _ => 0) (fun i => i.elim0) M hL (fun i => i.elim0) fM
  refine ⟨Z, hZ, hMZ, fun L' hT hL' hD g hg => ?_⟩
  obtain ⟨h₀, ⟨h₀L, h₀e⟩, h₀M⟩ := hcyc g (Gal_anti (field_le_of_tower hT) hg)
  obtain ⟨h, hL'h, he, hM, -⟩ := hZp L' (field_le_of_tower hT) hL'.1.fd hD h₀ h₀L
  refine ⟨h, ⟨hL'h, he.trans h₀e⟩, ?_⟩
  have e : h⁻¹ * g = (h⁻¹ * h₀) * (h₀⁻¹ * g) := by group
  rw [e]; exact mul_mem hM h₀M

end GaloisSupCyclotomic
end SemistableCompatibility
end
end
section

noncomputable section
namespace SemistableCompatibility

theorem localHalfStatement_holds : T.LocalHalfStatement := by
  intro hS hL p n _ ι K Y e μ r b _ d
  have : FiniteDimensional ℚ d.L := d.fdL.1.fd
  exact ⟨{
      L := d.L,
      M := d.M,
      M'' := d.M'',
      M' := d.M',
      nL := d.numberFieldBlockwise,
      nM'' := d.nM'',
      nM' := d.nM',
      D := d.D,
      d₂ := d.d₂,
      c := d.c,
      hd := d.hd,
      hc := d.hc,
      σM := d.σM,
      σ₂ := d.σ₂,
      σ' := d.σ',
      s := d.s,
      Yb := d.Yb,
      «πY» := d.«πY»,
      w := d.w,
      a := d.a,
      b' := d.b',
      «ε» := d.«ε»,
      k := d.k,
      eZ := d.eZ,
      Z₀ := d.Z₀,
      fdL := d.fdL,
      fdM := d.fdM,
      le := d.le,
      galM := d.galM,
      galM' := d.galM',
      gal := d.gal,
      gal' := d.gal',
      representativesTower := d.representativesBlockwise,
      secondCosetRepresentatives := d.secondCosetRepresentatives,
      cyc := d.cyc,
      rep := d.rep,
      aut := d.aut,
      big := d.big,
      sep := d.sep,
      pos := d.pos,
      wtY := d.wtY,
      weightAux := d.weightAux,
      regZ := d.regZ,
      odd := d.odd,
      pol := d.pol,
      sgn := d.sgn,
      pure := d.pure,
      drY := d.drY,
      puY := d.puY,
      baseProduct := d.baseProduct,
      rep₀ := d.rep₀,
      spl := d.spl,
      emb := d.emb,
      fd' := d.fd',
      secondTower := d.secondTower,
      galW := d.galW,
      mem' := d.mem',
      reps' := d.reps',
      extL := d.extL,
      extM := d.extM,
      irr' := d.irr',
      irr'' := d.irr'',
      mu := d.mu,
      repr := d.repr,
      unr := d.unr,
      dr := d.dr,
      weightsAdmissible := d.weightsAdmissible,
      polarisedCondition := d.polarisedCondition,
      jt := d.jt,
      atp := ConjugateTensorAtP.tensor_local_properties_over_p hS (hL p).1 (hL p).2 ι d.pos d.eZ d.baseProduct d.ty d.atb d.locM }⟩

theorem cycUp : DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage → T.CycUp := GaloisSupCyclotomic.cycUp_of

end SemistableCompatibility
end
end
