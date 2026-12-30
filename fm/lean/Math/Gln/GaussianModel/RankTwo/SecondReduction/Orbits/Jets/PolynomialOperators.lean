import Gln.GaussianModel.RankTwo.Planes.Polynomials.Jets

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations Maass Filter Polynomial Topology
open GaussianFoundations.Motives (Qbar)
open scoped Kronecker

variable {τ : Scale} {Q Z : Width τ} {R : (τ → Qbar) → Prop} {ι ι' : τ → Type} {κ κ' κ'' : Type} [Finite κ] [Finite κ'] [Finite κ''] {L : Lin}
  {T T' : τ → ℕ × ℕ → Qbar[X] → Qbar[X]} {S : τ → Qbar[X] → Qbar[X]} {m m' : τ → Qbar[X]} {s t : ℝ}

def Space.widen (A : Space Q ι κ) (Z : Width τ) : Space (Q.mul Z) (fun i => ι i × Fin (Z i)) κ where
  emb i u := ((A.emb i u.1).1, finProdFinEquiv ((A.emb i u.1).2, u.2))
  inj := A.inj.mono fun _ h _ _ e =>
    have k := finProdFinEquiv.injective (congrArg Prod.snd e)
    Prod.ext (h (Prod.ext (congrArg (·.1) e) (congrArg (·.1) k))) (congrArg (·.2) k)

omit [Finite κ] [Finite κ'] in
theorem Space.part_widen [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] (A : Space Q ι κ) (B : Space Q ι' κ') (a : ∀ i, Matrix (ι' i) (ι i) Qbar) (b : ∀ i, Matrix (Fin (Z i)) (Fin (Z i)) Qbar) (k' k) :
    (A.widen Z).part (B.widen Z) (fun i => a i ⊗ₖ b i) k' k = fun i => (A.part B a k' k i ⊗ₖ b i).reindex finProdFinEquiv finProdFinEquiv := by
  classical
  refine funext fun i => .symm <| Matrix.ext (finProdFinEquiv.surjective.forall₂.2 fun p q => ?_)
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply]
  have e {κ ι} (A : Space Q ι κ) (k p u) : (k, finProdFinEquiv p) = (A.widen Z).emb i u ↔ p.2 = u.2 ∧ (k, p.1) = A.emb i u.1 := by
    refine (Prod.ext_iff.trans (and_congr .rfl (finProdFinEquiv.apply_eq_iff_eq.trans Prod.ext_iff))).trans ?_
    simp [Space.widen, Prod.ext_iff, and_comm, and_left_comm]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => if_congr ((e B k' p u).and (e A k q v)).symm rfl rfl)
  simp [Space.part, Fintype.sum_prod_type, ite_and, Finset.sum_mul]

namespace Acts

def Widens (𝒜 : Acts Q R L) (ℬ : Acts (Q.mul Z) R L) : Prop :=
  ∀ a, Entries R a → (ℬ.act fun i => (a i ⊗ₖ (1 : Matrix (Fin (Z i)) (Fin (Z i)) Qbar)).reindex finProdFinEquiv finProdFinEquiv) = 𝒜.act a

variable (Z) in
def opersMatrix (m n : τ → ℕ) (T : τ → ℕ × ℕ → Qbar[X] → Qbar[X]) (i) : Matrix (Fin (m i) × Fin (Z i)) (Fin (n i) × Fin (Z i)) Qbar :=
  .of fun p q => (T i (p.2, q.2) (X ^ q.1.1)).coeff p.1

def opers (ℬ : Acts (Q.mul Z) R L) (κ κ' : Type) [Finite κ] [Finite κ'] (T : τ → ℕ × ℕ → Qbar[X] → Qbar[X]) : L.Map κ κ' :=
  ℬ.op ((Space.monomials Q κ).widen Z) ((Space.monomials Q κ').widen Z) (opersMatrix Z _ _ T)

variable (R) in
def IsOpers (T : τ → ℕ × ℕ → Qbar[X] → Qbar[X]) : Prop := ∀ j : τ → ℕ × ℕ, IsOper R fun i => T i (j i)

variable {𝒜 : Acts Q R L} {ℬ : Acts (Q.mul Z) R L} [PolyClosed R]

theorem Widens.op_eq [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] (w : 𝒜.Widens ℬ) (A : Space Q ι κ) (B : Space Q ι' κ') {a} (h : Entries R a) :
    𝒜.op A B a = ℬ.op (A.widen Z) (B.widen Z) fun i => a i ⊗ₖ 1 := by
  rw [Acts.op_eq, Acts.op_eq]; congr 3; funext k' k
  rw [← w _ (h.part ..), Space.part_widen]

variable (𝒜) in
theorem op_eq_act [∀ i, Fintype (ι i)] (A : Space Q ι Unit) (e : ∀ i, Fin (Q i) → ι i) (k : ∀ i p, (A.emb i (e i p)).2 = p) {a} (h : Entries R a) :
    𝒜.op A A a = 𝒜.act fun i => (a i).submatrix (e i) (e i) := by
  classical
  refine (Lin.Map.ext fun x => funext fun _ => by simp [op_apply]).trans (𝒜.act_congr (h.part A A () ()) (A.inj.mono fun i inj => ?_))
  have this (p u) : ((), p) = A.emb i u ↔ e i p = u := by rw [← inj.eq_iff, Prod.ext_iff, Prod.ext_iff, k]
  ext; simp only [Space.part, this]; simp [ite_and]

theorem monomials_emb (i) (u : Fin (Q i)) (e) : ((Space.monomials Q Unit).emb i (u.cast e)).2 = u := Fin.ext (Nat.mod_eq_of_lt u.2)

variable [Q.Linear]

theorem IsOpers.entries (h : IsOpers R T) {k : τ → ℕ} {c : ℕ} : Entries R (opersMatrix Z k (fun i => c * Q i) T) :=
  .of_fun (fun i (a : (ℕ × ℕ) × ℕ × ℕ) => (T i a.1 (X ^ a.2.1)).coeff a.2.2) (fun i a => a.2.1 ≤ c * Q i)
    (.of_forall fun _ p q => ⟨((p.2, q.2), q.1, p.1), q.1.2.le, rfl⟩)
    fun _ l => ((h _).poly (.X_pow ((Width.Linear.short.mul c).mono l))).coeffs _

theorem opers_congr (h : IsOpers R T) (e : ∀ᶠ i in τ.𝒰, ∀ j, ∀ p : Qbar[X], p.degree < (Nat.card κ * Q i : ℕ) → T i j p = T' i j p) :
    ℬ.opers κ κ' T = ℬ.opers κ κ' T' :=
  ℬ.op_congr _ _ h.entries <| e.mono fun _ e => Matrix.ext fun p q => congrArg (coeff · p.1) (e _ _ (by rw [degree_X_pow]; exact_mod_cast q.1.2))

namespace Widens
variable (w : 𝒜.Widens ℬ) (h : IsOpers R T)
include w h

theorem oper_opers (o : IsOper R S) (x) :
    𝒜.oper κ' κ'' S (ℬ.opers κ κ' T x) = ℬ.opers κ κ'' (fun i j p => S i (T i j p %ₘ X ^ (Nat.card κ' * Q i))) x := by
  rw [oper, w.op_eq _ _ o.block, opers, op_op _ _ _ _ (o.block.kronecker .one fun _ _ => RingClosed.mul) h.entries]
  congr 2; ext i p q
  simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, opersMatrix, operMatrix] using
    congrFun₂ (operMatrix_mul (k := fun i => Nat.card κ'' * Q i) (l := fun i => Nat.card κ' * Q i) (n := fun i => Nat.card κ * Q i)
      (S := fun i => T i (p.2, q.2)) (o.linear i)) p.1 q.1

theorem opers_oper (o : IsOper R S) (x) :
    ℬ.opers κ' κ'' T (𝒜.oper κ κ' S x) = ℬ.opers κ κ'' (fun i j p => T i j (S i p %ₘ X ^ (Nat.card κ' * Q i))) x := by
  rw [oper, w.op_eq _ _ o.block, opers, op_op _ _ _ _ h.entries (o.block.kronecker .one fun _ _ => RingClosed.mul)]
  congr 2; ext i p q
  simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, opersMatrix, operMatrix] using
    congrFun₂ (operMatrix_mul (k := fun i => Nat.card κ'' * Q i) (l := fun i => Nat.card κ' * Q i) (n := fun i => Nat.card κ * Q i)
      (T := fun i => T i (p.2, q.2)) (S := S) ((h fun _ => (p.2, q.2)).linear i)) p.1 q.1

theorem rem_opers (q : IsMonic R Q m s) (q' : IsMonic R Q m' t)
    (d : ∀ᶠ i in τ.𝒰, ∀ j, ∀ p : Qbar[X], p.degree < (Nat.card κ * Q i : ℕ) → m' i ∣ p → m i ∣ T i j p %ₘ X ^ (Nat.card κ' * Q i)) (x) :
    𝒜.rem κ' m (ℬ.opers κ κ' T x) = 𝒜.rem κ' m (ℬ.opers κ κ' T (𝒜.rem κ m' x)) := by
  rw [rem, rem, w.opers_oper h q'.rem, w.oper_opers h q.rem, w.oper_opers (fun j => (h j).comp ((IsOper.cut _).comp q'.rem)) q.rem]
  refine DFunLike.congr_fun (opers_congr (fun j => q.rem.comp ((IsOper.cut _).comp (h j))) (d.mono fun i d j p l => ?_)) x
  have l' := (degree_modByMonic_le_left (q := m' i)).trans_lt l
  refine modByMonic_eq_of_dvd_sub (q.1 i) ?_
  rw [cut_eq_self l', ← sub_modByMonic, ← ((h fun _ => j).linear i).map_sub]
  exact d j _ ((degree_sub_le ..).trans_lt (max_lt l l')) (dvd_sub_comm.1 (dvd_modByMonic_sub ..))

end Widens
end Acts
end RankTwoForms.Planes
