import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Vectors.Factors
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.Frames.Operators
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.Family

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian.Vectors
open Filter Matrix Polynomial

def plain (P : ℤ[X]) : Subgroup GalQ := (MulAction.toPermHom GalQ (P.rootSet Qbar)).ker

theorem mem_plain {P : ℤ[X]} (m : P.Monic) {σ : GalQ} : σ ∈ plain P ↔ ∀ a : Qbar, aeval a P = 0 → σ a = a :=
  ⟨fun h a e => congrArg Subtype.val (Equiv.congr_fun (MonoidHom.mem_ker.1 h) ⟨a, mem_rootSet.2 ⟨m.ne_zero, e⟩⟩),
    fun h => Equiv.ext fun a => Subtype.ext (h a (mem_rootSet.1 a.2).2)⟩

theorem isOpen_plain (P : ℤ[X]) : IsOpen (plain P : Set GalQ) :=
  Subgroup.isOpen_of_mem_nhds _ <| (eventually_fixed fun a : P.rootSet Qbar => a.1).mono fun _ h =>
    Equiv.ext fun a => Subtype.ext (congrFun h a)

theorem index_plain (P : ℤ[X]) : (plain P).index ≤ P.natDegree.factorial := by
  rw [plain, Subgroup.index_ker]
  exact (Subgroup.card_le_card_group _).trans (Nat.card_perm.trans_le (Nat.factorial_le (P.ncard_rootSet_le Qbar)))

variable {ℓ : ℕ} [Fact ℓ.Prime] {O : Type} [Ring O] [Algebra ℤ_[ℓ] O]

theorem semiconj_aeval {a b x : O} (h : a * x = x * b) (q : ℤ_[ℓ][X]) : aeval a q * x = x * aeval b q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, add_mul, mul_add, hp, hq]
  | monomial n c =>
    simp only [aeval_monomial, ← Algebra.smul_def, smul_mul_assoc, mul_smul_comm, (SemiconjBy.pow_right h.symm n).eq]

theorem exists_scalars {h c₀} (T : Order.Traced ℓ O) (H : Order.Frames h c₀) (I : Index) {w : Weil h c₀} {F : O}
    (r : Order.IsRoot w F (T.dag F)) : ∃ θ : Matrix (HomologyBasisIndex (8 * h)) (HomologyBasisIndex (8 * h)) ℤ_[ℓ] → O,
    (∀ (J) (s s' : Fin J → _), (∀ j, Scalar (H.D w).F (s j) ∧ Scalar (H.D w).F (s' j)) → ∑ j, s j * s' j = 1 →
      ∑ j, θ (s j) * θ (s' j) = 1) ∧
    ∀ s s' x, Scalar (H.D w).F s → Scalar (H.D w).F s' → Order.Linear (H.D w).F F x →
      (Algebra.ofId ℤ_[ℓ] O).mapMatrix s * x * (Algebra.ofId ℤ_[ℓ] O).mapMatrix s' =
        x.map (LinearMap.mulLeftRight ℤ_[ℓ] (θ s', θ s)) := by
  have := T.free
  obtain ⟨i⟩ := (I.𝒰 : Filter I).nonempty_of_neBot
  obtain ⟨y, l, one⟩ : ∃ y, Order.Linear (H.D w).F F y ∧ (intMat O (H.u w 2) * y).trace = 1 :=
    ⟨_, ((Order.operators T H (fun _ : I => w) (fun _ => F) fun _ => r).1 i).linear _, H.averageEntry (ℓ := ℓ) 1 r⟩
  set up : Matrix (HomologyBasisIndex (8 * h)) (HomologyBasisIndex (8 * h)) ℤ_[ℓ] →ₐ[ℤ_[ℓ]] _ := (Algebra.ofId ℤ_[ℓ] O).mapMatrix
  have e (q : ℤ_[ℓ][X]) : up (aeval (intMat ℤ_[ℓ] (H.D w).F) q) = aeval (intMat O (H.D w).F) q := by
    rw [← aeval_algHom_apply]; congr 2; ext; simp [up]
  have e' (q : ℤ_[ℓ][X]) : aeval (scalar (HomologyBasisIndex (8 * h)) F) q = scalar _ (aeval F q) :=
    aeval_algHom_apply (scalarAlgHom _ ℤ_[ℓ]) F q
  let θ : _ →ₗ[ℤ_[ℓ]] O := traceLinearMap _ _ _ ∘ₗ .mulLeft _ (intMat O (H.u w 2)) ∘ₗ .mulRight _ y ∘ₗ up.toLinearMap
  have key (q : ℤ_[ℓ][X]) : θ (aeval (intMat ℤ_[ℓ] (H.D w).F) q) = aeval F q := by
    change Matrix.trace (_ * (up _ * y)) = _
    rw [e, semiconj_aeval l.1, e', ← mul_assoc]
    conv_rhs => rw [← one_mul (aeval F q), ← one]
    simp only [Matrix.trace, diag, scalar_apply, mul_diagonal, Finset.sum_mul]
  refine ⟨θ, fun J s s' h k => ?_, ?_⟩
  · rw [← show θ 1 = 1 by simpa using key 1, ← k, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨⟨c, q, n, a⟩, c', q', n', b⟩ := h j
    refine smul_right_injective O (mul_ne_zero n n') ?_
    simp only [← map_smul, ← smul_mul_smul_comm, a, b, ← map_mul, key]
  · rintro s s' x ⟨c, q, n, a⟩ ⟨c', q', n', b⟩ l
    refine .trans (b := scalar _ (θ s') * x * scalar _ (θ s)) ?_ (by ext; simp)
    have A : up s * x = x * scalarAlgHom _ ℤ_[ℓ] (θ s) := smul_right_injective _ n <| by
      dsimp only
      rw [← smul_mul_assoc, ← mul_smul_comm, ← map_smul, ← map_smul, ← map_smul, a, e, key, semiconj_aeval l.1, e']; rfl
    have B : x * up s' = scalarAlgHom _ ℤ_[ℓ] (θ s') * x := smul_right_injective _ n' <| by
      dsimp only
      rw [← mul_smul_comm, ← smul_mul_assoc, ← map_smul, ← map_smul, ← map_smul, b, e, key, ← semiconj_aeval l.2, e']; rfl
    have C : Commute (scalarAlgHom _ ℤ_[ℓ] (θ s')) (up s) := by
      ext; simp [up, Algebra.commutes]
    rw [mul_assoc, B, ← C.left_comm, A, mul_assoc]; rfl

theorem cut_prod {α β : Type} {𝓕 : Filter α} {J : ℕ} {u u' : Fin J → α → O} (one : ∀ᶠ i in 𝓕, ∑ j, u j i * u' j i = 1)
    {R : β → (α → O) → Prop} {l : List β} {d : List (α → O)}
    (h : l.Forall₂ (fun x y => ∀ j k, R x fun i => u' j i * y i * u k i) d) (n : d ≠ []) (G : (α → O) → Prop)
    (sum : ∀ (f : Fin J → α → O) z, (∀ j, G (f j)) → (∀ᶠ i in 𝓕, ∑ j, f j i = z i) → G z)
    (all : ∀ d, l.Forall₂ R d → G d.prod) (j k) : G fun i => u' j i * d.prod i * u k i := by
  induction h generalizing G j with
  | nil => exact (n rfl).elim
  | @cons x y l d a h ih =>
    rcases eq_or_ne d [] with rfl | n
    · cases h
      simpa using all _ (.cons (a j k) .nil)
    refine sum _ _ (fun m => ih n (fun z => G fun i => u' j i * y i * u m i * z i)
      (fun f z h e => sum _ _ h (e.mono fun i e => by rw [← Finset.mul_sum, e]))
      (fun d h => all _ (.cons (a j m) h)) m) (one.mono fun i e => ?_)
    simpa only [Finset.mul_sum, Finset.sum_mul, mul_assoc, one_mul, List.prod_cons, Pi.mul_apply] using
      congrArg (u' j i * y i * · * d.prod i * u k i) e

theorem abs_entry_le {ι : Type} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι ℤ} {c : ℝ}
    (h : ∀ a, ‖intMat ℝ N *ᵥ a‖ ≤ c * ‖a‖) (j k) : |(N j k : ℝ)| ≤ c := by
  simpa [Pi.norm_single] using (norm_le_pi_norm _ j).trans (h (Pi.single k 1))

variable {M : Moduli ℓ} {g : ℕ} {hg : 0 < g} {x : (M.theta hg).Pt} {v : AlgebraicPrime} {e : Qbar →+* ℂ}

theorem exists_reduced_at (hv : v.p = 0) (he : ∀ a, v.abs a = ‖e a‖) : ∃ U : GL (HomologyBasisIndex g) ℤ,
    ((M.theta hg).betti x v).val = (M.family g).betti x.1 e * intMat ℤ_[ℓ] U.val ∧ ∀ a,
      ‖a‖ ≤ (M.theta hg).skew x v * ‖(M.family g).period (e ∘ x.1) (intMat ℝ U.val *ᵥ a)‖ ∧
      ‖(M.family g).period (e ∘ x.1) (intMat ℝ U.val *ᵥ a)‖ ≤ (M.theta hg).skew x v * ‖a‖ := by
  have B := M.basic hg
  have r := B.isReduced hg (x.2.map (Curves.emb v))
  have cc : (starRingEnd ℂ).comp ((starRingEnd ℂ).comp e) = e := by ext; simp
  rcases Curves.emb_eq_or hv he with h | h
  · subst h
    exact ⟨_, Moduli.theta_betti hv, r⟩
  obtain ⟨S, n, a⟩ := B.betti_conj x.2 (Curves.emb v)
  obtain ⟨S', -, b⟩ := B.betti_conj x.2 e
  rw [h] at b cc
  have : S * S' = 1 := Matrix.map_injective (Int.cast_injective (α := ℤ_[ℓ])) <| (B.isUnit_betti x.2 e).mul_left_cancel <| by
    rw [cc] at a
    change _ * intMat _ _ = _
    rw [intMat_mul, ← mul_assoc, a, b]; simp
  refine ⟨⟨S, S', this, mul_eq_one_comm.1 this⟩ * (M.family g).reduced (Curves.emb v ∘ x.1), ?_, fun t => ?_⟩
  · rw [Moduli.theta_betti hv, ← a, cc, Units.val_mul, intMat_mul, mul_assoc]
  · rw [Units.val_mul, intMat_mul, ← mulVec_mulVec, ← cc, RingHom.coe_comp, Function.comp_assoc, n]
    exact r t

theorem integer_matrices {σ : GalQ} {f : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ} {B G : GL (HomologyBasisIndex g) ℤ_[ℓ]} {s s'} {r c : ℝ} (hv : v.p = 0)
    (he : ∀ a, v.abs a = ‖e (σ a)‖) (u : IsUnit f)
    (len : ∀ a, ‖a‖ ≤ r * ‖(M.family g).period (e ∘ x.1) (intMat ℝ f *ᵥ a)‖ ∧
      ‖(M.family g).period (e ∘ x.1) (intMat ℝ f *ᵥ a)‖ ≤ r * ‖a‖)
    (hB : B.val = (M.family g).betti x.1 e * intMat ℤ_[ℓ] f) (hG : G.val = (M.family g).gal σ x.1 * B.val)
    (h : (M.family g).IsHomAt (M.family g) (σ ∘ x.1) x.1 e c (B.val * s * G⁻¹.val))
    (h' : (M.family g).IsHomAt (M.family g) x.1 (σ ∘ x.1) e c (G.val * s' * B⁻¹.val)) :
    ∃ N : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ × Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ, (∀ j k, |(N.1 j k : ℝ)| ≤ (M.theta hg).skew x v * c * r) ∧
      (∀ j k, |(N.2 j k : ℝ)| ≤ (M.theta hg).skew x v * c * r) ∧
      intMat ℤ_[ℓ] N.1 * ((M.theta hg).betti x v)⁻¹.val = s * B⁻¹.val ∧
      ((M.theta hg).betti x v).val * intMat ℤ_[ℓ] N.2 = B.val * s' := by
  obtain ⟨U, eq, red⟩ := exists_reduced_at (x := x) (e := e.comp σ) hv he
  obtain ⟨f, rfl⟩ := u
  have c0 := h.nonneg
  have s0 := zero_le_one.trans ((M.theta hg).one_le_skew x v)
  have r0 : 0 ≤ r := by
    simpa [Pi.norm_single] using (norm_nonneg _).trans (len (Pi.single (.inl ⟨0, hg⟩) 1)).2
  obtain ⟨k, L, n, a, b⟩ := h
  obtain ⟨k', L', n', a', b'⟩ := h'
  rw [(M.basic hg).betti_gal x.2, (Units.eq_mul_inv_iff_mul_eq _).2 hG.symm] at b b'
  refine ⟨(f⁻¹.val * (k * U.val), U⁻¹.val * (k' * f.val)), abs_entry_le fun t => (len _).1.trans ?_,
    abs_entry_le fun t => (red _).1.trans ?_, ?_, ?_⟩
  · rw [mulVec_mulVec, ← intMat_mul, Units.mul_inv_cancel_left, intMat_mul, ← mulVec_mulVec, ← a]
    exact (mul_le_mul_of_nonneg_left (L.le_of_opNorm_le_of_le n (red t).2) r0).trans_eq (by ring)
  · rw [mulVec_mulVec, ← intMat_mul, Units.mul_inv_cancel_left, intMat_mul, ← mulVec_mulVec]
    exact (mul_le_mul_of_nonneg_left ((congrArg _ (a' _).symm).trans_le (L'.le_of_opNorm_le_of_le n' (len t).2)) s0).trans_eq
      (by ring)
  · simp only [mul_assoc, Units.inv_mul_cancel_left] at b
    rw [Units.mul_inv_eq_iff_eq_mul, eq, ← Units.mul_right_inj B]
    conv_lhs => rw [hB, mul_assoc, ← intMat_mul, Units.mul_inv_cancel_left, intMat_mul, ← mul_assoc, ← b]
    simp only [mul_assoc]
  · simp only [mul_assoc, Units.mul_right_inj] at b'
    rw [eq, mul_assoc, ← intMat_mul, Units.mul_inv_cancel_left, intMat_mul, ← mul_assoc, ← (Units.eq_inv_mul_iff_mul_eq _).1 b']
    simp only [mul_assoc, ← hB, Units.inv_mul, mul_one]

end ShtukaTheory.Abelian.Vectors
