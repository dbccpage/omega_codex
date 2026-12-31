import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.Defs
import Gln.ForMathlib.Compatibility.MemLp
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation IsLocalRing MvPolynomial

noncomputable section
namespace FramedDeformation.ResiduePoint₂
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {I : Type}

def th (c₀ : I → OE E) : MvPolynomial I (OE E) →+* kl l :=
  (rs E).comp (aeval c₀ : MvPolynomial I (OE E) →ₐ[OE E] OE E).toRingHom
def mm (c₀ : I → OE E) : Ideal (MvPolynomial I (OE E)) := RingHom.ker (th c₀)

theorem mem_residueIdeal_iff_norm_lt_one {c₀ : I → OE E} {p : MvPolynomial I (OE E)} :
    p ∈ mm c₀ ↔ ‖((aeval c₀ p : OE E) : Ql l)‖ < 1 := by
  rw [mm, RingHom.mem_ker]
  exact residue_eq_zero_iff_norm_lt_one₃
theorem C_mem {c₀ : I → OE E} {o : OE E} (h : ‖(o : Ql l)‖ < 1) :
    (C o : MvPolynomial I (OE E)) ∈ mm c₀ := mem_residueIdeal_iff_norm_lt_one.2 (by simpa using h)
theorem X_mem (c₀ : I → OE E) (i : I) : (X i - C (c₀ i) : MvPolynomial I (OE E)) ∈ mm c₀ :=
  mem_residueIdeal_iff_norm_lt_one.2 (by simp)
theorem sub_C_mem (c₀ : I → OE E) (p : MvPolynomial I (OE E)) :
    p - C (aeval c₀ p) ∈ mm c₀ := mem_residueIdeal_iff_norm_lt_one.2 (by simp)

instance (c₀ : I → OE E) : (mm c₀).IsMaximal := by
  refine Ideal.isMaximal_iff.2 ⟨fun h => ?_, fun J x hJ hx hxJ => ?_⟩
  · have := mem_residueIdeal_iff_norm_lt_one.1 h
    simp at this
  · have h1 : IsUnit (aeval c₀ x : OE E) := unit_iff.2 fun h => hx (mem_residueIdeal_iff_norm_lt_one.2 h)
    have h2 : C (aeval c₀ x) ∈ J := by
      simpa using sub_mem hxJ (hJ (sub_C_mem c₀ x))
    have h3 : J = ⊤ := Ideal.eq_top_of_isUnit_mem _ h2 (h1.map C)
    simp [h3]

theorem rr_aeval_eq_th (A : CompleteNoetherianLocalAlgebra E) {c₀ : I → OE E} {y : I → A.R}
    (hy : ∀ i, y i - algebraMap _ _ (c₀ i) ∈ maximalIdeal A.R) (p : MvPolynomial I (OE E)) :
    rr A (aeval y p) = th c₀ p := by
  have : (rr A).comp (aeval y : MvPolynomial I (OE E) →ₐ[OE E] A.R).toRingHom = th c₀ := by
    refine MvPolynomial.ringHom_ext (fun o => ?_) fun i => ?_
    · simp [th, residueMap_algebraMap₃]
    · simpa [th] using (residueMap_eq_iff_sub_mem_maximalIdeal A).2 (hy i)
  exact RingHom.congr_fun this p
theorem aeval_mem (A : CompleteNoetherianLocalAlgebra E) {c₀ : I → OE E} {y : I → A.R}
    (hy : ∀ i, y i - algebraMap _ _ (c₀ i) ∈ maximalIdeal A.R) (p : MvPolynomial I (OE E)) :
    aeval y p ∈ maximalIdeal A.R ↔ p ∈ mm c₀ := by
  rw [← ker_residueMap, RingHom.mem_ker, rr_aeval_eq_th A hy, mm, RingHom.mem_ker]

theorem th_range (c₀ : I → OE E) : (th c₀).range = (rs E).range := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨o, rfl⟩
    exact ⟨C o, by simp [th]⟩

abbrev Kf (c₀ : I → OE E) : Type := MvPolynomial I (OE E) ⧸ mm c₀
instance (c₀ : I → OE E) : Field (Kf c₀) := Ideal.Quotient.field _

abbrev ResidueDualNumbers (c₀ : I → OE E) : Type := TrivSqZeroExt (Kf c₀) (Kf c₀)

def ResidueFieldEquivRange (c₀ : I → OE E) : Kf c₀ ≃+* (rs E).range :=
  (RingHom.quotientKerEquivRange (th c₀)).trans (RingEquiv.subringCongr (th_range c₀))

theorem K_card (c₀ : I → OE E) : Nat.card (Kf c₀) = Nat.card (rs E).range :=
  Nat.card_congr (ResidueFieldEquivRange c₀).toEquiv

def bb (c₀ : I → OE E) : Ideal (ResidueDualNumbers c₀) :=
  RingHom.ker (TrivSqZeroExt.fstHom (Kf c₀) (Kf c₀) (Kf c₀)).toRingHom

theorem mem_dualNumberIdeal_iff_fst_eq_zero {c₀ : I → OE E} {d : ResidueDualNumbers c₀} : d ∈ bb c₀ ↔ d.fst = 0 := by
  rw [bb, RingHom.mem_ker]
  rfl

theorem bb_sq_eq_bot (c₀ : I → OE E) : bb c₀ ^ 2 = ⊥ := by
  rw [eq_bot_iff, pow_two, Ideal.mul_le]
  intro a ha b hb
  rw [Ideal.mem_bot]
  refine TrivSqZeroExt.ext ?_ ?_
  · simp [mem_dualNumberIdeal_iff_fst_eq_zero.1 ha]
  · simp [mem_dualNumberIdeal_iff_fst_eq_zero.1 ha, mem_dualNumberIdeal_iff_fst_eq_zero.1 hb]

theorem alg_fst (c₀ : I → OE E) (o : OE E) :
    (algebraMap (OE E) (ResidueDualNumbers c₀) o).fst = Ideal.Quotient.mk _ (C o) := rfl
theorem alg_snd (c₀ : I → OE E) (o : OE E) : (algebraMap (OE E) (ResidueDualNumbers c₀) o).snd = 0 := rfl

def ev (c₀ : I → OE E) (v : I → Kf c₀) : I → ResidueDualNumbers c₀ := fun i =>
  TrivSqZeroExt.inl (Ideal.Quotient.mk _ (X i)) + TrivSqZeroExt.inr (v i)
def psi (c₀ : I → OE E) (v : I → Kf c₀) : MvPolynomial I (OE E) →ₐ[OE E] ResidueDualNumbers c₀ := aeval (ev c₀ v)

theorem fst_psi (c₀ : I → OE E) (v : I → Kf c₀) (p : MvPolynomial I (OE E)) :
    (psi c₀ v p).fst = Ideal.Quotient.mk _ p := by
  have : (TrivSqZeroExt.fstHom (OE E) (Kf c₀) (Kf c₀)).comp (psi c₀ v) =
      Ideal.Quotient.mkₐ (OE E) (mm c₀) := MvPolynomial.algHom_ext fun i => by
    simp [psi, ev]
  exact AlgHom.congr_fun this p

def EpsilonCoefficient (c₀ : I → OE E) (v : I → Kf c₀) (p : MvPolynomial I (OE E)) : Kf c₀ := (psi c₀ v p).snd

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem tangentForm_add₂ (c₀ : I → OE E) (v : I → Kf c₀) (p q : MvPolynomial I (OE E)) :
    EpsilonCoefficient c₀ v (p + q) = EpsilonCoefficient c₀ v p + EpsilonCoefficient c₀ v q := by simp [EpsilonCoefficient]
theorem Lv_mul_leibniz (c₀ : I → OE E) (v : I → Kf c₀) (p q : MvPolynomial I (OE E)) :
    EpsilonCoefficient c₀ v (p * q) = Ideal.Quotient.mk _ p * EpsilonCoefficient c₀ v q + Ideal.Quotient.mk _ q * EpsilonCoefficient c₀ v p := by
  simp only [EpsilonCoefficient, map_mul, TrivSqZeroExt.snd_mul, fst_psi, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  ring
theorem Lv_C_eq_zero (c₀ : I → OE E) (v : I → Kf c₀) (o : OE E) : EpsilonCoefficient c₀ v (C o) = 0 := by
  have : psi c₀ v (C o) = algebraMap _ _ o := by simp [psi, ← MvPolynomial.algebraMap_eq]
  rw [EpsilonCoefficient, this, alg_snd]
theorem Lv_X_eq_apply (c₀ : I → OE E) (v : I → Kf c₀) (i : I) : EpsilonCoefficient c₀ v (X i) = v i := by
  simp [EpsilonCoefficient, psi, ev]
theorem Lv_smul_add (c₀ : I → OE E) (p : MvPolynomial I (OE E)) (c : Kf c₀) (v v' : I → Kf c₀) :
    EpsilonCoefficient c₀ (c • v + v') p = c * EpsilonCoefficient c₀ v p + EpsilonCoefficient c₀ v' p := by
  induction p using MvPolynomial.induction_on with
  | C o => simp [Lv_C_eq_zero]
  | add p q hp hq => simp only [tangentForm_add₂, hp, hq]; ring
  | mul_X p i hp => simp only [Lv_mul_leibniz, Lv_X_eq_apply, hp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
theorem psi_eq_zero {c₀ : I → OE E} {v : I → Kf c₀} {p : MvPolynomial I (OE E)} :
    psi c₀ v p = 0 ↔ p ∈ mm c₀ ∧ EpsilonCoefficient c₀ v p = 0 := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← fst_psi c₀ v]
  exact ⟨fun h => by simp [EpsilonCoefficient, h], fun h => TrivSqZeroExt.ext h.1 h.2⟩

end FramedDeformation.ResiduePoint₂
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation IsLocalRing MvPolynomial FramedDeformation.ResiduePoint₂

noncomputable section
namespace FramedDeformation.DualNumberTangentRank
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {I κ : Type}

theorem K_fin (fd : FiniteDimensional ℚ_[l] E) (c₀ : I → OE E) : Finite (Kf c₀) :=
  have : Finite (rs E).range := (oEx l E fd).1
  Finite.of_equiv _ (ResidueFieldEquivRange c₀).symm.toEquiv

theorem D_res (c₀ : I → OE E) (r : ResidueDualNumbers c₀) : ∃ o : OE E, r - algebraMap _ _ o ∈ bb c₀ := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective r.fst
  refine ⟨aeval c₀ p, mem_dualNumberIdeal_iff_fst_eq_zero.2 ?_⟩
  rw [TrivSqZeroExt.fst_sub, alg_fst, ← hp, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (sub_C_mem c₀ p)
theorem D_lam (c₀ : I → OE E) (o : OE E) (h : ‖(o : Ql l)‖ < 1) :
    algebraMap _ (ResidueDualNumbers c₀) o = 0 :=
  TrivSqZeroExt.ext ((alg_fst c₀ o).trans (Ideal.Quotient.eq_zero_iff_mem.2 (C_mem h))) (alg_snd c₀ o)

def DualNumbersObject (fd : FiniteDimensional ℚ_[l] E) (c₀ : I → OE E) : CompleteNoetherianLocalAlgebra E :=
  have := K_fin fd c₀
  have : Finite (ResidueDualNumbers c₀) := inferInstanceAs (Finite (Kf c₀ × Kf c₀))
  have : IsNoetherianRing (ResidueDualNumbers c₀) := isNoetherian_of_finite _ _
  artinianCompleteLocal (bb_sq_eq_bot c₀) (fun o h => by rw [D_lam c₀ o h]; exact zero_mem _) (D_res c₀)

theorem maximalIdeal_Dc_eq_bb (fd : FiniteDimensional ℚ_[l] E) (c₀ : I → OE E) :
    maximalIdeal (DualNumbersObject fd c₀).R = bb c₀ :=
  have := K_fin fd c₀
  have : Finite (ResidueDualNumbers c₀) := inferInstanceAs (Finite (Kf c₀ × Kf c₀))
  have : IsNoetherianRing (ResidueDualNumbers c₀) := isNoetherian_of_finite _ _
  artinianCompleteLocal_max (bb_sq_eq_bot c₀) (fun o h => by rw [D_lam c₀ o h]; exact zero_mem _) (D_res c₀)

theorem maximalIdeal_Dc_sq_eq_bot (fd : FiniteDimensional ℚ_[l] E) (c₀ : I → OE E) :
    maximalIdeal (DualNumbersObject fd c₀).R ^ 2 = ⊥ := by
  rw [maximalIdeal_Dc_eq_bb]; exact bb_sq_eq_bot c₀
theorem lam_Dc_eq_bot (fd : FiniteDimensional ℚ_[l] E) (c₀ : I → OE E) : lam (DualNumbersObject fd c₀) = ⊥ := by
  rw [lam, Ideal.span_eq_bot]
  rintro _ ⟨o, ho, rfl⟩
  exact D_lam c₀ o ho
theorem card_Dc_eq_card_sq (fd : FiniteDimensional ℚ_[l] E) (c₀ : I → OE E) :
    Nat.card (DualNumbersObject fd c₀).R = Nat.card (rs E).range ^ 2 := by
  change Nat.card (Kf c₀ × Kf c₀) = _
  rw [Nat.card_prod, K_card, pow_two]

def TangentVectors (c₀ : I → OE E) (J : Set (MvPolynomial I (OE E))) (J' : κ → Set (MvPolynomial I (OE E))) :
    Set (I → Kf c₀) :=
  {v | (∀ p ∈ J, psi c₀ v p = 0) ∧ ∃ n, ∀ p ∈ J' n, psi c₀ v p = 0}

theorem ev_sol (fd : FiniteDimensional ℚ_[l] E) {c₀ : I → OE E} {J : Set (MvPolynomial I (OE E))}
    {J' : κ → Set (MvPolynomial I (OE E))} {v : I → Kf c₀} :
    (ev c₀ v : I → (DualNumbersObject fd c₀).R) ∈ Sol c₀ J J' (DualNumbersObject fd c₀) ↔ v ∈ TangentVectors c₀ J J' := by
  constructor
  · rintro ⟨_, h2, h3⟩
    obtain ⟨n, hn⟩ := h3 2
    refine ⟨h2, n, fun p hp => ?_⟩
    have := hn p hp
    rw [maximalIdeal_Dc_sq_eq_bot] at this
    exact this
  · rintro ⟨h2, n, hn⟩
    refine ⟨fun i => ?_, h2, fun K => ⟨n, fun p hp => ?_⟩⟩
    · rw [maximalIdeal_Dc_eq_bb]
      refine mem_dualNumberIdeal_iff_fst_eq_zero.2 ?_
      have : (ev c₀ v i - algebraMap _ _ (c₀ i) : ResidueDualNumbers c₀).fst = 0 := by
        have e1 : (ev c₀ v i).fst = Ideal.Quotient.mk _ (X i) := by simp [ev]
        rw [TrivSqZeroExt.fst_sub, alg_fst, e1, ← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (X_mem c₀ i)
      exact this
    · have : aeval (ev c₀ v) p = (0 : ResidueDualNumbers c₀) := hn p hp
      change aeval (ev c₀ v) p ∈ _
      rw [this]
      exact zero_mem _

theorem tangentForm_zero₂ (c₀ : I → OE E) (p : MvPolynomial I (OE E)) : EpsilonCoefficient c₀ 0 p = 0 := by
  have := Lv_smul_add c₀ p 1 0 0
  simpa using this

def Tm (c₀ : I → OE E) (J : Set (MvPolynomial I (OE E))) (J' : κ → Set (MvPolynomial I (OE E)))
    (hd : ∀ n n', ∃ n'', J' n'' ⊆ J' n ∩ J' n') (hJ : ∀ p ∈ J, p ∈ mm c₀)
    (hn : ∃ n, ∀ p ∈ J' n, p ∈ mm c₀) : Submodule (Kf c₀) (I → Kf c₀) where
  carrier := TangentVectors c₀ J J'
  zero_mem' := by
    obtain ⟨n, hn⟩ := hn
    exact ⟨fun p hp => psi_eq_zero.2 ⟨hJ p hp, tangentForm_zero₂ c₀ p⟩,
      n, fun p hp => psi_eq_zero.2 ⟨hn p hp, tangentForm_zero₂ c₀ p⟩⟩
  add_mem' := by
    rintro v v' ⟨h1, n, h2⟩ ⟨h1', n', h2'⟩
    have e : ∀ p, psi c₀ v p = 0 → psi c₀ v' p = 0 → psi c₀ (v + v') p = 0 := fun p a b => by
      obtain ⟨a1, a2⟩ := psi_eq_zero.1 a
      refine psi_eq_zero.2 ⟨a1, ?_⟩
      have := Lv_smul_add c₀ p 1 v v'
      rw [one_smul] at this
      rw [this, a2, (psi_eq_zero.1 b).2]
      simp
    obtain ⟨m, hm⟩ := hd n n'
    exact ⟨fun p hp => e p (h1 p hp) (h1' p hp),
      m, fun p hp => e p (h2 p (hm hp).1) (h2' p (hm hp).2)⟩
  smul_mem' := by
    rintro c v ⟨h1, n, h2⟩
    have e : ∀ p, psi c₀ v p = 0 → psi c₀ (c • v) p = 0 := fun p a => by
      obtain ⟨a1, a2⟩ := psi_eq_zero.1 a
      refine psi_eq_zero.2 ⟨a1, ?_⟩
      have := Lv_smul_add c₀ p c v 0
      rw [add_zero] at this
      rw [this, a2, tangentForm_zero₂]
      simp
    exact ⟨fun p hp => e p (h1 p hp), n, fun p hp => e p (h2 p hp)⟩

theorem T_rank (fd : FiniteDimensional ℚ_[l] E) (c₀ : I → OE E) (J : Set (MvPolynomial I (OE E)))
    (J' : κ → Set (MvPolynomial I (OE E))) (hd : ∀ n n', ∃ n'', J' n'' ⊆ J' n ∩ J' n')
    (hJ : ∀ p ∈ J, p ∈ mm c₀) (hn : ∃ n, ∀ p ∈ J' n, p ∈ mm c₀) (h : ℕ)
    (hc : (Sol c₀ J J' (DualNumbersObject fd c₀)).Finite ∧ (Sol c₀ J J' (DualNumbersObject fd c₀)).ncard ≤ Nat.card (rs E).range ^ h) :
    Finite (Tm c₀ J J' hd hJ hn) ∧ Module.finrank (Kf c₀) (Tm c₀ J J' hd hJ hn) ≤ h := by
  have := K_fin fd c₀
  have := hc.1.to_subtype
  let φ : Tm c₀ J J' hd hJ hn → Sol c₀ J J' (DualNumbersObject fd c₀) := fun v => ⟨ev c₀ v.1, (ev_sol fd).2 v.2⟩
  have hφ : Function.Injective φ := fun v v' e => by
    refine Subtype.ext (funext fun i => ?_)
    have h1 : ev c₀ v.1 i = ev c₀ v'.1 i := congrFun (congrArg Subtype.val e) i
    simpa [ev] using congrArg TrivSqZeroExt.snd h1
  have hf : Finite (Tm c₀ J J' hd hJ hn) := Finite.of_injective φ hφ
  refine ⟨hf, ?_⟩
  have h1 : Nat.card (Tm c₀ J J' hd hJ hn) ≤ Nat.card (rs E).range ^ h :=
    (Nat.card_le_card_of_injective φ hφ).trans ((Nat.card_coe_set_eq _).le.trans hc.2)
  have := Fintype.ofFinite (Kf c₀)
  have := Fintype.ofFinite (Tm c₀ J J' hd hJ hn)
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := Kf c₀), ← K_card c₀,
    Nat.card_eq_fintype_card] at h1
  exact (Nat.pow_le_pow_iff_right Fintype.one_lt_card).1 h1

end FramedDeformation.DualNumberTangentRank
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation IsLocalRing MvPolynomial FramedDeformation.ResiduePoint₂ FramedDeformation.DualNumberTangentRank

noncomputable section
namespace FramedDeformation.TangentForm
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {I κ : Type}

def SmallConstantsIdeal (E : Cf l) (I : Type) : Ideal (MvPolynomial I (OE E)) :=
  Ideal.span (C '' {o : OE E | ‖(o : Ql l)‖ < 1})

def MaximalIdealGeneratorSet (c₀ : I → OE E) : Set (MvPolynomial I (OE E)) :=
  Set.range (fun i => X i - C (c₀ i)) ∪ C '' {o : OE E | ‖(o : Ql l)‖ < 1}

theorem residueIdeal_le_span_generators (c₀ : I → OE E) : mm c₀ ≤ Ideal.span (MaximalIdealGeneratorSet c₀) := by
  intro p hp
  let Z : Ideal (MvPolynomial I (OE E)) := Ideal.span (Set.range fun i => X i - C (c₀ i))
  have e : Ideal.Quotient.mkₐ (OE E) Z = (Algebra.ofId (OE E) _).comp
      (aeval c₀ : MvPolynomial I (OE E) →ₐ[OE E] OE E) := MvPolynomial.algHom_ext fun i => by
    simp only [Ideal.Quotient.mkₐ_eq_mk, AlgHom.comp_apply, aeval_X]
    exact Ideal.Quotient.eq.2 (Ideal.subset_span ⟨i, rfl⟩)
  have h1 : p - C (aeval c₀ p) ∈ Z := Ideal.Quotient.eq.1 (AlgHom.congr_fun e p)
  have h2 : Z ≤ Ideal.span (MaximalIdealGeneratorSet c₀) := Ideal.span_mono Set.subset_union_left
  have h3 : C (aeval c₀ p) ∈ Ideal.span (MaximalIdealGeneratorSet c₀) :=
    Ideal.subset_span (Or.inr ⟨_, mem_residueIdeal_iff_norm_lt_one.1 hp, rfl⟩)
  simpa using add_mem (h2 h1) h3

theorem form_eq (c₀ : I → OE E) (f : mm c₀ →ₗ[MvPolynomial I (OE E)] Kf c₀)
    (hW : ∀ (o : OE E) (h : ‖(o : Ql l)‖ < 1), f ⟨C o, C_mem h⟩ = 0)
    (q : MvPolynomial I (OE E)) (hq : q ∈ mm c₀) :
    f ⟨q, hq⟩ = EpsilonCoefficient c₀ (fun i => f ⟨X i - C (c₀ i), X_mem c₀ i⟩) q := by
  set v : I → Kf c₀ := fun i => f ⟨X i - C (c₀ i), X_mem c₀ i⟩
  have hs : ∀ a b, EpsilonCoefficient c₀ v (a - b) = EpsilonCoefficient c₀ v a - EpsilonCoefficient c₀ v b := fun a b => by simp [EpsilonCoefficient]
  have key : ∀ x ∈ Ideal.span (MaximalIdealGeneratorSet c₀), ∃ hm : x ∈ mm c₀, f ⟨x, hm⟩ = EpsilonCoefficient c₀ v x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩ | ⟨o, ho, rfl⟩
      · exact ⟨X_mem c₀ i, by rw [hs, Lv_X_eq_apply, Lv_C_eq_zero, sub_zero]⟩
      · exact ⟨C_mem ho, (hW o ho).trans (Lv_C_eq_zero c₀ v o).symm⟩
    | zero => exact ⟨zero_mem _, (map_zero f).trans (by simp [EpsilonCoefficient])⟩
    | add x y _ _ hx hy =>
      obtain ⟨h1, e1⟩ := hx
      obtain ⟨h2, e2⟩ := hy
      exact ⟨add_mem h1 h2, by rw [tangentForm_add₂, ← e1, ← e2, ← map_add]; rfl⟩
    | smul a x _ hx =>
      obtain ⟨h1, e1⟩ := hx
      refine ⟨Ideal.mul_mem_left _ a h1, ?_⟩
      have e2 : (⟨a • x, Ideal.mul_mem_left _ a h1⟩ : mm c₀) = a • ⟨x, h1⟩ := rfl
      rw [e2, map_smul, e1, smul_eq_mul, Lv_mul_leibniz, Ideal.Quotient.eq_zero_iff_mem.2 h1, zero_mul, add_zero]
      rfl
  exact (key q (residueIdeal_le_span_generators c₀ hq)).2

def EpsilonCoefficientLinear (c₀ : I → OE E) (p : MvPolynomial I (OE E)) : (I → Kf c₀) →ₗ[Kf c₀] Kf c₀ where
  toFun v := EpsilonCoefficient c₀ v p
  map_add' v v' := by simpa using Lv_smul_add c₀ p 1 v v'
  map_smul' c v := by simpa [tangentForm_zero₂] using Lv_smul_add c₀ p c v 0

set_option synthInstance.maxHeartbeats 400000 in
theorem tangent (fd : FiniteDimensional ℚ_[l] E) (c₀ : I → OE E) (J : Set (MvPolynomial I (OE E)))
    (J' : κ → Set (MvPolynomial I (OE E))) (hd : ∀ n n', ∃ n'', J' n'' ⊆ J' n ∩ J' n')
    (hJ : ∀ p ∈ J, p ∈ mm c₀) (hn : ∃ n, ∀ p ∈ J' n, p ∈ mm c₀) (h : ℕ)
    (hc : (Sol c₀ J J' (DualNumbersObject fd c₀)).Finite ∧ (Sol c₀ J J' (DualNumbersObject fd c₀)).ncard ≤ Nat.card (rs E).range ^ h) :
    ∃ t : Fin h → MvPolynomial I (OE E), (∀ j, t j ∈ mm c₀) ∧ ∀ n, (∀ p ∈ J' n, p ∈ mm c₀) →
      mm c₀ ≤ Ideal.span (Set.range t) ⊔
        (SmallConstantsIdeal E I ⊔ (mm c₀ ^ 2 ⊔ (Ideal.span J ⊔ Ideal.span (J' n)))) := by
  obtain ⟨hfin, hrk⟩ := T_rank fd c₀ J J' hd hJ hn h hc
  have := K_fin fd c₀
  set T := Tm c₀ J J' hd hJ hn with hT
  have : FiniteDimensional (Kf c₀) T := Module.Finite.of_finite
  let τ : mm c₀ → Module.Dual (Kf c₀) T := fun q => (EpsilonCoefficientLinear c₀ q.1).comp T.subtype
  obtain ⟨s, hs⟩ := NilpotentGeneration.span_fin (K := Kf c₀) τ h (by rwa [Subspace.dual_finrank_eq])
  refine ⟨fun j => (s j).1, fun j => (s j).2, fun n hn' p hp => ?_⟩
  set Nn := SmallConstantsIdeal E I ⊔ (mm c₀ ^ 2 ⊔ (Ideal.span J ⊔ Ideal.span (J' n))) with hNn
  obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun (Kf c₀)).1 (hs ⟨p, hp⟩)
  choose a ha using fun j => Ideal.Quotient.mk_surjective (c j)
  have hp' : p - ∑ j, a j * (s j).1 ∈ mm c₀ :=
    sub_mem hp (sum_mem fun j _ => Ideal.mul_mem_left _ _ (s j).2)
  by_cases hN : p - ∑ j, a j * (s j).1 ∈ Nn
  · have e : p = ∑ j, a j * (s j).1 + (p - ∑ j, a j * (s j).1) := by ring
    rw [e]
    exact add_mem (Ideal.mem_sup_left (sum_mem fun j _ => Ideal.mul_mem_left _ _
      (Ideal.subset_span ⟨j, rfl⟩))) (Ideal.mem_sup_right hN)
  exfalso
  have h2 : mm c₀ ^ 2 ≤ Nn := le_sup_left.trans le_sup_right
  have h3 : SmallConstantsIdeal E I ≤ Nn := le_sup_left
  have h4 : Ideal.span J ≤ Nn := (le_sup_left.trans le_sup_right).trans le_sup_right
  have h5 : Ideal.span (J' n) ≤ Nn := (le_sup_right.trans le_sup_right).trans le_sup_right
  obtain ⟨f, hf0, hf1⟩ := NilpotentGeneration.form_ex (mm c₀) Nn h2 hp' hN
  have hfe := form_eq c₀ f fun o ho => hf0 _ _ (h3 (Ideal.subset_span ⟨o, ho, rfl⟩))
  set v : I → Kf c₀ := fun i => f ⟨X i - C (c₀ i), X_mem c₀ i⟩ with hv
  have hvT : v ∈ T := ⟨fun q hq => psi_eq_zero.2 ⟨hJ q hq, (hfe q (hJ q hq)).symm.trans
      (hf0 q (hJ q hq) (h4 (Ideal.subset_span hq)))⟩,
    n, fun q hq => psi_eq_zero.2 ⟨hn' q hq, (hfe q (hn' q hq)).symm.trans
      (hf0 q (hn' q hq) (h5 (Ideal.subset_span hq)))⟩⟩
  apply hf1
  rw [hfe _ hp']
  have e1 : EpsilonCoefficient c₀ v p = ∑ j, c j * EpsilonCoefficient c₀ v (s j).1 := by
    have := LinearMap.congr_fun hc' ⟨v, hvT⟩
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Function.comp, smul_eq_mul] at this
    exact this.symm
  have e2 : ∀ j, EpsilonCoefficient c₀ v (a j * (s j).1) = c j * EpsilonCoefficient c₀ v (s j).1 := fun j => by
    rw [Lv_mul_leibniz, ha, Ideal.Quotient.eq_zero_iff_mem.2 (s j).2, zero_mul, add_zero]
  have e3 : EpsilonCoefficient c₀ v (∑ j, a j * (s j).1) = ∑ j, EpsilonCoefficient c₀ v (a j * (s j).1) := by
    simp only [EpsilonCoefficient, map_sum, TrivSqZeroExt.snd_sum]
  have e4 : EpsilonCoefficient c₀ v (p - ∑ j, a j * (s j).1) = EpsilonCoefficient c₀ v p - EpsilonCoefficient c₀ v (∑ j, a j * (s j).1) := by
    simp [EpsilonCoefficient]
  rw [e4, e3, e1, Finset.sum_congr rfl fun j _ => e2 j, sub_self]

end FramedDeformation.TangentForm
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation IsLocalRing MvPolynomial FramedDeformation.ResiduePoint₂ FramedDeformation.TangentForm

noncomputable section
namespace FramedDeformation.AevalGeneratorTower
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {I : Type}

theorem aeval_cong {B : Type} [CommRing B] [Algebra (OE E) B] (a : Ideal B) {x y : I → B}
    (h : ∀ i, x i - y i ∈ a) (p : MvPolynomial I (OE E)) : aeval x p - aeval y p ∈ a := by
  refine Ideal.Quotient.eq.1 ?_
  have e : ∀ z : I → B, Ideal.Quotient.mk a (aeval z p) =
      aeval (fun i => Ideal.Quotient.mkₐ (OE E) a (z i)) p := fun z => by
    rw [← comp_aeval_apply]; rfl
  rw [e, e]
  congr 2
  exact funext fun i => Ideal.Quotient.eq.2 (h i)

theorem gen {h : ℕ} (c₀ : I → OE E) (t : Fin h → MvPolynomial I (OE E)) (ht : ∀ j, t j ∈ mm c₀)
    (b : Ideal (MvPolynomial I (OE E))) (N : ℕ) (hN : mm c₀ ^ N ≤ b)
    (hg : mm c₀ ≤ Ideal.span (Set.range t) ⊔ (SmallConstantsIdeal E I ⊔ (mm c₀ ^ 2 ⊔ b)))
    (a : MvPolynomial I (OE E)) : ∃ q : MvPolynomial (Fin h) (OE E), a - aeval t q ∈ b := by
  let π := Ideal.Quotient.mk b
  let G : MvPolynomial (Fin h) (OE E) →ₐ[OE E] (MvPolynomial I (OE E) ⧸ b) :=
    aeval fun j => Ideal.Quotient.mkₐ (OE E) b (t j)
  have hG' : G = (Ideal.Quotient.mkₐ (OE E) b).comp (aeval t) :=
    MvPolynomial.algHom_ext fun j => by simp [G]
  have hG : ∀ q, G q = π (aeval t q) := fun q => AlgHom.congr_fun hG' q
  let Cc : Subring (MvPolynomial I (OE E) ⧸ b) := G.toRingHom.range
  let bb' : Ideal (MvPolynomial I (OE E) ⧸ b) := (mm c₀).map π
  have hmp : ∀ n, Ideal.map π (mm c₀ ^ n) = bb' ^ n := fun n => Ideal.map_pow π (mm c₀) n
  have h1 : bb' ^ N = ⊥ := (hmp N).symm.trans ((Ideal.map_eq_bot_iff_le_ker π).2 (by
    rw [Ideal.mk_ker]; exact hN))
  have hC : ∀ o : OE E, π (C o) ∈ Cc := fun o => ⟨C o, by
    change G (C o) = _
    rw [hG]; simp⟩
  have h2 : ∀ x, ∃ c ∈ Cc, x - c ∈ bb' := fun x => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨_, hC (aeval c₀ p), ?_⟩
    rw [← map_sub]
    exact Ideal.mem_map_of_mem _ (sub_C_mem c₀ p)
  let g : Set (MvPolynomial I (OE E) ⧸ b) :=
    Set.range (fun j => π (t j)) ∪ (fun o => π (C o)) '' {o : OE E | ‖(o : Ql l)‖ < 1}
  have h3 : ∀ x ∈ g, x ∈ Cc ∧ x ∈ bb' := by
    rintro x (⟨j, rfl⟩ | ⟨o, ho, rfl⟩)
    · exact ⟨⟨X j, by
        change G (X j) = _
        rw [hG]; simp⟩, Ideal.mem_map_of_mem _ (ht j)⟩
    · exact ⟨hC o, Ideal.mem_map_of_mem _ (C_mem ho)⟩
  have h4 : bb' ≤ Ideal.span g ⊔ bb' ^ 2 := by
    refine Ideal.map_le_iff_le_comap.2 (hg.trans (sup_le ?_ (sup_le ?_ (sup_le ?_ ?_))))
    · refine Ideal.span_le.2 ?_
      rintro _ ⟨j, rfl⟩
      exact Ideal.mem_sup_left (Ideal.subset_span (Or.inl ⟨j, rfl⟩))
    · refine Ideal.span_le.2 ?_
      rintro _ ⟨o, ho, rfl⟩
      exact Ideal.mem_sup_left (Ideal.subset_span (Or.inr ⟨o, ho, rfl⟩))
    · intro x hx
      refine Ideal.mem_sup_right ?_
      exact (hmp 2).le (Ideal.mem_map_of_mem π hx)
    · intro x hx
      have : π x = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hx
      refine Ideal.mem_comap.2 ?_
      rw [this]
      exact zero_mem _
  obtain ⟨q, hq⟩ := NilpotentGeneration.nil_gen Cc bb' h1 h2 g h3 h4 (π a)
  refine ⟨q, Ideal.Quotient.eq.1 ?_⟩
  exact (hq.symm.trans (hG q))

theorem tower (S : CompleteNoetherianLocalAlgebra E) (P : Ideal S.R → Prop) (h0 : P (maximalIdeal S.R))
    (hle : ∀ J, P J → J ≤ maximalIdeal S.R)
    (hmono : ∀ J J', P J → J ≤ J' → J' ≤ maximalIdeal S.R → P J')
    (hP : ∀ N J J', maximalIdeal S.R ^ (N + 1) ≤ J → maximalIdeal S.R ^ (N + 1) ≤ J' → P J → P J' →
      P (J ⊓ J')) :
    ∃ A : Ideal S.R, (∀ N, P (A ⊔ maximalIdeal S.R ^ (N + 1))) ∧
      ∀ N J, maximalIdeal S.R ^ (N + 1) ≤ J → P J → A ≤ J := by
  choose J hJ hm using fun N => least S N P h0 (hP N)
  have hp : ∀ N, maximalIdeal S.R ^ (N + 1) ≤ maximalIdeal S.R := fun N =>
    Ideal.pow_le_self N.succ_ne_zero
  have anti : Antitone J := antitone_nat_of_succ_le fun N => hm _ _
    ((Ideal.pow_le_pow_right (Nat.le_succ _)).trans (hJ N).1) (hJ N).2
  have step : ∀ N (x : J N), ∃ y : J (N + 1), x.1 - y.1 ∈ maximalIdeal S.R ^ (N + 1) := by
    intro N x
    obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 (hm N (J (N + 1) ⊔ _) le_sup_right
      (hmono _ _ (hJ (N + 1)).2 le_sup_left (sup_le (hle _ (hJ _).2) (hp N))) x.2)
    exact ⟨⟨y, hy⟩, by simpa [← e] using hz⟩
  choose nx hnx using step
  refine ⟨⨅ N, J N, fun N => ?_, fun N J' h h' => (iInf_le _ N).trans (hm N _ h h')⟩
  refine hmono _ _ (hJ N).2 (fun x hx => ?_) (sup_le ((iInf_le _ N).trans (hle _ (hJ N).2)) (hp N))
  let s : ∀ k, J (N + k) := fun k => Nat.rec ⟨x, hx⟩ (fun k y => nx (N + k) y) k
  have hs : ∀ k, (s k).1 - (s (k + 1)).1 ∈ maximalIdeal S.R ^ (N + k + 1) := fun k => hnx _ _
  have := S.complete
  obtain ⟨y, hy⟩ := prec_ex (I := maximalIdeal S.R) (fun k => (s k).1)
    (cauchy_of fun k => Ideal.pow_le_pow_right (by omega) (hs k))
  have h1 : ∀ k, x - (s k).1 ∈ maximalIdeal S.R ^ (N + 1) := fun k => by
    induction k with
    | zero => exact (sub_self x).symm ▸ zero_mem _
    | succ k ih => simpa using add_mem ih (Ideal.pow_le_pow_right (by omega) (hs k))
  refine Submodule.mem_sup.2 ⟨y, (Submodule.mem_iInf _).2 fun k => ?_, x - y, ?_, by simp⟩
  · simpa using sub_mem (anti (by omega : k ≤ N + (k + 1)) (s (k + 1)).2) ((hJ k).1 (hy (k + 1)))
  · simpa using add_mem (h1 (N + 1)) (hy (N + 1))

end FramedDeformation.AevalGeneratorTower
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation IsLocalRing MvPolynomial FramedDeformation.ResiduePoint₂ FramedDeformation.TangentForm FramedDeformation.AevalGeneratorTower

noncomputable section
namespace FramedDeformation.ApproximateSolutions
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {I κ : Type} {h : ℕ}

structure PresentationData (E : Cf l) (I κ : Type) (h : ℕ) where
  c₀ : I → OE E
  J : Set (MvPolynomial I (OE E))
  J' : κ → Set (MvPolynomial I (OE E))
  t : Fin h → MvPolynomial I (OE E)
  n₀ : κ
  S : CompleteNoetherianLocalAlgebra E
  x : Fin h → S.R
  hd : ∀ n n', ∃ n'', J' n'' ⊆ J' n ∩ J' n'
  ht : ∀ j, t j ∈ mm c₀
  hJ : ∀ p ∈ J, p ∈ mm c₀
  h₀ : ∀ p ∈ J' n₀, p ∈ mm c₀
  hg : ∀ n, (∀ p ∈ J' n, p ∈ mm c₀) → mm c₀ ≤ Ideal.span (Set.range t) ⊔
    (SmallConstantsIdeal E I ⊔ (mm c₀ ^ 2 ⊔ (Ideal.span J ⊔ Ideal.span (J' n))))
  hx : ∀ j, x j ∈ maximalIdeal S.R
  hS : ∀ A : CompleteNoetherianLocalAlgebra E, (∀ f f' : S.R →ₐ[OE E] A.R, (∀ i, f (x i) = f' (x i)) → f = f') ∧
    ∀ a : Fin h → A.R, (∀ i, a i ∈ maximalIdeal A.R) → ∃ f : S.R →ₐ[OE E] A.R, ∀ i, f (x i) = a i

theorem mk_aeval {B : Type} [CommRing B] [Algebra (OE E) B] (a : Ideal B) (z : I → B)
    (p : MvPolynomial I (OE E)) :
    Ideal.Quotient.mk a (aeval z p) = aeval (fun i => Ideal.Quotient.mk a (z i)) p := by
  have := comp_aeval_apply (R := OE E) z (Ideal.Quotient.mkₐ (OE E) a) p
  exact this

theorem map_aeval {B B' : Type} [CommRing B] [Algebra (OE E) B] [CommRing B'] [Algebra (OE E) B']
    (f : B →ₐ[OE E] B') (z : I → B) (p : MvPolynomial I (OE E)) :
    f (aeval z p) = aeval (fun i => f (z i)) p :=
  comp_aeval_apply z f p

theorem pow_mem (A : CompleteNoetherianLocalAlgebra E) {c₀ : I → OE E} {y : I → A.R}
    (hy : ∀ i, y i - algebraMap _ _ (c₀ i) ∈ maximalIdeal A.R) {p : MvPolynomial I (OE E)} {N : ℕ}
    (hp : p ∈ mm c₀ ^ N) : aeval y p ∈ maximalIdeal A.R ^ N := by
  have h1 := Ideal.pow_right_mono (J := (maximalIdeal A.R).comap
    (aeval y : MvPolynomial I (OE E) →ₐ[OE E] A.R)) (fun q hq => (aeval_mem A hy q).2 hq) N hp
  exact Ideal.mem_comap.1 (Ideal.le_comap_pow _ N h1)

theorem mem_of_map {R A : CompleteNoetherianLocalAlgebra E} (f : R.R →ₐ[OE E] A.R) {r : R.R} (h : f r ∈ maximalIdeal A.R) :
    r ∈ maximalIdeal R.R := by
  rw [← ker_residueMap, RingHom.mem_ker, ← residueMap_algHom₂ f, ← RingHom.mem_ker, ker_residueMap]
  exact h

namespace PresentationData
variable (D : PresentationData E I κ h)

theorem fine (n n' : κ) : ∃ m, D.J' m ⊆ D.J' n ∩ D.J' n' ∧ ∀ p ∈ D.J' m, p ∈ mm D.c₀ := by
  obtain ⟨a, ha⟩ := D.hd n n'
  obtain ⟨b, hb⟩ := D.hd a D.n₀
  exact ⟨b, fun p hp => ha (hb hp).1, fun p hp => D.h₀ p (hb hp).2⟩

theorem core (n : κ) (hn : ∀ p ∈ D.J' n, p ∈ mm D.c₀) (N : ℕ) (i : I) :
    ∃ q : MvPolynomial (Fin h) (OE E), ∀ (B : Type) [CommRing B] [Algebra (OE E) B] (y : I → B),
      (∀ p ∈ D.J, aeval y p = 0) → (∀ p ∈ D.J' n, aeval y p = 0) →
      (∀ p ∈ mm D.c₀ ^ N, aeval y p = 0) → y i = aeval (fun j => aeval y (D.t j)) q := by
  let b : Ideal (MvPolynomial I (OE E)) := (Ideal.span D.J ⊔ Ideal.span (D.J' n)) ⊔ mm D.c₀ ^ N
  obtain ⟨q, hq⟩ := gen D.c₀ D.t D.ht b N le_sup_right
    ((D.hg n hn).trans (sup_le_sup_left (sup_le_sup_left (sup_le_sup_left le_sup_left _) _) _)) (X i)
  refine ⟨q, fun B _ _ y h1 h2 h3 => ?_⟩
  have hk : b ≤ RingHom.ker (aeval y : MvPolynomial I (OE E) →ₐ[OE E] B).toRingHom := by
    refine sup_le (sup_le (Ideal.span_le.2 fun p hp => ?_) (Ideal.span_le.2 fun p hp => ?_))
      fun p hp => ?_
    · exact h1 p hp
    · exact h2 p hp
    · exact h3 p hp
  have e : aeval y (X i - aeval D.t q) = 0 := hk hq
  rw [map_sub, aeval_X, sub_eq_zero] at e
  rw [e, map_aeval]

structure Gd (a : Ideal D.S.R) (σ : I → D.S.R) : Prop where
  le : a ≤ maximalIdeal D.S.R
  red : ∀ i, σ i - algebraMap _ _ (D.c₀ i) ∈ maximalIdeal D.S.R
  eqJ : ∀ p ∈ D.J, aeval σ p ∈ a
  eqJ' : ∃ n, ∀ p ∈ D.J' n, aeval σ p ∈ a
  val : ∀ j, aeval σ (D.t j) - D.x j ∈ a

variable {D} {a a' : Ideal D.S.R} {σ σ' : I → D.S.R}

theorem Gd.mono (g : D.Gd a σ) (e : a ≤ a') (e' : a' ≤ maximalIdeal D.S.R) : D.Gd a' σ :=
  ⟨e', g.red, fun p hp => e (g.eqJ p hp), g.eqJ'.imp fun _ h p hp => e (h p hp),
    fun j => e (g.val j)⟩

theorem Gd.congr (g : D.Gd a σ) (e : ∀ i, σ' i - σ i ∈ a) : D.Gd a σ' := by
  have c : ∀ p : MvPolynomial I (OE E), aeval σ' p - aeval σ p ∈ a := aeval_cong a e
  refine ⟨g.le, fun i => ?_, fun p hp => ?_, g.eqJ'.imp fun _ h p hp => ?_, fun j => ?_⟩
  · simpa using add_mem (g.le (e i)) (g.red i)
  · simpa using add_mem (c p) (g.eqJ p hp)
  · simpa using add_mem (c p) (h p hp)
  · simpa using add_mem (c (D.t j)) (g.val j)

theorem Gd.side (g : D.Gd a σ) {N : ℕ} (hN : maximalIdeal D.S.R ^ N ≤ a) {n : κ}
    (hs : ∀ p ∈ D.J' n, aeval σ p ∈ a) {i : I} {q : MvPolynomial (Fin h) (OE E)}
    (hq : ∀ (B : Type) [CommRing B] [Algebra (OE E) B] (y : I → B),
      (∀ p ∈ D.J, aeval y p = 0) → (∀ p ∈ D.J' n, aeval y p = 0) →
      (∀ p ∈ mm D.c₀ ^ N, aeval y p = 0) → y i = aeval (fun j => aeval y (D.t j)) q) :
    aeval D.x q - σ i ∈ a := by
  have e := hq (D.S.R ⧸ a) (fun i => Ideal.Quotient.mk a (σ i))
    (fun p hp => by
      rw [← mk_aeval]; exact Ideal.Quotient.eq_zero_iff_mem.2 (g.eqJ p hp))
    (fun p hp => by
      rw [← mk_aeval]; exact Ideal.Quotient.eq_zero_iff_mem.2 (hs p hp))
    (fun p hp => by
      rw [← mk_aeval]; exact Ideal.Quotient.eq_zero_iff_mem.2 (hN (pow_mem D.S g.red hp)))
  have e2 : (fun j => aeval (fun i => Ideal.Quotient.mk a (σ i)) (D.t j)) =
      fun j => Ideal.Quotient.mk a (D.x j) := funext fun j => by
    rw [← mk_aeval]; exact Ideal.Quotient.eq.2 (g.val j)
  rw [e2, ← mk_aeval] at e
  exact Ideal.Quotient.eq.1 e.symm

theorem Gd.pair (g : D.Gd a σ) (g' : D.Gd a' σ') {N N' : ℕ} (hN : maximalIdeal D.S.R ^ N ≤ a)
    (hN' : maximalIdeal D.S.R ^ N' ≤ a') (i : I) : ∃ s, s - σ i ∈ a ∧ s - σ' i ∈ a' := by
  obtain ⟨n, hn⟩ := g.eqJ'
  obtain ⟨n', hn'⟩ := g'.eqJ'
  obtain ⟨m, hm, hm'⟩ := D.fine n n'
  obtain ⟨q, hq⟩ := D.core m hm' (N + N') i
  exact ⟨_, g.side ((Ideal.pow_le_pow_right (by omega)).trans hN) (fun p hp => hn p (hm hp).1) hq,
    g'.side ((Ideal.pow_le_pow_right (by omega)).trans hN') (fun p hp => hn' p (hm hp).2) hq⟩

theorem Gd.inf (g : D.Gd a σ) (g' : D.Gd a' σ') {N N' : ℕ} (hN : maximalIdeal D.S.R ^ N ≤ a)
    (hN' : maximalIdeal D.S.R ^ N' ≤ a') : ∃ m, D.Gd (a ⊓ a') m := by
  choose m h1 h2 using g.pair g' hN hN'
  have u := g.congr h1
  have v := g'.congr h2
  obtain ⟨n, hn⟩ := u.eqJ'
  obtain ⟨n', hn'⟩ := v.eqJ'
  obtain ⟨k, hk⟩ := D.hd n n'
  exact ⟨m, inf_le_left.trans g.le, u.red, fun p hp => ⟨u.eqJ p hp, v.eqJ p hp⟩,
    ⟨k, fun p hp => ⟨hn p (hk hp).1, hn' p (hk hp).2⟩⟩, fun j => ⟨u.val j, v.val j⟩⟩

theorem gd_maximalIdeal_constants (D : PresentationData E I κ h) :
    D.Gd (maximalIdeal D.S.R) fun i => algebraMap _ _ (D.c₀ i) := by
  have r : ∀ i, (algebraMap _ D.S.R (D.c₀ i)) - algebraMap _ _ (D.c₀ i) ∈ maximalIdeal D.S.R :=
    fun i => by simp
  exact ⟨le_rfl, r, fun p hp => (aeval_mem D.S r p).2 (D.hJ p hp),
    ⟨D.n₀, fun p hp => (aeval_mem D.S r p).2 (D.h₀ p hp)⟩,
    fun j => sub_mem ((aeval_mem D.S r _).2 (D.ht j)) (D.hx j)⟩

end PresentationData
end FramedDeformation.ApproximateSolutions
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation IsLocalRing MvPolynomial FramedDeformation.ResiduePoint₂ FramedDeformation.TangentForm FramedDeformation.AevalGeneratorTower FramedDeformation.ApproximateSolutions

noncomputable section
namespace FramedDeformation.MaximalIdealGenerators
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {I κ : Type} {h : ℕ}

theorem max_gen (fd : FiniteDimensional ℚ_[l] E) (S : CompleteNoetherianLocalAlgebra E) (x : Fin h → S.R)
    (hx : ∀ j, x j ∈ maximalIdeal S.R)
    (hS : ∀ A : CompleteNoetherianLocalAlgebra E, (∀ f f' : S.R →ₐ[OE E] A.R, (∀ i, f (x i) = f' (x i)) → f = f') ∧
      ∀ a : Fin h → A.R, (∀ i, a i ∈ maximalIdeal A.R) → ∃ f : S.R →ₐ[OE E] A.R, ∀ i, f (x i) = a i) :
    maximalIdeal S.R = Ideal.span (Set.range x) ⊔ lam S := by
  have hle : Ideal.span (Set.range x) ⊔ lam S ≤ maximalIdeal S.R :=
    sup_le (Ideal.span_le.2 (Set.range_subset_iff.2 hx))
      (Ideal.span_le.2 (by rintro _ ⟨o, ho, rfl⟩; exact S.lam o ho))
  refine le_antisymm (fun r hr => ?_) hle
  obtain ⟨f, hf⟩ := (hS (integersCompleteLocal E fd)).2 (fun _ => 0) fun _ => zero_mem _
  let Q := quotientCompleteLocal S _ hle
  let π : S.R →ₐ[OE E] Q.R := Ideal.Quotient.mkₐ (OE E) _
  let ι : (integersCompleteLocal E fd).R →ₐ[OE E] Q.R := Algebra.ofId (OE E) Q.R
  have hz : ∀ s ∈ Ideal.span (Set.range x) ⊔ lam S, π s = 0 := fun s hs =>
    Ideal.Quotient.eq_zero_iff_mem.2 hs
  have e : π = ι.comp f := (hS Q).1 _ _ fun i => by
    rw [AlgHom.comp_apply, hf, map_zero]
    exact hz _ (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
  let o : OE E := f r
  have h1 : ‖(o : Ql l)‖ < 1 := mem_lam.1 (map_max f hr)
  have h2 : algebraMap _ S.R o ∈ lam S := Ideal.subset_span ⟨_, h1, rfl⟩
  have h3 : π r = π (algebraMap _ S.R o) := (AlgHom.congr_fun e r).trans (π.commutes _).symm
  have h4 := Ideal.Quotient.eq.1 h3
  simpa using add_mem h4 (Ideal.mem_sup_right h2)

namespace PresentationData₂
variable (D : PresentationData E I κ h)

theorem exists_gd_approx_of_solution (A : CompleteNoetherianLocalAlgebra E) {y : I → A.R} (hy : y ∈ Sol D.c₀ D.J D.J' A)
    (φ : D.S.R →ₐ[OE E] A.R) (hφ : ∀ j, φ (D.x j) = aeval y (D.t j)) (N : ℕ) :
    ∃ s, D.Gd ((maximalIdeal A.R ^ (N + 1)).comap φ) s ∧
      ∀ i, φ (s i) - y i ∈ maximalIdeal A.R ^ (N + 1) := by
  obtain ⟨hr, h1, h2⟩ := hy
  obtain ⟨n, hn⟩ := h2 (N + 1)
  obtain ⟨m, hm, hm'⟩ := D.fine n n
  choose q hq using D.core m hm' (N + 1)
  let b := maximalIdeal A.R ^ (N + 1)
  have hle : b ≤ maximalIdeal A.R := Ideal.pow_le_self N.succ_ne_zero
  have hs : ∀ i, φ (aeval D.x (q i)) - y i ∈ b := fun i => by
    have e := hq i (A.R ⧸ b) (fun i => Ideal.Quotient.mk b (y i))
      (fun p hp => by rw [← mk_aeval, h1 p hp, map_zero])
      (fun p hp => by
        rw [← mk_aeval]; exact Ideal.Quotient.eq_zero_iff_mem.2 (hn p (hm hp).1))
      (fun p hp => by
        rw [← mk_aeval]; exact Ideal.Quotient.eq_zero_iff_mem.2 (pow_mem A hr hp))
    have e2 : (fun j => aeval (fun i => Ideal.Quotient.mk b (y i)) (D.t j)) =
        fun j => Ideal.Quotient.mk b (φ (D.x j)) := funext fun j => by
      rw [← mk_aeval, hφ]
    rw [e2, ← mk_aeval] at e
    refine Ideal.Quotient.eq.1 ?_
    rw [ApproximateSolutions.map_aeval]
    exact e.symm
  set s : I → D.S.R := fun i => aeval D.x (q i) with hsd
  have hc : ∀ p : MvPolynomial I (OE E), φ (aeval s p) - aeval y p ∈ b := fun p => by
    rw [ApproximateSolutions.map_aeval]
    exact aeval_cong b hs p
  refine ⟨s, ⟨fun r hr' => mem_of_map φ (hle hr'), fun i => mem_of_map φ ?_, fun p hp => ?_,
    ⟨m, fun p hp => ?_⟩, fun j => ?_⟩, hs⟩
  · have := add_mem (hle (hs i)) (hr i)
    simpa using this
  · have := hc p
    rw [h1 p hp, sub_zero] at this
    exact this
  · simpa using add_mem (hc p) (hn p (hm hp).1)
  · refine Ideal.mem_comap.2 ?_
    rw [map_sub, hφ]
    exact hc _

end PresentationData₂
end FramedDeformation.MaximalIdealGenerators
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation IsLocalRing MvPolynomial FramedDeformation.ResiduePoint₂ FramedDeformation.DualNumberTangentRank FramedDeformation.TangentForm FramedDeformation.AevalGeneratorTower FramedDeformation.ApproximateSolutions FramedDeformation.MaximalIdealGenerators

noncomputable section
namespace FramedDeformation.RepresentabilityTheorem
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {I κ : Type} {h : ℕ}

theorem main (fd : FiniteDimensional ℚ_[l] E) (D : ApproximateSolutions.PresentationData E I κ h) :
    ∃ (R : CompleteNoetherianLocalAlgebra E) (x : I → R.R) (t : Fin h → R.R), x ∈ Sol D.c₀ D.J D.J' R ∧
      maximalIdeal R.R = Ideal.span (Set.range t) ⊔ lam R ∧
      ∀ (A : CompleteNoetherianLocalAlgebra E), ∀ y ∈ Sol D.c₀ D.J D.J' A, ∃! f : R.R →ₐ[OE E] A.R, ∀ i, f (x i) = y i := by
  obtain ⟨A, hA, hmin⟩ := tower D.S (fun a => ∃ σ, D.Gd a σ) ⟨_, D.gd_maximalIdeal_constants⟩
    (fun _ ⟨_, g⟩ => g.le) (fun _ _ ⟨σ, g⟩ e e' => ⟨σ, g.mono e e'⟩)
    (fun N _ _ h h' ⟨_, g⟩ ⟨_, g'⟩ => g.inf g' h h')
  choose σ hσ using hA
  have hle : A ≤ maximalIdeal D.S.R := le_sup_left.trans (hσ 0).le
  let R := quotientCompleteLocal D.S A hle
  let π : D.S.R →ₐ[OE E] R.R := Ideal.Quotient.mkₐ (OE E) A
  have hR := R.complete
  have key : ∀ N {u v : D.S.R}, u - v ∈ A ⊔ maximalIdeal D.S.R ^ N →
      π u - π v ∈ maximalIdeal R.R ^ N := fun N u v h => by
    have := Ideal.mem_map_of_mem (Ideal.Quotient.mk A) h
    rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_pow, ← quot_max D.S A hle,
      map_sub] at this
    exact this
  have hstep : ∀ N i, σ N i - σ (N + 1) i ∈ A ⊔ maximalIdeal D.S.R ^ (N + 1) := fun N i => by
    obtain ⟨s, h1, h2⟩ := (hσ N).pair (hσ (N + 1)) le_sup_right le_sup_right i
    have h3 := sup_le_sup_left (Ideal.pow_le_pow_right (Nat.le_succ (N + 1))) A h2
    simpa using sub_mem h3 h1
  have hlim : ∀ i, ∃ L, ∀ n, π (σ n i) - L ∈ maximalIdeal R.R ^ n := fun i =>
    prec_ex (I := maximalIdeal R.R) (fun n => π (σ n i))
      (cauchy_of fun n => Ideal.pow_le_pow_right n.le_succ (key _ (hstep n i)))
  choose x hx using hlim
  have hx' : ∀ N i, x i - π (σ N i) ∈ maximalIdeal R.R ^ (N + 1) := fun N i => by
    simpa using neg_mem (add_mem (key _ (hstep N i)) (hx i (N + 1)))
  have cong : ∀ N (p : MvPolynomial I (OE E)),
      aeval x p - π (aeval (σ N) p) ∈ maximalIdeal R.R ^ (N + 1) := fun N p => by
    rw [ApproximateSolutions.map_aeval]
    exact aeval_cong _ (fun i => hx' N i) p
  have van : ∀ N (p : MvPolynomial I (OE E)), aeval (σ N) p ∈ A ⊔ maximalIdeal D.S.R ^ (N + 1) →
      aeval x p ∈ maximalIdeal R.R ^ (N + 1) := fun N p h => by
    have h1 := key (N + 1) (u := aeval (σ N) p) (v := 0) (by simpa using h)
    rw [map_zero, sub_zero] at h1
    simpa using add_mem (cong N p) h1
  have sol : x ∈ Sol D.c₀ D.J D.J' R := by
    refine ⟨fun i => ?_, fun p hp => ?_, fun K => ?_⟩
    · have a := hx' 0 i
      have b := map_max π ((hσ 0).red i)
      rw [map_sub, AlgHom.commutes] at b
      rw [zero_add, pow_one] at a
      simpa using add_mem a b
    · exact haus_eq (I := maximalIdeal R.R) fun N => by
        simpa using Ideal.pow_le_pow_right N.le_succ (van N p ((hσ N).eqJ p hp))
    · obtain ⟨n, hn⟩ := (hσ K).eqJ'
      exact ⟨n, fun p hp => Ideal.pow_le_pow_right K.le_succ (van K p (hn p hp))⟩
  have val : ∀ j, aeval x (D.t j) = π (D.x j) := fun j => haus_eq (I := maximalIdeal R.R) fun N =>
    Ideal.pow_le_pow_right N.le_succ (by
      have h1 := key (N + 1) ((hσ N).val j)
      simpa using add_mem (cong N (D.t j)) h1)
  refine ⟨R, x, fun j => π (D.x j), sol, le_antisymm ?_ ?_, fun B y hy => ?_⟩
  · have hm := max_gen fd D.S D.x D.hx D.hS
    have h1 : (maximalIdeal D.S.R).map (Ideal.Quotient.mk A) ≤
        Ideal.span (Set.range fun j => π (D.x j)) ⊔ lam R :=
      Ideal.map_le_iff_le_comap.2 (hm.le.trans (sup_le
        (Ideal.span_le.2 (Set.range_subset_iff.2 fun j =>
          Ideal.mem_sup_left (Ideal.subset_span ⟨j, rfl⟩)))
        (Ideal.span_le.2 (by
          rintro _ ⟨o, ho, rfl⟩
          exact Ideal.mem_sup_right (Ideal.subset_span ⟨o, ho, π.commutes o⟩)))))
    exact (quot_max D.S A hle).le.trans h1
  · exact sup_le (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => map_max π (D.hx j)))
      (Ideal.span_le.2 (by rintro _ ⟨o, ho, rfl⟩; exact R.lam o ho))
  obtain ⟨φ, hφ⟩ := (D.hS B).2 (fun j => aeval y (D.t j)) fun j => (aeval_mem B hy.1 _).2 (D.ht j)
  choose s hs hs' using PresentationData₂.exists_gd_approx_of_solution D B hy φ hφ
  have hp : ∀ N, maximalIdeal D.S.R ^ (N + 1) ≤ (maximalIdeal B.R ^ (N + 1)).comap φ := fun N =>
    (Ideal.pow_right_mono (J := (maximalIdeal B.R).comap φ) (fun _ => map_max φ) _).trans
      (Ideal.le_comap_pow φ _)
  have hI := fun N => hmin N _ (hp N) ⟨_, hs N⟩
  have hB := B.complete
  let f : R.R →ₐ[OE E] B.R := Ideal.Quotient.liftₐ A φ fun a ha =>
    haus_eq (I := maximalIdeal B.R) fun N => by
      simpa using Ideal.pow_le_pow_right N.le_succ (Ideal.mem_comap.1 (hI N ha))
  have hfπ : ∀ r, f (π r) = φ r := fun r => rfl
  have hfx : ∀ i, f (x i) = y i := fun i => haus_eq (I := maximalIdeal B.R) fun N => by
    obtain ⟨m, h1, h2⟩ := (hσ N).pair (hs N) le_sup_right (hp N) i
    have h3 := Ideal.mem_comap.1 ((sup_le (hI N) (hp N)) h1)
    have h4 := Ideal.mem_comap.1 h2
    have h5 : f (x i - π (σ N i)) ∈ maximalIdeal B.R ^ (N + 1) := Ideal.mem_comap.1
      (Ideal.le_comap_pow f _ (Ideal.pow_right_mono (J := (maximalIdeal B.R).comap f)
        (fun _ => map_max f) _ (hx' N i)))
    rw [map_sub, hfπ] at h5
    rw [map_sub] at h3 h4
    have h6 := add_mem (add_mem (sub_mem h5 h3) h4) (hs' N i)
    refine Ideal.pow_le_pow_right N.le_succ ?_
    convert h6 using 1
    ring
  refine ⟨f, hfx, fun f' hf' => ?_⟩
  have e : ∀ (g : R.R →ₐ[OE E] B.R), (∀ i, g (x i) = y i) → ∀ j,
      g (π (D.x j)) = aeval y (D.t j) := fun g hg j => by
    rw [← val j, ApproximateSolutions.map_aeval]
    simp only [hg]
  exact Ideal.Quotient.algHom_ext _ ((D.hS B).1 _ _ fun j =>
    (e f' hf' j).trans (e f hfx j).symm)

end FramedDeformation.RepresentabilityTheorem

namespace FramedDeformation
theorem repr_holds : FramedDeformation.T.Repr := fun l _ E I κ _ c₀ J J' h fd hd ⟨A₀, y₀, hy⟩ hT => by
  have hJ : ∀ p ∈ J, p ∈ mm c₀ := fun p hp => (aeval_mem A₀ hy.1 p).1 (by
    rw [hy.2.1 p hp]; exact zero_mem _)
  obtain ⟨n₀, hn₀⟩ := hy.2.2 1
  have h₀ : ∀ p ∈ J' n₀, p ∈ mm c₀ := fun p hp => (aeval_mem A₀ hy.1 p).1 (by
    simpa using hn₀ p hp)
  obtain ⟨t, ht, hg⟩ := tangent fd c₀ J J' hd hJ ⟨n₀, h₀⟩ h
    (hT (DualNumbersObject fd c₀) (maximalIdeal_Dc_sq_eq_bot fd c₀) (lam_Dc_eq_bot fd c₀) (card_Dc_eq_card_sq fd c₀))
  obtain ⟨S, x, hx, hS⟩ := ps_UP fd (Fin h)
  exact RepresentabilityTheorem.main fd ⟨c₀, J, J', t, n₀, S, x, hd, ht, hJ, h₀, hg, hx, hS⟩
end FramedDeformation
end

end
