import Gln.PCurvature.GrothendieckKatz.Basic.ModP

noncomputable section
open scoped Matrix

namespace GrothendieckKatz

variable {k L : Type} [Field k] [Field L] [Algebra k L] {n m d : ℕ}

section Basic
variable (F : Fin m → Matrix (Fin n) (Fin n) L) (g : Fin m → L)

def nablaHom (D : Derivation k L L) : (Fin n → L) →+ Fin n → L :=
  AddMonoidHom.mk' (nabla F g D) fun v w => funext fun a => by
    simp only [nabla, Pi.add_apply, map_add, Matrix.mulVec_add, add_mul, Finset.sum_add_distrib]
    ring

theorem coe_nablaHom (D : Derivation k L L) : ⇑(nablaHom F g D) = nabla F g D := rfl

theorem nablaHom_smul (D : Derivation k L L) (f : L) (v : Fin n → L) :
    nablaHom F g D (f • v) = D f • v + f • nablaHom F g D v := by
  funext a
  simp only [coe_nablaHom, nabla, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz,
    Matrix.mulVec_smul, mul_assoc, ← Finset.mul_sum]
  ring

theorem nabla_map {M : Type} [Field M] (j : L →+* M) {D : L → L} {D' : M → M}
    (h : Function.Semiconj j D D') :
    Function.Semiconj (fun (v : Fin n → L) a => j (v a)) (nabla F g D)
      (nabla (fun l => (F l).map j) (fun l => j (g l)) D') := by
  intro v
  funext a
  simp [nabla, Matrix.mulVec, dotProduct, h.eq]

end Basic

variable {F : Fin m → Matrix (Fin n) (Fin n) L} {g : Fin m → L} {x : Fin d → L}

theorem horizontal_apply {N : Type} [AddCommGroup N] [Module L N] [Module k N]
    [IsScalarTower k L N] {v : Fin n → L} (h : Horizontal k F g v) (δ : Derivation k L N)
    (a : Fin n) : δ (v a) + ∑ l, (F l *ᵥ v) a • δ (g l) = 0 := by
  simpa using congrArg δ.liftKaehlerDifferential (h a)

variable [CharZero k]

theorem horizontal_of_dual (hx : IsTranscendenceBasis k x) {D : Fin d → Derivation k L L}
    (hD : IsDual x D) {v : Fin n → L} (h : ∀ i, nabla F g (D i) v = 0) : Horizontal k F g v := by
  intro a
  obtain ⟨w, hw⟩ : ∃ w : Fin d → KaehlerDifferential k L,
      ∀ z, KaehlerDifferential.D k L z = ∑ i, D i z • w i :=
    ⟨_, chain_rule hx hD (KaehlerDifferential.D k L)⟩
  simp only [hw, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_smul, ← add_smul]
  exact smul_eq_zero_of_left (congrFun (h i) a) _

theorem zeroCurvature_of_span (hx : IsTranscendenceBasis k x)
    (h : Submodule.span L {v | Horizontal k F g v} = ⊤) : ZeroCurvature k F g := by
  intro D v a
  obtain ⟨δ, hδ⟩ := exists_power hx D
  have key : ∀ w ∈ Submodule.span L {v | Horizontal k F g v}, ∀ f : L,
      (zeroModP L).mkQ (fun p => (⇑(nablaHom F g D))^[p] (f • w) a) =
        δ ((f • w) a) + ∑ l, (F l *ᵥ (f • w)) a • δ (g l) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      intro f
      have h0 : nablaHom F g D w = 0 := funext fun b => horizontal_apply hw D b
      have h1 : ∀ p, (⇑(nablaHom F g D))^[p] (f • w) = (⇑D)^[p] f • w := by
        intro p
        induction p with
        | zero => rfl
        | succ p ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, nablaHom_smul, h0,
            smul_zero, add_zero]
      have h2 : (fun p => (⇑(nablaHom F g D))^[p] (f • w) a) = w a • fun p => (⇑D)^[p] f :=
        funext fun p => by rw [h1]; exact mul_comm _ _
      rw [h2, map_smul, ← hδ]
      simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Derivation.leibniz, mul_smul,
        ← Finset.smul_sum]
      rw [add_right_comm, ← smul_add, horizontal_apply hw δ a, smul_zero, zero_add]
    | zero =>
      exact fun f => (zeroModP_iff.1 (zeroModP_of_eq_zero fun p _ => by simp)).trans (by simp)
    | add u w _ _ hu hw =>
      intro f
      simp only [smul_add, iterate_map_add, Matrix.mulVec_add, Pi.add_apply, map_add, add_smul,
        Finset.sum_add_distrib]
      rw [add_add_add_comm, ← hu f, ← hw f]
      rfl
    | smul c w _ hw =>
      intro f
      rw [smul_smul]
      exact hw _
  have e := key v (h ▸ Submodule.mem_top) 1
  rw [one_smul] at e
  have e' : (fun p => (nabla F g D)^[p] v a - nabla F g (⇑D)^[p] v a) =
      (fun p => (⇑(nablaHom F g D))^[p] v a) -
        ((fun p => (⇑D)^[p] (v a)) + ∑ l, (F l *ᵥ v) a • fun p => (⇑D)^[p] (g l)) := by
    funext p
    simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply]
    rfl
  rw [zeroModP_iff, e', map_sub, e]
  simp only [map_add, map_sum, map_smul, hδ, sub_self]

theorem zeroCurvature_of_isotrivial (hx : IsTranscendenceBasis k x) (h : Isotrivial k F g) :
    ZeroCurvature k F g := by
  obtain ⟨M, _, _, _, _, _, h⟩ := h
  intro D v a
  obtain ⟨D', hD'⟩ := exists_extension_field M D
  have hs : Function.Semiconj (algebraMap L M) D D' := fun z => (hD' z).symm
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap L M).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap L M).injective)
  have hφ' : ∀ z, φ (algebraMap L M z) = z := LinearMap.congr_fun hφ
  have hx' : IsTranscendenceBasis k (algebraMap L M ∘ x) := hx.algebraMap_comp
  refine zeroModP_congr (zeroModP_linear φ
    (zeroCurvature_of_span hx' h D' (fun b => algebraMap L M (v b)) a)) fun p => ?_
  have e1 := congrFun ((nabla_map F g (algebraMap L M) hs).iterate_right p v) a
  have e2 := congrFun (nabla_map F g (algebraMap L M) (hs.iterate_right p) v) a
  exact (congrArg φ ((map_sub (algebraMap L M) _ _).trans
    (congrArg₂ (· - ·) e1 e2))).symm.trans (hφ' _)

end GrothendieckKatz
