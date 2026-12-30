import Gln.GaussianModel.SteinbergRankThree.Labels.Jets.Multiplication
import Mathlib.RingTheory.MvPowerSeries.Substitution

noncomputable section

namespace SteinbergRankThree
open Half Matrix MvPowerSeries

variable [Datum] {P Q S : Type} [Leaf P] [Leaf Q] [Leaf S] {𝕜 𝕜' : Coef} {f : Q → Cl} {φ : P → Q} {n : ℕ} {z : P}

theorem Jet.taylor_comp (h : IsFn 𝕜 φ) (a : IsFn 𝕜 f) (s : MvPowerSeries (Var Q) Cl →ₐ[Cl] MvPowerSeries (Var P) Cl)
    (e : ∀ i, s (X i) = taylor z (fun y => coord (φ y) i) - C (coord (φ z) i)) : taylor z (fun y => f (φ y)) = s (taylor (φ z) f) := by
  let p (f : Q → Cl) := IsFn 𝕜 f ∧ taylor z (fun y => f (φ y)) = s (taylor (φ z) f)
  have sC (c) : s (C c) = C c := s.commutes c
  have const {c} (m : c ∈ 𝕜) : p fun _ => c := ⟨isFn_const m, by simp [sC]⟩
  have co (i) : p (coord · i) := ⟨isFn_coord i, by simp [sC, e]⟩
  have add (f g) (a : p f) (b : p g) : p fun y => f y + g y :=
    ⟨a.1.add b.1, by rw [taylor_add (a.1.comp h) (b.1.comp h), taylor_add a.1 b.1, map_add, a.2, b.2]⟩
  have mul (f g) (a : p f) (b : p g) : p fun y => f y * g y :=
    ⟨a.1.mul b.1, by rw [taylor_mul (a.1.comp h) (b.1.comp h), taylor_mul a.1 b.1, map_mul, a.2, b.2]⟩
  refine (a.induction (p := fun f _ => p f) (fun _ => const) co (fun w m => ?_) (fun _ _ _ _ => add _ _) fun _ _ _ _ => mul _ _).2
  have k : p fun y => w (coord y) := by
    obtain ⟨c, -, e⟩ := Leaf.isWall w m
    simp only [e, Algebra.smul_def]
    refine add _ _ (const (by simp)) ?_
    rw [← Finset.sum_fn]
    exact Finset.sum_induction _ p add (const (zero_mem _)) fun i _ => mul _ _ (const (by simp)) (co i)
  have i := isFn_wall_inv (𝕜 := 𝕜) m
  refine ⟨i, left_inv_eq_right_inv (a := taylor z fun y => w (coord (φ y))) ?_ ?_⟩
  · rw [← taylor_mul (i.comp h) (k.1.comp h)]; simp [wall_ne_zero m]
  · rw [k.2, ← map_mul, ← taylor_mul k.1 i]; simp [wall_ne_zero m]

theorem jetOf_comp_eq_zero (h : IsFn 𝕜 φ) (a : IsFn 𝕜 f) (e : jetOf n (φ z) f = 0) : (jetOf n z fun y => f (φ y)) = 0 := by
  let u (i) := taylor z (fun y => coord (φ y) i) - C (coord (φ z) i)
  have c (i) : constantCoeff (u i) = 0 := by simp [u, ((isFn_coord i).comp h).constantCoeff_taylor]
  have s := hasSubst_of_constantCoeff_zero c
  have l : (n : ℕ∞) ≤ (taylor (φ z) f).order := nat_le_order fun d l => congrFun e ⟨d, l⟩
  ext d
  rw [jetOf, Jet.taylor_comp h a (substAlgHom s) (substAlgHom_X s), coe_substAlgHom]
  refine coeff_of_lt_order ((Nat.cast_lt.2 d.2).trans_le (le_trans ?_ (le_order_subst s _)))
  exact le_mul_of_one_le_of_le (le_iInf fun i => one_le_order_iff_constCoeff_eq_zero.2 (c i)) l

theorem jetPull_mulVec (h : IsFn 𝕜 φ) (a : IsFn 𝕜' f) : jetPull n φ z *ᵥ jetOf n (φ z) f = jetOf n z fun y => f (φ y) := by
  obtain ⟨k, m, l⟩ := ((Coef.eventually_has (φ z)).and (Filter.eventually_ge_atTop (𝕜 ⊔ 𝕜'))).exists
  replace h := h.mono (le_sup_left.trans l)
  replace a := a.mono (le_sup_right.trans l)
  have c (d) : jetOf n (φ z) f d ∈ k := a.coeff_mem m _
  have b := isFn_polyAt m c
  have e := jetOf_comp_eq_zero (n := n) (z := z) h (a.sub b) (by simp [jetOf_sub a b])
  rw [jetOf_sub (a.comp h) (b.comp h), sub_eq_zero] at e
  simp only [e, polyAt]
  rw [jetOf_sum fun d _ => (isFn_const (c d)).mul ((isFn_monomialAt m _).comp h)]
  ext; simp only [jetOf_const_mul _ ((isFn_monomialAt m _).comp h), Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

@[simp] theorem jetPull_id : jetPull n (fun y => y) z = 1 := jet_ext z fun _ _ a => (jetPull_mulVec (isFn_id (𝕜 := ⊥)) a).trans (one_mulVec _).symm

theorem jetPull_comp {ψ : Q → S} (h : IsFn 𝕜 φ) (k : IsFn 𝕜' ψ) : jetPull n (fun y => ψ (φ y)) z = jetPull n φ z * jetPull n ψ (φ z) :=
  jet_ext (ψ (φ z)) fun _ f a => by
    rw [← mulVec_mulVec, jetPull_mulVec k a, jetPull_mulVec h ((a.mono le_sup_left).comp (k.mono le_sup_right))]
    exact jetPull_mulVec ((k.mono le_sup_left).comp (h.mono le_sup_right)) a

theorem jetPull_inverse {ψ : Q → P} (h : IsFn 𝕜 φ) (k : IsFn 𝕜' ψ) (e : ∀ y, ψ (φ y) = y) : jetPull n φ z * jetPull n ψ (φ z) = 1 := by
  simp [← jetPull_comp h k, e]

theorem jetPull_mul_jetMul (h : IsFn 𝕜 φ) (a : IsFn 𝕜' f) : jetPull n φ z * jetMul n (φ z) f = jetMul n z (fun y => f (φ y)) * jetPull n φ z :=
  jet_ext (φ z) fun _ g b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, jetMul_mulVec a b, jetPull_mulVec h b, jetPull_mulVec h ((a.mono le_sup_left).mul (b.mono le_sup_right)),
      jetMul_mulVec ((a.mono le_sup_left).comp (h.mono le_sup_right)) ((b.mono le_sup_left).comp (h.mono le_sup_right))]

theorem jetPull_mem (h : IsFn 𝕜 φ) (m : 𝕜.Has z) (d e) : jetPull n φ z d e ∈ 𝕜 := ((isFn_monomialAt (h.has m) _).comp h).coeff_mem m _

end SteinbergRankThree
