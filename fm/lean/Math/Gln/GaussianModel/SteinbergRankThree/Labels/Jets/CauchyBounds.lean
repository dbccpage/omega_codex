import Gln.GaussianModel.SteinbergRankThree.Labels.Jets.Pullback
import Gln.GaussianModel.SteinbergRankThree.Adic.Ordinary
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Finiteness.DomainImages

noncomputable section

namespace SteinbergRankThree
open Maass Half Matrix Filter Topology
open Fintype (card)
open scoped NNReal

variable {σ : Scale} {o : σ → ℕ}

class IsOrder (o : σ → ℕ) : Prop where
  out : ∃ C : ℕ, ∀ᶠ i in σ.𝒰, o i ≤ C * σ.N i

instance : IsOrder σ.N := ⟨1, by simp⟩
instance (t : ℕ) : IsOrder fun i => t * σ.N i := ⟨t, by simp⟩
instance (η : ℝ) : IsOrder fun i => ⌊η * σ.N i⌋₊ := ⟨⌈η⌉₊, .of_forall fun i => Nat.floor_le_of_le (by push_cast; gcongr; exact Nat.le_ceil _)⟩

variable [Datum] {P Q : Type} [Leaf P] [Leaf Q] {𝕜 : Coef} {f : P → Cl} {φ : P → Q} {n ρ : ℕ} {z : P} {B : ℝ}

theorem Jet.one_le_ell : (1 : ℝ) ≤ ℓ := mod_cast (Fact.out : ℓ.Prime).one_le

variable (o) in
theorem IsOrder.exists_pow_le [h : IsOrder o] (c : ℕ) : ∃ C : ℝ, ∀ᶠ i in σ.𝒰, (ℓ : ℝ) ^ (c * o i) ≤ Real.exp (C * σ.N i) := by
  obtain ⟨C, h⟩ := h
  refine ⟨Real.log (ℓ ^ (c * C)), h.mono fun i l => ?_⟩
  rw [mul_comm (Real.log _), Real.exp_nat_mul, Real.exp_log (pow_pos (one_pos.trans_le Jet.one_le_ell) _), ← pow_mul, mul_assoc]
  gcongr; exact Jet.one_le_ell

theorem card_jet_succ : card (Jet P (n + 1)) = (n + card (Var P)).choose (card (Var P)) := by
  classical
  let f (d : Jet P (n + 1)) : {u : Option (Var P) → ℕ // ∑ i, u i = n} :=
    ⟨fun i => i.elim (n - d.1.degree) d.1, by have := d.2; simp [← Finsupp.degree_eq_sum]; omega⟩
  have b : f.Bijective := by
    refine ⟨fun d e h => Jet.val_inj.1 (Finsupp.ext fun i => congrArg (·.1 (some i)) h), fun ⟨u, h⟩ => ?_⟩
    rw [Fintype.sum_option] at h
    refine ⟨⟨Finsupp.equivFunOnFinite.symm (u ∘ some), by simp [Finsupp.degree_eq_sum]; omega⟩, Subtype.ext (funext ?_)⟩
    rintro (_ | i); exacts [by simp [f, Finsupp.degree_eq_sum]; omega, rfl]
  rw [Fintype.card_congr ((Equiv.ofBijective f b).trans (Sym.equivNatSumOfFintype _ n).symm), Sym.card_sym_eq_choose, ← Nat.choose_symm_add]
  congr 1; simp; omega

theorem nonempty_jet (p : 0 < n) : Nonempty (Jet P n) := ⟨0, by simpa⟩

theorem card_jet_le : card (Jet P n) ≤ n ^ card (Var P) := by
  classical
  simpa using Fintype.card_le_of_injective (fun (d : Jet P n) i => (⟨d.1 i, (d.1.le_degree i).trans_lt d.2⟩ : Fin n))
    fun d e h => Jet.val_inj.1 (Finsupp.ext fun i => congrArg (fun f => (f i).1) h)

theorem le_card_jet (p : 0 < n) : n ^ card (Var P) ≤ (card (Var P)).factorial * card (Jet P n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero p.ne'
  rw [card_jet_succ, ← Nat.ascFactorial_eq_factorial_mul_choose]; exact Nat.pow_succ_le_ascFactorial ..

theorem factorial_mul_card_jet_le : (card (Var P)).factorial * card (Jet P n) ≤ (n + card (Var P)) ^ card (Var P) := by
  obtain _ | n := n
  · have : IsEmpty (Jet P 0) := ⟨fun d => Nat.not_lt_zero _ d.2⟩
    simp
  rw [card_jet_succ, ← Nat.ascFactorial_eq_factorial_mul_choose]; exact (Nat.ascFactorial_le_pow_add ..).trans (by gcongr; simp)

theorem tendsto_card_jet : Tendsto (fun n : ℕ => (card (Jet P n) / n ^ card (Var P) : ℝ)) atTop (𝓝 ((card (Var P)).factorial : ℝ)⁻¹) := by
  have t := (((tendsto_const_div_atTop_nhds_zero_nat (card (Var P) : ℝ)).const_add 1).pow (card (Var P))).div_const ((card (Var P)).factorial : ℝ)
  rw [add_zero, one_pow] at t; rw [← one_div]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t ?_ ?_ <;> filter_upwards [eventually_gt_atTop 0] with n p
  · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]; exact mod_cast le_card_jet p
  · rw [one_add_div (by positivity), div_pow, div_right_comm]; gcongr
    rw [le_div_iff₀' (by positivity)]; exact mod_cast factorial_mul_card_jet_le

theorem poly_card_jet [h : IsOrder o] : σ.Poly fun i => card (Jet P (o i)) :=
  let ⟨C, h⟩ := h.out
  ((((Scale.Poly.const C).mul .N).mono h).pow _).mono (.of_forall fun _ => card_jet_le)

theorem Jet.radius_lt (m : z ∈ region P ρ) : ((ℓ : ℝ≥0) ^ (ρ + 1))⁻¹ * height z < 1 :=
  (inv_mul_lt_one₀ (pow_pos ell_pos _)).2 ((mem_region_iff_height.1 m).trans_lt (pow_lt_pow_right₀ one_lt_ell ρ.lt_succ_self))

theorem disc_subset_of_region (m : z ∈ region P ρ) : disc z ((ℓ : ℝ≥0) ^ (ρ + 1))⁻¹ ⊆ region P ρ := fun y h => by
  rwa [mem_region_iff_height, height_eq_of_mem_disc (Jet.radius_lt m) h, ← mem_region_iff_height]

theorem exists_mapsTo_region (h : IsFn 𝕜 φ) (ρ) : ∃ ρ', ∀ z ∈ region P ρ, φ z ∈ region Q ρ' := h.exists_mapsTo ρ

theorem Jet.norm_coeff_le (a : IsFn 𝕜 f) (b : ∀ y ∈ region P ρ, ‖f y‖ ≤ B) (m : z ∈ region P ρ) (d) :
    ‖(taylor z f).coeff d‖ ≤ B * ℓ ^ ((ρ + 1) * d.degree) := by
  lift B to ℝ≥0 using (norm_nonneg _).trans (b z m)
  have h := (a.cauchy (B := B) (Jet.radius_lt m)).1 (fun y h => b y (disc_subset_of_region m h)) d
  rw [inv_pow, ← pow_mul, mul_inv_le_iff₀ (pow_pos ell_pos _)] at h
  exact mod_cast h

theorem norm_jetOf_le (a : IsFn 𝕜 f) (b : ∀ y ∈ region P ρ, ‖f y‖ ≤ B) (m : z ∈ region P ρ) (d) : ‖jetOf n z f d‖ ≤ B * ℓ ^ ((ρ + 1) * n) := by
  have := (norm_nonneg _).trans (b z m)
  refine (Jet.norm_coeff_le a b m _).trans ?_
  gcongr; exacts [Jet.one_le_ell, d.2.le]

theorem norm_jetMul_le (a : IsFn 𝕜 f) (b : ∀ y ∈ region P ρ, ‖f y‖ ≤ B) (m : z ∈ region P ρ) (d e) : ‖jetMul n z f d e‖ ≤ B * ℓ ^ ((ρ + 1) * n) := by
  have := (norm_nonneg _).trans (b z m)
  rw [jetMul_apply a]; split
  · exact norm_jetOf_le a b m ⟨d.1 - e.1, (Finsupp.degree_mono tsub_le_self).trans_lt d.2⟩
  · rw [norm_zero]; positivity

theorem norm_jetMul_integral (a : f ∈ Integral 𝕜 (region P ρ)) (m : z ∈ region P ρ) (d e) : ‖jetMul n z f d e‖ ≤ ℓ ^ ((ρ + 1) * n) :=
  (norm_jetMul_le (B := 1) a.1 a.2 m d e).trans_eq (one_mul _)

theorem exists_norm_jetPull_le (h : IsFn 𝕜 φ) (ρ) : ∃ C : ℕ, ∀ z ∈ region P ρ, ∀ n d e, ‖jetPull n φ z d e‖ ≤ ℓ ^ (C * n) := by
  obtain ⟨r, k⟩ := exists_mapsTo_region h ρ
  refine ⟨r + (ρ + 1), fun z m n d e => ?_⟩
  obtain ⟨_, c⟩ := Jet.exists_has (φ z)
  rw [add_mul r, pow_add]
  refine norm_jetOf_le (((isFn_monomialAt c _).mono le_sup_left).comp (h.mono le_sup_right)) (fun y u => ?_) m d
  have l (i) : ‖coord (φ y) i - coord (φ z) i‖ ≤ ℓ ^ r := by
    rw [sub_eq_add_neg]; refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (mod_cast (k y u).1 i) ?_)
    rw [norm_neg]; exact mod_cast (k z m).1 i
  simp only [monomialAt, norm_prod, norm_pow]
  refine (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => pow_le_pow_left₀ (norm_nonneg _) (l i) _).trans ?_
  rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, ← pow_mul]
  gcongr; exacts [Jet.one_le_ell, e.2.le]

theorem ordinary_jetMul [IsOrder o] (a : IsFn 𝕜 f) (z) : Ordinary fun i => jetMul (o i) z f := by
  obtain ⟨ρ, m⟩ := exists_region z
  obtain ⟨n, b⟩ := a.exists_bound
  obtain ⟨C, c⟩ := IsOrder.exists_pow_le o (n * (ρ + 1) + (ρ + 1))
  obtain ⟨k, h, l⟩ := ((Coef.eventually_has z).and (eventually_ge_atTop 𝕜)).exists
  refine ⟨⟨C, c.mono fun i c u v => le_trans ?_ c⟩, k, .of_forall fun i => jetMul_mem (a.mono l) h⟩
  refine (norm_jetMul_le (B := ℓ ^ (n * (ρ + 1))) a (fun y m => mod_cast b ρ y m) m u v).trans ?_
  rw [← pow_add, add_mul (n * _)]
  exact pow_le_pow_right₀ Jet.one_le_ell (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt u.2)) _)

theorem ordinary_jetPull [IsOrder o] (h : IsFn 𝕜 φ) (z) : Ordinary fun i => jetPull (o i) φ z := by
  obtain ⟨ρ, m⟩ := exists_region z
  obtain ⟨n, b⟩ := exists_norm_jetPull_le h ρ
  obtain ⟨C, c⟩ := IsOrder.exists_pow_le o n
  obtain ⟨k, a, l⟩ := ((Coef.eventually_has z).and (eventually_ge_atTop 𝕜)).exists
  exact ⟨⟨C, c.mono fun i c u v => (b z m _ u v).trans c⟩, k, .of_forall fun i => jetPull_mem (h.mono l) a⟩

end SteinbergRankThree
