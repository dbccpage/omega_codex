import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.Transfer.RuzsaForFamilies

noncomputable section
namespace RankTwoForms.Hybrid.Transfer
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Maass.Roofs Filter Topology Finset
open scoped Nat Classical

variable {I : Type} {Ω Ω' : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Tensor (Ω' n)] {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  {𝓕 : Varieties Ω ι} {𝓖 : Varieties Ω' ι'} {l : κ → ι} {r : κ → ι'} {X Y : ∀ n, Sys (Ω n)} {γ : 𝓖.Cl}

variable (𝓕 l) in
def part (x : 𝓕.Num) : ℝ := 𝓕.number ((∏ i ∈ (univ.image l)ᶜ, 𝓕.num (𝓕.ruling i)) * x ^ Fintype.card κ) / (Fintype.card κ)!

theorem part_smul (t : ℝ) (x) : part 𝓕 l (t • x) = t ^ Fintype.card κ * part 𝓕 l x := by simp [part, _root_.smul_pow, mul_div_assoc]

theorem tendsto_part (x y : 𝓕.Num) : Tendsto (fun t : ℝ => part 𝓕 l (t • y + x)) (𝓝[>] 0) (𝓝 (part 𝓕 l x)) := by
  simpa only [part, mul_comm, add_comm] using (Cycles.tendsto_line 𝓕.number x y (∏ i ∈ (univ.image l)ᶜ, 𝓕.num (𝓕.ruling i)) (Fintype.card κ)).div_const _

variable [∀ n, Complete (Ω n)] [∀ n, Complete (Ω' n)] [Nonempty ι] [Nonempty ι']

theorem tendsto_vol (i : l.Injective) (ξ : 𝓕.Cl) :
    Tendsto (fun t : ℝ => 𝓕.vol (ξ + t • ∑ i ∈ (univ.image l)ᶜ, 𝓕.ruling i) / t ^ #(univ.image l)ᶜ) atTop (𝓝 (part 𝓕 l (𝓕.num ξ))) := by
  refine (Invariance.tendsto_add_sum_pow num_ruling_sq _ 𝓕.number _ _).congr fun t => ?_
  rw [← card_univ, ← card_image_of_injective _ i, card_add_card_compl]
  simp [Varieties.vol, ← number_num]

theorem part_rulings (i : l.Injective) : part 𝓕 l (∑ a, 𝓕.num (𝓕.ruling (l a))) = 1 ∧ part 𝓕 l (𝓕.num 𝓕.rulings) = 1 := by
  refine (and_iff_left_of_imp fun h => Eq.trans ?_ h).2 ?_
  · obtain ⟨c, h⟩ := sub_dvd_pow_sub_pow (𝓕.num 𝓕.rulings) (∑ a, 𝓕.num (𝓕.ruling (l a))) (Fintype.card κ)
    suffices z : (∏ i ∈ (univ.image l)ᶜ, 𝓕.num (𝓕.ruling i)) * (𝓕.num 𝓕.rulings - ∑ a, 𝓕.num (𝓕.ruling (l a))) = 0 by
      rw [part, eq_add_of_sub_eq h, mul_add, ← mul_assoc, z, zero_mul, zero_add, part]
    rw [rulings, Cl.coe_sum, map_sum, ← sum_add_sum_compl (univ.image l), sum_image i.injOn, add_sub_cancel_left, mul_sum]
    exact sum_eq_zero fun j m => by rw [← prod_erase_mul _ _ m, mul_assoc, ← sq, num_ruling_sq, mul_zero]
  · rw [part, ← card_univ, Invariance.sum_pow_card fun _ => num_ruling_sq _, mul_smul_comm, ← prod_image (f := fun i => 𝓕.num (𝓕.ruling i)) i.injOn, prod_compl_mul_prod,
      ← map_prod, map_smul, number_num, inter_prod_ruling]
    simp [Nat.factorial_ne_zero]

variable (e : Transfer 𝓕 𝓖 l r)

theorem vol_le (h : 𝓕.Precedes X Y) (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (c : Nef γ) : 𝓖.vol (e.cls X + γ) ≤ 𝓖.vol (e.cls Y + γ) := by
  obtain ⟨A, a, eq⟩ := (nef_rulings 𝓕).exists_cls
  have one : 𝓕.vol (𝓕.cls A) = 1 := by simpa [eq, rulings] using vol_sum_rulings (𝓕 := 𝓕) 1
  have t : Continuous fun t : ℝ => 𝓖.vol (e.cls Y + γ + t • e.cls A) := by simp only [Varieties.vol, Cl.coe_add, Cl.coe_smul]; fun_prop
  refine ge_of_tendsto ((t.tendsto' 0 _ (by simp)).comp tendsto_inv_atTop_nhds_zero_nat) ((eventually_gt_atTop 0).mono fun m p => ?_)
  refine le_of_mul_le_mul_left (a := (m : ℝ) ^ Fintype.card ι') ?_ (by positivity)
  have key τ (t : 0 < τ) := e.ruzsa (h.pow x y m) (x.pow m) (y.pow m) a (c.smul m.cast_nonneg) (by simp [one]) (.inl rfl) (.inr rfl) t (by simpa [one])
  rw [Function.comp, ← vol_smul, ← vol_smul, smul_add, ← e.cls_pow x]
  refine Degree.le_of_small _ key ?_
  simp [e.cls_pow y, p.ne', add_rotate (e.cls A)]

theorem along_le (h : 𝓕.Precedes X Y) (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (c : Nef γ) : 0 ≤ 𝓖.inter ((γ : 𝓖.Chow) ^ (Fintype.card ι' - 1) * ↑(e.cls Y - e.cls X)) := by
  obtain ⟨d, eq⟩ := Nat.exists_eq_add_one.2 (Fintype.card_pos (α := ι'))
  have der (ξ : 𝓖.Cl) := Invariance.hasDerivAt_pow 𝓖.inter γ ξ d 0
  have := le_of_tendsto_of_tendsto (der (e.cls X)).tendsto_slope_zero_right (der (e.cls Y)).tendsto_slope_zero_right <| eventually_nhdsWithin_of_forall fun t (p : 0 < t) => by
    have := mul_le_mul_of_nonneg_left (e.vol_le h x y (c.smul (inv_nonneg.2 p.le))) (pow_nonneg p.le (Fintype.card ι'))
    simp only [← vol_smul, smul_add, smul_inv_smul₀ p.ne', add_comm _ γ] at this
    simpa [Varieties.vol, eq, p, div_le_div_iff_of_pos_right, Nat.factorial_pos] using this
  simpa [eq, mul_sub, mul_comm] using le_of_mul_le_mul_left this (by positivity)

theorem precedes (h : 𝓕.Precedes X Y) (x : 𝓕.Rational X) (y : 𝓕.Rational Y) : 𝓖.Precedes (e.sys X) (e.sys Y) := by
  refine precedes_of_moving (e.rational x) (e.rational y) (e.slow_eq ▸ ?_)
  filter_upwards [h.slow, lifts x, lifts y, e.up_cls x, e.up_cls y] with k h x y p q γ c
  rw [map_sub, ← p, ← q]
  exact (e.scale k).along_le h x.rational y.rational c

theorem exists_linear : ∃ g : 𝓕.Cl →ₗ[ℝ] 𝓖.Num, ∀ {X}, 𝓕.Rational X → g (𝓕.cls X) = 𝓖.num (e.cls X) := by
  have le {X Y} (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (h : 𝓕.cls X = 𝓕.cls Y) : 𝓖.num (e.cls X) ≤ 𝓖.num (e.cls Y) :=
    num_le_iff.2 fun _ => (e.precedes (precedes_of_cls_le x y h.le) x y).inter_le (e.rational x) (e.rational y)
  obtain ⟨g, eq⟩ : ∃ g : 𝓕.Cl → 𝓖.Num, ∀ {X}, 𝓕.Rational X → g (𝓕.cls X) = 𝓖.num (e.cls X) := by
    choose! Z z h using fun ξ : 𝓕.Cl => Nef.exists_cls (ξ := ξ)
    exact ⟨fun ξ => 𝓖.num (e.cls (Z ξ)), fun x => (le (z _ (.cls _)) x (h _ (.cls _))).antisymm (le x (z _ (.cls _)) (h _ (.cls _)).symm)⟩
  have add {ξ η} (a : Nef ξ) (b : Nef η) : g (ξ + η) = g ξ + g η := by
    obtain ⟨X, x, rfl⟩ := a.exists_cls; obtain ⟨Y, y, rfl⟩ := b.exists_cls
    simp [← Varieties.cls_mul x y, eq, x, y, x.mul y, e.cls_mul x y]
  refine (Cycles.exists_linear g add fun {t ξ} p n => ?_).imp fun G h X x => (h _ (.cls _)).trans (eq x)
  have (d) (m : Moving d) : 𝓖.number (g (t • ξ) * 𝓖.num d) = 𝓖.number (t • g ξ * 𝓖.num d) := by
    refine (Cycles.eq_mul_of_additive (g := fun t => 𝓖.number (g (t • ξ) * 𝓖.num d)) (fun t p => ?_) (fun s p t q => ?_) p).trans (by simp)
    · obtain ⟨X, x, h⟩ := (n.smul p).exists_cls
      rw [← h, eq x, ← map_mul, number_num]; exact inter_mul_nonneg (Nef.cls _).nonneg m
    · simp [add_smul, add (n.smul p) (n.smul q), add_mul]
  exact le_antisymm (fun d m => (this d m).le) fun d m => (this d m).ge

@[irreducible] def linear : 𝓕.Cl →ₗ[ℝ] 𝓖.Num := e.exists_linear.choose

theorem linear_cls (x : 𝓕.Rational X) : e.linear (𝓕.cls X) = 𝓖.num (e.cls X) := by unfold linear; exact e.exists_linear.choose_spec x

theorem linear_ruling (a) : e.linear (𝓕.ruling (l a)) = 𝓖.num (𝓖.ruling (r a)) := by
  obtain ⟨X, x, d, eq⟩ := Cycles.exists_ruling 𝓕 (l a)
  rw [← eq, e.linear_cls x]
  refine num_eq_iff.2 fun c => ((Nef.cls _).inter_eq_ruling (i := r a) (fun i n => ?_) c).trans (by simp [degree_cls (e.rational x), e.deg x.over, d])
  rw [degree_cls (e.rational x)]
  obtain ⟨b, rfl⟩ | o := exists_or_forall_not fun a => r a = i
  · simp [e.deg x.over, d, e.left.eq_iff, ne_of_apply_ne r n]
  · exact e.other x.over o

theorem linear_other {i} (h : ∀ a, l a ≠ i) : e.linear (𝓕.ruling i) = 0 := by
  obtain ⟨X, x, d, eq⟩ := Cycles.exists_ruling 𝓕 i
  simp [← eq, e.linear_cls x, e.cls_eq_zero x.over (by simp [d, h])]

theorem part_le (h : 𝓕.Precedes X Y) (x : 𝓕.Rational X) (y : 𝓕.Rational Y) :
    part 𝓖 r (𝓖.num (e.cls Y)) - part 𝓖 r (𝓖.num (e.cls X)) ≤ part 𝓕 l (𝓕.num (𝓕.cls Y)) - part 𝓕 l (𝓕.num (𝓕.cls X)) := by
  refine le_of_forall_gt_imp_ge_of_dense fun τ lt => ?_
  have t0 : 0 < τ := lt.trans_le' <| sub_nonneg.2 <| div_le_div_of_nonneg_right (number_mono <| by
    simpa [mul_comm] using Num.mul_le_mul_moving (num_pow_le (.of (.cls X)) (.of (.cls Y)) (num_le_iff.2 fun _ => h.inter_le x y) (Fintype.card κ))
      (.prod (s := (univ.image l)ᶜ) fun i _ => .of (nef_ruling _ i))) (by positivity)
  let β := ∑ a, 𝓕.num (𝓕.ruling (l a))
  refine le_of_tendsto ((tendsto_part _ (∑ a, 𝓖.num (𝓖.ruling (r a)))).const_sub _) ?_
  filter_upwards [self_mem_nhdsWithin, ((tendsto_part _ β).sub (tendsto_part _ β)).eventually_lt_const lt] with δ (d : 0 < δ) lt
  let α := δ • ∑ a, 𝓕.ruling (l a)
  have eq : 𝓕.num α = δ • β := by simp [α, β]
  have one : part 𝓕 l β = 1 := (part_rulings e.left).1
  have t := tendsto_vol (𝓕 := 𝓕) e.left
  obtain ⟨D, p, pos, lt⟩ := ((eventually_gt_atTop 0).and <| ((t α).eventually_const_lt (u := 0) (by simp [eq, part_smul, one, d])).and <|
    (t (α + 𝓕.cls Y)).eventually_lt (((t α).const_mul (τ / δ ^ Fintype.card κ)).add (t (α + 𝓕.cls X))) (by simpa [eq, part_smul, one, d.ne', sub_lt_iff_lt_add] using lt)).exists
  obtain ⟨A, a, c⟩ := Nef.exists_cls (ξ := α + D • ∑ i ∈ (univ.image l)ᶜ, 𝓕.ruling i) (.add (.smul d.le (.sum (by simp))) (.smul p.le (.sum (by simp))))
  simp only [add_right_comm α (𝓕.cls _), ← c, ← mul_div_assoc, ← add_div, div_lt_div_iff_of_pos_right (pow_pos p _), div_pos_iff_of_pos_right (pow_pos p _)] at pos lt
  have eq : 𝓖.num (e.cls A) = δ • ∑ a, 𝓖.num (𝓖.ruling (r a)) := by
    simp [← e.linear_cls a, c, α, linear_ruling, sum_eq_zero (s := (univ.image l)ᶜ) fun i m => e.linear_other (i := i) (by simpa using m)]
  have t := tendsto_vol (𝓕 := 𝓖) e.right
  have := le_of_tendsto_of_tendsto (t (e.cls Y)) ((t (e.cls A + e.cls X)).add ((t (e.cls A)).const_mul (τ / δ ^ Fintype.card κ))) <| (eventually_ge_atTop 0).mono fun D p => by
    simp only [← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (e.ruzsa h x y a (.smul p (.sum (by simp))) pos (.inr rfl) (.inl rfl) (by positivity) lt) (by positivity)
  simpa [eq, part_smul, (part_rulings e.right).1, d.ne', add_comm τ] using this

theorem linear_rulings : e.linear 𝓕.rulings = ∑ a, 𝓖.num (𝓖.ruling (r a)) := by
  rw [rulings, map_sum]
  exact (Fintype.sum_of_injective l e.left _ (fun i => e.linear (𝓕.ruling i)) (fun i n => e.linear_other (by simpa using n)) fun a => (e.linear_ruling a).symm).symm

variable [Nonempty κ]

theorem part_linear {ξ : 𝓕.Cl} (n : Nef ξ) : part 𝓖 r (e.linear ξ) = part 𝓕 l (𝓕.num ξ) := by
  obtain ⟨X, x, rfl⟩ := n.exists_cls
  obtain ⟨t, p, h⟩ := ((eventually_ge_atTop 0).and (eventually_effective (𝓕.cls X))).exists
  obtain ⟨Y, y, eq⟩ := ((nef_rulings 𝓕).smul p).exists_cls
  have lo := e.part_le ((effective_iff_precedes x y).1 (by rwa [eq])) x y
  simp only [← e.linear_cls y, eq, Cl.coe_smul, map_smul, part_smul, linear_rulings, (part_rulings e.right).1, (part_rulings e.left).2] at lo
  rw [e.linear_cls x]
  exact le_antisymm (by simpa [cls, part] using e.part_le (precedes_of_cls_le .one x (by simpa using n.nonneg)) .one x) (by linarith)

omit [Nonempty κ] in
theorem number_eq_zero (i : l.Injective) (ξ : 𝓕.Cl) {m} (h : m ≠ Fintype.card κ) : 𝓕.number ((∏ i ∈ (univ.image l)ᶜ, 𝓕.num (𝓕.ruling i)) * 𝓕.num ξ ^ m) = 0 := by
  simpa [← number_num] using 𝓕.isInter.other ((univ.image l)ᶜ.disjSum (range m)) (Sum.elim 𝓕.ruling fun _ => ξ)
    (by simpa [← card_compl_add_card (univ.image l), card_image_of_injective _ i])

theorem number_lift (c : 𝓕.Chow) : 𝓖.number ((∏ i ∈ (univ.image r)ᶜ, 𝓖.num (𝓖.ruling i)) * SymmetricAlgebra.lift e.linear c) =
    𝓕.number ((∏ i ∈ (univ.image l)ᶜ, 𝓕.num (𝓕.ruling i)) * 𝓕.num c) := by
  induction c using Cycles.pow_induction with
  | add _ _ p q => simp [mul_add, p, q]
  | smul _ _ p => simp [p]
  | pow ξ n m =>
    rw [map_pow, map_pow, show SymmetricAlgebra.lift e.linear ξ = _ from SymmetricAlgebra.lift_ι_apply ..]
    obtain rfl | h := eq_or_ne m (Fintype.card κ)
    · exact (div_left_inj' (by positivity)).1 (e.part_linear n)
    obtain ⟨X, x, rfl⟩ := n.exists_cls
    rw [e.linear_cls x, number_eq_zero e.right _ h, number_eq_zero e.left _ h]

end RankTwoForms.Hybrid.Transfer
