import Gln.GaussianModel.SteinbergForms.Leaf.Lists.GenericGrids
import Gln.GaussianModel.SteinbergForms.Leaf.Weight.FreeFunctions

noncomputable section

namespace SteinbergForms.Leaf.Grids

open Finset MvPolynomial IsLocalRing Filter Topology
open SteinbergRankThree.Datum (ℓ)
open Roots (log)
open Local.Residue (ValuationIntegers)
open scoped NNReal Local.Residue

variable [SteinbergRankThree.Datum] {m : ℕ} {ι : Type} {v : Vertex m} {F : MvPolynomial (Colour m) ℤ} {f g h k : Pt (m + 1) → ℂ_[ℓ]} {a b : Pt (m + 1) → ℝ≥0}

variable (v) in
def margin : Filter (Pt (m + 1)) where
  sets := {T | ∃ F₀, Primitive F₀ ∧ ∀ F, F₀ ∣ F → ∀ᶠ μ in 𝓝 0, v.piece F μ ⊆ T}
  univ_sets := ⟨1, by simp [Primitive]⟩
  sets_of_superset := fun ⟨F, p, h⟩ l => ⟨F, p, fun G d => (h G d).mono fun _ k => k.trans l⟩
  inter_sets := fun ⟨_, p, h⟩ ⟨_, q, k⟩ => ⟨_, p.mul q, fun G d => by
    filter_upwards [h G (dvd_of_mul_right_dvd d), k G (dvd_of_mul_left_dvd d)] with _ using Set.subset_inter⟩

theorem piece_mem (p : Primitive F) : v.piece F 0 ∈ v.generic := mem_iInf_of_mem F (mem_iInf_of_mem p (mem_principal_self _))

theorem generic_le : v.generic ≤ margin v := fun _ ⟨F, p, h⟩ => mem_of_superset (piece_mem p) (h F dvd_rfl).self_of_nhds

theorem margin_of {p : Pt (m + 1) → Prop} (h : ∀ᶠ μ in 𝓝 0, ∀ F, ∀ z ∈ v.piece F μ, p z) : ∀ᶠ z in margin v, p z :=
  ⟨1, by simp [Primitive], fun F _ => h.mono fun _ k => k F⟩

variable (v) in
theorem margin_log : ∀ᶠ z in margin v, log z.base ≠ 0 := margin_of (.of_forall fun _ _ _ => And.left)

theorem tendsto_negPower_mul (c : ℝ) : Tendsto (fun μ => pw (c * μ)) (𝓝 0) (𝓝 1) := by
  simpa [pw] using (tendsto_const_nhds (x := (ℓ : ℝ≥0)⁻¹)).nnrpow ((tendsto_id (x := 𝓝 0)).const_mul c) (.inl (by simp [NeZero.ne]))

variable (v) in
def integers : Subring (Pt (m + 1) → ℂ_[ℓ]) where
  carrier := {f | (∀ᶠ z in v.generic, ‖f z‖₊ ≤ 1) ∧ ∀ c > 1, ∀ᶠ μ in 𝓝 0, ∀ F, ∀ z ∈ v.piece F μ, ‖f z‖₊ ≤ c}
  zero_mem' := by simp
  one_mem' := by simp +contextual [le_of_lt]
  neg_mem' := by simp
  add_mem' h k := ⟨(h.1.and k.1).mono fun _ l => nn_add_le l.1 l.2, fun c p => by
    filter_upwards [h.2 c p, k.2 c p] with _ h k F z i using nn_add_le (h F z i) (k F z i)⟩
  mul_mem' h k := ⟨(h.1.and k.1).mono fun _ l => by simpa using mul_le_one' l.1 l.2, fun c p => by
    replace p : 1 < NNReal.sqrt c := by rwa [← NNReal.sqrt_one, NNReal.sqrt_lt_sqrt]
    filter_upwards [h.2 _ p, k.2 _ p] with _ h k F z i using by simpa using mul_le_mul' (h F z i) (k F z i)⟩

theorem mem_integers {R : Type} [CommRing R] (φ : R →+* ℂ_[ℓ]) (h : ∀ r, ‖φ r‖₊ ≤ 1) (P) : (fun z => eval₂ φ (v.coord · z) P) ∈ integers v := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa using ⟨.of_forall fun _ => h r, fun _ p => .of_forall fun _ _ _ _ => (h r).trans p.le⟩
  | add _ _ a b => simpa using! add_mem a b
  | mul_X _ j a =>
    have : v.coord j ∈ integers v := ⟨mem_of_superset (piece_mem (F := 1) (by simp [Primitive])) fun _ i => by simpa using (i.2.1 j).2,
      fun _ p => ((tendsto_negPower_mul (-1)).eventually_le_const p).mono fun _ l _ _ i => (i.2.1 j).2.trans (by simpa using l)⟩
    simpa using! mul_mem a this

theorem Primitive.large (p : Primitive F) {q : ℝ≥0} (l : q < 1) : ∀ᶠ z in margin v, q < ‖aeval (v.coord · z) F‖₊ := ⟨F, p, by
  rintro _ ⟨H, rfl⟩
  obtain ⟨r, a, b⟩ := exists_between l
  filter_upwards [(mem_integers (v := v) (algebraMap ℤ _) (by simpa using IsUltrametricDist.nnnorm_intCast_le_one ℂ_[ℓ]) H).2 _ ((one_lt_inv₀ a.pos).2 b),
    (tendsto_negPower_mul 1).eventually_const_lt ((div_lt_one a.pos).2 a)] with μ h k z i
  exact lt_of_not_ge (a := q) fun (n : ‖aeval (v.coord · z) F‖₊ ≤ q) => k.not_ge (by grw [one_mul, i.2.2, map_mul, nnnorm_mul, n]; exact mul_le_mul' le_rfl (h _ z i))⟩

instance : CharP (ResidueField ValuationIntegers) ℓ :=
  (CharP.charP_iff_prime_eq_zero Curve.prime).2 (not_not.1 (nnnorm_eq_one.not.1 (by simp [Curve.nnnorm_ell', (powNeg_lt_one_iff.2 one_pos).ne])))

theorem exists_multiple {P : MvPolynomial ι (ResidueField ValuationIntegers)} (o : P ≠ 0) : ∃ F, Primitive F ∧ P ∣ F.map (Int.castRingHom _) := by
  let _ := ZMod.algebra (ResidueField ValuationIntegers) ℓ
  have : Algebra.IsAlgebraic (ZMod ℓ) (ResidueField ValuationIntegers) := ⟨residue_surjective.forall.2 fun c => by
    obtain ⟨i, j, n, l⟩ := exists_pow_near (ValuationIntegers.norm_le c)
    exact ⟨.X ^ i - .X ^ j, fun e => by simpa [n] using congr(($e).coeff i), by simpa using (nnnorm_eq_one (a := c ^ i - c ^ j)).not.1 (by simpa using l.ne)⟩⟩
  let _ := algebraMvPolynomial (σ := ι) (R := ZMod ℓ) (S := ResidueField ValuationIntegers)
  obtain ⟨F, p, d⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := MvPolynomial ι (ZMod ℓ)) P).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero o)
  obtain ⟨F, rfl⟩ := map_surjective (Int.castRingHom (ZMod ℓ)) ZMod.intCast_surjective F
  exact ⟨F, p, d.trans (dvd_of_eq ((MvPolynomial.map_map ..).trans (by congr 2; exact Subsingleton.elim ..)))⟩

variable (v) in
theorem exists_gauss (P : MvPolynomial (Colour m) ℂ_[ℓ]) : ∃ G, (∀ B, G ≤ B ↔ ∀ t : Colour m → ℂ_[ℓ], (∀ j, ‖t j‖₊ ≤ 1) → ‖eval t P‖₊ ≤ B) ∧
    (∀ᶠ z in v.generic, ‖eval (v.coord · z) P‖₊ = G) ∧ ∀ c > 1, ∀ᶠ z in margin v, ‖eval (v.coord · z) P‖₊ ≤ G * c ∧ G ≤ ‖eval (v.coord · z) P‖₊ * c := by
  obtain rfl | o := eq_or_ne P 0; · exact ⟨0, by simp⟩
  obtain ⟨c, P, n, rfl⟩ : ∃ (c : _) (Q : MvPolynomial (Colour m) ValuationIntegers), Q.map (residue _) ≠ 0 ∧ P = c • Q.map ι₀ := by
    obtain ⟨J, i, l⟩ := P.support.exists_max_image (‖P.coeff ·‖) (support_nonempty.2 o)
    rw [mem_support_iff] at i
    obtain ⟨Q, e⟩ : (P.coeff J)⁻¹ • P ∈ Set.range (MvPolynomial.map ι₀) := mem_range_map_iff_coeffs_subset.2 fun c j => by
      obtain ⟨I, k, rfl⟩ := mem_coeffs_iff.1 j
      exact ValuationIntegers.exists_eq (by simpa using inv_mul_le_one_of_le₀ (l I (support_smul k)) (norm_nonneg _))
    exact ⟨P.coeff J, Q, ne_zero_iff.2 ⟨J, by rw [coeff_map, ← nnnorm_eq_one, ← coeff_map, e]; simp [i]⟩, by simp [e, i]⟩
  obtain ⟨F, p, Q, e⟩ := exists_multiple n
  obtain ⟨Q, rfl⟩ := map_surjective (residue ValuationIntegers) residue_surjective Q
  have I := mem_integers (v := v) ι₀ ValuationIntegers.norm_le
  obtain ⟨q, l, small⟩ : ∃ q < 1, ∀ᶠ z in margin v, ‖eval₂ ι₀ (v.coord · z) (F.map (Int.castRingHom _) - P * Q)‖₊ ≤ q := by
    replace e : (F.map (Int.castRingHom _) - P * Q).map (residue ValuationIntegers) = 0 := by
      rw [map_sub, map_mul, ← e, MvPolynomial.map_map, sub_eq_zero]; congr 2
    generalize _ - P * Q = E at e ⊢
    obtain ⟨q, a, b⟩ := exists_between ((E.support.sup_lt_iff (f := (‖ι₀ <| E.coeff ·‖₊)) one_pos).2 fun J _ =>
      lt_of_le_of_ne (ValuationIntegers.norm_le _) (by rw [Ne, nnnorm_eq_one, ← coeff_map, e]; simp))
    obtain ⟨r, x, y⟩ := exists_between b
    refine ⟨r, y, (E.support.eventually_all.2 fun J _ => margin_of ((I (monomial J 1)).2 _ ((one_lt_div a.pos).2 x))).mono fun z h =>
      IsUltrametricDist.nnnorm_sum_le_of_forall_le fun J i => ?_⟩
    exact (nnnorm_mul_le_of_le (Finset.sup_le_iff.1 a.le J i) (by simpa using h J i)).trans (mul_div_cancel₀ r a.pos.ne').le
  have E : ∀ᶠ z in margin v, ‖eval₂ ι₀ (v.coord · z) P‖₊ * ‖eval₂ ι₀ (v.coord · z) Q‖₊ = ‖aeval (v.coord · z) F‖₊ := by
    filter_upwards [small, p.large l] with z a b
    rw [eval₂_sub, eval₂_map, eval₂_mul, Subsingleton.elim (RingHom.comp _ _) (algebraMap ℤ _)] at a
    exact (nnnorm_mul ..).symm.trans (nn_eq_of_lt (a.trans_lt b))
  simp only [smul_eval, eval_map, nnnorm_mul]
  refine ⟨‖c‖₊, fun B => ⟨fun h t k => mul_le_of_le_of_le_one h (Local.Residue.hom_le (eval₂Hom ι₀ t) (by simp [ValuationIntegers.norm_le]) (by simpa using! k) P), fun h => ?_⟩, ?_, fun r o => ?_⟩
  · obtain ⟨x, k⟩ := exists_units (fun _ : Unit => P) fun _ => by simpa using mt MvPolynomial.funext n
    simpa [k ()] using h (ι₀ ∘ x) fun _ => ValuationIntegers.norm_le _
  · filter_upwards [generic_le E, (I P).1, (I Q).1, piece_mem p] with z e a b i
    rw [a.antisymm (by grw [← negPower_zero, i.2.2, ← e, b, mul_one]), mul_one]
  filter_upwards [E, margin_of ((I P).2 r o), margin_of ((I Q).2 (NNReal.sqrt r) (by rwa [gt_iff_lt, ← NNReal.sqrt_one, NNReal.sqrt_lt_sqrt])),
    p.large (q := (NNReal.sqrt r)⁻¹) (inv_lt_one_of_one_lt₀ (by rwa [← NNReal.sqrt_one, NNReal.sqrt_lt_sqrt]))] with z e a b i
  refine ⟨by gcongr, mul_assoc ‖c‖₊ _ r ▸ le_mul_of_one_le_right' ?_⟩
  grw [(inv_le_iff_one_le_mul₀ (by simpa using o.pos)).1 i.le, ← e, b, mul_assoc, NNReal.mul_self_sqrt]

variable (v f g) in
def Same : Prop := ∃ q < 1, ∀ᶠ z in margin v, ‖f z - g z‖₊ ≤ q * ‖f z‖₊

variable (v a) in
def HasPositiveGenericLimit : Prop := ∃ M > 0, Tendsto a (margin v) (𝓝 M) ∧ ∀ᶠ z in v.generic, a z = M

namespace HasPositiveGenericLimit

theorem const {c} (p : 0 < c) : HasPositiveGenericLimit v fun _ => c := ⟨c, p, tendsto_const_nhds, by simp⟩

theorem congr : HasPositiveGenericLimit v a → (∀ᶠ z in margin v, a z = b z) → HasPositiveGenericLimit v b
  | ⟨M, p, t, h⟩, e => ⟨M, p, t.congr' e, (h.and (generic_le e)).mono fun _ k => k.2 ▸ k.1⟩

theorem mul : HasPositiveGenericLimit v a → HasPositiveGenericLimit v b → HasPositiveGenericLimit v fun z => a z * b z
  | ⟨_, p, t, h⟩, ⟨_, q, s, k⟩ => ⟨_, mul_pos p q, t.mul s, (h.and k).mono (by simp +contextual)⟩

theorem max : HasPositiveGenericLimit v a → HasPositiveGenericLimit v b → HasPositiveGenericLimit v fun z => max (a z) (b z)
  | ⟨_, p, t, h⟩, ⟨_, _, s, k⟩ => ⟨_, lt_max_of_lt_left p, t.max s, (h.and k).mono (by simp +contextual)⟩

theorem rpow (e : ℝ) : HasPositiveGenericLimit v a → HasPositiveGenericLimit v (a · ^ e)
  | ⟨_, p, t, h⟩ => ⟨_, NNReal.rpow_pos p, t.nnrpow tendsto_const_nhds (.inl p.ne'), h.mono (by simp +contextual)⟩

theorem div (h : HasPositiveGenericLimit v a) (k : HasPositiveGenericLimit v b) : HasPositiveGenericLimit v fun z => a z / b z := by simpa only [NNReal.rpow_neg_one, div_eq_mul_inv] using h.mul (k.rpow (-1))

theorem prod {s : Finset ι} {a : ι → _} (h : ∀ i, HasPositiveGenericLimit v (a i)) : HasPositiveGenericLimit v fun z => ∏ i ∈ s, a i z := by
  simpa only [prod_fn] using prod_induction a (HasPositiveGenericLimit v) (fun _ _ => mul) (const one_pos) fun i (_ : i ∈ s) => h i

theorem above : HasPositiveGenericLimit v a → ∀ᶠ U in (margin v).smallSets, Above U a
  | ⟨_, p, t, _⟩ => (t.eventually_const_le (half_lt_self p)).smallSets.mono fun _ h => ⟨_, half_pos p, h⟩

end HasPositiveGenericLimit

namespace Same

theorem of_eq (h : ∀ z, f z = g z) : Same v f g := ⟨0, by simp [h]⟩

theorem norm_eq : Same v f g → ∀ᶠ z in margin v, ‖g z‖₊ = ‖f z‖₊
  | ⟨q, l, h⟩ => h.mono fun z k => by
    obtain e | p := eq_zero_or_pos ‖f z‖₊; · simp_all
    exact nn_eq_of_lt (k.trans_lt (mul_lt_of_lt_one_left p l))

theorem symm (h : Same v f g) : Same v g f := h.imp fun _ k => k.imp_right fun k => by filter_upwards [k, h.norm_eq] with z k e; rwa [e, ← nnnorm_neg, neg_sub]

theorem eventually : Same v f g → ∀ᶠ q in 𝓝 1, ∀ᶠ z in margin v, ‖f z - g z‖₊ ≤ q * ‖f z‖₊
  | ⟨_, l, h⟩ => (eventually_ge_nhds l).mono fun _ l => h.mono fun _ k => by grw [k, l]

theorem of_eventually (h : ∀ᶠ q in 𝓝 1, ∀ᶠ z in margin v, ‖f z - g z‖₊ ≤ q * ‖f z‖₊) : Same v f g :=
  have := nhdsLT_neBot_of_exists_lt (b := (1 : ℝ≥0)) ⟨0, one_pos⟩; h.exists_lt

theorem trans (a : Same v f g) (b : Same v g h) : Same v f h := of_eventually <| (a.eventually.and b.eventually).mono fun q l => by
  filter_upwards [l.1, l.2, a.norm_eq] with z x y e using sub_add_sub_cancel (f z) (g z) (h z) ▸ nn_add_le x (e ▸ y)

theorem mul (a : Same v f g) (b : Same v h k) : Same v (f * h) (g * k) := of_eventually <| (a.eventually.and b.eventually).mono fun q l => by
  filter_upwards [l.1, l.2, a.norm_eq] with z x y e
  rw [show (f * h) z - (g * k) z = (f z - g z) * h z + (h z - k z) * g z by simp; ring, Pi.mul_apply, nnnorm_mul, ← mul_assoc]
  exact nn_add_le (by grw [nnnorm_mul, x]) (by grw [nnnorm_mul, y, e, mul_right_comm])

theorem pow (a : Same v f g) (j : ℕ) : Same v (f ^ j) (g ^ j) := by induction j; exacts [.of_eq (by simp), by simpa only [pow_succ] using mul ‹_› a]

theorem settles {P} (h : Same v f fun z => eval (v.coord · z) P) (o : ∀ᶠ z in margin v, f z ≠ 0) : HasPositiveGenericLimit v (‖f ·‖₊) := by
  obtain ⟨G, -, e, t⟩ := exists_gauss v P
  obtain rfl | p := eq_zero_or_pos G
  · exact (HasPositiveGenericLimit.const one_pos).congr (by filter_upwards [t 2 one_lt_two, o, h.norm_eq] with z a b e; simp [e, b] at a)
  refine .congr ⟨G, p, tendsto_order.2 ⟨fun a l => ?_, fun a l => ?_⟩, e⟩ h.norm_eq <;> obtain ⟨r, x, y⟩ := exists_between l
  · exact (t _ ((one_lt_div x.pos).2 y)).mono fun z k => x.trans_le (by simpa [mul_div_left_comm, le_mul_iff_one_le_right p, one_le_div x.pos] using k.2)
  · exact (t _ ((one_lt_div p).2 x)).mono fun z k => (k.1.trans_eq (mul_div_cancel₀ _ p.ne')).trans_lt y

theorem sum [Fintype ι] {f : ι → Pt (m + 1) → ℂ_[ℓ]} {P : ι → MvPolynomial (Colour m) ℂ_[ℓ]} (h : ∀ i, Same v (f i) fun z => eval (v.coord · z) (P i))
    (k : ∀ B, (∀ t : Colour m → ℂ_[ℓ], (∀ j, ‖t j‖₊ ≤ 1) → ‖eval t (∑ i, P i)‖₊ ≤ B) → ∀ i, ∀ t : Colour m → ℂ_[ℓ], (∀ j, ‖t j‖₊ ≤ 1) → ‖eval t (P i)‖₊ ≤ B)
    {q} (l : q < 1) (near : ∀ᶠ z in margin v, ∀ B, (∀ i, ‖f i z‖₊ ≤ B) → ‖g z - ∑ i, f i z‖₊ ≤ q * B) :
    (Same v g fun z => eval (v.coord · z) (∑ i, P i)) ∧ (∀ c > 1, ∀ᶠ z in margin v, ∀ i, ‖f i z‖₊ ≤ c * ‖g z‖₊) ∧
      ∀ i, (∀ᶠ z in margin v, f i z ≠ 0) → HasPositiveGenericLimit v (‖g ·‖₊) ∧ ∀ j, ∀ᶠ z in v.generic, ‖f j z‖₊ ≤ ‖g z‖₊ := by
  choose G sup e t using exists_gauss v
  have := nhdsLT_neBot_of_exists_lt (b := (1 : ℝ≥0)) ⟨0, one_pos⟩
  have le {c} (p : 1 < c) : ∀ᶠ z in margin v, ∀ i, ‖f i z‖₊ ≤ c * ‖eval (v.coord · z) (∑ i, P i)‖₊ := eventually_all.2 fun i => by
    rw [← NNReal.sqrt_lt_sqrt, NNReal.sqrt_one] at p
    filter_upwards [t (P i) _ p, t (∑ i, P i) _ p, (h i).norm_eq] with z a b e
    grw [← e, a.1, (sup _ _).2 (k _ ((sup _ _).1 le_rfl) i), b.2, mul_assoc, NNReal.mul_self_sqrt, mul_comm]
  obtain ⟨r, o, p, H⟩ := ((eventually_gt_nhds l).and (eventually_all.2 fun i => (h i).eventually)).exists_lt
  obtain ⟨s, x, y⟩ := exists_between o
  have S : Same v (fun z => eval (v.coord · z) (∑ i, P i)) g := ⟨s, y, by
    filter_upwards [near, le ((one_lt_div p.pos).2 x), eventually_all.2 H] with z a b c
    rw [← mul_div_cancel₀ s p.pos.ne', mul_assoc, ← nnnorm_neg]
    convert nn_add_le ((a _ b).trans (mul_le_mul' p.le le_rfl))
      (IsUltrametricDist.nnnorm_sum_le_of_forall_le (s := univ) fun i _ => (c i).trans (mul_le_mul' le_rfl (b i))) using 2
    simp⟩
  refine ⟨S.symm, fun _ p => ((le p).and S.norm_eq).mono fun _ h => h.2 ▸ h.1, fun i o => ⟨S.symm.settles ?_, fun j => by
    filter_upwards [e (P j), e (∑ i, P i), generic_le (h j).norm_eq, generic_le S.norm_eq] with z a b c d
    rw [← c, d, a, b]; exact (sup _ _).2 (k _ ((sup _ _).1 le_rfl) j)⟩⟩
  filter_upwards [o, le one_lt_two, S.norm_eq] with z a b e n
  rw [← e] at b; simpa [n, a] using b i

end SteinbergForms.Leaf.Grids.Same
