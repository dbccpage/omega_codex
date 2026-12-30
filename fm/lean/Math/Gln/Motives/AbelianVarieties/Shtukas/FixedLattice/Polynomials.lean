import Gln.Motives.AbelianVarieties.Shtukas.Basic.Size

noncomputable section
namespace ShtukaTheory.Speed
open Polynomial Filter

theorem exists_small {f : ℤ[X]} (hf : f.Monic) {q : ℕ} (hq : q.Prime) (j : ℕ) {k T : ℕ}
    (hk : (f.map (Int.castRingHom (ZMod q))).rootMultiplicity 1 = k) (lt : (q ^ j) ^ k < (T + 1) ^ f.natDegree) :
    ∃ u : ℤ[X], u ≠ 0 ∧ u.natDegree < f.natDegree ∧ (∀ n, |u.coeff n| ≤ T) ∧
      u ∈ Ideal.span {(q : ℤ[X]) ^ j, (X - 1) ^ j, f} := by
  classical
  have := Fact.mk hq
  set J := Ideal.span {(q : ℤ[X]) ^ j, (X - 1) ^ j, f}
  have j1 : (q : ℤ[X]) ^ j ∈ J := Ideal.subset_span (by simp)
  have j2 : (X - 1) ^ j ∈ J := Ideal.subset_span (by simp)
  have j3 : f ∈ J := Ideal.subset_span (by simp)
  let c := Int.castRingHom (ZMod q)
  obtain ⟨w₀, h₀⟩ : ∃ w : ℤ[X], (X - C (1 : ℤ)) ^ k - (q : ℤ[X]) * w ∈ J := by
    obtain ⟨g, e, n⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (f.map c) (hf.map c).ne_zero 1
    obtain ⟨a, b, ab⟩ := (((irreducible_X_sub_C 1).coprime_iff_not_dvd).2 n).pow_left (m := j)
    obtain ⟨a, rfl⟩ := map_surjective c ZMod.intCast_surjective a
    obtain ⟨b, rfl⟩ := map_surjective c ZMod.intCast_surjective b
    rw [hk] at e
    have z : ((X - C 1) ^ k - (a * (X - 1) ^ k * (X - 1) ^ j + b * f)).map c = 0 := by
      simp only [C_1, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X,
        Polynomial.map_one] at e ab ⊢
      linear_combination (-(X - 1) ^ k) * ab - b.map c * e
    obtain ⟨w, hw⟩ : C (q : ℤ) ∣ (X - C 1) ^ k - (a * (X - 1) ^ k * (X - 1) ^ j + b * f) :=
      (C_dvd_iff_dvd_coeff _ _).2 fun n => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
        ((coeff_map c n).symm.trans (by rw [z]; rfl))
    refine ⟨w, ?_⟩
    rw [← C_eq_natCast, ← hw, sub_sub_cancel]
    exact add_mem (J.mul_mem_left _ j2) (J.mul_mem_left _ j3)
  have mon := (monic_X_sub_C (1 : ℤ)).pow k
  have span (p : ℤ[X]) (m : ℕ) : ∃ r ∈ degreeLT ℤ k, ∃ w, p - r - q ^ m * w ∈ J := by
    induction m with
    | zero => exact ⟨0, zero_mem _, p, by simp⟩
    | succ m ih =>
      obtain ⟨r, hr, w, h⟩ := ih
      refine ⟨r + q ^ m • (w %ₘ (X - C 1) ^ k), add_mem hr (nsmul_mem (mem_degreeLT.2 ?_) _),
        w₀ * (w /ₘ (X - C 1) ^ k), ?_⟩
      · exact (degree_modByMonic_lt _ mon).trans_eq (by rw [degree_pow, degree_X_sub_C]; simp)
      · convert add_mem h (J.mul_mem_left (q ^ m * (w /ₘ (X - C 1) ^ k)) h₀) using 1
        rw [nsmul_eq_mul]
        push_cast
        linear_combination (-(q : ℤ[X]) ^ m) * modByMonic_add_div w ((X - C 1) ^ k)
  choose r hr w hw using fun p => span p j
  let P (x : Fin f.natDegree → Fin (T + 1)) : ℤ[X] := ofFn _ fun n => (x n : ℕ)
  obtain ⟨x, y, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun x (n : Fin k) => ((r (P x)).coeff n : ZMod (q ^ j))) (by simpa using lt)
  have ne' : P x - P y ≠ 0 := sub_ne_zero.2 fun h => ne <| funext fun n => by
    have := congrFun (injective_ofFn _ h) n
    omega
  refine ⟨P x - P y, ne', ?_, fun n => ?_, ?_⟩
  · exact (natDegree_lt_iff_degree_lt ne').2 ((degree_sub_le _ _).trans_lt (max_lt (ofFn_degree_lt _) (ofFn_degree_lt _)))
  · rcases lt_or_ge n f.natDegree with h | h
    · simp only [coeff_sub, P, ofFn_coeff_eq_val_of_lt _ h, abs_le]
      omega
    · simp [P, ofFn_coeff_eq_zero_of_ge _ h]
  · obtain ⟨v, hv⟩ : C ((q ^ j : ℕ) : ℤ) ∣ r (P x) - r (P y) := (C_dvd_iff_dvd_coeff _ _).2 fun n => by
      rw [coeff_sub, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
      rcases lt_or_ge n k with h | h
      · exact (congrFun e ⟨n, h⟩).symm
      · have z (p) := (degree_lt_iff_coeff_zero _ _).1 (mem_degreeLT.1 (hr p)) n h
        rw [z, z]
    rw [C_eq_natCast, Nat.cast_pow] at hv
    convert add_mem (sub_mem (hw (P x)) (hw (P y))) (J.mul_mem_left (v + w (P x) - w (P y)) j1) using 1
    linear_combination hv

abbrev Apart (f g : ℤ[X]) : Prop := IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ))

theorem apart_of_not_dvd {f g : ℤ[X]} (hf : f.Monic) (i : Irreducible f) (h : ¬ f ∣ g) : Apart f g :=
  ((IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf.isPrimitive).1 i).coprime_iff_not_dvd.2
    (by rwa [map_dvd_map _ (Int.castRingHom ℚ).injective_int hf])

theorem exists_primary {g : ℤ[X]} (hg : g.Monic) (h : 0 < g.natDegree) :
    ∃ (f g' : ℤ[X]) (m : ℕ), f.Monic ∧ Irreducible f ∧ 0 < f.natDegree ∧ g'.Monic ∧ 0 < m ∧ g = f ^ m * g' ∧ Apart f g' := by
  obtain ⟨f, hf, i, d⟩ : ∃ f : ℤ[X], f.Monic ∧ Irreducible f ∧ f ∣ g := by
    obtain ⟨f, i, d⟩ := exists_irreducible_of_natDegree_pos h
    rcases Int.isUnit_iff.1 (hg.isUnit_leadingCoeff_of_dvd d) with e | e
    · exact ⟨f, e, i, d⟩
    · exact ⟨-f, by simp [Monic, e], (Associated.neg_right (.refl f)).irreducible i, neg_dvd.2 d⟩
  obtain ⟨m, g', n, e⟩ := WfDvdMonoid.max_power_factor hg.ne_zero i
  refine ⟨f, g', m, hf, i, hf.natDegree_pos.2 i.ne_one, (hf.pow m).of_mul_monic_left (e ▸ hg), ?_, e,
    apart_of_not_dvd hf i n⟩
  rcases m with _ | m
  · exact (n (by simpa [e] using d)).elim
  · omega

variable {I : Index}

theorem exists_const {x : I → ℕ} {n : ℕ} (h : ∀ᶠ i in I.𝒰, x i ≤ n) : ∃ k, ∀ᶠ i in I.𝒰, x i = k := by
  obtain ⟨k, e⟩ := I.exists_eq_const fun i => (⟨min (x i) n, by omega⟩ : Fin (n + 1))
  exact ⟨k, by filter_upwards [h, e] with i a b; simp [← b, a]⟩

def ModPoly (p : I → ℤ[X]) : Prop :=
  ∃ (n : ℕ) (H : I → ℝ), I.Moderate H ∧ ∀ᶠ i in I.𝒰, (p i).natDegree ≤ n ∧ ∀ k, |((p i).coeff k : ℝ)| ≤ H i

theorem ModPoly.of_coeff {p : I → ℤ[X]} {n : ℕ} (d : ∀ᶠ i in I.𝒰, (p i).natDegree ≤ n)
    (h : ∀ k, I.Moderate fun i => (p i).coeff k) : ModPoly p := by
  refine ⟨n, _, .sum (s := Finset.range (n + 1)) fun k _ => (h k).abs, d.mono fun i d => ⟨d, fun k => ?_⟩⟩
  rcases le_or_gt k n with le | lt
  · exact Finset.single_le_sum (f := fun k => |((p i).coeff k : ℝ)|) (fun _ _ => abs_nonneg _) (by simpa)
  · rw [coeff_eq_zero_of_natDegree_lt (d.trans_lt lt)]
    simpa using Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem ModPoly.of_dvd {p g : I → ℤ[X]} (h : ModPoly p) (d : ∀ᶠ i in I.𝒰, p i ≠ 0 ∧ g i ∣ p i) : ModPoly g := by
  obtain ⟨n, H, hH, h⟩ := h
  refine ⟨n, fun i => 2 ^ n * ((n + 1) * H i), (Index.Moderate.const _).mul ((Index.Moderate.const _).mul hH), ?_⟩
  filter_upwards [h, d] with i ⟨dg, co⟩ ⟨ne, d⟩
  have dg' := (natDegree_le_of_dvd d ne).trans dg
  refine ⟨dg', fun k => ?_⟩
  obtain ⟨u, e⟩ := d
  let c := Int.castRingHom ℂ
  have H0 : 0 ≤ H i := (abs_nonneg _).trans (co 0)
  have a := norm_coeff_le_choose_mul_mahlerMeasure k ((g i).map c)
  have b : ((g i).map c).mahlerMeasure ≤ ((p i).map c).mahlerMeasure := by
    rw [e, Polynomial.map_mul, mahlerMeasure_mul]
    exact le_mul_of_one_le_right (mahlerMeasure_nonneg _) (one_le_mahlerMeasure_of_ne_zero (right_ne_zero_of_mul (e ▸ ne)))
  have b' : ((p i).map c).mahlerMeasure ≤ (n + 1) * H i := by
    refine (mahlerMeasure_le_sum_norm_coeff _).trans ?_
    rw [sum_over_range' _ (by simp) (n + 1) (Nat.lt_succ_of_le (natDegree_map_le.trans dg))]
    simpa using Finset.sum_le_card_nsmul (Finset.range (n + 1)) _ (H i) fun k _ => co k
  simp only [coeff_map, eq_intCast, Complex.norm_intCast] at a
  refine a.trans (mul_le_mul ?_ (b.trans b') (mahlerMeasure_nonneg _) (by positivity))
  exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos ((natDegree_map_le (f := c)).trans dg'))

theorem ModPoly.bezout {f g : I → ℤ[X]} (hf : ModPoly f) (hg : ModPoly g)
    (h : ∀ᶠ i in I.𝒰, 0 < (f i).natDegree ∧ Apart (f i) (g i)) :
    ∃ (m : I → ℤ) (a b : I → ℤ[X]), I.Moderate (fun i => m i) ∧ ∀ᶠ i in I.𝒰, m i ≠ 0 ∧ a i * f i + b i * g i = m i := by
  obtain ⟨_, H, hH, hf⟩ := hf
  obtain ⟨_, H', hH', hg⟩ := hg
  obtain ⟨n, hn⟩ := exists_const (hf.mono fun _ => And.left)
  obtain ⟨n', hn'⟩ := exists_const (hg.mono fun _ => And.left)
  obtain ⟨x, hx⟩ := I.skolem (α := fun _ => ℤ[X] × ℤ[X])
    (P := fun i x => resultant (f i) (g i) n n' ≠ 0 ∧ x.1 * f i + x.2 * g i = (resultant (f i) (g i) n n' : ℤ)) (by
    filter_upwards [h, hn, hn'] with i ⟨p, c⟩ e e'
    obtain ⟨a, b, -, -, k⟩ := exists_mul_add_mul_eq_C_resultant (f i) (g i) e.le e'.le (.inl (by omega))
    refine ⟨(a, b), fun z => resultant_ne_zero _ _ c ?_, by rw [← eq_intCast C, ← k]; ring⟩
    simp only [natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int, e, e', resultant_map_map, z, map_zero])
  refine ⟨_, fun i => (x i).1, fun i => (x i).2, ?_, hx⟩
  refine ((Index.Moderate.const (n + n').factorial).mul ((hH.add hH').pow (n + n'))).of_le ?_
  filter_upwards [hf, hg] with i ⟨_, a⟩ ⟨_, b⟩
  have a0 : 0 ≤ H i := (abs_nonneg _).trans (a 0)
  have b0 : 0 ≤ H' i := (abs_nonneg _).trans (b 0)
  rw [resultant, Int.cast_det]
  refine (Matrix.det_le (abv := AbsoluteValue.abs) (x := H i + H' i) fun r s => ?_).trans (by simp)
  induction s using Fin.addCases <;> simp only [sylvester, Matrix.map_apply, Matrix.of_apply, Fin.addCases_left,
    Fin.addCases_right, AbsoluteValue.abs_apply] <;> split_ifs
  all_goals first | exact (a _).trans (by linarith) | exact (b _).trans (by linarith) | simpa using add_nonneg a0 b0

variable (I) in
def Zm : Subring (I → ℤ) where
  carrier := {m | I.Moderate fun i => m i}
  zero_mem' := by simpa using Index.Moderate.const 0
  one_mem' := by simpa using Index.Moderate.const 1
  add_mem' a b := by simpa using Index.Moderate.add a b
  mul_mem' a b := by simpa using Index.Moderate.mul a b
  neg_mem' a := by simpa using Index.Moderate.neg a

def Zm.ev (i : I) : Zm I →+* ℤ := (Pi.evalRingHom _ i).comp (Zm I).subtype

theorem modPoly_map (p : (Zm I)[X]) : ModPoly fun i => p.map (Zm.ev i) :=
  .of_coeff (.of_forall fun _ => natDegree_map_le) fun k => by simp only [coeff_map]; exact (p.coeff k).2

variable {A : Type*} [Ring A]

theorem algebraMap_apply (m : Zm I) (i : I) : algebraMap (Zm I) (I → A) m i = (m.1 i : A) := rfl

theorem aeval_apply (x : I → A) (p : (Zm I)[X]) (i : I) : aeval x p i = aeval (x i) (p.map (Zm.ev i)) := by
  induction p using Polynomial.induction_on' with
  | add p q a b => simp only [map_add, Pi.add_apply, a, b, Polynomial.map_add]
  | monomial n c => rw [map_monomial, aeval_monomial, aeval_monomial]; rfl

theorem isIntegral_apply {x : I → A} (h : IsIntegral (Zm I) x) (i : I) : IsIntegral ℤ (x i) := by
  obtain ⟨p, hp, e⟩ := h
  exact ⟨_, hp.map (Zm.ev i), (aeval_apply x p i).symm.trans (congrFun e i)⟩

theorem exists_lift {p : I → ℤ[X]} {n : ℕ} (h : ∀ i, (p i).natDegree ≤ n) (m : ∀ k, I.Moderate fun i => (p i).coeff k) :
    ∃ P : (Zm I)[X], ∀ i, P.map (Zm.ev i) = p i := by
  let c (k : ℕ) : Zm I := ⟨fun i => (p i).coeff k, m k⟩
  refine ⟨∑ k ∈ .range (n + 1), monomial k (c k), fun i => ?_⟩
  simp only [Polynomial.map_sum, map_monomial]
  exact ((p i).as_sum_range' _ (Nat.lt_succ_of_le (h i))).symm

theorem isIntegral_of {x : I → A} {p : I → ℤ[X]} {n : ℕ} (h : ∀ i, (p i).Monic ∧ (p i).natDegree ≤ n ∧ aeval (x i) (p i) = 0)
    (m : ∀ k, I.Moderate fun i => (p i).coeff k) : IsIntegral (Zm I) x := by
  let g i := p i * X ^ (n - (p i).natDegree)
  have mon (i) : (g i).Monic := (h i).1.mul (monic_X_pow _)
  have dg (i) : (g i).natDegree = n := by
    rw [(h i).1.natDegree_mul (monic_X_pow _), natDegree_X_pow]; have := (h i).2.1; omega
  obtain ⟨d, hd⟩ := exists_const (I := I) (.of_forall fun i => (h i).2.1)
  have mem (k) : (fun i => (g i).coeff k) ∈ Zm I := by
    by_cases c : n - d ≤ k
    · exact (m (k - (n - d))).congr (hd.mono fun i e => by simp only [g, coeff_mul_X_pow', e, c, if_true])
    · exact (Index.Moderate.const 0).congr (hd.mono fun i e => by
        simp only [g, coeff_mul_X_pow', e, c, if_false, Int.cast_zero])
  obtain ⟨P, e⟩ := exists_lift (fun i => (dg i).le) mem
  have co (k i) : (P.coeff k).1 i = (g i).coeff k := by rw [← e, coeff_map]; rfl
  refine ⟨P, monic_of_natDegree_le_of_coeff_eq_one n (natDegree_le_iff_coeff_eq_zero.2 fun k lt => ?_) ?_,
    funext fun i => (aeval_apply x P i).trans ?_⟩
  · exact Subtype.ext (funext fun i => (co k i).trans (coeff_eq_zero_of_natDegree_lt (dg i ▸ lt)))
  · exact Subtype.ext (funext fun i => (co n i).trans ((congrArg _ (dg i).symm).trans (mon i).coeff_natDegree))
  · simp [e, g, (h i).2.2]

end ShtukaTheory.Speed
