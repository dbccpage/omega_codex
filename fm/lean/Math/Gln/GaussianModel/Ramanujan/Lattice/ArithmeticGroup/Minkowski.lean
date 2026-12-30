import Gln.GaussianModel.Ramanujan.Lattice.ArithmeticGroup.Defs
import Gln.GaussianModel.Ramanujan.Automorphic.Lattice.Level
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Data.Nat.Cast.Order.Field

noncomputable section
namespace RamanujanBound.Arith
open Module IsLocalRing Filter Matrix Lat
open scoped MatrixGroups

theorem exists_near {V W J : Type} [AddCommGroup V] [SeminormedAddCommGroup W] [Fintype J] (f : V →+ W) {b : J → V}
    (li : LinearIndependent ℤ b) {ε : ℝ} (pos : 0 < ε) : ∃ k > 0, ∀ (m : ℕ) (Q : Type) [AddCommGroup Q] [Finite Q] (φ : V →+ Q),
    Nat.card Q ≤ m ^ Fintype.card J → (∀ x, φ x = 0 → ‖f x‖ ≤ ε * m → x = 0) → ∀ x, ∃ y, φ (k • x + y) = 0 ∧ ‖f y‖ ≤ (k : ℕ) * (ε * m) := by
  classical
  obtain ⟨t, ht⟩ := exists_nat_gt ((∑ i, ‖f (b i)‖) / ε)
  have t0 : 0 < t := Nat.cast_pos.1 (ht.trans_le' (by positivity))
  refine ⟨_, (t ^ Fintype.card J).factorial_pos, fun m Q _ _ φ card short x => ?_⟩
  have := Fintype.ofFinite Q
  obtain ⟨⟨j, c⟩, ⟨j', c'⟩, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun u : Fin (t ^ Fintype.card J + 1) × (J → Fin (m / t + 1)) => φ ((u.1 : ℤ) • x + ∑ i, (u.2 i : ℤ) • b i)) (by
      rw [← Nat.card_eq_fintype_card]
      refine (card.trans (Nat.pow_le_pow_left (Nat.lt_mul_div_succ m t0).le _)).trans_lt ?_
      simp [mul_pow])
  let z := ∑ i, (c i - c' i : ℤ) • b i
  have e : φ ((j - j' : ℤ) • x + z) = 0 := by
    rw [← sub_eq_zero, ← map_sub] at e
    rw [← e]; congr 1; simp only [z, sub_smul, Finset.sum_sub_distrib]; abel
  have small : ‖f z‖ ≤ ε * m := calc
    _ ≤ ∑ i, (m / t : ℕ) * ‖f (b i)‖ := map_sum f _ _ ▸ norm_sum_le_of_le _ fun i _ => by
      grw [map_zsmul, norm_zsmul_le, Int.norm_eq_abs]
      gcongr
      rw [← Int.cast_abs, ← Int.cast_natCast (R := ℝ), Int.cast_le, abs_le]; omega
    _ ≤ _ := by grw [← Finset.mul_sum, (div_lt_iff₀ pos).1 ht, Nat.cast_div_le]; exact le_of_eq (by field_simp)
  obtain ⟨w, hw⟩ : (j - j' : ℤ) ∣ (t ^ Fintype.card J).factorial := Int.dvd_natCast.2 <| Nat.dvd_factorial (by
    suffices j ≠ j' by omega
    rintro rfl
    have := Fintype.linearIndependent_iff.1 li _ (short z (by simpa using e) small)
    exact ne (congrArg _ (funext fun i => by have := this i; omega))) (by omega)
  refine ⟨w • z, by rw [← natCast_zsmul, hw, mul_comm, mul_smul, ← smul_add, map_zsmul, e, smul_zero], ?_⟩
  grw [map_zsmul, norm_zsmul_le, Int.norm_eq_abs, small]
  gcongr
  exact_mod_cast Int.le_of_dvd (by positivity) ((abs_dvd ..).2 (Dvd.intro_left _ hw.symm))

theorem card_of_length {O M : Type} [CommRing O] [IsLocalRing O] [AddCommGroup M] [Module O M] {k : ℕ} (e : length O M = k) :
    Nat.card M = Nat.card (ResidueField O) ^ k := by
  have h : IsFiniteLength O M := length_ne_top_iff.1 (by simp [e])
  induction h generalizing k with
  | of_subsingleton => obtain rfl : k = 0 := by simpa using e.symm
                       simp
  | @of_simple_quotient M _ _ N s h ih =>
    obtain ⟨l, hl⟩ := ENat.ne_top_iff_exists.1 (length_ne_top_iff.2 h)
    rw [length_eq_add_of_exact _ _ N.injective_subtype N.mkQ_surjective (LinearMap.exact_subtype_mkQ N), ← hl, length_eq_one] at e
    obtain rfl : l + 1 = k := mod_cast e
    obtain ⟨I, m, ⟨f⟩⟩ := isSimpleModule_iff_quot_maximal.1 s
    rw [N.card_eq_card_quotient_mul_card, ih hl.symm, Nat.card_congr f.toEquiv, eq_maximalIdeal m]; rfl

namespace CMFieldOrder
variable {p n : ℕ} {O K : Type} [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] (E : CMFieldOrder p O K)

include E in
theorem exists_ramification : ∃ e ≠ 0, ∃ u : Oˣ, (p : O) = u * unif O ^ e := by
  obtain ⟨e, u, h⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := (p : O))
    (fun z => (E.isUnit.map E.ι).ne_zero (by simpa using congr(algebraMap O K $z))) (irreducible_unif O)
  exact ⟨e, fun z => E.not_isUnit (by simp [h, z]), u, h⟩

variable [IsFractionRing O K] [Finite (ResidueField O)]

theorem eventually_index {A : Lat O K n} (z : A.level = 0) {V : Type} [AddCommGroup V] (ψ : V →+ Fin n → K)
    (int : ∀ x i, ψ x i ∈ (algebraMap O K).range) : ∀ᶠ a in atTop, ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Finite Q) (φ : V →+ Q),
    Nat.card Q ≤ (p ^ a) ^ (n * E.d) ∧ ∀ x, φ x = 0 → (p ^ a : K)⁻¹ • ψ x ∈ A.sub := by
  obtain ⟨e, ne, u, hp⟩ := E.exists_ramification
  have card := E.card_le
  rw [card_of_length (O := O) (k := e) (by
    rw [hp, Ideal.span_singleton_mul_left_unit u.isUnit, ← Ideal.span_singleton_pow, ← (irreducible_unif O).maximalIdeal_eq,
      IsDiscreteValuationRing.length_quotient_pow_maximalIdeal])] at card
  obtain ⟨b, le⟩ := exists_scale_le A (std O K n)
  filter_upwards [eventually_ge_atTop b] with a l
  have le : A.scale (e * a : ℕ) ≤ std O K n := (scale_anti (Nat.cast_le.2 (l.trans (Nat.le_mul_of_pos_left _ ne.bot_lt)))).trans le
  have ind : index (A.scale (e * a : ℕ)) (std O K n) = n * (e * a) := by
    have := level_eq_add le
    rw [level_scale, level_std, z, ← Nat.cast_mul] at this; omega
  refine ⟨Lat.Quot (A.scale (e * a : ℕ)) (std O K n), inferInstance, inferInstance,
    (Submodule.mkQ _).toAddMonoidHom.comp (ψ.codRestrict (std O K n).sub fun x => mem_std.2 (int x)), ?_, fun x h => ?_⟩
  · rw [card_of_length (length_eq ..), ind]
    convert Nat.pow_le_pow_left card (n * a) using 1 <;> ring
  · convert A.sub.smul_mem (u⁻¹.1 ^ a) ((mem_scale (x := ψ x) (a := (e * a : ℕ))).1 ((Submodule.Quotient.mk_eq_zero _).1 h :)) using 1
    rw [← smul_assoc, ← map_natCast (algebraMap O K), hp, _root_.zpow_neg, zpow_natCast]
    simp [unifUnit, Algebra.smul_def (R := O), mul_pow, pow_mul, mul_comm]

def Fits (g : SL(n, K)) (x : Fin n → E.Λ) : Prop :=
  (∀ i, (g⁻¹.1 *ᵥ fun j => E.ι (x j)) i ∈ (algebraMap O K).range) ∧ ∀ i, ((fun j => E.ι (star (x j))) ᵥ* g.1) i ∈ (algebraMap O K).range

theorem exists_fits {ε : ℝ} (pos : 0 < ε) (lt : n * ε ^ 2 < 1) :
    ∃ k > 0, ∀ (g : SL(n, K)) j, ∃ y : Fin n → E.Λ, E.Fits g (Pi.single j ((k : ℕ) : E.Λ) + y) ∧ ∀ s i, ‖E.σ s (y i)‖ ≤ k * ε := by
  let b (i) : E.R := ⟨E.b i, E.b_mem i⟩
  obtain ⟨k, k0, near⟩ := exists_near (V := Fin n → E.R) (.mk' (fun x s i => E.σ s (x i)) fun _ _ => by ext; simp)
    (Pi.linearIndependent_single _ fun _ => E.indep.of_comp E.R.subtype.toAddMonoidHom.toIntLinearMap (v := b)) pos
  refine ⟨k, k0, fun g j => ?_⟩
  obtain ⟨a, ⟨Q, _, _, φ, cQ, hφ⟩, Q', _, _, φ', cQ', hφ'⟩ :=
    ((E.eventually_index (A := g • std O K n) (V := Fin n → E.R) (by simp)
      (.mk' (fun x i => E.ι (x i)) fun _ _ => by ext; simp) fun x i => (x i).2.1).and
    (E.eventually_index (A := g.transpose⁻¹ • std O K n) (V := Fin n → E.R) (by simp)
      (.mk' (fun x i => E.ι (star (x i).1)) fun _ _ => by ext; simp) fun x i => (x i).2.2)).exists
  obtain ⟨c, hc⟩ := (E.isUnit.pow a).exists_left_inv
  have inv {F : Type} [Field F] (f : E.Λ →+* F) : f c = (p ^ a : F)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa using congr(f $hc))
  have fits (x) (h : φ.prod φ' x = 0) : E.Fits g fun i => c * x i := by
    have u := mem_std.1 (Lat.mem_smul.1 (hφ x congr($h.1)))
    have v := mem_std.1 (Lat.mem_smul.1 (hφ' x congr($h.2)))
    rw [← map_inv, ← inv E.ι] at u
    rw [← map_inv, inv_inv, ← inv (E.ι.comp (starRingEnd _))] at v
    simp only [Fits, star_mul', map_mul, ← mulVec_transpose]
    exact ⟨u, v⟩
  have bound {x : Fin n → E.R} {C : ℝ} (C0 : 0 ≤ C) (h : ‖fun s i => E.σ s (x i)‖ ≤ C * (p ^ a : ℕ)) (s i) : ‖E.σ s (c * x i)‖ ≤ C := by
    rw [map_mul, inv, norm_mul, norm_inv]
    exact inv_mul_le_of_le_mul₀ (norm_nonneg _) C0 (by simpa [mul_comm] using (norm_le_pi_norm _ i).trans ((norm_le_pi_norm _ s).trans h))
  obtain ⟨y, z, l⟩ := near (p ^ a) _ (φ.prod φ') (by grw [Nat.card_prod, cQ, cQ']; apply le_of_eq; simp; ring) (fun x z l => by
    have m : E.ι (∑ j, star (c * x j) * (c * x j)) ∈ (algebraMap O K).range := by
      have : _ ⬝ᵥ _ ∈ _ := sum_mem fun i _ => mul_mem ((fits x z).2 i) ((fits x z).1 i)
      rw [← dotProduct_mulVec, mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel] at this
      simpa [dotProduct] using this
    have := eq_zero_of_short (E := E) (x := fun i => c * (x i).1) 1 one_ne_zero
      (by rw [one_mul]; exact ⟨m, by simpa [starRingEnd_apply, mul_comm] using m⟩) (bound pos.le l) (by simpa)
    exact funext fun i => by simpa [left_ne_zero_of_mul_eq_one hc] using congrFun this i) (Pi.single j (p ^ a))
  refine ⟨fun i => c * y i, ?_, bound (by positivity) (l.trans (mul_assoc ..).ge)⟩
  convert fits _ z using 2 with i
  by_cases h : i = j <;> simp [h]
  linear_combination -k * hc

variable (n) in
theorem exists_frame : ∃ C, ∀ g : SL(n, K), ∃ (H : Matrix (Fin n) (Fin n) E.Λ) (u v : Matrix (Fin n) (Fin n) O), H.det ≠ 0 ∧
    (∀ s i j, ‖E.σ s (H i j)‖ ≤ C) ∧ u.map (algebraMap O K) = g⁻¹.1 * H.map E.ι ∧ v.map (algebraMap O K) = Hᴴ.map E.ι * g.1 := by
  obtain ⟨k, k0, h⟩ := E.exists_fits (n := n) (ε := (n + 1)⁻¹) (by positivity) (by field_simp; nlinarith [n.cast_nonneg (α := ℝ)])
  refine ⟨k + k * (n + 1 : ℝ)⁻¹, fun g => ?_⟩
  choose y fits l using h g
  choose u hu using fun j => (fits j).1
  choose v hv using fun j => (fits j).2
  let x (j) : Fin n → E.Λ := Pi.single j (k : E.Λ) + y j
  refine ⟨.of fun i j => x j i, .of fun i j => u j i, .of v, ne_zero_of_map (f := E.σ 0) ?_, fun s i j => ?_,
    ext fun i j => hu j i, ext hv⟩
  · rw [RingHom.map_det]
    refine det_ne_zero_of_sum_col_lt_diag fun j => ?_
    rw [Finset.sum_congr (g := fun i => ‖E.σ 0 (y j i)‖) rfl (by simp +contextual [x]), Finset.sum_erase_eq_sub (Finset.mem_univ _), sub_lt_iff_lt_add]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => l j 0 i).trans_lt (lt_of_lt_of_le ?_ (norm_sub_le ..))
    simp [x]; field_simp; simp
  · simp only [of_apply, x, Pi.add_apply, map_add]
    exact norm_add_le_of_le (by by_cases h : i = j <;> simp [h]) (l j s i)

end CMFieldOrder
end RamanujanBound.Arith
