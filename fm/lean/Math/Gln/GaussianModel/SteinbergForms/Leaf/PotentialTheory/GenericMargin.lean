import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.SmallComponents

noncomputable section
namespace SteinbergForms.Leaf.Potential
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Filter Set
open MvPolynomial (aeval eval)
open scoped NNReal MatrixGroups Topology
variable [SteinbergRankThree.Datum] {n : ℕ} {ι : Type} [Fintype ι] {B S V W : Set (Pt n)} {ρ τ : Pt n → ℝ≥0}

theorem tendsto_negPower_nhdsGT : Tendsto pw (𝓝[>] 0) (𝓝 1) := negPower_zero ▸ (tendsto_const_nhds.nnrpow tendsto_id (.inl (by simp))).mono_left nhdsWithin_le_nhds
theorem tendsto_negPower_neg_nhdsGT : Tendsto (fun μ => pw (-μ)) (𝓝[>] 0) (𝓝 1) := by simpa [negPower_neg] using tendsto_negPower_nhdsGT.inv₀

omit [Fintype ι] in
theorem eval_margin {R E : Type} [CommRing R] [NormedField E] [IsUltrametricDist E] (ψ : R →+* E) (F : MvPolynomial ι R) {C D} (h : ∀ d, ‖ψ (F.coeff d)‖₊ ≤ C) (l : C < D) :
    ∀ᶠ μ in 𝓝[>] 0, ∀ s : ι → E, (∀ i, ‖s i‖₊ ≤ pw (-μ)) → ‖F.eval₂ ψ s‖₊ ≤ D ∧
      ∀ t : ι → E, ∀ q ≤ 1, (∀ i, ‖s i - t i‖₊ ≤ q * pw (-μ)) → ‖F.eval₂ ψ s - F.eval₂ ψ t‖₊ ≤ q * D := by
  filter_upwards [F.support.eventually_all.2 fun d _ => ((tendsto_negPower_neg_nhdsGT.pow d.toMultiset.card).const_mul C).eventually_le_const (u := D) (by simpa)] with μ k s a
  have e (s : ι → E) (d : ι →₀ ℕ) : ∏ i ∈ d.support, s i ^ d i = (d.toMultiset.map s).prod := by classical simp [Finset.prod_multiset_map_count]
  have A (m : Multiset ι) : ‖(m.map s).prod‖₊ ≤ pw (-μ) ^ m.card := m.induction_on (by simp) fun i m h => by simpa [pow_succ'] using mul_le_mul' (a i) h
  simp only [MvPolynomial.eval₂_eq, e, ← Finset.sum_sub_distrib, ← mul_sub]
  refine ⟨?_, fun t q o b => ?_⟩ <;> refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun d m => ?_
  · grw [nnnorm_mul, h, A, k d m]
  grw [nnnorm_mul, h, ← k d m, mul_left_comm]; gcongr
  exact d.toMultiset.induction_on (by simp) fun i m h => by simpa [pow_succ'] using nn_mul_sub_le o (a i) (A m) (b i) h

theorem exists_residue : ∃ (E : Type) (_ : Field E) (_ : CharP E ℓ) (ψ : IntegralSubring₂ →+* E), Function.Surjective ψ ∧ ∀ a, ψ a = 0 ↔ ‖a.1‖₊ < 1 :=
  have e (a) : IsLocalRing.residue IntegralSubring₂ a = 0 ↔ ‖a.1‖₊ < 1 := (IsLocalRing.residue_eq_zero_iff _).trans Valuation.Integer.not_isUnit_iff_valuation_lt_one
  ⟨_, _, (CharP.charP_iff_prime_eq_zero ell_prime).2 ((map_natCast ..).symm.trans ((e ℓ).2 ((Roots.norm_ell (K := Cl)).trans_lt ell_inv_lt))), _, IsLocalRing.residue_surjective, e⟩

omit [Fintype ι] in
theorem exists_prim_dvd {H : MvPolynomial ι Cl} (l : ∀ d, ‖H.coeff d‖₊ ≤ 1) {d} (o : ‖H.coeff d‖₊ = 1) : ∃ (F : MvPolynomial ι ℤ) (G : MvPolynomial ι Cl),
    Prim F ∧ (∀ d, ‖G.coeff d‖₊ ≤ 1) ∧ ∀ d, ‖(F.map (Int.castRingHom Cl) - H * G).coeff d‖₊ < 1 := by
  obtain ⟨E, _, _, ψ, s, e⟩ := exists_residue
  let := ZMod.algebra E ℓ
  have : Algebra.IsAlgebraic (ZMod ℓ) E := ⟨s.forall.2 fun a => by
    obtain ⟨i, j, n, h⟩ := exists_pow_near ((nnnorm_toC a).trans_le a.2)
    rw [← map_pow, ← map_pow, ← map_sub, nnnorm_toC] at h
    exact ⟨.X ^ i - .X ^ j, fun e => by simpa [n] using congrArg (·.coeff i) e, by simpa using (e (a ^ i - a ^ j)).2 h⟩⟩
  obtain ⟨H, rfl⟩ := (MvPolynomial.mem_range_map_iff_coeffs_subset (f := IntegralSubring₂.subtype) (x := H)).2 fun c m =>
    let ⟨d, _, e⟩ := MvPolynomial.mem_coeffs_iff.1 m; ⟨⟨_, l d⟩, e.symm⟩
  let := MvPolynomial.algebraMvPolynomial (σ := ι) (R := ZMod ℓ) (S := E)
  obtain ⟨F, p, G, k⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := MvPolynomial ι (ZMod ℓ)) (H.map ψ)).exists_nonzero_dvd <| mem_nonZeroDivisors_of_ne_zero fun h => o.not_lt <| by
    simpa [MvPolynomial.coeff_map, e] using congrArg (·.coeff d) h
  obtain ⟨F, rfl⟩ := MvPolynomial.map_surjective (Int.castRingHom (ZMod ℓ)) ZMod.intCast_surjective F
  obtain ⟨G, rfl⟩ := MvPolynomial.map_surjective ψ s G
  refine ⟨F, G.map IntegralSubring₂.subtype, p, fun d => by rw [MvPolynomial.coeff_map]; exact (G.coeff d).2, fun d => ?_⟩
  rw [← map_mul] at k ⊢; have := congrArg (·.coeff d) k
  simp only [MvPolynomial.algebraMap_def, MvPolynomial.coeff_sub, MvPolynomial.coeff_map] at this ⊢
  exact (e (F.coeff d - (H * G).coeff d)).1 (by simp [← this])

omit [Fintype ι] in
theorem exists_margin (H : MvPolynomial ι Cl) : ∃ F₀, Prim F₀ ∧ ∀ F, F₀ ∣ F → ∀ κ < H.support.sup (‖H.coeff ·‖₊), ∀ᶠ μ in 𝓝[>] 0,
    ∀ s : ι → Cl, (∀ i, ‖s i‖₊ ≤ pw (-μ)) → pw μ ≤ ‖aeval s F‖₊ → κ < ‖eval s H‖₊ := by
  obtain rfl | o := eq_or_ne H 0; · exact ⟨1, by simp [Prim]⟩
  obtain ⟨d, m, e⟩ := H.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.2 o) (‖H.coeff ·‖₊)
  rw [MvPolynomial.mem_support_iff] at m
  obtain ⟨F, G, p, g, k⟩ := exists_prim_dvd (H := (H.coeff d)⁻¹ • H) (d := d) (fun c => by
    by_cases h : H.coeff c = 0; exacts [by simp [h], by simpa using inv_mul_le_one_of_le₀ (e ▸ Finset.le_sup_of_le (b := c) (by simpa) le_rfl) zero_le]) (by simp [m])
  refine ⟨F, p, ?_⟩; rintro _ ⟨F', rfl⟩ κ l
  generalize E : F.map (Int.castRingHom Cl) - (H.coeff d)⁻¹ • H * G = R at k
  obtain ⟨q, a, b⟩ := exists_between ((Finset.sup_lt_iff (s := R.support) one_pos).2 fun d _ => k d)
  obtain ⟨D, o, c⟩ := (((by fun_prop : Continuous fun D : ℝ≥0 => max q (κ / ‖H.coeff d‖₊ * D) * D).tendsto 1).eventually_lt_const (u := 1)
    (by simpa [b, div_lt_one, m] using e ▸ l)).exists_gt
  filter_upwards [eval_margin (.id Cl) G g o, eval_margin (algebraMap ℤ Cl) F' (fun _ => IsUltrametricDist.nnnorm_intCast_le_one ..) o, tendsto_negPower_nhdsGT.eventually_const_lt c,
    eval_margin (.id Cl) R (fun c => by by_cases h : R.coeff c = 0; exacts [by simp [h], Finset.le_sup_of_le (b := c) (by simpa) le_rfl]) a] with μ A B c C s h k
  refine lt_of_not_ge fun l => c.not_ge (k.trans ?_)
  rw [map_mul, nnnorm_mul, show aeval s F = eval s R + eval s H / H.coeff d * eval s G by simp [← E, div_eq_inv_mul, mul_assoc]; rfl]
  exact mul_le_mul' (nn_add_le (le_sup_of_le_left (C s h).1) (le_sup_of_le_right (nnnorm_mul_le_of_le (by grw [nnnorm_div, l]) (A s h).1))) (B s h).1

theorem exists_unit_value {F : MvPolynomial ι ℤ} (p : Prim F) : ∃ s : ι → Cl, (∀ i, ‖s i‖₊ ≤ 1) ∧ 1 ≤ ‖aeval s F‖₊ := by
  obtain ⟨E, _, _, ψ, s, e⟩ := exists_residue
  have : Infinite E := ⟨fun _ => by
    have := Fintype.ofFinite E
    have : NeZero ((Fintype.card E + 1 : ℕ) : Cl) := ⟨Nat.cast_ne_zero.2 (by simp)⟩
    obtain ⟨a, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Cl (Fintype.card E + 1)
    lift a to IntegralSubring₂ using (h.isOfFinOrder (by simp)).norm_eq_one.le
    have k := IsPrimitiveRoot.coe_submonoidClass_iff.1 h
    have o : ψ a ≠ 0 := ((k.isUnit (by simp)).map ψ).ne_zero
    have := congrArg ψ k.prod_one_sub_pow_eq_order; have l := Fintype.one_lt_card (α := E)
    rw [map_prod, Finset.prod_eq_zero (i := Fintype.card E - 2) (by grind)
      (by simp [show Fintype.card E - 2 + 1 = Fintype.card E - 1 by omega, FiniteField.pow_card_sub_one_eq_one _ o])] at this
    simp at this⟩
  obtain ⟨x, h⟩ := not_forall.1 <| mt (MvPolynomial.funext (q := 0)) <| (map_ne_zero_iff _ (MvPolynomial.map_injective _ (ZMod.castHom dvd_rfl E).injective)).2 p
  obtain ⟨x, rfl⟩ := s.comp_left x
  refine ⟨(x ·), (x · |>.2), not_lt.1 fun l => h ?_⟩
  rw [MvPolynomial.map_map, MvPolynomial.eval_map, map_zero, ← (e (aeval x F)).2 ((congrArg nnnorm (MvPolynomial.comp_aeval_apply x IntegralSubring₂.subtype.toIntAlgHom F)).trans_lt l),
    MvPolynomial.map_aeval]
  exact congrArg (F.eval₂ · _) (Subsingleton.elim ..)

theorem spanned_range {t : ι → Pt n → Cl} (h : ∀ i, Leading V fun z => toC (t i z)) : ∃ q < 1, Spanned V (range t) q := by
  classical
  choose q l h using h; choose g a h using fun i => h i 1 one_pos
  exact ⟨Finset.univ.sup q, (Finset.sup_lt_iff one_pos).2 fun i _ => l i, Finset.univ.image g, by simpa, forall_mem_range.2 fun i =>
    ⟨g i, Submodule.subset_span (by simp), fun z m => by grw [← nnnorm_toC, map_sub, h i z m, nnnorm_toC, ← Finset.le_sup (Finset.mem_univ i)]⟩⟩

theorem exists_round : ∃ r : ℂ_[ℓ] → Cl, ∀ c, ‖r c‖₊ = ‖c‖₊ ∧ ‖c - toC (r c)‖₊ ≤ pw 1 * ‖c‖₊ := by
  refine (Classical.skolem (p := fun c r => ‖r‖₊ = ‖c‖₊ ∧ ‖c - toC r‖₊ ≤ pw 1 * ‖c‖₊)).1 fun c => ?_
  obtain rfl | o := eq_or_ne c 0; · exact ⟨0, by simp⟩
  obtain ⟨a, h⟩ := (InC.dense (K := Cl)).exists_dist_lt c (NNReal.coe_pos.2 (mul_pos (negPower_pos 1) (nnnorm_pos.2 o)))
  replace h : ‖c - toC a‖₊ < _ := (dist_eq_norm ..).ge.trans_lt h
  exact ⟨a, nnnorm_toC a ▸ nn_eq_of_lt (h.trans_le (mul_le_of_le_one_left' (by simp))), h.le⟩
def rounded : ℂ_[ℓ] → Cl := exists_round.choose
@[simp] theorem nnnorm_rounded (c) : ‖rounded c‖₊ = ‖c‖₊ := (exists_round.choose_spec c).1
theorem sub_rounded (c) : ‖c - toC (rounded c)‖₊ ≤ pw 1 * ‖c‖₊ := (exists_round.choose_spec c).2
theorem leading_rounded {f} (h : Leading V f) : Leading V fun z => toC (rounded (f z)) :=
  h.near (powNeg_lt_one_iff.2 one_pos) fun z _ => by rw [← nnnorm_neg]; simpa using sub_rounded (f z)

def Modulus (V : Set (Pt n)) (ρ : Pt n → ℝ≥0) : Prop := ∃ f, Leading V f ∧ ∀ z ∈ V, ‖f z‖₊ = ρ z
namespace Modulus
theorem of_leading {f} (h : Leading V f) : Modulus V (‖f ·‖₊) := ⟨f, h, by simp⟩
theorem of_analytic {f} (h : Analytic V f) : Modulus V (‖f ·‖₊) := ⟨_, .of_analytic h, by simp⟩
protected theorem pw (q : ℚ) : Modulus V fun _ => pw q := ⟨_, .const (toC (scalar q)), by simp⟩
theorem subset : Modulus V ρ → W ⊆ V → Modulus W ρ | ⟨f, h, e⟩, l => ⟨f, h.subset l, fun z m => e z (l m)⟩
theorem mul : Modulus V ρ → Modulus V τ → Modulus V (ρ * τ) | ⟨_, h, e⟩, ⟨_, k, f⟩ => ⟨_, h.mul k, fun z m => by simp [e z m, f z m]⟩
theorem div : Modulus V ρ → Modulus V τ → Above V τ → Modulus V (ρ / τ)
  | ⟨_, h, e⟩, ⟨_, k, f⟩, p => ⟨_, h.div k (p.mono fun z m => (f z m).ge), fun z m => by simp [e z m, f z m]⟩
theorem harmonic : Modulus V ρ → Above V ρ → Harmonic V fun z => lg (ρ z)
  | ⟨_, h, e⟩, p => (Harmonic.of_leading h (p.mono fun z m => (e z m).ge)).congr fun z m => by rw [e z m]
theorem hasAnalyticLeadingTerm₂ : Modulus V ρ → ∃ e, HasAnalyticLeadingTerm V e ∧ ∀ z ∈ V, ‖e z‖₊ = ρ z := by
  rintro ⟨f, h, e⟩
  obtain ⟨q, l, h⟩ := leading_rounded h
  exact ⟨(rounded <| f ·), (h 1 one_pos).imp fun g h => ⟨h.1, fun z m => .of_le one_pos l (by simpa only [← map_sub, nnnorm_toC] using h.2 z m)⟩, by simpa⟩
end Modulus

variable [NeZero n]

omit [Fintype ι] in
variable (n ι) in
theorem exists_free_pt [Finite ι] : ∃ (𝒰 : Ultrafilter (Pt n)) (t : ι → Pt n → Cl), Free 𝒰.1 t := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨e⟩ : Nonempty ((ι → Cl) ↪ Cl) := (Cardinal.le_def ..).1 (by simpa using Cardinal.power_nat_le (Cardinal.aleph0_le_mk Cl))
  obtain ⟨𝒰, -, f⟩ := exists_free (t := fun i (z : Pt n) => Function.invFun e (z.log 0 0) i) (fun _ => id) fun F p => by
    obtain ⟨s, a, b⟩ := exists_unit_value p
    obtain ⟨y, h⟩ := Roots.log_surjective (e s)
    refine ⟨.diag 0 y, show ∀ _, _ from ?_, ?_⟩ <;> simp [Shtuka.log, Shtuka.diag, h, Function.leftInverse_invFun e.injective s, a]
    exact b.trans_eq (congrArg (‖F.eval₂ · s‖₊) (Subsingleton.elim ..))
  exact ⟨𝒰, _, f⟩

theorem exists_splits {P} (b : Bounded B) (c : Fintype.card ι = 2 * n - 1) {t : ι → Pt n → Cl} (h : ∀ᶠ V in fine B, ∀ i, Leading V fun z => toC (t i z))
    (k : ∀ᶠ V in fine B, P V) : ∃ F₀, Prim F₀ ∧ ∀ F, F₀ ∣ F → ∀ᶠ μ in 𝓝[>] 0, Splits B P {z | (∀ i, ‖t i z‖₊ ≤ pw (-μ)) ∧ pw μ ≤ ‖aeval (t · z) F‖₊} := by
  classical
  obtain ⟨N, κ, l, H⟩ := pieces_splits b c (h.mono fun _ h => (spanned_range h).imp fun _ => .imp_right (·.multiples)) k
  obtain ⟨a, o, A⟩ := mem_nhdsLT_iff_exists_Ioo_subset' one_pos |>.1 (nhdsWithin_le_nhds (((continuous_pow N).tendsto (1 : ℝ≥0)).eventually_const_lt (u := κ) (by simpa)))
  obtain ⟨q, m⟩ := exists_btwn o
  obtain ⟨H, g, s⟩ := H (fun j z => scalar q * t j z) fun j => ⟨scalar q, by simpa using m.2.le, _, ⟨j, rfl⟩, rfl⟩
  have e (s : ι → Cl) : eval s (H.bind₁ fun j => scalar q • .X j) = eval (scalar q * s ·) H := (MvPolynomial.aeval_bind₁ s ..).trans (by simp)
  obtain ⟨F, p, M⟩ := exists_margin (H.bind₁ fun j => scalar q • .X j)
  obtain ⟨𝒰, u, f⟩ := exists_free_pt n ι
  obtain ⟨z, x, y⟩ := ((g.big (c := fun _ => scalar q) f m.2.le (by simp)).and (f.nnnorm_eval (H.bind₁ fun j => scalar q • .X j))).exists
  refine ⟨F, p, fun F d => ?_⟩
  filter_upwards [M F d κ (by rw [← y, e]; exact lt_of_lt_of_le (A m) x), (tendsto_negPower_neg_nhdsGT.const_mul (pw q)).eventually_le_const (u := 1) (by simpa only [mul_one] using m.2)] with μ M o
  exact s _ fun z h => ⟨fun j => by grw [nnnorm_mul, nnnorm_scalar, h.1, o], by rw [← e (t · z)]; exact M _ h.1 h.2⟩

def Walled (S W B : Set (Pt n)) : Prop := ∃ T, Edge S W T ∧ ∀ t ∈ T, ∀ z ∈ W, ‖t z‖₊ = 1 → z ∈ B

namespace Walled
variable {κ : Type} [Finite κ] {a b : κ → Pt n → ℝ≥0}
theorem exists_edge {T} (h : Edge S W T) (k : ∀ i, Modulus W (a i) ∧ Modulus W (b i) ∧ Above W (b i)) :
    ∃ e : κ → Pt n → Cl, Edge S {z ∈ W | ∀ i, a i z ≤ b i z} (T ∪ range e) ∧ ∀ i, ∀ z ∈ W, ‖e i z‖₊ = 1 → a i z = b i z := by
  choose e l f using fun i => ((k i).1.div (k i).2.1 (k i).2.2).hasAnalyticLeadingTerm₂
  refine ⟨e, ?_, fun i z m h => eq_of_div_eq_one ((f i z m).symm.trans h)⟩
  convert h.all (finite_range e) (forall_mem_range.2 l) using 1
  exact sep_ext_iff.2 fun z m => by simp [f _ z m, div_le_one ((k _).2.2.pos m)]

theorem all (h : Walled S W B) (k : ∀ i, Modulus W (a i) ∧ Modulus W (b i) ∧ Above W (b i)) (e : ∀ z ∈ W, (∀ i, a i z ≤ b i z) → ∀ i, a i z = b i z → z ∈ B) :
    Walled S {z ∈ W | ∀ i, a i z ≤ b i z} B := by
  obtain ⟨T, h, l⟩ := h
  obtain ⟨f, h, k⟩ := exists_edge h k
  exact ⟨_, h, by rintro t (m | ⟨i, rfl⟩) z x o; exacts [l t m z x.1 o, e z x.1 x.2 i (k i z x.1 o)]⟩

theorem ge (h : Walled S W B) (q : κ → ℚ) (k : ∀ i, Modulus W (b i)) (e : ∀ z ∈ W, ∀ i, b i z = pw (q i) → z ∈ B) : Walled S {z ∈ W | ∀ i, pw (q i) ≤ b i z} B := by
  have := Fintype.ofFinite κ
  suffices ∀ s : Finset κ, Walled S {z ∈ W | ∀ i ∈ s, pw (q i) ≤ b i z} B by simpa using this .univ
  refine Finset.cons_induction (by simpa) fun i s _ ⟨T, h, l⟩ => ?_
  obtain ⟨f, L, F⟩ := ((k i).div (.pw (q i)) (.const (negPower_pos _))).hasAnalyticLeadingTerm₂
  refine ⟨insert f⁻¹ T, ?_, forall_mem_insert.2 ⟨fun z m o => e z m.1 i (eq_of_div_eq_one ((F z m.1).symm.trans (by simpa using o))),
    fun t m z x => l t m z ⟨x.1, fun j m => x.2 j (by simp [m])⟩⟩⟩
  convert h.ge (L.subset fun _ => And.left) using 1; ext z
  by_cases m : z ∈ W <;> simp [m, F, one_le_div₀, and_comm]

theorem peak (h : Walled S W B) (k : ∀ i, Modulus W (a i) ∧ Modulus W (b i) ∧ Above W (b i)) (e : V = {z ∈ W | ∀ i, a i z ≤ b i z}) (l : V ⊆ S) :
    Affinoid V ∧ ∀ φ, Psh V φ → ∀ x ∈ V, ∀ ε > 0, ∃ z ∈ V, (z ∈ B ∨ 2 * n - 1 ≤ {i | a i z = b i z}.ncard) ∧ φ x ≤ φ z + ε := by
  obtain ⟨T, h, L⟩ := h
  obtain ⟨f, h, k⟩ := exists_edge h k
  subst e; refine ⟨h.1, fun φ p x m ε o => ?_⟩
  obtain ⟨𝒰, t, M, F, H⟩ := h.peak l (psh_iff.1 p (ε / 3) (by positivity)) (by positivity) m
  obtain ⟨z, ⟨m, l⟩, o⟩ := (H.and (eventually_all.2 F.eventually_norm)).exists
  refine ⟨z, m, or_iff_not_imp_left.2 fun h => ?_, by linarith⟩
  choose i e using fun j => (M j).resolve_left fun x => h (L _ x z m.1 (o j))
  simpa using ncard_le_ncard_of_injOn (s := univ) (t := {i | a i z = b i z}) i (fun j _ => k _ z m.1 (e j ▸ o j)) fun j _ j' _ h => free_injective F (by rw [← e, h, e])
end Walled

theorem le_of_peak {G : Pt n → ℝ} (h : ∀ φ, Psh V φ → ∀ x ∈ V, ∀ ε > 0, ∃ z ∈ V, z ∈ B ∧ φ x ≤ φ z + ε) (H : Harmonic V G) {f} (a : Analytic V f)
    (l : ∀ z ∈ V, z ∈ B → ‖f z‖₊ ≤ pw (-G z)) {x} (m : x ∈ V) : ‖f x‖₊ ≤ pw (-G x) := by
  refine (le_max_left _ (pw (-G x))).trans ((log_le_iff_le_powNeg (by simp)).1 (le_of_forall_pos_le_add fun ε p => ?_))
  obtain ⟨z, x, y, e⟩ := h _ ((psh_iff.2 fun _ => .of_analytic a H one_pos).add (H.const_mul (-1))) x m ε p
  simpa [l z x y, add_comm] using e

end SteinbergForms.Leaf.Potential
