import Gln.GaussianModel.SteinbergForms.Leaf.Weight.Approximation
import Gln.GaussianModel.SteinbergForms.Leaf.Weight.FreeFunctions
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

noncomputable section
namespace SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Filter Finset Matrix
open scoped NNReal MatrixGroups Topology
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {U : Set (Pt n)} {ε : ℝ≥0} {𝒰 : Ultrafilter (Pt n)} {k : Fin 2}

theorem Roots.sharp_sum {y : Roots ℂ_[ℓ]} {ι} {s : Finset ι} {f : ι → Curve} {M} (h : ∀ i ∈ s, y.leg (f i) ≤ M) :
    ‖y.sharp (∑ i ∈ s, f i) - ∑ i ∈ s, y.sharp (f i)‖₊ ≤ y.blur * M := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ r =>
    rw [forall_mem_cons] at h
    convert nn_add_le ((y.sharp_add _ _).trans (mul_le_mul_right (max_le h.1 (y.leg.map_sum_le h.2)) _)) (r h.2) using 2; simp only [sum_cons]; ring

namespace Thin
structure Closed (R : Subalgebra ℂ_[ℓ] (Pt n → ℂ_[ℓ])) : Prop where
  inv {g : Pt n → ℂ_[ℓ]} : g ∈ R → g⁻¹ ∈ R
  base (k : ℕ) : (·.base ((ℓ : ℚ_[ℓ])⁻¹ ^ k)) ∈ R
variable {R : Subalgebra ℂ_[ℓ] (Pt n → ℂ_[ℓ])} (s : Steady U)
include s

theorem Closed.family (h : Closed R) : Family R U (·.base) := by
  obtain ⟨r, l, _, -, b⟩ := s.1
  refine ⟨⟨r, l, fun z m => (b z m).1⟩, fun a ε e => ?_⟩
  obtain ⟨δ, p, u⟩ := Metric.uniformContinuous_iff.1 (Roots.uniformContinuous_apply (K := ℂ_[ℓ]) 1) ε e
  obtain ⟨⟨C, q, H⟩, c, p, D⟩ := And.intro (Roots.exists_height_le ℂ_[ℓ] l) (Roots.exists_le_height ℂ_[ℓ] p)
  obtain ⟨k, K⟩ := (eventually_le_pow ‖a‖).exists
  obtain ⟨j, J⟩ := PadicInt.denseRange_natCast.exists_mem_open (s := {j : ℤ_[ℓ] | ‖j * (ℓ : ℚ_[ℓ])⁻¹ ^ k - a‖₊ * C < c})
    (isOpen_lt (by have : Continuous fun c : ℤ_[ℓ] => (c : ℚ_[ℓ]) := continuous_subtype_val; fun_prop) continuous_const)
    ⟨⟨a * ℓ ^ k, by grw [norm_mul, K]; simp⟩, show ‖a * ℓ ^ k * _ - a‖₊ * C < c by simpa⟩
  refine ⟨_, pow_mem (h.base k) j, fun z m => ?_⟩
  simpa [Roots.apply_nat_mul, dist_eq_norm] using (@u ((j * (ℓ : ℚ_[ℓ])⁻¹ ^ k) • z.base) (a • z.base) <| lt_of_not_ge fun l => (show _ < c from J).not_ge <| by
    rw [dist_eq_norm, ← sub_smul] at l; grw [D _ l, Roots.height_smul, H _ (b z m).1]; simp).le

variable (u : U ∈ 𝒰)
include u

theorem Closed.const (h : Closed R) {c} (o : ¬Null 𝒰 fun z => (z.side k).leg c) :
    ∃ g ∈ R, ∀ᶠ z : Pt n in 𝒰, ‖(z.side k).sharp c - g z‖₊ ≤ z.base.blur * (z.side k).leg c := by
  simp only [Shtuka.side] at o ⊢; split_ifs at o ⊢; · exact ⟨_, R.algebraMap_mem (Roots.sharp Roots.unity c), by simp⟩
  obtain ⟨⟨ε, e, o⟩, _, _, a, p, b⟩ := And.intro (not_null.1 o) s.1
  obtain ⟨r, q, l⟩ := Roots.exists_le_norm ℂ_[ℓ] (C := ⟨a, p.le⟩) p
  obtain ⟨g, x, d, y, _, H⟩ := (h.family s).approx q (fun z m => l _ ((b z m).2.trans z.base.nnnorm_log_le)) (Subalgebra.algebraMap_mem _ c) e
  refine ⟨_, mul_mem x (h.inv y), ?_⟩; filter_upwards [o, u] with z o m
  rw [← nnnorm_neg]; simpa [o, div_eq_mul_inv] using (H z m).2

theorem relation {ι : Type} {r} (t : Finset ι) (v : ι → Fin r → Curve) (l : r < #t) : ∃ c : ι → Curve, (∃ i ∈ t, c i ≠ 0) ∧
    (∀ i, Null 𝒰 (fun z => (z.side k).leg (c i)) → c i = 0) ∧ ∀ j, Null 𝒰 fun z => (z.side k).leg (∑ i ∈ t, c i * v i j) := by
  classical
  let P : Ideal Curve :=
    { carrier := {c | Null 𝒰 fun z => (z.side k).leg c}
      zero_mem' := by simpa using Null.zero
      add_mem' a b := (a.max b).mono fun _ => Valuation.map_add ..
      smul_mem' c _ a := (a.mul ((s.leg_le k fun _ => c).imp fun _ h => mem_of_superset u (h · · 0))).mono (by simp [mul_comm]) }
  have : P.IsPrime := ⟨P.ne_top_iff_one.2 (not_null.2 ⟨1, by simp⟩), fun h => or_iff_not_imp_left.2 (Null.cancel (Null.mono h (by simp)))⟩
  obtain ⟨c, e, i, m, o⟩ := (not_linearIndepOn_finset_iff (R := Curve ⧸ P) (v := fun i j => Ideal.Quotient.mk P (v i j)) (s := t)).1
    fun h => l.not_ge (by simpa using h.fintype_card_le_finrank)
  have this (i) : ∃ d, Ideal.Quotient.mk P d = c i ∧ (c i = 0 → d = 0) := by
    by_cases h : c i = 0; exacts [⟨0, by simp [h]⟩, by simpa [h] using Ideal.Quotient.mk_surjective _]
  choose d a b using this
  exact ⟨d, ⟨i, m, fun h => o (by simp [← a, h])⟩, fun i h => b i (a i ▸ Ideal.Quotient.eq_zero_iff_mem.2 h),
    fun j => (Ideal.Quotient.eq_zero_iff_mem (I := P)).1 (by simpa [a] using congrFun e j)⟩

variable (𝒰 k R) in
def Reads (d : Pt n → ℂ_[ℓ]) (f : Pt n → Curve) : Prop := ∃ g ∈ R, ∀ᶠ z : Pt n in 𝒰, ‖(z.side k).sharp (f z) - d z * g z‖₊ ≤ z.base.blur * (z.side k).leg (f z)

theorem exists_basis {r} {Q : Pt n → Fin r → Curve} (b : ∀ j, ∃ C, ∀ᶠ z : Pt n in 𝒰, (z.side k).leg (Q z j) ≤ C) (A : Finset (Fin r → Curve))
    (o : ∀ a ∈ A, ¬Null 𝒰 fun z => (z.side k).leg (a ⬝ᵥ Q z)) :
    ∃ T ⊆ A, #T ≤ r ∧ ∀ R d, Closed R → (∀ a ∈ T, Reads 𝒰 k R d (a ⬝ᵥ Q ·)) → ∀ a ∈ A, Reads 𝒰 k R d (a ⬝ᵥ Q ·) := by
  classical
  induction A using Finset.eraseInduction with | H A I
  obtain l | l := le_or_gt #A r; · exact ⟨A, le_rfl, l, fun _ _ _ => id⟩
  obtain ⟨c, ⟨i, x, p⟩, C, N⟩ := relation (k := k) s u A id l
  replace N : Null 𝒰 fun z => (z.side k).leg (∑ a ∈ A, c a * a ⬝ᵥ Q z) := by
    have N (j) := (N j).mul (b j)
    simp only [← map_mul] at N
    exact (Null.sum (t := univ) N).mono fun z => by simp only [dotProduct, mul_sum, sum_mul, mul_assoc, id]; rw [sum_comm]
  obtain ⟨a, m, M⟩ := (𝒰.eventually_exists_mem_iff A.finite_toSet).1 (.of_forall fun z => A.exists_max_image (fun a => (z.side k).leg (c a * a ⬝ᵥ Q z)) ⟨i, x⟩)
  obtain ⟨δ, e, D⟩ := not_null.1 fun h : Null 𝒰 _ => o i x (h.cancel (mt (C i) p))
  replace D := (D.and M).mono fun z h => h.1.trans ((map_mul ..).symm.trans_le (h.2 i x))
  obtain ⟨T, t, l, H⟩ := I a m fun b m => o b (mem_of_mem_erase m)
  refine ⟨T, t.trans (erase_subset ..), l, fun R d h K b y => ?_⟩
  specialize H R d h K
  obtain rfl | q := eq_or_ne a b; swap; · exact H b (mem_erase.2 ⟨q.symm, y⟩)
  choose! g G H using H
  have this (b) : ∃ g ∈ R, ∀ᶠ z : Pt n in 𝒰, ‖(z.side k).sharp (c b) - g z‖₊ ≤ z.base.blur * (z.side k).leg (c b) := by
    by_cases e : c b = 0; exacts [⟨0, by simp [e]⟩, h.const s u (mt (C b) e)]
  choose f F K using this
  refine ⟨(-∑ b ∈ A.erase a, f b * g b) * (f a)⁻¹, mul_mem (neg_mem (sum_mem fun b m => mul_mem (F b) (G b m))) (h.inv (F a)), ?_⟩
  filter_upwards [u, M, D, null_iff.1 N _ (mul_pos (negPower_pos 1) e), A.eventually_all.2 fun b _ => K b, (A.erase a).eventually_all.2 H] with z u M D N K H
  have o : (z.side k).sharp (c a) ≠ 0 := by rw [← nnnorm_ne_zero_iff, Roots.nnnorm_sharp]; exact left_ne_zero_of_mul (map_mul (z.side k).leg .. ▸ (e.trans_le D).ne')
  rw [← mul_div_cancel_left₀ ((z.side k).sharp _) o, Pi.mul_apply, ← mul_assoc, Pi.inv_apply, ← div_eq_mul_inv]
  refine nn_div_sub_le o (Roots.blur_lt_one (Roots.ne_of_log (s.log_ne u))) ?_ (by simpa using K a m) (by simp [o])
  rw [Roots.nnnorm_sharp, mul_assoc, ← map_mul, mul_comm _ (c a)]
  have S := (Roots.sharp_sum M).trans (mul_le_mul_left (z.blur_side k) _)
  have P := IsUltrametricDist.nnnorm_sum_le_of_forall_le fun b m => ((z.side k).sharp_mul (c b) (b ⬝ᵥ Q z)).trans (mul_le_mul' (z.blur_side k) (M b m))
  have E := IsUltrametricDist.nnnorm_sum_le_of_forall_le fun b m => (nn_mul_sub_le z.base.blur_le_one (Roots.nnnorm_sharp _).le (Roots.nnnorm_sharp _).le
    (K b (mem_of_mem_erase m)) (H b m)).trans (mul_le_mul_right ((map_mul ..).symm.trans_le (M b (mem_of_mem_erase m))) _)
  convert nn_sub_le (nn_sub_le (nn_sub_le ((Roots.nnnorm_sharp _).trans_le (N.le.trans (mul_le_mul' z.base.le_blur D))) S) P) E using 2
  simp only [sum_sub_distrib, Pi.neg_apply, Finset.sum_apply, Pi.mul_apply, mul_left_comm _ (d z), ← mul_sum]; simp only [sum_erase_eq_sub m]; ring

theorem exists_side (P : Matrix (Fin n) (Fin n) ℚ_[ℓ]) (A : Finset (Fin n → Curve)) (k) : ∃ (d : Pt n → ℂ_[ℓ]) (x : Finset (Pt n → ℂ_[ℓ])), #x ≤ P.rank - 1 ∧
    (∃ C > 0, ∀ᶠ z in 𝒰, ‖d z‖₊ ≤ C) ∧ ∀ R, Closed R → (∀ f ∈ x, f ∈ R) → ∀ a ∈ A, ∀ η > 0, ∃ g ∈ R, ∀ᶠ z : Pt n in 𝒰,
      ‖z.form k (a ᵥ* P.map (algebraMap ..)) - d z * g z‖₊ ≤ max η (z.base.blur * ‖z.form k (a ᵥ* P.map (algebraMap ..))‖₊) := by
  classical
  obtain ⟨B, C, e⟩ : ∃ (B : Matrix (Fin n) (Fin P.rank) ℚ_[ℓ]) (C : Matrix (Fin P.rank) (Fin n) ℚ_[ℓ]), P = B * C := by
    have b := Module.finBasisOfFinrankEq _ _ P.rank_eq_finrank_span_row.symm
    refine ⟨of fun i => b.repr ⟨P i, Submodule.subset_span ⟨i, rfl⟩⟩, of (b ·), Matrix.ext fun i j => ?_⟩
    simpa [mul_apply, -Module.Basis.sum_repr] using congr(($(b.sum_repr ⟨P i, Submodule.subset_span ⟨i, rfl⟩⟩)).1 j).symm
  let Q (z : Pt n) := C.map (algebraMap _ Curve) *ᵥ z.vector k
  have E (a) (z : Pt n) : z.form k (a ᵥ* P.map (algebraMap ..)) = (z.side k).sharp (a ᵥ* B.map (algebraMap ..) ⬝ᵥ Q z) := by
    rw [dotProduct_mulVec, vecMul_vecMul, ← Matrix.map_mul, ← e]; rfl
  have b (a) : ∃ C, ∀ᶠ z : Pt n in 𝒰, (z.side k).leg (a ⬝ᵥ z.vector k) ≤ C := (s.leg_le k a).imp fun _ l => mem_of_superset u fun z m =>
    Valuation.map_sum_le _ fun j _ => (map_mul ..).trans_le (mul_le_of_le_of_le_one (l z m j) (z.leg_vector_le (s.log_ne m) k j))
  obtain ⟨T, t, l, H⟩ := exists_basis s u (Q := Q) (fun _ => b _) {a ∈ A.image (· ᵥ* B.map (algebraMap ..)) | ¬Null 𝒰 fun z => (z.side k).leg (a ⬝ᵥ Q z)}
    fun _ m => (mem_filter.1 m).2
  obtain ⟨d, x, c, D, K⟩ : ∃ (d : Pt n → ℂ_[ℓ]) (x : Finset (Pt n → ℂ_[ℓ])), #x ≤ #T - 1 ∧ (∃ C > 0, ∀ᶠ z in 𝒰, ‖d z‖₊ ≤ C) ∧
      ∀ R : Subalgebra ℂ_[ℓ] _, (∀ f ∈ x, f ∈ R) → ∀ a ∈ T, Reads 𝒰 k R d (a ⬝ᵥ Q ·) := by
    obtain rfl | ⟨a, m⟩ := T.eq_empty_or_nonempty; · exact ⟨1, ∅, by simp, ⟨1, by simp⟩, by simp⟩
    obtain ⟨⟨c, p, o⟩, D, b⟩ := And.intro (not_null.1 (mem_filter.1 (t m)).2) (b (a ᵥ* C.map (algebraMap ..)))
    refine ⟨fun z => (z.side k).sharp (a ⬝ᵥ Q z), (T.erase a).image fun b z => (z.side k).sharp (b ⬝ᵥ Q z) / (z.side k).sharp (a ⬝ᵥ Q z),
      card_image_le.trans (card_erase_of_mem m).le, ⟨max D 1, by simp, b.mono fun z b => by simp [Q, dotProduct_mulVec, b]⟩, fun R h b x => ?_⟩
    obtain rfl | q := eq_or_ne b a; · exact ⟨1, by simp⟩
    refine ⟨_, h _ (mem_image_of_mem _ (mem_erase.2 ⟨q, x⟩)), o.mono fun z o => ?_⟩
    rw [mul_div_cancel₀ _ (nnnorm_pos.1 ((p.trans_le o).trans_eq (Roots.nnnorm_sharp _).symm))]; simp
  refine ⟨d, x, by omega, D, fun R h m a y η p => ?_⟩
  simp only [E, Roots.nnnorm_sharp]
  by_cases N : Null 𝒰 fun z => (z.side k).leg (a ᵥ* B.map (algebraMap ..) ⬝ᵥ Q z)
  · exact ⟨0, zero_mem _, (null_iff.1 N η p).mono fun z h => by simp [h.le]⟩
  exact (H R d h (K R m) _ (mem_filter.2 ⟨mem_image_of_mem _ y, N⟩)).imp fun _ h => ⟨h.1, h.2.mono fun _ => le_sup_of_le_right⟩

omit s u in
theorem exists_closed (𝒰 : Ultrafilter (Pt n)) (x : Finset (Pt n → ℂ_[ℓ])) : ∃ R, Closed R ∧ (∀ f ∈ x, f ∈ R) ∧
    ∀ r (t : Fin r → Pt n → ℂ_[ℓ]), (∀ i, t i ∈ R) → Free (𝒰 : Filter _) t → r ≤ #x + 1 := by
  classical
  obtain ⟨E, _, _, φ, e⟩ : ∃ (E : Type) (_ : Field E) (_ : Algebra ℂ_[ℓ] E) (φ : (Pt n → ℂ_[ℓ]) →ₐ[ℂ_[ℓ]] E), (∀ f, φ f⁻¹ = (φ f)⁻¹) ∧ ∀ f, φ f = 0 → f =ᶠ[𝒰] 0 := by
    let φ := Germ.coeRingHom (R := ℂ_[ℓ]) 𝒰.1
    let := (φ.comp (algebraMap ℂ_[ℓ] _)).toAlgebra
    exact ⟨𝒰.1.Germ ℂ_[ℓ], inferInstance, this, ⟨φ, fun _ => rfl⟩, fun _ => rfl, fun _ => Germ.coe_eq.1⟩
  let y := (insert (·.base 1) x).image φ
  let F := (Subalgebra.algebraicClosure (Algebra.adjoin ℂ_[ℓ] (y : Set E)) E).restrictScalars ℂ_[ℓ]
  have m (f) (m : f ∈ insert (·.base 1) x) : φ f ∈ F := isAlgebraic_algebraMap (⟨_, Algebra.subset_adjoin (mem_image_of_mem φ m)⟩ : Algebra.adjoin ℂ_[ℓ] (y : Set E))
  refine ⟨F.comap φ, ⟨fun {g} h => show φ _ ∈ F from e.1 g ▸ IsAlgebraic.inv h, fun k => IsAlgebraic.of_pow (n := ℓ ^ k) (Nat.pow_pos ell_prime.pos) ?_⟩,
    fun f h => m f (mem_insert_of_mem h), fun r t h f => ?_⟩
  · change φ _ ^ _ ∈ F; rw [← map_pow]; convert m _ (mem_insert_self ..); simp [← Roots.apply_nat_mul]
  have i : AlgebraicIndependent ℂ_[ℓ] (φ <| t ·) := algebraicIndependent_iff.2 fun P o => by_contra fun p => by
    rw [← MvPolynomial.comp_aeval_apply] at o
    obtain ⟨z, a, b⟩ := ((e.2 _ o).and (f.eventually_ne p)).exists
    exact b ((MvPolynomial.comp_aeval_apply t (Pi.evalAlgHom ℂ_[ℓ] _ z) P).symm.trans a)
  have := ((AlgebraicIndependent.matroid_indep_iff.2 i.to_subtype_range).encard_le_eRk_of_subset (X := (AlgebraicIndependent.matroid ℂ_[ℓ] E).closure y)
    (by rw [AlgebraicIndependent.matroid_closure_eq]; exact Set.range_subset_iff.2 h))
  grw [Matroid.eRk_closure_eq, Matroid.eRk_le_encard] at this
  replace := i.injective.encard_range.ge.trans this
  exact le_trans (b := #y) (by simpa using this) ((card_image_le (f := φ)).trans (card_insert_le (·.base 1) x) : #y ≤ _)
end Thin

theorem Steady.frequently_readings_lt_of_free (s : Steady U) (u : U ∈ 𝒰) {P : Fin 2 → Matrix (Fin n) (Fin n) ℚ_[ℓ]} (r : (P 0).rank + (P 1).rank ≤ n) (l : ε ≤ 1)
    (h : ∀ᶠ z : Pt n in 𝒰, ∀ k j, z.wall k ((1 - P k) j) < ε) : ∃ᶠ S in readingsFilter U ε, S.F = 𝒰.1 ∧
      ∀ r (t : Fin r → Pt n → ℂ_[ℓ]), (∀ i, t i ∈ S.R) → Free (𝒰 : Filter _) t → r < n := by
  classical
  refine ((hasBasis_iInf_principal_finite fun a => {S : PeriodApproxReading n ε | a ∈ S.forms}).principal_inf _).frequently_iff.2 fun A f => ?_
  obtain ⟨A, rfl⟩ := f.exists_finset_coe
  have p (k) : (P k).rank ≠ 0 := fun o => by
    rw [rank_eq_finrank_span_row, Submodule.finrank_eq_zero, Submodule.span_eq_bot] at o
    obtain ⟨z, h, m⟩ := (h.and u).exists
    obtain ⟨j, e, -⟩ := z.cross (s.log_ne m) k
    simpa [show P k = 0 from funext fun i => o _ ⟨i, rfl⟩, z.wall_eq (s.log_ne m), Shtuka.form, dotProduct, one_apply, e] using (h k j).trans_le l
  choose d x c D H using fun k => Thin.exists_side s u (P k) A k
  obtain ⟨R, C, m, T⟩ := Thin.exists_closed 𝒰 (univ.biUnion x)
  have e := (h.exists.choose_spec 0 0).pos
  refine ⟨⟨𝒰, R, fun h _ => C.inv h, C.base, A, fun z => max z.base.blur (univ.sup fun p : _ × _ => z.wall p.1 ((1 - P p.1) p.2) / ε), ?_,
    fun k => ⟨d k, D k, fun a y η q => ?_⟩⟩, ⟨u, by simp⟩, rfl, fun i t a b => ?_⟩
  · filter_upwards [h, u] with z h m
    exact ⟨le_sup_left, max_lt (Roots.blur_lt_one (Roots.ne_of_log (s.log_ne m))) ((Finset.sup_lt_iff one_pos).2 fun _ _ => (div_lt_one e).2 (h ..))⟩
  · obtain ⟨g, G, H⟩ := H k R C (fun f h => m f (mem_biUnion.2 ⟨k, mem_univ _, h⟩)) a y η q
    use g, G; filter_upwards [H, u] with z H m B x y w
    have : ‖z.form k a - z.form k (a ᵥ* (P k).map (algebraMap ..))‖₊ ≤ B := Roots.sharp_sub_le (k := by grw [z.blur_side, ← y, Shtuka.form, Roots.nnnorm_sharp]) <| by
      rw [← sub_dotProduct, show a - a ᵥ* (P k).map (algebraMap ..) = a ᵥ* (algebraMap _ Curve).mapMatrix (1 - P k) by rw [map_sub]; simp [vecMul_sub], ← dotProduct_mulVec]
      refine Valuation.map_sum_le _ fun j _ => le_trans ?_ (w j)
      grw [← le_max_right, ← le_sup (mem_univ (k, j)), div_mul_cancel₀ _ e.ne', z.wall_eq (s.log_ne m), Shtuka.form, Roots.nnnorm_sharp, map_mul, mul_comm]; rfl
    simpa using nn_add_le this (H.trans (max_le x (by
      grw [(nn_le_iff (this.trans (le_max_left B ‖z.form k a‖₊))).1 le_sup_right, mul_max, y, z.base.blur_le_one]; simp)))
  have := T i t a b
  grw [card_biUnion_le, Fin.sum_univ_two, c, c] at this
  have := p 0; have := p 1; omega

end SteinbergForms.Leaf
