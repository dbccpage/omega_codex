import Gln.GaussianModel.SteinbergForms.Local.ThetaSections.IntegralFunctions
import Gln.GaussianModel.SteinbergForms.Legs.Congruences.IntegralAutomorphisms

noncomputable section
namespace SteinbergForms.Local
open MvPowerSeries Abelian Filter Topology Matrix SteinbergForms.Leaf SteinbergForms.Leaf.Roots LocalThetaSections
open SteinbergRankThree.Datum (ℓ)
open Fintype (card)

variable [SteinbergRankThree.Datum] {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] {k m : ℕ} {ε δ ε' δ' : ℝ} {U U' W W' : Set (Pt ι)} {x y : Pt ι} {a : ι → ℚ_[ℓ]}
  {𝔞 : AddSubgroup (ι → ℚ_[ℓ])} {f g : Pt ι → ℂ_[ℓ]}

namespace LocalThetaSections

open Classical in
def mean (k m : ℕ) : (Pt ι → ℂ_[ℓ]) →ₗ[ℂ_[ℓ]] Pt ι → ℂ_[ℓ] :=
  (((ℓ ^ m : ℕ) : ℂ_[ℓ]) ^ card ι)⁻¹ • ∑ u : ι → Fin (ℓ ^ m), LinearMap.funLeft _ _ (· + fun j => (u j * ℓ ^ k : ℚ_[ℓ]) • unity)

theorem coordAt_shift (u : ι → ℕ) : coordAt k (x + fun j => (u j * ℓ ^ k : ℚ_[ℓ]) • unity) = coordAt k x := by
  ext j; simp [coordAt, p_ne, unity_eq_one.2 (IsUltrametricDist.norm_natCast_le_one ℚ_[ℓ] (u j))]

theorem mean_le (h : ∀ y, coordAt k y = coordAt k x → ‖f y‖ ≤ ε) : ‖mean k m f x‖ ≤ ((ℓ : ℝ) ^ m) ^ card ι * ε := by
  simp only [mean, LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  exact norm_mul_le_of_le (by simp [norm_p]) (sum_le ((norm_nonneg _).trans (h x rfl)) fun u _ => h _ (coordAt_shift _))

theorem mean_mul (h : ∀ y, coordAt k y = coordAt k x → g y = g x) : mean k m (f * g) x = mean k m f x * g x := by
  simp [mean, h _ (coordAt_shift _), Finset.sum_mul, mul_assoc]

open Classical in
theorem mean_chr (h : a ∈ lev ι (m + k)) : mean k m (chr a) = if a ∈ lev ι k then chr a else 0 := by
  have n (k j) : (unity : Roots ℂ_[ℓ]) (ℓ ^ k * a j) = 1 ↔ ‖a j‖ ≤ (ℓ : ℝ) ^ k := by simp [unity_eq_one, inv_mul_le_one₀ (pow_pos p_pos k)]
  have := mean_pow (w := fun j => (unity : Roots ℂ_[ℓ]) (ℓ ^ k * a j)) (pow_ne_zero m (NeZero.ne ℓ)) fun j => by
    rw [← apply_nat_mul, Nat.cast_pow, ← mul_assoc, ← pow_add, n]; exact mem_lev.1 h j
  simp only [n, ← mem_lev] at this
  ext x
  refine .trans ?_ ((congrArg (chr a x * ·) this).trans (by split <;> simp))
  simp only [mean, LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply, Finset.sum_apply, LinearMap.funLeft_apply, chr_add_pt, ← Finset.mul_sum, smul_eq_mul]
  rw [mul_left_comm]; simp [chr, mul_assoc, apply_nat_mul]

theorem mean_self (h : ∀ y, coordAt k y = coordAt k x → g y = g x) : mean k m g x = g x := by
  simpa [mean_chr (zero_mem _), Pi.mul_def] using mean_mul (f := chr 0) (m := m) h

theorem Approx.mean {P} (h : Approx P f) (k m) (b : Bdd U) (p : 0 < ε) :
    ∃ g, P g ∧ ∀ x ∈ U, ‖f x - g x‖ ≤ ε ∧ ∀ u : Pt ι → ℂ_[ℓ], (∀ y, ‖u y‖ ≤ 1) → ‖mean k m (u * f) x - mean k m (u * g) x‖ ≤ ε := by
  have c : 1 ≤ ((ℓ : ℝ) ^ m) ^ card ι := one_le_pow₀ (one_le_pow₀ one_lt_p.le)
  obtain ⟨g, i, n⟩ := h {y | ∃ x ∈ U, coordAt k y = coordAt k x} ((bdd_iff k).2 (Eventually.mono ((bdd_iff k).1 b) fun _ h _ ⟨x, o, e⟩ => e ▸ h x o)) _
    (div_pos p (one_pos.trans_le c))
  refine ⟨g, i, fun x o => ⟨(n x ⟨x, o, rfl⟩).trans (div_le_self p.le c), fun u l => ?_⟩⟩
  rw [← Pi.sub_apply, ← map_sub, ← mul_sub]
  exact (mean_le fun y e => norm_mul_le_of_le (l y) (n y ⟨x, o, e⟩)).trans (by rw [one_mul, mul_div_cancel₀ _ (one_pos.trans_le c).ne'])

theorem characterClosureSubring.mean (h : f ∈ characterClosureSubring (lev ι (m + k))) : mean k m f ∈ characterClosureSubring (lev ι k) := by
  induction h using characterClosureSubring.induction with
  | char c a u l =>
    rw [show (c * chr a ·) = c • chr a from rfl, map_smul, mean_chr l]
    exact characterClosureSubring.mul (characterClosureSubring.const u) (by split; exacts [characterClosureSubring.chr ‹_›, zero_mem _])
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | lim f _ h => exact characterClosureSubring.of_near fun U b ε p => let ⟨_, i, n⟩ := h.mean k m b p; ⟨_, i.2, fun x o => by simpa using (n x o).2 1 (by simp)⟩

theorem polys_le {S : Submodule ℂ_[ℓ] (Pt ι → ℂ_[ℓ])} (h : ∀ a ∈ lev ι k, chr a ∈ S) (i : f ∈ polys ι k) : f ∈ S := by
  refine Submodule.span_le.2 (fun f m => ?_) ((Algebra.adjoin_eq_span ℂ_[ℓ] (chr '' {a : ι → ℚ_[ℓ] | ‖a‖ ≤ (ℓ : ℝ) ^ k})).le i)
  suffices ∃ a ∈ lev ι k, chr a = f from this.elim fun a e => e.2 ▸ h a e.1
  induction m using Submonoid.closure_induction with
  | mem _ h => exact h
  | one => exact ⟨0, zero_mem _, funext chr_zero⟩
  | mul _ _ _ _ a b => obtain ⟨a, u, rfl⟩ := a; obtain ⟨b, v, rfl⟩ := b; exact ⟨_, add_mem u v, funext (chr_add a b)⟩

theorem polys_bounded (i : f ∈ polys ι k) : ∃ F ∈ bounded ι, ∀ x, ev F (coordAt k x) = f x := by
  induction i using Algebra.adjoin_induction with
  | mem _ h => obtain ⟨a, h, rfl⟩ := h; exact (characterClosureSubring.exists_ev (characterClosureSubring.chr h)).imp fun _ => .imp_left bdd
  | algebraMap c => exact ⟨C c, (bounded ι).algebraMap_mem c, by simp⟩
  | add _ _ _ _ a b => obtain ⟨_, a, h⟩ := a; obtain ⟨_, b, l⟩ := b; exact ⟨_, add_mem a b, fun x => by simp [ev_add a b (coordAt_lt k x), h, l]⟩
  | mul _ _ _ _ a b => obtain ⟨_, a, h⟩ := a; obtain ⟨_, b, l⟩ := b; exact ⟨_, mul_mem a b, fun x => by simp [ev_mul a b (coordAt_lt k x), h, l]⟩

end LocalThetaSections

namespace Splits

theorem mono (h : Splits k U U' ε δ f) (u : W ⊆ U) (v : W' ⊆ U') (e : ε ≤ ε') (d : δ ≤ δ') : Splits k W W' ε' δ' f :=
  let ⟨g, m, a, b⟩ := h; ⟨g, m, fun x o => (a x (u o)).trans e, fun x o => (b x (v o)).trans d⟩

theorem up (h : Splits k U U' ε δ f) (l : k ≤ m) : Splits m U U' ε δ f := h.imp fun _ => .imp_left (Algebra.adjoin_mono (Set.image_mono (lev_mono l)) ·)

protected theorem sum {f : J → Pt ι → ℂ_[ℓ]} (h : ∀ j, Splits k U U' ε δ (f j)) (e : 0 ≤ ε) (d : 0 ≤ δ) : Splits k U U' ε δ (∑ j, f j) := by
  choose g m a b using h
  exact ⟨∑ j, g j, sum_mem fun j _ => m j, fun x o => by simpa using sum_le (s := .univ) e fun j _ => a j x o, fun x o => by simpa using sum_le d fun j _ => b j x o⟩

protected theorem mul (h : Splits k U U' ε δ f) (i : g ∈ characterClosureSubring (lev ι k)) (b : Bdd U) (b' : Bdd U') (p : 0 < ε) : Splits k U U' ε δ (g * f) := by
  obtain ⟨q, m, u, v⟩ := h
  obtain ⟨F, ⟨B, l⟩, e⟩ := polys_bounded m
  obtain ⟨r, o, n⟩ := characterClosureSubring.exists_poly i _ (b.union b') (min 1 (ε / max B 1)) (by positivity)
  refine ⟨r * q, mul_mem o m, fun x o => near_trans (b := g x * q x) ?_ ?_, fun x o => ?_⟩
  · simpa [mul_sub] using norm_mul_le_of_le (characterClosureSubring.le i x) (u x o)
  · grw [Pi.mul_apply, ← sub_mul, norm_mul, n x (.inl o), ← e, ev_le_of_coeff (coordAt_lt k x).le fun d => (l d).trans (le_max_left B 1), min_le_right,
      div_mul_cancel₀ _ (by positivity)]
  · simpa using norm_mul_le_of_le (le_of_near ((norm_sub_rev ..).trans_le ((n x (.inr o)).trans (min_le_left ..))) (characterClosureSubring.le i x)) (v x o)

protected theorem comp (h : Splits k U U' ε δ f) {B : Matrix ι κ ℚ_[ℓ]} (l : ∀ i j, ‖B i j‖ ≤ (ℓ : ℝ) ^ m) :
    Splits (k + m) (lin B ⁻¹' U) (lin B ⁻¹' U') ε δ fun x => f (lin B x) :=
  let ⟨g, i, a, b⟩ := h
  ⟨g ∘ lin B, polys_le (S := (polys κ _).toSubmodule.comap (.funLeft _ _ (lin B)))
    (fun a h => Algebra.subset_adjoin ⟨_, vecMul_lev l h, (funext (chr_lin a B)).symm⟩) i, fun _ => a _, fun _ => b _⟩

protected theorem mean (h : Splits (m + k) U U' ε δ f) (u : Periodic k U) (v : Periodic k U') :
    Splits k U U' (((ℓ : ℝ) ^ m) ^ card ι * ε) (((ℓ : ℝ) ^ m) ^ card ι * δ) (mean k m f) := by
  obtain ⟨g, i, a, b⟩ := h
  refine ⟨_, polys_le (S := (polys ι k).toSubmodule.comap (mean k m)) (fun a h => ?_) i, fun x o => ?_, fun x o => mean_le fun y e => b y (v x o y e)⟩
  · rw [Submodule.mem_comap, mean_chr h]; split; exacts [Algebra.subset_adjoin ⟨a, ‹_›, rfl⟩, zero_mem _]
  · rw [← Pi.sub_apply, ← map_sub]; exact mean_le fun y e => a y (u x o y e)

theorem down (h : Splits m U U' ε δ f) (u : Periodic k U) (v : Periodic k U') (e : ∀ x y, coordAt k y = coordAt k x → f y = f x) :
    Splits k U U' (((ℓ : ℝ) ^ m) ^ card ι * ε) (((ℓ : ℝ) ^ m) ^ card ι * δ) f :=
  (funext fun x => mean_self (e x) : mean k m f = f) ▸ (h.up le_self_add).mean u v

end Splits

namespace LocalThetaSections
variable [DecidableEq J] {e e' : J → Pt ι → ℂ_[ℓ]}

def HasDual (m : ℕ) (e : J → Pt ι → ℂ_[ℓ]) : Prop := ∀ i, ∃ f ∈ characterClosureSubring (lev ι m), ∀ j x, mean 0 m (f * e j) x = if i = j then 1 else 0

theorem mean_comb {φ : J → Pt ι → ℂ_[ℓ]} (h : ∀ j, φ j ∈ characterClosureSubring (lev ι 0)) : mean 0 m (f * ∑ j, e j * φ j) x = ∑ j, mean 0 m (f * e j) x * φ j x := by
  simp only [Finset.mul_sum, map_sum, Finset.sum_apply, ← mul_assoc, fun j => mean_mul (f := f * e j) (m := m) (x := x) fun _ => characterClosureSubring.periodic (h j)]

theorem HasDual.coeff (h : HasDual m e) (i) : ∃ f ∈ characterClosureSubring (lev ι m), ∀ φ : J → Pt ι → ℂ_[ℓ], (∀ j, φ j ∈ characterClosureSubring (lev ι 0)) → mean 0 m (f * ∑ j, e j * φ j) = φ i :=
  (h i).imp fun _ => .imp_right fun h _ m => funext fun x => by simp [mean_comb m, h]

theorem exists_gram (a : ∀ j, e j ∈ characterClosureSubring (lev ι m)) (b : ∀ j, e' j ∈ characterClosureSubring (lev ι m)) (u : ‖det (.of fun i j => mean 0 m (e' i * e j) 0)‖ = 1) :
    ∃ E : (Matrix J J (characterClosureSubring (lev ι 0)))ˣ, ∀ i j, mean 0 m (e' i * e j) = E.1 i j := by
  let E : Matrix J J (characterClosureSubring (lev ι 0)) := .of fun i j => ⟨_, characterClosureSubring.mean (mul_mem (b i) (a j))⟩
  replace u : ‖E.det.1 0‖ = 1 := (congrArg _ (RingHom.map_det ((Pi.evalRingHom _ 0).comp (characterClosureSubring _).subtype) E)).trans u
  exact ⟨((isUnit_iff_isUnit_det E).2 (.of_mul_eq_one ⟨_, characterClosureSubring.inv E.det.2 u⟩ (Subtype.ext (funext fun x =>
    mul_inv_cancel₀ (norm_ne_zero_iff.1 (by simp [characterClosureSubring.norm_eq E.det.2 u])))))).unit, fun _ _ => rfl⟩

theorem hasDual_of_det (a : ∀ j, e j ∈ characterClosureSubring (lev ι m)) (b : ∀ j, e' j ∈ characterClosureSubring (lev ι m)) (u : ‖det (.of fun i j => mean 0 m (e' i * e j) 0)‖ = 1) : HasDual m e := by
  obtain ⟨E, h⟩ := exists_gram a b u
  refine fun i => ⟨∑ j, e' j * (E⁻¹.1 i j).1, sum_mem fun j _ => mul_mem (b j) (characterClosureSubring.up (Subtype.prop _) m.zero_le), fun j x => ?_⟩
  rw [mul_comm, mean_comb fun _ => Subtype.prop _]
  have := congr(($(E.inv_mul) i j).1 x)
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  refine .trans ?_ (this.trans (by split <;> rfl))
  simp [-coe_units_inv, mul_comm (e j), h, mul_comm ((E.1 _ j).1 x)]

theorem HasDual.mul (h : HasDual m e) (b : g ∈ characterClosureSubring (lev ι m)) (u : ‖g 0‖ = 1) : HasDual m (g * e ·) := fun i => by
  obtain ⟨f, o, h⟩ := h i
  refine ⟨_, mul_mem o (characterClosureSubring.inv b u), fun j x => .trans (congrArg (mean 0 m · x) (funext fun y => ?_)) (h j x)⟩
  have : g y ≠ 0 := norm_ne_zero_iff.1 (by simp [characterClosureSubring.norm_eq b u y])
  simp only [Pi.mul_apply]; field_simp

theorem HasDual.near {t : Pt ι → κ → ℂ_[ℓ]} {d : J → κ →₀ ℕ} (h : HasDual m fun i x => ∏ j, t x j ^ d i j) (a : ∀ j, (t · j) ∈ characterClosureSubring (lev ι m)) (z : t 0 = 0) :
    ∃ N, ∀ G : J → MvPowerSeries κ ℂ_[ℓ], (∀ j, G j ∈ integral κ) → (∀ j (c : κ →₀ ℕ), c.degree < N → ‖MvPowerSeries.coeff c (G j - monomial (d j) 1)‖ < 1) →
      HasDual m fun j x => ev (G j) (t x) := by
  obtain ⟨r, l, u⟩ := (under_pi (f := t) (U := {y | coordAt 0 y = 0}) |>.2 fun j => by
    simpa [z] using characterClosureSubring.under (a j) (U := {y | coordAt 0 y = 0}) ((bdd_iff 0).2 (.of_le one_pos (by simp)))).out
  have c : 0 < ((ℓ : ℝ) ^ m) ^ card ι := pow_pos (pow_pos p_pos _) _
  obtain ⟨N, n⟩ := exists_pow_lt_of_lt_one (one_div_pos.2 c) l.2
  choose f o h using h
  refine ⟨N, fun G g low => hasDual_of_det (fun j => characterClosureSubring.ev a z (g j)) o <| congrArg NNReal.toReal
    (Legs.Congr.IsIntegralGeneralLinear.one.of_near (v := NormedField.valuation (K := ℂ_[ℓ])) fun i j => show ‖mean 0 m _ 0 - (1 : Matrix J J ℂ_[ℓ]) i j‖ < 1 from ?_).det⟩
  have b : monomial (d j) 1 ∈ integral κ := fun c => by classical rw [coeff_monomial]; split <;> simp
  let p := truncTotal N (G j - monomial (d j) 1)
  have small (c) : ‖p.coeff c‖ < 1 := by rw [coeff_truncTotal_eq_ite]; split; exacts [low _ _ ‹_›, by simp]
  rw [Matrix.one_apply, ← h i j 0, ← sub_add_cancel (_ - _) (mean 0 m (f i * ∑ c ∈ p.support, p.coeff c • fun x => ∏ j, t x j ^ c j) 0)]
  refine (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt ?_ ?_)
  · simp only [← Pi.sub_apply (mean 0 m _), ← map_sub, ← mul_sub]
    refine (mean_le fun y e => ?_).trans_lt ((lt_div_iff₀' c).1 n)
    have v := u y (by simpa using e)
    have w := v.trans_lt l.2
    have := ev_deep (F := G j - monomial (d j) 1 - (p : MvPowerSeries κ ℂ_[ℓ])) (N := N) (sub_mem (sub_mem (g j) b) (show (p : MvPowerSeries κ ℂ_[ℓ]) ∈ integral κ from fun c => (small c).le)) w.le
      (mem_deep.2 fun c l => by rw [map_sub, MvPolynomial.coeff_coe, coeff_truncTotal _ l, sub_self])
    rw [ev_sub (bdd (sub_mem (g j) b)) (coe_bounded p) w, ev_sub (bdd (g j)) (bdd b) w, ← MvPolynomial.coe_monomial, ev_coe, ev_coe, MvPolynomial.eval_monomial] at this
    simpa [MvPolynomial.eval_eq'] using norm_mul_le_of_le (characterClosureSubring.le (o i) y) (this.trans (pow_le_pow_left₀ (norm_nonneg _) v N))
  · simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, Finset.sum_apply]
    refine (IsUltrametricDist.exists_norm_finsetSum_le _ _).elim fun c l => l.2.trans_lt ?_
    exact (norm_mul_le_of_le le_rfl (characterClosureSubring.le (characterClosureSubring.mean (k := 0) (m := m) (mul_mem (o i) (characterClosureSubring.prod fun j => pow_mem (a j) _))) 0)).trans_lt (by simpa using small c)

theorem finiteRelIndex (l : 𝔞 ≤ lev ι m) : (lev ι 0).relIndex 𝔞 ≠ 0 := by
  have c (k) : (lev ι k : Set (ι → ℚ_[ℓ])) = Metric.closedBall 0 ((ℓ : ℝ) ^ k) := Set.ext fun _ => mem_closedBall_zero_iff.symm
  have : CompactSpace (lev ι m) := isCompact_iff_compactSpace.1 (c m ▸ isCompact_closedBall ..)
  have := ((lev ι 0).addSubgroupOf (lev ι m)).quotient_finite_of_isOpen
    ((c 0 ▸ IsUltrametricDist.isOpen_closedBall _ (by simp) : IsOpen (lev ι 0 : Set (ι → ℚ_[ℓ]))).preimage continuous_subtype_val)
  exact mt (AddSubgroup.relIndex_eq_zero_of_le_right l) AddSubgroup.index_ne_zero_of_finite

theorem exists_basis (l₀ : lev ι 0 ≤ 𝔞) (l : 𝔞 ≤ lev ι m) {t : Pt ι → κ → ℂ_[ℓ]} (h : ∀ j, (t · j) ∈ characterClosureSubring 𝔞) (z : t 0 = 0)
    (s : ∀ a ∈ 𝔞, ∃ F ∈ integral κ, ∀ x, ev F (t x) = chr a x) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J) (d : J → κ →₀ ℕ), card J = (lev ι 0).relIndex 𝔞 ∧ HasDual m (fun i x => ∏ j, t x j ^ d i j) ∧
      ∀ f ∈ characterClosureSubring 𝔞, ∃ φ : J → characterClosureSubring (lev ι 0), ∀ x, f x = ∑ i, (∏ j, t x j ^ d i j) * (φ i).1 x := by
  classical
  let J := 𝔞 ⧸ (lev ι 0).addSubgroupOf 𝔞
  let _ : Fintype J := AddSubgroup.fintypeOfIndexNeZero (finiteRelIndex l)
  let χ (i : J) := chr (-i.out.1)
  have o (i) : χ i ∈ characterClosureSubring (lev ι m) := characterClosureSubring.chr (l (-i.out).2)
  have orth (i : J) (a : 𝔞) : mean 0 m (χ i * chr a.1) = if i = QuotientAddGroup.mk a then χ i * chr a.1 else 0 := by
    rw [show χ i * chr a.1 = chr (-i.out + a).1 from (funext (chr_add _ _)).symm, mean_chr (k := 0) (l (Subtype.prop _))]
    exact if_congr ((QuotientAddGroup.eq (s := (lev ι 0).addSubgroupOf 𝔞)).symm.trans (by rw [QuotientAddGroup.out_eq'])) rfl rfl
  let e (d : κ →₀ ℕ) (x) := ∏ j, t x j ^ d j
  have i (d) : e d ∈ characterClosureSubring 𝔞 := characterClosureSubring.prod fun j => pow_mem (h j) _
  obtain ⟨d, u⟩ : ∃ d : J → κ →₀ ℕ, ‖det (.of fun i j => mean 0 m (χ i * e (d j)) 0)‖ = 1 := by
    have (j : J) : ∃ q : MvPolynomial κ ℂ_[ℓ], ↑q ∈ integral κ ∧ ∀ i, ‖∑ d ∈ q.support, q.coeff d * mean 0 m (χ i * e d) 0 - (1 : Matrix J J ℂ_[ℓ]) i j‖ < 1 := by
      obtain ⟨F, i, f⟩ := s _ j.out.2
      have a : Approx (fun g => ∃ q : MvPolynomial κ ℂ_[ℓ], ↑q ∈ integral κ ∧ ∑ d ∈ q.support, q.coeff d • e d = g) (chr j.out.1) := fun U b ε p =>
        let ⟨q, i, n⟩ := characterClosureSubring.exists_trunc h z i b p; ⟨_, ⟨q, i, rfl⟩, by simpa [f, MvPolynomial.eval_eq'] using n⟩
      obtain ⟨_, ⟨q, i, rfl⟩, n⟩ := a.mean 0 m (bdd_single 0) one_half_pos
      refine ⟨q, i, fun i => lt_of_le_of_lt (le_trans (le_of_eq ?_) ((n 0 rfl).2 _ (characterClosureSubring.le (o i)))) one_half_lt_one⟩
      rw [norm_sub_rev, orth]; simp [Finset.mul_sum, Matrix.one_apply, ite_apply, χ]
    choose q a b using this
    have u : ‖det (.of fun j => ∑ d ∈ (q j).support, (q j).coeff d • fun i => mean 0 m (χ i * e d) 0)‖ = 1 :=
      congrArg NNReal.toReal (Legs.Congr.IsIntegralGeneralLinear.one.of_near (v := NormedField.valuation (K := ℂ_[ℓ])) fun j i => by
        simpa [Matrix.one_apply, eq_comm] using! b j i).det
    rw [det, ← AlternatingMap.coe_multilinearMap] at u
    erw [MultilinearMap.map_sum_finset] at u
    obtain ⟨d, -, v⟩ := IsUltrametricDist.exists_norm_finsetSum_le (Fintype.piFinset fun j => (q j).support) fun d : J → κ →₀ ℕ =>
      (detRowAlternating (n := J) (R := ℂ_[ℓ])).toMultilinearMap fun j => (q j).coeff (d j) • fun i => mean 0 m (χ i * e (d j)) 0
    refine ⟨d, le_antisymm (Legs.Congr.det_le (v := NormedField.valuation (K := ℂ_[ℓ])) fun _ _ => characterClosureSubring.le (characterClosureSubring.mean (k := 0) (m := m) (mul_mem (o _) (characterClosureSubring.mono (i _) l))) 0) (u.ge.trans (v.trans ?_))⟩
    rw [MultilinearMap.map_smul_univ, norm_smul, ← det_transpose]
    exact mul_le_of_le_one_left (norm_nonneg _) (unitBallSubring₈.prod_mem fun j _ => a j _)
  refine ⟨J, inferInstance, inferInstance, inferInstance, d, Fintype.card_eq_nat_card, hasDual_of_det (fun _ => characterClosureSubring.mono (i _) l) o u, fun f a => ?_⟩
  obtain ⟨E, g⟩ := exists_gram (fun _ => characterClosureSubring.mono (i _) l) o u
  obtain ⟨φ, c⟩ := mulVec_surjective_iff_isUnit.2 E.isUnit fun i => ⟨_, characterClosureSubring.mean (k := 0) (mul_mem (o i) (characterClosureSubring.mono a l))⟩
  have key {f} (h : f ∈ characterClosureSubring 𝔞) (x) : f x = ∑ i, (χ i x)⁻¹ * mean 0 m (χ i * f) x := by
    induction h using characterClosureSubring.induction with
    | char c a u l => rw [show (c * chr a ·) = c • chr a from rfl]; simp [orth _ ⟨a, l⟩, ite_apply, mul_left_comm _ c, show ∀ i, χ i x ≠ 0 by simp [χ], J]
    | add _ _ _ _ a b => simp [mul_add, Finset.sum_add_distrib, ← a, ← b]
    | lim f _ h =>
      refine eq_of_forall_dist_le fun ε p => ?_
      obtain ⟨g, ⟨-, e⟩, n⟩ := h.mean 0 m (bdd_single x) p
      refine (dist_eq_norm ..).trans_le (near_trans (n x rfl).1 ?_)
      rw [norm_sub_rev, e, ← Finset.sum_sub_distrib]
      exact sum_le p.le fun i _ => by simpa [← mul_sub, χ] using (n x rfl).2 _ (characterClosureSubring.le (o i))
  refine ⟨φ, fun x => (key a x).trans (.trans ?_ ((key (sum_mem fun j _ => mul_mem (i (d j)) (characterClosureSubring.mono (φ j).2 l₀)) x).symm.trans (Finset.sum_apply ..)))⟩
  refine Fintype.sum_congr _ _ fun i => congrArg _ (congr(($c i).1 x).symm.trans ?_)
  simp [mean_comb fun j => (φ j).2, g, mulVec, dotProduct]

end LocalThetaSections
end SteinbergForms.Local
