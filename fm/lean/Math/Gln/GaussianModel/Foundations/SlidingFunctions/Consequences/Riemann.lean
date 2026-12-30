import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.ExtendedCharacters
import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.EulerProducts
import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.IndependenceOfChoices
import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.MaximumPrinciple

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open Set hiding unit
open Filter Topology Matrix NumberField IsDedekindDomain Module
open Systems hiding frobAt
open scoped ContDiff Classical
variable {G : Type} [Group G] [TopologicalSpace G] {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ p : ℕ} [Fact ℓ.Prime] {ι : ℚ_[ℓ] →+* ℂ}
  {φ φ' : G → ℂ} {α α' : HeightOneSpectrum (𝓞 k) → Multiset ℂ} {w : ℤ} {S : System k ℓ} {n : Type} [Fintype n] [DecidableEq n] {d d' r r' : ℕ}

theorem angles_bound (A : Matrix n n ℂ) : (angles A).card ≤ Fintype.card n ∧ ∀ z ∈ angles A, ‖z‖ ≤ 1 :=
  ⟨by simpa [angles] using A.charpoly.card_roots', Multiset.forall_mem_map_iff.2 fun z _ => by simpa using div_self_le_one _⟩

theorem hasSum_orbit {f : ℕ} (pos : 0 < f) {x : ℂ} (l : ‖x‖ < 1) (A : Multiset ℂ) (b : ∀ z ∈ A, ‖z‖ ≤ 1) :
    ∃ y, HasSum (fun j : ℕ => (if f ∣ j then f * (A.map (· ^ (j / f))).sum else 0) / j * x ^ j) y ∧ Complex.exp y = (A.map fun z => 1 - z * x ^ f).prod⁻¹ := by
  induction A using Multiset.induction with
  | empty => exact ⟨0, by simp⟩
  | cons z A ih =>
    obtain ⟨y, s, e⟩ := ih fun z m => b z (by simp [m])
    have lt : ‖z * x ^ f‖ < 1 := by grw [norm_mul, b z (by simp), one_mul, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) l pos.ne'
    have : HasSum (fun j : ℕ => (if f ∣ j then f * z ^ (j / f) else 0) / j * x ^ j) _ := ((mul_right_injective₀ pos.ne').hasSum_iff fun j m => by
      simp [show ¬f ∣ j from fun ⟨i, e⟩ => m ⟨i, e.symm⟩]).1 ((Complex.hasSum_taylorSeries_neg_log lt).congr_fun fun j => by
        simp [pos, mul_div_mul_left, pos.ne']; ring)
    refine ⟨_, (this.add s).congr_fun fun j => by split_ifs <;> simp; ring, ?_⟩
    simp [Complex.exp_add, e, Complex.exp_neg, Complex.exp_log (isUnit_one_sub_of_norm_lt_one lt).ne_zero, mul_comm]

theorem factorAt_eq [Ideals k] {a : ℝ → ℂ} (prime : p.Prime) (b : ∀ 𝔭, ∀ z ∈ α 𝔭, ‖z‖ ≤ 1) {s : ℂ} (l : 0 < s.re)
    (e : ∀ j : ℕ, 0 < j → a (j * Real.log p) = ∑ 𝔭 ∈ idealsOver k p with degOf 𝔭 ∣ j, degOf 𝔭 * ((α 𝔭).map (· ^ (j / degOf 𝔭))).sum) :
    Statement.factorAt a p s = factorsOver univ α p s := by
  choose y sum exp using fun 𝔭 => hasSum_orbit (Ideals.degOf_pos 𝔭) (x := p ^ (-s)) (by
    rw [Complex.norm_natCast_cpow_of_pos prime.pos]; exact Real.rpow_lt_one_of_one_lt_of_neg (mod_cast prime.one_lt) (by simpa)) (α 𝔭) (b 𝔭)
  have := (PNat.coe_injective.hasSum_iff fun j m => by simp [show j = 0 from by_contra fun n => m ⟨⟨j, by omega⟩, rfl⟩]).2
    (hasSum_sum (s := idealsOver k p) fun 𝔭 _ => sum 𝔭)
  rw [Statement.factorAt, (this.congr_fun fun j => ?_).tsum_eq, Complex.exp_sum, factorsOver, ← finprod_mem_coe_finset]
  · refine finprod_mem_congr (by ext; simp [Ideals.mem_idealsOver, Ideals.natCast_mem prime]) fun 𝔭 m => ?_
    rw [exp, eulerFactor, Ideals.normOf_eq, (Ideals.natCast_mem prime).1 m.2, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  · simp only [e j j.2, Finset.sum_filter, Finset.sum_div, Finset.sum_mul, Function.comp, neg_mul_comm, Complex.cpow_nat_mul]

namespace Lift
variable (𝒢 : Lift G)

def HasFormula (φ : G → ℂ) (z : ℝ → ℕ) : Prop :=
  ∃ a, Zeros.Zeta.Obeys a ‖φ 1‖ (mult ⊤ φ 1) z ∧ ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j : ℕ, 0 < j → a (j * Real.log p) = φ (𝒢.frob p ^ j)

class Analytic : Prop where
  out {ι : Type} [Fintype ι] (φ : ι → G → ℂ) : (∀ i, IsChar ⊤ (φ i) ∧ Continuous (φ i)) → ∃ z : ι → ℝ → ℕ, (∀ i, 𝒢.HasFormula (φ i) (z i)) ∧
    ∀ (f : ι → ℝ → ℂ) (B : ℝ → ℝ), (∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) → Continuous B → HasCompactSupport B →
      (∀ ξ g, ∑ i, (f i ξ * φ i g).re ∈ Icc 0 (B ξ)) → ∑ i, (f i 0 * φ i 1).re = 0 →
        ∑ i, ∑' t, z i t * (transform (f i) t).re ≤ (∫ ξ, B ξ) + ∫ ξ, Real.exp ξ * B ξ

theorem exists_formula [𝒢.Analytic] (h : IsChar ⊤ φ ∧ Continuous φ) : ∃ z, 𝒢.HasFormula φ z :=
  let ⟨_, h, _⟩ := Analytic.out (𝒢 := 𝒢) (fun _ : Unit => φ) fun _ => h; ⟨_, h ()⟩

structure Has (φ : G → ℂ) (α : HeightOneSpectrum (𝓞 k) → Multiset ℂ) (d r : ℕ) : Prop where
  isChar : IsChar (𝒢.pre k.fixingSubgroup) φ
  continuous : Continuous φ
  dim : φ 1 = d
  fixed : mult (𝒢.pre k.fixingSubgroup) φ (unit (𝒢.pre k.fixingSubgroup)) = r
  bound (𝔭) : (α 𝔭).card ≤ d ∧ ∀ z ∈ α 𝔭, ‖z‖ ≤ 1
  eq : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j : ℕ, induce (𝒢.pre k.fixingSubgroup) ⊤ φ (𝒢.frob p ^ j) =
    ∑ 𝔭 ∈ idealsOver k p with degOf 𝔭 ∣ j, degOf 𝔭 * ((α 𝔭).map (· ^ (j / degOf 𝔭))).sum

variable {𝒢}

theorem Gives.one {H f} (h : 𝒢.Gives H f w φ) : φ 1 = f 1 := by
  obtain ⟨p, prime, e⟩ := ((Nat.frequently_atTop_iff_infinite.2 Nat.infinite_setOfPred_prime).and_eventually (at_frob h.eq)).exists
  simpa using (e prime 0).symm

theorem Has.induce_one (h : 𝒢.Has φ α d r) : induce (𝒢.pre k.fixingSubgroup) ⊤ φ 1 = (finrank ℚ k * d : ℕ) := by
  simp [induce_apply, card_reps (relIndex_ne_zero _ _), h.dim, 𝒢.index_pre, IntermediateField.finrank_eq_fixingSubgroup_index, -ContinuousMonoidHom.coe_toMonoidHom]

theorem Has.induced [IsTopologicalGroup G] (h : 𝒢.Has φ α d r) :
    IsChar ⊤ (induce (𝒢.pre k.fixingSubgroup) ⊤ φ) ∧ Continuous (induce (𝒢.pre k.fixingSubgroup) ⊤ φ) :=
  ⟨h.1.induce le_top, (continuous_finsetSum _ fun g _ => h.2.comp (by fun_prop)).congr fun _ => induce_apply.symm⟩

variable [Calculus]

theorem Has.add (h : 𝒢.Has φ α d r) (k : 𝒢.Has φ' α' d' r') : 𝒢.Has (φ + φ') (fun 𝔭 => α 𝔭 + α' 𝔭) (d + d') (r + r') := by
  refine ⟨h.1.add k.1, h.2.add k.2, by simp [h.dim, k.dim], by rw [h.1.mult_add k.1, h.fixed, k.fixed], fun 𝔭 => ?_, ?_⟩
  · have := h.bound 𝔭; have := k.bound 𝔭; simp; grind
  filter_upwards [h.eq, k.eq] with p h k prime j
  simp only [Multiset.map_add, Multiset.sum_add, mul_add, Finset.sum_add_distrib, ← h prime, ← k prime, induce_apply, Pi.add_apply]

theorem Gives.has [IsTopologicalGroup G] {ρ : k.fixingSubgroup →* Matrix n n ℂ} (h : 𝒢.Gives k.fixingSubgroup (char ρ) w φ) (good : ∀ᶠ p : ℕ in atTop, p.Prime → IsGood ℓ (char ρ) p)
    (pure : ∀ᶠ 𝔭 in cofinite, ∀ z ∈ (ρ (frobAt 𝔭)).charpoly.roots, ‖z‖ = (normOf 𝔭 : ℝ) ^ ((w : ℝ) / 2)) :
    𝒢.Has φ (fun 𝔭 => angles (ρ (frobAt 𝔭))) (Fintype.card n) (mult (𝒢.pre k.fixingSubgroup) φ (unit (𝒢.pre k.fixingSubgroup))) := by
  refine ⟨h.1, h.2, h.one.trans (char_one ρ), rfl, fun _ => angles_bound _, ?_⟩
  filter_upwards [at_frob (h.induce (isChar_char ρ)).eq, good, eventually_over.1 pure, Motives.eventually_inertia_le k] with p e good pure le prime j
  have ne : (radius p w : ℂ) ^ j ≠ 0 := pow_ne_zero _ (mod_cast (radius_positive prime w).ne')
  rw [← mul_right_inj' ne, ← e prime, Ideals.induce_pow prime (𝒢.isFrobenius prime) (le prime) (isChar_char ρ).mem_classes (good prime).le, Finset.mul_sum]
  refine Finset.sum_congr rfl fun 𝔭 m => ?_
  simp only [Finset.mem_filter, Ideals.mem_idealsOver] at m
  rw [mul_left_comm, char_pow, angles, Multiset.map_map, ← Multiset.sum_map_mul_left (a := _ ^ j)]
  refine congrArg (_ * Multiset.sum ·) (Multiset.map_congr rfl fun z i => ?_)
  rw [Function.comp, pure prime 𝔭 ((Ideals.natCast_mem prime).2 m.1) z i, Ideals.normOf_eq, m.1, Nat.cast_pow, ← Real.rpow_pow_comm p.cast_nonneg, div_pow,
    Complex.ofReal_pow, ← pow_mul, Nat.mul_div_cancel' m.2]
  exact (mul_div_cancel₀ _ ne).symm

variable [IsTopologicalGroup G]

theorem Has.continues (h : 𝒢.Has φ α d r) {z} : 𝒢.HasFormula (induce (𝒢.pre k.fixingSubgroup) ⊤ φ) z →
    Continues (factorsOver univ α) (finrank ℚ k * d) r z := fun ⟨a, o, e⟩ => by
  rw [h.induce_one, Products.mult_induce h.1 le_top (by simpa using isIrr_unit (H := (⊤ : Subgroup G))), show φ * dual 1 = φ from mul_one φ, h.fixed, Complex.norm_natCast] at o
  exact ⟨a, o, (e.and h.eq).mono fun p e prime s l => factorAt_eq prime (fun 𝔭 => (h.bound 𝔭).2) l fun j pos => (e.1 prime j pos).trans (e.2 prime j)⟩

theorem Has.exists_isLFunction (h : 𝒢.Has φ α d r) {z} (f : 𝒢.HasFormula (induce (𝒢.pre k.fixingSubgroup) ⊤ φ) z) {good} (m : good ∈ cofinite) :
    ∃ F, IsLFunction good α d r F ∧ zerosAt F = z :=
  ((h.continues f).change (eventually_of_mem m fun _ m => ⟨by simpa, rfl⟩)).exists_isLFunction fun 𝔭 _ => h.bound 𝔭

variable (𝒢) [Weights] [𝒢.IsDense] [𝒢.Carries ι]

theorem exists_has (U : Motive S ι) : ∃ w φ, 𝒢.Gives k.fixingSubgroup U.char w φ ∧ U.HasWeight w ∧
    𝒢.Has φ (fun 𝔭 => angles (U.ρ (frobAt 𝔭))) U.d (if U.IsPower then 1 else 0) := by
  obtain ⟨w, φ, h, irr, pure, -⟩ := 𝒢.exists_gives U.isMotive
  replace pure := PureSystem.hasWeight_iff.2 pure
  have := h.has U.isMotive.eventually_good (S.eventually_goodAt.mono fun 𝔭 g => pure 𝔭 _ g (Ideals.isFrobAt_frobAt 𝔭))
  have o := k.fixingSubgroup_isOpen
  exact ⟨w, φ, h, pure, by simpa only [Fintype.card_fin, irr.mult_eq, (Gives.unit 𝒢 o).eq_iff h (.unit o) U.isMotive, U.isPower_iff, mul_comm] using this⟩

omit [Weights] in
theorem poles_eq : poles S ι = (pieces k.fixingSubgroup (S.char ι)).countP fun u => ∃ j, u = unit k.fixingSubgroup * ⇑(cycloPow ι j) := by
  convert occurrences_eq (S.isChar ι) (.refl _) (range fun (j : ℤ) (σ : k.fixingSubgroup) => cyclo ι σ ^ j) using 1
  · simp [poles, System.char, System.f]
  refine Multiset.countP_congr rfl fun u m => propext (exists_congr fun j => ⟨by rintro rfl; simp, fun e => funext fun σ => ?_⟩)
  by_cases i : σ ∈ k.fixingSubgroup
  exacts [by simpa [i] using (congrFun e ⟨σ, i⟩).symm, by simp [i, (isIrr_of_mem m).isChar.eq_zero]]

variable (S ι) in
theorem exists_has_system : ∃ φ, 𝒢.Has φ (fun 𝔭 => angles ((S.ρ (frobAt 𝔭)).map ι)) S.r (poles S ι) := by
  have (s) (sub : s ⊆ pieces k.fixingSubgroup (S.char ι)) : ∃ φ, ∃ d : ℕ, s.sum 1 = d ∧ 𝒢.Has φ (fun 𝔭 : HeightOneSpectrum (𝓞 k) =>
      (s.bind (eigen · (frobAt 𝔭).1)).map fun z => z / ‖z‖) d (s.countP fun u => ∃ j, u = unit k.fixingSubgroup * ⇑(cycloPow ι j)) := by
    induction s using Multiset.induction with
    | empty => exact ⟨0, 0, by simp, .zero, continuous_const, by simp, by simp [mult], by simp, by simp [induce_apply]⟩
    | cons u s ih =>
      obtain ⟨m, rest⟩ := Multiset.cons_subset.1 sub
      obtain ⟨U, rfl⟩ := Links.mem_pieces.1 m
      obtain ⟨φ, d, e, h⟩ := ih rest
      obtain ⟨-, ψ, -, -, g⟩ := 𝒢.exists_has U
      exact ⟨ψ + φ, U.d + d, by simp [e, char_one], by simpa [Multiset.countP_cons, eigen_char, U.isPower_iff, angles, add_comm (ite ..)] using g.add h⟩
  obtain ⟨φ, d, e, h⟩ := this _ (Multiset.Subset.refl _)
  obtain rfl : S.r = d := by rw [(S.isChar ι).sum_pieces, ← (S.isChar ι).cast_dim] at e; simpa using e
  exact ⟨φ, by simpa only [← (S.isChar ι).eigen_eq_bind (frobAt _).2, S.eigen_char, poles_eq, angles, charpoly_map] using h⟩

end Lift

variable [IsTopologicalGroup G] [Calculus] [Weights] (𝒢 : Lift G) [𝒢.IsDense] [𝒢.Analytic] [∀ ℓ [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ), 𝒢.Carries ι]
include 𝒢

theorem riemannForMotives : RiemannForMotives := fun k _ ℓ _ S ι U => by
  obtain ⟨-, φ, -, -, h⟩ := 𝒢.exists_has U
  obtain ⟨z, f⟩ := 𝒢.exists_formula h.induced
  exact (h.exists_isLFunction f S.eventually_goodAt).imp fun _ => And.left

theorem riemannForSystems : RiemannForSystems := fun k _ ℓ _ S ι => by
  obtain ⟨φ, h⟩ := 𝒢.exists_has_system ι S
  obtain ⟨z, f⟩ := 𝒢.exists_formula h.induced
  exact (h.exists_isLFunction f S.eventually_goodAt).imp fun _ => And.left

theorem lFunctions : LFunctions where
  system S ι := let ⟨_, h⟩ := 𝒢.exists_has_system ι S; (𝒢.exists_formula h.induced).imp fun _ => h.continues
  pole {k _ ℓ _ S ι} n := by
    obtain ⟨_, m, j, rfl⟩ := Multiset.countP_pos.1 (Lift.poles_eq (S := S) ▸ Nat.pos_of_ne_zero n)
    refine ⟨j, fun σ => ?_⟩
    rw [charpoly_map, ← S.eigen_char, (S.isChar ι).eigen_eq_bind σ.2]
    exact Multiset.mem_bind.2 ⟨_, m, by rw [eigen_eq (s := {cycloPow ι j σ}) fun i => by simp [pow_mem σ.2, -cycloPow_apply]]; simp⟩

end GaussianFoundations.SlidingFunctions.Consequences
