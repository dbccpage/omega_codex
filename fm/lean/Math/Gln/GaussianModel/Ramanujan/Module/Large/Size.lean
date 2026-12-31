import Gln.GaussianModel.Ramanujan.Module.Large.CoordinatePowerRank
import Gln.GaussianModel.Ramanujan.Stability.FiniteSize
import Mathlib.RingTheory.Binomial

noncomputable section
namespace RamanujanBound.Axes
open CategoryTheory Limits Large Finset
open scoped ENNReal

open Classical in
def finiteSupportSum (f : ℤ → ℝ≥0∞) : ℝ≥0∞ := if ∃ N : ℕ, ∀ j : ℤ, N < |j| → f j = 0 then ∑' j, f j else ∞

section
variable {f g : ℤ → ℝ≥0∞}

theorem tsum_le_finiteSupportSum : ∑' j, f j ≤ finiteSupportSum f := by unfold finiteSupportSum; split_ifs <;> simp

theorem finiteSupportSum_mono (h : ∀ j, f j ≤ g j) : finiteSupportSum f ≤ finiteSupportSum g := by
  unfold finiteSupportSum; split_ifs with a b b
  exacts [ENNReal.tsum_le_tsum h, le_top, (a (b.imp fun _ z j l => nonpos_iff_eq_zero.1 (z j l ▸ h j))).elim, le_top]

@[simp] theorem finiteSupportSum_zero : finiteSupportSum (fun _ => 0) = 0 := by simp [finiteSupportSum]

theorem esum_add_le : finiteSupportSum (fun j => f j + g j) ≤ finiteSupportSum f + finiteSupportSum g := by
  conv_rhs => unfold finiteSupportSum
  split_ifs with a b <;> try simp
  obtain ⟨⟨m, a⟩, n, b⟩ := And.intro a b
  exact (ite_eq_left ⟨m + n, fun j l => add_eq_zero.2 ⟨a j (by omega), b j (by omega)⟩⟩).trans_le ENNReal.tsum_add.le

theorem finiteSupportSum_shift (f : ℤ → ℝ≥0∞) (n : ℤ) : finiteSupportSum (fun j => f (j + n)) = finiteSupportSum f := by
  classical
  exact if_congr ⟨fun ⟨N, h⟩ => ⟨N + n.natAbs, fun j l => by simpa using h (j - n) (by grind)⟩, fun ⟨N, h⟩ => ⟨N + n.natAbs, fun j l => h _ (by grind)⟩⟩
    ((Equiv.addRight n).tsum_eq f) rfl
end

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {G' B' σ' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike σ' B'] [AddSubgroupClass σ' B'] {𝒜' : G' → σ'} [GradedRing 𝒜']
  {r : ℕ} {𝔸 : Axes 𝒜 r}

namespace Large
variable {R : Type} [Ring R] [BigLength R] {E K : 𝔸.Large R}

def first (E : 𝔸.Large R) (d : ℕ) (j : ℤ) : ℝ≥0∞ := ∑ n ∈ range d, E.hl (n • 𝔸.h) j

def VanishesAfterDifferences : ℕ → 𝔸.Large R → Prop
  | 0, E => IsZero E
  | d + 1, E => ∃ K, IsExt E ((𝔸.twist R 𝔸.h).obj E) K ∧ VanishesAfterDifferences d K

theorem vanishesAfterDifferences_succ (E : 𝔸.Large R) : VanishesAfterDifferences (r + 1) E := by
  obtain ⟨K, rfl, t, z⟩ := 𝔸.exists_koszul E 1
  rw [one_smul] at t
  generalize r + 1 = d at z
  induction d generalizing K with
  | zero => exact z
  | succ d ih => exact ⟨_, t 0, ih (fun i => K (i + 1)) (fun _ => t _) z⟩

theorem exists_cohomologyLength_zsmul_le (𝔸 : Axes 𝒜 r) (d : ℕ) (n : ℤ) : ∃ s : Multiset ℤ, ∀ (R : Type) [Ring R] [BigLength R] (E : 𝔸.Large R), VanishesAfterDifferences d E → ∀ j,
    E.hl (n • 𝔸.h) j ≤ (s.map fun k => E.first d (j + k)).sum := by
  induction d generalizing n with
  | zero => exact ⟨0, fun R _ _ E z j => (isZero_iff.1 z ..).le⟩
  | succ d ih =>
    have k (n : ℤ) : ∃ s : Multiset ℤ, ∀ (R : Type) [Ring R] [BigLength R] (E K : 𝔸.Large R), IsExt E ((𝔸.twist R 𝔸.h).obj E) K → VanishesAfterDifferences d K → ∀ j,
        K.hl (n • 𝔸.h) j ≤ (s.map fun k => E.first (d + 1) (j + k)).sum := by
      obtain ⟨s, h⟩ := ih n
      refine ⟨s + s.map (· + 1), fun R _ _ E K t z j => (h R K z j).trans ?_⟩
      rw [Multiset.map_add, Multiset.sum_add, Multiset.map_map, ← Multiset.sum_map_add]
      refine Multiset.sum_map_le_sum_map _ _ fun k _ => (sum_le_sum fun _ _ => cohomologyLength_le_add t.rot ..).trans (sum_add_distrib.trans_le (add_le_add ?_ ?_))
      · simp [first, sum_range_succ', add_smul]
      · simp [first, sum_range_succ, add_assoc]
    induction n using Int.induction_on with
    | zero => exact ⟨{0}, by simp [first, sum_range_succ']⟩
    | succ n h =>
      obtain ⟨⟨s, h⟩, u, k⟩ := And.intro h (k n)
      exact ⟨s + u, fun R _ _ E z j => have ⟨K, t, w⟩ := z; by
        simpa [add_smul] using (cohomologyLength_le_add t _ j).trans (add_le_add (h R E z j) (k R E K t w j))⟩
    | pred n h =>
      obtain ⟨⟨s, h⟩, u, k⟩ := And.intro h (k (-n - 1))
      refine ⟨u.map (-1 + ·) + s, fun R _ _ E z j => have ⟨K, t, w⟩ := z; (cohomologyLength_le_add t.inv _ j).trans ?_⟩
      rw [Multiset.map_add, Multiset.sum_add]
      exact add_le_add (by simpa [add_assoc] using k R E K t w (j + -1)) (by simpa [sub_smul] using h R E z j)

end Large

variable (𝔸) in
def Controlled (f : ∀ (R : Type) [Ring R] [BigLength R], 𝔸.Large R → ℤ → ℝ≥0∞) : Prop :=
  ∃ s : Multiset ℤ, ∀ (R : Type) [Ring R] [BigLength R] (E j), f R E j ≤ (s.map fun k => E.first (r + 1) (j + k)).sum

namespace Controlled
variable {f g : ∀ (R : Type) [Ring R] [BigLength R], 𝔸.Large R → ℤ → ℝ≥0∞}

theorem mono (h : 𝔸.Controlled g) (l : ∀ (R : Type) [Ring R] [BigLength R] (E j), f R E j ≤ g R E j) : 𝔸.Controlled f :=
  h.imp fun _ h R _ _ E j => (l R E j).trans (h R E j)

theorem shift (h : 𝔸.Controlled f) (n : ℤ) : 𝔸.Controlled fun R _ _ E j => f R E (j + n) :=
  have ⟨s, h⟩ := h; ⟨s.map (n + ·), fun R _ _ E j => by simpa [add_assoc] using h R E (j + n)⟩

theorem sum {ι : Type} (s : Finset ι) {f : ι → ∀ (R : Type) [Ring R] [BigLength R], 𝔸.Large R → ℤ → ℝ≥0∞} (h : ∀ i, 𝔸.Controlled (f i)) :
    𝔸.Controlled fun R _ _ E j => ∑ i ∈ s, f i R E j := by
  choose t h using h
  exact ⟨s.1.bind t, fun R _ _ E j => (sum_le_sum fun i _ => h i R E j).trans (by simp [Multiset.map_bind])⟩

theorem mul (h : 𝔸.Controlled f) (C : ℕ) : 𝔸.Controlled fun R _ _ E j => C * f R E j := (sum (range C) fun _ => h).mono (by simp)

end Controlled

variable (𝔸)

theorem controlled (a : G) : 𝔸.Controlled fun _ _ _ E => E.hl a := by
  have base (n : ℤ) : 𝔸.Controlled fun _ _ _ E => E.hl (n • 𝔸.h) := (exists_cohomologyLength_zsmul_le 𝔸 (r + 1) n).imp fun _ h R _ _ E => h R E E.vanishesAfterDifferences_succ
  choose N hN using 𝔸.strong (-a)
  obtain ⟨n, l⟩ := Finite.exists_le N
  have k i (m : ℤ) : 𝔸.Controlled fun _ _ _ E => hrank (E.times (𝔸.cen i ^ n) (n • 𝔸.h)) (a + m • 𝔸.h) := by
    obtain ⟨d, c, u, e⟩ := Submodule.mem_span_set'.1 (Ideal.pow_mem_of_pow_mem _ (hN i) (l i))
    choose p h using fun k => Set.mem_iUnion.1 (u k).2
    refine (Controlled.sum univ fun k => base (p k + m)).mono fun R _ _ E j => ?_
    obtain ⟨M, v, w⟩ := E.exists_module j
    rw [w, SubmonoidClass.coe_pow, ← e, map_sum]
    refine (imageLength_sum_le ..).trans (sum_le_sum fun k _ => ?_)
    grw [smul_eq_mul, M.act_mul _ _ (h k) (b := (p k + m) • 𝔸.h) (by module), imageLength_comp_le_left, imageLength_le_tgt, v]
  obtain ⟨C, s, h⟩ := 𝔸.exists_cohomologyLength_le_hrank n
  exact ((Controlled.sum s fun p => (k p.1 p.2.2).shift p.2.1).mul C).mono fun R _ _ E => h R E a

theorem exists_cohomologyLength_le_sum (a : G) : ∃ C : ℕ, ∀ (R : Type) [Ring R] [BigLength R] (E : 𝔸.Large R) (j : ℤ),
    E.hl a j ≤ C * ∑ n ∈ .range (r + 1), ∑ k ∈ .Icc (-C : ℤ) C, E.hl (n • 𝔸.h) (j + k) := by
  obtain ⟨s, h⟩ := 𝔸.controlled a
  refine ⟨s.card + (s.map Int.natAbs).sum, fun R _ _ E j => (h R E j).trans ?_⟩
  rw [sum_comm, ← nsmul_eq_mul]
  refine (Multiset.sum_le_card_nsmul _ _ (Multiset.forall_mem_map_iff.2 fun k m => ?_)).trans (nsmul_le_nsmul_left zero_le (by simp))
  have := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Int.natAbs m)
  exact single_le_sum_of_canonicallyOrdered (f := fun k => E.first (r + 1) (j + k)) (mem_Icc.2 (by omega))

variable (R : Type) [Ring R] [BigLength R]

namespace Large
variable {𝔸 R} {E : 𝔸.Large R}

open Classical in
theorem ite_eq_esum_first (E : 𝔸.Large R) : (if ∃ N : ℕ, ∀ j : ℤ, N < |j| → ∀ n ≤ r, E.hl (n • 𝔸.h) j = 0 then
    ∑ n ∈ range (r + 1), ∑' j, E.hl (n • 𝔸.h) j else ∞) = finiteSupportSum (E.first (r + 1)) :=
  if_congr (by simp [first]) (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).symm rfl

open Classical in
instance : Sized (𝔸.Large R) where
  esize E := if ∃ N : ℕ, ∀ j : ℤ, N < |j| → ∀ n ≤ r, E.hl (n • 𝔸.h) j = 0 then ∑ n ∈ .range (r + 1), ∑' j, E.hl (n • 𝔸.h) j else ∞
  esize_le_add t := by
    simp only [ite_eq_esum_first]; exact (finiteSupportSum_mono fun j => (sum_le_sum fun _ _ => cohomologyLength_le_add t _ j).trans sum_add_distrib.le).trans esum_add_le
  esize_shift E n := by rw [ite_eq_esum_first, ite_eq_esum_first, ← finiteSupportSum_shift (E.first _) n]; unfold first; simp
  esize_eq_zero {E} := by
    refine ⟨fun z => isZero_iff.2 fun a j => ?_, fun z => by simp [isZero_iff.1 z]⟩
    obtain ⟨s, h⟩ := 𝔸.controlled a
    simpa [ENNReal.tsum_eq_zero.1 (nonpos_iff_eq_zero.1 (tsum_le_finiteSupportSum.trans (E.ite_eq_esum_first ▸ z.le)))] using h R E j

def chi (E : 𝔸.Large R) (a : G) : ℝ := ∑ᶠ j : ℤ, (-1) ^ j * (E.hl a j).toReal

theorem esize_eq_esum_first (E : 𝔸.Large R) : esize E = finiteSupportSum (E.first (r + 1)) := E.ite_eq_esum_first

theorem esize_eq (N : ℕ) (h : ∀ j : ℤ, N < |j| → ∀ n ≤ r, E.hl (n • 𝔸.h) j = 0) :
    esize E = ∑ n ∈ .range (r + 1), ∑' j, E.hl (n • 𝔸.h) j := ite_eq_left ⟨N, h⟩

end Large

variable {𝔸} in
theorem Controlled.esum_le_mul_esize {f} (h : 𝔸.Controlled f) : ∃ C : ℕ, ∀ (R : Type) [Ring R] [BigLength R] (E : 𝔸.Large R), finiteSupportSum (f R E) ≤ C * esize E := by
  obtain ⟨s, h⟩ := h
  refine ⟨s.card, fun R _ _ E => (finiteSupportSum_mono (h R E)).trans ?_⟩
  clear h
  induction s using Multiset.induction with
  | empty => simp
  | cons k s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    grw [esum_add_le, ih, finiteSupportSum_shift, ← esize_eq_esum_first]; simp [add_mul, add_comm]

theorem exists_tsum_cohomologyLength_le (a : G) : ∃ C : ℕ, ∀ (R : Type) [Ring R] [BigLength R] (E : 𝔸.Large R), ∑' j, E.hl a j ≤ C * esize E :=
  (𝔸.controlled a).esum_le_mul_esize.imp fun _ h R _ _ E => tsum_le_finiteSupportSum.trans (h R E)

theorem exists_esize_twist_le (g : G) : ∃ C : ℕ, ∀ (R : Type) [Ring R] [BigLength R] (E : 𝔸.Large R), esize ((𝔸.twist R g).obj E) ≤ C * esize E :=
  (Controlled.sum (range (r + 1)) fun n => 𝔸.controlled (n • 𝔸.h + g)).esum_le_mul_esize.imp fun _ h R _ _ E =>
    (esize_eq_esum_first _).trans_le ((finiteSupportSum_mono (by simp [first])).trans (h R E))

theorem exists_esize_le_of_factor (N : ℕ) {ι : Fin (r + 1) → Type} [∀ i, Fintype (ι i)] (g : ∀ i, ι i → G) :
    ∃ C : ℕ, ∀ (R : Type) [Ring R] [BigLength R] (E F : 𝔸.Large R),
      (∀ i, ∃ (u : ∀ k, E ⟶ (𝔸.twist R (g i k)).obj F) (v : ∀ k, _ ⟶ _), ∑ k, u k ≫ v k = (𝔸.toTwist R (𝔸.cen i ^ N) (N • 𝔸.h)).app E) →
      esize E ≤ C * esize F := by
  obtain ⟨C, s, h⟩ := 𝔸.exists_cohomologyLength_le_hrank N
  refine (Controlled.sum (range (r + 1)) fun n => (Controlled.sum s fun p => .sum univ fun k =>
    (𝔸.controlled (n • 𝔸.h + p.2.2 • 𝔸.h + g p.1 k)).shift p.2.1).mul C).esum_le_mul_esize.imp fun _ l R _ _ E F e =>
      (esize_eq_esum_first _).trans_le ((finiteSupportSum_mono fun j => sum_le_sum fun n _ => (h ..).trans (mul_le_mul_right (sum_le_sum fun p _ => ?_) _)).trans (l R F))
  obtain ⟨u, v, e⟩ := e p.1
  rw [times, ← e]
  exact (hrank_sum_le ..).trans (sum_le_sum fun k _ => (RankFn.le_mid ..).trans (cohomologyLength_twist₂ ..).le)

theorem exists_esize_Q_le_of_factor (N : ℕ) {ι : Fin (r + 1) → Type} [∀ i, Fintype (ι i)] (g : ∀ i, ι i → G) :
    ∃ C : ℕ, ∀ (R : Type) [Ring R] [BigLength R] (K L : GradedComplex 𝒜 R),
      (∀ i, ∃ (u : ∀ k, K ⟶ (twistComplex 𝒜 R (g i k)).obj L) (v : ∀ k, _ ⟶ (twistComplex 𝒜 R (N • 𝔸.h)).obj K),
        ∀ n a, ∑ k, ((u k).f n).app a ≫ ((v k).f n).app a = (K.X n).act a (a + N • 𝔸.h) (𝔸.x i ^ N)) →
      esize ((𝔸.Q R).obj K) ≤ C * esize ((𝔸.Q R).obj L) := (𝔸.exists_esize_le_of_factor N g).imp fun _ h R _ _ K L e => h R _ _ fun i => by
  obtain ⟨u, v, e⟩ := e i
  refine ⟨_, _, (Strict.sum univ fun k => (Strict.of (.refl _) ((Model.twist (g i k)).on (.refl _)) (u k)).comp
    (.of _ ((Model.twist _).on (.refl _)) (v k))).ext (.toTwist _) fun n a => ?_⟩
  exact ((HomologicalComplex.eval _ _ n ⋙ GrMod.eval 𝒜 (ModuleCat.{0} R) a).map_sum (fun k => u k ≫ v k) univ).trans (e n a)

instance (g) : KeepsFin (𝔸.twist R g) := ⟨fun h => ((𝔸.exists_esize_twist_le g).choose_spec R _).trans_lt (ENNReal.mul_lt_top (by simp) h)⟩

namespace Large
variable {𝔸 R} {E F K : 𝔸.Large R}

theorem esum_cohomologyLength_lt_top (h : isFin _ E) (a) : finiteSupportSum (E.hl a) < ∞ := ((𝔸.controlled a).esum_le_mul_esize.choose_spec R E).trans_lt (ENNReal.mul_lt_top (by simp) h)

theorem cohomologyLength_ne_top₂ (h : isFin _ E) (a j) : E.hl a j ≠ ∞ := (((ENNReal.le_tsum j).trans tsum_le_finiteSupportSum).trans_lt (esum_cohomologyLength_lt_top h a)).ne

theorem exists_degrees (h : isFin _ E) (a) : ∃ N : ℕ, ∀ j : ℤ, N < |j| → E.hl a j = 0 := by_contra fun n => (esum_cohomologyLength_lt_top h a).ne (ite_eq_right n)

theorem chi_add (t : IsExt E F K) (e : isFin _ E) (k : isFin _ K) (a) : F.chi a = E.chi a + K.chi a := by
  let c {E F : 𝔸.Large R} (f : E ⟶ F) : ℝ := ∑ᶠ j : ℤ, (-1) ^ j * (hrank f a j).toReal
  have add {E F K : 𝔸.Large R} {f : E ⟶ F} {g : F ⟶ K} (t : IsTri f g) (h : isFin _ F) : c (𝟙 F) = c f + c g := by
    obtain ⟨N, z⟩ := exists_degrees h a
    have n := cohomologyLength_ne_top₂ h a
    simp only [cohomologyLength_eq_hrank_add t, add_eq_zero, ENNReal.add_ne_top] at z n
    refine .trans (finsum_congr fun j => ?_) (finsum_add_distrib ((Set.finite_Icc (-N : ℤ) N).subset ?_) ((Set.finite_Icc (-N : ℤ) N).subset ?_))
    · rw [← hl, cohomologyLength_eq_hrank_add t, ENNReal.toReal_add (n j).1 (n j).2, mul_add]
    all_goals exact fun j h => abs_le.1 (not_lt.1 fun l => h (by simp [z j l]))
  have sh {E F : 𝔸.Large R} (f : E ⟶ F) : c (f⟦(1 : ℤ)⟧') = -c f :=
    (finsum_eq_of_bijective _ (Equiv.addRight 1).bijective (by simp [zpow_add_one₀])).trans (finsum_neg_distrib _)
  obtain ⟨f, g, w, d⟩ := id t
  have d' := Pretriangulated.rot_of_distTriang _ d
  have p := add ⟨w, d⟩ (t.fin₂ e k)
  have q := add (f := g) (g := w) (isTri_of_mem d') k
  have s := add (f := w) (g := -f⟦(1 : ℤ)⟧') (isTri_of_mem (Pretriangulated.rot_of_distTriang _ d')) (isFin_shift.2 e)
  rw [← CategoryTheory.Functor.map_id, sh, show c (-f⟦(1 : ℤ)⟧') = c (f⟦(1 : ℤ)⟧') by simp only [c, hrank_neg], sh] at s
  change c (𝟙 F) = c (𝟙 E) + c (𝟙 K)
  linarith

end Large

abbrev Mod := FinPart (𝔸.Large R)

theorem chi_additive (a : G) : TriAdditive fun E : 𝔸.Mod R => E.obj.chi a := fun E _ K t => chi_add (FinPart.isExt_iff.1 t) E.2 K.2 a

open Polynomial in
theorem exists_chi_poly (E : 𝔸.Mod R) (a : G) : ∃ p : Polynomial ℝ, p.natDegree ≤ r ∧ ∀ n : ℤ, E.obj.chi (a + n • 𝔸.h) = p.eval (n : ℝ) := by
  have key d (E : 𝔸.Large R) (f : isFin _ E) (h : VanishesAfterDifferences d E) : ∃ c : ℕ → ℝ, ∀ n : ℤ, E.chi (a + n • 𝔸.h) = ∑ i ∈ range d, c i * Ring.choose (n : ℝ) i := by
    induction d generalizing E with
    | zero => simp [chi, isZero_iff.1 h]
    | succ d ih =>
      obtain ⟨K, t, h⟩ := h
      have k := t.fin₃ f (KeepsFin.fin f)
      obtain ⟨c, h⟩ := ih K k h
      have e (n : ℤ) : E.chi (a + (n + 1) • 𝔸.h) - ∑ i ∈ range d, c i * Ring.choose (n + 1 : ℝ) (i + 1) =
          E.chi (a + n • 𝔸.h) - ∑ i ∈ range d, c i * Ring.choose (n : ℝ) (i + 1) := by
        rw [show E.chi (a + (n + 1) • 𝔸.h) = chi ((𝔸.twist R 𝔸.h).obj E) (a + n • 𝔸.h) by simp [chi, add_smul, add_assoc], chi_add t f k, h]
        simp only [Ring.choose_succ_succ, mul_add, sum_add_distrib]; ring
      refine ⟨(Nat.casesOn · (E.chi a) c), fun n => ?_⟩
      simpa [sum_range_succ', sub_eq_iff_eq_add'] using Function.Periodic.int_mul_eq (c := 1)
        (f := fun n : ℤ => E.chi (a + n • 𝔸.h) - ∑ i ∈ range d, c i * Ring.choose (n : ℝ) (i + 1)) (by simpa using e) n
  obtain ⟨c, h⟩ := key _ _ E.2 E.obj.vanishesAfterDifferences_succ
  refine ⟨∑ i ∈ range (r + 1), C (c i / i.factorial) * descPochhammer ℝ i, natDegree_sum_le_of_forall_le _ _ fun i m =>
    (natDegree_C_mul_le ..).trans (by simpa using m), fun n => ?_⟩
  simp [h, eval_finsetSum, Ring.choose_eq_smul, ← aeval_eq_smeval, ← eval_map_algebraMap, div_eq_mul_inv, mul_assoc]

variable {𝔸} {𝔸' : Axes 𝒜' r} (φ : Hom 𝔸' 𝔸)

@[simp] theorem Hom.esize_push (E : 𝔸.Large R) : esize ((φ.push R).obj E) = esize E := by
  simp only [esize_eq_esum_first]; unfold first; simp [φ.deg_h]

instance : KeepsFin (φ.push R) := ⟨fun h => by simpa [isFin] using h⟩

end RamanujanBound.Axes
