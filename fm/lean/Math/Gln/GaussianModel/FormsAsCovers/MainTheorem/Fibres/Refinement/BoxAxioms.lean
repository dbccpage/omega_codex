import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.TwoFibres

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open FormsAsCovers.Period Filter Topology NumberField MeasureTheory
open FormsAsCovers.Tests (Cox Sheaves RegularFrom)
open Grand (HasField Fld frank)
open Grand.Limit (Divisors)
open GaussianFoundations.Ideles (Place pnorm)

section
variable {F P ι : Type} [Field F] [NumberField F] [Divisors P] {Y : GaussianFoundations.Flow} {B : Boxes F Y ι} {𝒯 : AddSubmonoid (Y → ℝ)} (D : Base B (total P) 𝒯)

structure Obeys (S : Finset (Place F)) (H : Place F → Polynomial ℂ) (T : Sheaves P) (χ : T.Ob → ℝ) (t : Place F → ℝ → T.Ob → ℝ) : Prop where
  test : ∃ a, T.IsTest (fun _ => True) a χ
  bound {𝔭 : Place F} : 𝔭 ∉ S → ∀ s, ∃ a, T.IsTest (T.LiesOn (D.special 𝔭)) a (t 𝔭 s)
  agree {𝔭 𝔮 : Place F} {ψ : Y → ℝ} {s s' : ℝ} {ℛ} : 𝔭 ∉ S → 𝔮 ∉ S → ψ ∈ 𝒯 → Window (1 / 16) s ψ → Window (1 / 16) s' ψ →
    Pairs (D.special 𝔭) (D.special 𝔮) (D.band ψ) T ℛ → (∀ X X', ℛ X X' → χ X = χ X') → ∀ X X', ℛ X X' → t 𝔭 s X = t 𝔮 s' X'
  recurs : ∀ᶠ 𝔭 in cofinite, ∃ I, (H 𝔭).support ⊆ I ∧ ∀ (L : ℂ →L[ℝ] ℝ) s,
    D.Decomposes id (1 / 16) T 𝔭 I (fun j => L ((H 𝔭).coeff j) • t 𝔭 (s + j * Real.log (pnorm 𝔭))) fun j => s + j * Real.log (pnorm 𝔭)

open Finset in
theorem eventually_obeys {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [Graph.IsGauss (Fld n)] [Countable 𝒯] {B : Boxes (Fld n) Y ι}
    {D : Base B (total P) 𝒯} {S φ} {α : Place (Fld n) → Fin (frank n) → ℂ} (tame : Tests.Cusp.IsTame N φ) (satake : ∀ᶠ v in cofinite, RamanujanBound.Statement.HasSatake v φ (α v))
    {l : List ((P → Graph.Pair n) × ℂ)} (h : ∀ x ∈ l, IsFactor N D S x.1) {m} (le : l.length ≤ m) (d : ℕ) [NeZero d] : ∀ᶠ T in theories P d, ∀ ⦃a χ⦄,
      T.IsTest (fun _ => True) a χ → Obeys D S (fun v => poly (powers (α v) m)) T χ fun 𝔭 s => factorTestProduct N φ l (D.special 𝔭) s T χ := by
  have all {β : Type} [Countable β] {q : β → Prop} {p : β → Sheaves P → Prop} (h : ∀ x, q x → ∀ᶠ T in theories P d, p x T) : ∀ᶠ T in theories P d, ∀ x, q x → p x T :=
    eventually_countable_forall.2 fun x => eventually_imp_distrib_left.2 (h x)
  have agree {𝔭 𝔮} (o : 𝔭 ∉ S) (o' : 𝔮 ∉ S) (ψ : 𝒯) := eventually_forall_of_round_congr (l := theories P d) (q := (Window (1 / 16) · ψ.1))
    (fun _ w => eventually_forall_of_round_congr (l := theories P d) (q := (Window (1 / 16) · ψ.1)) (fun _ w' => tests_agree_on_band (d := d) tame o o' ψ.2 w w' h) fun _ _ e => by rw [tests_eq_of_round_eq e])
      fun _ _ e => by rw [tests_eq_of_round_eq e]
  filter_upwards [all fun 𝔭 (o : 𝔭 ∉ S) => isTest_tests_of_isFactor (d := d) tame o h, all fun 𝔭 (o : 𝔭 ∉ S) => all fun 𝔮 (o' : 𝔮 ∉ S) => eventually_countable_forall.2 (agree o o'),
    all fun v (o : v ∉ S ∧ RamanujanBound.Statement.HasSatake v φ (α v)) =>
      (tests_recurrence_of_satake (d := d) tame o.1 o.2 h).of_dvd (H := poly (powers (α v) m)) (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map (powers_mono _ le)))]
    with T bound agree recurs a χ test
  have t (𝔭) : T.IsTest (T.LiesOn (D.special 𝔭)) a χ := test.mono (by simp)
  refine ⟨⟨a, test⟩, fun o s => bound _ o s (t _), fun o o' m w w' p => agree _ o _ o' ⟨_, m⟩ _ w _ w' p (t _) (t _), (S.eventually_cofinite_notMem.and satake).mono fun 𝔭 o => ?_⟩
  replace recurs := recurs 𝔭 o
  generalize poly (powers (α 𝔭) m) = H at recurs ⊢
  have key (L : ℂ →L[ℝ] ℝ) := eventually_nulls (D := D) (T := T) (𝔭 := 𝔭)
      (t := ∑ j ∈ H.support, L (H.coeff j) • fun s => factorTestProduct N φ l (D.special 𝔭) (s + j * Real.log (pnorm 𝔭)) T χ) fun Λ i => by
    have := congrArg L (recurs (χ := fun _ => χ) (fun _ => ⟨_, t 𝔭⟩) i)
    simp only [pairing_apply, map_sum, map_zero, mul_comm (H.coeff _), ← Complex.real_smul, map_smul] at this ⊢
    simpa only [smul_eq_mul, mul_comm (L _)] using this
  obtain ⟨m, re, im, big⟩ := ((key Complex.reCLM).and ((key Complex.imCLM).and (eventually_gt_atTop H.natDegree))).exists
  replace big := Polynomial.supp_subset_range big
  refine ⟨range m, big, fun L s => mem_nulls.1 ?_⟩
  convert add_mem (Submodule.smul_mem _ (L 1) (re s)) (Submodule.smul_mem _ (L .I) (im s)) using 1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_sum, ← sum_add_distrib, smul_smul, ← add_smul]
  refine (sum_subset big (by simp +contextual)).symm.trans (sum_congr rfl fun j _ => congrArg (· • _) ?_)
  nth_rw 1 [show H.coeff j = (H.coeff j).re • 1 + (H.coeff j).im • .I by simp]
  simp [-Complex.real_smul, mul_comm]

end

open RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes
open FormsAsCovers.Language (Rich)
open FormsAsCovers.Tests.Cox (IsomorphismClass)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Module ℝ G] [NeZero r] [Algebra ℚ R] {P F ι : Type} [Field F] [NumberField F] {Y : GaussianFoundations.Flow}
  (K : Cox 𝔸 P) (z z' : G) {O : Over 𝒜} (A : Rich (O.axes 𝔸)) (V : IsomorphismClass (O.axes 𝔸) R) (𝓑 : Boxes F Y ι) (𝒯 : AddSubmonoid (Y → ℝ))

structure System where
  nef : A.nef = K.nef
  supply : IsDenseProfileMonoid 𝒯
  spot : Place F → Spot z z' (O.cox K)
  fibre : ι → Fibre V z z' (O.cox K) A
  eq (J : ι) : (fibre J).toSpot = spot (𝓑.prime J)
  near : (Y → ℝ) → Set (ℕ → Axes.Form O.deg)
  mul {φ ψ : Y → ℝ} {y y' : ℕ → Axes.Form O.deg} : y ∈ near φ → y' ∈ near ψ → y * y' ∈ near (φ + ψ)
  seq (J : ι) {ψ : Y → ℝ} {y : ℕ → Axes.Form O.deg} : y ∈ near ψ → (fibre J).Seq y (∫ σ, ψ σ)
  band : (Y → ℝ) → G
  tail {ψ : Y → ℝ} : ψ ∈ 𝒯 → ∃ y ∈ near ψ, ∀ J, (fibre J).Holds (band ψ) ∧ (fibre J).Tail y (band ψ)
  leads {J : ι} {φ ψ : Y → ℝ} {y y' : ℕ → Axes.Form O.deg} : φ ∈ 𝒯 → ψ ∈ 𝒯 → 𝓑.Divides J φ ψ → y ∈ near φ → y' ∈ near ψ →
    ∃ e ∈ near 0, (fibre J).Leads (y * y) (y * (y' * e)) ((∫ σ, ψ σ) - ∫ σ, φ σ)

namespace System
variable {K z z' A V 𝓑 𝒯} (X : System K z z' A V 𝓑 𝒯) (reg : RegularFrom 𝔸 0) {φ ψ : Y → ℝ}

local notation "𝕋" => K.sheaves reg R

def Has (J : ι) (ψ : Y → ℝ) (δ : IsomorphismClass 𝔸 R → ℝ) (v : ℝ) : Prop := ∃ y ∈ X.near ψ, ∃ s, (X.fibre J).Rep reg y s ∧ HasMean (T := 𝕋) deep depth s δ v

variable {X reg} in
theorem Has.add {J δ v v'} : X.Has reg J φ δ v → X.Has reg J ψ δ v' → X.Has reg J (φ + ψ) δ (v + v')
  | ⟨_, m, _, h, k⟩, ⟨_, m', _, h', k'⟩ => ⟨_, X.mul m m', _, (X.seq J m).rep_mul (X.seq J m') h h', k.add k'⟩

include X in
theorem integral_le {J} (a : φ ∈ 𝒯) (b : ψ ∈ 𝒯) (d : 𝓑.Divides J φ ψ) : ∫ σ, φ σ ≤ ∫ σ, ψ σ :=
  let ⟨_, _, _, t, l⟩ := X.leads a b d (X.tail a).choose_spec.1 (X.tail b).choose_spec.1; sub_nonneg.1 (ge_of_tendsto' t (l · |>.1.1))

theorem exists_dist (𝔭) : ∃ C ≥ 0, ∀ ⦃J φ ψ a δ v v'⦄, 𝓑.prime J = 𝔭 → φ ∈ 𝒯 → ψ ∈ 𝒯 → 𝓑.Divides J φ ψ → (𝕋).IsTest ((𝕋).LiesOn (X.fibre J).special) a δ →
    X.Has reg J φ δ v → X.Has reg J ψ δ v' → |v - v'| ≤ a * C * ((∫ σ, ψ σ) - ∫ σ, φ σ) := by
  obtain ⟨c, pos, grows⟩ := (X.spot 𝔭).exists_mass V A
  have := Sheaves.cost_cut_constant_pos (T := 𝕋) le_rfl
  refine ⟨(1 + 4 * (𝕋).cost 1) * c, by positivity, ?_⟩
  rintro J φ ψ a δ v v' rfl p q d test ⟨y, m, s, h, k⟩ ⟨y', m', s', h', k'⟩
  obtain ⟨e, z, l⟩ := X.leads p q d m m'
  have x := X.seq J m
  convert l.dist_le (grows _ (X.eq J)) pos test (X.seq J (X.mul m m)) (X.seq J (X.mul m (X.mul m' z))) (x.rep_mul x h h)
    (x.rep_mul (X.seq J (X.mul m' z)) h ((X.seq J m').rep_mul (X.seq J z) h' (Fibre.Seq.rep_zero (by simpa using X.seq J z)))) (k.add k)
      (k.add (v' := v') (by rwa [add_zero])) using 1 <;> ring_nf

variable [Divisors P] {ι₀ : Type} {Y₀ : GaussianFoundations.Flow} {B₀ : Boxes F Y₀ ι₀} {𝒯₀ : AddSubmonoid (Y₀ → ℝ)} (D : Base B₀ (total P) 𝒯₀)

structure IsOver : Prop where
  legs (𝔭 : Place F) : K.ord (X.spot 𝔭).leg = D.z 𝔭 ∧ K.ord (X.spot 𝔭).leg' = D.z' 𝔭
  band {ψ : Y → ℝ} : ψ ∈ 𝒯 → ∃ φ ∈ 𝒯₀, K.ord (X.band ψ) = D.band φ ∧ ∀ s, Window (1 / 32) s ψ → Window (1 / 16) s φ

variable {X D reg}

set_option maxHeartbeats 600000 in
theorem IsOver.rules (on : X.IsOver D) {bad H χ t} (h : Obeys D bad H 𝕋 χ t) (good : ∀ J, 𝓑.prime J ∉ bad) : ∃ u, 𝓑.IsLocal bad .univ 𝒯 (1 / 32) u ∧
    (∀ᶠ 𝔭 in cofinite, 𝓑.SatisfiesHeckeRecurrence .univ 𝒯 (1 / 32) u 𝔭 (H 𝔭)) ∧ ∀ s J, ∀ ψ ∈ 𝒯, X.Has reg J ψ (t (𝓑.prime J) s) (u s J ψ) := by
  have nef := X.nef
  have legs (J) := X.eq J ▸ on.legs (𝓑.prime J)
  have special (J) : (X.fibre J).special = D.special (𝓑.prime J) := congrArg₂ _ (legs J).1 (legs J).2
  choose! y mem tail using fun ψ => X.tail (ψ := ψ)
  choose! σ rep slight using fun J ψ (m : ψ ∈ 𝒯) => (X.seq J (mem ψ m)).exists_rep reg nef (tail ψ m J).1 (tail ψ m J).2
  let v (J ψ) (δ : IsomorphismClass 𝔸 R → ℝ) := limUnder deep fun i => tot (σ J ψ i) δ / depth i
  choose c pos grows using fun 𝔭 => (X.spot 𝔭).exists_mass V A
  have mean {J ψ a δ} (m : ψ ∈ 𝒯) (test : (𝕋).IsTest ((𝕋).LiesOn (D.special (𝓑.prime J))) a δ) :
      HasMean (T := 𝕋) deep depth (σ J ψ) δ (v J ψ δ) ∧ |v J ψ δ| ≤ a * (1 + 4 * (𝕋).cost 1) * (1 + c (𝓑.prime J) * ((∫ x, ψ x) + 1)) := by
    obtain ⟨x, k, l⟩ := (X.seq J (mem ψ m)).exists_mean (grows _ _ (X.eq J)) (pos _) (special J ▸ test) (rep J ψ m)
    exact (show v J ψ δ = x from k.limUnder_eq) ▸ ⟨k, l⟩
  have has {J ψ a δ} (m : ψ ∈ 𝒯) (test : (𝕋).IsTest ((𝕋).LiesOn (D.special (𝓑.prime J))) a δ) : X.Has reg J ψ δ (v J ψ δ) := ⟨_, mem ψ m, _, rep J ψ m, (mean m test).1⟩
  choose C nonneg dist using X.exists_dist reg
  simp only [special] at dist
  have lip {𝔭 a δ} (test : (𝕋).IsTest ((𝕋).LiesOn (D.special 𝔭)) a δ) : 𝓑.IsLipschitz .univ 𝒯 𝔭 (v · · δ) := by
    refine fun k compact => ⟨a * C 𝔭 * volume.real k, ?_⟩
    rintro J - rfl φ p ψ q ξ m d d' - - sub ε - le
    have := test.nonneg; have := nonneg (𝓑.prime J)
    have l : ∫ x, (ξ - φ) x ≤ ∫ x, k.indicator (fun _ => ε) x := integral_mono ((X.supply.profile m).integrable.sub (X.supply.profile p).integrable)
      ((integrable_indicator_iff compact.measurableSet).2 (integrableOn_const compact.measure_ne_top)) <| Set.le_indicator (fun x _ => sub_le_iff_le_add'.2 (le x))
        fun x o => by simpa [Function.support_subset_iff'.1 sub x o] using (X.supply.profile p).1 x
    rw [integral_sub' (X.supply.profile m).integrable (X.supply.profile p).integrable, integral_indicator_const _ compact.measurableSet] at l
    grw [abs_sub_comm, dist _ rfl p q d test (has p test) (has q test), X.integral_le q m d', l, smul_eq_mul, ← mul_assoc]
  refine ⟨fun s J ψ => v J ψ (t (𝓑.prime J) s), ⟨by norm_num, X.supply, fun J _ _ d => ⟨J, trivial, rfl, d⟩, fun 𝔭 s => ?_, fun {s J φ ψ} _ p q => ?_,
    fun {s s' J J' ψ} _ _ m w w' => ?_⟩, ?_, fun s J ψ m => has m (h.bound (good J) s).choose_spec⟩
  · by_cases o : 𝔭 ∈ bad
    exacts [fun _ _ => ⟨0, fun J _ e => (good J (e ▸ o)).elim⟩, fun _ k => (lip (h.bound o s).choose_spec k).imp fun _ l J m e => by subst e; exact l J m rfl]
  · obtain ⟨a, test⟩ := h.bound (good J) s
    have m := add_mem p q
    simpa [sub_eq_zero] using dist _ rfl m m (𝓑.of_le J (X.supply.profile m) (X.supply.profile m) le_rfl) test (has m test) ((has p test).add (has q test))
  · obtain ⟨⟨a, test⟩, ⟨a', test'⟩, φ, k, e, win⟩ := And.intro (h.bound (good J) s) (And.intro (h.bound (good J') s') (on.band m))
    refine tendsto_nhds_unique ((X.seq J (mem ψ m)).hasMean nef (X.seq J' (mem ψ m)) (tail ψ m J).1 (tail ψ m J').1 (tail ψ m J).2 (special J ▸ test) (special J' ▸ test')
      (fun p => h.agree (good J) (good J') k (win s w) (win s' w') ?_ (Fibre.Pair.euler h.test.choose_spec)) (rep J ψ m) (rep J' ψ m) (mean m test).1) (mean m test').1
    rw [← special, ← special, ← e]
    exact Fibre.pairs (tail ψ m J).1 (tail ψ m J').1
  filter_upwards [h.recurs, bad.eventually_cofinite_notMem] with 𝔭 ⟨I, sub, dec⟩ o
  refine ⟨I, sub, fun L s ψ m ε small => ?_⟩
  obtain ⟨η, small, lt⟩ := exists_pos_mul_lt small ((1 + 4 * (𝕋).cost 1) * (1 + c 𝔭 * ((∫ x, ψ x) + 1)))
  obtain ⟨δ, δ', ⟨a, test⟩, fast, slow, le⟩ := dec L s η small
  have bound (j : ℕ) := (h.bound o (s + j * Real.log (pnorm 𝔭))).choose_spec
  let w (j : ℕ) := L ((H 𝔭).coeff j) • t 𝔭 (s + j * Real.log (pnorm 𝔭)) + (-1 : ℝ) • δ' j
  have tests (j) (k : j ∈ I) : (𝕋).IsTest _ _ (w j) := ((bound j).smul _).add ((slow j k).1.choose_spec.smul _)
  refine ⟨fun j J ψ => v J ψ (w j), fun j k => lip (tests j k), ?_⟩
  rintro J - rfl
  refine ⟨?_, fun j k φ p win => ?_⟩
  · have rest : (𝕋).IsTest ((𝕋).LiesOn (D.special (𝓑.prime J))) η (∑ j ∈ I, w j - δ) := ⟨.sub (fun _ _ _ e x y z => by
      simpa only [Finset.sum_apply, ← Finset.sum_add_distrib] using Finset.sum_congr rfl fun j k => (tests j k).1 e x y z) test.1, small.le, fun {M} on =>
        (le M on).trans' (congrArg abs (by simp [w, Finset.sum_add_distrib]; ring)).le⟩
    have := tendsto_nhds_unique (mean m rest).1 (((tendsto_finsetSum I fun j k => (mean m (tests j k)).1).sub (slight J ψ m δ (by
      rwa [special, (legs J).1, (legs J).2]))).congr fun i => by simp only [map_sub, map_sum, sub_div, Finset.sum_div])
    linarith [(sub_zero (∑ j ∈ I, v J ψ (w j)) ▸ this ▸ (mean m rest).2 :)]
  obtain ⟨⟨_, test⟩, ξ, q, e, wide⟩ := And.intro (slow j k).1 (on.band p)
  have u := (tail φ p J).1
  have zero := (X.seq J (mem φ p)).hasMean (v := 0) nef (X.seq J (mem φ p)) u u (tail φ p J).2 (isTest_zero _) (special J ▸ test)
    (fun _ _ _ ⟨N, o, _, _, eq⟩ => eq ▸ (o.slight u (special J ▸ test) (by rw [special, (legs J).1, e]; exact (slow j k).2 ξ q (wide _ win))).symm)
    (rep J φ p) (rep J φ p) (by simp [HasMean])
  exact (tendsto_nhds_unique (mean p (tests j k)).1 (((Tendsto.const_mul _ (mean p (bound j)).1).sub zero).congr fun i => by
    simp only [w, map_add, map_smul, smul_eq_mul]; ring)).trans (sub_zero _)

end System
end FormsAsCovers.Summit.Fibres.Finer
