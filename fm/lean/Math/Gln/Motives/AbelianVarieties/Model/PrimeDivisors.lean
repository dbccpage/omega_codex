import Gln.Motives.AbelianVarieties.Model.Places
import Gln.Motives.AbelianVarieties.Model.PrimeMeasureSpace
import Gln.Motives.AbelianVarieties.Shtukas.Galois.AlgebraicPrimes

noncomputable section
namespace ShtukaTheory.ModelOverPrimes
open GaussianFoundations (Lin Sheaves Places PrimeDivisors ddeg)
open GaussianFoundations.Motives (LiesOver HasOrder ordAt)
open GaussianFoundations.Integers (PrimePlace placesOver)
open MeasureTheory Filter

theorem exists_label : ∃ e : Nat.Primes → ℕ, Function.Injective e ∧ Set.range e = {p | p = 0 ∨ p.Prime} := by
  have : Infinite {p : ℕ | p = 0 ∨ p.Prime} :=
    .of_injective (fun q : Nat.Primes => ⟨q.1, .inr q.2⟩) fun _ _ e => Subtype.ext (congrArg Subtype.val e :)
  obtain ⟨e⟩ : Nonempty (Nat.Primes ≃ {p : ℕ | p = 0 ∨ p.Prime}) := nonempty_equiv_of_countable
  exact ⟨Subtype.val ∘ e, Subtype.val_injective.comp e.injective, (e.surjective.range_comp _).trans Subtype.range_val⟩

def natOf : Nat.Primes → ℕ := exists_label.choose

def rationalPrimeOfIndex : ℕ → Nat.Primes := Function.invFun natOf

theorem natOf_injective : Function.Injective natOf := exists_label.choose_spec.1
theorem natOf_spec (r) : natOf r = 0 ∨ (natOf r).Prime := exists_label.choose_spec.2.subset ⟨r, rfl⟩
@[simp] theorem rpOf_natOf_eq (r) : rationalPrimeOfIndex (natOf r) = r := Function.leftInverse_invFun natOf_injective r
theorem natOf_rpOf_of_prime {p : ℕ} (h : p = 0 ∨ p.Prime) : natOf (rationalPrimeOfIndex p) = p := Function.invFun_eq (exists_label.choose_spec.2.superset h)

def oneOver (p : ℕ) : AlgebraicPrime → ℝ := {u : AlgebraicPrime | u.p = p}.indicator 1

def oneOn (p : ℕ) (s : Set AlgebraicPrime) : AlgebraicPrime → ℝ := ({u : AlgebraicPrime | u.p = p} ∩ s).indicator 1

theorem oneOn_univ (p : ℕ) : oneOn p .univ = oneOver p := by rw [oneOn, Set.inter_univ, oneOver]

theorem oneOn_nonneg (p : ℕ) (s : Set AlgebraicPrime) : 0 ≤ oneOn p s := Set.indicator_nonneg fun _ _ => zero_le_one

theorem oneOn_inter (p : ℕ) (s t : Set AlgebraicPrime) : oneOn p (s ∩ t) = oneOn p s ⊓ oneOn p t := by
  ext u
  by_cases a : u.p = p <;> by_cases b : u ∈ s <;> by_cases c : u ∈ t <;> simp [oneOn, a, b, c]

theorem oneOn_add_compl (p : ℕ) (s : Set AlgebraicPrime) : oneOn p s + oneOn p sᶜ = oneOver p := by
  ext u
  by_cases a : u.p = p <;> by_cases b : u ∈ s <;> simp [oneOn, oneOver, a, b]

theorem oneOn_le (p : ℕ) (s : Set AlgebraicPrime) : oneOn p s ≤ oneOver p := oneOn_add_compl p s ▸ le_add_of_nonneg_right (oneOn_nonneg _ _)

open Classical in
theorem simple_oneOn (p : ℕ) {s : Set AlgebraicPrime} (h : AlgebraicPrime.LocConst (· ∈ s)) : AlgebraicPrime.Simple (oneOn p s) := by
  refine ⟨?_, {p}, fun v n => Set.indicator_of_notMem (fun m => n (Finset.mem_singleton.2 m.1)) _⟩
  obtain ⟨H, h⟩ := h
  exact ⟨H, fun g m v => by simp [oneOn, Set.indicator_apply, h g m v]⟩

theorem simple_over (p : ℕ) : AlgebraicPrime.Simple (oneOver p) := oneOn_univ p ▸ simple_oneOn p (AlgebraicPrime.locConst_const True)

private theorem simple_map₂ {f g : AlgebraicPrime → ℝ} (h : AlgebraicPrime.Simple f) (k : AlgebraicPrime.Simple g) (φ : ℝ → ℝ → ℝ) (z : φ 0 0 = 0) :
    AlgebraicPrime.Simple fun u => φ (f u) (g u) := by
  obtain ⟨S, hS⟩ := h.supp
  obtain ⟨T, hT⟩ := k.supp
  refine ⟨h.loc.map₂ k.loc φ, S ∪ T, fun v n => ?_⟩
  rw [Finset.notMem_union] at n
  rw [hS v n.1, hT v n.2, z]

structure Zones (L : Lin) [GaussianFoundations.World L] where
  div : (AlgebraicPrime → ℝ) → L.Div
  div_add {f g} : AlgebraicPrime.Simple f → AlgebraicPrime.Simple g → div (f + g) = div f + div g
  div_smul (c : ℝ) {f} : AlgebraicPrime.Simple f → div (c • f) = c • div f
  div_inf {f g} : AlgebraicPrime.Simple f → AlgebraicPrime.Simple g → div (f ⊓ g) = div f ⊓ div g
  divisorDegree_div {f} : AlgebraicPrime.Simple f → ddeg (div f) = ∫ u, f u

namespace Zones
variable {L : Lin} [GaussianFoundations.World L] (Z : Zones L) {f g : AlgebraicPrime → ℝ}

theorem div_zero : Z.div 0 = 0 := by simpa using Z.div_smul 0 (simple_over 0)
theorem div_mono (h : AlgebraicPrime.Simple f) (k : AlgebraicPrime.Simple g) (l : f ≤ g) : Z.div f ≤ Z.div g :=
  inf_eq_left.1 (by rw [← Z.div_inf h k, inf_eq_left.2 l])
theorem div_nonneg (h : AlgebraicPrime.Simple f) (l : 0 ≤ f) : 0 ≤ Z.div f :=
  Z.div_zero.ge.trans (Z.div_mono ⟨AlgebraicPrime.locConst_const 0, ∅, fun _ _ => rfl⟩ h l)
theorem div_sub (h : AlgebraicPrime.Simple f) (k : AlgebraicPrime.Simple g) : Z.div (f - g) = Z.div f - Z.div g :=
  eq_sub_of_add_eq (by rw [← Z.div_add (f := f - g) (simple_map₂ h k (· - ·) (sub_self 0)) k, sub_add_cancel])
theorem divisorDegree_div_oneOver {p : ℕ} (h : p = 0 ∨ p.Prime) : ddeg (Z.div (oneOver p)) = 1 := by
  rw [Z.divisorDegree_div (simple_over p), oneOver, integral_indicator_one (AlgebraicPrime.measurableSet_p (· = p)), Measure.real, AlgebraicPrime.volume_over h,
    ENNReal.toReal_one]
theorem over_inf {p q : ℕ} (h : p ≠ q) : Z.div (oneOver p) ⊓ Z.div (oneOver q) = 0 := by
  rw [← Z.div_inf (simple_over p) (simple_over q), ← Z.div_zero]
  congr 1
  ext u
  by_cases a : u.p = p <;> by_cases b : u.p = q
  · exact (h (a.symm.trans b)).elim
  all_goals simp [oneOver, Set.indicator, a, b, h, h.symm]
theorem over_nonneg (p : ℕ) : 0 ≤ Z.div (oneOver p) := Z.div_nonneg (simple_over p) (oneOn_univ p ▸ oneOn_nonneg _ _)

def D : PrimeDivisors L Nat.Primes :=
  ⟨fun r => Z.div (oneOver (natOf r)), fun _ => Z.over_nonneg _, fun r => Z.divisorDegree_div_oneOver (natOf_spec r), fun h => Z.over_inf (natOf_injective.ne h)⟩

def primes : PrimeDivisors L Nat.Primes :=
  ⟨fun p => Z.div (oneOver p), fun _ => Z.over_nonneg _, fun p => Z.divisorDegree_div_oneOver (.inr p.2), fun h => Z.over_inf (Subtype.val_injective.ne h)⟩

theorem div_rpOf_eq_primes_div (p : Nat.Primes) : Z.D.div (rationalPrimeOfIndex p) = Z.primes.div p := congrArg (fun n => Z.div (oneOver n)) (natOf_rpOf_of_prime (.inr p.2))

variable [Sheaves L] [Places L]

def Selects (v : L.Place) (u : AlgebraicPrime) : Prop := ∃ t > 0, ∀ f, AlgebraicPrime.Simple f → 0 ≤ f → HasOrder v (Z.div f) (f u * t)

open Classical in
def pri (ω : PrimePlace L) : AlgebraicPrime := if h : ∃ u : AlgebraicPrime, u.p = natOf ω.1 ∧ Z.Selects ω.2 u then h.choose else AlgebraicPrime.base (natOf ω.1)

@[simp] theorem divisor_underlyingPrime_p (ω : PrimePlace L) : (Z.pri ω).p = natOf ω.1 := by
  rw [pri]
  split_ifs with h
  exacts [h.choose_spec.1, AlgebraicPrime.base_p (natOf_spec _)]

variable {Z} in
theorem Selects.unique {v u u'} (h : Z.Selects v u) (k : Z.Selects v u') : u = u' := by
  obtain ⟨t, pos, h⟩ := h
  obtain ⟨t', -, k⟩ := k
  have key (x : Qbar) : u' ∈ {w : AlgebraicPrime | w.p = u.p} ∩ {w | w.abs x = u.abs x} := by
    have s := simple_oneOn u.p (s := {w | w.abs x = u.abs x}) ((AlgebraicPrime.locConst_abs x).map (· = u.abs x))
    have e := (h _ s (oneOn_nonneg _ _)).unique (k _ s (oneOn_nonneg _ _))
    by_contra n
    rw [oneOn, Set.indicator_of_notMem n, Set.indicator_of_mem (by exact ⟨rfl, rfl⟩)] at e
    simp [pos.ne'] at e
  exact (AlgebraicPrime.ext (key 0).1 (AbsoluteValue.ext fun x => (key x).2)).symm

theorem exists_selects {p : ℕ} (hp : p = 0 ∨ p.Prime) {v : L.Place} {t : ℝ} (o : HasOrder v (Z.div (oneOver p)) t) (pos : 0 < t) :
    ∃ u : AlgebraicPrime, u.p = p ∧ ∀ f, AlgebraicPrime.Simple f → 0 ≤ f → HasOrder v (Z.div f) (f u * t) := by
  have zero : ordAt (Z.div 0) v = 0 := by simpa [Z.div_zero] using (HasOrder.zero v).ordAt
  have inf {f g} (h : AlgebraicPrime.Simple f) (k : AlgebraicPrime.Simple g) (a : 0 ≤ f) (b : 0 ≤ g) :
      ordAt (Z.div (f ⊓ g)) v = min (ordAt (Z.div f) v) (ordAt (Z.div g) v) := by
    rw [Z.div_inf h k, GaussianFoundations.Motives.ordAt_inf (Z.div_nonneg h a) (Z.div_nonneg k b)]
  let I := {s : Set AlgebraicPrime // AlgebraicPrime.LocConst (· ∈ s) ∧ ordAt (Z.div (oneOn p s)) v ≠ 0}
  have : Nonempty I := ⟨⟨.univ, AlgebraicPrime.locConst_const True, by simp [oneOn_univ, o.ordAt, pos]⟩⟩
  have cl (s : I) : IsClosed {g : GalQ | g • AlgebraicPrime.base p ∈ s.1} := by
    simpa using (s.2.1.isLocallyConstant (AlgebraicPrime.base p)).isClosed_fiber True
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun s : I => {g : GalQ | g • AlgebraicPrime.base p ∈ s.1})
    (fun s s' => ⟨⟨s.1 ∩ s'.1, s.2.1.map₂ s'.2.1 And, by
      rw [oneOn_inter, inf (simple_oneOn p s.2.1) (simple_oneOn p s'.2.1) (oneOn_nonneg _ _) (oneOn_nonneg _ _)]
      exact (lt_min s.2.2.bot_lt s'.2.2.bot_lt).ne'⟩, fun _ m => m.1, fun _ m => m.2⟩)
    (fun s => by
      by_contra n
      refine s.2.2 (Eq.trans (congrArg (fun f => ordAt (Z.div f) v) (funext fun u => Set.indicator_of_notMem (fun m => n ?_) _)) zero)
      obtain ⟨g, e⟩ := u.exists_smul_base
      rw [show u.p = p from m.1] at e
      exact ⟨g, show g • AlgebraicPrime.base p ∈ s.1 from e.symm ▸ m.2⟩)
    (fun s => (cl s).isCompact) cl
  obtain ⟨u, up, hu⟩ : ∃ u : AlgebraicPrime, u.p = p ∧ ∀ s, AlgebraicPrime.LocConst (· ∈ s) → u ∉ s → ordAt (Z.div (oneOn p s)) v = 0 :=
    ⟨g • AlgebraicPrime.base p, AlgebraicPrime.base_p hp, fun s l n => by_contra fun z => n (Set.mem_iInter.1 hg ⟨s, l, z⟩)⟩
  refine ⟨u, up, fun f h n => ?_⟩
  let s := {w | f w = f u}
  have l : AlgebraicPrime.LocConst (· ∈ s) := h.loc.map (· = f u)
  have l' : AlgebraicPrime.LocConst (· ∈ sᶜ) := l.map Not
  have k := simple_oneOn p l
  have a : HasOrder v (Z.div (oneOn p s)) t := by
    refine GaussianFoundations.Motives.hasOrder_iff.2 ⟨Z.div_nonneg k (oneOn_nonneg _ _), pos.le, ?_⟩
    rw [← o.ordAt, ← oneOn_add_compl p s, Z.div_add k (simple_oneOn p l'), GaussianFoundations.Motives.ordAt_add (Z.div_nonneg k (oneOn_nonneg _ _))
      (Z.div_nonneg (simple_oneOn p l') (oneOn_nonneg _ _)), hu _ l' fun m => m rfl, add_zero]
  have c : AlgebraicPrime.Simple (f u • oneOn p s) := simple_map₂ k k (fun x _ => f u * x) (mul_zero _)
  have r : AlgebraicPrime.Simple (f - f u • oneOn p s) := simple_map₂ h c (· - ·) (sub_self 0)
  have e : (f - f u • oneOn p s) ⊓ oneOn p s = 0 := by
    ext w
    by_cases m : w ∈ {u : AlgebraicPrime | u.p = p} ∩ s
    · simp [oneOn, m, show f w = f u from m.2]
    · simpa [oneOn, m] using n w
  have r' : 0 ≤ f - f u • oneOn p s := e.ge.trans inf_le_left
  have b : HasOrder v (Z.div (f - f u • oneOn p s)) 0 := by
    refine GaussianFoundations.Motives.hasOrder_iff.2 ⟨Z.div_nonneg r r', le_rfl, ?_⟩
    have := inf r k r' (oneOn_nonneg _ _)
    rw [e, zero, a.ordAt, eq_comm] at this
    simpa [pos.not_ge] using this
  have := b.add (a.smul (n u))
  rwa [← Z.div_smul _ k, ← Z.div_add r c, sub_add_cancel, zero_add] at this

theorem hasOrder_div_prime_mul {ω : PrimePlace L} {t : ℝ} (o : HasOrder ω.2 (Z.D.div ω.1) t) (pos : 0 < t) (h : AlgebraicPrime.Simple f) (n : 0 ≤ f) :
    HasOrder ω.2 (Z.div f) (f (Z.pri ω) * t) := by
  obtain ⟨u, up, hu⟩ := Z.exists_selects (natOf_spec ω.1) o pos
  have k : ∃ u : AlgebraicPrime, u.p = natOf ω.1 ∧ Z.Selects ω.2 u := ⟨u, up, t, pos, hu⟩
  rw [pri, dite_eq_left k, k.choose_spec.2.unique ⟨t, pos, hu⟩]
  exact hu f h n

theorem hasOrder_div {ω : PrimePlace L} (l : LiesOver Z.D ω.1 ω.2) (h : AlgebraicPrime.Simple f) (n : 0 ≤ f) :
    HasOrder ω.2 (Z.div f) (f (Z.pri ω) * Z.D.ord ω.1 ω.2) := Z.hasOrder_div_prime_mul l.hasOrder l.pos h n

theorem selects_prime_of_liesOver {ω : PrimePlace L} (l : LiesOver Z.D ω.1 ω.2) : Z.Selects ω.2 (Z.pri ω) := ⟨_, l.pos, fun _ => Z.hasOrder_div l⟩

theorem oneOn_prime_eq_indicator (r : Nat.Primes) (s : Set AlgebraicPrime) (v : L.Place) :
    oneOn (natOf r) s (Z.pri (r, v)) = {v | Z.pri (r, v) ∈ s}.indicator 1 v := by
  by_cases m : Z.pri (r, v) ∈ s <;> simp [oneOn, m]

theorem measurable_underlyingPrime : Measurable Z.pri := by
  refine measurable_from_prod_countable_right fun r => ?_
  refine Measurable.mono (measurable_generateFrom fun s (l : s ∈ {s : Set AlgebraicPrime | AlgebraicPrime.LocConst (· ∈ s)}) => ?_) le_rfl measurableSpace_eq.le
  have m (V : L.Div) : Measurable (ordAt V) := (GaussianFoundations.Motives.continuous_ordAt V).measurable
  let G := ordAt (Z.D.div r) ⁻¹' Set.Ioo 0 ⊤
  have mG : MeasurableSet G := m _ measurableSet_Ioo
  convert (mG.inter (m (Z.div (oneOn (natOf r) s)) (measurableSet_singleton 0)).compl).union
    (mG.compl.inter (MeasurableSet.const (AlgebraicPrime.base (natOf r) ∈ s))) using 1
  ext v
  by_cases g : v ∈ G
  · have pos := ENNReal.toReal_pos g.1.ne' g.2.ne
    have := (Z.hasOrder_div_prime_mul (ω := (r, v)) (GaussianFoundations.Motives.hasOrder_toReal (Z.D.div_nonneg r) g.2.ne) pos
      (simple_oneOn (natOf r) l) (oneOn_nonneg _ _)).ordAt
    rw [oneOn_prime_eq_indicator] at this
    by_cases k : Z.pri (r, v) ∈ s <;> simp [g, k, this, pos]
  · have : Z.pri (r, v) = AlgebraicPrime.base (natOf r) := dite_eq_right fun ⟨u, up, t, pos, h⟩ => g <| by
      have : ordAt (Z.D.div r) v = _ := (h _ (simple_over (natOf r)) (oneOn_univ _ ▸ oneOn_nonneg _ _)).ordAt
      simp [G, this, oneOver, show u.p = natOf r from up, show 0 < t from pos]
    simp [g, this]

theorem ae_order_oneOn (r : Nat.Primes) {s : Set AlgebraicPrime} (l : AlgebraicPrime.LocConst (· ∈ s)) :
    ∀ᵐ v, Places.order (Z.div (oneOn (natOf r) s)) v = {v | Z.pri (r, v) ∈ s}.indicator 1 v * Z.D.ord r v := by
  have k := simple_oneOn (natOf r) l
  filter_upwards [GaussianFoundations.Motives.ae_hasOrder (Z.div_nonneg k (oneOn_nonneg _ _)), GaussianFoundations.Motives.ae_hasOrder (Z.D.div_nonneg r)] with v a b
  obtain e | pos := b.nonneg.eq_or_lt
  · rw [PrimeDivisors.ord, ← e, mul_zero]
    exact ((a.le b (Z.div_mono k (simple_over _) (oneOn_le _ _))).trans e.ge).antisymm a.nonneg
  · rw [← oneOn_prime_eq_indicator]
    exact a.unique (Z.hasOrder_div_prime_mul (ω := (r, v)) b pos k (oneOn_nonneg _ _))

theorem map_prime_placesOver (r : Nat.Primes) : (placesOver Z.D r).map (fun v => Z.pri (r, v)) = volume.restrict {u : AlgebraicPrime | u.p = natOf r} := by
  have m : Measurable fun v => Z.pri (r, v) := Z.measurable_underlyingPrime.comp measurable_prodMk_left
  have key s (l : AlgebraicPrime.LocConst (· ∈ s)) :
      (placesOver Z.D r).map (fun v => Z.pri (r, v)) s = volume.restrict {u : AlgebraicPrime | u.p = natOf r} s := by
    have ms : MeasurableSet s := l.measurableSet
    have k := simple_oneOn (natOf r) l
    rw [Measure.map_apply m ms, Measure.restrict_apply ms, Set.inter_comm]
    refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ne_top_of_le_ne_top ENNReal.one_ne_top
      ((measure_mono Set.inter_subset_left).trans (AlgebraicPrime.volume_over_le _)))).1 ?_
    refine (integral_indicator_one (m ms)).symm.trans (Eq.trans ?_ (integral_indicator_one ((AlgebraicPrime.measurableSet_p (· = natOf r)).inter ms)))
    rw [GaussianFoundations.Integers.integral_placesOver]
    refine Eq.trans ?_ ((Places.integral_order (Z.div_nonneg k (oneOn_nonneg _ _))).trans (Z.divisorDegree_div k))
    exact integral_congr_ae ((Z.ae_order_oneOn r l).mono fun v e => (mul_comm ..).trans e.symm)
  exact ext_of_generate_finite _ measurableSpace_eq (fun s a t b _ => AlgebraicPrime.LocConst.map₂ a b And) key (key _ (AlgebraicPrime.locConst_const True))

theorem measurePreserving_underlyingPrime : MeasurePreserving Z.pri (allPlaces Z.D) volume := by
  refine ⟨Z.measurable_underlyingPrime, ?_⟩
  have u : ⋃ r, {u : AlgebraicPrime | u.p = natOf r} = .univ :=
    Set.eq_univ_of_forall fun u => Set.mem_iUnion.2 ⟨rationalPrimeOfIndex u.p, (natOf_rpOf_of_prime u.zero_or_prime).symm⟩
  rw [allPlaces, Measure.map_sum Z.measurable_underlyingPrime.aemeasurable, ← Measure.restrict_univ (μ := (volume : Measure AlgebraicPrime)), ← u,
    Measure.restrict_iUnion (s := fun r => {u : AlgebraicPrime | u.p = natOf r})
      (fun r r' n => Set.disjoint_left.2 fun u a b => natOf_injective.ne n (Eq.trans (Eq.symm a) b))
      fun r => AlgebraicPrime.measurableSet_p (· = natOf r)]
  exact congrArg Measure.sum (funext fun r => (Measure.map_map Z.measurable_underlyingPrime measurable_prodMk_left).trans (Z.map_prime_placesOver r))

theorem marks {β : Type*} [Zero β] {C : AlgebraicPrime → β} (h : AlgebraicPrime.Simple C) : Marks Z.D fun ω => C (Z.pri ω) := by
  refine ⟨⟨fun r => (h.loc.finite_image {natOf r}).subset ?_, fun r U => ?_⟩, ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨_, by simp, rfl⟩
  · have l : AlgebraicPrime.LocConst (· ∈ C ⁻¹' U) := h.loc.map (· ∈ U)
    refine ⟨(Z.measurable_underlyingPrime.comp measurable_prodMk_left) l.measurableSet, _,
      Z.div_nonneg (simple_oneOn (natOf r) l) (oneOn_nonneg _ _), (Z.ae_order_oneOn r l).mono fun v e => e.trans ?_⟩
    by_cases m : C (Z.pri (r, v)) ∈ U <;> simp [m]
  · obtain ⟨S, hS⟩ := h.supp
    exact ⟨S.preimage natOf natOf_injective.injOn, fun ω n => hS _ (by simpa using n)⟩

theorem integral_comp_pri (h : AlgebraicPrime.Simple f) : ∫ ω, f (Z.pri ω) ∂allPlaces Z.D = ∫ u, f u := by
  rw [← Z.measurePreserving_underlyingPrime.map_eq, integral_map Z.measurable_underlyingPrime.aemeasurable h.loc.measurable.aestronglyMeasurable]

end Zones

namespace Site
variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {Z : Zones L} {S : Sites Z.D}

def pri (ω : Site S) : AlgebraicPrime := Z.pri ω.x

@[simp] theorem site_underlyingPrime_p (ω : Site S) : ω.pri.p = natOf ω.r := Z.divisor_underlyingPrime_p _

theorem measurePreserving_underlyingPrime : MeasurePreserving (pri : Site S → AlgebraicPrime) := Z.measurePreserving_underlyingPrime.comp measurePreserving_x

theorem hasOrder_div (ω : Site S) {f : AlgebraicPrime → ℝ} (h : AlgebraicPrime.Simple f) (n : 0 ≤ f) : HasOrder ω.v (Z.div f) (f ω.pri * ω.ord) :=
  Z.hasOrder_div ω.liesOver h n

theorem ord_eq (ω : Site S) {p : Nat.Primes} (h : ω.pri.p = p) : ω.ord = Z.primes.ord p ω.v :=
  congrArg (fun n => Places.order (Z.div (oneOver n)) ω.v) (ω.site_underlyingPrime_p.symm.trans h)

theorem measurePreserving_v (p : Nat.Primes) :
    MeasurePreserving (v : Site S → L.Place) (volume.restrict {ω | ω.pri.p = p}) (placesOver Z.primes p) := by
  have a := (measurePreserving_x (S := S)).restrict_preimage (s := {ω | ω.1 = rationalPrimeOfIndex p}) (measurable_fst (measurableSet_singleton _))
  have e : x ⁻¹' {ω | ω.1 = rationalPrimeOfIndex p} = {ω : Site S | ω.pri.p = p} := by
    ext ω
    change ω.r = rationalPrimeOfIndex p ↔ ω.pri.p = p
    rw [site_underlyingPrime_p, ← natOf_injective.eq_iff, natOf_rpOf_of_prime (.inr p.2)]
  have b : placesOver Z.D (rationalPrimeOfIndex p) = placesOver Z.primes p := by rw [placesOver, placesOver, Z.div_rpOf_eq_primes_div]
  rw [e, restrict_allPlaces, b] at a
  exact (⟨measurable_snd, (Measure.map_map measurable_snd measurable_prodMk_left).trans Measure.map_id⟩ :
    MeasurePreserving Prod.snd _ _).comp a

end Site
end ShtukaTheory.ModelOverPrimes
