import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.NullTests
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FibreIndependence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.DiagonalSequence

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Global FormsAsCovers.Period Filter Finset NumberField
open Grand (HasField Fld frank)
open Grand.Limit (Divisors)
open FormsAsCovers.Graph (Pair graph IsGauss)
open GaussianFoundations.Ideles (Place pnorm)
open scoped ComplexConjugate

section
variable {k : ℕ} (α : Fin k → ℂ)

def roots : Multiset ℂ := 1 ::ₘ (univ.1.map (conj <| α ·) + univ.1.map α)

def powers : ℕ → Multiset ℂ
  | 0 => {1}
  | m + 1 => times (roots α) (powers m)

theorem powers_mono : Monotone (powers α) := monotone_nat_of_le_succ fun m => by rw [powers, times, roots, Multiset.cons_bind]; simp

theorem card_powers (m) : (powers α m).card = (k + k + 1) ^ m := by
  have : (roots α).card = k + k + 1 := by simp [roots]
  induction m with
  | zero => rfl
  | succ m i => simp [powers, times, pow_succ', *]; ring

theorem norm_powers {α : Fin k → ℂ} (h : ∀ i, ‖α i‖ = 1) (m) : ∀ z ∈ powers α m, ‖z‖ = 1 := by
  have : ∀ z ∈ roots α, ‖z‖ = 1 := by simp [roots, or_imp, forall_and, h]
  induction m with
  | zero => simp [powers]
  | succ m i => simp only [powers, times, Multiset.mem_bind, Multiset.mem_map]; rintro _ ⟨a, x, b, y, rfl⟩; simp [this a x, i b y]

end

def recurrence {F : Type} [Field F] [NumberField F] {k : ℕ} {α : Place F → Fin k → ℂ} (h : ∀ᶠ v in cofinite, ∀ i, ‖α v i‖ = 1) (m : ℕ) : Close.Recurrence F :=
  ⟨fun v => poly (powers (α v) m), (k + k + 1) ^ m, (Subtype.val_injective.tendsto_cofinite.eventually h).mono fun v h =>
    ⟨by simp [poly, card_powers], fun z r => norm_powers h m z (by simpa [poly, Polynomial.eval_multiset_prod, sub_eq_zero] using r)⟩⟩

section
variable {F P ι : Type} [Field F] [NumberField F] [Divisors P] {Y : GaussianFoundations.Flow} {B : Boxes F Y ι} {𝒯 : AddSubmonoid (Y → ℝ)} (D : Base B (total P) 𝒯)
  (S : Finset (Place F)) (d : ℕ) [NeZero d]

structure AreFibreIndependent (Φ : Place F → ℝ → Operator P) : Prop where
  snap {s s'} : snap s = snap s' → ∀ 𝔭, Φ 𝔭 s = Φ 𝔭 s'
  isLocal {𝔭} : 𝔭 ∉ S → ∀ s, IsLocal (D.special 𝔭) d (Φ 𝔭 s)
  same {J J' ψ s s'} : B.prime J ∉ S → B.prime J' ∉ S → ψ ∈ 𝒯 → Window (1 / 16) s ψ → Window (1 / 16) s' ψ →
    Same (D.special (B.prime J)) (D.special (B.prime J')) (D.band ψ) (D.fibre J) (D.fibre J') d (Φ (B.prime J) s) (Φ (B.prime J') s')

def SatisfiesRecurrence₂ (𝔭 : Place F) (Φ : ℝ → Operator P) (h : Polynomial ℂ) : Prop := ∀ᶠ T in theories P d, ∀ ⦃χ : ℝ → _⦄ ⦃Λ⦄, (∀ s, ∃ a, T.IsTest (T.LiesOn (D.special 𝔭)) a (χ s)) →
  Ignores D T 𝔭 Λ → pairing (fun j => Λ fun s => Φ (s + j * Real.log (pnorm 𝔭)) T (χ s)) h = 0

variable {D S d}

theorem SatisfiesRecurrence₂.shift {𝔭 Φ h} (r : SatisfiesRecurrence₂ D d 𝔭 Φ h) : ∀ᶠ T in theories P d, ∀ ⦃χ : ℝ → _⦄ ⦃Λ⦄, (∀ s, ∃ a, T.IsTest (T.LiesOn (D.special 𝔭)) a (χ s)) →
    Ignores D T 𝔭 Λ → ∀ a : ℕ, pairing (fun j => Λ fun s => Φ (s + ↑(a + j) * Real.log (pnorm 𝔭)) T (χ s)) h = 0 :=
  Eventually.mono r fun _ r χ Λ t i a => by
    convert r (fun s => t (s - a * Real.log (pnorm 𝔭))) (i.shift a) using 5 with j
    exact congrArg Λ (funext fun s => by rw [LinearMap.funLeft_apply, add_sub_cancel_right, Nat.cast_add, add_mul, add_assoc])

theorem SatisfiesRecurrence₂.of_dvd {𝔭 Φ h H} (r : SatisfiesRecurrence₂ D d 𝔭 Φ h) (l : h ∣ H) : SatisfiesRecurrence₂ D d 𝔭 Φ H := r.shift.mono fun _ r _ _ t i => pairing_dvd (r t i) l

theorem eventually_forall_of_round_congr {X : Type*} {l : Filter X} [CountableInterFilter l] {p : ℝ → X → Prop} {q : ℝ → Prop} (h : ∀ s, q s → ∀ᶠ x in l, p s x)
    (e : ∀ s s', snap s = snap s' → p s = p s') : ∀ᶠ x in l, ∀ s, q s → p s x := by
  have := (eventually_countable_ball (l := l) (p := fun x y _ => ∀ s, snap s = y → p s x) (exists_countable_rounding.choose_spec.1.mono (Set.image_subset_range snap {s | q s}))).2
    (Set.forall_mem_image.2 fun s k => (h s k).mono fun x h s' o => e s' s o ▸ h)
  exact this.mono fun x h s k => h _ ⟨s, k, rfl⟩ s rfl

theorem AreFibreIndependent.bound {Φ 𝔭} (h : AreFibreIndependent D S d Φ) (good : 𝔭 ∉ S) : ∀ᶠ T in theories P d, ∀ s ⦃a χ⦄, T.IsTest (T.LiesOn (D.special 𝔭)) a χ →
    ∃ b, T.IsTest (T.LiesOn (D.special 𝔭)) b (Φ 𝔭 s T χ) :=
  (eventually_forall_of_round_congr (q := fun _ => True) (fun s _ => (h.isLocal good s).bound) fun _ _ e => by rw [h.snap e]).mono fun _ h s _ _ t => ⟨_, (h s trivial).choose_spec t⟩

theorem AreFibreIndependent.rules [Countable ι] [Countable 𝒯] {Φ} (h : AreFibreIndependent D S d Φ) (supply : IsDenseProfileMonoid 𝒯) (good : ∀ J, B.prime J ∉ S) (H : Place F → Polynomial ℂ) :
    ∀ᶠ T in theories P d, ∀ ⦃a χ M⦄, T.IsTest (fun _ => True) a χ → (∀ J, D.IsThick T M J) → letI t s J ψ := Φ (B.prime J) s T χ (D.box T M J ψ)
      B.IsLocal S .univ 𝒯 (1 / 16) t ∧ ∀ 𝔭 ∉ S, SatisfiesRecurrence₂ D d 𝔭 (Φ 𝔭) (H 𝔭) → B.SatisfiesHeckeRecurrence .univ 𝒯 (1 / 16) t 𝔭 (H 𝔭) := by
  have same (J J') (ψ : 𝒯) := eventually_forall_of_round_congr (fun s w => eventually_forall_of_round_congr (fun s' w' => h.same (s := s) (s' := s') (good J) (good J') ψ.2 w w')
    fun _ _ e => by rw [h.snap e]) fun _ _ e => by rw [h.snap e]
  have bound (𝔭) := eventually_imp_distrib_left.2 (h.bound (𝔭 := 𝔭))
  have recurs (𝔭) := eventually_imp_distrib_left.2 (@id (SatisfiesRecurrence₂ D d 𝔭 (Φ 𝔭) (H 𝔭)))
  simp only [← eventually_countable_forall] at same bound recurs
  filter_upwards [same, bound, recurs, eventually_summands, eventually_theories_of_rich (eventually_countable_forall.2 D.same_degree),
    eventually_theories_of_rich (D.isLocal (r := 1 / 16) (S := S) supply Set.countable_univ (fun J _ _ d => ⟨J, trivial, rfl, d⟩) (by simp)),
    eventually_theories_of_rich (D.relates (i := id) (r := 1 / 16) supply Set.countable_univ), eventually_theories_of_rich (eventually_countable_forall.2 fun J => Space.eventually_div (D.fibre_div J)),
    eventually_theories_of_rich (eventually_countable_forall.2 fun ψ : 𝒯 => Space.eventually_div (D.band_mem_div ψ.2))] with T same bound recurs ⟨ρ, sum⟩ deg loc rel fibre band a χ M test thick
  have t (𝔭) : T.IsTest (T.LiesOn (D.special 𝔭)) a χ := test.mono (by simp)
  refine ⟨loc (t := fun 𝔭 s => Φ 𝔭 s T χ) sum ⟨fun J _ s => bound _ (good J) s (t _), fun J _ J' _ ψ m s s' w w' M => ?_⟩ M fun J _ => thick J, fun 𝔭 o r => ?_⟩
  · have e : T.Eff (D.band ψ) := ⟨band ⟨ψ, m⟩, D.bandFunctionNonneg m⟩
    simp only [Base.box, T.cone_comm e ⟨fibre _, D.fibre_nonneg _⟩]
    exact same J J' ⟨ψ, m⟩ s w s' w' (t _) (t _) (fun M _ => (deg J thick_top test trivial).trans (deg J' thick_top test trivial).symm) _ (liesOn_cone e M)
  have key (L : ℂ →L[ℝ] ℝ) := eventually_nulls (D := D) (𝔭 := 𝔭) (t := ∑ j ∈ (H 𝔭).support, L ((H 𝔭).coeff j) • fun s => Φ 𝔭 (s + j * Real.log (pnorm 𝔭)) T χ) fun Λ i => by
    have := congrArg L (recurs 𝔭 r (χ := fun _ => χ) (fun _ => ⟨_, t 𝔭⟩) i)
    simp only [pairing_apply, map_sum, map_zero, mul_comm ((H 𝔭).coeff _), ← Complex.real_smul, map_smul] at this ⊢
    simpa only [smul_eq_mul, mul_comm (L _)] using this
  obtain ⟨m, re, im, big⟩ := ((key Complex.reCLM).and ((key Complex.imCLM).and (eventually_gt_atTop (H 𝔭).natDegree))).exists
  replace big := Polynomial.supp_subset_range big
  refine ⟨range m, big, fun L => rel (T' := T) (ρ := id) (t := fun 𝔭 s => Φ 𝔭 s T χ)
    ⟨fun _ => ⟨id, fun e _ _ => e, fun _ => id, fun _ _ => rfl⟩, fun _ _ _ _ => id, fun _ _ _ _ _ => rfl, fun _ => ⟨1, by simp⟩, ⟨a, test⟩, ⟨a, test⟩, fun _ => rfl⟩ sum
    (fun s => bound 𝔭 o s (t 𝔭)) (fun s => mem_nulls.1 ?_) M fun J _ => thick J⟩
  convert add_mem (Submodule.smul_mem _ (L 1) (re s)) (Submodule.smul_mem _ (L .I) (im s)) using 1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_sum, ← sum_add_distrib, smul_smul, ← add_smul]
  refine (sum_subset big (by simp +contextual)).symm.trans (sum_congr rfl fun j _ => congrArg (· • _) ?_)
  nth_rw 1 [show (H 𝔭).coeff j = ((H 𝔭).coeff j).re • 1 + ((H 𝔭).coeff j).im • .I by simp]
  simp [-Complex.real_smul, mul_comm]

end

variable {n N d : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [NeZero d] {P ι : Type} [Divisors P] {Y : GaussianFoundations.Flow} {B : Boxes (Fld n) Y ι}
  {𝒯 : AddSubmonoid (Y → ℝ)} {D : Base B (total P) 𝒯} {S : Finset (Place (Fld n))} {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {pr : P → Pair n} {𝔭 : Place (Fld n)}

variable (N φ) in
def factorTestProduct (l : List ((P → Pair n) × ℂ)) (Z : P → ℝ) (s : ℝ) : Operator P := fun T χ => l.foldr (fun x => test x.1 T (weightAt N (x.2 • φ) 1 s) Z) χ

variable (N D S pr) in
structure IsFactor : Prop where
  family : Infinity.True.IsFamily pr
  liesOver : D.LiesOver N (sharp pr) S pr
  special (𝔭 : Place (Fld n)) : D.special 𝔭 = special pr 𝔭

open scoped Matrix.Norms.Operator Classical in
omit [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] in
theorem tame_smul (t : Cusp.IsTame N φ) (a : ℂ) : Cusp.IsTame N (a • φ) :=
  ⟨fun γ g => congrArg (a * ·) (t.1 γ g), fun h m g => congrArg (a * ·) (t.2 h m g), fun g => (t.3 g).comp (lipschitzWith_smul a).locallyLipschitz, 
    fun k => let ⟨C, l⟩ := t.4 k; ⟨‖a‖ * C, fun g => by grw [Pi.smul_apply, norm_smul, mul_left_comm, l]⟩⟩

omit [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] in
theorem satake_smul {α} (h : RamanujanBound.Statement.HasSatake 𝔭 φ α) (a : ℂ) : RamanujanBound.Statement.HasSatake 𝔭 (a • φ) α :=
  ⟨fun k m g => congrArg (a * ·) (h.1 k m g), fun ϖ v j x y g => by simp only [Pi.smul_apply, smul_eq_mul, ← mul_finsum_mem, h.2 ϖ v j x y g]; ring⟩

variable [IsGauss (Fld n)] (tame : Cusp.IsTame N φ)

theorem IsFactor.isSpecial (h : IsFactor N D S pr) (good : 𝔭 ∉ S) : IsSpecial (D.special 𝔭) N pr := by
  obtain ⟨G, rfl⟩ := h.liesOver.good 𝔭 good
  exact h.special _ ▸ Fibres.isSpecial h.1 h.liesOver.places.two G.not_mem

variable (pr) in
def IsNarrow (Z U : P → ℝ) (s : ℝ) : Prop :=
  ∃ C, ∀ p σ, 0 < Z p → |σ + s| ≤ 1 / 2 → 0 < graph (pr p).det σ → 0 < U p → U p ≤ C * graph (pr p).det σ ∧ |σ + s| ≤ 1 / 16

theorem round_sub_self_bounds (s) : -(1 / 16) ≤ snap s - s ∧ snap s - s ≤ 1 / 16 := abs_le.1 (exists_countable_rounding.choose_spec.2.1 s)

omit [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [IsGauss (Fld n)] [HasField n] in
theorem plateau_eq {σ s : ℝ} (h : |σ + s| ≤ 1 / 16) : plateau (σ + snap s) = 1 :=
  have : |σ + snap s| ≤ 1 / 8 := abs_le.2 (by constructor <;> linarith [round_sub_self_bounds s, abs_le.1 h])
  (congrArg _ (min_eq_left (by linarith))).trans (max_eq_right zero_le_one)

omit [NeZero n] [IsGauss (Fld n)] [Divisors P] in
theorem IsNarrow.isOwn {Z U s} (h : IsNarrow pr Z U s) : IsOwn Z U pr (-snap s) := by
  obtain ⟨C, l⟩ := h
  refine ⟨⌈C⌉₊, fun p σ z near g => (le_or_gt (U p) 0).elim (·.trans (by positivity)) fun u => ?_⟩
  grw [(l p σ z (abs_le.2 (by constructor <;> linarith [round_sub_self_bounds s, abs_le.1 near])) g u).1, ← Nat.le_ceil]

omit [NeZero N] in
theorem IsFactor.isNarrow (h : IsFactor N D S pr) {ψ s} (m : ψ ∈ 𝒯) (w : Window (1 / 16) s ψ) (𝔭) : IsNarrow pr (D.special 𝔭) (D.band ψ) s :=
  (h.liesOver.band_le_mul_graph m w).imp fun _ l p σ z near g u => (l.2 ⟨p, (isNode_special h.1 𝔭).mem p (h.special 𝔭 ▸ z)⟩ σ near g u).imp_right (· s w)

include tame

theorem IsFactor.areFibreIndependent_test (h : IsFactor N D S pr) (supply : IsDenseProfileMonoid 𝒯) : AreFibreIndependent D S d fun 𝔭 s T => test pr T (weightAt N φ 1 s) (D.special 𝔭) where
  snap e _ := by simp only [weightAt, e]
  isLocal o s := (h.isSpecial o).isLocal (isShort_weightAt tame 1 s)
  same {J J' ψ s s'} o o' m w w' := by
    have cross (J) : Crosses (D.special (B.prime J)) (D.band ψ) (D.fibre J) := ⟨D.fibre_div J, D.fibre_nonneg J, D.meet supply J m⟩
    have eq {s s'} (w : Window (1 / 16) s ψ) (w' : Window (1 / 16) s' ψ) (p z) (x : 0 < D.special (B.prime J') p) (y : 0 < D.band ψ p) (g : 0 < graph (pr p).det (spot z))
        (ne : weightAt N φ 1 s z ≠ 0) : weightAt N φ 1 s z = weightAt N φ 1 s' z := by
      have l := ((h.liesOver.band_le_mul_graph m w).choose_spec.2 ⟨p, (h.isSpecial o').1.mem p x⟩ _
        (abs_le.2 (by constructor <;> linarith [round_sub_self_bounds s, abs_le.1 (weightAt_near ne)])) g y).2
      simp only [weightAt, Cusp.weight, plateau_eq (l s w), plateau_eq (l s' w')]
    filter_upwards [(h.isSpecial o).same (isShort_weightAt tame 1 s) (D.band_mem_div m) (cross J) (h.isNarrow m w _).isOwn (h.isSpecial o') (cross J') (h.isNarrow m w _).isOwn,
      (cross J').eventually (D.band_mem_div m), (h.isSpecial o').congr_weight (isShort_weightAt tame 1 s) (isShort_weightAt tame 1 s') (D.band_mem_div m) fun p z x y g => by
        have := eq w w' p z x y g; have := eq w' w p z x y g; grind only] with T same ⟨e, on⟩ congr _ _ χ χ' t t' k M x
    exact (same t t' k M x).trans (congr t' _ (on M x) ((thick_liesOn _).cone e x))

theorem areFibreIndependent_factorTestProduct {l : List ((P → Pair n) × ℂ)} (h : ∀ x ∈ l, IsFactor N D S x.1) (supply : IsDenseProfileMonoid 𝒯) : AreFibreIndependent D S d fun 𝔭 => factorTestProduct N φ l (D.special 𝔭) := by
  induction l with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => isLocal_id, fun _ _ _ _ _ => .of_forall fun _ _ _ _ _ _ _ => id⟩
  | cons pr l i =>
    obtain ⟨a, b⟩ := (List.forall_mem_cons.1 h).imp (·.areFibreIndependent_test (d := d) (tame_smul tame pr.2) supply) i
    exact ⟨fun e 𝔭 => congr(fun T χ => $(a.snap e 𝔭) T ($(b.snap e 𝔭) T χ)), fun o s => (a.isLocal o s).comp (b.isLocal o s) (D.special_div _),
      fun o o' m w w' => (a.same o o' m w w').comp (b.same o o' m w w') (b.isLocal o _) (b.isLocal o' _)⟩

variable [Countable 𝒯] {α : Fin (frank n) → ℂ} (good : 𝔭 ∉ S) (satake : RamanujanBound.Statement.HasSatake 𝔭 φ α)
include good satake

theorem IsFactor.recurs (h : IsFactor N D S pr) : SatisfiesRecurrence₂ D d 𝔭 (fun s T => test pr T (weightAt N φ 1 s) (D.special 𝔭)) (poly (roots α)) := by
  have sp := h.isSpecial good
  refine .of_dvd (h := heckePoly α) (sp.1.of_inner ?_) (Dvd.intro_left (.X - 1) (by simp [poly, roots, heckePoly, Polynomial.map_prod, List.prod_ofFn]))
  obtain ⟨G, rfl⟩ := h.liesOver.good 𝔭 good
  have w (s) := (isShort_weightAt tame 1 s).rapid sp.charts
  filter_upwards [eventually_inner_of_rich (h.liesOver.decomposes tame G satake sp.charts), inner_decomposes D G.v,
    eventually_forall_of_round_congr (q := fun _ => True) (fun s _ => sp.inner_test (d := d) (w s).1 (w s).2) fun _ _ e => by simp only [weightAt, e]] with I dec out eq χ Λ test ignores
  have key (L : ℂ →L[ℝ] ℝ) := ignores (frank n + frank n + 1) (∑ j ∈ range (frank n + frank n + 1), L ((heckePoly α).coeff j) • fun s =>
    Fibres.test pr I.S (weightAt N φ 1 (s + j * Real.log (pnorm G.v))) (D.special G.v) (χ s)) fun s => by
      rw [Finset.sum_apply]
      exact mem_nulls.2 (out (dec I.angles (I.isTest_iff.2 (test s).choose_spec) L s) fun j M => congrArg (L _ * ·) (eq _ trivial (test s).choose_spec M))
  rw [pairing_apply, sum_subset (Polynomial.supp_subset_range (Nat.lt_succ_of_le (natDegree_heckePoly α))) (by simp +contextual)]
  exact Complex.ext (by simpa using key Complex.reCLM) (by simpa using key Complex.imCLM)

theorem recurs {l : List ((P → Pair n) × ℂ)} (h : ∀ x ∈ l, IsFactor N D S x.1) (supply : IsDenseProfileMonoid 𝒯) :
    SatisfiesRecurrence₂ D d 𝔭 (factorTestProduct N φ l (D.special 𝔭)) (poly (powers α l.length)) := by
  induction l with
  | nil =>
    refine .of_forall fun _ _ _ _ _ => ?_
    rw [show poly (powers α [].length) = .monomial 1 1 - .monomial 0 1 by simp [poly, powers, Polynomial.monomial_one_one_eq_X], map_sub, pairing_monomial, pairing_monomial]
    exact sub_self _
  | cons pr l i =>
    obtain ⟨h, k⟩ := List.forall_mem_cons.1 h
    have b := areFibreIndependent_factorTestProduct (d := d) tame k supply
    filter_upwards [(h.recurs (tame_smul tame pr.2) good (satake_smul satake _)).shift, (i k).shift, (h.areFibreIndependent_test (tame_smul tame pr.2) supply).bound good, b.bound good,
      eventually_forall_of_round_congr (q := fun _ => True) (fun s _ => eventually_forall_of_round_congr (q := fun _ => True) (fun s' _ => (h.isSpecial good).comm (isShort_weightAt (tame_smul tame pr.2) 1 s) (b.isLocal good s'))
        fun _ _ e => by rw [b.snap e]) fun _ _ e => by simp only [weightAt, e]] with T one two x y comm χ Λ t ignores
    refine pairing_times (u := fun i j => Λ fun s => test pr.1 T (weightAt N (pr.2 • φ) 1 (s + i * Real.log (pnorm 𝔭))) (D.special 𝔭)
      (factorTestProduct N φ l (D.special 𝔭) (s + j * Real.log (pnorm 𝔭)) T (χ s))) (fun a b => one (fun s => y _ (t s).choose_spec) ignores a) fun a b => ?_
    convert two (fun s => x (s + a * Real.log (pnorm 𝔭)) (t s).choose_spec) ignores b using 5 with j
    exact ignores.congr fun s => comm _ trivial _ trivial (t s).choose_spec

end FormsAsCovers.Summit.Fibres
