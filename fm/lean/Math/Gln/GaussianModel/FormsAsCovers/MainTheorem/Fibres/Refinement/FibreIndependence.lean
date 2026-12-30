import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.ProductRecurrence

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves FormsAsCovers.Period NumberField Filter Finset
open Grand (HasField Fld frank)
open Grand.Limit (Divisors)
open FormsAsCovers.Graph (Pair graph IsGauss)
open FormsAsCovers.Near.Copy (whole)
open GaussianFoundations.Ideles (Place pnorm)

variable {P : Type} {Z Z' U : P → ℝ} {d : ℕ} [NeZero d]

variable (Z Z' U) in
structure Pairs (T : Sheaves P) (ℛ : T.Ob → T.Ob → Prop) : Prop where
  left {X X' : T.Ob} : ℛ X X' → T.LiesOn Z X
  right {X X' : T.Ob} : ℛ X X' → T.LiesOn Z' X' ∧ T.LiesOn U X'
  twist {X X' : T.Ob} (u : P → ℝ) : ℛ X X' → ℛ (T.twist u X) (T.twist u X')
  cover {ι : Type} [Fintype ι] {F : ι → P → ℝ} {t t' : T.Ob → ℝ} : (∀ i, T.Eff (F i)) → U ≤ ∑ i, F i → T.Additive (T.LiesOn Z) t → T.Additive (T.LiesOn Z') t' →
    (∀ i X X', ℛ X X' → T.LiesOn (F i) X → T.LiesOn (F i) X' → t X = t' X') → ∀ X X', ℛ X X' → t X = t' X'

theorem Pairs.act {T : Sheaves P} {ℛ χ χ' X X'} (h : Pairs Z Z' U T ℛ) (e : ∀ X X', ℛ X X' → χ X = χ' X') (x) (r : ℛ X X') : T.act x χ X = T.act x χ' X' := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y a b => simp [a, b]
  | single u c => simp [e _ _ (h.twist _ r)]

variable [Divisors P]

variable (Z Z' U d) in
def Agree (Φ Φ' : Operator P) : Prop := ∀ᶠ T in theories P d, ∀ ⦃ℛ a a' χ χ'⦄, Pairs Z Z' U T ℛ → T.IsTest (T.LiesOn Z) a χ → T.IsTest (T.LiesOn Z') a' χ' →
  (∀ X X', ℛ X X' → χ X = χ' X') → ∀ X X', ℛ X X' → Φ T χ X = Φ' T χ' X'

variable {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] {pr : P → Pair n} {f : Lattices n N → ℝ} {σ : ℝ}

section
variable (h : IsSpecial Z N pr) (w : IsShort f σ) (u : U ∈ (whole P).Div) (own : IsOwn Z U pr σ)
include h w u own

theorem term_eq_zero (K : Infinity.True.FiniteCharts N pr) (l) : ∀ᶠ m : ℕ in atTop, ∀ᶠ T in theories P d, ∀ ⦃a χ M⦄, T.IsTest (T.LiesOn Z) a χ → T.LiesOn Z M →
    T.LiesOn (U - (m : ℝ) • outer (K.patch (K.net.chart l))) M → term K T f Z χ l M = 0 := by
  obtain ⟨m₀, le⟩ := own
  filter_upwards [eventually_ge_atTop m₀] with m big
  have rest := sub_mem u (Submodule.smul_mem _ (m₀ : ℝ) (outer_div (K.patch (K.net.chart l))))
  have zero := far_vanishes (d := d) h.1 (h.admits K (w.rapid K).1 (w.rapid K).2 l).choose_spec (inf_div h.1.div rest) m₀.cast_nonneg fun p q e z => by
    rw [show K.atlas.weight _ _ ((K.patch _).label p) = _ from Atlas.weight_eq (K.net.part_smooth l (w.rapid K).1) e] at z
    have a := (K.of_core e (K.net.part_core l f z)).1
    have b : _ = graph (pr p).det (spot (K.point _ p)) - _ := (K.isChart _).main e
    rw [Tube.view_zParameter, h.fibre.level p (lt_min_iff.1 q).1] at a
    have := le p (spot (K.point (K.net.chart l) p)) (lt_min_iff.1 q).1 (w.2 (right_ne_zero_of_mul z)) (((pr p).chain.fibreWeight_nonneg N).trans_lt (h.fibre.lt_graph K e))
    refine inf_le_right.trans ?_
    dsimp
    grw [this, ← le_outer, a, b]; linarith
  filter_upwards [h.terms K w, zero, eventually_theories_of_rich (eventually_inf h.1.div rest)] with T ⟨_, _, k⟩ zero inf a χ M t x y
  exact zero t (k l t).1 _ x (inf _ x (y.mono fun p _ => sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.2 big) (outer_nonneg _ p)) _))

theorem agree (h' : IsSpecial Z' N pr) (own' : IsOwn Z' U pr σ) : Agree Z Z' U d (fun T => test pr T f Z) fun T => test pr T f Z' := by
  choose m zero using fun l => ((term_eq_zero (d := d) h w u own h.charts l).and (term_eq_zero (d := d) h' w u own' h.charts l)).exists
  let π (l) := h.charts.patch (h.charts.net.chart l)
  filter_upwards [h.terms h.charts w, h'.terms h.charts w, eventually_countable_forall.2 fun l => (zero l).1.and <| (zero l).2.and <| eventually_theories_of_rich <|
    (eventually_eff (sub_mem u (Submodule.smul_mem _ (m l : ℝ) (outer_div (π l))))).and <| eventually_all.2 fun x : _ × _ => eventually_div (up_div ((π l).piece x.1 x.2))]
    with T ⟨_, _, far⟩ ⟨_, _, far'⟩ k ℛ _ _ χ χ' p t t' e X X' r
  rw [h.test_eq, h'.test_eq]
  refine tsum_congr fun l => ?_
  obtain ⟨zero, zero', eff, div⟩ := k l
  replace far := (far l t).1; replace far' := (far' l t').1
  refine p.cover (F := fun x : Option (_ × _) => x.elim ((U - (m l : ℝ) • outer (π l)) ⊔ 0) fun x => (m l : ℝ) • up ((π l).piece x.1 x.2))
    (Option.rec eff fun x => ⟨Submodule.smul_mem _ _ (div x), smul_nonneg (m l).cast_nonneg (up_nonneg ((π l).piece_nonneg _ _))⟩) ?_ far.1 far'.1 ?_ X X' r
  · simp only [Fintype.sum_option, Option.elim, ← smul_sum]
    exact sub_le_iff_le_add.1 le_sup_left
  rintro (_ | i) X X' r x y
  · rw [Option.elim, liesOn_sup_zero] at x y
    exact (zero t (p.left r) x).trans (zero' t' (p.right r).1 y).symm
  · exact (far.cycle (p.left r) (x.of_smul)).trans ((p.act e _ r).trans (far'.cycle (p.right r).1 y.of_smul).symm)

end

variable {ι : Type} {Y : GaussianFoundations.Flow} {B : Boxes (Fld n) Y ι} {𝒯 : AddSubmonoid (Y → ℝ)} {D : Base B (total P) 𝒯} {S : Finset (Place (Fld n))}
  {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {𝔭 𝔮 : Place (Fld n)} {ψ : Y → ℝ} {s s' : ℝ} [IsGauss (Fld n)] (tame : Cusp.IsTame N φ) (o : 𝔭 ∉ S) (o' : 𝔮 ∉ S)
  (m : ψ ∈ 𝒯) (w : Window (1 / 16) s ψ) (w' : Window (1 / 16) s' ψ)
include tame o

theorem isLocal_tests_of_isFactor {l : List ((P → Pair n) × ℂ)} (h : ∀ x ∈ l, IsFactor N D S x.1) (s) : IsLocal (D.special 𝔭) d (factorTestProduct N φ l (D.special 𝔭) s) := by
  induction l with
  | nil => exact isLocal_id
  | cons x l ih =>
    rw [List.forall_mem_cons] at h
    exact ((h.1.isSpecial o).isLocal (isShort_weightAt (tame_smul tame _) 1 s)).comp (ih h.2) (h.1.isSpecial o).1.div

omit tame o in
theorem tests_eq_of_round_eq {l : List ((P → Pair n) × ℂ)} (e : snap s = snap s') : factorTestProduct N φ l Z s = factorTestProduct N φ l Z s' := by unfold factorTestProduct; simp only [weightAt, e]

theorem isTest_tests_of_isFactor {l : List ((P → Pair n) × ℂ)} (h : ∀ x ∈ l, IsFactor N D S x.1) : ∀ᶠ T in theories P d, ∀ s ⦃a χ⦄, T.IsTest (T.LiesOn (D.special 𝔭)) a χ →
    ∃ a, T.IsTest (T.LiesOn (D.special 𝔭)) a (factorTestProduct N φ l (D.special 𝔭) s T χ) :=
  (eventually_forall_of_round_congr (q := fun _ => True) (fun s _ => (isLocal_tests_of_isFactor (d := d) tame o h s).bound) fun _ _ e => by rw [tests_eq_of_round_eq e]).mono
    fun _ k s _ _ t => ⟨_, (k s trivial).choose_spec t⟩

theorem tests_recurrence_of_satake [Countable 𝒯] {α} (satake : RamanujanBound.Statement.HasSatake 𝔭 φ α) {l : List ((P → Pair n) × ℂ)} (h : ∀ x ∈ l, IsFactor N D S x.1) :
    SatisfiesRecurrence₂ D d 𝔭 (factorTestProduct N φ l (D.special 𝔭)) (poly (powers α l.length)) := by
  induction l with
  | nil =>
    refine .of_forall fun _ _ _ _ _ => ?_
    rw [show poly (powers α [].length) = .monomial 1 1 - .monomial 0 1 by simp [poly, powers, Polynomial.monomial_one_one_eq_X], map_sub, pairing_monomial, pairing_monomial]
    exact sub_self _
  | cons pr l i =>
    obtain ⟨h, k⟩ := List.forall_mem_cons.1 h
    filter_upwards [(h.recurs (tame_smul tame pr.2) o (satake_smul satake _)).shift, (i k).shift, isTest_tests_of_isFactor (l := [pr]) tame o (List.forall_mem_singleton.2 h), isTest_tests_of_isFactor tame o k,
      eventually_forall_of_round_congr (q := fun _ => True) (fun s _ => eventually_forall_of_round_congr (q := fun _ => True) (fun s' _ => (h.isSpecial o).comm (isShort_weightAt (tame_smul tame pr.2) 1 s) (isLocal_tests_of_isFactor (d := d) tame o k s'))
        fun _ _ e => by rw [tests_eq_of_round_eq e]) fun _ _ e => by simp only [weightAt, e]] with T one two x y comm χ Λ t ignores
    refine pairing_times (u := fun i j => Λ fun s => test pr.1 T (weightAt N (pr.2 • φ) 1 (s + i * Real.log (pnorm 𝔭))) (D.special 𝔭)
      (factorTestProduct N φ l (D.special 𝔭) (s + j * Real.log (pnorm 𝔭)) T (χ s))) (fun a b => one (fun s => y _ (t s).choose_spec) ignores a) fun a b => ?_
    convert two (fun s => x (s + a * Real.log (pnorm 𝔭)) (t s).choose_spec) ignores b using 5 with j
    exact ignores.congr fun s => comm _ trivial _ trivial (t s).choose_spec

include o' m w w'

theorem agree_one (h : IsFactor N D S pr) : Agree (D.special 𝔭) (D.special 𝔮) (D.band ψ) d (fun T => test pr T (weightAt N φ 1 s) (D.special 𝔭))
    fun T => test pr T (weightAt N φ 1 s') (D.special 𝔮) := by
  have eq {s s'} (w : Window (1 / 16) s ψ) (w' : Window (1 / 16) s' ψ) (p z) (x : 0 < D.special 𝔮 p) (y : 0 < D.band ψ p) (g : 0 < graph (pr p).det (spot z))
      (ne : weightAt N φ 1 s z ≠ 0) : weightAt N φ 1 s z = weightAt N φ 1 s' z := by
    have l := ((h.liesOver.band_le_mul_graph m w).choose_spec.2 ⟨p, (h.isSpecial o').1.mem p x⟩ _
      (abs_le.2 (by constructor <;> linarith [round_sub_self_bounds s, abs_le.1 (weightAt_near ne)])) g y).2
    simp only [weightAt, Cusp.weight, plateau_eq (l s w), plateau_eq (l s' w')]
  filter_upwards [agree (h.isSpecial o) (isShort_weightAt tame 1 s) (D.band_mem_div m) (h.isNarrow m w _).isOwn (h.isSpecial o') (h.isNarrow m w _).isOwn,
    (h.isSpecial o').congr_weight (isShort_weightAt tame 1 s) (isShort_weightAt tame 1 s') (D.band_mem_div m) fun p z x y g => by
      have := eq w w' p z x y g; have := eq w' w p z x y g; grind only] with T same congr ℛ _ _ χ χ' p t t' k X X' r
  exact (same p t t' k X X' r).trans (congr t' _ (p.right r).1 (p.right r).2)

theorem tests_agree_on_band {l : List ((P → Pair n) × ℂ)} (h : ∀ x ∈ l, IsFactor N D S x.1) :
    Agree (D.special 𝔭) (D.special 𝔮) (D.band ψ) d (factorTestProduct N φ l (D.special 𝔭) s) (factorTestProduct N φ l (D.special 𝔮) s') := by
  induction l with
  | nil => exact .of_forall fun _ _ _ _ _ _ _ _ _ e => e
  | cons x l ih =>
    rw [List.forall_mem_cons] at h
    filter_upwards [ih h.2, agree_one (d := d) (tame_smul tame x.2) o o' m w w' h.1, (isLocal_tests_of_isFactor (d := d) tame o h.2 s).bound,
      (isLocal_tests_of_isFactor (d := d) tame o' h.2 s').bound] with T ih one ⟨_, b⟩ ⟨_, b'⟩ ℛ _ _ χ χ' p t t' e
    exact one p (b t) (b' t') (ih p t t' e)

end FormsAsCovers.Summit.Fibres.Finer
