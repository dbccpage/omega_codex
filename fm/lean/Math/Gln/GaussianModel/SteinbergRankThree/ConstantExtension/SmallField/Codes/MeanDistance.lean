import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Codes.PrimeCongruences
import Gln.GaussianModel.Foundations.Fibres.Packings
import Gln.GaussianModel.Foundations.Galois.LinearAlgebra

noncomputable section
namespace SteinbergRankThree.Constants.Small.Codes
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Topology MeasureTheory

variable {ι κ α : Type} [Finite ι] [Finite κ]

theorem excess_tensor_eq_mul₂ {Ω : Lin} [Tensor Ω] {S} {A B : Ω.Sub ι} {A' B' : Ω.Sub κ} (a : On S A) (b : On S B) (a' : On Sᶜ A') (b' : On Sᶜ B') :
    exc (A.tens A') (B.left κ ⊔ B'.right ι) = exc A B * exc A' B' := by
  have h : NearIndep 0 A B A' B' := fun X x X' x' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at x x'
    rw [Tensor.rk_tens (S := S) (by rcases x with rfl | rfl | rfl | rfl <;> in_class) (by rcases x' with rfl | rfl | rfl | rfl <;> in_class)]; simp
  refine le_antisymm ?_ (by simpa using h.exc_mul_exc_le_exc_tens_add)
  have l : (A ⊓ B).tens A' ⊔ A.tens (A' ⊓ B') ≤ A.tens A' ⊓ (B.left κ ⊔ B'.right ι) := by simp only [tens, left_inf, right_inf]; order
  have e := rk_sup_add_inf ((A ⊓ B).tens A') (A.tens (A' ⊓ B'))
  have c := Class.inf _ a b; have c' := Class.inf _ a' b'
  rw [tens_inf_tens, inf_of_le_left (inf_le_left (a := A)), inf_left_idem, Tensor.rk_tens c c', Tensor.rk_tens c a', Tensor.rk_tens a c'] at e
  simp only [excess_eq_rank_sub_rank_inf₂, Tensor.rk_tens a a']; linarith [rk_mono l]

variable {L L' : Lin} [World L] [World L'] {M : SubField L} {X Y : L.Sub ι}

structure AnyPoint (M : SubField L) where
  {Ω : Lin}
  [tensor : Tensor Ω]
  val : GaussianFoundations.PPoint (M ⊓ constants L).toClass M.toClass Ω

attribute [instance] AnyPoint.tensor

def Test (f : AnyPoint M → ℝ) : Prop := ∃ (ι : Type) (_ : Finite ι) (X Y : L.Sub ι), M X ∧ M Y ∧ Bdl X ∧ Bdl Y ∧ 0 < rk X ∧
  ∀ x : AnyPoint M, exc (x.val X) (x.val Y) = rk X * f x

namespace Test
variable {f g : AnyPoint M → ℝ}

theorem one : Test (1 : AnyPoint M → ℝ) := ⟨Unit, inferInstance, ⊤, ⊥, by simp [exc]⟩

theorem zero : Test (0 : AnyPoint M → ℝ) := ⟨Unit, inferInstance, ⊤, ⊤, by simp⟩

theorem of_excess₂ (x : M X) (y : M Y) (a : Bdl X) (b : Bdl Y) (p : 0 < rk X) : Test fun x : AnyPoint M => exc (x.val X) (x.val Y) / rk X :=
  ⟨ι, ‹_›, X, Y, x, y, a, b, p, fun _ => (mul_div_cancel₀ _ p.ne').symm⟩

theorem mem (h : Test f) (x) : f x ∈ Set.Icc 0 1 := by
  obtain ⟨ι, _, X, Y, m, -, -, -, p, e⟩ := h
  have n := exc_nonneg (x.val X) (x.val Y)
  have l := excess_eq_rank_sub_rank_inf₂ (x.val X) (x.val Y)
  rw [e] at n l; rw [x.val.rk_eq m] at l
  constructor <;> nlinarith [rk_nonneg (x.val X ⊓ x.val Y)]

theorem mul (h : Test f) (k : Test g) : Test (f * g) ∧ Test (1 - (1 - f) * (1 - g)) := by
  obtain ⟨ι, _, X, Y, x, y, bx, by', p, e⟩ := h
  obtain ⟨S, κ, _, A, B, a, b, ba, bb, q, e', ox, oy, oa, ob⟩ : ∃ (S : _) (κ : Type) (_ : Finite κ) (A B : L.Sub κ), M A ∧ M B ∧ Bdl A ∧ Bdl B ∧ 0 < rk A ∧
      (∀ x : AnyPoint M, exc (x.val A) (x.val B) = rk A * g x) ∧ On S X ∧ On S Y ∧ On Sᶜ A ∧ On Sᶜ B := by
    obtain ⟨κ, _, A, B, a, b, ba, bb, q, e⟩ := k
    obtain ⟨S, c, ox, oy, oa, ob⟩ := Site.exists_large ((eventually_on X).and ((eventually_on Y).and ((eventually_on A).and (eventually_on B))))
    obtain ⟨π, d⟩ := Site.exists_disjoint c c
    exact ⟨S, κ, ‹_›, perm π A, perm π B, M.perm_mem π a, M.perm_mem π b, Invariant.bdl_perm π ba, Invariant.bdl_perm π bb, by simpa,
      fun x => by simp [x.val.map_perm π a, x.val.map_perm π b, e], ox, oy, On.compl (On.image oa π) d, On.compl (On.image ob π) d⟩
  have r := Tensor.rk_tens ox oa
  refine ⟨⟨_, inferInstance, X.tens A, Y.left κ ⊔ B.right ι, by in_class, by in_class, by in_class, by in_class, r ▸ mul_pos p q, fun v => ?_⟩,
    _, inferInstance, X.tens A, Y.tens B, by in_class, by in_class, by in_class, by in_class, r ▸ mul_pos p q, fun v => ?_⟩
  · rw [v.val.map_tens x a ⟨S, ox, oa⟩, v.val.map_left_sup_right y b ⟨S, oy, ob⟩,
      excess_tensor_eq_mul₂ (v.val.on x ox) (v.val.on y oy) (v.val.on a oa) (v.val.on b ob), e, e', r, Pi.mul_apply]; ring
  specialize e v; specialize e' v
  rw [excess_eq_rank_sub_rank_inf₂, sub_eq_iff_comm, v.val.rk_eq ‹_›] at e e'
  rw [excess_eq_rank_sub_rank_inf₂, v.val.rk_eq (M.tens x a), v.val.map_tens x a ⟨S, ox, oa⟩, v.val.map_tens y b ⟨S, oy, ob⟩, tens_inf_tens,
    Tensor.rk_tens (Class.inf _ (v.val.on x ox) (v.val.on y oy)) (Class.inf _ (v.val.on a oa) (v.val.on b ob)), ← e, ← e', r]
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.one_apply]; ring

theorem prod {f : α → AnyPoint M → ℝ} (h : ∀ a, Test (f a)) (s : Finset α) : Test (∏ a ∈ s, f a) :=
  Finset.prod_induction _ _ (fun _ _ a b => (a.mul b).1) one fun a _ => h a

theorem one_sub_pow_one_sub_pow (h : Test f) (k m : ℕ) : Test (1 - (1 - f ^ k) ^ m) := by
  induction m with
  | zero => simpa using zero
  | succ m i => simpa [pow_succ] using (i.mul (prod (fun _ => h) (.range k))).2

theorem exists_dist (h : Test f) (packings : (M ⊓ constants L).HasPackings) :
    ∃ c > 0, ∃ X Y : L.Sub Unit, M X ∧ M Y ∧ Bdl X ∧ Bdl Y ∧ ∀ x : AnyPoint M, dist (x.val X) (x.val Y) = c * f x := by
  obtain ⟨ι, _, X, Y, x, y, a, b, p, e⟩ := h
  have pos : 0 < Nat.card ι := mod_cast p.trans_le (rk_le_card X)
  have := (Nat.card_pos_iff.1 pos).1
  let s : Mat (ι ⊕ ι) (ι ⊕ ι) := .pair .fst (.fst - .snd)
  have inv {Ω : Lin} (P : Ω.Sub (ι ⊕ ι)) : (P.comap s).comap s = P := by
    ext v; simp only [Lin.Sub.mem_comap]; convert Iff.rfl; ext (i | i) <;> simp [s]
  let P := X.prod Y
  have m : M P := M.prod x y
  have n : M (P.comap s) := M.comap m
  obtain ⟨Φ, pk, c, i, i'⟩ : ∃ Φ : L.Sub ((ι ⊕ ι) ⊕ Unit), IsPacking Φ ∧ (M ⊓ constants L) Φ ∧ Indep P Φ ∧ Indep (P.comap s) Φ := by
    obtain ⟨Φ, pk, c⟩ := packings (ι ⊕ ι)
    obtain ⟨π, S, o, o'⟩ := exists_indep P Φ
    exact ⟨_, pk.perm π, (M ⊓ constants L).perm_mem π c, ⟨S, o, o'⟩, S, Class.comap _ o, o'⟩
  have k (C : Class L) (a : C Φ) (b : C P) : C (pack Φ P) ∧ C (pack Φ (P.comap s)) := by constructor <;> rw [pack] <;> in_class
  obtain ⟨⟨k₁, k₂⟩, k₃, k₄⟩ := And.intro (k M.toClass c.1 m) (k Bdl c.2.1 (Bdl.prod a b))
  refine ⟨2 * rk X / Nat.card (ι ⊕ ι), by rw [Nat.card_sum]; positivity, pack Φ P, pack Φ (P.comap s), k₁, k₂, k₃, k₄, fun v => ?_⟩
  have shear : v.val (P.comap s) = (v.val P).comap s := (v.val.comap_le s m).antisymm <| by
    simpa only [inv] using (gc s).monotone_u (v.val.comap_le s n)
  have le {Ω : Lin} [Tensor Ω] (P : Ω.Sub (ι ⊕ ι)) : rk (P.comap s) ≤ rk P := (rk_mono <| by
    simpa only [inv] using (gc s).monotone_u ((gc s).le_u_l P)).trans (rk_map_le s P)
  have r : rk ((v.val P).comap s) = rk (v.val P) := (le _).antisymm (by simpa only [inv] using le ((v.val P).comap s))
  have meet {Ω : Lin} (X Y : Ω.Sub ι) : X.prod Y ⊓ (X.prod Y).comap s = (X ⊓ Y).prod Y := by
    ext w
    have e : Mat.fst.app (s.app w) = Mat.fst.app w ∧ Mat.snd.app (s.app w) = Mat.fst.app w - Mat.snd.app w := by constructor <;> ext <;> simp [s]
    simp only [Lin.Sub.prod, mem_inf, Lin.Sub.mem_comap, e]
    exact ⟨fun ⟨⟨a, b⟩, _, c⟩ => ⟨⟨a, by simpa only [sub_add_cancel] using add_mem c b⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ => ⟨⟨a, b⟩, a, sub_mem c b⟩⟩
  rw [v.val.map_pack c pk m i, v.val.map_pack c pk n i', (v.val.isPacking c pk).dist_pack (v.val.indep m c.1 i) (v.val.indep n c.1 i'), shear,
    dist_eq_two_mul_excess, r, excess_eq_rank_sub_rank_inf₂, v.val.map_prod x y, meet, rk_prod, rk_prod, div_mul_eq_mul_div, mul_assoc, ← e, excess_eq_rank_sub_rank_inf₂]
  ring

end Test

theorem tendsto_zero {t : ℝ} {m : ℕ} (h : t ∈ Set.Icc 0 1) (l : m * t < 1) : Tendsto (fun k => 1 - (1 - t ^ k) ^ m ^ k) atTop (𝓝 0) := by
  have b k := pow_le_one₀ (n := k) h.1 h.2
  refine squeeze_zero (fun k => sub_nonneg.2 (pow_le_one₀ (sub_nonneg.2 (b k)) (sub_le_self _ (pow_nonneg h.1 k)))) (fun k => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg m.cast_nonneg h.1) l)
  have := one_add_mul_sub_le_pow (a := 1 - t ^ k) (by linarith [b k]) (m ^ k)
  rw [mul_pow]; push_cast at this; linarith

theorem tendsto_one {t : ℝ} {m : ℕ} (h : t ∈ Set.Icc 0 1) (l : 1 < m * t) : Tendsto (fun k => 1 - (1 - t ^ k) ^ m ^ k) atTop (𝓝 1) := by
  have b k := sub_nonneg.2 (pow_le_one₀ (n := k) h.1 h.2)
  suffices Tendsto (fun k => (1 - t ^ k) ^ m ^ k) atTop (𝓝 0) by simpa using this.const_sub 1
  refine squeeze_zero (fun k => pow_nonneg (b k) _) (fun k => (pow_le_pow_left₀ (b k) (Real.one_sub_le_exp_neg _) _).trans_eq ?_)
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_pow_atTop_atTop_of_one_lt l))
  simp [← Real.exp_nat_mul, mul_pow]

variable [Sheaves L'] [Places L'] {j : PartialFieldEmb M L'} (const : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, M X → Neutral X → Neutral (j X)) {f : AnyPoint M → ℝ}

def AnyPoint.place (v : L'.Place) : AnyPoint M :=
  ⟨GaussianFoundations.PPoint.comp (C' := Neutral) (P' := ⊤) ⟨fun X => Places.val v X, le_top, by simp, fun _ _ => (Places.val v).le_comap, fun g _ _ => val_perm v g _,
    fun f _ => val_map v f⟩ (.ofPEmb j.toPartialRankEmbedding (fun _ _ _ h => h.1) j.map_perm) (fun _ _ _ h => const h.1 h.2) fun _ _ _ _ => trivial⟩

theorem Test.measurable (h : Test f) : Measurable fun v => f (.place const v) := by
  obtain ⟨ι, _, X, Y, -, -, -, -, p, e⟩ := h
  exact (((continuous_exc_val_val (j X) (j Y)).div_const (rk X)).congr fun v => div_eq_of_eq_mul p.ne' ((e (.place const v)).trans (mul_comm ..))).measurable

theorem Test.norm_le (h : Test f) (x) : ‖f x‖ ≤ 1 := (Real.norm_of_nonneg (h.mem x).1).trans_le (h.mem x).2

theorem Test.integrable (h : Test f) (μ : Measure L'.Place) [IsFiniteMeasure μ] : Integrable (fun v => f (.place const v)) μ :=
  .of_bound (h.measurable const).aestronglyMeasurable 1 (.of_forall fun _ => h.norm_le _)

theorem tendsto_setIntegral {f : ℕ → AnyPoint M → ℝ} (h : ∀ k, Test (f k)) (μ : Measure L'.Place) [IsFiniteMeasure μ] {E c} (m : MeasurableSet E)
    (t : ∀ v ∈ E, Tendsto (f · (.place const v)) atTop (𝓝 c)) : Tendsto (fun k => ∫ v in E, f k (.place const v) ∂μ) atTop (𝓝 (μ.real E * c)) := by
  simpa using tendsto_integral_of_dominated_convergence (μ := μ.restrict E) (f := fun _ => c) (fun _ => 1) (fun k => ((h k).measurable const).aestronglyMeasurable)
    (integrable_const _) (fun k => .of_forall fun _ => (h k).norm_le _) (ae_restrict_of_forall_mem m t)

theorem const_id ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄ (_ : M X) (n : Neutral X) : Neutral ((SitedFieldEmbedding.id L).toPartialFieldEmb M X) := n

variable [Sheaves L] [Places L]

abbrev AnyPoint.old (v : L.Place) : AnyPoint M := .place const_id v

variable {D : PrimeDivisors L Nat.Primes} {D' : PrimeDivisors L' Nat.Primes} {p : Nat.Primes} (packings : (M ⊓ constants L).HasPackings)
  (carries : Carries j (D.div p) (D'.div p))
include packings carries

theorem Test.mean_le (h : Test f) : ∫ v, f (.place const v) ∂placesOver D' p ≤ 2 * ∫ v, f (.old v) ∂placesOver D p := by
  obtain ⟨c, pos, X, Y, x, y, a, b, e⟩ := h.exists_dist packings
  have two : Tendsto (2 * ·) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by simpa using TendstoNhdsWithinIoi.const_mul two_pos (tendsto_id (x := 𝓝[>] (0 : ℝ)))
  have := le_of_tendsto_of_tendsto (tendsto_distAt (D'.div_nonneg p) (j X) (j Y)) (((tendsto_distAt (D.div_nonneg p) X Y).comp two).const_mul 2)
    (eventually_nhdsWithin_of_forall fun t q => by simpa [PrimeDivisors.divisorDegree_div] using carries.distAt_le (D.divisorDegree_div p) (D'.divisorDegree_div p) x y a b q)
  refine le_of_mul_le_mul_left ?_ pos
  rw [mul_left_comm, ← integral_const_mul, ← integral_const_mul c]
  simp only [← e, integral_placesOver]; exact this

theorem measure_le {f : α → AnyPoint M → ℝ} (h : ∀ a, Test (f a)) (s : Finset α) (m : ℕ) :
    placesOver D' p {v | ∀ a ∈ s, 1 < m * f a (.place const v)} ≤ 2 * placesOver D p {v | ∀ a ∈ s, 1 ≤ m * f a (.old v)} := by
  have t k := Test.prod (fun a => (h a).one_sub_pow_one_sub_pow k (m ^ k)) s
  have e' : MeasurableSet {v | ∀ a ∈ s, 1 < m * f a (.place const v)} := by
    simpa [Set.iInter_ofPred] using s.measurableSet_biInter fun a _ => measurableSet_lt (measurable_const (a := 1)) (((h a).measurable const).const_mul m)
  have e : MeasurableSet {v | ∀ a ∈ s, 1 ≤ m * f a (.old v)} := by
    simpa [Set.iInter_ofPred] using s.measurableSet_biInter fun a _ =>
      measurableSet_le (measurable_const (a := 1)) (Measurable.const_mul (f := fun v => f a (.old v)) ((h a).measurable _) m)
  have new := tendsto_setIntegral const t (placesOver D' p) (c := 1) e' fun v k => by
    simpa using tendsto_finsetProd s fun a n => tendsto_one ((h a).mem _) (k a n)
  have old := tendsto_setIntegral const_id t (placesOver D p) (c := 0) e.compl fun v k => by
    classical
    obtain ⟨a, n, l⟩ : ∃ a ∈ s, m * f a (.old v) < 1 := by simpa using k
    refine squeeze_zero (fun k => ((t k).mem _).1) (fun k => ?_) (tendsto_zero ((h a).mem _) l)
    rw [← Finset.mul_prod_erase _ _ n]
    exact mul_le_of_le_one_right (((h a).one_sub_pow_one_sub_pow ..).mem _).1 ((Test.prod (fun a => (h a).one_sub_pow_one_sub_pow ..) _).mem _).2
  have := le_of_tendsto_of_tendsto' new ((old.const_add ((placesOver D p).real {v | ∀ a ∈ s, 1 ≤ m * f a (.old v)})).const_mul 2) fun k => by
    refine (setIntegral_le_integral ((t k).integrable ..) (.of_forall fun _ => ((t k).mem _).1)).trans (((t k).mean_le const packings carries).trans ?_)
    rw [← integral_add_compl e ((t k).integrable ..)]
    gcongr
    simpa using integral_mono ((t k).integrable ..) (integrable_const (μ := (placesOver D p).restrict {v | ∀ a ∈ s, 1 ≤ m * f a (.old v)}) (1 : ℝ))
      fun v => ((t k).mem (.old v)).2
  exact (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).1 (by simpa [Measure.real] using this)

end SteinbergRankThree.Constants.Small.Codes
