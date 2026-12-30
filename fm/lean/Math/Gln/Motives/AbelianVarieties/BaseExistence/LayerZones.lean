import Gln.Motives.AbelianVarieties.BaseExistence.ZonesOfMatrices
import Gln.Motives.AbelianVarieties.BaseExistence.Fibres
import Gln.Motives.AbelianVarieties.BaseExistence.InfinitePlaces
import Gln.Motives.AbelianVarieties.BaseExistence.Degree

noncomputable section
namespace AbelianMotives.BaseExistence₄
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.Motives.Fields NumberField MeasureTheory Filter Topology
open GaussianFoundations.Integers (Cover Realisation placesOver)
open Maass RankTwoForms.Planes ShtukaTheory.ModelOverPrimes
open ShtukaTheory (AlgebraicPrime)
open GaussianFoundations.Large (Same)
variable {τ : Scale} {L L' : Lin} [World L] [World L'] {W : AllFields τ L}

section Sums
open Finsupp (linearCombination)
variable {ι : Type} {P : ι → L.Div}

theorem exists_index [Nonempty ι] (n : ∀ s, 0 ≤ P s) (d : ∀ {s t}, s ≠ t → P s ⊓ P t = 0) (x) :
    ∃ s, ∀ C, (linearCombination ℝ P C).1 x = C s * (P s).1 x := by
  obtain ⟨s, h⟩ : ∃ s, ∀ t ≠ s, (P t).1 x = 0 := by
    by_cases h : ∃ s, (P s).1 x ≠ 0
    · obtain ⟨s, h⟩ := h
      exact ⟨s, fun t ne => (mul_eq_zero.1 (congrFun ((NumberFieldEmbedding.inf_eq_zero (n t) (n s)).1 (d ne)) x)).resolve_right h⟩
    · exact ⟨Classical.arbitrary _, fun t _ => by_contra fun k => h ⟨t, k⟩⟩
  refine ⟨s, fun C => ?_⟩
  induction C using Finsupp.induction_linear with
  | zero => simp
  | add _ _ a b => simp [a, b, add_mul]
  | single t c =>
    obtain rfl | ne := eq_or_ne t s
    · simp
    · simp [h t ne, ne]

theorem linearCombination_inf [Nonempty ι] (n : ∀ s, 0 ≤ P s) (d : ∀ {s t}, s ≠ t → P s ⊓ P t = 0) (C E : ι →₀ ℝ) :
    linearCombination ℝ P (C ⊓ E) = linearCombination ℝ P C ⊓ linearCombination ℝ P E := by
  refine Subtype.ext (funext fun x => ?_)
  obtain ⟨s, h⟩ := exists_index n d x
  change _ = min ((linearCombination ℝ P C).1 x) ((linearCombination ℝ P E).1 x)
  rw [h, h, h, ← min_mul_of_nonneg _ _ (n s x)]
  rfl

end Sums

variable {n : ℕ} {f g : AlgebraicPrime → ℝ}

theorem above_up (s : LayerPlace₂ n) : Above (up n s) s := below_eq_iff.1 (below_up s)

theorem lies_up (𝔭 : Ideles.Place (layer n)) : Lies (up n (.inr 𝔭)) 𝔭 := above_up (.inr 𝔭)

theorem up_inl_p (w : InfinitePlace (layer n)) : (up n (.inl w)).p = 0 := (above_up (.inl w)).1

def FiniteAt (n : ℕ) (f : AlgebraicPrime → ℝ) : Prop := (Function.support fun s => f (up n s)).Finite

theorem fin_of_simple (n) (h : AlgebraicPrime.Simple f) : FiniteAt n f := by
  obtain ⟨S, hS⟩ := h.supp
  exact (finite_up n S).subset fun s m => by_contra fun k => m (hS _ k)

theorem FiniteAt.map₂ (h : FiniteAt n f) (k : FiniteAt n g) (φ : ℝ → ℝ → ℝ) (z : φ 0 0 = 0) : FiniteAt n fun u => φ (f u) (g u) :=
  (Set.Finite.union h k).subset fun s m => by_contra fun c => m (by
    have a : f (up n s) = 0 := by_contra fun a => c (.inl a)
    have b : g (up n s) = 0 := by_contra fun b => c (.inr b)
    simp only [a, b, z])

open Classical in
def coef (n : ℕ) (f : AlgebraicPrime → ℝ) : LayerPlace₂ n →₀ ℝ := if h : FiniteAt n f then .ofSupportFinite _ h else 0

theorem coef_apply (h : FiniteAt n f) (s) : coef n f s = f (up n s) := by
  rw [coef, dite_eq_left h]; rfl

variable (W) in
def zone (V : InfinitePlace (layer n) → L.Div) : LayerPlace₂ n → L.Div
  | .inl w => V w
  | .inr 𝔭 => W.part (algebraMap (layer n) Qbar) (some 𝔭)

variable (W) in
def stage (V : InfinitePlace (layer n) → L.Div) (f : AlgebraicPrime → ℝ) : L.Div := Finsupp.linearCombination ℝ (zone W V) (coef n f)

variable {V : InfinitePlace (layer n) → L.Div}

theorem zone_nonneg (h : Parts W (algebraMap (layer n) Qbar) V) : ∀ s, 0 ≤ zone W V s
  | .inl w => h.nonneg w
  | .inr _ => W.part_nonneg _ _

theorem Parts.inf_part (h : Parts W (algebraMap (layer n) Qbar) V) (w 𝔭) : V w ⊓ W.part (algebraMap (layer n) Qbar) (some 𝔭) = 0 := by
  have l : V w ≤ W.part (algebraMap (layer n) Qbar) none := (h.le w).trans_eq (W.infty_eq _)
  exact le_antisymm ((inf_le_inf_right _ l).trans_eq (W.part_inf _ (by simp))) (le_inf (h.nonneg w) (W.part_nonneg _ _))

theorem zone_inf (h : Parts W (algebraMap (layer n) Qbar) V) : ∀ {s t}, s ≠ t → zone W V s ⊓ zone W V t = 0
  | .inl _, .inl _, ne => h.inf fun e => ne (congrArg _ e)
  | .inl w, .inr 𝔭, _ => h.inf_part w 𝔭
  | .inr 𝔭, .inl w, _ => (inf_comm _ _).trans (h.inf_part w 𝔭)
  | .inr _, .inr _, ne => W.part_inf _ fun e => ne (congrArg _ (Option.some.inj e))

theorem divisorDegree_zone (h : Parts W (algebraMap (layer n) Qbar) V) : ∀ s, ddeg (zone W V s) = s.degree / Module.finrank ℚ (layer n)
  | .inl w => h.degree_eq₂ w
  | .inr _ => W.divisorDegree_part_eq_weight_div_finrank _ _

theorem stage_add (a : FiniteAt n f) (b : FiniteAt n g) : stage W V (f + g) = stage W V f + stage W V g := by
  have e : coef n (f + g) = coef n f + coef n g := Finsupp.ext fun s => by
    rw [Finsupp.add_apply, coef_apply a, coef_apply b, coef_apply (f := f + g) (a.map₂ b (· + ·) (add_zero 0))]; rfl
  rw [stage, e, map_add]; rfl

theorem stage_smul (c : ℝ) (a : FiniteAt n f) : stage W V (c • f) = c • stage W V f := by
  have e : coef n (c • f) = c • coef n f := Finsupp.ext fun s => by
    rw [Finsupp.smul_apply, coef_apply a, coef_apply (f := c • f) (a.map₂ a (fun x _ => c * x) (mul_zero c))]; rfl
  rw [stage, e, map_smul]; rfl

theorem stage_inf (h : Parts W (algebraMap (layer n) Qbar) V) (a : FiniteAt n f) (b : FiniteAt n g) : stage W V (f ⊓ g) = stage W V f ⊓ stage W V g := by
  have e : coef n (f ⊓ g) = coef n f ⊓ coef n g := Finsupp.ext fun s => by
    rw [Finsupp.inf_apply, coef_apply a, coef_apply b, coef_apply (f := f ⊓ g) (a.map₂ b min (min_self 0))]; rfl
  rw [stage, e, linearCombination_inf (zone_nonneg h) (zone_inf h)]; rfl

theorem divisorDegree_stage_eq_finsum (h : Parts W (algebraMap (layer n) Qbar) V) (a : FiniteAt n f) :
    ddeg (stage W V f) = ∑ᶠ s : LayerPlace₂ n, f (up n s) * (s.degree / Module.finrank ℚ (layer n)) := by
  rw [finsum_eq_sum_of_support_subset (s := (coef n f).support) _ fun s m =>
    Finsupp.mem_support_iff.2 (by rw [coef_apply a]; exact left_ne_zero_of_mul m), stage, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [map_smul, divisorDegree_zone h, coef_apply a, smul_eq_mul]

theorem stage_indicator {A : Set AlgebraicPrime} (a : FiniteAt n (A.indicator 1)) (p : ∀ u ∈ A, u.p.Prime) {T : Finset (Ideles.Place (layer n))}
    (m : ∀ 𝔭, 𝔭 ∈ T ↔ up n (.inr 𝔭) ∈ A) : stage W V (A.indicator 1) = ∑ 𝔭 ∈ T, W.part (algebraMap (layer n) Qbar) (some 𝔭) := by
  classical
  have e : coef n (A.indicator 1) = ∑ 𝔭 ∈ T, Finsupp.single (.inr 𝔭) 1 := Finsupp.ext fun s => by
    rw [coef_apply a, Finsupp.finsetSum_apply]
    obtain w | 𝔭 := s
    · rw [Set.indicator_of_notMem fun k => (p _ k).ne_zero (up_inl_p w)]
      simp
    · simp [Finsupp.single_apply, Set.indicator_apply, m]
  rw [stage, e, map_sum]
  exact Finset.sum_congr rfl fun 𝔭 _ => by rw [Finsupp.linearCombination_single, one_smul]; rfl

theorem stage_oneOver (p : Nat.Primes) : stage W V (oneOver p) = W.splitting.div p := by
  have m 𝔭 : 𝔭 ∈ (finite_over n p).toFinset ↔ (p.1 : 𝓞 (layer n)) ∈ 𝔭.asIdeal := Set.Finite.mem_toFinset _
  exact (stage_indicator (fin_of_simple n (simple_over p)) (fun u (e : u.p = p.1) => e ▸ p.2)
    fun 𝔭 => (m 𝔭).trans ((lies_up 𝔭).mem_iff p)).trans (W.splitting.sum_part _ m)

theorem stage_overIdeal {m} (l : m ≤ n) (𝔭 : Ideles.Place (layer m)) : stage W V (overIdeal 𝔭) = W.splitting.part m 𝔭 := by
  let j : layer m →+* layer n := (IntermediateField.inclusion (layer_mono l)).toRingHom
  let T := (Adic.placesAbove₂ j (some 𝔭)).eraseNone
  have k 𝔓 : 𝔓 ∈ T ↔ Divides l 𝔓 𝔭 :=
    Finset.mem_eraseNone.trans ((Adic.mem_placesAbove₂ j).trans (Option.some_inj.trans IsDedekindDomain.HeightOneSpectrum.ext_iff))
  have e : Adic.placesAbove₂ j (some 𝔭) = T.map .some := by ext v : 1; cases v <;> simp [T]
  refine (stage_indicator (T := T) (fin_of_simple n (simple_overIdeal 𝔭)) (fun _ h => h.1)
    fun 𝔓 => (k 𝔓).trans ((lies_up 𝔓).iff_divides l).symm).trans (Eq.trans ?_ (W.sum_part (algebraMap (layer n) Qbar) j (some 𝔭)))
  rw [e, Finset.sum_map]; rfl

variable (W V) in
theorem exists_split (C : LayerPlace₂ n →₀ ℝ) : ∃ D : Spot (layer n) →₀ ℝ, D none = 0 ∧ (∀ 𝔭, D (some 𝔭) = NumberFieldEmbedding.weight (some 𝔭) * C (.inr 𝔭)) ∧
    Finsupp.linearCombination ℝ (zone W V) C = (W.wide (algebraMap (layer n) Qbar)).divisor D + ∑ w, C (.inl w) • V w := by
  classical
  induction C using Finsupp.induction_linear with
  | zero => exact ⟨0, rfl, by simp, by simp⟩
  | add _ _ a b =>
    obtain ⟨D, z, v, e⟩ := a
    obtain ⟨D', z', v', e'⟩ := b
    refine ⟨D + D', by simp [z, z'], fun 𝔭 => by simp [v, v', mul_add], ?_⟩
    rw [map_add, map_add, e, e', add_add_add_comm, ← Finset.sum_add_distrib]
    simp only [Finsupp.add_apply, add_smul]
  | single s c =>
    obtain w | 𝔭 := s
    · exact ⟨0, rfl, by simp, by simp [zone, Finsupp.single_apply]⟩
    · refine ⟨.single (some 𝔭) (c * NumberFieldEmbedding.weight (some 𝔭)), by simp, fun 𝔮 => ?_, ?_⟩
      · obtain rfl | ne := eq_or_ne 𝔭 𝔮
        · simp [mul_comm]
        · simp [ne]
      · rw [Finset.sum_eq_zero fun w _ => by simp, add_zero, Finsupp.linearCombination_single]
        exact (smul_smul _ _ _).trans (Finsupp.linearCombination_single ..).symm

namespace Bounded
variable {Q : Width τ} {a : ∀ i, Matrix (Fin (Q i)) (Fin (Q i)) Qbar} {b : ∀ i, Matrix (Fin (Q i)) (Fin (Q i)) (layer n)}

theorem eventually_layer (h : Bounded a f) : ∀ᶠ n in atTop, ∃ b : ∀ i, Matrix (Fin (Q i)) (Fin (Q i)) (layer n),
    ∀ᶠ i in τ.𝒰, (b i).map (algebraMap (layer n) Qbar) = a i := by
  obtain ⟨K, d, m⟩ := h.field
  have : NumberField K := { to_finiteDimensional := d }
  filter_upwards [NumberFieldEmbedding.eventually_factors (algebraMap K Qbar)] with n ⟨j, e⟩
  refine ⟨fun i x y => Function.invFun (algebraMap (layer n) Qbar) (a i x y), m.mono fun i m => Matrix.ext fun x y => ?_⟩
  have k := DFunLike.congr_fun e ⟨_, m x y⟩
  exact Function.invFun_eq (f := algebraMap (layer n) Qbar) (b := a i x y) ⟨j ⟨_, m x y⟩, k⟩

theorem le_finite (h : Bounded a f) (e : ∀ᶠ i in τ.𝒰, (b i).map (algebraMap (layer n) Qbar) = a i) (𝔭) :
    ∀ s > NumberFieldEmbedding.weight (some 𝔭) * f (up n (.inr 𝔭)), ∀ᶠ i in τ.𝒰, ∀ x y, Spot.abs (some 𝔭) (b i x y) ≤ Real.exp (s * τ.N i) := by
  intro s l
  have p := Adic.weight_cast_pos (some 𝔭)
  filter_upwards [e, h.le (up n (.inr 𝔭)) _ ((lt_div_iff₀' p).2 l)] with i e k x y
  rw [← e] at k
  rw [(lies_up 𝔭).abs_eq]
  refine (pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) (k x y) _).trans_eq ?_
  rw [← Real.exp_nat_mul, ← mul_assoc, mul_div_cancel₀ _ p.ne']

theorem le_infinite (h : Bounded a f) (e : ∀ᶠ i in τ.𝒰, (b i).map (algebraMap (layer n) Qbar) = a i) (w : InfinitePlace (layer n)) :
    ∀ s > f (up n (.inl w)), ∀ᶠ i in τ.𝒰, ∀ x y, w (b i x y) ≤ Real.exp (s * τ.N i) := by
  intro s l
  filter_upwards [e, h.le (up n (.inl w)) _ l] with i e k x y
  rw [← e] at k
  exact ((above_up (.inl w)).2 _).ge.trans (k x y)

theorem exists_le (h : Bounded a f) (e : ∀ᶠ i in τ.𝒰, (b i).map (algebraMap (layer n) Qbar) = a i) (v : Spot (layer n)) :
    ∃ s : ℝ, ∀ᶠ i in τ.𝒰, ∀ x y, v.abs (b i x y) ≤ Real.exp (s * τ.N i) := by
  obtain _ | 𝔭 := v
  · obtain ⟨M, hM⟩ := (Set.finite_range fun w => f (up n (.inl w))).bddAbove
    refine ⟨Module.finrank ℚ (layer n) * (M + 1), ?_⟩
    filter_upwards [eventually_all.2 fun w => h.le_infinite e w (M + 1) ((hM ⟨w, rfl⟩).trans_lt (lt_add_one M))] with i k x y
    rw [mul_assoc, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (house_nonneg _) ((canonicalEmbedding.norm_le_iff ..).2 fun σ => k (.mk σ) x y) _
  · exact ⟨_, h.le_finite e 𝔭 _ (lt_add_one _)⟩

theorem admissible (h : Bounded a f) (e : ∀ᶠ i in τ.𝒰, (b i).map (algebraMap (layer n) Qbar) = a i) : Adic.Admissible b := by
  classical
  obtain ⟨S, hS⟩ := h.integral
  choose c hc using h.exists_le e
  have fin : {𝔭 : Ideles.Place (layer n) | (up n (.inr 𝔭)).p ∈ S}.Finite :=
    Set.Finite.preimage (f := (Sum.inr : _ → LayerPlace₂ n)) Sum.inr_injective.injOn (finite_up n S)
  let T : Finset (Spot (layer n)) := fin.toFinset.insertNone
  refine ⟨.onFinset T (fun v => if v ∈ T then c v else 0) fun v m => by_contra fun k => m (by simp [k]), ?_⟩
  filter_upwards [e, hS, (eventually_all_finset T).2 fun v _ => hc v] with i e int k v x y
  rw [Finsupp.onFinset_apply]
  split_ifs with m
  · exact k v m x y
  obtain _ | 𝔭 := v
  · exact (m Finset.none_mem_insertNone).elim
  rw [← e] at int
  rw [zero_mul, Real.exp_zero, (lies_up 𝔭).abs_eq]
  exact pow_le_one₀ (AbsoluteValue.nonneg _ _) (int _ (fun k => m (Finset.some_mem_insertNone.2 (fin.mem_toFinset.2 k))) x y)

theorem entries (h : Bounded a f) : Entries Adm a := by
  obtain ⟨n, b, e⟩ := h.eventually_layer.exists
  obtain ⟨D, hD⟩ := h.admissible e
  intro z hz
  refine ⟨layer n, inferInstance, inferInstance, algebraMap _ _, D, ?_⟩
  filter_upwards [e, hD, hz] with i e k ⟨x, y, r⟩
  exact ⟨b i x y, (congrFun₂ e x y).trans r, fun v => k v x y⟩

theorem mor (h : Bounded a f) (e : ∀ᶠ i in τ.𝒰, (b i).map (algebraMap (layer n) Qbar) = a i) (P : Parts W (algebraMap (layer n) Qbar) V)
    (F : Frame W Q) : (F.act a).Mor 0 fun _ => stage W V f := by
  have adm : Entries Adm fun i => (b i).map (algebraMap (layer n) Qbar) := fun z hz =>
    h.entries ((e.and hz).mono fun i k => k.1 ▸ k.2)
  have fin := fin_of_simple n h.simple
  obtain ⟨D, z, v, s⟩ := exists_split W V (coef n f)
  rw [stage, s, ← F.act_congr adm e]
  exact P.mor_act F adm z (fun 𝔭 => by rw [v, coef_apply fin]; exact h.le_finite e 𝔭) fun w => by
    rw [coef_apply fin]; exact h.le_infinite e w

end Bounded

theorem exists_stages [GaloisCurveConstruction.Saturated L] (W : AllFields τ L) : ∃ Δ, Stages W Δ := by
  choose V h using fun n => exists_parts W (algebraMap (layer n) Qbar)
  exact ⟨fun n => stage W (V n), {
    add n _ _ a b := stage_add (fin_of_simple n a) (fin_of_simple n b)
    smul n c _ a := stage_smul c (fin_of_simple n a)
    inf n _ _ a b := stage_inf (h n) (fin_of_simple n a) (fin_of_simple n b)
    degree_eq₂ a := (eventually_factors a).mono fun n e => (divisorDegree_stage_eq_finsum (h n) (fin_of_simple n a)).trans (integral_eq_finsum a e).symm
    primes _ := stage_oneOver
    part m 𝔭 := (eventually_ge_atTop m).mono fun _ l => stage_overIdeal l 𝔭
    adm := Bounded.entries
    mor F _ _ a := a.eventually_layer.mono fun n ⟨_, e⟩ => a.mor e (h n) F }⟩

end AbelianMotives.BaseExistence₄
