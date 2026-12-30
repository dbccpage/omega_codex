import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.MatrixAction
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.GenericPoints
noncomputable section
namespace SteinbergRankThree.Isogeny.Sheaf
open GaussianFoundations Lin.Sub Filter Module Topology
variable {K : Lin} [Ranked K] [Scalars K] {P ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

def Determines (E : Submodule ℂ (P → ℂ)) (y : J → P) : Prop := ∀ x, ∃ c : J → ℂ, ∀ f ∈ E, f x = ∑ j, c j * f (y j)

theorem exists_determines (E : Submodule ℂ (P → ℂ)) [FiniteDimensional ℂ E] {p : P → Prop} (h : ∀ f ∈ E, f ≠ 0 → ∃ x, p x ∧ f x ≠ 0) :
    ∃ y : Fin (finrank ℂ E) → P, (∀ j, p (y j)) ∧ Determines E y := by
  let ev (x : P) : Dual ℂ E := LinearMap.proj x ∘ₗ E.subtype
  have t : Submodule.span ℂ (ev '' {x | p x}) = ⊤ := Submodule.span_eq_top_of_ne_zero fun f n =>
    let ⟨x, m, k⟩ := h f f.2 (by simpa); ⟨_, ⟨x, m, rfl⟩, k⟩
  have := Submodule.exists_fun_fin_finrank_span_eq ℂ (ev '' {x | p x})
  rw [t, finrank_top, Subspace.dual_finrank_eq] at this
  obtain ⟨g, m, s, -⟩ := this
  choose y m e using m
  refine ⟨y, m, fun x => ((Submodule.mem_span_range_iff_exists_fun ℂ).1 (s.ge (Submodule.mem_top (x := ev x)))).imp fun c k f m => ?_⟩
  simpa [← e, ev] using congr($k ⟨f, m⟩).symm

theorem sum_rk_le_of_determines (X : K.Sub κ) {A : P → Matrix κ ι ℂ} {E E' : Submodule ℂ (P → ℂ)} [FiniteDimensional ℂ E] (l : E ≤ E')
    (m : ∀ k i, ∀ f ∈ E, (A · k i) * f ∈ E') {y y' : J → P} (h : Determines E' y) (h' : Determines E' y') :
    ∑ j, rk (comapC (A (y j)) X) ≤ ∑ j, rk (comapC (A (y' j)) X) + (Fintype.card J - finrank ℂ E) * Fintype.card ι := by
  classical
  let b := finBasis ℂ E
  let V (y : J → P) : Matrix (J × ι) (Fin (finrank ℂ E) × ι) ℂ := .of fun p q => if q.2 = p.2 then (b q.1).1 (y p.1) else 0
  have val (y) (v : _ → K.M) : matAct (V y) v = fun p => ∑ d, (b d).1 (y p.1) • v (d, p.2) := by ext; simp [V, Fintype.sum_prod_type]
  let W (y : J → P) := Lin.Sub.pi fun j => comapC (A (y j)) X
  have le : mapC (V y') (comapC (V y) (W y)) ≤ W y' := mapC_le_iff.2 fun v k => by
    simp only [W, mem_comapC, Lin.Sub.mem_pi, val] at k ⊢
    intro j
    obtain ⟨c, e⟩ := h (y' j)
    convert sum_mem (t := .univ) fun j _ => SMulMemClass.smul_mem (c j) (k j)
    ext k
    have e i d := e _ (m k i _ (b d).2)
    simp only [Pi.mul_apply] at e
    simp only [matAct_apply, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum, smul_smul, e, Finset.sum_smul]
    exact Finset.sum_comm_cycle
  have inj (v : _ → K.M) (z : matAct (V y') v = 0) : v = 0 := funext fun ⟨d, i⟩ => (forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => by
    refine Fintype.linearIndependent_iff.1 b.linearIndependent (fun d => φ (v (d, i))) (Subtype.ext (funext fun x => ?_)) d
    obtain ⟨c, e⟩ := h' x
    refine (e _ (l (SetLike.coe_mem _))).trans (Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ ?_)
    rw [val] at z
    simpa [mul_comm] using congr(φ ($z (j, i)))
  have a := rk_mono le
  have c := excess_mono₃ (le_top (a := mapC (V y) (⊤ : K.Sub _))) (le_refl (W y))
  rw [rk_mapC_eq fun v _ => inj v, rk_comapC] at a
  rw [excess_of_ge₂ le_top] at c
  simp only [W, rk_pi, rk_top, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at a c
  linarith

theorem exists_folner [Nonempty P] {R : Subalgebra ℂ (P → ℂ)} (a : J → P → ℂ) (h : ∀ j, a j ∈ R) {q : ℝ} (l : 1 < q) :
    ∃ E E' : Submodule ℂ (P → ℂ), FiniteDimensional ℂ E' ∧ E ≤ E' ∧ E' ≤ R.toSubmodule ∧ (∀ j, ∀ f ∈ E, a j * f ∈ E') ∧ finrank ℂ E' < q * finrank ℂ E := by
  classical
  let E (k : ℕ) := Submodule.span ℂ (Set.range fun e : J → Fin (k + 1) => ∏ j, a j ^ (e j).1)
  obtain ⟨k, s⟩ : ∃ k, finrank ℂ (E (k + 1)) < q * finrank ℂ (E k) := by
    by_contra! n
    have lo (k) : q ^ k ≤ finrank ℂ (E k) := by
      induction k with
      | zero =>
        have : E 0 = ℂ ∙ 1 := by simp [E]
        rw [this, finrank_span_singleton one_ne_zero]; simp
      | succ k i => exact le_trans (by rw [pow_succ']; gcongr) (n k)
    obtain ⟨k, s⟩ := (((tendsto_pow_const_div_const_pow_of_one_lt (Fintype.card J) l).comp (tendsto_add_atTop_nat 1)).eventually_lt_const
      (show 0 < q⁻¹ by positivity)).exists
    have hi : (finrank ℂ (E k) : ℝ) ≤ (k + 1 : ℕ) ^ Fintype.card J := mod_cast (finrank_range_le_card _).trans (by simp)
    rw [Function.comp, div_lt_iff₀ (by positivity), pow_succ' q, inv_mul_cancel_left₀ (by positivity)] at s
    linarith [lo k]
  refine ⟨E k, E (k + 1), .span_of_finite _ (Set.finite_range _), Submodule.span_mono ?_, Submodule.span_le.2 ?_, fun j => ?_, s⟩
  · exact Set.range_subset_iff.2 fun e => ⟨fun j => (e j).castSucc, rfl⟩
  · exact Set.range_subset_iff.2 fun e => R.prod_mem fun j _ => pow_mem (h j) _
  refine (Submodule.span_le (p := (E (k + 1)).comap (LinearMap.mulLeft ℂ (a j)))).2 (Set.range_subset_iff.2 fun e => Submodule.subset_span ?_)
  exact ⟨fun i => ⟨(if i = j then 1 else 0) + e i, by grind⟩, by simp only [pow_add, Finset.prod_mul_distrib]; simp⟩

variable [NormedAddCommGroup P] [NormedSpace ℂ P]

theorem exists_rk_comapC (X : K.Sub κ) {A : P → Matrix κ ι ℂ} (d : ∀ k i, Differentiable ℂ (A · k i)) :
    ∃ r, ∀ᶠ x in generic P, rk (comapC (A x) X) = r := by
  have key {a b : ℝ} (ha : ∃ᶠ x in generic P, a ≤ rk (comapC (A x) X)) (hb : ∃ᶠ x in generic P, rk (comapC (A x) X) ≤ b) : a ≤ b := by
    by_contra! lt
    obtain ⟨ε, p, s⟩ := exists_pos_mul_lt (sub_pos.2 lt) (Fintype.card ι)
    obtain ⟨E, E', _, l, en, m, f⟩ := exists_folner (R := entire P) (fun (p : κ × ι) x => A x p.1 p.2) (fun _ => d _ _) (lt_add_of_pos_right 1 p)
    have := Submodule.finiteDimensional_of_le l
    obtain ⟨y, u, h⟩ := exists_determines E' fun f m n => (ha.and_eventually (generic_ne_zero (en m) n)).exists
    obtain ⟨y', v, h'⟩ := exists_determines E' fun f m n => (hb.and_eventually (generic_ne_zero (en m) n)).exists
    have k := sum_rk_le_of_determines X l (fun k i => m (k, i)) h h'
    replace u := Finset.univ.sum_le_sum fun j _ => u j
    replace v := Finset.univ.sum_le_sum fun j _ => v j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at u v k
    have w : (finrank ℂ E : ℝ) ≤ finrank ℂ E' := mod_cast Submodule.finrank_mono l
    have z : (0 : ℝ) < finrank ℂ E := by nlinarith
    linarith [mul_lt_mul_of_pos_left s z, mul_le_mul_of_nonneg_left f.le (Fintype.card ι).cast_nonneg, mul_le_mul_of_nonneg_left w (sub_pos.2 lt).le]
  obtain e | _ := (generic P).eq_or_neBot
  · simp [e]
  obtain ⟨r, -, c⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Nat.card ι)).exists_mapClusterPt (f := generic P) (u := fun x => rk (comapC (A x) X))
    (tendsto_principal.2 (.of_forall fun x => ⟨rk_nonneg _, rk_le_card _⟩))
  have t : Tendsto (fun x => rk (comapC (A x) X)) (generic P) (𝓝 r) := tendsto_order.2
    ⟨fun b l => by_contra fun n => let ⟨a, u, v⟩ := exists_between l; u.not_ge (key (c.frequently (le_mem_nhds v)) (by simpa using n)),
      fun a l => by_contra fun n => let ⟨b, u, v⟩ := exists_between l; v.not_ge (key (by simpa using n) (c.frequently (ge_mem_nhds u)))⟩
  refine ⟨r, (eventually_countable_forall.2 fun n : ℕ => Metric.tendsto_nhds.1 t (1 / (n + 1)) (by positivity)).mono fun x h => ?_⟩
  exact eq_of_forall_dist_le fun ε p => let ⟨n, l⟩ := exists_nat_one_div_lt p; ((h n).trans l).le
