import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.Jets
import Gln.GaussianModel.RankTwo.Points.Grid.Action.IntegralMatrices
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Ultrapower
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests
import Gln.GaussianModel.MaassForms.RichFields.IteratedUltraproduct

noncomputable section
namespace RankTwoForms.Integers.Frobenius
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Motives Maass Planes Filter Topology Legs.Exact ValuedField Points
open Maass.Reduction.ValuationRanks.Valuations (ord pol rk_poles)
open Rows (power_one_nonneg)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Q : Width τ} {a : ∀ i, Matrix (Fin (Q i)) (Fin (Q i)) Fld} {p : RayPrime} {t θ : ℝ}

variable (W) in
theorem entries_sizeAt (h : Adic.Admissible a) (l : ∀ᶠ i in τ.𝒰, ∀ u v, p.abv (a i u v) ≤ ((p : ℕ) : ℝ) ^ (t * τ.N i)) :
    Entries (W.SizeAt (power W p 1) (t • power W p 1)) fun i => (a i).map datum.emb := by
  intro x e
  have ne (i) : Nonempty (Fin (Q i)) := ⟨⟨0, Q.pos i⟩⟩
  obtain ⟨u, e⟩ := skolem.1 e; obtain ⟨v, e⟩ := skolem.1 e
  refine SumClosed.congr ?_ e
  have adm := (Entries.of_admissible datum.emb h).entry u v
  convert AllFields.SizeOn.of_abs (W := W) (Z := Function.support (power W p 1).1) datum.emb (y := fun i => a i (u i) (v i))
    adm (.single (some p.ideal) (t * Real.log p)) ?_ using 1
  · rw [Finsupp.linearCombination_single]; simp [Planes.power, mul_smul]
  · rfl
  rintro w ⟨z, m, n⟩ c lt
  obtain rfl : w = some p.ideal := by
    by_contra k
    exact m (mul_eq_zero_of_right _ (AllFields.eq_zero_of_inf ((W.wide _).div_inf (Ne.symm k)) n))
  refine l.mono fun i l => (Rows.adicAbv_above ..).trans_le ((l ..).trans ?_)
  grw [Real.rpow_def_of_pos (prime_pos p), ← lt.le, Finsupp.single_eq_same]
  exact le_of_eq (by ring_nf)

@[reducible] def Huge.map {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] (H : Huge Ω W) (σ : SitedFieldEmbedding Ω Ω') : Huge Ω' W where
  __ := H
  point := σ.toPoint.comp H.point
  exists_value F _ h d := (H.exists_value F h d).elim fun g e => ⟨σ.onMap g, (congrArg (σ ·) e).trans (Hom.map_graph ..)⟩
  value_zero F _ _ h p d := (congrArg (σ ·) (H.value_zero F h p d)).trans (by simp)

variable [Sheaves L] [Places L]

section
variable (F : Frame W Q) {v : L.Place} (o : 0 < ord (power W p 1) v)
include o

theorem sends {s : ℝ} (h : Adic.Admissible a) (l : ∀ᶠ i in τ.𝒰, ∀ u v, p.abv (a i u v) ≤ ((p : ℕ) : ℝ) ^ ((s - t) * τ.N i)) (z : 0 ≤ s) (z' : 0 ≤ t) :
    Rows.Sends v (act W F.chart a) (s * ord (power W p 1) v) (t * ord (power W p 1) v) :=
  frame_act F h ▸ F.sends (hasOrder_ord power_one_nonneg o) o (entries_sizeAt W h l) z z'

theorem le_testAt (h : Adic.Admissible a) (l : ∀ᶠ i in τ.𝒰, ∀ u v, p.abv (a i u v) ≤ ((p : ℕ) : ℝ) ^ (t * θ * τ.N i)) (z : 0 ≤ t) (pos : 0 < θ) :
    1 ≤ testAt (power W p 1) v θ .fst (act W F.chart a).graph + t := by
  have s := sends F o h (s := t * θ) (t := 0) (by simpa using l) (by positivity) le_rfl
  have := rk_mono (show (twistAt v _ _).pow Unit ≤ (redAt v _ (act W F.chart a).graph).map .fst from fun _ m =>
    Lin.Sub.mem_map_fst.2 ((s.rel ((hasOrder_ord power_one_nonneg o).regular o) (mul_pos o pos) m).imp fun _ => And.right))
  grw [testAt_eq_redAt power_one_nonneg o pos, ← this, rk_pow, rk_twistAt_eq (mul_pos o pos), min_le_right, max_eq_right (by positivity)]
  field_simp; simp

theorem testAt_le (h : Adic.Admissible a) (l : ∀ᶠ i in τ.𝒰, ∀ u v, p.abv (a i u v) ≤ ((p : ℕ) : ℝ) ^ (-θ * τ.N i)) (pos : 0 < θ) :
    testAt (power W p 1) v θ .snd (act W F.chart a).graph ≤ 0 := by
  have s := sends F o h (s := 0) (by simpa using l) le_rfl pos.le
  have r := (hasOrder_ord power_one_nonneg o).regular o
  rw [zero_mul, mul_comm] at s
  rw [testAt_eq_redAt power_one_nonneg o pos]
  refine (rk_mono (b := (twistAt v _ (ord (power W p 1) v * θ)).pow Unit) fun y m => ?_).trans (by simp [twistAt_eq_bot (mul_pos o pos) le_rfl])
  obtain ⟨x, k⟩ := Lin.Sub.mem_map_snd.1 m
  exact ((s.reduces r (mul_pos o pos)).rel_iff (fun _ _ => Lin.Map.rel_graph) x y).1 k ▸ s.mem r (mul_pos o pos) x

theorem one_le_rkAt (h : Adic.Admissible a) (int : ∀ i u v, p.abv (a i u v) ≤ 1) (pos : 0 < θ) : 1 ≤ Remote.rkAt v θ .fst (act W F.chart a).graph := by
  refine ((le_testAt F o h (t := 0) (.of_forall fun i u v => by simpa using int i u v) le_rfl (div_pos pos o)).trans_eq (add_zero _)).trans ?_
  exact (testAt_le_rkAt (p := (div_pos pos o).le) ..).trans_eq (by rw [mul_div_cancel₀ _ o.ne'])

theorem exists_isProj [Q.Linear] {b : Fld} {x c : ℝ} (int : p.abv b ≤ 1) (z : 0 ≤ x) (z' : 0 ≤ c) (l : x + c ≤ 1) :
    ∃ f, IsProj F b x c f ∧ ∀ s > 0, 1 ≤ Remote.rkAt v s .fst f.graph := by
  have le : ∀ᶠ i in τ.𝒰, ⌊x * Q i⌋₊ + ⌊c * Q i⌋₊ ≤ Q i := .of_forall fun i => by
    rify; grw [Nat.floor_le (by positivity), Nat.floor_le (by positivity), ← add_mul, l, one_mul]
  exact ⟨_, isProj F (Q.ratio_floor z) (Q.ratio_floor z') le, fun _ => one_le_rkAt F o (admissible_centre Width.Linear.short (Digits.proj Width.Linear.short le))
    fun _ _ _ => mem_integers_iff_abv_le_one.1 (Integral.centre .proj (mem_integers_iff_abv_le_one.2 int) _ _)⟩

end

@[reducible] def Huge.ultraResidueField {J : Type} [Countable J] {𝒰 : Ultrafilter J} {q : J → RayPrime} {v : J → L.Place} {K : Lin} [Tensor K] [ValuedField K]
    (x : Galois.Point (FieldUltrapower 𝒰 L) K) (big : Tendsto (fun j => (q j : ℕ)) 𝒰 atTop) (o : ∀ᶠ j in 𝒰, 0 < ord (power W (q j) 1) (v j))
    (tests : ∀ (f : Mat (Unit ⊕ Unit) Unit) (X : J → L.Sub _), ∀ θ > 0, Tendsto (fun j => testAt (power W (q j) 1) (v j) θ f (X j)) 𝒰 (𝓝 (test θ f (x (ulim 𝒰 X))))) :
    Huge K.Res W where
  J; 𝒰; q
  tendsto_q := big
  point := ValuedField.red.comp x
  exists_value F a h d := by
    obtain ⟨Γ, e⟩ : ∃ Γ, x (ulim 𝒰 fun j => (act W (F j).chart (a j)).graph) = Γ := ⟨_, rfl⟩
    have r : rk (ValuedField.red Γ) = 1 := by simp [← e]
    have t : (ValuedField.red Γ).map .fst = ⊤ := eq_of_le_of_rk_le le_top <| ge_of_tendsto (tendsto_test_zero ..) <| eventually_nhdsWithin_of_forall fun θ p =>
      le_of_forall_pos_le_add fun ε z => ge_of_tendsto ((e ▸ tests _ _ θ p).add_const ε) <| (o.and (d _ (neg_lt_zero.2 (mul_pos z p)))).mono fun j k => by
        simpa using le_testAt (F j) k.1 (h j) (by simpa using k.2) z.le p
    exact ⟨.ofGraph _ t (by simpa [t, r] using rk_map_fst_add (ValuedField.red Γ)), by rw [Lin.Map.graph_ofGraph, ← e]; rfl⟩
  value_zero F a θ h p d := by
    suffices ∀ Γ : K.Res.Sub (Unit ⊕ Unit), rk Γ = 1 → rk (Γ.map .snd) ≤ 0 → Γ = (0 : K.Res.Map Unit Unit).graph from this _ (by simp) <|
      (rk_map_red_le_test _ _ p).trans (le_of_tendsto (tests _ _ θ p) ((o.and d).mono fun j k => testAt_le (F j) k.1 (h j) k.2 p))
    exact fun Γ r z => eq_of_le_of_rk_le (fun y m => Lin.Map.mem_graph.2 (by
      simpa [eq_comm] using Lin.Sub.map_le_iff.1 (eq_of_le_of_rk_le bot_le (z.trans rk_bot.ge)).ge m)) (by simp [r])

variable (F : Far W) [Countable F.I]

abbrev Huge.ofFar : Huge F.limit.K.Res W := .ultraResidueField F.limit.point F.tendsto (Grid.Action.ord_pos F) fun f X _ => F.limit.tendsto_test f X

theorem Huge.ofFar_lim {ι : Type} [Finite ι] (X : F.I → L.Sub ι) : (Huge.ofFar F).lim X = ValuedField.red (F.limit.lim X) := rfl

variable {I : Type} [Countable I] {𝒱 : Ultrafilter I} (V : ValuedPow 𝒱 1 F.limit.K)

abbrev Huge.ofPow : Huge V.K.Res W :=
  .ultraResidueField (q := fun j : I × F.I => F.p j.2) (v := fun j => F.v j.2)
    (V.point.comp ((F.limit.point.upow 𝒱).comp (FieldUltraproduct.iterate 𝒱 (fun _ => F.𝒰) fun _ _ => L).toPoint))
    (tendsto_atTop.2 fun n => eventually_uiter.2 (.of_forall fun _ => F.tendsto.eventually_ge_atTop n))
    (eventually_uiter.2 (.of_forall fun _ => Grid.Action.ord_pos F)) fun f X θ p =>
    tendsto_nhds.2 fun U o m => eventually_uiter.2 <| ((V.tendsto_test f (fun n => F.limit.lim fun i => X (n, i)) p).eventually (o.mem_nhds (by simpa using! m))).mono
      fun n k => F.limit.tendsto_test f (fun i => X (n, i)) p (o.mem_nhds (by simpa using! k))

theorem Huge.ofPow_lim {ι : Type} [Finite ι] (X : I × F.I → L.Sub ι) :
    (Huge.ofPow F V).lim X = ValuedField.red (V.lim fun n => F.limit.lim fun i => X (n, i)) := by simp [Huge.lim, ValuedLimit.lim]

end RankTwoForms.Integers.Frobenius
