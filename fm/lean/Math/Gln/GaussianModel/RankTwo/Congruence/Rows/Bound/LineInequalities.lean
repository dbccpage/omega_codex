import Gln.GaussianModel.RankTwo.Congruence.Rows.Bound.LatticePair
import Gln.GaussianModel.RankTwo.Congruence.Rows.LeastMeanExponent
import Gln.GaussianModel.RankTwo.Congruence.Rows.MarkedPoints
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.SignedVolume

noncomputable section
namespace RankTwoForms.Congruence.Rows.Bound
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Lattices Filter MeasureTheory Finset

variable {K : Lin} [Tensor K] [ValuedField K] {Q : Type} {p : RayPrime} {n : ℕ} {𝒰 : Ultrafilter ℝ} {𝒱 : Ultrafilter Q} {𝓕 : ℝ → (Fld → K.Sub Unit) → Prop}
  {A I : G × Q → K.Sub Unit} {R : Fld → K.Sub Unit} {N : K.Sub Unit} {M : Bool → K.Mod Unit} {S : Set Site} {r v ϱ D η ζ δ h h' B a : ℝ}

theorem tubeExp_twists (w : ∀ b, M b ≲ lat N ∧ lat N ≲ M b) (s t g) : tubeExp 𝒱 A (twist s (M true)) (twist t (M false)) g =
    tubeExp 𝒱 A (M true) (M false) g + (s - t) * ultrafilterLimitMean 𝒱 fun q => exc N (A (g, q)) := by
  simp only [tubeExp, tubeLen, ← Weight.map_sub, ← Weight.const_mul, ← Weight.map_add]
  refine Weight.congr _ fun q => ?_
  have rank b : freeRk (M b ⊔ sub (A (g, q))) = exc N (A (g, q)) := by
    rw [freeRk_sup_sub _ _ (by within [(w b).1]), (w b).1.span_le.antisymm (w b).2.span_le, span_lat]
  have ⟨_, _⟩ := w true
  have ⟨_, _⟩ := w false
  have e := vol_twist_left t (M false ⊔ sub (A (g, q))) (twist s (M true ⊔ sub (A (g, q))))
  rw [vol_twist_right s (M false ⊔ sub (A (g, q))) (M true ⊔ sub (A (g, q))), rank] at e
  simp only [ValuedField.vol, Hom.map_sup, twist_sub, len_sup_of_le, le_sup_right] at e
  linarith

theorem eventually_rank (u : (𝒰 : Filter ℝ) ≤ atTop) (sys : IsSystem 𝒰 𝒱 N A r) (c : ℝ) (hζ : 0 < ζ) :
    ∀ᶠ ρ in 𝒰, Small ρ ζ fun g => |c * (ultrafilterLimitMean 𝒱 fun q => exc N (A (g, q))) / r - c| := by
  have hr := sys.pos
  have m := (continuous_limitMean_rankModulo 𝒱 sys.continuous N).measurable
  have b : Bdd fun g => ultrafilterLimitMean 𝒱 fun q => exc N (A (g, q)) :=
    (Bdd.exc (fun _ => N) A).imp fun _ k g => Weight.abs_le_const _ fun q => k (g, q)
  refine eventually_small u (fun _ => abs_nonneg _) (lt_of_eq_of_lt ?_ hζ) (((m.const_mul c).div_const r).sub_const c).abs
    ((((Bdd.const c).mul b).div_const r).sub (.const c)).abs
  have e x : |c * x / r - c| = |c / r| * |x - r| := by rw [← abs_mul]; congr 1; field_simp
  simp only [e, Weight.const_mul, sys.rank, mul_zero]

theorem pairRule (u : (𝒰 : Filter ℝ) ≤ atTop) (rule : PowerRule p 𝒰 𝒱 𝓕 N A r (p * a) h' ζ) (sys : IsSystem 𝒰 𝒱 N A r) (hp : 0 < p.1) (hζ : ζ ∈ Set.Ioc 0 δ)
    (hB : 1 ≤ B) (hh : h + B ≤ h') (f : IsFactor 𝓕 ϱ S R) (σ : Equiv.Perm Site) (o : ∀ z, On (σ '' S)ᶜ (A z)) (M : Bool → K.Mod Unit)
    (w : ∀ b, M b ≲ lat N ∧ lat N ≲ M b) (m : ∀ b, Lies (σ '' S)ᶜ (M b)) (τ t : ℝ) :
    ∀ᶠ ρ in 𝒰, ∃ β, Small ρ (3 * B * ζ) β ∧ ∃ α : Lattices.Lat → ℝ, Small ρ (a + ζ) (α ·) ∧ ∀ Λ, α Λ ≤ 100 * a / ζ + ζ ∧
      PairRule p 𝒱 A (fun x => perm σ (R x)) (fun b => twist τ (M b)) (line ρ Λ) (r * ϱ) (p * α Λ) δ h B
        (fun g => tubeExp 𝒱 A (M true) (M false) g / r + t) β := by
  have p0 : (0 : ℝ) < p := mod_cast hp
  obtain ⟨ζ0, ζ1⟩ := hζ
  filter_upwards [rule.regular (M := fun b => twist (if b then t + τ else τ) (M b)) sys (lt_two_mul_self ζ0) f σ (by simpa only [twist_within_iff, within_twist_iff])
    (by simpa only [lies_twist]) o, eventually_rank u sys t ζ0] with ρ ⟨β, small, d, md, hd, le, rule⟩ rank
  refine ⟨_, ((small.const_mul (C := B) (by linarith)).add rank).mono (by nlinarith), (d · / p + ζ), Small.add ⟨by fun_prop, ((Bdd.of_mem hd).comp _).div_const _,
    fun g => div_nonneg (hd _).1 p0.le, by rwa [integral_div, div_le_iff₀' p0]⟩ (.const ρ ζ0.le),
    fun Λ => ⟨add_le_add ((div_le_iff₀ p0).2 ((hd Λ).2.trans_eq (by ring))) le_rfl, ?_⟩⟩
  intro θ v L s e θ0 hv hs ord
  have v0 := (sum_nonneg fun c _ => L.nonneg true c).trans (L.sum_le true)
  have h0 := (abs_nonneg _).trans hs
  let k (b : Bool) := if b then s + t else 0
  let L' : Varying K p θ v := { L with
    bound b := twist (k b) (L.bound b), term b y := twist (k b) (L.term b y), le b y := twist_le_twist_iff.2 (L.le b y)
    ge b y := by rw [twist_comm]; exact twist_le_twist_iff.2 (L.ge b y) }
  refine regular_mono (rule Λ θ v B L' (fun b => if b then s else 0) θ0 (by grw [hv]; gcongr; linarith) hB
    fun b => ⟨by cases b <;> simp [L', k, e, twist_twist, add_assoc], by cases b <;> simp <;> linarith, fun g => ord b _⟩)
    (by rw [mul_add (p : ℝ), mul_div_cancel₀ _ p0.ne', mul_comm ζ]; gcongr) fun g => add_le_add le_rfl ?_
  have same b y (X : G × Q → K.Sub Unit) : tubeLen 𝒱 X (L'.bound b) (L'.term b y) g = tubeLen 𝒱 X (twist τ (M b)) (L.term b y) g :=
    Weight.congr _ fun q => by rw [← congrFun e b, ← len_twist (k b) (L.bound b) _ (by within [L.ge b y])]; simp [L']
  simp only [same, min_part, ite_true, Bool.false_eq_true, ite_false, tubeExp_twists w, expo, Varying.ord]
  refine (abs_min_sub_min_le_max ..).trans (max_le ?_ ?_) <;> simp only [L', add_sub_add_right_eq_sub, part, ite_true, Bool.false_eq_true, ite_false] <;>
    refine (abs_max_sub_max_le_abs ..).trans_eq (abs_eq_abs.2 ?_)
  · right; ring
  · left; ring

theorem goodRows {c : ℕ} {I : Fin c → G × Q → K.Sub Unit} {v D : Fin c → ℝ} {t : ℝ} (u : (𝒰 : Filter ℝ) ≤ atTop) (hδ : 0 < δ) (large : 1 < δ * p)
    (lim : ∀ i, HasLim (I i)) (block : ∀ i, RowBlock p 𝒰 𝒱 𝓕 (I i) (v i) (D i) n η ϱ S R t) (cS : S.Countable) {U : Set Site} (cU : U.Countable) :
    ∃ σ : Equiv.Perm Site, Disjoint U (σ '' S) ∧ (∀ i z, On (σ '' S)ᶜ (I i z)) ∧
      ∀ᶠ ρ in 𝒰, ∃ bad, Small ρ (c * η + δ) bad ∧ ∀ i, GoodRows p n 𝒱 (I i) (fun x => perm σ (R x)) (σ '' S) (v i) ϱ (D i) η t δ ρ bad := by
  choose _ _ o block using block
  choose V cV on using fun i => HasLim.exists_on (I i)
  obtain ⟨σ, fix, d⟩ := GaussianFoundations.exists_copy ((Set.countable_iUnion cV).mono (Set.inter_subset_left (t := Sᶜ))) cS cU
    (disjoint_compl_left.mono_left Set.inter_subset_right)
  have e i z := On.fixed (On.inter (On.mono (on i z) (Set.subset_iUnion V i)) (o i z)) fix
  obtain ⟨s, low⟩ := exists_altitude hδ
  have p0 : (0 : ℝ) < p := mod_cast p.2.pos
  refine ⟨σ, d, fun i z => by simpa only [e, σ.image_compl] using On.image (o i z) σ, ?_⟩
  filter_upwards [eventually_all.2 block, u (eventually_ge_atTop 1),
    u (eventually_card_row p s (sub_pos.2 (one_div_lt_one_div_of_lt (a := (p + 1 : ℝ)) (b := (1 + δ) * p) (by positivity) (by linarith))))]
    with ρ block one share
  choose β small block using block
  refine ⟨_, ((Small.sum univ fun i _ => small i).add (low ρ one)).mono (by simp), fun i g b l => ?_⟩
  have := single_le_sum (fun i _ => (small i).nonneg g) (mem_univ i)
  split_ifs at l with alt; swap
  · linarith [(small i).nonneg g]
  refine ⟨?_, fun φ hφ => ?_⟩
  · have : 1 / ((1 + δ) * p) ≤ #(row p ρ g) / #(line ρ g) := by linarith [(abs_le.1 (share g alt)).1]
    linarith [(div_le_div_iff₀ (by positivity) (Nat.cast_pos.2 (card_pos.2 ⟨g, mem_line.2 ⟨b, rfl⟩⟩))).1 this]
  · obtain ⟨J, h⟩ := block i g b (by linarith) φ hφ
    exact ⟨moveInner J σ (e i), h⟩

end RankTwoForms.Congruence.Rows.Bound
