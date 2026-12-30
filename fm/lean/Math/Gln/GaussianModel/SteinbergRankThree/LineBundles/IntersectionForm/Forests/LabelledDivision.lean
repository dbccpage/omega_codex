import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.Forests.TaylorDivision
import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.Forests.RegionDivision

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam MeasureTheory Function Filter Trees
open scoped NNReal

variable [Datum] {σ : Scale} {P Δ H ι : Type} [Leaf P] [Group Δ] [MulAction Δ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Δ H]
  {e : ι → Branch P Δ H} {d : ι → ℕ} {𝕜 : Coef} {S E : Finset ι} {R : ℕ} {ν : Line P Δ H} {ρ : σ → H → P → ℝ≥0}

def Trees.Split (𝕜 : Coef) {Y : Set P} (S E : Finset ι) (μ : Y → ℝ≥0) (w : ι → Y → ℝ≥0) : Prop := ∀ (f : P → Cl) (u : ι → P → Cl) (B) (m : ℕ),
  IsFn 𝕜 f → (∀ z : Y, ‖f z‖₊ ≤ μ z * ∏ c ∈ S, w c z) → (∀ c, IsFn 𝕜 (u c) ∧ ∀ z : Y, ‖u c z‖₊ ≤ B * (μ z * w c z)) →
    (∀ z : Y, ‖f z - ∑ c ∈ E, u c z‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ m * μ z) → ∃ v : ι → P → Cl,
      (∀ c, IsFn 𝕜 (v c) ∧ ∀ z : Y, ‖v c z‖₊ ≤ μ z * (∏ c ∈ S, w c z) * w c z) ∧ ∀ z : Y, ‖∑ c ∈ E, v c z - f z‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ m * μ z

def Branch.Resolves (e : Branch P Δ H) (ν : Line P Δ H) : Prop := ∀ R g, ∃ (n : ℕ) (θ : Fin n → P → Cl), (∀ c, IsFn ⊥ (θ c)) ∧
  (∀ z ∈ region P R, Finset.univ.sup (‖θ · z‖₊) = ν.ω g z) ∧
    ∀ (σ : Scale) (i : σ) (𝕜 c), HasDivision 𝕜 (region P R) (ν.ω g) (θ c) e.slide.Level (e.weight i g)

namespace IsForest
variable (h : IsForest e d)
include h

theorem prod_slide {c} (u : ∀ b ∈ S, b ≠ c ∧ d b ≤ d c) (i : σ) (g z y) :
    ∏ b ∈ S, (e b).weight i g ((e c).slide.toFun z y) = ∏ b ∈ S, (e b).weight i g z :=
  Finset.prod_congr rfl fun b m => by simp only [Branch.weight, logWeight, graphProd, h c b (u b m).1 (u b m).2]

theorem schwarz {μ : P → ℝ≥0} {ε : ℝ≥0} {i : σ} {g f} (lev : ∀ c, (e c).slide.Level μ)
    (a : f ∈ Sec 𝕜 (region P R) (μ * ∏ b ∈ S, (e b).weight i g)) (b : f ∈ Sec 𝕜 (region P R) (ε • μ)) :
    f ∈ Sec 𝕜 (region P R) (ε • (μ * ∏ b ∈ S, (e b).weight i g)) := by
  classical
  induction S using Finset.induction_on_max_value d with
  | empty => simpa using b
  | insert c S o low ind =>
    rw [Finset.prod_insert o, mul_comm ((e c).weight i g), ← mul_assoc] at a ⊢
    replace ind := ind (Sec_mono .rfl (fun z _ => mul_le_of_le_one_right' (logWeight_le_one ..)) a)
    refine ⟨a.1, fun z m => le_of_le_of_eq ((e c).edge.schwarz (e c).slide (fun _ _ _ => (e c).fixed ..) a.1
      (B' := (μ * ∏ b ∈ S, (e b).weight i g) z) fun y l => ?_) (mul_assoc ..)⟩
    have l := spread_of_logGap l
    have m := mem_region_iff_height.2 (((e c).level z y l).trans_le (mem_region_iff_height.1 m))
    have x : (μ * ∏ b ∈ S, (e b).weight i g) ((e c).slide.toFun z y) = (μ * ∏ b ∈ S, (e b).weight i g) z := by
      simp [lev c z y l, h.prod_slide (S := S) (c := c) (by grind)]
    rw [← x]; exact le_inf (ind.2 _ m) (a.2 _ m)

variable [Fintype ι] (res : ∀ c, (e c).Resolves ν) (met : IsMetric ρ) (lev : ∀ c i g, (e c).slide.Level (ρ i g))
  (nef : ∀ U : Finset ι, IsNef (ρ * ∏ c ∈ U, (e c).weight)) {ε : ℝ} (o : 0 < ε) (above : ∀ c ∈ E, ∀ k ∈ S, k ≠ c ∧ d k ≤ d c)
include res met lev nef o above

theorem eventually_split : ∀ᶠ 𝕜 in atTop, ∀ R g, ∀ᶠ i in σ.𝒰,
    Trees.Split 𝕜 S E (fun z : region P R => (ρ * ν.weight ε : σ → H → P → ℝ≥0) i g z) fun c z => (e c).weight i g z := by
  classical
  filter_upwards [eventually_all.2 fun U => (nef U).eventually_seq] with 𝕜 seq R g
  choose n θ fn sup div using fun c => res c R g
  replace fn (c a) := (fn c a).mono (bot_le (a := 𝕜))
  choose 𝓡 x y using fun U => (seq U R g).out
  filter_upwards [eventually_all.2 y, met.eventually_pos R (isCompact_singleton (x := g)),
    eventually_all.2 fun c => eventually_all.2 fun U => (tendsto_exponent_atTop (σ := σ) o).eventually
      (eventually_regular (domain_region 𝕜 R) (x U) (fn c) (sup c))] with i y pos reg f u B m a b p q
  obtain _ | ⟨⟨c₀⟩⟩ := isEmpty_or_nonempty ι
  · exact ⟨u, isEmptyElim, fun z => by rw [← nnnorm_neg, neg_sub]; exact q z⟩
  choose τ t y using y
  let μ := ρ i g * ν.ω g ^ expo ε i
  replace y (U) : Set.EqOn (μ * ∏ c ∈ U, (e c).weight i g) (τ U * ν.ω g ^ expo ε i) (region P R) := fun z m => by simp [μ, ← y U m]; ring
  have lev' (c) (k : ℕ) : (e c).slide.Level (μ * ν.ω g ^ k) := fun z y l => by simp [μ, lev c i g z y l, ν.level_ω _ g z y l]
  obtain ⟨N, l⟩ := pow_unbounded_of_one_lt B one_lt_ell
  have key := Trees.divides (μ := μ) (domain_region 𝕜 R) fn sup (ρ := fun c => (e c).weight i g) (fun _ _ => logWeight_le_one ..)
    (fun z m => ⟨mul_pos (pos g rfl z m) (pow_pos (ν.ω_pos ..) _), ν.ω_pos ..⟩)
    (fun U => ((NefOn.of_closure (x U) (t U)).mul ((Koszul.nefOn_of_sup (fn c₀) (sup c₀)).pow _)).congr (y U).symm) (fun c => div c σ i 𝕜) d
    (fun c U r k u z y l => by simp [μ, lev c i g z y l, ν.level_ω _ g z y l, h.prod_slide u]) m N (fun c U k F a b => ?_) E S above 0
  · simp only [twists, pow_zero, mul_one] at key
    obtain ⟨v, s, r, z, rfl⟩ := Submodule.mem_sup.1 (@key f ⟨⟨a, fun z m => by rw [Pi.mul_apply, Finset.prod_apply]; exact b ⟨z, m⟩⟩,
      add_sub_cancel (∑ c ∈ E, u c) f ▸ Submodule.add_mem_sup (Submodule.sum_mem_biSup fun c _ => ⟨(p c).1, fun z m =>
        ((p c).2 ⟨z, m⟩).trans (mul_le_mul_left l.le _)⟩) ⟨mem_Fn.1 (sub_mem (mem_Fn.2 a) (sum_mem fun c _ => mem_Fn.2 (p c).1)), fun z m => by
          rw [Pi.sub_apply, Finset.sum_apply]; exact q ⟨z, m⟩⟩⟩)
    obtain ⟨v, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum (s := E)
      (fun c => Sec 𝕜 (region P R) fun z => μ z * (∏ c ∈ S, (e c).weight i g z) * (e c).weight i g z) v).1 <| by
        convert s using 6 with c j z; rw [Finset.prod_insert fun h => (above c j c h).1 rfl]; simp; ring
    exact ⟨(v ·), fun c => ⟨(v c).2.1, fun z => (v c).2.2 z z.2⟩, fun x => le_of_eq_of_le (by simp) (z.2 x x.2)⟩
  refine (reg c U _ (t U) _ (y U) m k F a fun T => ?_).imp fun _ r => ⟨r.1, fun T => twists_mono (fun z => ?_) _ (r.2 T)⟩
  · have s := (graded_twists (Koszul.mem_of_sup (fn c) (sup c)) _).koszul a T
    simp only [twists, smul_mul_assoc, mul_right_comm μ _ (_ ^ _)] at s b ⊢
    exact h.schwarz (lev' · _) s (b T)
  · exact mul_le_mul_right (mul_le_of_le_one_right' (by rw [Finset.prod_apply]; exact Finset.prod_le_one fun _ _ => logWeight_le_one ..)) _

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [OpensMeasurableSpace H] {L : Cuts K P H}

theorem exists_sum {u : ι → L.Fun} {C} (a : L.Le (∑ c ∈ E, u c) (ρ * ν.weight ε * ∏ c ∈ S, (e c).weight))
    (b : ∀ c, L.Le (u c) fun i g z => size C i * (ρ * ν.weight ε * (e c).weight : σ → H → P → ℝ≥0) i g z) :
    ∃ v : ι → L.Fun, (∀ c, L.Le (v c) (ρ * ν.weight ε * (∏ c ∈ S, (e c).weight) * (e c).weight)) ∧ ∑ c ∈ E, v c = ∑ c ∈ E, u c := by
  have split := h.eventually_split res met lev nef o above
  have m : IsMetric (ρ * ν.weight ε) := met.mul (ν.isMetric ε)
  generalize ρ * ν.weight ε = μ at *
  have w (c) : IsWeight ((e c).weight (σ := σ)) := isWeight_logWeight (e c).edge.1 ..
  have P₁ : ∏ c ∈ S, (e c).weight = fun (i : σ) g z => ∏ c ∈ S, (e c).weight i g z := by ext : 3; simp
  rw [P₁] at a ⊢
  have w' := m.1.mul (.prod (s := S) fun c _ => w c)
  let s (k : Option ι) := k.elim (∑ c ∈ E, u c) u
  let τ (k : Option ι) := k.elim (fun i g z => μ i g z * ∏ c ∈ S, (e c).weight i g z) fun c i g z => size C i * (μ i g z * (e c).weight i g z)
  refine (L.transfer (α := Unit) (s := s) (ρ := τ) (fun _ => .var none) (fun _ => .sum (F := E) fun c _ => .var c)
    (Option.forall.2 ⟨w', fun c => (IsMetric.size C).1.mul (m.1.mul (w c))⟩) (fun c => w'.mul (w c)) (Option.forall.2 ⟨a, b⟩) ?_).imp fun _ k => ⟨k.1, k.2 ()⟩
  filter_upwards [split, ((Cuts.Models.var (L := L) none).sub (.sum (F := E) fun c _ => .var (some c))).null (s := s) (sub_self _) τ] with 𝕜 split null
  filter_upwards [null, L.shadow_obeys 𝕜 s τ] with x null ⟨win, _, le⟩ _ R t η p
  obtain ⟨A, up⟩ := (m.1.eventually_le R L.bounded).exists
  obtain ⟨B, low⟩ := (m.eventually_ge R L.bounded).exists
  obtain ⟨T, small⟩ := (eventually_pow_exponent_le_size (σ := σ) (inv_lt_one_of_one_lt₀ one_lt_ell) (t - A)).exists
  obtain ⟨B', big⟩ := (IsCount.expo (σ := σ) T).size_le_pow (inv_pos.2 ell_pos)
  filter_upwards [((m.step R).prodMk (.pi fun c => (w c).step R)).eventually L.bounded subset_closure (fun i y => Trees.Split 𝕜 S E (y.1 i) (y.2 · i))
    fun g _ => split R g, up, low, small, big, null R (B' + B), eventually_all.2 (le · R)] with i split up low small big null le
  have g := subset_closure (win i)
  obtain ⟨v, k, r⟩ := split _ (win i) (x.f i none) (x.f i ∘ some) (size C i) (expo T i) (le none).1 (fun z => (le none).2 z z.2)
    (fun c => ⟨(le c).1, fun z => (le c).2 z z.2⟩) fun z =>
      le_trans (by simpa [size_add] using null z z.2) (mul_le_mul' big (low _ g z z.2))
  refine ⟨v, fun c => ⟨(k c).1, fun z m => le_mul_of_one_le_of_le (one_le_size.2 p.le) ((k c).2 ⟨z, m⟩)⟩, fun _ _ z m => ?_⟩
  simpa [← size_add] using (r ⟨z, m⟩).trans (mul_le_mul' small (up _ g z m))

end IsForest
end SteinbergRankThree.Bundles
