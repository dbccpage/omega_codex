import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.Ulrich.Monomials
import Mathlib.Data.Finsupp.Interval
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers.Ulrich
open Filter Topology Finset
variable {S ι I : Type} [Ring S] [Algebra ℂ S] [HasDim S] {t : ℂ} (f : Bool) (j : ι) (γ : Bool → ι → ℤ) (a : ι →₀ ℕ)

def step : (ι →₀ ℕ) →+ Bool → ι → ℤ where
  toFun a g j := if g = f then a j else 0
  map_zero' := by ext; simp
  map_add' _ _ := by ext g; by_cases h : g = f <;> simp [h]

@[simp] theorem step_apply (g) : step f a g j = if g = f then (a j : ℤ) else 0 := rfl

variable [DecidableEq ι]

theorem step_single (n) : step f (.single j n) = Pi.single f (Pi.single j (n : ℤ)) := by
  ext g k; by_cases h : g = f <;> by_cases k = j <;> simp [*]

namespace Stage
variable (s : Stage S ι t)

def pt : Pt (s.X → ℂ) := piPt (s.P f j)

variable {f j γ} in
theorem act_mem {n r Φ} (h : IsCoord (s.pt f j) n r) (m : Φ ∈ s.W γ) : act S _ r Φ ∈ s.W (γ + step f (.single j n)) := by
  rw [step_single]; cases h
  exacts [((s.mem_iff f j).1 m).1, ((s.mem_iff f j).1 m).2, s.η_mem f j m]

abbrev times (A : Submodule S (s.X → s.M)) := A.map (act S _ (s.pt f j).x₀) ⊔ A.map (act S _ (s.pt f j).x₁)

theorem koszul : 2 * realDim (s.W γ) ≤ realDim (s.times f j (s.W γ)) + realDim (s.W (γ - step f (.single j 1))) := by
  let F := (act S s.M (s.pt f j).x₀).coprod (act S _ (s.pt f j).x₁)
  let G := (act S s.M (s.pt f j).x₁).prod (-act S _ (s.pt f j).x₀)
  have l : (s.W γ).prod (s.W γ) ⊓ F.ker ≤ (s.W (γ - step f (.single j 1))).map G := by
    rintro ⟨A, B⟩ ⟨⟨a, b⟩, e⟩
    have (x : s.X) : ∃ v, (s.P f j x).x₀ • v = -B x ∧ (s.P f j x).x₁ • v = A x := by
      have e : (s.P f j x).x₀ • A x + (s.P f j x).x₁ • B x = 0 := congrFun e x
      obtain ⟨u, v, h⟩ := Semifield.isCoprime_iff.2 (s.ne_zero f j x)
      exact ⟨v • A x - u • B x, by linear_combination (norm := module) v • e - h • B x, by linear_combination (norm := module) h • A x - u • e⟩
    choose Φ h k using this
    refine ⟨Φ, (s.mem_iff f j).2 ?_, by ext <;> simp [G, pt, h, k]⟩
    simp only [h, k, step_single, Nat.cast_one, sub_add_cancel]; exact ⟨(s.W γ).neg_mem b, a⟩
  have := realDim_map_add_realDim_inf_ker F ((s.W γ).prod (s.W γ))
  rw [LinearMap.map_coprod_prod, realDim_prod] at this
  linarith [(realDim_mono l).trans (realDim_map_le ..)]

variable [Fintype ι]

abbrev span := ⨆ d : Iic a, (s.W γ).map (act S _ (mono (s.pt f) a d))

theorem le_span {a d} (h : d ≤ a) : (s.W γ).map (act S _ (mono (s.pt f) a d)) ≤ s.span f γ a := le_iSup_of_le ⟨d, mem_Iic.2 h⟩ le_rfl

theorem times_span : s.times f j (s.span f γ a) ≤ s.span f γ (a + .single j 1) := by
  have (i : ℕ) (h : i ≤ 1) : (s.span f γ a).map (act S _ (mono (s.pt f) (.single j 1) (.single j i))) ≤ s.span f γ (a + .single j 1) := by
    rw [Submodule.map_iSup]
    have l := Finsupp.single_mono (i := j) h
    refine iSup_le fun d => le_trans ?_ (s.le_span f γ (add_le_add (mem_Iic.1 d.2) l))
    rintro _ ⟨_, ⟨Φ, m, rfl⟩, rfl⟩
    exact ⟨Φ, m, by rw [mono_add _ (mem_Iic.1 d.2) l, mul_comm]; exact funext fun _ => mul_smul ..⟩
  simp only [mono_single] at this
  exact sup_le (by simpa using this 0) (by simpa using this 1)

end Stage

variable [Fintype ι]

theorem card_Iic : #(Iic a) = ∏ j, (a j + 1) := by simpa [Finsupp.card_Iic] using prod_subset (subset_univ _) (by simp)

variable {l : Filter I} {s : I → Stage S ι t} (c : Counts l s) {γ} (h : ∀ j, γ true j + γ false j = 1)
include c

theorem Counts.tendsto' (m : ι → ℕ) (h : ∀ j, γ true j + γ false j = m j) : Tendsto (fun n => realDim ((s n).W γ) / (s n).κ) l (𝓝 (∏ j, (m j : ℝ))) := by
  simpa [← Int.cast_add, h] using c.tendsto (γ := γ) (by simp [h])

include h

theorem Counts.tendsto_excess : Tendsto (fun n => excess ((s n).W (γ + step f a)) ((s n).span f γ a) / (s n).κ) l (𝓝 0) := by
  obtain ⟨a, rfl⟩ := Multiset.toFinsupp.surjective a
  induction a using Multiset.induction with
  | empty =>
    rw [map_zero, map_zero, add_zero]
    refine tendsto_const_nhds.congr fun n => ?_
    rw [excess_of_le fun Φ m => (s n).le_span f γ le_rfl ⟨Φ, m, by ext; simp⟩, zero_div]
  | cons j a i =>
    rw [← Multiset.singleton_add, add_comm _ a, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]
    generalize a.toFinsupp = a at *
    have w (k : ℕ) {δ : Bool → ι → ℤ} (e : ∀ i, δ true i + δ false i = a i + if i = j then k else 1) :
        Tendsto (fun n => realDim ((s n).W δ) / (s n).κ) l (𝓝 ((a j + k) * ∏ i ∈ {j}ᶜ, (a i + 1 : ℝ))) := by
      convert c.tendsto' (fun i => a i + if i = j then k else 1) (γ := δ) (by simpa using e) using 2
      rw [Fintype.prod_eq_mul_prod_compl j]; congr! 1; simp; exact prod_congr rfl (by simp +contextual)
    have := (((w 2 (δ := γ + step f (a + .single j 1)) ?_).add (w 0 (δ := γ + step f a - step f (.single j 1)) ?_)).sub
      ((w 1 (δ := γ + step f a) ?_).const_mul 2)).add (i.const_mul 2)
    · refine squeeze_zero (fun n => div_nonneg (by simp) (s n).κ_pos.le) (fun n => ?_) (this.trans_eq (by congr 1; push_cast; ring))
      simp only [← mul_div_assoc, ← add_div, ← sub_div]
      refine div_le_div_of_nonneg_right ?_ (s n).κ_pos.le
      rw [map_add, ← add_assoc]
      grw [← (s n).times_span, excess_triangle _ ((s n).times f j ((s n).W (γ + step f a))), excess_sup_sup_le, excess_map_le, excess_map_le,
        excess_of_ge (sup_le (Submodule.map_le_iff_le_comap.2 fun _ => (s n).act_mem .x₀) (Submodule.map_le_iff_le_comap.2 fun _ => (s n).act_mem .x₁))]
      linarith [(s n).koszul f j (γ + step f a)]
    all_goals intro i; have := h i; cases f <;> simp [Finsupp.single_apply] <;> grind

theorem Counts.tendsto_ker : Tendsto (fun n => realDim (comb ((s n).W γ).subtype fun d : Iic a => mono ((s n).pt f) a d).ker / (s n).κ) l (𝓝 0) := by
  have := (((c.tendsto' 1 h).const_mul (#(Iic a) : ℝ)).sub (c.tendsto' (a · + 1) (γ := γ + step f a) (by cases f <;> simp <;> grind))).add
    (c.tendsto_excess f a h)
  refine squeeze_zero (fun n => div_nonneg (by simp) (s n).κ_pos.le) (fun n => ?_) (this.trans_eq (by simp [card_Iic]))
  simp only [← mul_div_assoc, ← add_div, ← sub_div]
  refine div_le_div_of_nonneg_right ?_ (s n).κ_pos.le
  have := realDim_range_add_ker (comb ((s n).W γ).subtype fun d : Iic a => mono ((s n).pt f) a d)
  rw [range_comb, Submodule.range_subtype, realDim_top_fun, realDim_top, Nat.card_eq_finsetCard] at this
  linarith [realDim_le_add_excess ((s n).W (γ + step f a)) ((s n).span f γ a)]
