import Gln.GaussianModel.FormsAsCovers.RankModules.Charts.GoodSubsheaves

noncomputable section
namespace FormsAsCovers.Labels
open CategoryTheory Limits RamanujanBound GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Filter Topology Chart
open FormsAsCovers.Tuples.Stable (exc_img_img_le)

def spread (J : Type) [Fintype J] (β : ℝ) (size : ℝ → ℕ) : ℝ := Fintype.card J * (5 * size (margin β) + 2 / margin β)

namespace Twists
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D} {J : Type} [Fintype J] {β l γ ζ : ℝ} {size : ℝ → ℕ} {L : Lin} [Ranked L]
  {W : Twists σ J β size} {M : D} {I : Type} {𝒱 : Filter I} [𝒱.NeBot] (Φ : LimChart (W.total M) L σ 𝒱) {𝔽 : Formulas (W.total M)} {Y : L.Sub Unit}

theorem exists_near (reg : W.Regular M) (hl : l ∈ Set.Icc (1 / 4) 4) (low : ∀ C : W.Good M, -γ ≤ W.tilt l C.obj / σ.rk 0 (W.total M))
    (first : End.of (W.act M (𝟙 (W.T W.first))) ∈ 𝔽.ring) (sec : ∀ s ∈ W.sec W.first W.last, End.of (W.act M s) ∈ 𝔽.ring)
    (y : Y ∈ closure (images Φ 𝔽)) (keeps : ∀ {a b} s, (∀ i, s i ∈ W.sec a b) → Keeps (oper Φ s) Y) (pos : 0 < ζ) :
    ∃ B, (∀ i, IsClosure 𝔽 (B i)) ∧ growth Φ l (space Φ B) ∈ Set.Icc (-γ) (growth Φ l Y + ζ) ∧
      dist Y (space Φ B) ≤ spread J β size * (growth Φ l Y + γ + ζ) := by
  obtain ⟨B, m, -, u, v⟩ := round_closure Φ reg first sec y (fun s m => (excess_eq_zero₂.2 (keeps s m)).le) (ρ' := ζ / 5) (by positivity)
    (C := fun _ => .whole reg) fun _ => show 𝔽.Mem (W.rows (𝟙 M)) from rows_id (W := W) ▸ 𝔽.id
  have top : space Φ (fun _ => .whole reg) = ⊤ := (congrArg (Φ.sub (B := fun _ => W.total M)) (funext fun _ => rows_id)).trans Φ.sub_id
  rw [top, excess_eq_zero₂.2 (img_mono le_top), zero_add] at u
  have semi := ge_of_tendsto' (tendsto_growth Φ reg l B) fun _ => low _
  let p := oper Φ fun _ => 𝟙 (W.T W.first); let q := oper Φ fun _ => 𝟙 (W.T W.last)
  have v' := (rk_le_rk_add_excess (img q (space Φ B)) (img q Y)).trans (add_le_add le_rfl v)
  have w : l * (rk (img p Y) - rk (img p (space Φ B))) ≤ 4 * (ζ / 5) :=
    (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 ((rk_le_rk_add_excess ..).trans (add_le_add le_rfl u))) (by linarith [hl.1])).trans (by grw [hl.2])
  have e X : growth Φ l X = rk (img q X) - l * rk (img p X) := rfl
  have le : growth Φ l (space Φ B) ≤ growth Φ l Y + ζ := by linarith [e Y, e (space Φ B)]
  have a : exc (img p (space Φ B)) (img p Y) ≤ 4 * (growth Φ l Y + γ + ζ) := by
    have : l * exc (img p (space Φ B)) (img p Y) ≤ growth Φ l Y + γ + ζ := by
      rw [excess_swap₂]; linarith [e Y, e (space Φ B), mul_le_mul hl.2 (show exc (img p Y) (img p (space Φ B)) ≤ _ from u) (exc_nonneg ..) (by simp)]
    linarith [mul_le_mul_of_nonneg_right hl.1 (exc_nonneg (img p (space Φ B)) (img p Y))]
  have b : exc (img q Y) (space Φ B) ≤ growth Φ l Y + γ + ζ := (excess_mono₃ le_rfl (show img q _ ≤ _ from keeps_space _ B)).trans <| by
    rw [excess_swap₂]; linarith [e Y, e (space Φ B), show exc (img q (space Φ B)) (img q Y) ≤ _ from v]
  obtain ⟨s, ms, gen⟩ := gen_space Φ reg
  obtain ⟨t, mt, cogen⟩ := cogen_space Φ reg
  have x := le_on_closure (gen l hl.2 _ low B (𝔽 := 𝔽)) (by fun_prop) (by fun_prop) y
  have z := le_on_closure (cogen l hl.1 _ low B (𝔽 := 𝔽)) (by fun_prop) (by have := continuous_img (L := L); fun_prop) y
  have gap : (growth Φ l (space Φ B) - -γ) / margin β ≤ (growth Φ l Y + γ + ζ) / margin β :=
    div_le_div_of_nonneg_right (by linarith) W.margin_mem.1.le
  have a i n : exc (img (oper Φ fun _ => s i n) (space Φ B)) Y ≤ 4 * (growth Φ l Y + γ + ζ) := (excess_mono₃ le_rfl (keeps _ fun _ => ms i n)).trans <| by
    simpa only [← img_mul, p, oper_mul, Category.id_comp] using (exc_img_img_le (oper Φ fun _ => s i n) ..).trans a
  have b i n : exc (img (oper Φ fun _ => t i n) Y) (space Φ B) ≤ growth Φ l Y + γ + ζ := le_trans (excess_mono₃ (by
    simpa only [← img_mul, q, oper_mul, Category.comp_id] using img_mono (a := q) (keeps _ fun _ => mt i n)) le_rfl) b
  refine ⟨B, m, ⟨semi, le⟩, ?_⟩
  grw [dist_eq_excess_add_excess, x, z, Finset.sum_le_sum fun i _ => add_le_add (Finset.sum_le_sum fun n _ => a i n) gap,
    Finset.sum_le_sum fun i _ => add_le_add (Finset.sum_le_sum fun n _ => b i n) gap]
  simp only [spread, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; exact le_of_eq (by ring)

end Twists
end FormsAsCovers.Labels
