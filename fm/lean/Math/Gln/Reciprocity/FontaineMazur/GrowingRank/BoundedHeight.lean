import Gln.Reciprocity.FontaineMazur.GrowingRank.Defs

noncomputable section

open Filter Topology NumberField ValuedModule Matrix
open Fintype (card)

namespace FontaineMazurTheory.Format

variable {F : Type} [Field F] [NumberField F] {α β γ : ℝ → Type} [∀ h, Fintype (α h)] [∀ h, Fintype (β h)]
  [∀ h, Fintype (γ h)] {U U' : ∀ h, Submodule F (α h → F)} {c c' : ℝ}

theorem HeightLE.mono (hU : HeightLE U c) (le : c ≤ c') : HeightLE U c' := fun b lt => hU b (le.trans_lt lt)

theorem HeightLE.congr (hU : HeightLE U c) (eq : ∀ᶠ h in atTop, U h = U' h) : HeightLE U' c := fun b lt =>
  ((hU b lt).and eq).mono fun _ h => h.2 ▸ h.1

theorem HeightLE.of_add (C : ℝ) (hU : ∀ ε > 0, ∀ᶠ h in atTop,
    ∀ X : AdelicModel F, DegAtLeast X (ordinary X.M (U h)) (-(((c + ε) * h + C) * card (α h)))) : HeightLE U c := by
  intro b lt
  have pos : 0 < (b - c) / 2 := by linarith
  filter_upwards [hU _ pos, (tendsto_id.const_mul_atTop pos).eventually_ge_atTop C] with h hU (le : C ≤ _ * h) X
  exact (hU X).mono (by gcongr -(?_ * _); linarith)

theorem HeightLE.of_const (C : ℝ) (hU : ∀ᶠ h in atTop,
    ∀ X : AdelicModel F, DegAtLeast X (ordinary X.M (U h)) (-((c * h + C) * card (α h)))) : HeightLE U c :=
  .of_add C fun ε pos => (hU.and (eventually_ge_atTop 0)).mono fun h ⟨hU, _⟩ X => (hU X).mono (by gcongr; linarith)

theorem heightLE_bot : HeightLE (⊥ : ∀ h, Submodule F (α h → F)) 0 :=
  .of_const 0 (.of_forall fun _ _ => by simpa using degAtLeast_bot)

theorem heightLE_top : HeightLE (⊤ : ∀ h, Submodule F (α h → F)) 0 :=
  .of_const 1 (.of_forall fun _ _ => by simpa using degAtLeast_top)

theorem HeightLE.inf_sup (hU : HeightLE U c) (hU' : HeightLE U' c') :
    HeightLE (U ⊓ U') (c + c') ∧ HeightLE (U ⊔ U') (c + c') := by
  constructor <;> refine .of_add 5 fun ε pos => ?_ <;>
    filter_upwards [hU (c + ε / 2) (by linarith), hU' (c' + ε / 2) (by linarith)] with h h1 h2 X
  · rw [Pi.inf_apply, ordinary_inf]; exact ((h1 X).inf_sup (h2 X)).1.mono (by linarith)
  · rw [Pi.sup_apply, ordinary_sup]; exact ((h1 X).inf_sup (h2 X)).2.mono (by linarith)

theorem HeightLE.copies (hU : HeightLE U c) (e : ∀ h, β h × α h ≃ γ h) : HeightLE (fun h => copies (e h) (U h)) c :=
  fun b lt => (hU b lt).mono fun h hU X => by
    rw [ordinary_copies, ← Fintype.card_congr (e h)]
    exact (DegAtLeast.tile _ fun _ => hU X).mono (le_of_eq (by simp; ring))

theorem HeightLE.rescale (hU : HeightLE U c) {t : ℝ} (pos : 0 < t) : HeightLE (fun h => U (t * h)) (c * t) := fun b lt =>
  ((tendsto_id.const_mul_atTop pos).eventually (hU (b / t) ((lt_div_iff₀ pos).2 lt))).mono fun h hU X =>
    (hU X).mono (le_of_eq (show _ = -(b / t * (t * h) * card (α (t * h))) by field_simp))

theorem heightLE_ker_range {t : ∀ h, Matrix (α h) (α h) (𝓞 F)} (C : ℝ) (hc : 0 ≤ c)
    (rows : ∀ᶠ h in atTop, ∀ j, (t h).rowNorm j ≤ C * Real.exp (c * h)) :
    HeightLE (fun h => LinearMap.ker ((t h).mapAlgebraMap F).mulVecLin) c ∧
      HeightLE (fun h => LinearMap.range ((t h).mapAlgebraMap F).mulVecLin) c := by
  constructor <;> refine .of_const (|C| + 5) ?_
  all_goals
    filter_upwards [rows, eventually_ge_atTop 0] with h rows pos X
    have one : 1 ≤ Real.exp (c * h) := Real.one_le_exp (by positivity)
    have := (degAtLeast_top (X := X)).ops degAtLeast_bot (t := t h) (R := Real.exp (|C| + c * h))
      (Real.one_le_exp (by positivity)) fun j => by
        grw [rows j, Real.exp_add, ← Real.add_one_le_exp |C|, ← le_abs_self C]
        linarith
    rw [Real.log_exp] at this
  · rw [ordinary_ker]; exact this.1.mono (by linarith)
  · rw [ordinary_range]; exact this.2.mono (by linarith)

theorem heightLE_pi (s : ∀ h, Set (α h)) : HeightLE (α := α) (fun h => Submodule.pi (s h) fun _ => (⊥ : Submodule F F)) 0 := by
  classical
  refine (heightLE_ker_range (t := fun h => diagonal fun i => if i ∈ s h then 1 else 0) 1 le_rfl
    (.of_forall fun h j => ?_)).1.congr (.of_forall fun h => ?_)
  · rw [rowNorm, Finset.sum_eq_single j (fun i _ ne => by simp [house, ne.symm]) (by simp)]
    by_cases c : j ∈ s h <;> simp [c, house]
  · ext x
    refine funext_iff.trans (forall_congr' fun i => ?_)
    change ((diagonal _).map (algebraMap (𝓞 F) F) *ᵥ x) i = 0 ↔ (i ∈ s h → x i = 0)
    rw [diagonal_map (_root_.map_zero _), mulVec_diagonal]
    by_cases c : i ∈ s h <;> simp [c]

namespace Moderate

theorem bot : Moderate (⊥ : ∀ h, Submodule F (α h → F)) := ⟨_, heightLE_bot⟩

theorem top : Moderate (⊤ : ∀ h, Submodule F (α h → F)) := ⟨_, heightLE_top⟩

theorem pi (s : ∀ h, Set (α h)) : Moderate (α := α) fun h => Submodule.pi (s h) fun _ => (⊥ : Submodule F F) := ⟨_, heightLE_pi s⟩

theorem inf : Moderate U → Moderate U' → Moderate (U ⊓ U') := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, (h.inf_sup h').1⟩

theorem sup : Moderate U → Moderate U' → Moderate (U ⊔ U') := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, (h.inf_sup h').2⟩

theorem congr (hU : Moderate U) (eq : ∀ᶠ h in atTop, U h = U' h) : Moderate U' := hU.imp fun _ h => h.congr eq

theorem copies (hU : Moderate U) (e : ∀ h, β h × α h ≃ γ h) : Moderate fun h => copies (e h) (U h) :=
  hU.imp fun _ h => h.copies e

theorem rescale (hU : Moderate U) {t : ℝ} (pos : 0 < t) : Moderate fun h => U (t * h) := ⟨_, hU.choose_spec.rescale pos⟩

theorem finset_inf {J : Type*} (s : Finset J) {U : J → ∀ h, Submodule F (α h → F)} (h : ∀ j, Moderate (U j)) :
    Moderate (s.inf U) := Finset.inf_induction top (fun _ h _ => h.inf) fun j _ => h j

end Moderate

end FontaineMazurTheory.Format
