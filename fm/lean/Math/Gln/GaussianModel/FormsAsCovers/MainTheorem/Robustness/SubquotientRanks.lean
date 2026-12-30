import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.GaugedSpaces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DeepSheafTests

noncomputable section
namespace FormsAsCovers.Summit.Robustness
open CategoryTheory Limits QuaternionForms RamanujanBound GenericFibreTheory.Rational Filter Topology Finset
open Ranks (Stage IsFit IsRank)
open scoped ENNReal
variable {ι : Type} {𝒰 : Ultrafilter ι}

theorem tendsto_limsup (𝒰 : Ultrafilter ι) (f : ι → ℝ≥0∞) : Tendsto f 𝒰 (𝓝 (limsup f 𝒰)) :=
  have h : Tendsto f 𝒰 (𝓝 _) := (𝒰.map f).le_nhds_lim; h.limsup_eq ▸ h

section
variable {R V V' : ι → Type} [∀ i, Ring (R i)] [∀ i, BigLength (R i)] [∀ i, Gauged (R i)] [∀ i, AddCommGroup (V i)] [∀ i, Module (R i) (V i)]
  [∀ i, AddCommGroup (V' i)] [∀ i, Module (R i) (V' i)] {X Y Z X' Y' : ∀ i, Submodule (R i) (V i)}

variable (𝒰 X Y) in
def gap : ℝ≥0∞ := limsup (fun i => Gauged.gauge (X i) (Y i)) 𝒰

variable (X Y) in
theorem tendsto_gap : Tendsto (fun i => Gauged.gauge (X i) (Y i)) 𝒰 (𝓝 (gap 𝒰 X Y)) := tendsto_limsup ..

@[gcongr] theorem gap_mono (x : X ≤ X') (y : Y' ≤ Y) : gap 𝒰 X Y ≤ gap 𝒰 X' Y' := limsup_le_limsup (.of_forall fun i => Gauge.mono _ (x i) (y i))
theorem gap_eq_zero (l : X ≤ Y) : gap 𝒰 X Y = 0 := by simp [gap, Gauge.eq_zero _ (l _)]
@[simp] theorem gap_self : gap 𝒰 X X = 0 := gap_eq_zero le_rfl

variable (X Y Z X' Y')

theorem gap_triangle : gap 𝒰 X Z ≤ gap 𝒰 X Y + gap 𝒰 Y Z :=
  le_of_tendsto_of_tendsto' (tendsto_gap ..) ((tendsto_gap ..).add (tendsto_gap ..)) fun _ => Gauge.triangle ..

theorem gap_sup : gap 𝒰 (X ⊔ X') Y = gap 𝒰 X Y + gap 𝒰 X' (X ⊔ Y) :=
  tendsto_nhds_unique (tendsto_gap ..) (((tendsto_gap X Y).add (tendsto_gap X' (X ⊔ Y))).congr fun _ => (Gauge.sup_left ..).symm)

theorem gap_inf : gap 𝒰 X (Y ⊓ Y') ≤ gap 𝒰 X Y + gap 𝒰 X Y' :=
  le_of_tendsto_of_tendsto' (tendsto_gap ..) ((tendsto_gap ..).add (tendsto_gap ..)) fun _ => Gauge.inf_le_add ..

theorem gap_sup_le : gap 𝒰 (X ⊔ X') Y ≤ gap 𝒰 X Y + gap 𝒰 X' Y := (gap_sup ..).trans_le (add_le_add le_rfl (gap_mono le_rfl le_sup_right))

variable {X Y Z X' Y'} in
theorem gap_null (x : gap 𝒰 X' (X ⊔ Y) = 0) (y : gap 𝒰 Y' Y = 0) : gap 𝒰 (X ⊔ X') (Y ⊔ Y') = gap 𝒰 X Y :=
  le_antisymm ((gap_mono le_rfl le_sup_left).trans (by rw [gap_sup, x, add_zero])) <|
    (gap_triangle X (Y ⊔ Y') Y).trans (by rw [gap_sup Y, sup_idem, y]; simpa using gap_mono le_sup_left le_rfl)

theorem gap_map (u : ∀ i, V i →ₗ[R i] V' i) (W : ∀ i, Submodule (R i) (V' i)) : gap 𝒰 (fun i => (X i).map (u i)) W = gap 𝒰 X fun i => (W i).comap (u i) := by
  simp only [gap, Gauge.map_left]
end

variable {r N : ℕ} {L : ι → Stage r} [∀ i, Gauged (L i).c.R] {V V' : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (L i).c.R (V i)]
  [∀ i, AddCommGroup (V' i)] [∀ i, Module (L i).c.R (V' i)] {φ : ∀ i, (L i).B →+* Module.End (L i).c.R (V i)} {φ' : ∀ i, (L i).B →+* Module.End (L i).c.R (V' i)}

variable (φ) in
abbrev Subs := ∀ i, Sub (L i).𝒜 (φ i)

namespace Subs
variable {A C A₁ : Subs φ} {A' C' : Subs φ'} {u : ∀ i, V i →ₗ[(L i).c.R] V' i} {σ : (∀ i, (L i).Mod) → ℝ}

abbrev row (A : Subs φ) (D : ∀ i, (L i).G) (i : ι) := (A i).row (D i)

abbrev nth (A : Subs φ) (n : ℕ) := row A fun i => n • (L i).h

abbrev sp (A C : Subs φ) (i : ι) : (L i).Mod := (A i).sp (C i)

def IsSteady (A : Subs φ) : Prop := ∀ i, ∀ y ∈ (L i).κ.unit, φ i y.x = 1 ∧ ∀ D, (A i).row (D - y.g) = (A i).row D

theorem IsSteady.sup (a : IsSteady A) (c : IsSteady C) : IsSteady (A ⊔ C) := fun i y m => ⟨(a i y m).1, fun D => congrArg₂ (· ⊔ ·) ((a i y m).2 D) ((c i y m).2 D)⟩
theorem IsSteady.inf (a : IsSteady A) (c : IsSteady C) : IsSteady (A ⊓ C) := fun i y m => ⟨(a i y m).1, fun D => congrArg₂ (· ⊓ ·) ((a i y m).2 D) ((c i y m).2 D)⟩

theorem IsSteady.map (a : IsSteady A) (a' : IsSteady A') (m : ∀ i, IsMap (φ i) (φ' i) (u i)) : IsSteady fun i => (A i).map (m i) :=
  fun i y k => ⟨(a' i y k).1, fun D => congrArg (Submodule.map _) ((a i y k).2 D)⟩

variable (𝒰 N) in
structure Fit (A C : Subs φ) : Prop where
  steady : IsSteady A
  steady' : IsSteady C
  finite (i) : (A i).IsFinite
  bounded : ∀ n ∈ Icc 1 N, gap 𝒰 (nth A n) (nth C n) ≠ ∞

theorem Fit.mono {C₁} (h : Fit 𝒰 N A C) (l : A₁ ≤ A) (k : C ≤ C₁) (s : IsSteady A₁) (t : IsSteady C₁) : Fit 𝒰 N A₁ C₁ :=
  ⟨s, t, fun i => (h.finite i).mono (l i), fun n m => ne_top_of_le_ne_top (h.bounded n m) (gap_mono (fun i => l i _) fun i => k i _)⟩

theorem tendsto_len (fin : ∀ i, (A i).IsFinite) {D} (b : gap 𝒰 (row A D) (row C D) ≠ ∞) :
    Tendsto (fun i => len ((sp A C i).obj (D i))) 𝒰 (𝓝 (gap 𝒰 (row A D) (row C D)).toReal) :=
  ((ENNReal.tendsto_toReal b).comp (tendsto_gap ..)).congr fun i => (fin i).len_sp_obj_eq_toReal.symm

theorem Fit.isFit (h : Fit 𝒰 N A C) : IsFit 𝒰 N (sp A C) := by
  obtain ⟨b, l⟩ := ((Icc 1 N).eventually_all.2 fun n _ => eventually_gt_atTop (gap 𝒰 (nth A n) (nth C n)).toReal).exists
  refine ⟨b, (Icc 1 N).eventually_all.2 fun n m => ((tendsto_len h.finite (h.bounded n m)).eventually_le_const (l n m)).mono fun i l => ⟨l, fun y k => isoError_eq_zero_iff.1 ?_⟩⟩
  obtain ⟨one, e⟩ := h.steady i y k
  rw [isoError_eq, (h.finite i).len_sp_obj_eq_toReal, (h.finite i).len_sp_obj_eq_toReal, (h.finite i).rank_act (by simpa using y.mem), one, e, (h.steady' i y k).2, Module.End.one_eq_id, Submodule.map_id]; ring

variable (𝒰) in
def error (u : ∀ i, V i →ₗ[(L i).c.R] V' i) (A C : Subs φ) (A' C' : Subs φ') (D : ∀ i, (L i).G) : ℝ :=
  (gap 𝒰 (row A D) (row C D)).toReal + (gap 𝒰 (row A' D) (row C' D)).toReal - 2 * (gap 𝒰 (fun i => (row A D i).map (u i)) (row C' D)).toReal

theorem exists_hom (a : ∀ i, (A i).IsFinite) (a' : ∀ i, (A' i).IsFinite) (m : ∀ i, IsMap (φ i) (φ' i) (u i)) (top : ∀ i, (A i).map (m i) ≤ A' i)
    (bot : ∀ i, (C i).map (m i) ≤ C' i) : ∃ f : ∀ i, sp A C i ⟶ sp A' C' i, ∀ D, gap 𝒰 (row A D) (row C D) ≠ ∞ → gap 𝒰 (row A' D) (row C' D) ≠ ∞ →
      Tendsto (fun i => isoError ((f i).app (D i))) 𝒰 (𝓝 (error 𝒰 u A C A' C' D)) := by
  choose f e using fun i => (a i).exists_hom (a' i) (m i) (top i) (bot i)
  refine ⟨f, fun D b b' => ?_⟩
  simp only [isoError_eq, e]
  exact ((tendsto_len a b).add (tendsto_len a' b')).sub
    (((ENNReal.tendsto_toReal (ne_top_of_le_ne_top b' (gap_mono (fun i => top i (D i)) le_rfl))).comp (tendsto_gap ..)).const_mul 2)

variable (h : IsRank 𝒰 N σ)
include h

theorem rank_near (a : Fit 𝒰 N A C) (a' : Fit 𝒰 N A' C') (m : ∀ i, IsMap (φ i) (φ' i) (u i)) (top : ∀ i, (A i).map (m i) ≤ A' i) (bot : ∀ i, (C i).map (m i) ≤ C' i) :
    |σ (sp A C) - σ (sp A' C')| ≤ N * ∑ n ∈ Icc 1 N, error 𝒰 u A C A' C' fun i => n • (L i).h := by
  obtain ⟨f, t⟩ := exists_hom (𝒰 := 𝒰) a.finite a'.finite m top bot
  exact ge_of_tendsto (((continuous_const_mul (N : ℝ)).tendsto _).mono_left (nhdsWithin_le_nhds (s := Set.Ioi _))) <| eventually_nhdsWithin_of_forall fun η l =>
    h.near f a.isFit a'.isFit ((tendsto_finsetSum _ fun n k => t _ (a.bounded n k) (a'.bounded n k)).eventually_le_const l)

theorem rank_almost (a : Fit 𝒰 N A C) (a' : Fit 𝒰 N A' C') (m : ∀ i, IsMap (φ i) (φ' i) (u i))
    (top : ∀ n ∈ Icc 1 N, gap 𝒰 (fun i => (nth A n i).map (u i)) (nth A' n ⊔ nth C' n) = 0) (bot : ∀ n ∈ Icc 1 N, gap 𝒰 (fun i => (nth C n i).map (u i)) (nth C' n) = 0) :
    |σ (sp A C) - σ (sp A' C')| ≤ N * ∑ n ∈ Icc 1 N, error 𝒰 u A C A' C' fun i => n • (L i).h := by
  let X : Subs φ' := A' ⊔ fun i => (A i).map (m i)
  let Y : Subs φ' := C' ⊔ fun i => (C i).map (m i)
  have same (n k) : gap 𝒰 (nth X n) (nth Y n) = gap 𝒰 (nth A' n) (nth C' n) := gap_null (top n k) (bot n k)
  have right (n) (k : n ∈ Icc 1 N) (W) : gap 𝒰 W (nth Y n) = gap 𝒰 W (nth C' n) := by simpa using! gap_null (X := W) (gap_eq_zero bot_le) (bot n k)
  have fit : Fit 𝒰 N X Y := ⟨a'.steady.sup (a.steady.map a'.steady m), a'.steady'.sup (a.steady'.map a'.steady m), fun i => (a'.finite i).sup ((a.finite i).map _),
    fun n k => (same n k).trans_ne (a'.bounded n k)⟩
  have first := rank_near h a fit m (fun _ => le_sup_right) fun _ => le_sup_right
  have second := rank_near (u := fun _ => .id) h a' fit (fun _ _ _ => rfl) (fun _ _ => (Submodule.map_id _).trans_le le_sup_left)
    fun _ _ => (Submodule.map_id _).trans_le le_sup_left
  rw [sum_eq_zero fun n k => by simp only [error, Submodule.map_id]; rw [same n k, right n k]; ring, mul_zero, abs_nonpos_iff, sub_eq_zero] at second
  exact second ▸ first.trans_eq (congrArg _ (sum_congr rfl fun n k => by rw [error, same n k, right n k]; rfl))

theorem rank_ext (a : Fit 𝒰 N A C) (l : A₁ ≤ A) (s : IsSteady A₁) : σ (sp A C) ≤ σ (sp A₁ C) + σ (sp A (A₁ ⊔ C)) := by
  choose f g z e using fun i => (a.finite i).exists_short (l i) (C i)
  exact h.ext (T := fun i => .mk (f i) (g i) (z i)) (.of_forall e) a.isFit (a.mono le_rfl le_sup_right a.steady (s.sup a.steady')).isFit

theorem rank_sum {M M' X : ∀ i, (L i).Mod} (a : IsFit 𝒰 N M) (b : IsFit 𝒰 N M') (x : IsFit 𝒰 N X) (e : ∀ i, X i ≅ M i ⊞ M' i) : σ X = σ M + σ M' := by
  have iso (i D) : IsIso ((e i).hom.app D) := ((GrMod.eval _ _ D).mapIso (e i)).isIso_hom
  have fit : IsFit 𝒰 N fun i => M i ⊞ M' i := x.imp fun _ k => k.mono fun i k n m => ⟨(len_congr (asIso ((e i).hom.app _))).ge.trans (k n m).1, fun y u =>
    have := (k n m).2 y u; .of_isIso_fac_left ((e i).hom.comm ..).symm⟩
  simpa [← h.sum a b, sub_eq_zero] using h.near (η := 0) (fun i => (e i).hom) x fit (.of_forall fun i => (sum_eq_zero fun _ _ => isoError_eq_zero_iff.2 (iso ..)).le)

end Subs
end FormsAsCovers.Summit.Robustness
