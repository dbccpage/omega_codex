import Gln.GaussianModel.Ramanujan.Stability.Basic
import Gln.GaussianModel.Ramanujan.Stability.Norm

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits Filter Topology
open scoped ENNReal

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {D' : Type*} [Category D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']

section
variable {A : ℕ → D} [HasCoproduct A] (f : ∀ n, A n ⟶ A (n + 1)) {L E : D}

def hocolimMap : ∐ A ⟶ ∐ A := Sigma.desc fun n => Sigma.ι A n - f n ≫ Sigma.ι A (n + 1)

def IsHocolim (i : ∀ n, A n ⟶ L) : Prop := IsTri (hocolimMap f) (Sigma.desc i)

theorem exists_isHocolim : ∃ (L : D) (i : ∀ n, A n ⟶ L), IsHocolim f i := by
  obtain ⟨L, g, t⟩ := IsTri.cone (hocolimMap f)
  exact ⟨L, fun n => Sigma.ι A n ≫ g, by unfold IsHocolim; convert t; ext; simp⟩

namespace IsHocolim
variable {f} {i : ∀ n, A n ⟶ L}

@[reassoc] theorem comm (h : IsHocolim f i) (n : ℕ) : f n ≫ i (n + 1) = i n := by
  symm; simpa [hocolimMap, sub_eq_zero] using Sigma.ι A n ≫= IsTri.zero h

theorem desc (h : IsHocolim f i) (u : ∀ n, A n ⟶ E) (c : ∀ n, f n ≫ u (n + 1) = u n) : ∃ v : L ⟶ E, ∀ n, i n ≫ v = u n :=
  (IsTri.desc h (Sigma.desc u) (by ext; simp [hocolimMap, c])).imp fun v e n => by simpa using Sigma.ι A n ≫= e

theorem map (h : IsHocolim f i) (F : D ⥤ D') [F.CommShift ℤ] [F.IsTriangulated] [HasCoproduct fun n => F.obj (A n)]
    [PreservesColimit (Discrete.functor A) F] : IsHocolim (A := fun n => F.obj (A n)) (fun n => F.map (f n)) fun n => F.map (i n) := by
  refine (IsTri.map h F).of_iso (asIso (sigmaComparison F A)).symm (asIso (sigmaComparison F A)).symm (.refl _) ?_ (by simp)
  simp only [Iso.symm_hom, asIso_inv, IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
  ext; simp [hocolimMap]

end IsHocolim
end

section
variable {A : ℕ → D} [HasProduct A] (f : ∀ n, A (n + 1) ⟶ A n) {L E : D}

def holimMap : ∏ᶜ A ⟶ ∏ᶜ A := Pi.lift fun n => Pi.π A n - Pi.π A (n + 1) ≫ f n

def IsHomotopyLimit (p : ∀ n, L ⟶ A n) : Prop := IsTri (Pi.lift p) (holimMap f)

theorem exists_isHomotopyLimit : ∃ (L : D) (p : ∀ n, L ⟶ A n), IsHomotopyLimit f p := by
  obtain ⟨L, g, t⟩ := IsTri.cocone (holimMap f)
  exact ⟨L, fun n => g ≫ Pi.π A n, by unfold IsHomotopyLimit; convert t; ext; simp⟩

namespace IsHomotopyLimit
variable {f} {p : ∀ n, L ⟶ A n}

@[reassoc] theorem comm (h : IsHomotopyLimit f p) (n : ℕ) : p (n + 1) ≫ f n = p n := by
  symm; simpa [holimMap, sub_eq_zero] using IsTri.zero h =≫ Pi.π A n

theorem lift (h : IsHomotopyLimit f p) (u : ∀ n, E ⟶ A n) (c : ∀ n, u (n + 1) ≫ f n = u n) : ∃ v : E ⟶ L, ∀ n, v ≫ p n = u n :=
  (IsTri.lift h (Pi.lift u) (by ext; simp [holimMap, c])).imp fun v e n => by simpa using e =≫ Pi.π A n

theorem map (h : IsHomotopyLimit f p) (F : D ⥤ D') [F.CommShift ℤ] [F.IsTriangulated] [HasProduct fun n => F.obj (A n)]
    [PreservesLimit (Discrete.functor A) F] : IsHomotopyLimit (A := fun n => F.obj (A n)) (fun n => F.map (f n)) fun n => F.map (p n) :=
  (IsTri.map h F).of_iso (.refl _) (asIso (piComparison F A)) (asIso (piComparison F A)) (by simp) (by ext; simp [holimMap])

end IsHomotopyLimit
end

namespace Slicing.Complete
variable {σ τ : Slicing D} {μ ν : D → ℝ} {c c' ε : ℝ}

theorem of_bounded (h : σ.Complete μ) (b : ∀ A : ℕ → D, τ.Bounded A → σ.Bounded A) : τ.Complete μ :=
  ⟨h.toIsNorm, fun A f _ k => h.colimit A f (b A k), fun A f _ k => h.limit A f (b A k)⟩

theorem of_turns (h : σ.Complete μ) (t : σ.Turns τ id ε) : τ.Complete μ := h.of_bounded fun _ => t.symm.bounded

theorem of_le (h : σ.Complete μ) (n : IsNorm ν) (l : ∀ E, μ E ≤ c * ν E) (l' : ∀ E, ν E ≤ c' * μ E) : σ.Complete ν := by
  have a (E) : μ E ≤ |c| * ν E := (l E).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (n.nonneg _))
  have p : 0 < max c' 1 := by positivity
  have b {A B : D} {f : A ⟶ B} {ε} (k : ConeLE μ f (ε / max c' 1)) : ConeLE ν f ε :=
    (k.of_le p.le fun E => (l' E).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (h.nonneg _))).mono (mul_div_cancel₀ _ p.ne').le
  refine ⟨n, fun A f δ k s d => ?_, fun A f δ k s d => ?_⟩
  · obtain ⟨L, i, x, y, z⟩ := h.colimit A f k (s.mul_left |c|) fun n => (d n).of_le (abs_nonneg c) a
    exact ⟨L, i, x, fun ε e => (y _ (div_pos e p)).mono fun _ => b, z⟩
  · obtain ⟨L, i, x, y, z⟩ := h.limit A f k (s.mul_left |c|) fun n => (d n).of_le (abs_nonneg c) a
    exact ⟨L, i, x, fun ε e => (y _ (div_pos e p)).mono fun _ => b, z⟩

end Slicing.Complete

variable [Sized D] {A B C : D} {f : A ⟶ B} {g : B ⟶ C}

def coneSize (f : A ⟶ B) : ℝ≥0∞ := esize (IsTri.cone f).choose

theorem IsTri.coneSize (t : IsTri f g) : coneSize f = esize C := esize_iso ((IsTri.cone f).choose_spec.choose_spec.cone_unique t).choose

theorem IsTri.coneSize' (t : IsTri f g) : RamanujanBound.coneSize g = esize A := by rw [t.rot.choose_spec.coneSize, esize_shift]

theorem isFin_iff_of_coneSize (h : coneSize f < ∞) : isFin D A ↔ isFin D B :=
  have t := (IsTri.cone f).choose_spec.choose_spec.isExt
  ⟨(t.fin₂ · h), (t.fin₁ · h)⟩

theorem FinPart.coneLE_iff {A B : FinPart D} {f : A ⟶ B} {δ : ℝ} : ConeLE (‖·‖) f δ ↔ 0 ≤ δ ∧ coneSize f.hom ≤ .ofReal δ := by
  obtain ⟨C, g, t⟩ := IsTri.cone f
  rw [isNorm.coneLE_iff t, (isTri_iff.1 t).coneSize, ← ofReal_norm]
  exact ⟨fun h => ⟨(norm_nonneg C).trans h, ENNReal.ofReal_le_ofReal h⟩, fun h => (ENNReal.ofReal_le_ofReal_iff h.1).1 h.2⟩

variable [HasCoproducts.{0} D] [HasProductsOfShape ℕ D]

structure Slicing.Milnor (σ : Slicing (FinPart D)) : Prop where
  colimit {A : ℕ → FinPart D} {f : ∀ n, (A n).obj ⟶ (A (n + 1)).obj} {L : D} {i : ∀ n, (A n).obj ⟶ L} : σ.Bounded A →
    ∑' n, coneSize (f n) ≠ ∞ → IsHocolim (A := fun n => (A n).obj) f i → Tendsto (fun n => coneSize (i n)) atTop (𝓝 0)
  limit {A : ℕ → FinPart D} {f : ∀ n, (A (n + 1)).obj ⟶ (A n).obj} {L : D} {p : ∀ n, L ⟶ (A n).obj} : σ.Bounded A →
    ∑' n, coneSize (f n) ≠ ∞ → IsHomotopyLimit (A := fun n => (A n).obj) f p → Tendsto (fun n => coneSize (p n)) atTop (𝓝 0)

namespace Slicing.Milnor
variable {σ τ : Slicing (FinPart D)} {A : ℕ → FinPart D} {L : D}

theorem of_bounded (h : σ.Milnor) (b : ∀ A : ℕ → FinPart D, τ.Bounded A → σ.Bounded A) : τ.Milnor :=
  ⟨fun k => h.colimit (b _ k), fun k => h.limit (b _ k)⟩

theorem of_turns {ε : ℝ} (h : σ.Milnor) (t : σ.Turns τ id ε) : τ.Milnor := h.of_bounded fun _ => t.symm.bounded

theorem fin_colimit (h : σ.Milnor) {f : ∀ n, (A n).obj ⟶ (A (n + 1)).obj} {i : ∀ n, (A n).obj ⟶ L} (b : σ.Bounded A)
    (s : ∑' n, coneSize (f n) ≠ ∞) (t : IsHocolim (A := fun n => (A n).obj) f i) : isFin D L :=
  have ⟨n, k⟩ := ((h.colimit b s t).eventually_lt_const ENNReal.zero_lt_top).exists
  (isFin_iff_of_coneSize k).1 (A n).property

theorem fin_limit (h : σ.Milnor) {f : ∀ n, (A (n + 1)).obj ⟶ (A n).obj} {p : ∀ n, L ⟶ (A n).obj} (b : σ.Bounded A)
    (s : ∑' n, coneSize (f n) ≠ ∞) (t : IsHomotopyLimit (A := fun n => (A n).obj) f p) : isFin D L :=
  have ⟨n, k⟩ := ((h.limit b s t).eventually_lt_const ENNReal.zero_lt_top).exists
  (isFin_iff_of_coneSize k).2 (A n).property

theorem complete (h : σ.Milnor) : σ.Complete (‖·‖) := by
  have S {A B : ℕ → FinPart D} {f : ∀ n, A n ⟶ B n} {δ} (s : Summable δ) (d : ∀ n, ConeLE (‖·‖) (f n) (δ n)) :
      ∑' n, coneSize (f n).hom ≠ ∞ := ne_top_of_le_ne_top s.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun n => (FinPart.coneLE_iff.1 (d n)).2)
  have T {A B : ℕ → FinPart D} {f : ∀ n, A n ⟶ B n} (t : Tendsto (fun n => coneSize (f n).hom) atTop (𝓝 0)) (ε) (e : 0 < ε) :
      ∀ᶠ n in atTop, ConeLE (‖·‖) (f n) ε := (t.eventually_le_const (ENNReal.ofReal_pos.2 e)).mono fun _ k => FinPart.coneLE_iff.2 ⟨e.le, k⟩
  refine ⟨FinPart.isNorm, fun A f δ b s d => ?_, fun A f δ b s d => ?_⟩
  · obtain ⟨L, i, t⟩ := exists_isHocolim (A := fun n => (A n).obj) fun n => (f n).hom
    refine ⟨⟨L, h.fin_colimit b (S s d) t⟩, fun n => ObjectProperty.homMk (i n), fun n => ObjectProperty.hom_ext _ (t.comm n),
      T (h.colimit b (S s d) t), fun E u c => ?_⟩
    obtain ⟨v, e⟩ := t.desc (fun n => (u n).hom) fun n => congr($(c n).hom)
    exact ⟨ObjectProperty.homMk v, fun n => ObjectProperty.hom_ext _ (e n)⟩
  · obtain ⟨L, i, t⟩ := exists_isHomotopyLimit (A := fun n => (A n).obj) fun n => (f n).hom
    refine ⟨⟨L, h.fin_limit b (S s d) t⟩, fun n => ObjectProperty.homMk (i n), fun n => ObjectProperty.hom_ext _ (t.comm n),
      T (h.limit b (S s d) t), fun E u c => ?_⟩
    obtain ⟨v, e⟩ := t.lift (fun n => (u n).hom) fun n => congr($(c n).hom)
    exact ⟨ObjectProperty.homMk v, fun n => ObjectProperty.hom_ext _ (e n)⟩

end Slicing.Milnor
end RamanujanBound
