import Gln.GaussianModel.FormsAsCovers.PresentedModules.Defs
import Gln.GaussianModel.FormsAsCovers.GenericFibre.TestFunctions.CrossingNumbers

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Language
open CategoryTheory Limits RamanujanBound Finset GenericFibreTheory GenericFibreTheory.Test FormsAsCovers.Sheaf
open FormsAsCovers.Shear.Good (Short)
attribute [local instance] Abelian.hasFiniteBiproducts

section
variable {C : Type*} [Category C] [Abelian C] [SemiLength C] {X Y Z X' Y' : C}

theorem abs_rank_le (f : X ⟶ Y) (f' : X' ⟶ Y') (α : X ⟶ X') (β : Y ⟶ Y') :
    |rank f - rank f'| ≤ isoError α + isoError β + rank (f ≫ β - α ≫ f') := by
  have := abs_le.1 (abs_rank_sub_le (f ≫ β) (α ≫ f'))
  rw [abs_le]
  constructor <;> linarith [isoError_eq α, isoError_eq β, rank_sylvester f β, rank_sylvester α f', rank_comp_le_left f β, rank_comp_le_right α f',
    rank_le_src α, rank_le_tgt α, rank_le_src β, rank_le_tgt β]

theorem rank_le_sum_π {ι : Type} [Fintype ι] {Y : ι → C} (f : X ⟶ ⨁ Y) : rank f ≤ ∑ i, rank (f ≫ biproduct.π Y i) := by
  conv_lhs => rw [← Category.comp_id f, ← biproduct.total, Preadditive.comp_sum]
  exact (rank_sum_le ..).trans (sum_le_sum fun i _ => Category.assoc f .. ▸ rank_comp_le_left ..)

def gap (f : X ⟶ Y) (p : Y ⟶ Z) : ℝ := len X + len Y + len Z - 2 * (rank f + rank p - rank (f ≫ p))

theorem gap_eq_zero {T : ShortComplex C} (h : T.ShortExact) : gap T.f T.g = 0 := by
  have := h.mono_f; have := h.epi_g
  rw [gap, T.zero, RamanujanBound.rank_zero, rank_of_mono, rank_of_epi, len_add T h]; ring

theorem exists_short (f : X ⟶ Y) (p : Y ⟶ Z) : ∃ X' Z', Short X' Y Z' ∧ ∀ (u : C → ℝ) (L : ℝ), (∀ {A B} (f : A ⟶ B), |u A - u B| ≤ L * isoError f) →
    |u X + u Z - (u X' + u Z')| ≤ L * gap f p := by
  refine ⟨kernel p, Abelian.coimage p, ⟨_, _, _, shortExact_cokernel (kernel.ι p)⟩, fun u L h => ?_⟩
  have a := h (kernel.ι (f ≫ p)); have c := h (Abelian.factorThruCoimage p)
  have b := h (kernel.lift p (kernel.ι (f ≫ p) ≫ f) (by simp))
  rw [isoError_eq, rank_of_mono] at a c
  rw [isoError_eq, ← rank_comp_mono _ (kernel.ι p), kernel.lift_ι, eq_sub_of_add_eq' (eq_sub_iff_add_eq.1 (rank_comp_eq f p))] at b
  simp only [len_kernel, len_coimage, abs_le, gap] at a b c ⊢
  constructor <;> linarith
end

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r} {g : G}
  {𝓜 C : Type*} [Category 𝓜] [Abelian 𝓜] [Category C] [Abelian C] [SemiLength C] {b : ℕ} {M N : GrMod 𝒜 C} {η L : ℝ}

theorem isoError_copies {X Y : C} (f : X ⟶ Y) : isoError (biproduct.map fun _ : KoszulIndex r => f) = 2 ^ (r + 1) * isoError f := by
  simp [isoError_eq]; ring

theorem abs_rank_kosMap {a c : G} (α : M.obj a ⟶ N.obj a) (β : M.obj c ⟶ N.obj c) (p : isoError α ≤ η) (q : isoError β ≤ η)
    (h : ∀ i, rank (M.act a c (𝔸.x i) ≫ β - α ≫ N.act a c (𝔸.x i)) ≤ η) : |rank (kosMap 𝔸 M a c) - rank (kosMap 𝔸 N a c)| ≤ 2 ^ (r + 1) * (r + 3) * η := by
  refine (abs_rank_le _ _ (biproduct.map fun _ => α) (biproduct.map fun _ => β)).trans ?_
  grw [isoError_copies, isoError_copies, p, q, rank_le_sum_π, sum_le_card_nsmul _ _ ((r + 1) * η) fun T _ => ?_]
  · simp; linarith
  · refine le_trans (le_of_eq (congrArg _ ?_)) ((rank_sum_le T fun i => Koszul.sign i T • biproduct.π (fun _ : KoszulIndex r => M.obj a) (T.erase i) ≫
      (M.act a c (𝔸.x i) ≫ β - α ≫ N.act a c (𝔸.x i))).trans <| (sum_le_card_nsmul _ _ η fun i _ =>
        (rank_smul_le ..).trans ((rank_comp_le_right ..).trans (h i))).trans ?_)
    · simp [kosMap_π, kosMap_π_assoc, Preadditive.comp_sum, Preadditive.sum_comp, smul_sub]
    · rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (mod_cast by simpa using card_le_univ T) ((isoError_nonneg _).trans p)

def nearExactnessBound (r : ℕ) : ℝ := 2 ^ (r + 1) * (2 * r + 7)

theorem nearExactnessBound_pos : 0 < nearExactnessBound r := by unfold nearExactnessBound; positivity

theorem abs_flaw_sub_flaw_le {a : ℤ} (φ : ∀ a, M.obj a ⟶ N.obj a) (i : ∀ n ∈ Icc a (a + 2), isoError (φ (deg 𝔸 g n)) ≤ η)
    (c : ∀ n ∈ Icc a (a + 2), ∀ i, rank (M.act (deg 𝔸 g n) (deg 𝔸 g (n + 1)) (𝔸.x i) ≫ φ _ - φ _ ≫ N.act _ _ (𝔸.x i)) ≤ η) :
    |koszulHomologyLength 𝔸 g M a - koszulHomologyLength 𝔸 g N a| ≤ nearExactnessBound r * η := by
  have p := abs_rank_kosMap _ _ (i a (by grind)) (i (a + 1) (by grind)) (c a (by grind))
  have q := abs_rank_kosMap _ _ (i (a + 1) (by grind)) (i (a + 1 + 1) (by grind)) (c _ (by grind))
  have l := abs_len_sub_le (biproduct.map fun _ : KoszulIndex r => φ (deg 𝔸 g (a + 1)))
  grw [isoError_copies, i _ (by grind)] at l
  simp only [koszulHomologyLength, len_homology, nearExactnessBound, abs_le] at p q l ⊢
  constructor <;> linarith

theorem isTestOn_id {t : GrMod 𝒜 C → ℝ} : IsTestOn 𝔸 g b L (𝟭 _) t ↔ IsRowTest 𝔸 g b L t := ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

namespace IsTestOn
variable {V : 𝓜 ⥤ GrMod 𝒜 C} {t : 𝓜 → ℝ} (h : IsTestOn 𝔸 g b L V t)
include h

theorem abs_le_size [V.Additive] (X) : |t X| ≤ L * size 𝔸 g b (V.obj X) := by
  have := h.near (biprod.inl : X ⟶ X ⊞ X)
  rw [h.sum, sub_add_cancel_left, abs_neg] at this
  refine this.trans_eq (congrArg _ (sum_congr rfl fun a _ => ?_))
  let F := V ⋙ GrMod.eval 𝒜 C (deg 𝔸 g a)
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  show isoError (F.map biprod.inl) = len (F.obj X)
  rw [isoError_eq, rank_of_mono, len_congr (F.mapBiprod X X), len_biprod]; ring

theorem near_exact [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V] : ∃ c, ∀ {X Y Z} (f : X ⟶ Y) (p : Y ⟶ Z),
    letI e := ∑ a ∈ Icc (-(b + 2 : ℕ) : ℤ) (b + 2 : ℕ), gap ((V.map f).app (deg 𝔸 g a)) ((V.map p).app _)
    t X + t Z ≤ t Y + L * e ∧ t Y ≤ t X + t Z + L * ∑ a ∈ Icc (-b : ℤ) b, (koszulHomologyLength 𝔸 g (V.obj X) a + koszulHomologyLength 𝔸 g (V.obj Z) a) + c * e := by
  let := rowLength 𝔸 g C (b + 2); let := SemiLength.comap V
  have ln (X : 𝓜) : len X = ∑ a ∈ Icc (-(b + 2 : ℕ) : ℤ) (b + 2 : ℕ), len ((V.obj X).obj (deg 𝔸 g a)) := rfl
  have rk {X Y : 𝓜} (f : X ⟶ Y) : rank f = ∑ a ∈ Icc (-(b + 2 : ℕ) : ℤ) (b + 2 : ℕ), rank ((V.map f).app (deg 𝔸 g a)) :=
    (ln (Limits.image f)).trans (sum_congr rfl fun a _ => (rank_map_eq_len (V ⋙ GrMod.eval 𝒜 C (deg 𝔸 g a)) f).symm)
  have er {X Y} (f : X ⟶ Y) : isoError f = ∑ a ∈ Icc (-(b + 2 : ℕ) : ℤ) (b + 2 : ℕ), isoError ((V.map f).app (deg 𝔸 g a)) := by
    simp only [isoError_eq, rk, ln, sum_sub_distrib, sum_add_distrib, mul_sum]
  refine ⟨L + L * (#(Icc (-b : ℤ) b) * nearExactnessBound r), fun {X Y Z} f p => ?_⟩
  obtain ⟨X', Z', s, near⟩ := exists_short f p
  have a := abs_le.1 <| near t L fun f => (h.near f).trans <| mul_le_mul_of_nonneg_left
    (er f ▸ sum_le_sum_of_subset_of_nonneg (by grind) (by simp)) h.1
  have c := abs_le.1 <| near (fun X => ∑ a ∈ Icc (-b : ℤ) b, koszulHomologyLength 𝔸 g (V.obj X) a) (#(Icc (-b : ℤ) b) * nearExactnessBound r) fun f => by
    rw [← sum_sub_distrib, mul_assoc, ← nsmul_eq_mul]
    exact (abs_sum_le_sum_abs ..).trans <| sum_le_card_nsmul _ _ _ fun a m => abs_flaw_sub_flaw_le (V.map f).app
      (fun n k => er f ▸ single_le_sum (f := fun a => isoError ((V.map f).app (deg 𝔸 g a))) (by simp) (by grind)) (by simp [(V.map f).comm])
  rw [show ∑ a ∈ Icc (-(b + 2 : ℕ) : ℤ) (b + 2 : ℕ), gap ((V.map f).app (deg 𝔸 g a)) ((V.map p).app _) = gap f p by
    simp only [gap, rk, ln, sum_sub_distrib, sum_add_distrib, ← mul_sum, V.map_comp]; rfl]
  have k := h.sub s
  rw [sum_add_distrib] at k ⊢
  exact ⟨by linarith [h.super s], by linarith [mul_le_mul_of_nonneg_left c.1 h.1]⟩

end IsTestOn
end FormsAsCovers.Language
