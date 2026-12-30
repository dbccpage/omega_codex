import Gln.GaussianModel.RankTwo.Square.Interpolation.HeightBoundsCost.TiltedHeights
import Gln.GaussianModel.RankTwo.Foundations.Weights.RieszExtension
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields
import Gln.GaussianModel.MaassForms.RichFields.UltraproductRepresentatives
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.MaassForms.Variety.Degree.TiltedHeight

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Square Filter Topology Real

variable {L : Lin} [World L] {I ι κ : Type} [Finite ι] [Finite κ] {b c : ℝ} {T : Set Site} {N : L.Sub ι} {N' : L.Sub κ}

theorem exists_tilt {A} (p : 0 ≤ b) (n : Neutral N) (l : A ≤ N) : ∃ Z, Bdl Z ∧ Z ≤ N ∧ (∀ T, On T N → On T A → On T Z) ∧ ht Z + b * dist Z A ≤ tilt ⊤ b b A := by
  obtain ⟨Z, z, l, o, e⟩ := exists_tiltHt p n l
  refine ⟨Z, z, l, o, le_tilt fun B _ h => ?_⟩
  rw [e, perturbedHeight_same, abs_of_nonneg p]
  exact ciInf_le (f := fun B : {B : L.Sub ι // Bdl B} => ht B.1 + b * dist B.1 A) ⟨0, Set.forall_mem_range.2 fun B => add_nonneg (ht_nonneg B.2) (by positivity)⟩ ⟨B, h⟩

theorem tilt_le_ht_add {Z : L.Sub ι} (p : 0 ≤ b) (z : Bdl Z) (A) : tilt ⊤ b b A ≤ ht Z + b * dist Z A := by
  simpa only [perturbedHeight_same, abs_of_nonneg p] using tilt_le (P := ⊤) trivial z b b A

theorem tilt_mul_le {A A'} (p : 0 ≤ b) (n : Neutral N) (n' : Neutral N') (l : A ≤ N) (l' : A' ≤ N') (o : On T N) (a : On T A) (o' : On Tᶜ N') (a' : On Tᶜ A') :
    tilt ⊤ b b (A.tens N' ⊔ N.tens A') ≤ (rk N' - rk A') * tilt ⊤ (b * 2) (b * 2) A + (rk N - rk A) * tilt ⊤ (b * 2) (b * 2) A' +
      (3 * Nat.card κ * (tilt ⊤ (b * 2) (b * 2) A - tilt ⊤ b b A) + 3 * Nat.card ι * (tilt ⊤ (b * 2) (b * 2) A' - tilt ⊤ b b A')) := by
  have q : 0 ≤ b * 2 := by positivity
  obtain ⟨⟨Z, z, l, s, e⟩, Z', z', l', s', e'⟩ := And.intro (exists_tilt q n l) (exists_tilt q n' l')
  specialize s _ o a; specialize s' _ o' a'
  have h := ht_sup_add_inf (Bdl.tens z n'.1) (Bdl.tens n.1 z')
  rw [tens_inf_tens, inf_eq_left.2 l, inf_eq_right.2 l', ht_tens z n'.1 (On.indep_compl s o'), ht_tens n.1 z' (On.indep_compl o s'),
    ht_tens z z' (On.indep_compl s s'), n.2, n'.2] at h
  have d : dist (Z.tens N' ⊔ N.tens Z') (A.tens N' ⊔ N.tens A') ≤ Nat.card κ * dist Z A + Nat.card ι * dist Z' A' := by
    grw [dist_sup_sup, dist_tens_le_card, dist_tens_le_card]; simp
  have key {ι κ : Type} [Finite ι] [Finite κ] {Z A : L.Sub ι} {Z' A' : L.Sub κ} {N'} (z : Bdl Z) (z' : Bdl Z') (l : A' ≤ N')
      (e : ht Z + b * 2 * dist Z A ≤ tilt ⊤ (b * 2) (b * 2) A) (e' : ht Z' + b * 2 * dist Z' A' ≤ tilt ⊤ (b * 2) (b * 2) A') :
      (rk N' - rk Z') * ht Z + b * (Nat.card ι * dist Z' A') ≤
        (rk N' - rk A') * tilt ⊤ (b * 2) (b * 2) A + 3 * Nat.card ι * (tilt ⊤ (b * 2) (b * 2) A' - tilt ⊤ b b A') := by
    have h := (le_add_of_nonneg_right (by positivity)).trans e
    have c := h.trans (tilt_le_card ..)
    rw [abs_of_nonneg q] at c
    have d : b * dist Z' A' ≤ tilt ⊤ (b * 2) (b * 2) A' - tilt ⊤ b b A' := by linarith [tilt_le_ht_add p z' A']
    linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.2 (rk_mono l)), mul_le_mul (abs_sub_le_iff.1 (abs_rk_sub_le Z' A')).2 c (ht_nonneg z) dist_nonneg,
      mul_le_mul_of_nonneg_left d (Nat.card ι).cast_nonneg]
  linarith [key z z' ‹A' ≤ N'› e e', key z' z ‹A ≤ N› e' e, mul_le_mul_of_nonneg_left d p,
    tilt_le_ht_add p (Bdl.sup (Bdl.tens z n'.1) (Bdl.tens n.1 z')) (A.tens N' ⊔ N.tens A')]

def tiltAt (t b : ℝ) (X : L.Sub ι) : ℝ := tilt ⊤ (exp t * b) (exp t * b) X / exp t

theorem tiltAt_nonneg (t b) (X : L.Sub ι) : 0 ≤ tiltAt t b X := div_nonneg (tilt_nonneg ..) (exp_nonneg _)

theorem tiltAt_le_add (t b) (X Y : L.Sub ι) : tiltAt t b X ≤ tiltAt t b Y + 2 * |b| * dist X Y := by
  grw [tiltAt, tilt_le_add _ _ _ X Y, abs_mul, abs_exp, tiltAt]; exact le_of_eq (by field)

theorem tiltAt_le (t b) (X : L.Sub ι) : tiltAt t b X ≤ |b| * Nat.card ι := by grw [tiltAt, tilt_le_card, abs_mul, abs_exp]; exact le_of_eq (by field)

@[fun_prop] theorem bdd_tiltAt {P : Type*} (b) (t : P → ℝ) (X : P → L.Sub ι) : Bdd fun z => tiltAt (t z) b (X z) := .of_mem fun _ => ⟨tiltAt_nonneg .., tiltAt_le ..⟩

variable {𝒰 : Ultrafilter I} (t : I → ℝ)

def ultralimitTilt (b : ℝ) (X : (FieldUltrapower 𝒰 L).Sub ι) : ℝ := ultrafilterLimitMean 𝒰 fun i => tiltAt (t i) b ((exists_ultralimit_eq X).choose i)

variable (𝒰) in
theorem tendsto_ultralimitTilt (b) (X : I → L.Sub ι) [HasLim X] : Tendsto (fun i => tiltAt (t i) b (X i)) 𝒰 (𝓝 (ultralimitTilt t b (ulim 𝒰 X))) := by
  obtain ⟨_, e⟩ := (exists_ultralimit_eq (ulim 𝒰 X)).choose_spec
  refine (tendsto_ultrafilterLimitMean 𝒰 _ (bdd_tiltAt ..)).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => abs_sub_le_iff.2 ⟨?_, ?_⟩)
    (mul_zero (2 * |b|) ▸ (ultralimit_eq_iff.1 e).const_mul _))
  · exact sub_le_iff_le_add'.2 (tiltAt_le_add ..)
  · rw [dist_comm]; exact sub_le_iff_le_add'.2 (tiltAt_le_add ..)

variable (b : ℝ) (X Y : (FieldUltrapower 𝒰 L).Sub ι)

theorem ultralimitTilt_nonneg : 0 ≤ ultralimitTilt t b X := Weight.nonneg _ (fun _ => tiltAt_nonneg ..) (bdd_tiltAt ..)
theorem ultralimitTilt_le : ultralimitTilt t b X ≤ |b| * Nat.card ι := Weight.le_const _ (fun _ => tiltAt_le ..) (bdd_tiltAt ..)

@[fun_prop] theorem bdd_ultralimitTilt {P : Type*} (X : P → (FieldUltrapower 𝒰 L).Sub ι) : Bdd fun z => ultralimitTilt t b (X z) := .of_mem fun _ => ⟨ultralimitTilt_nonneg .., ultralimitTilt_le ..⟩

theorem ultralimitTilt_le_add : ultralimitTilt t b X ≤ ultralimitTilt t b Y + 2 * |b| * dist X Y := by
  obtain ⟨⟨X, _, rfl⟩, Y, _, rfl⟩ := And.intro (exists_ultralimit_eq X) (exists_ultralimit_eq Y)
  exact le_of_tendsto_of_tendsto' (tendsto_ultralimitTilt ..) ((tendsto_ultralimitTilt ..).add ((tendsto_dist_ultralimit 𝒰 X Y).const_mul _)) fun _ => tiltAt_le_add ..

theorem ultralimitTilt_sup_add_inf : ultralimitTilt t b (X ⊔ Y) + ultralimitTilt t b (X ⊓ Y) ≤ ultralimitTilt t b X + ultralimitTilt t b Y := by
  obtain ⟨⟨X, _, rfl⟩, Y, _, rfl⟩ := And.intro (exists_ultralimit_eq X) (exists_ultralimit_eq Y)
  rw [← ultralimit_sup, ← ultralimit_inf]
  refine le_of_tendsto_of_tendsto' ((tendsto_ultralimitTilt ..).add (tendsto_ultralimitTilt ..)) ((tendsto_ultralimitTilt ..).add (tendsto_ultralimitTilt ..)) fun _ => ?_
  simp only [tiltAt, ← add_div]; grw [tilt_sup_add_inf]

theorem ultralimitTilt_map_le (f : Mat ι κ) : ultralimitTilt t b (X.map f) ≤ ultralimitTilt t b X := by
  obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
  rw [← ultralimit_map₂]
  exact le_of_tendsto_of_tendsto' (tendsto_ultralimitTilt ..) (tendsto_ultralimitTilt ..) fun _ => div_le_div_of_nonneg_right (tilt_map_le f) (exp_nonneg _)

theorem ultralimitTilt_comap_le (f : Mat κ ι) : ultralimitTilt t b (X.comap f) ≤ ultralimitTilt t b X := by
  obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
  rw [← ultralimit_comap]
  exact le_of_tendsto_of_tendsto' (tendsto_ultralimitTilt ..) (tendsto_ultralimitTilt ..) fun _ => div_le_div_of_nonneg_right (tilt_comap_le f) (exp_nonneg _)

@[simp] theorem ultralimitTilt_perm (g) : ultralimitTilt t b (perm g X) = ultralimitTilt t b X := by
  obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
  rw [← ultralimit_perm]
  exact tendsto_nhds_unique (tendsto_ultralimitTilt ..) (by simpa only [tiltAt, tilt_perm] using tendsto_ultralimitTilt 𝒰 t b X)

theorem ultralimitTilt_neutral (n : Neutral N) : ultralimitTilt t b (udiag 𝒰 L N) = 0 := by
  rw [← ulim_const_eq_ultrapowerDiagonal]
  exact tendsto_nhds_unique (tendsto_ultralimitTilt ..) (by simp [tiltAt, tilt_neutral (P := ⊤) trivial n])

@[simp] theorem ultralimitTilt_bot : ultralimitTilt t b (⊥ : (FieldUltrapower 𝒰 L).Sub ι) = 0 := by simpa using ultralimitTilt_neutral (𝒰 := 𝒰) (N := (⊥ : L.Sub ι)) t b Neutral.bot

variable {b}

theorem ultralimitTilt_mono (p : 0 ≤ b) (l : b ≤ c) : ultralimitTilt t b X ≤ ultralimitTilt t c X := Weight.mono _ (b := bdd_tiltAt ..) (b' := bdd_tiltAt ..) fun i =>
  have k : |exp (t i) * b| ≤ |exp (t i) * c| := abs_le_abs_of_nonneg (by positivity) (by gcongr)
  div_le_div_of_nonneg_right (tilt_mono k k) (exp_nonneg _)

theorem ultralimitTilt_mul_le {A A'} (p : 0 ≤ b) (n : Neutral N) (n' : Neutral N') (l : A ≤ udiag 𝒰 L N) (l' : A' ≤ udiag 𝒰 L N') (o : On T N) (a : On T A)
    (o' : On Tᶜ N') (a' : On Tᶜ A') : ultralimitTilt t b (A.tens (udiag 𝒰 L N') ⊔ (udiag 𝒰 L N).tens A') ≤
      (rk N' - rk A') * ultralimitTilt t (b * 2) A + (rk N - rk A) * ultralimitTilt t (b * 2) A' +
      (3 * Nat.card κ * (ultralimitTilt t (b * 2) A - ultralimitTilt t b A) + 3 * Nat.card ι * (ultralimitTilt t (b * 2) A' - ultralimitTilt t b A')) := by
  have lift {ι : Type} [Finite ι] {T} {N : L.Sub ι} {A} (l : A ≤ udiag 𝒰 L N) (o : On T N) (a : On T A) :
      ∃ X : I → L.Sub ι, HasLim X ∧ (∀ i, On T (X i) ∧ X i ≤ N) ∧ ulim 𝒰 X = A := by
    obtain ⟨X, _, x, rfl⟩ := exists_ultralimit_on a
    exact ⟨fun i => X i ⊓ N, inferInstance, fun i => ⟨Class.inf _ (x i) o, inf_le_right⟩, by simpa⟩
  obtain ⟨⟨X, _, x, rfl⟩, Y, _, y, rfl⟩ := And.intro (lift l o a) (lift l' o' a')
  rw [← ulim_const_eq_ultrapowerDiagonal, ← ulim_const_eq_ultrapowerDiagonal, ← ultralimit_tens, ← ultralimit_tens, ← ultralimit_sup]
  have u b := tendsto_ultralimitTilt 𝒰 t b X
  have v b := tendsto_ultralimitTilt 𝒰 t b Y
  refine le_of_tendsto_of_tendsto' (tendsto_ultralimitTilt ..) (((((tendsto_rk_ultralimit 𝒰 Y).const_sub _).mul (u _)).add (((tendsto_rk_ultralimit 𝒰 X).const_sub _).mul (v _))).add
    ((((u _).sub (u _)).const_mul _).add (((v _).sub (v _)).const_mul _))) fun i => ?_
  simp only [tiltAt, ← mul_assoc]
  grw [tilt_mul_le (by positivity) n n' (x i).2 (y i).2 o (x i).1 o' (y i).1]; exact le_of_eq (by ring)

end RankTwoForms.Heights
