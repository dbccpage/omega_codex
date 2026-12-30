import Gln.Reciprocity.FontaineMazur.Heights.Absorption
import Gln.Reciprocity.FontaineMazur.Heights.DigitPointLaws
import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.FamilyOrder

open Finset Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open scoped NNReal RealInnerProductSpace Matrix
noncomputable section
namespace FontaineMazurTheory.Heights

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ Γ Δ : Type} [Fintype ι]
  [Fintype κ] [Finite Γ] [Nonempty Γ] [Finite Δ] [Nonempty Δ]

open CenteredFamily

variable {G : Type} [Fintype G] [AddCommGroup G] {β : κ → DigitProfile} {φ : G → κ → ℤ} {n : ℕ} {c : ℝ≥0}
  {x y w : CenteredFamily X G} {e R δ δ' : ℝ}

def NearlyAdditive (φ : G → κ → ℤ) (n : ℕ) : Prop :=
  ∃ s : Finset (κ → ℤ), #s ≤ 2 ^ n ∧ ∀ a b, φ (a + b) - (φ a + φ b) ∈ s

theorem nearlyAdditive_val (n : κ → ℕ) : NearlyAdditive (Box.val (n := n)) (Fintype.card κ) := by
  classical
  refine ⟨Fintype.piFinset fun k => {0, -2 ^ n k}, ?_, fun a b => Fintype.mem_piFinset.2 fun k => ?_⟩
  · rw [Fintype.card_piFinset]
    exact prod_le_pow_card _ _ _ fun _ _ => card_le_two
  simp only [Pi.sub_apply, Pi.add_apply, Box.val, mem_insert, mem_singleton]
  obtain lt | le := lt_or_ge ((a k).val + (b k).val) (2 ^ n k)
  · exact .inl (by rw [ZMod.val_add_of_lt lt, Nat.cast_add, sub_self])
  · exact .inr (by rw [← Nat.cast_add, ZMod.val_add_val_of_le le, Nat.cast_add, Nat.cast_pow]; ring)

omit [Fintype G] in
theorem NearlyAdditive.mulVec (h : NearlyAdditive φ n) (T : Matrix ι κ ℤ) : NearlyAdditive (fun d => T *ᵥ φ d) n :=
  let ⟨s, card, mem⟩ := h
  ⟨s.image (T *ᵥ ·), card_image_le.trans card, fun a b =>
    mem_image.2 ⟨_, mem a b, by rw [Matrix.mulVec_sub, Matrix.mulVec_add]⟩⟩

theorem dist_zeta_le_of_mem {φ ψ : Δ → κ → ℤ} (le : β ≤ c • 1) {s : Finset (κ → ℤ)} (card : #s ≤ 2 ^ n)
    (mem : ∀ d, φ d - ψ d ∈ s) : dist (zeta X β φ) (zeta X β ψ) ≤ 4 * c * √n := by
  classical
  have := Fintype.ofFinite Δ
  obtain ⟨D, hD⟩ : ∃ D : SampleSpace → Δ, Uniform D := ⟨_, uniform_uniformVariable _⟩
  rw [← dist_apply _ _ D, zeta_apply _ _ hD, zeta_apply _ _ hD]
  refine (X.dist_digitPoint_le_mul_sqrt_entropy (isLocal_intVector φ hD) (isLocal_intVector ψ hD) le).trans ?_
  gcongr
  have mem' (d) : (fun k => (φ d k - ψ d k : 𝓞 F)) ∈ s.image fun v k => (v k : 𝓞 F) := mem_image.2 ⟨_, mem d, by simp⟩
  refine (hD.entropy_comp fun d k => (φ d k - ψ d k : 𝓞 F)).trans_le
    ((entropy_le_log_card univ_nonempty fun d _ => mem' d).trans ?_)
  refine (Real.log_le_log (Nat.cast_pos.2 (card_pos.2 ⟨_, mem' (Classical.arbitrary _)⟩))
    (Nat.cast_le.2 (card_image_le.trans card))).trans ?_
  rw [Nat.cast_pow, Real.log_pow]
  exact mul_le_of_le_one_right n.cast_nonneg (by norm_num; linarith [Real.log_two_lt_d9])

theorem NearlyAdditive.leAlong (add : NearlyAdditive φ n) (full : Full X β φ) (le : β ≤ c • 1) (h : Absorbs β φ y) :
    LeAlong id (zeta X β φ) y (4 * c * √n) := fun E D hED => by
  classical
  obtain ⟨s, card, mem⟩ := add
  have near := dist_zeta_le_of_mem (X := X) (φ := fun p : G × G => φ (p.1 + p.2)) (ψ := fun p => φ p.1 + φ p.2) le card
    fun _ => mem ..
  rw [← dist_apply _ _ (pair E D), zeta_apply _ _ hED, zeta_apply _ _ hED] at near
  rw [zeta_apply _ _ hED.fst, Function.id_comp, zeta_apply _ _ hED.add,
    ← (full E hED.fst).digitPoint_add_coneAdd_of_absorbsTranslation (h D hED.snd) (isLocal_intVector φ hED.snd)
      (zeta_apply (X := X) β φ hED.fst ▸ (CenteredFamily.inner_eq_zero _ y hED).le)]
  simp only [Pi.add_apply, Int.cast_add] at near
  exact (dist_coneAdd_right_le ..).trans near

theorem NearlyAdditive.dist_neg (add : NearlyAdditive φ n) (le : β ≤ c • 1) :
    dist ((zeta X β φ).comap Neg.neg (.of_bijective neg_bijective)) (zeta X β φ) ≤ 4 * c * √n := by
  obtain ⟨s, card, mem⟩ := add
  rw [zeta_comap, ← zeta_neg (φ := φ)]
  exact dist_zeta_le_of_mem le ((card_image_le (f := (φ 0 - ·))).trans card) fun d => mem_image.2 ⟨_, mem (-d) d, by simp⟩

theorem inner_pair_sum (a b a' b' : CenteredFamily X G) {E D} (h : Uniform (pair E D)) :
    ⟪a E ∔ b D, a' E ∔ b' D⟫ = ⟪a, a'⟫ + ⟪b, b'⟫ := by
  rw [← prod_pair h, ← prod_pair h, inner_apply, inner_prod]

theorem inner_le_of_leAlong (h : LeAlong id x y δ) (hw : LeAlong id w (c • 1) δ') :
    letI e := δ * (‖w‖ + 3 * ‖(c • 1 : CenteredFamily X G)‖) + δ' * (‖x‖ + ‖y‖)
    ⟪x, w⟫ ≤ ⟪y, w⟫ + e ∧
      ⟪y, w⟫ - ⟪x, w.comap Neg.neg (.of_bijective neg_bijective)⟫ ≤ c * (⟪y, 1⟫ - ⟪x, 1⟫) + e := by
  obtain ⟨V, U, hVU⟩ := exists_uniform_pair G G
  have neg : IsBalanced (Neg.neg : G → G) := .of_bijective neg_bijective
  set w' := w.comap _ neg
  set n : CenteredFamily X G := c • 1
  have hSU : Uniform (pair (V + U) U) := hVU.shear id
  have hVS : Uniform (pair V (V + U)) := add_comm U V ▸ (hVU.swap.shear id).swap
  have near : dist (x (V + U) ∔ y U) (x V ∔ y U) ≤ δ := h hVU
  have short : ‖x V ∔ y U‖ ≤ ‖x‖ + ‖y‖ := by simpa using norm_coneAdd_le (x V) (y U)
  have move (u) := inner_le_inner_add_of_dist_le (dist_comm (x V ∔ y U) _ ▸ near) u
  have move' {u u' : X} (d : dist u u' ≤ δ') :
      ⟪x V ∔ y U, u⟫ ≤ ⟪x V ∔ y U, u'⟫ + δ' * (‖x‖ + ‖y‖) := by
    linarith [inner_sub_inner_le (x V ∔ y U) u u', mul_le_mul d short (EuclideanCone.norm_nonneg _) hw.nonneg]
  have mass : ⟪x V ∔ y U, n V⟫ = ⟪x, n⟫ := by simpa using inner_pair_sum x y n 0 hVU
  have spare := mul_nonneg h.nonneg (EuclideanCone.norm_nonneg n)
  constructor
  · have h1 := move' (hw hVU.swap)
    rw [coneAdd_comm (w U), inner_pair_sum _ _ _ _ hVU, Function.id_comp, add_comm U] at h1
    have h2 := move (w (V + U))
    have h3 : ⟪x (V + U) ∔ y U, w (V + U)⟫ = ⟪x, w⟫ := by simpa using inner_pair_sum x y w 0 hSU
    have h4 : ⟪x V ∔ y U, w (V + U)⟫ + ⟪x V ∔ y U, n V⟫ ≤ ⟪x V ∔ y U, w (V + U) ∔ n V⟫ :=
      inner_add_inner_le ..
    rw [norm_apply] at h2
    linarith
  · have h1 := move' (hw (E := -V) (D := V + U) (hVS.comp (neg.prodMap isBalanced_id)))
    rw [Function.id_comp, neg_add_cancel_left, coneAdd_comm (w U),
      show w (-V) = w' V from (comap_apply w _ neg hVU.fst).symm] at h1
    have h2 := move (n (V + U) ∔ w U)
    rw [inner_pair_sum _ _ _ _ hSU] at h2
    have h3 : ‖n (V + U) ∔ w U‖ ≤ ‖n‖ + ‖w‖ := by simpa using norm_coneAdd_le (n (V + U)) (w U)
    have turn : n (U + V) ∔ (w' ∔ n) V = n U ∔ (w' ∔ n) V :=
      (LeAlong.coneAdd_left (smul_le_smul one_le_one c) w').eq hVU.swap
    have regroup := w'.coneAdd_coneAdd n hVU.fst hVS.independent (n.dependsOnVar hVS.snd) (.zero _)
    rw [coneAdd_zero, coneAdd_zero, coneAdd_comm ((w' ∔ n) V)] at regroup
    rw [add_comm U, coneAdd_comm (n U)] at turn
    have h4 := x.inner_le_of_coneAdd_smul_one_eq w' hVU.fst hVU.independent
      (y.dependsOnVar hVU.snd) (n.dependsOnVar hVU.snd) (regroup.trans turn)
    rw [inner_apply] at h4
    have ex : ⟪x, n⟫ = c * ⟪x, 1⟫ := EuclideanCone.inner_smul_right ..
    have ey : ⟪y, n⟫ = c * ⟪y, 1⟫ := EuclideanCone.inner_smul_right ..
    linarith [mul_le_mul_of_nonneg_left h3 h.nonneg]


def IsModerate (e : ℝ) (y : CenteredFamily X G) : Prop := LeAlong id y ((6 : ℝ≥0) • 1) e

theorem isModerate_of_leAlong (h : LeAlong id y (c • 1) δ) (le : c ≤ 6) (le' : δ ≤ e) : IsModerate e y := by
  obtain ⟨b, eq⟩ := exists_add_of_le le
  rw [IsModerate, eq, ← smul_coneAdd_smul]
  exact (h.coneAdd_right _).mono le'

variable (hR : 6 * ‖(1 : CenteredFamily X G)‖ + e ≤ R)
include hR

theorem IsModerate.norm_le (h : IsModerate e y) : ‖y‖ ≤ R :=
  (LeAlong.norm_le h).trans (by simpa [EuclideanCone.norm_smul] using hR)

variable (add : NearlyAdditive φ n) (he : 24 * √n ≤ e) (full : Full X β φ) (le : β ≤ (6 : ℝ≥0) • 1)
  (h : Absorbs β φ y) (hy : IsModerate e y)
include add he full le h hy

theorem inner_le_of_absorbs (hw : IsModerate e w) : ⟪zeta X β φ, w⟫ ≤ ⟪y, w⟫ + 7 * (e * R) ∧
    ⟪y, w⟫ ≤ ⟪zeta X β φ, w⟫ + 6 * (⟪y, 1⟫ - profileMass β) + 7 * (e * R) := by
  replace he : 4 * (6 : ℝ≥0) * √n ≤ e := by norm_num [he]
  have e0 := LeAlong.nonneg hw
  obtain ⟨h1, h2⟩ := inner_le_of_leAlong ((add.leAlong full le h).mono he) hw
  have h3 := inner_le_inner_add_of_dist_le ((add.dist_neg (X := X) le).trans he) (w.comap Neg.neg (.of_bijective neg_bijective))
  have n1 := mul_le_mul_of_nonneg_left (hw.norm_le hR) e0
  have n2 := mul_le_mul_of_nonneg_left (hy.norm_le hR) e0
  have n3 := mul_le_mul_of_nonneg_left (IsModerate.norm_le hR ((add.leAlong full le (absorbs_one le)).mono he)) e0
  have n4 := mul_le_mul_of_nonneg_left hR e0
  simp only [inner_comap, norm_comap, full.inner_one, EuclideanCone.norm_smul, NNReal.coe_ofNat] at h1 h2 h3
  constructor <;> linarith [mul_nonneg e0 e0, mul_nonneg e0 (EuclideanCone.norm_nonneg w)]

theorem norm_sq_le_of_absorbs : ‖y‖ ^ 2 ≤ profileInner β β + 12 * (⟪y, 1⟫ - profileMass β) + 14 * (e * R) := by
  have h1 := (inner_le_of_absorbs hR add he full le h hy hy).2
  have h2 := (inner_le_of_absorbs hR add he full le h hy
    ((add.leAlong full le (absorbs_one le)).mono (by norm_num [he]))).2
  rw [EuclideanCone.inner_self] at h1 h2
  rw [full.norm_sq, EuclideanCone.inner_comm] at h2
  linarith

theorem dist_sq_le_of_absorbs : dist (zeta X β φ) y ^ 2 ≤ 12 * (⟪y, 1⟫ - profileMass β) + 14 * (e * R) := by
  rw [dist_sq_eq, full.norm_sq]
  linarith [norm_sq_le_of_absorbs hR add he full le h hy, h.profileInner_le full.isCompactlySupported full]

end FontaineMazurTheory.Heights
