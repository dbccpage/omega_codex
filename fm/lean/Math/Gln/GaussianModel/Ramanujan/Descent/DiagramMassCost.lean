import Gln.GaussianModel.Ramanujan.Descent.Line
import Gln.GaussianModel.Ramanujan.Descent.GenericCuts
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section

namespace RamanujanBound.Descent

open CategoryTheory Limits Real Set Slicing

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D] {σ : Stability D} {J J' : Type*} [Category J] [Category J'] {G G' : (J ⥤ D) → ℝ} {c w θ : ℝ}

def IsWeightedConeMassSumCost (σ : Stability D) (G : (J ⥤ D) → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (f : ι → Σ a b : J, a ⟶ b), (∀ i, 0 ≤ c i) ∧ ∀ X, G X = ∑ i, c i * σ.mass (cone (X.map (f i).2.2))

theorem exists_cut {ι : Type*} [Fintype ι] (σ : Stability D) {A B : ι → D} (f : ∀ i, A i ⟶ B i) {c : ι → ℝ} (p : ∀ i, 0 ≤ c i) (a : ℝ) :
    ∃ θ ∈ Ioc a (a + 1 / 2), ∑ i, c i * σ.mass (cone (σ.hiMap θ (f i))) ≤ 13 * ∑ i, c i * σ.mass (cone (f i)) ∧
      ∑ i, c i * σ.mass (cone (σ.loMap θ (f i))) ≤ 13 * ∑ i, c i * σ.mass (cone (f i)) := by
  obtain ⟨θ, m, l⟩ := exists_grid σ f p one_half_pos a 1
  norm_num at l
  have k {g : ι → ℝ} (h : ∀ i, g i ≤ defect σ θ (f i) + σ.mass (cone (f i))) : ∑ i, c i * g i ≤ 13 * ∑ i, c i * σ.mass (cone (f i)) := by
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p i)).trans ?_
    simp only [mul_add, Finset.sum_add_distrib]; linarith
  exact ⟨θ, m, k fun i => by linarith [mass_cone_hi σ θ (f i), σ.mass_hi_le (θ - π) (cone (f i))],
    k fun i => by linarith [mass_cone_lo σ θ (f i), σ.mass_lo_le (θ - π) (cone (f i))]⟩

abbrev both (X Y : J ⥤ D) : J ⥤ D where
  obj j := X.obj j ⊞ Y.obj j
  map f := biprod.map (X.map f) (Y.map f)

section

variable {X Y : J ⥤ D} (f : X ⟶ Y) {i j : J}

def coneHom (u : i ⟶ j) : cone (f.app i) ⟶ cone (f.app j) := (nine (tri_cone _) (tri_cone _) (f.naturality u).symm).choose

@[reassoc (attr := simp)] theorem toCone_coneHom (u : i ⟶ j) : toCone _ ≫ coneHom f u = Y.map u ≫ toCone _ :=
  (nine (tri_cone _) (tri_cone _) (f.naturality u).symm).choose_spec.1

theorem ext_coneHom (u : i ⟶ j) : IsExt (cone (X.map u)) (cone (Y.map u)) (cone (coneHom f u)) :=
  (nine (tri_cone _) (tri_cone _) (f.naturality u).symm).choose_spec.2

abbrev cokernels (h : ∀ j, σ.below (θ + π) (X.obj j)) : J ⥤ D where
  obj j := σ.hi θ (cone (f.app j))
  map u := σ.hiMap θ (coneHom f u)
  map_id j := push_ext (h j) (σ.above_hi ..) (by simp)
  map_comp _ _ := push_ext (h _) (σ.above_hi ..) (by simp)

end

namespace IsWeightedConeMassSumCost

theorem single {a b : J} (f : a ⟶ b) : IsWeightedConeMassSumCost σ fun X : J ⥤ D => σ.mass (cone (X.map f)) :=
  ⟨Unit, inferInstance, 1, fun _ => ⟨a, b, f⟩, by simp, by simp⟩

theorem zero : IsWeightedConeMassSumCost σ fun _ : J ⥤ D => 0 := ⟨Empty, inferInstance, 0, nofun, nofun, by simp⟩

theorem add : IsWeightedConeMassSumCost σ G → IsWeightedConeMassSumCost σ G' → IsWeightedConeMassSumCost σ fun X => G X + G' X := fun ⟨ι, _, c, f, p, e⟩ ⟨ι', _, c', f', p', e'⟩ =>
  ⟨ι ⊕ ι', inferInstance, Sum.elim c c', Sum.elim f f', Sum.rec p p', fun X => by rw [Fintype.sum_sum_type]; exact congr($(e X) + $(e' X))⟩

theorem mul (h : 0 ≤ w) : IsWeightedConeMassSumCost σ G → IsWeightedConeMassSumCost σ fun X => w * G X := fun ⟨ι, _, c, f, p, e⟩ =>
  ⟨ι, inferInstance, (w * c ·), f, fun i => mul_nonneg h (p i), by simp [e, Finset.mul_sum, mul_assoc]⟩

theorem sum {ι : Type*} {G : ι → (J ⥤ D) → ℝ} (s : Finset ι) (h : ∀ i, IsWeightedConeMassSumCost σ (G i)) : IsWeightedConeMassSumCost σ fun X => ∑ i ∈ s, G i X := by
  induction s using Finset.cons_induction with
  | empty => exact zero
  | cons i s _ k => simpa only [Finset.sum_cons] using (h i).add k

theorem comp (F : J ⥤ J') : IsWeightedConeMassSumCost σ G → IsWeightedConeMassSumCost σ fun X => G (F ⋙ X) := fun ⟨ι, _, c, f, p, e⟩ =>
  ⟨ι, inferInstance, c, fun i => ⟨_, _, F.map (f i).2.2⟩, p, fun _ => e _⟩

theorem nonneg (h : IsWeightedConeMassSumCost σ G) (X : J ⥤ D) : 0 ≤ G X :=
  have ⟨_, _, _, _, p, e⟩ := h; e X ▸ Finset.sum_nonneg fun i _ => mul_nonneg (p i) (by simp)

theorem up_le (h : IsWeightedConeMassSumCost σ G) (L : Line σ c) (X : J ⥤ D) : G (X ⋙ L.up) ≤ c * G X := by
  obtain ⟨_, _, _, _, p, e⟩ := h
  simp only [e, Finset.mul_sum, mul_left_comm c]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((σ.mass_iso (coneMap L.up _)).trans_le (L.mass_le _)) (p i)

theorem exists_hi (h : IsWeightedConeMassSumCost σ G) (X : J ⥤ D) (φ : ℝ) : ∃ θ, φ - π / 2 ≤ θ ∧ θ ≤ φ - π / 3 ∧ G (X ⋙ σ.hiFunctor θ) ≤ 13 * G X := by
  obtain ⟨_, _, _, f, p, e⟩ := h
  obtain ⟨θ, m, l, -⟩ := exists_cut σ (fun i => X.map (f i).2.2) p (φ - π / 2)
  exact ⟨θ, m.1.le, by linarith [m.2, pi_gt_three], by rw [e, e]; exact l⟩

theorem both_le (h : IsWeightedConeMassSumCost σ G) (X Y : J ⥤ D) : G (both X Y) ≤ G X + G Y := by
  obtain ⟨_, _, _, f, p, e⟩ := h
  simp only [e, ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (p i)
  obtain ⟨u, e, t⟩ := nine (.biprod _ _) (.biprod _ _) (biprod.inl_map (X.map (f i).2.2) (Y.map (f i).2.2))
  obtain rfl : u = Y.map (f i).2.2 := by simpa using biprod.inr ≫= e
  exact σ.isNorm.le_add t

theorem exists_cokernels (h : IsWeightedConeMassSumCost σ G) {X Y : J ⥤ D} (g : X ⟶ Y) (φ : ℝ) :
    ∃ θ, φ - π / 2 ≤ θ ∧ θ ≤ φ - π / 3 ∧ ∀ b, G (cokernels (σ := σ) (θ := θ) g b) ≤ 13 * (G X + G Y) := by
  obtain ⟨_, _, _, f, p, e⟩ := h
  obtain ⟨θ, m, l, -⟩ := exists_cut σ (fun i => coneHom g (f i).2.2) p (φ - π / 2)
  refine ⟨θ, m.1.le, by linarith [m.2, pi_gt_three], fun b => (e _).trans_le (l.trans ?_)⟩
  simp only [e, ← Finset.sum_add_distrib, ← mul_add]
  gcongr with i
  exacts [p i, σ.isNorm.le₃ (ext_coneHom g _)]

theorem of_narrow (h : IsWeightedConeMassSumCost σ G) {S : J → D → Prop} (hS : ∀ j, Hereditary σ (S j)) {ζ : D → ℝ} (add : TriAdditive ζ) (hw : 0 < w)
    {o : J} {l : ℝ} (H : ∀ φ (X : J ⥤ D), (∀ j, S j (X.obj j)) → (∀ j, σ.Between (φ - w) φ (X.obj j)) →
      ζ (X.obj o) ≤ l * σ.mass (X.obj o) + G X) (X : J ⥤ D) (s : ∀ j, S j (X.obj j)) :
    ζ (X.obj o) ≤ l * σ.mass (X.obj o) + (1 + 12 / w) * G X := by
  obtain ⟨_, _, _, f, p, e⟩ := h
  obtain ⟨R, -, b⟩ := σ.exists_between (X.obj o)
  obtain ⟨N, hN⟩ := exists_nat_ge ((2 * R + w) / w)
  rw [div_le_iff₀ hw] at hN
  obtain ⟨t, ⟨m, m'⟩, k⟩ := exists_slices σ (fun i => X.map (f i).2.2) p hw (-R - w) N
  let F (k : ℕ) := ζ (σ.lo (t + k * w) (X.obj o)) - l * σ.mass (σ.lo (t + k * w) (X.obj o))
  have step (k : ℕ) : F (k + 1) - F k ≤ G (X ⋙ σ.sliceFunctor (t + k * w) (t + (k + 1 : ℕ) * w)) := by
    have c := σ.cuts_lo (a := t + k * w) (b := t + (k + 1 : ℕ) * w) (by angles) (X.obj o)
    have : ζ (σ.slice _ _ _) ≤ l * σ.mass (σ.slice _ _ _) + _ := H (t + (k + 1 : ℕ) * w) (X ⋙ σ.sliceFunctor (t + k * w) (t + (k + 1 : ℕ) * w))
      (fun j => (hS j).hi _ ((hS j).lo _ (s j))) fun j => (σ.between_slice _ _ _).mono
    simp only [F, add c.isExt, σ.mass_cuts c]; linarith
  have total := (Finset.sum_le_sum (s := .range N) fun k _ => (step k).trans_eq (e _)).trans k
  have z : IsZero (σ.lo (t + (0 : ℕ) * w) (X.obj o)) := isZero_lo.2 b.above.mono
  have i := (b.below.mono (θ := t + N * w)).loIso
  rw [Finset.sum_range_sub, ← e] at total
  simp only [F, add.zero z, σ.isNorm.zero z, add.iso i, σ.mass_iso i] at total
  linarith

end IsWeightedConeMassSumCost

end RamanujanBound.Descent
