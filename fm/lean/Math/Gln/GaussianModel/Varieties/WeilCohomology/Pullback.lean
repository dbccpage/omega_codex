import Gln.GaussianModel.Varieties.WeilCohomology.MapsDefinedByForms

noncomputable section
namespace GaussianVarieties.Weil
open CategoryTheory MonoidalCategory CartesianMonoidalCategory RamanujanBound GaussianFoundations.Laurent GaussianCohomology Function MvPolynomial Super GaussianVarieties.Statement

variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] (γ : Germs F R) {W : Obj} {P Q X Y Z : Factor}

abbrev space (n : ℕ) : Factor := ⟨n, 0, ∅, by simp, by simpa using GaussianCohomology.Weil.smoothEquations_space, by simp⟩

theorem isSegre_space {n} {z : (space n).Var → Y.Var → Qbar} {y} (h : ∀ k, LiesOnLine₂ (z k) y) : IsSegre _ Y z :=
  ⟨fun i j k => (h i).minor (h k) j, by simp, fun k _ => (h k).eqs⟩

def image (g : W ⟶ obj P) (v : W.Pt) : P.points Qbar := (exists_on (exists_value g v) (aeval_value_eq_zero g v)).choose

theorem on_image (g : W ⟶ obj P) (v) : LiesOnLine₂ (value g v) (image g v) := (exists_on (exists_value g v) (aeval_value_eq_zero g v)).choose_spec
theorem image_eq {g : W ⟶ obj P} {v x} (h : LiesOnLine₂ (value g v) x) : image g v = x := (on_image g v).unique h (exists_value g v)
@[simp] theorem image_map {V} (f : V ⟶ W) (g : W ⟶ obj P) (v : V.Pt) : image g (v.map f.map) = image (f ≫ g) v := rfl

attribute [irreducible] image

theorem image_surjective : Surjective (image (𝟙 (obj P))) := fun x => (exists_pt (exists_rep x) x.2).imp fun _ e => image_eq (by rw [e]; exact on_rep x)

theorem right_image {g : W ⟶ obj (segre P Y)} {v y} (h : ∀ k, LiesOnLine₂ (fun j => value g v (cell (k, j))) y) : right P Y (image g v) = y :=
  have ⟨(k, j), n⟩ := cell.surjective.exists.1 (exists_value g v); ((on_image g v).parts.2 k).unique (h k) ⟨j, n⟩

theorem image_seg (v) : image (seg P Q) v = pointsEquiv P Q (image (fst ..) v, image (snd ..) v) := by
  obtain ⟨⟨a, p⟩, ⟨b, q⟩, c, n, e⟩ := And.intro (on_image (fst ..) v) (And.intro (on_image (snd ..) v) (rep_pair (image (fst ..) v) (image (snd ..) v)))
  exact image_eq ⟨a * b / c, cell.surjective.forall.2 fun (i, j) => (value_seg P Q (𝟙 _) v i j).trans (by simp [p, q, e]; field_simp)⟩

theorem exists_presents (f : Morphism X Y) : ∃ (n : ℕ) (g : obj X ⟶ obj (segre (space n) Y)), (∀ v, right _ Y (image g v) = f (image (𝟙 _) v)) ∧
    ∀ k, ∃ p : MvPolynomial X.Var ℚ, ∀ v, value g v k = aeval (value (𝟙 _) v) p := by
  obtain ⟨s, sub, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (IsNoetherian.noetherian (Submodule.span (MvPolynomial X.Var ℚ)
    {p : Y.Var → MvPolynomial X.Var ℚ | ∃ n, (∀ j, (p j).IsHomogeneous n) ∧ ∀ x, LiesOnLine₂ (aeval x.1.rep <| p ·) (f x)}))
  obtain ⟨K, ⟨θ⟩⟩ : ∃ K, Nonempty ((space K).Var ≃ Option (s × X.Var)) := ⟨Fintype.card (s × X.Var), ⟨Fintype.equivOfCardEq (by simp)⟩⟩
  choose d hd ho using fun p : s => sub p.2
  obtain ⟨N, l⟩ := Finite.exists_le d
  obtain ⟨r, h⟩ : ∃ r : (space K).Var → Y.Var → MvPolynomial X.Var ℚ, ∀ k j, r k j = (θ k).elim 0 fun p => .X p.2 ^ (N - d p.1) * p.1.1 j := ⟨_, fun _ _ => rfl⟩
  have ev (v : (obj X).Pt) (p) : v.eval (aeval (form (𝟙 _)) (map (algebraMap ℚ Qbar) p)) = aeval (value (𝟙 _) v) p := by
    rw [comp_aeval_apply, aeval_map_algebraMap]; rfl
  have o (v k) : LiesOnLine₂ (aeval (value (𝟙 _) v) <| r k ·) (f (image (𝟙 _) v)) := by
    simp only [h]
    obtain _ | p := θ k
    exacts [⟨0, by simp⟩, ((on_image ..).map (hd p.1) (ho ..)).mul _ fun _ => map_mul ..]
  obtain ⟨g, -, e⟩ := exists_matrix (W := obj X) (fun k j => aeval (form (𝟙 _)) (map (algebraMap ℚ Qbar) (r k j)))
    (fun k j => aeval_mem (n := N) (form_mem (𝟙 _)) <| IsHomogeneous.map (by
      rw [h]; obtain _ | p := θ k
      exacts [isHomogeneous_zero .., by simpa [l] using (isHomogeneous_X_pow p.2 (N - d p.1)).mul (hd p.1 j)]) _)
    (fun v => by
      obtain ⟨⟨n, p, hp, ⟨j, z⟩, o⟩, i, k⟩ := And.intro (f.regular (image (𝟙 _) v)) (exists_value (𝟙 _) v)
      by_contra! a
      have : Submodule.span _ (SetLike.coe s) ≤ .comap (.proj j) (RingHom.ker (aeval (R := ℚ) (value (𝟙 _) v))) := Submodule.span_le.2 fun p m => by
        have := a (θ.symm (some (⟨p, m⟩, i))) j
        rw [ev, h, θ.apply_symm_apply] at this; simpa [k] using this
      exact (on_image _ v).ne_zero ⟨i, k⟩ (hp j) z (this (e.le (Submodule.subset_span ⟨n, hp, o⟩))))
    fun v => by simpa only [ev] using isSegre_space (o v)
  simp only [ev] at e
  exact ⟨_, g, fun v => right_image (by simpa only [e] using o v), cell.surjective.forall.2 fun k => ⟨_, fun v => e v k.1 k.2⟩⟩

def rows (f : Morphism X Y) : ℕ := (exists_presents f).choose
def matrix (f : Morphism X Y) : obj X ⟶ obj (segre (space (rows f)) Y) := (exists_presents f).choose_spec.choose

theorem right_matrix (f : Morphism X Y) (a : W ⟶ _) (v) : right _ Y (image (a ≫ matrix f) v) = f (image a v) := by
  rw [← image_map, ← Category.comp_id a, ← image_map]; exact (exists_presents f).choose_spec.choose_spec.1 _

theorem value_matrix (f : Morphism X Y) (k) : ∃ p : MvPolynomial X.Var ℚ, ∀ v, value (matrix f) v k = aeval (value (𝟙 _) v) p := (exists_presents f).choose_spec.choose_spec.2 k

attribute [irreducible] rows matrix

variable (P Y) in
def segEquiv : (super γ).H (obj (segre P Y)) ≃ₐ[ℂ] (super γ).H (obj P ⊗ obj Y) := .ofBijective _ ((same_seg P Y).bijective γ (by simp [Obj.dim_tensor]))

variable (P Y) in
def pullRight : (super γ).H (obj Y) →ₐ[ℂ] (super γ).H (obj (segre P Y)) := (segEquiv γ P Y).symm.toAlgHom.comp (H.pull (snd ..))

theorem seg_injective : Injective (H.pull (T := super γ) (seg P Y)) := (segEquiv γ P Y).injective

@[simp] theorem seg_pullRight (y) : H.pull (seg P Y) (pullRight γ P Y y) = H.pull (snd ..) y := (segEquiv γ P Y).apply_symm_apply _

theorem exists_refine [W.Moving] (t : W ⟶ obj Q) (g : W ⟶ obj (segre P Y)) {n} (θ : (space n).Var ≃ Q.Var × P.Var) :
    ∃ h : W ⟶ obj (segre (space n) Y), degree h = degree t + degree g ∧ (∀ v k j, value h v (cell (k, j)) = value t v (θ k).1 * value g v (cell ((θ k).2, j))) ∧
      ∀ y, H.pull h (pullRight γ _ Y y) = H.pull g (pullRight γ P Y y) := by
  obtain ⟨m, d, e⟩ := exists_matrix (P := space n) (Q := Y) (fun k j => form (fst (obj Q) (obj (segre P Y))) (θ k).1 * form (snd ..) (cell ((θ k).2, j)))
    (fun _ _ => SetLike.mul_mem_graded (form_mem ..) (form_mem ..))
    (fun v => θ.symm.surjective.exists.2 (by simpa using ⟨exists_value _ v, Prod.exists.1 (cell.surjective.exists.1 (exists_value (snd ..) v))⟩))
    fun v => isSegre_space fun k => ((on_image (snd ..) v).parts.2 (θ k).2).mul _ fun _ => map_mul ..
  obtain ⟨u, a, b⟩ := exists_hom (P := space n) (fun k => form (fst (obj Q) (obj P)) (θ k).1 * form (snd ..) (θ k).2)
    (fun _ => SetLike.mul_mem_graded (form_mem ..) (form_mem ..)) (fun v => θ.symm.surjective.exists.2 (by simpa using ⟨exists_value _ v, exists_value _ v⟩)) (by simp)
  replace d {V : Obj} (f : V ⟶ _) := congr(f.map.deg $d); replace a {V : Obj} (f : V ⟶ _) := congr(f.map.deg $a)
  replace e {V : Obj} (f : V ⟶ _) (v : V.Pt) := e (v.map f.map); replace b {V : Obj} (f : V ⟶ _) (v : V.Pt) := b (v.map f.map)
  simp only [map_add, map_mul, map_degree, eval_form, value_map] at a b d e
  have k : obj Q ◁ seg P Y ≫ m = lift (lift (fst ..) (snd .. ≫ fst ..) ≫ u) (snd .. ≫ snd ..) ≫ seg _ Y :=
    value_ext (by simp [a, d, add_assoc]) fun v => cell.surjective.forall.2 fun (k, j) => by simp [b, e, mul_assoc]
  have (y : (super γ).H _) : H.pull m (pullRight γ _ Y y) = H.pull (snd ..) (pullRight γ P Y y) :=
    (Same.bijective γ (f := obj Q ◁ seg P Y) (by simpa only [id_tensorHom] using Same.tensor (f := 𝟙 (obj Q)) same_id (same_seg P Y)) (by simp [Obj.dim_tensor])).1 <| by
      rw [H.pull_pull, H.pull_pull, k, whiskerLeft_snd, ← H.pull_pull, ← H.pull_pull, seg_pullRight, seg_pullRight]; simp
  exact ⟨lift t g ≫ m, by simp [d], by simp [e], fun y => by rw [← H.pull_pull, this]; simp⟩

theorem pullRight_congr [W.Moving] (g : W ⟶ obj (segre P Y)) (h : W ⟶ obj (segre Q Y)) (e : ∀ v, right P Y (image g v) = right Q Y (image h v)) (y) :
    H.pull g (pullRight γ P Y y) = H.pull h (pullRight γ Q Y y) := by
  obtain ⟨n, c⟩ := Nat.exists_eq_add_one.2 (Fintype.card_pos (α := (Q.Var × Y.Var) × P.Var))
  let θ : (space n).Var ≃ _ := (Fintype.equivFinOfCardEq c).symm
  obtain ⟨a, d, p, s⟩ := exists_refine γ h g (θ.trans (cell.prodCongr (.refl _)))
  obtain ⟨b, f, q, t⟩ := exists_refine γ g h (θ.trans (.trans ⟨fun p => ((p.2, p.1.2), p.1.1), fun p => ((p.2, p.1.2), p.1.1), fun _ => rfl, fun _ => rfl⟩ (cell.prodCongr (.refl _))))
  rw [← s, ← t, value_ext (g := a) (h := b) (by rw [d, f, add_comm]) fun v => cell.surjective.forall.2 fun (k, j) => ?_]
  rw [p, q, mul_comm]
  exact ((on_image g v).parts.2 _).minor ((congrArg (LiesOnLine₂ _) (e v)).mpr ((on_image h v).parts.2 _)) ..

def pull (f : Morphism X Y) : (super γ).H (obj Y) →ₐ[ℂ] (super γ).H (obj X) := (H.pull (matrix f)).comp (pullRight γ _ Y)

theorem pull_apply (f : Morphism X Y) (y) : pull γ f y = H.pull (matrix f) (pullRight γ _ Y y) := AlgHom.comp_apply ..

theorem pull_congr [W.Moving] (f : Morphism X Y) (g : Morphism Z Y) (a : W ⟶ _) (b : W ⟶ _) (e : ∀ v, f (image a v) = g (image b v)) (y) :
    H.pull a (pull γ f y) = H.pull b (pull γ g y) := by
  simp only [pull, AlgHom.comp_apply, H.pull_pull]
  exact pullRight_congr γ _ _ (by simpa only [right_matrix]) y

@[simp] theorem pull_ident (y) : pull γ (ident Y) y = y := by
  rw [pull_apply, ← Category.id_comp (matrix _), pullRight_congr γ _ (lift (𝟙 _) (𝟙 _) ≫ seg Y Y) fun v => by rw [right_matrix, ← image_map, image_seg]; simp [ident],
    ← H.pull_pull, seg_pullRight]; simp

theorem pull_pull [W.Moving] (f : Morphism X Y) (a : W ⟶ _) (b) (e : ∀ v, f (image a v) = image b v) (y) : H.pull a (pull γ f y) = H.pull b y := by
  rw [pull_congr γ f (ident Y) a b e, pull_ident]

theorem seg_left (y) : H.pull (seg P Y) (pull γ (left P Y) y) = H.pull (fst ..) y := pull_pull γ _ _ _ (by simp [image_seg]) y
theorem seg_right (y) : H.pull (seg P Y) (pull γ (right P Y) y) = H.pull (snd ..) y := pull_pull γ _ _ _ (by simp [image_seg]) y

theorem pull_comp (f : Morphism X Y) (g : Morphism Y Z) (h : Morphism X Z) (e : ∀ x, h x = g (f x)) (z) : pull γ h z = pull γ f (pull γ g z) := by
  have (P : Factor) : pullRight γ P Y (pull γ g z) = pull γ (comp g (right P Y)) z := seg_injective γ <| by
    rw [seg_pullRight]; exact pull_congr γ _ _ _ _ (by simp [image_seg]) z
  rw [pull_apply γ f, this, ← H.pull_id (pull γ h z), ← Category.id_comp (matrix f)]
  exact pull_congr γ _ _ _ _ (fun v => by rw [e, Weil.comp_apply, right_matrix]) z

end GaussianVarieties.Weil
