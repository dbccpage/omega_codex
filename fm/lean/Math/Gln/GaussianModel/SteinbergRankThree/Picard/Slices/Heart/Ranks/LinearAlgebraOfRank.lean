import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Ranks.Basic
import Gln.GaussianModel.Foundations.Ultralimits.Completeness
import Gln.GaussianModel.Foundations.Ultralimits.Quotient
import Gln.GaussianModel.Foundations.Classes.GeneratedClasses
import Gln.GaussianModel.Foundations.Classes.Transport
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section

namespace SteinbergRankThree.Picard.Slices
open GaussianFoundations CategoryTheory Limits Pretriangulated

namespace Images

theorem exists_completion {L : Lin} (r : Prerank L) : ∃ (K : Lin) (_ : Ranked K) (_ : Complete K) (φ : GaussianFoundations.Hom L K),
    (DenseRange fun X : L.Sub Unit => φ X) ∧ ∀ X : L.Sub Unit, rk (φ X) = r.rank X := by
  let d := (ultra (Filter.hyperfilter ℕ) fun _ => r.Quot).diag
  let ψ := d.toHom.comp r.proj
  let P := ((⊤ : GaussianFoundations.Class L).image ψ).closure
  refine ⟨P.lin, inferInstance, P.complete_lin (GaussianFoundations.Class.closed_closure _),
    .mk' (fun X => P.toLin (ψ X) (GaussianFoundations.Class.le_closure _ ⟨X, trivial, rfl⟩)) (fun X Y => P.incl_eq_iff.1 (ψ.map_inf X Y))
      (fun f X => P.incl_eq_iff.1 (ψ.map_map f X)) fun f X => P.incl_eq_iff.1 (ψ.map_comap f X),
    Metric.denseRange_iff.2 fun Y ε p => ?_, fun X => (d.rk_eq _).trans (r.rk_proj X)⟩
  obtain ⟨_, ⟨X, -, rfl⟩, h⟩ := GaussianFoundations.Class.closure_iff.1 (P.incl_mem Y) ε p
  exact ⟨X, (P.dist_incl ..).symm.trans_lt h⟩

def rational : Prerank (Lin.ofModule ℚ ℚ) where
  rank X := Module.finrank ℚ (Lin.Sub.ofModule.symm X)
  top := by rw [OrderIso.map_top]; simp
  exact f X := by
    let g := (f.linearMap ℚ).domRestrict (Lin.Sub.ofModule.symm X)
    rw [← g.finrank_range_add_finrank_ker, ← Submodule.finrank_map_subtype_eq _ g.ker, LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
      Submodule.map_comap_subtype, Nat.cast_add, add_comm]
    rfl
  mono h := Nat.cast_le.2 (Submodule.finrank_mono (Lin.Sub.ofModule.symm.monotone h))

variable {T ι κ : Type} [Category.{0} T] [Preadditive T] {A B B' W : T}

def group (f : ι → (B ⟶ W)) : AddSubgroup (ι → ∀ A, A ⟶ W) :=
  (AddMonoidHom.mk' (fun (u : ∀ A, A ⟶ B) i A => u A ≫ f i) fun _ _ => by ext; simp).range

theorem mem_group {f : ι → (B ⟶ W)} {x} : x ∈ group f ↔ ∀ A, ∃ u : A ⟶ B, ∀ i, u ≫ f i = x i A := by
  rw [Classical.skolem]; exact exists_congr fun u => by simpa [funext_iff] using forall_comm

theorem exists_of_le {f : ι → (B ⟶ W)} {g : ι → (B' ⟶ W)} (h : group f ≤ group g) : ∃ u, ∀ i, u ≫ g i = f i := by
  classical simpa using mem_group.1 (h ⟨Pi.single B (𝟙 B), rfl⟩) B

theorem app_comp (m : Mat ι κ) (u : A ⟶ B) (f : ι → (B ⟶ W)) (k) : m.app (fun i => u ≫ f i) k = u ≫ m.app f k :=
  m.app_natural (Preadditive.leftComp W u) f k

theorem app_eval (m : Mat ι κ) (x : ι → ∀ A, A ⟶ W) (k) : m.app x k A = m.app (fun i => x i A) k :=
  (m.app_natural (Pi.evalAddMonoidHom _ A) x k).symm

theorem map_group (m : Mat ι κ) (f : ι → (B ⟶ W)) : (group f).map m.app = group (m.app f) := by
  rw [group, AddMonoidHom.map_range]; congr 1; ext; simp [app_eval, app_comp]

variable [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] [Finite ι] [Finite κ]

theorem exists_kernel (f : ι → (B ⟶ W)) : ∃ (K : T) (k : K ⟶ B), ∀ {A} (u : A ⟶ B), (∀ i, u ≫ f i = 0) ↔ ∃ v, u = v ≫ k := by
  obtain ⟨K, k, δ, m⟩ := distinguished_cocone_triangle₁ (biproduct.lift f)
  have z : k ≫ biproduct.lift f = 0 := comp_distTriang_mor_zero₁₂ _ m
  refine ⟨K, k, fun u => ⟨fun h => Triangle.coyoneda_exact₂ _ m u (show u ≫ biproduct.lift f = 0 by ext; simp [h]), ?_⟩⟩
  rintro ⟨v, rfl⟩ i; simpa using v ≫= z =≫ biproduct.π _ i

theorem group_π : group (biproduct.π fun _ : ι => W) = ⊤ := top_unique fun x _ => mem_group.2 fun A => ⟨biproduct.lift (x · A), by simp⟩

theorem exists_inf (m : Mat ι κ) (f : ι → (B ⟶ W)) (g : κ → (B' ⟶ W)) : ∃ (K : T) (k : ι → (K ⟶ W)), group k = group f ⊓ (group g).comap m.app := by
  obtain ⟨K, k, h⟩ := exists_kernel fun j => biprod.fst ≫ m.app f j - biprod.snd ≫ g j
  refine ⟨K, fun i => k ≫ biprod.fst ≫ f i, AddSubgroup.ext fun x => ?_⟩
  simp only [AddSubgroup.mem_inf, AddSubgroup.mem_comap, mem_group, ← forall_and, app_eval]
  refine forall_congr' fun A => ⟨fun ⟨v, e⟩ => ⟨⟨v ≫ k ≫ biprod.fst, by simpa⟩, v ≫ k ≫ biprod.snd, fun j => .symm ?_⟩, fun ⟨⟨u, e⟩, u', e'⟩ => ?_⟩
  · simpa [← e, app_comp, sub_eq_zero] using (h _).2 ⟨v, rfl⟩ j
  obtain ⟨v, q⟩ := (h (biprod.lift u u')).1 fun j => by simp [e', ← e, app_comp]
  exact ⟨v, fun i => by simp [← reassoc_of% q, e]⟩

variable (W) in
@[reducible] def lin : Lin where
  M := ∀ A, A ⟶ W
  IsSub {ι} X := ∃ (B : T) (f : ι → (B ⟶ W)), group f = X
  top := ⟨_, _, group_π⟩
  inf := by
    rintro ι _ _ _ ⟨B, f, rfl⟩ ⟨B', g, rfl⟩
    obtain ⟨K, k, e⟩ := exists_inf 1 f g
    exact ⟨K, k, by ext; simp [e]⟩
  map m _ := fun ⟨B, f, e⟩ => ⟨B, m.app f, by rw [← e, map_group]⟩
  comap {ι _ _ _} m _ := fun ⟨B, f, e⟩ => by simpa [group_π, e] using exists_inf m (biproduct.π fun _ : ι => W) f

def sub (f : ι → (B ⟶ W)) : (lin W).Sub ι := ⟨group f, B, f, rfl⟩

omit [Finite ι] in
theorem mem_sub {f : ι → (B ⟶ W)} {x} : x ∈ sub f ↔ ∀ A, ∃ u : A ⟶ B, ∀ i, u ≫ f i = x i A := mem_group

omit [Finite ι] in
theorem exists_sub (X : (lin W).Sub ι) : ∃ (B : T) (f : ι → (B ⟶ W)), sub f = X := by obtain ⟨_, B, f, rfl⟩ := X; exact ⟨B, f, rfl⟩

theorem map_sub (m : Mat ι κ) (f : ι → (B ⟶ W)) : (sub f).map m = sub (m.app f) := Lin.Sub.ext (AddSubgroup.ext_iff.1 (map_group m f))

def im (f : B ⟶ W) : (lin W).Sub Unit := sub fun _ => f

theorem im_desc (f : B ⟶ W) (g : B' ⟶ W) : im (biprod.desc f g) = im f ⊔ im g := by
  refine le_antisymm ?_ (sup_le ?_ ?_) <;> rintro _ ⟨u, rfl⟩
  · exact Lin.Sub.mem_sup.2 ⟨_, ⟨(u · ≫ biprod.fst), rfl⟩, _, ⟨(u · ≫ biprod.snd), rfl⟩, by ext; simp [biprod.desc_eq]⟩
  exacts [⟨(u · ≫ biprod.inl), by simp⟩, ⟨(u · ≫ biprod.inr), by simp⟩]

def op : (W ⟶ W) →+ (lin W).Map Unit Unit :=
  .mk' (fun g => ⟨fun x i A => x i A ≫ g, sub (Sum.elim (fun _ => 𝟙 W) fun _ => g), fun x y => by
    simp [Lin.Sub.Rel, mem_sub, funext_iff, Unique.forall_iff]⟩) fun _ _ => Lin.Map.ext fun _ => funext₂ fun _ _ => Preadditive.comp_add ..

theorem op_comp (f g : W ⟶ W) : op (f ≫ g) = op g * op f := Lin.Map.ext fun _ => funext₂ fun _ _ => (Category.assoc ..).symm

theorem image_op (f : B ⟶ W) (g : W ⟶ W) : (op g).image (im f) = im (f ≫ g) := by
  ext x; rw [Lin.Map.mem_image]; constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨u, funext₂ fun _ _ => (Category.assoc ..).symm⟩
  · rintro ⟨u, rfl⟩; exact ⟨_, ⟨u, rfl⟩, funext₂ fun _ _ => Category.assoc ..⟩

variable [IsTriangulated T] (ρ : Rank T)

def rank (X : (lin W).Sub ι) : ℝ := ρ.rk (biproduct.lift (exists_sub X).choose_spec.choose)

theorem rk_le {f : ι → (B ⟶ W)} {g : ι → (B' ⟶ W)} (h : sub f ≤ sub g) : ρ.rk (biproduct.lift f) ≤ ρ.rk (biproduct.lift g) := by
  obtain ⟨u, e⟩ := exists_of_le h
  rw [show biproduct.lift f = u ≫ biproduct.lift g by ext; simp [e]]; exact ρ.comp_le_right ..

theorem rank_sub (f : ι → (B ⟶ W)) : rank ρ (sub f) = ρ.rk (biproduct.lift f) :=
  have e := (exists_sub (sub f)).choose_spec.choose_spec
  (rk_le ρ e.le).antisymm (rk_le ρ e.ge)

theorem rank_im (f : B ⟶ W) : rank ρ (im f) = ρ.rk f := by
  refine (rank_sub ..).trans (le_antisymm ?_ (by simpa using ρ.comp_le_left (biproduct.lift fun _ : Unit => f) (biproduct.π _ ())))
  rw [show biproduct.lift (fun _ : Unit => f) = f ≫ biproduct.lift fun _ => 𝟙 W by ext; simp]; exact ρ.comp_le_left ..

theorem rank_exact (m : Mat ι κ) (X : (lin W).Sub ι) : rank ρ (X ⊓ .ker m) + rank ρ (X.map m) = rank ρ X := by
  obtain ⟨B, f, rfl⟩ := exists_sub X
  obtain ⟨K, k, h⟩ := exists_kernel (m.app f)
  have e : sub f ⊓ .ker m = sub (k ≫ f ·) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨⟨u, rfl⟩, z⟩
      refine mem_sub.2 fun A => ?_
      obtain ⟨v, q⟩ := (h (u A)).1 fun j => (Eq.trans · (congrFun₂ z j A)) (by simp [app_eval, app_comp])
      exact ⟨v, by simp [q]⟩
    rintro _ ⟨v, rfl⟩
    exact ⟨⟨(v · ≫ k), by simp⟩, funext₂ fun j A => .trans (by simp [app_eval, app_comp]) ((h _).2 ⟨v A, rfl⟩ j)⟩
  let s := biproduct.lift (m.app (biproduct.π fun _ : ι => W))
  have c : biproduct.lift f ≫ s = biproduct.lift (m.app f) := by ext; simp [s, ← app_comp]
  rw [e, map_sub, rank_sub, rank_sub, rank_sub, show biproduct.lift (k ≫ f ·) = k ≫ biproduct.lift f by ext; simp]
  obtain ⟨P, p, q, z, r⟩ := exists_pullback (biproduct.lift f) s (0 : B ⟶ _)
  obtain ⟨v, rfl⟩ := (h p).1 fun j => by simpa [c] using z =≫ biproduct.π _ j
  have a := ρ.frobenius k (biproduct.lift f) s
  specialize r ρ
  rw [c, show k ≫ biproduct.lift (m.app f) = 0 by ext j; simpa using (h k).2 ⟨𝟙 _, by simp⟩ j, ρ.rk_zero] at a
  rw [c, ρ.rk_zero, biprod.desc_eq, comp_zero, add_zero, Category.assoc] at r
  linarith [ρ.comp_le_right v (k ≫ biproduct.lift f), ρ.comp_le_right (biprod.fst : B ⊞ B ⟶ B) (biproduct.lift (m.app f))]

def prerank (p : 0 < ρ.rk (𝟙 W)) : Prerank (lin W) where
  rank X := (ρ.rk (𝟙 W))⁻¹ * rank ρ X
  top := by rw [← top_unique (a := im (𝟙 W)) fun x _ => ⟨x (), by simp⟩, rank_im, inv_mul_cancel₀ p.ne']
  exact m X := by rw [← mul_add, rank_exact]
  mono {_ _ X Y} h := by
    obtain ⟨_, f, rfl⟩ := exists_sub X; obtain ⟨_, g, rfl⟩ := exists_sub Y
    rw [rank_sub, rank_sub]; gcongr; exact rk_le ρ h

end Images

open Images in
theorem Rank.nonempty_picture {T α : Type} [Category.{0} T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
    [Pretriangulated T] [IsTriangulated T] (ρ : Rank T) {X : α → T} (h : (Set.range X).Finite) : Nonempty (Picture ρ X) := by
  have := h.to_subtype
  obtain ⟨W, i, p, e⟩ : ∃ (W : T) (i : ∀ a, X a ⟶ W) (p : ∀ a, W ⟶ X a), ∀ a, i a ≫ p a = 𝟙 _ :=
    ⟨_, fun a => biproduct.ι (fun Y : Set.range X => Y.1) ⟨_, a, rfl⟩, _, fun a => biproduct.ι_π_self (fun Y : Set.range X => Y.1) ⟨_, a, rfl⟩⟩
  have e' (a) {Y} (g : X a ⟶ Y) : i a ≫ p a ≫ g = g := by rw [← Category.assoc, e, Category.id_comp]
  have r (a) {B} (f : B ⟶ X a) : ρ.rk (f ≫ i a) = ρ.rk f := (ρ.comp_le_left ..).antisymm (by simpa [e] using ρ.comp_le_left (f ≫ i a) (p a))
  obtain z | pos := (ρ.nonneg (𝟙 W)).eq_or_lt
  · obtain ⟨L, _, _, -⟩ := exists_completion rational
    refine ⟨L, 1, one_pos, fun _ _ _ => ⊥, fun a B f => ?_, by simp, fun {a Y} l ε q => ⟨_, 𝟙 _, by simpa [le_bot_iff.1 l]⟩, fun _ _ => 0,
      by simp, by simp, by simp⟩
    simpa using (ρ.nonneg f).antisymm (by simpa [r, ← z] using ρ.comp_le_right (f ≫ i a) (𝟙 W))
  obtain ⟨L, _, _, φ, d, k⟩ := exists_completion (prerank ρ pos)
  have image {B} (f : B ⟶ W) (g : W ⟶ W) : (φ.onMap (Images.op g)).image (φ (Images.im f)) = φ (Images.im (f ≫ g)) := by rw [← φ.map_image, image_op]
  have mul (f g : W ⟶ W) : φ.onMap (Images.op g) * φ.onMap (Images.op f) = φ.onMap (Images.op (f ≫ g)) := by rw [Images.op_comp, φ.onMap_mul]
  have fix {a x} (m : x ∈ φ (Images.im (𝟙 _ ≫ i a))) : φ.onMap (Images.op (p a ≫ i a)) x = x := by
    rw [Category.id_comp, ← e' a (i a), ← image] at m
    obtain ⟨y, -, rfl⟩ := Lin.Map.mem_image.1 m
    rw [← Lin.Map.mul_apply, mul, Category.assoc, e']
  refine ⟨L, _, inv_pos.2 pos, fun a _ f => φ (Images.im (f ≫ i a)), fun a B f => (k _).trans (congrArg _ ((rank_im ..).trans (r ..))),
    fun a B B' f g => ?_, fun {a Y} l ε q => ?_, fun a b => .mk' (fun g => φ.onMap (Images.op (p a ≫ g ≫ i b))) (by simp),
    fun m => by simpa using fix m, fun f g => by simp [mul, e'], fun f g => by simp [image, e']⟩
  · rw [← φ.map_sup, ← Images.im_desc]; congr 2; ext <;> simp
  obtain ⟨Z, near⟩ := Metric.denseRange_iff.1 d Y ε q
  obtain ⟨B, f, rfl⟩ := exists_sub Z
  have same : (φ.onMap (Images.op (p a ≫ i a))).image Y = Y :=
    le_antisymm (Lin.Map.image_le_iff.2 fun x m => by simpa [fix (l m)]) fun x m => Lin.Map.mem_image.2 ⟨x, m, fix (l m)⟩
  have := (φ.onMap (Images.op (p a ≫ i a))).dist_image_le Y (φ (Images.im (f ())))
  rw [same, image, dist_comm, ← Category.assoc] at this
  exact ⟨B, _, this.trans_lt near⟩

end SteinbergRankThree.Picard.Slices
