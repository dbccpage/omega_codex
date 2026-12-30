import Gln.GaussianModel.Varieties.WeilCohomology.SuperAlgebra

noncomputable section
namespace GaussianVarieties.Weil.Super.H
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Function

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] {E : C} {T : Super E} {W X Y : C} (a : T.H X) (b : T.H Y) (φ : T.H (X ⊗ Y))

def int : T.H (X ⊗ Y) →ₗ[ℂ] T.H X where
  toFun φ := mk (T.int φ.even) (fun W x i p => T.int (odd (lift (fst W Y ≫ x) (snd ..)) i (fst .. ≫ p) φ))
    (by simp [Theory.pull_int]) fun W x i j k p q r => by simp only [← Theory.int_mul, pull_m, m_odd φ _ i j k]
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp] theorem even_int : φ.int.even = T.int φ.even := rfl
theorem odd_int (x : W ⟶ X) (i p) : odd x i p φ.int = T.int (odd (lift (fst W Y ≫ x) (snd ..)) i (fst .. ≫ p) φ) := rfl
theorem of_int (e : T.A (X ⊗ Y)) : of (T.int e) = (of e).int := by ext <;> simp [odd_int]

theorem pull_int (f : W ⟶ X) : pull f φ.int = (pull (lift (fst W Y ≫ f) (snd ..)) φ).int := by ext <;> simp [odd_int, Theory.pull_int]

@[simp] theorem int_mul : (pull (fst X Y) a * φ).int = a * φ.int := by
  have : pair a φ.int = T.int (pair (pull (fst X Y) a) φ) := pair_eq _ _ fun W x i j p q => by
    simp [odd_int, Theory.pull_int, ← Theory.int_mul, m_pair]
  ext
  · simp [even_mul, this]
  · simp [odd_int, Theory.pull_int, ← Theory.int_mul]

@[simp] theorem int_snd : (pull (snd X Y) b).int = b.chi • 1 := by
  ext W x i p
  · simp [chi]
  let u := (pull (snd E Y) b).int
  have e {X W} (x : W ⟶ X) (i p) : odd x i p (pull (snd X Y) b).int = T.pull p (odd (𝟙 _) i (𝟙 _) u) := by simp [u, odd_int, Theory.pull_int]
  have := congr(T.int $(m_odd u (fst E E) i false true (fst ..) (snd ..) (snd ..)))
  rw [e, e (fst ..), T.int_m, int_m_self, zero_eq_neg] at this
  rw [e, this]; simp

theorem int_Δ (f : X ⟶ Y) : (pull (lift (fst X Y ≫ f) (snd ..)) (of (T.Δ Y)) * φ).int = pull (lift (𝟙 X) f) φ := by
  rw [← of_pull]
  ext W x i p
  · simp [-of_pull, T.int_Δ]
  · simpa [-of_pull, odd_int] using T.int_Δ (x ≫ f) (odd (lift (fst W Y ≫ x) (snd ..)) i (fst .. ≫ p) φ)

def box : TensorProduct ℂ (T.H X) (T.H Y) →ₗ[ℂ] T.H (X ⊗ Y) :=
  TensorProduct.lift ((LinearMap.mul ℂ _).compl₁₂ (pull (fst ..)).toLinearMap (pull (snd ..)).toLinearMap)

@[simp] theorem box_tmul : box (a ⊗ₜ b) = pull (fst ..) a * pull (snd ..) b := rfl
theorem chi_box : (box (a ⊗ₜ b)).chi = a.chi * b.chi := (T.chi_int _).symm.trans (show (box (a ⊗ₜ b)).int.chi = _ by simp [mul_comm])
theorem box_mem : pull (fst ..) a * pull (snd ..) b ∈ box.range := ⟨a ⊗ₜ b, rfl⟩

theorem pull_swap (f : W ⟶ X) (g : W ⟶ Y) : pull g b * pull f a = pull f (of a.even) * pull g b + pull f (a - of a.even) * pull g b.par := by
  simpa using mul_swap (pull f a) (pull g b)

theorem surjective_of_Δ (h : of (T.Δ Y) ∈ box.range) : φ ∈ box.range := by
  obtain ⟨t, h⟩ := h
  have := int_Δ (pull (lift (fst (X ⊗ Y) Y ≫ fst ..) (snd ..)) φ) (snd X Y)
  simp only [pull_pull, comp_lift, lift_fst_assoc, Category.id_comp, lift_snd, lift_fst_snd, pull_id, ← h] at this
  rw [← this]; clear this h
  induction t with
  | add s t a b => simpa only [map_add, add_mul] using add_mem a b
  | tmul a b =>
    convert_to pull (snd ..) a * pull (fst ..) (pull (snd X Y) b * φ).int ∈ _
    · simp [pull_int, ← int_mul, mul_assoc]
    · rw [pull_swap]; exact add_mem (box_mem ..) (box_mem ..)

def spinor (j : Bool) : T.H E := mk 0 (fun _ x i p => T.m i j p x) (by simp) fun W x i k l p q r => by
  rw [T.m_swap i k, neg_mul, T.m_mul, neg_neg]

theorem of_m (i j) (p q : W ⟶ E) : of (T.m i j p q) = -(pull p (spinor i) * pull q (spinor j)) := by
  have : pair (pull p (spinor i)) (pull q (spinor j)) = -T.m i j p q := pair_eq _ _ fun W x k l r s => by simpa [spinor] using T.m_mul ..
  ext
  · rw [map_neg, even_mul, this]; simp [spinor]
  · simp [spinor]

theorem expand : of a.even + (of (odd (fst X E) false (snd ..) a) * pull (snd ..) (spinor true)).int = a := by
  ext W x i p
  · simp [spinor]
  · rw [← neg_inj, ← T.int_m_self (odd x i p a), T.m_swap]
    simp [odd_int, spinor, mul_comm (odd _ _ _ a), m_odd a _ i true false]

theorem pull_bijective {f : X ⟶ Y} (h : Bijective (T.pull f)) (k : Bijective (T.pull (lift (fst X E ≫ f) (snd ..)))) : Bijective (pull (T := T) f) := by
  refine ⟨fun a b e => ?_, fun a => ?_⟩
  · rw [← expand a, h.1 congr(even $e), @k.1 (odd _ _ _ a) (odd (fst ..) false (snd ..) b) (by simpa using congr(odd (fst X E) false (snd ..) $e)), expand]
  · obtain ⟨⟨x, p⟩, u, q⟩ := And.intro (h.2 a.even) (k.2 (odd (fst ..) false (snd ..) a))
    exact ⟨of x + (of u * pull (snd ..) (spinor true)).int, .trans (by simp [← p, ← q, pull_int]) (expand a)⟩

theorem box_surjective : Surjective (box : _ → T.H (X ⊗ Y)) := by
  have curve (φ : T.H (Y ⊗ E)) : φ ∈ box.range := surjective_of_Δ _ <| by
    obtain ⟨o, e⟩ := T.Δ_curve
    simp only [e, map_add, map_sub, of_m]
    exact sub_mem (add_mem (add_mem ⟨of o ⊗ₜ 1, by simp⟩ ⟨1 ⊗ₜ of o, by simp⟩) (neg_mem (box_mem ..))) (neg_mem (box_mem ..))
  refine fun φ => surjective_of_Δ φ ((Submodule.span_le (p := box.range.comap of.toLinearMap)).2 ?_ (T.Δ_mem Y))
  rintro _ ⟨u, v, rfl⟩
  obtain ⟨s, hs⟩ := curve (of u)
  obtain ⟨t, ht⟩ := curve (of v)
  simp only [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, of_int, map_mul, of_pull, ← hs, ← ht]
  clear hs ht
  induction s with
  | add _ _ a b => simpa only [map_add, add_mul] using add_mem a b
  | tmul a b => induction t with
    | add _ _ a b => simpa only [map_add, mul_add] using add_mem a b
    | tmul c d =>
      simp only [box_tmul, map_mul, pull_pull, lift_fst, lift_snd, mul_assoc]
      rw [← mul_assoc (pull _ b), pull_swap c b]
      simp only [← pull_pull, add_mul, mul_assoc, int_mul, map_add]
      simp only [← map_mul, int_snd, mul_add, mul_smul_comm, mul_one]
      exact add_mem (Submodule.smul_mem _ _ (box_mem ..)) (Submodule.smul_mem _ _ (box_mem ..))

@[elab_as_elim] theorem box_induction {P : T.H (X ⊗ Y) → Prop} (add : ∀ φ ψ, P φ → P ψ → P (φ + ψ))
    (box : ∀ a b, P (pull (fst ..) a * pull (snd ..) b)) (φ) : P φ := by
  obtain ⟨t, rfl⟩ := box_surjective φ
  induction t with
  | add _ _ a b => simpa using add _ _ a b
  | tmul => apply box

def app : T.H (X ⊗ Y) →ₗ[ℂ] T.H Y →ₗ[ℂ] T.H X := ((LinearMap.mul ℂ _).compl₂ (pull (snd ..)).toLinearMap).compr₂ int

theorem app_apply : app φ b = (φ * pull (snd ..) b).int := rfl

@[simp] theorem app_box (c) : app (pull (fst ..) a * pull (snd ..) b) c = (b * c).chi • a := by
  rw [app_apply, mul_assoc, ← map_mul, int_mul, int_snd]; simp

@[simp] theorem app_Δ : app (of (T.Δ X)) a = a := by simpa [app_apply] using int_Δ (pull (snd X X) a) (𝟙 X)

def form : LinearMap.BilinForm ℂ (T.H X) := (LinearMap.mul ℂ _).compr₂ chi

@[simp] theorem form_apply (c) : form a c = (a * c).chi := rfl

theorem app_comp_box : app ∘ₗ box = dualTensorHom ℂ (T.H Y) (T.H X) ∘ₗ form.rTensor _ ∘ₗ (TensorProduct.comm ℂ (T.H X) (T.H Y)).toLinearMap :=
  TensorProduct.ext' fun a b => LinearMap.ext (by simp)

instance : FiniteDimensional ℂ (T.H X) := by
  have (φ : T.H (X ⊗ X)) : (app φ).range.FG := by
    induction φ using box_induction with
    | add φ ψ a b => rw [map_add]; exact (a.sup b).of_le (LinearMap.range_add_le ..)
    | box a b => exact (Submodule.fg_span_singleton a).of_le (by rintro _ ⟨c, rfl⟩; exact Submodule.mem_span_singleton.2 ⟨_, (app_box ..).symm⟩)
  exact ⟨(this _).of_le fun a _ => ⟨a, app_Δ a⟩⟩

variable {a} in
theorem eq_zero (h : ∀ b, (b * a).chi = 0) : a = 0 := by
  rw [← app_Δ a]
  induction of (T.Δ X) using box_induction <;> simp_all

theorem ext_chi {a c : T.H X} (h : ∀ b, (b * a).chi = (b * c).chi) : a = c := sub_eq_zero.1 (eq_zero (by simp [mul_sub, h]))

theorem form_bijective : Bijective (form : T.H X → _) := by
  have : Injective (form : T.H X → _) := fun a c h => ext_chi fun b => by simpa [chi_swap b] using congr($h b.par)
  exact ⟨this, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1 this⟩

theorem app_box_bijective : Bijective (app ∘ (box : _ → T.H (X ⊗ Y))) := by
  rw [← LinearMap.coe_comp, app_comp_box]
  exact (TensorProduct.comm ℂ (T.H X) (T.H Y) ≪≫ₗ (LinearEquiv.ofBijective _ form_bijective).rTensor _ ≪≫ₗ dualTensorHomEquiv ℂ _ _).bijective

theorem box_bijective : Bijective (box : _ → T.H (X ⊗ Y)) := ⟨app_box_bijective.1.of_comp, box_surjective⟩

theorem app_bijective : Bijective (app : T.H (X ⊗ Y) → _) := (Bijective.of_comp_iff _ box_bijective).1 app_box_bijective

def kernel : (T.H Y →ₗ[ℂ] T.H X) ≃ₗ[ℂ] T.H (X ⊗ Y) := (LinearEquiv.ofBijective _ app_bijective).symm

@[simp] theorem app_kernel (f : T.H Y →ₗ[ℂ] T.H X) : app (kernel f) = f := kernel.symm_apply_apply f
@[simp] theorem kernel_app : kernel (app φ) = φ := kernel.apply_symm_apply φ

theorem par_app : (app φ b).par = app φ.par b.par := by
  rw [app_apply, app_apply, ← par_pull, ← map_mul]; ext <;> simp [-map_mul, odd_int]

theorem of_kernel {f : T.H Y →ₗ[ℂ] T.H X} (h : ∀ b, (f b).par = f b.par) : of (kernel f).even = kernel f := by
  have : (kernel f).par = kernel f := app_bijective.1 (LinearMap.ext fun b => by simpa [h] using (par_app b.par (kernel f)).symm)
  rw [of_even, this]; module

def str : Module.End ℂ (T.H X) →ₗ[ℂ] ℂ := LinearMap.trace ℂ _ ∘ₗ .mulLeft ℂ par.toLinearMap

theorem str_app (φ : T.H (X ⊗ X)) : str (app φ) = (pull (lift (𝟙 X) (𝟙 X)) φ).chi := by
  induction φ using box_induction with
  | add => simp_all
  | box a b =>
    have : par.toLinearMap * app (pull (fst ..) a * pull (snd ..) b) = (form b).smulRight a.par := LinearMap.ext (by simp)
    simp [str, this, chi_swap a]

end GaussianVarieties.Weil.Super.H
