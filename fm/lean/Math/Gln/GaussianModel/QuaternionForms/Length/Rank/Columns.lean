import Gln.GaussianModel.QuaternionForms.Length.Defs

noncomputable section
namespace QuaternionForms.Mx
open Function MulOpposite Matrix Submodule

variable {A C ι κ μ : Type} [Ring A] [Ring C] [Fintype κ] [Fintype μ] {H : Type*} [FunLike H A C] {X Y : Submodule Aᵐᵒᵖ (ι → A)}

theorem lin_eq_sum (a : Matrix ι κ C) (x) : lin a x = ∑ j, op (x j) • fun i => a i j := by ext; simp [mulVec, dotProduct]

theorem exists_lin (f : (κ → C) →ₗ[Cᵐᵒᵖ] (ι → C)) : ∃ a, f = lin a := by
  classical
  refine ⟨.of fun i j => f (Pi.single j 1) i, LinearMap.pi_ext fun j x => ?_⟩
  rw [lin_apply, mulVec_single]
  exact Eq.trans (by simp [← Pi.single_smul]) (f.map_smul (op x) (Pi.single j 1))

theorem lin_injective : Injective (lin : Matrix ι κ C → _) := fun _ _ h => mulVec_injective (congrArg DFunLike.coe h)
@[simp] theorem lin_one [DecidableEq κ] : lin (1 : Matrix κ κ C) = .id := LinearMap.ext one_mulVec

theorem img_eq_span (a : Matrix ι κ C) : Mx.img a = .span _ (Set.range fun j i => a i j) := by
  ext y
  simp only [Mx.img, LinearMap.mem_range, lin_eq_sum, mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨x, h⟩ => ⟨unop ∘ x, h⟩⟩

protected theorem img_le {a : Matrix ι κ A} : Mx.img a ≤ X ↔ ∀ j, (fun i => a i j) ∈ X := by rw [img_eq_span, span_le, Set.range_subset_iff]; rfl
theorem col_mem (a : Matrix ι κ C) (j) : (fun i => a i j) ∈ Mx.img a := Mx.img_le.1 le_rfl j
@[simp] theorem fg_img (a : Matrix ι κ C) : (Mx.img a).FG := img_eq_span a ▸ fg_span (Set.finite_range _)
theorem img_mul_le (a : Matrix ι κ C) (b : Matrix κ μ C) : Mx.img (a * b) ≤ Mx.img a := (img_mul a b).trans_le LinearMap.map_le_range

theorem img_le_img {a : Matrix ι κ C} {b : Matrix ι μ C} : Mx.img b ≤ Mx.img a ↔ ∃ c : Matrix κ μ C, b = a * c := by
  refine ⟨fun h => ?_, fun ⟨c, h⟩ => h ▸ img_mul_le a c⟩
  choose c h using Mx.img_le.1 h
  exact ⟨.of (swap c), ext fun i j => (congrFun (h j) i).symm⟩

@[simp] theorem img_fromCols (a : Matrix ι κ C) (b : Matrix ι μ C) : Mx.img (fromCols a b) = Mx.img a ⊔ Mx.img b :=
  eq_of_forall_ge_iff fun _ => by simp [Mx.img_le]

@[simp] protected theorem img_zero : Mx.img (0 : Matrix ι κ C) = ⊥ := le_bot_iff.1 (Mx.img_le.2 fun _ => rfl)
@[simp] protected theorem img_one [DecidableEq κ] : Mx.img (1 : Matrix κ κ C) = ⊤ := by simp [Mx.img]

theorem img_diagonal [Fintype ι] [DecidableEq ι] (a : ι → C) : Mx.img (diagonal a) = .pi .univ fun i => img (a i) := by
  ext x
  simp [mem_img, QuaternionForms.mem_img, funext_iff, mulVec_diagonal, dvd_def, Classical.skolem, eq_comm]

theorem push_le {φ : H} {Z} : push φ X ≤ Z ↔ ∀ x ∈ X, (fun i => φ (x i)) ∈ Z := span_le.trans Set.image_subset_iff
theorem mem_push (φ : H) {x} (m : x ∈ X) : (fun i => φ (x i)) ∈ push φ X := push_le.1 le_rfl x m
@[gcongr] theorem push_mono (φ : H) (h : X ≤ Y) : push φ X ≤ push φ Y := span_mono (Set.image_mono h)

variable [RingHomClass H A C]

theorem push_gc (φ : H) : ∃ u, GaloisConnection (push (ι := ι) φ) u :=
  let f : (ι → A) →ₛₗ[(RingHomClass.toRingHom φ).op] (ι → C) := ⟨⟨fun x i => φ (x i), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩
  ⟨comap f, fun _ _ => push_le⟩

@[simp] theorem push_sup (φ : H) : push φ (X ⊔ Y) = push φ X ⊔ push φ Y := (push_gc φ).choose_spec.l_sup
@[simp] theorem push_bot (φ : H) : push φ (⊥ : Submodule Aᵐᵒᵖ (ι → A)) = ⊥ := (push_gc φ).choose_spec.l_bot

theorem map_lin (φ : H) (a : Matrix ι κ A) (x) : (fun i => φ (lin a x i)) = lin (a.map φ) fun i => φ (x i) := by ext; simp [mulVec, dotProduct]

@[simp] theorem push_img (φ : H) (a : Matrix ι κ A) : push φ (Mx.img a) = Mx.img (a.map φ) :=
  le_antisymm (push_le.2 fun _ ⟨x, h⟩ => ⟨_, h ▸ (map_lin φ a x).symm⟩) (Mx.img_le.2 fun j => mem_push φ (col_mem a j))

variable [Fintype ι]

@[simp] theorem push_top (φ : H) : push φ (⊤ : Submodule Aᵐᵒᵖ (ι → A)) = ⊤ := by classical simpa using push_img φ (1 : Matrix ι ι A)

omit [Fintype κ] in
theorem push_map (φ : H) (a : Matrix κ ι A) : push φ (X.map (lin a)) = (push φ X).map (lin (a.map φ)) := by
  simp only [push, map_span, map_coe, Set.image_image, map_lin]

def spread (S : Matrix ι ι A) (I : RIdeal A) : Submodule Aᵐᵒᵖ (ι → A) := (Submodule.pi .univ fun _ => I).map (lin S)

variable {S : Matrix ι ι A} {I J : RIdeal A}

@[gcongr] theorem spread_mono (h : I ≤ J) : spread S I ≤ spread S J := map_mono (pi_mono fun _ _ => h)
@[simp] theorem spread_bot : spread S ⊥ = ⊥ := by simp [spread]

theorem spread_iSup {α : Sort*} (I : α → RIdeal A) : spread S (⨆ n, I n) = ⨆ n, spread S (I n) := by
  classical simpa only [spread, ← iSup_map_single, Submodule.map_iSup] using iSup_comm

theorem spread_sup : spread S (I ⊔ J) = spread S I ⊔ spread S J := by simpa [iSup_bool_eq] using spread_iSup (S := S) (cond · I J)

variable [DecidableEq ι]

theorem spread_img (a : A) : spread S (img a) = Mx.img (S * diagonal fun _ => a) := by rw [img_mul, img_diagonal, spread]

omit [DecidableEq ι] in
@[simp] theorem push_spread (φ : H) : push φ (spread S I) = spread (S.map φ) (I.push φ) := by
  classical
  rw [show I = ⨆ a ∈ I, img a from I.span_eq.symm.trans (span_eq_iSup_of_singleton_spans _)]
  simp only [spread_iSup, (push_gc φ).choose_spec.l_iSup, RIdeal.push_iSup, RIdeal.push_img, spread_img, push_img]
  simp [Matrix.map_mul]

variable (s : S * S = 1)
include s

theorem involution_map (φ : H) : S.map φ * S.map φ = 1 := by simp [← Matrix.map_mul, s]
theorem lin_involutive : Involutive (lin S) := fun x => by simp [s]
theorem spread_top : spread S ⊤ = ⊤ := by simpa [spread, LinearMap.range_eq_top] using (lin_involutive s).surjective

theorem mem_spread {x} : x ∈ spread S I ↔ ∀ i, (S *ᵥ x) i ∈ I := by
  simp only [spread, mem_map, (lin_involutive s).eq_iff]; simp

theorem gauge_spread (G : Gauge Aᵐᵒᵖ) (I J : RIdeal A) : G (spread S I) (spread S J) = Fintype.card ι * G I J := by
  simp [spread, G.map_eq (lin_involutive s).injective]

theorem gauge_top_spread (G : Gauge Aᵐᵒᵖ) (I : RIdeal A) : G ⊤ (spread S I) = Fintype.card ι * G ⊤ I := by rw [← gauge_spread s, spread_top s]
theorem gauge_spread_bot (G : Gauge Aᵐᵒᵖ) (I : RIdeal A) : G (spread S I) ⊥ = Fintype.card ι * G I ⊥ := by rw [← gauge_spread s, spread_bot]

theorem equiv_spread (I : RIdeal A) : Nonempty (((ι → A) ⧸ spread S I) ≃ₗ[Aᵐᵒᵖ] (ι → A ⧸ I)) :=
  let f := I.mkQ.compLeft ι ∘ₗ lin S
  ⟨quotEquivOfEq _ _ (by ext; simp [mem_spread s, f, funext_iff]) ≪≫ₗ
    f.quotKerEquivOfSurjective (I.mkQ_surjective.comp_left.comp (lin_involutive s).surjective)⟩

end QuaternionForms.Mx
