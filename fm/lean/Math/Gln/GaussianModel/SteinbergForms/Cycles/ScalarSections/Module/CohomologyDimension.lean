import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Module.Main

noncomputable section

namespace SteinbergForms.Scalar

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Lam Submodule
open SteinbergRankThree (Bop)
open scoped ENNReal

variable {K : Lin} [Tensor K] [ValuedField K] {M N : Type} [AddCommGroup M] [Module (Bop K)ᵐᵒᵖ M] [AddCommGroup N] [Module (Bop K)ᵐᵒᵖ N]

variable (K M) in
abbrev ComplexSubmodule := Submodule (Bop K)ᵐᵒᵖ M

variable (K M) in
abbrev Endo := Module.End (Bop K)ᵐᵒᵖ M

def quot (A B : ComplexSubmodule K M) : ℝ≥0∞ := dim (A.map B.mkQ)

section

variable {A B C D : ComplexSubmodule K M} {A' B' : ComplexSubmodule K N} (f : M →ₗ[(Bop K)ᵐᵒᵖ] N)

theorem quot_eq_zero (h : A ≤ B) : quot A B = 0 := Almost.of_le h

theorem quot_le_dim (A B : ComplexSubmodule K M) : quot A B ≤ dim A := dim_map_le ..

@[gcongr] theorem quot_mono (a : A ≤ C) (b : D ≤ B) : quot A B ≤ quot C D := (dim_mono (map_mono a)).trans (dim_quot_anti _ b)

theorem quot_le (a : A ≤ B ⊔ C) (b : D ≤ B) : quot A B ≤ quot C D :=
  (quot_mono a le_rfl).trans (by rw [quot, Submodule.map_sup, mkQ_map_self, bot_sup_eq]; exact quot_mono le_rfl b)

theorem quot_map (A B) : quot (map f A) B = quot A (comap f B) := by rw [quot, ← map_comp, ← dim_map_ker, LinearMap.ker_comp, ker_mkQ, quot]

theorem quot_le_of_inf (h : A ⊓ C ≤ B) : quot A B ≤ quot A C := dim_map_le_dim_map fun x a c => by simpa using h ⟨a, by simpa using c⟩

theorem quot_add (A) (h : B ≤ C) : quot A C + quot (A ⊓ C) B = quot A B := by
  rw [quot.eq_1 A B, ← dim_quot_add (A.map B.mkQ) (C.map B.mkQ), ← quot, quot_map, map_inf_eq_map_inf_comap, comap_map_mkQ, sup_of_le_right h]; rfl

theorem quot_le_add (A B C : ComplexSubmodule K M) : quot A B ≤ quot A C + quot (A ⊓ C) B :=
  (quot_mono le_rfl inf_le_left).trans ((quot_add A (inf_le_right : B ⊓ C ≤ C)).ge.trans (add_le_add_right (quot_le_of_inf (by order)) _))

theorem quot_le_of_injective (m : ∀ x ∈ A, f x ∈ A') (h : ∀ x ∈ A, f x ∈ B' → x ∈ B) : quot A B ≤ quot A' B' :=
  (quot_le_of_inf (C := comap f B') fun x m => h x m.1 m.2).trans ((quot_map ..).ge.trans (quot_mono (map_le_iff_le_comap.2 m) le_rfl))

theorem quot_le_of_surjective (m : ∀ x ∈ B, f x ∈ B') (h : ∀ y ∈ A', ∃ x ∈ A, y - f x ∈ B') : quot A' B' ≤ quot A B :=
  (quot_le (fun y k => let ⟨x, a, b⟩ := h y k; mem_sup.2 ⟨_, b, _, mem_map_of_mem a, sub_add_cancel ..⟩) le_rfl).trans
    ((quot_map ..).trans_le (quot_mono le_rfl m))

theorem quot_pi {ι : Type} [Fintype ι] (A B : ι → ComplexSubmodule K M) : quot (pi .univ A) (pi .univ B) = ∑ i, quot (A i) (B i) := by
  have e : pi .univ B = LinearMap.ker (.piMap fun i => (B i).mkQ) := by ext; simp [funext_iff]
  simp only [quot]; rw [e, dim_map_ker, ← dim_pi]; congr 1
  exact SetLike.coe_injective (Set.piMap_image_univ_pi ..)

end

def hdim (d : Endo K M) (A B : ℤ → ComplexSubmodule K M) (k : ℤ) : ℝ≥0∞ := quot (A k ⊓ comap d (B (k + 1))) (B k ⊔ map d (A (k - 1)))

structure IsComplex (d : Endo K M) (A : ℤ → ComplexSubmodule K M) : Prop where
  sq (x) : d (d x) = 0
  mem {k x} : x ∈ A k → d x ∈ A (k + 1)

variable {d : Endo K M} {A B C : ℤ → ComplexSubmodule K M} {d' : Endo K N} {A' B' : ℤ → ComplexSubmodule K N}

theorem IsComplex.pred (a : IsComplex d A) {k x} (m : x ∈ A (k - 1)) : d x ∈ A k := by simpa using a.mem m

theorem mem_sup_map {A : ComplexSubmodule K M} {B : ComplexSubmodule K N} {f : M →ₗ[(Bop K)ᵐᵒᵖ] N} {y} : y ∈ B ⊔ map f A ↔ ∃ x ∈ A, y - f x ∈ B :=
  ⟨fun h => by obtain ⟨b, m, _, ⟨x, a, rfl⟩, rfl⟩ := mem_sup.1 h; exact ⟨x, a, by simpa⟩,
    fun ⟨_, a, b⟩ => mem_sup.2 ⟨_, b, _, mem_map_of_mem a, sub_add_cancel ..⟩⟩

theorem cohomologyDim_middle (a : IsComplex d A) (l : B ≤ C) (k) : hdim d A B k ≤ hdim d A C k + hdim d (A ⊓ C) B k := by
  refine (quot_le_add _ _ (C k ⊔ map d (A (k - 1)))).trans (add_le_add (quot_mono (by gcongr; exact l _) le_rfl) <|
    quot_le (fun y ⟨z, m⟩ => ?_) (by gcongr; exact inf_le_left))
  obtain ⟨x, m, c⟩ := mem_sup_map.1 m
  exact mem_sup.2 ⟨_, mem_sup_right (mem_map_of_mem m), _, ⟨⟨sub_mem z.1 (a.pred m), c⟩, by simpa [a.sq] using z.2⟩, add_sub_cancel ..⟩

theorem cohomologyDim_left (a : IsComplex d A) (l : B ≤ C) (k) : hdim d (A ⊓ C) B k ≤ hdim d A B k + hdim d A C (k - 1) := by
  refine (quot_le_add _ _ (B k ⊔ map d (A (k - 1)))).trans (add_le_add (quot_mono (by gcongr; exact inf_le_left) le_rfl) ?_)
  refine le_trans (quot_le_of_surjective d (A := A (k - 1) ⊓ comap d (C (k - 1 + 1))) (B := comap d (B k ⊔ map d ((A ⊓ C) (k - 1))))
    (fun _ => id) fun y ⟨z, m⟩ => ?_)
    (quot_le_of_inf fun y ⟨z, m⟩ => ?_)
  · obtain ⟨x, m, b⟩ := mem_sup_map.1 m
    exact ⟨x, ⟨m, by simpa using sub_mem z.1.2 (l k b)⟩, mem_sup_left b⟩
  · obtain ⟨x, m, c⟩ := mem_sup_map.1 m
    exact mem_comap.2 (mem_sup_map.2 ⟨y - d x, ⟨sub_mem z.1 (a.pred m), c⟩, by simp [a.sq]⟩)

theorem cohomologyDim_right (a : IsComplex d A) (l : B ≤ C) (k) : hdim d A C k ≤ hdim d A B k + hdim d (A ⊓ C) B (k + 1) := by
  refine (quot_le_add _ _ (C k ⊔ A k ⊓ comap d (B (k + 1)))).trans ((add_comm ..).trans_le <| add_le_add
    (quot_le (inf_le_of_right_le (sup_le_sup_right le_sup_left _)) (sup_le_sup_right (l k) _)) <|
      quot_le_of_injective d (fun x m => ⟨⟨a.mem m.1, m.2⟩, by simp [a.sq]⟩) fun y z m => ?_)
  obtain ⟨x, m, b⟩ := mem_sup_map.1 m
  rw [add_sub_cancel_right] at m
  exact mem_sup.2 ⟨x, m.2, y - x, ⟨sub_mem z.1 m.1, by simpa using b⟩, add_sub_cancel ..⟩

structure IsIso (f : M →ₗ[(Bop K)ᵐᵒᵖ] N) (A B : ComplexSubmodule K M) (A' B' : ComplexSubmodule K N) : Prop where
  mem {x} : x ∈ A → f x ∈ A'
  mem_iff {x} : x ∈ A → (f x ∈ B' ↔ x ∈ B)
  onto : ∀ y ∈ A', ∃ x ∈ A, y - f x ∈ B'

theorem IsIso.quot_eq {f} {A B : ComplexSubmodule K M} {A' B' : ComplexSubmodule K N} (h : IsIso f A B A' B') : quot A B = quot A' B' :=
  (quot_le_of_injective f (fun _ => h.mem) fun _ m => (h.mem_iff m).1).antisymm <|
    (quot_le_of_surjective f (B := comap f B') (fun _ => id) h.onto).trans (quot_le_of_inf fun _ m => (h.mem_iff m.1).2 m.2)

theorem cohomologyDim_congr (a : IsComplex d A) (b : IsComplex d' B') {f} (h : ∀ k, IsIso f (A k) (B k) (A' k) (B' k))
    (e : ∀ k, ∀ x ∈ A k, d' (f x) - f (d x) ∈ B' (k + 1)) (k) : hdim d A B k = hdim d' A' B' k := by
  have z {x} (m : x ∈ A k) : d' (f x) ∈ B' (k + 1) ↔ d x ∈ B (k + 1) := by rw [← (h _).mem_iff (a.mem m), ← sub_mem_iff_left _ (e k x m), sub_sub_cancel]
  have e' {x} (m : x ∈ A (k - 1)) : d' (f x) - f (d x) ∈ B' k := by simpa using e _ x m
  refine IsIso.quot_eq (f := f) ⟨fun m => ⟨(h k).mem m.1, (z m.1).2 m.2⟩, fun {x} m => ?_, fun y m => ?_⟩
  · simp only [mem_sup_map]
    refine ⟨fun ⟨y, p, q⟩ => ?_, fun ⟨y, p, q⟩ => ⟨f y, (h _).mem p, by simpa using sub_mem (((h k).mem_iff (sub_mem m.1 (a.pred p))).2 q) (e' p)⟩⟩
    obtain ⟨u, p, r⟩ := (h _).onto y p
    exact ⟨u, p, ((h k).mem_iff (sub_mem m.1 (a.pred p))).1 (by simpa using add_mem (add_mem q (b.pred r)) (e' p))⟩
  · obtain ⟨x, p, q⟩ := (h k).onto y m.1
    exact ⟨x, ⟨p, (z p).1 (by simpa using sub_mem (mem_comap.1 m.2) (b.mem q))⟩, mem_sup_left q⟩

end SteinbergForms.Scalar
