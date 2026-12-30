import Gln.GaussianModel.Ramanujan.Pigeonhole.MatchingError

noncomputable section
namespace RamanujanBound.Average.Link
open CategoryTheory Limits

attribute [local instance] Abelian.hasFiniteBiproducts

variable {K : Type} [Field K] {A B : Type} [Fintype A] [Fintype B] {C D E : LenCat K}

structure Avg (A : Type) [Fintype A] (C D : LenCat K) where
  w : A → ℝ
  nonneg (a) : 0 ≤ w a
  sum_eq : ∑ a, w a = 1
  obj : (A → C) → D
  map {X Y : A → C} : (∀ a, X a ⟶ Y a) → (obj X ⟶ obj Y)
  map_id (X : A → C) : (map fun a => 𝟙 (X a)) = 𝟙 _
  map_comp {X Y Z : A → C} (f : ∀ a, X a ⟶ Y a) (g : ∀ a, Y a ⟶ Z a) : (map fun a => f a ≫ g a) = map f ≫ map g
  map_add {X Y : A → C} (f g : ∀ a, X a ⟶ Y a) : (map fun a => f a + g a) = map f + map g
  map_smul {X Y : A → C} (r : K) (f : ∀ a, X a ⟶ Y a) : (map fun a => r • f a) = r • map f
  rank_map {X Y : A → C} (f : ∀ a, X a ⟶ Y a) : rank (map f) = ∑ a, w a * rank (f a)

namespace Avg
variable (M : Avg A C D) {X Y Z : A → C} {f g : ∀ a, X a ⟶ Y a} {ε : ℝ}

variable (X Y) in
def hom : (∀ a, X a ⟶ Y a) →+ (M.obj X ⟶ M.obj Y) := .mk' M.map M.map_add

@[simp] protected theorem map_zero : (M.map fun a => (0 : X a ⟶ Y a)) = 0 := (M.hom X Y).map_zero

protected theorem map_sub (f g : ∀ a, X a ⟶ Y a) : (M.map fun a => f a - g a) = M.map f - M.map g := (M.hom X Y).map_sub f g

protected theorem map_sum {ι : Type*} (s : Finset ι) (f : ι → ∀ a, X a ⟶ Y a) : (M.map fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, M.map (f i) :=
  (congrArg M.map (Finset.sum_fn s f).symm).trans (map_sum (M.hom X Y) f s)

theorem sum_le {x : A → ℝ} (h : ∀ a, x a ≤ ε) : ∑ a, M.w a * x a ≤ ε :=
  (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (M.nonneg a)).trans (by rw [← Finset.sum_mul, M.sum_eq, one_mul])

theorem rank_le (h : ∀ a, rank (f a) ≤ ε) : rank (M.map f) ≤ ε := (M.rank_map f).trans_le (M.sum_le h)

protected theorem len_obj (X : A → C) : len (M.obj X) = ∑ a, M.w a * len (X a) := by simpa [M.map_id] using M.rank_map fun a => 𝟙 (X a)

theorem isoError_le (h : ∀ a, isoError (f a) ≤ ε) : isoError (M.map f) ≤ ε := by
  refine le_of_eq_of_le ?_ (M.sum_le h)
  simp only [isoError_eq, M.len_obj, M.rank_map, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem comm {Y' : A → C} {g : ∀ a, Y a ⟶ Z a} {f' : ∀ a, X a ⟶ Y' a} {g' : ∀ a, Y' a ⟶ Z a} (h : ∀ a, f a ≫ g a = f' a ≫ g' a) :
    M.map f ≫ M.map g = M.map f' ≫ M.map g' := by simp only [← M.map_comp, h]

theorem comm_le {Y' : A → C} {g : ∀ a, Y a ⟶ Z a} {f' : ∀ a, X a ⟶ Y' a} {g' : ∀ a, Y' a ⟶ Z a} (h : ∀ a, rank (f a ≫ g a - f' a ≫ g' a) ≤ ε) :
    rank (M.map f ≫ M.map g - M.map f' ≫ M.map g') ≤ ε := by
  rw [← M.map_comp, ← M.map_comp, ← M.map_sub]; exact M.rank_le h

theorem map_congr (h : ∀ a, M.w a ≠ 0 → f a = g a) : M.map f = M.map g := by
  rw [← sub_eq_zero, ← M.map_sub, ← rank_eq_zero_iff, M.rank_map]
  exact Finset.sum_eq_zero fun a _ => by by_cases z : M.w a = 0 <;> simp [z, h a]

instance [∀ a, Epi (f a)] : Epi (M.map f) := by simp only [epi_iff_rank, M.rank_map, M.len_obj, rank_of_epi]
instance [∀ a, Mono (f a)] : Mono (M.map f) := by simp only [mono_iff_rank, M.rank_map, M.len_obj, rank_of_mono]

theorem kernel_iff (f : ∀ a, X a ⟶ Y a) {T : D} (u : T ⟶ M.obj X) : u ≫ M.map f = 0 ↔ ∃ k, k ≫ M.map (fun a => kernel.ι (f a)) = u := by
  have z : M.map (fun a => kernel.ι (f a)) ≫ M.map f = 0 := by simp [← M.map_comp]
  have e : (ShortComplex.mk _ _ z).Exact := (exact_iff_len _).2 <| by
    simp only [M.rank_map]; simp [M.len_obj, rank_of_mono, len_kernel, mul_sub]
  exact ⟨fun h => e.lift' u h, by rintro ⟨k, rfl⟩; simp [z]⟩

theorem jointly {N : Type} [Finite N] (j : N → ∀ a, X a ⟶ Y a) (h : ∀ a {T : C} (u : T ⟶ X a), (∀ x, u ≫ j x a = 0) → u = 0) {T : D}
    (u : T ⟶ M.obj X) (z : ∀ x, u ≫ M.map (j x) = 0) : u = 0 := by
  have := Fintype.ofFinite N
  have _ (a) : Mono (biproduct.lift (j · a)) :=
    Preadditive.mono_of_cancel_zero _ fun g e => h a g fun x => by simpa using e =≫ biproduct.π _ x
  refine zero_of_comp_mono (M.map fun a => biproduct.lift (j · a)) ?_
  simp [biproduct.lift_eq, M.map_sum, M.map_comp, Preadditive.comp_sum, reassoc_of% z]

def dirac [DecidableEq A] (t : A) : Avg A C C where
  w a := if a = t then 1 else 0
  nonneg _ := by positivity
  sum_eq := by simp
  obj X := X t
  map f := f t
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl
  map_smul _ _ := rfl
  rank_map _ := by simp

abbrev bind (M : Avg B D E) (N : B → Avg A C D) : Avg A C E where
  w a := ∑ b, M.w b * (N b).w a
  nonneg a := Finset.sum_nonneg fun b _ => mul_nonneg (M.nonneg b) ((N b).nonneg a)
  sum_eq := by rw [Finset.sum_comm]; simp [← Finset.mul_sum, sum_eq]
  obj X := M.obj fun b => (N b).obj X
  map f := M.map fun b => (N b).map f
  map_id _ := by simp only [Avg.map_id]
  map_comp _ _ := by simp only [Avg.map_comp]
  map_add _ _ := by simp only [Avg.map_add]
  map_smul _ _ := by simp only [Avg.map_smul]
  rank_map _ := by simp only [Avg.rank_map, Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm

theorem support_bind {M : Avg B D E} {N : B → Avg A C D} {a : A} (h : (M.bind N).w a ≠ 0) : ∃ b, M.w b ≠ 0 ∧ (N b).w a ≠ 0 := by
  simpa using Finset.exists_ne_zero_of_sum_ne_zero h

abbrev ofMean (M : Mean A C D) : Avg A C D where
  __ := M
  obj := M.obj
  map := M.map
  map_id _ := M.map_id
  map_comp := M.map_comp
  map_add := M.map_add
  map_smul _ _ := by ext; simp [Mean.map]
  rank_map _ := (rank_biproduct_map _).trans (Finset.sum_congr rfl fun a _ => RamanujanBound.rank_map (M.T a).toFunctor _)

theorem exists_part [DecidableEq A] (a : A) : ∃ (T : LenFunctor K C D (M.w a)) (i : ∀ X, T.obj X ⟶ M.obj fun _ => X)
    (p : ∀ X, (M.obj fun _ => X) ⟶ T.obj X), (∀ X, i X ≫ p X = 𝟙 _) ∧
    ∀ {X Y} (f : X ⟶ Y), p X ≫ T.map f ≫ i Y = M.map fun b => if b = a then f else 0 := by
  obtain ⟨T, _, i, p, ip, h⟩ := exists_functor_of_semi (fun X : C => M.obj fun _ => X) (fun f => M.map fun b => if b = a then f else 0)
    (fun f g => by rw [← M.map_add]; exact M.map_congr fun _ _ => by split_ifs <;> simp)
    (fun f g => by rw [← M.map_comp]; exact M.map_congr fun _ _ => by split_ifs <;> simp)
  have _ (X) : Mono (i X) := mono_of_mono_fac (ip X)
  have _ (X) : Epi (p X) := epi_of_epi_fac (ip X)
  have : T.Linear K := ⟨fun f r => by
    rw [← cancel_mono (i _), ← cancel_epi (p _), Linear.smul_comp, Linear.comp_smul, h, h, ← M.map_smul]; simp⟩
  refine ⟨.ofRank T fun f => ?_, i, p, ip, h⟩
  simpa [M.rank_map, apply_ite rank] using congrArg rank (h f)

theorem exists_mean : ∃ (N : Mean A C D) (e : ∀ X, N.obj X ≅ M.obj X), N.w = M.w ∧
    ∀ {X Y : A → C} (f : ∀ a, X a ⟶ Y a), N.map f ≫ (e Y).hom = (e X).hom ≫ M.map f := by
  classical
  choose T i p ip h using M.exists_part
  have pi (a X) : p a X ≫ i a X = M.map fun b => if b = a then 𝟙 X else 0 := by simpa using h a (𝟙 X)
  have ti (a) {X Y} (f : X ⟶ Y) : (T a).map f ≫ i a Y = i a X ≫ M.map fun b => if b = a then f else 0 := by rw [← h, reassoc_of% ip]
  refine ⟨⟨M.w, M.nonneg, M.sum_eq, T⟩, fun X =>
    ⟨biproduct.desc fun a => i a (X a) ≫ M.map (Pi.single (M := fun b => X a ⟶ X b) a (𝟙 _)),
      biproduct.lift fun a => M.map (Pi.single (M := fun b => X b ⟶ X a) a (𝟙 _)) ≫ p a (X a), ?_, ?_⟩, rfl, fun {X Y} f => ?_⟩
  · refine biproduct.hom_ext' _ _ fun a => biproduct.hom_ext _ _ fun b => ?_
    simp only [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, Category.comp_id]
    rw [← Category.assoc (M.map _), ← M.map_comp]
    obtain rfl | n := eq_or_ne a b
    · rw [M.map_congr (g := fun b => if b = a then 𝟙 (X a) else 0), ← pi]
      · simp [ip]
      · intro c _; obtain rfl | n := eq_or_ne c a <;> simp [*]
    · rw [M.map_congr (g := fun _ => 0)]
      · simp [n]
      · intro c _; obtain rfl | n := eq_or_ne c a <;> simp [*]
  · simp only [biproduct.lift_desc, Category.assoc, reassoc_of% pi, ← M.map_comp, ← M.map_sum, ← M.map_id]
    refine M.map_congr fun a _ => (Finset.sum_eq_single a (fun b _ n => ?_) (by simp)).trans (by simp)
    simp [n.symm]
  · refine biproduct.hom_ext' _ _ fun a => ?_
    simp only [Mean.map, biproduct.ι_map_assoc, biproduct.ι_desc, biproduct.ι_desc_assoc, reassoc_of% ti, Category.assoc, ← M.map_comp]
    congr 2; funext c; obtain rfl | n := eq_or_ne c a <;> simp [*]

end Avg
end RamanujanBound.Average.Link
