import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.Length

noncomputable section
namespace SteinbergRankThree.Bundles.Curves
open Submodule LinearMap Function
open scoped ENNReal
universe u
variable {R V V' : Type u} [Ring R] [Length R] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V'] {A B : Submodule R V}
  (f : V →ₗ[R] V')

theorem len_inf_add_lenMod (A B : Submodule R V) : len (A ⊓ B) + lenMod A B = len A := by simpa [lenMod] using len_ker_add_map B.mkQ A

@[gcongr] theorem len_mono (h : A ≤ B) : len A ≤ len B := by rw [← len_inf_add_lenMod B A, inf_eq_right.2 h]; exact le_self_add

theorem len_map_le (A : Submodule R V) : len (A.map f) ≤ len A := le_add_self.trans (len_ker_add_map f A).le

variable {f} in
theorem len_map (h : Injective f) (A : Submodule R V) : len (A.map f) = len A := by simpa [ker_eq_bot.2 h] using len_ker_add_map f A

@[simp] theorem len_top_coe (A : Submodule R V) : len (⊤ : Submodule R A) = len A := by simpa using (len_map A.injective_subtype ⊤).symm

theorem len_top_congr (e : V ≃ₗ[R] V') : len (⊤ : Submodule R V) = len (⊤ : Submodule R V') := by
  simpa using (len_map (f := e.toLinearMap) e.injective ⊤).symm

theorem len_ker_add_range : len (ker f) + len (range f) = len (⊤ : Submodule R V) := by simpa using len_ker_add_map f ⊤

theorem len_add_lenMod (A B : Submodule R V) : len B + lenMod A B = len (A ⊔ B) := by
  simpa [lenMod, Submodule.map_sup] using len_inf_add_lenMod (A ⊔ B) B

theorem len_sup_add_inf (A B : Submodule R V) : len (A ⊔ B) + len (A ⊓ B) = len A + len B := by
  rw [← len_add_lenMod, ← len_inf_add_lenMod A B]; ring

theorem lenMod_of_le (h : A ≤ B) : lenMod A B = 0 := by rw [lenMod, le_ker_iff_map.1 (by simpa), len_bot]

theorem len_prod (A : Submodule R V) (B : Submodule R V') : len (A.prod B) = len A + len B := by
  rw [← len_ker_add_map (.snd R V V'), ← len_map (inl_injective (M₂ := V')) A]
  congr 2 <;> ext <;> simp <;> aesop (add safe (by exact ⟨0, zero_mem _⟩))

theorem len_pi {ι : Type} [Fintype ι] (V : ι → Type u) [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] :
    len (⊤ : Submodule R (∀ i, V i)) = ∑ i, len (⊤ : Submodule R (V i)) := by
  classical
  suffices ∀ s : Finset ι, len (Submodule.pi (↑s)ᶜ fun i => (⊥ : Submodule R (V i))) = ∑ i ∈ s, len (⊤ : Submodule R (V i)) by
    simpa using this .univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert i s n h =>
    rw [Finset.sum_insert n, ← h, ← len_ker_add_map (proj i), add_comm]; congr 2
    · exact eq_top_iff.2 fun x _ => ⟨Pi.single i x, by simp +contextual, by simp⟩
    · ext x; simp; grind

variable (R V) in
class Short : Prop where
  ne_top : len (⊤ : Submodule R V) ≠ ⊤

def rlen (A : Submodule R V) : ℝ := (len A).toReal

@[simp] theorem realLength_bot : rlen (⊥ : Submodule R V) = 0 := by simp [rlen]
@[simp] theorem realLength_nonneg (A : Submodule R V) : 0 ≤ rlen A := ENNReal.toReal_nonneg

variable {f} in
theorem realLength_map (h : Injective f) (A : Submodule R V) : rlen (A.map f) = rlen A := by rw [rlen, len_map h, rlen]

variable [Short R V]

@[simp] theorem len_ne_top (A : Submodule R V) : len A ≠ ⊤ := ne_top_of_le_ne_top Short.ne_top (len_mono le_top)

theorem Short.of_surjective (h : Surjective f) : Short R V' :=
  ⟨ne_top_of_le_ne_top (len_ne_top (⊤ : Submodule R V)) (by simpa [range_eq_top.2 h] using len_map_le f ⊤)⟩

instance : Short R A := ⟨by simp⟩
instance : Short R (V ⧸ A) := .of_surjective _ A.mkQ_surjective
instance [Short R V'] : Short R (V × V') := ⟨by simp [← prod_top, len_prod]⟩

instance {ι : Type} [Fintype ι] (V : ι → Type u) [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] [∀ i, Short R (V i)] : Short R (∀ i, V i) :=
  ⟨by simp [len_pi]⟩

@[gcongr] theorem realLength_mono (h : A ≤ B) : rlen A ≤ rlen B := ENNReal.toReal_mono (len_ne_top _) (len_mono h)

theorem length_inf_ker_add_map (A : Submodule R V) : rlen (A ⊓ ker f) + rlen (A.map f) = rlen A := by
  rw [rlen, rlen, ← ENNReal.toReal_add (len_ne_top _) (ne_top_of_le_ne_top (len_ne_top A) (len_map_le f A)), len_ker_add_map, rlen]

theorem length_map_le₂ (A : Submodule R V) : rlen (A.map f) ≤ rlen A := by linarith [length_inf_ker_add_map f A, realLength_nonneg (A ⊓ ker f)]

theorem length_ker_add_range : rlen (ker f) + rlen (range f) = rlen (⊤ : Submodule R V) := by simpa using length_inf_ker_add_map f ⊤

theorem length_sup_add_inf₂ (A B : Submodule R V) : rlen (A ⊔ B) + rlen (A ⊓ B) = rlen A + rlen B := by
  simp only [rlen, ← ENNReal.toReal_add (len_ne_top (V := V) _) (len_ne_top (V := V) _), len_sup_add_inf]

theorem length_sup_le₂ (A B : Submodule R V) : rlen (A ⊔ B) ≤ rlen A + rlen B := by linarith [length_sup_add_inf₂ A B, realLength_nonneg (A ⊓ B)]

theorem length_comap_eq₂ (B : Submodule R V') : rlen (B.comap f) = rlen (ker f) + rlen (range f ⊓ B) := by
  rw [← length_inf_ker_add_map f, inf_eq_right.2 (ker_le_comap f), map_comap_eq]

theorem length_map_mkQ (A B : Submodule R V) : rlen (A.map B.mkQ) = rlen (A ⊔ B) - rlen B := by
  have := length_inf_ker_add_map B.mkQ A
  rw [ker_mkQ] at this; linarith [length_sup_add_inf₂ A B]

theorem length_quotient_eq_sub (B : Submodule R V) : rlen (⊤ : Submodule R (V ⧸ B)) = rlen (⊤ : Submodule R V) - rlen B := by simpa using length_map_mkQ ⊤ B

theorem lenMod_eq_zero : lenMod A B = 0 ↔ rlen (A ⊔ B) ≤ rlen B := by
  rw [← sub_nonpos, ← length_map_mkQ, (realLength_nonneg _).ge_iff_eq', rlen, ENNReal.toReal_eq_zero_iff, lenMod]; simp

theorem length_map_sup_sub_le [Short R V'] {B' : Submodule R V'} (h : B.map f ≤ B') (A) : rlen (A.map f ⊔ B') - rlen B' ≤ rlen (A ⊔ B) - rlen B := by
  rw [← length_map_mkQ, ← length_map_mkQ, ← map_comp, ← mapQ_mkQ B B' f (h := map_le_iff_le_comap.1 h), map_comp]; exact length_map_le₂ ..

theorem length_prod_eq_add [Short R V'] (A : Submodule R V) (B : Submodule R V') : rlen (A.prod B) = rlen A + rlen B := by
  simp only [rlen, len_prod, ENNReal.toReal_add (len_ne_top A) (len_ne_top B)]

theorem realLength_pi {ι : Type} [Fintype ι] (V : ι → Type u) [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] [∀ i, Short R (V i)] :
    rlen (⊤ : Submodule R (∀ i, V i)) = ∑ i, rlen (⊤ : Submodule R (V i)) := by simp [rlen, len_pi, ENNReal.toReal_sum]

end SteinbergRankThree.Bundles.Curves
