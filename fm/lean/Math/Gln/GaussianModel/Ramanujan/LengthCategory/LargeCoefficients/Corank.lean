import Gln.GaussianModel.Ramanujan.LengthCategory.Basic
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Subobject.WellPowered

noncomputable section
namespace RamanujanBound.Enlarge
open CategoryTheory Limits ZeroObject
open scoped ENNReal

class ELength (B : Type*) [Category B] [Abelian B] where
  ℓ : B → ℝ≥0∞
  ℓ_zero {X : B} : IsZero X → ℓ X = 0
  ℓ_add {S : ShortComplex B} : S.ShortExact → ℓ S.X₂ = ℓ S.X₁ + ℓ S.X₃

export ELength (ℓ ℓ_zero ℓ_add)
variable {B : Type*} [Category.{0} B] [Abelian B] [ELength B] {X Y Z : B}

instance : ELength Bᵒᵖ := ⟨fun X => ℓ X.unop, fun h => ℓ_zero h.unop, fun h => (ℓ_add h.unop).trans (add_comm ..)⟩

def cor (f : X ⟶ Y) : ℝ≥0∞ := ℓ (cokernel f)

theorem le_of_epi (f : X ⟶ Y) [Epi f] : ℓ Y ≤ ℓ X := le_add_self.trans (ℓ_add (shortExact_kernel f)).ge
theorem add_cor (f : X ⟶ Y) [Mono f] : ℓ X + cor f = ℓ Y := (ℓ_add (shortExact_cokernel f)).symm
theorem le_cor (f : X ⟶ Y) (e : Y ⟶ Z) [Epi e] (w : f ≫ e = 0) : ℓ Z ≤ cor f := le_of_epi (cokernel.desc f e w)
theorem cor_le (f : X ⟶ Y) : cor f ≤ ℓ Y := le_of_epi (cokernel.π f)
@[simp] theorem cor_id (X : B) : cor (𝟙 X) = 0 := ℓ_zero (isZero_cokernel_of_epi _)

theorem le_add_cor (f : X ⟶ Y) : ℓ Y ≤ ℓ X + cor f :=
  (add_cor (image.ι f)).ge.trans (add_le_add (le_of_epi (factorThruImage f)) (le_of_epi (cokernelImageι f).inv))

theorem cor_comp_le (f : X ⟶ Y) (g : Y ⟶ Z) : cor (f ≫ g) ≤ cor f + cor g := by
  obtain ⟨m, h⟩ := cokernel.desc' f (g ≫ cokernel.π (f ≫ g)) (by rw [← Category.assoc, cokernel.condition])
  exact (le_add_cor m).trans (add_le_add le_rfl (le_cor g (cokernel.π (f ≫ g) ≫ cokernel.π m) (by simp [← reassoc_of% h])))

variable {ι : Type*} (P : ι → B)

def Covers (Z : B) : Prop := ∃ (a : ι) (f : P a ⟶ Z), cor f = 0
def Closed : Prop := ∀ a b Z (m : Z ⟶ P a ⊞ P b), Mono m → Covers P Z

variable {P}

theorem Closed.pullback (h : Closed P) {a b : ι} (f : P a ⟶ Z) (g : P b ⟶ Z) (e : Z ⟶ Y) [Epi e] (fe : f ≫ e = 0) (ge : g ≫ e = 0) :
    ∃ (c : ι) (u : P c ⟶ P a) (v : P c ⟶ P b), u ≫ f = v ≫ g ∧ cor v + ℓ Y ≤ cor f := by
  have sq := (IsPullback.of_hasPullback f g).flip
  obtain ⟨c, w, hw⟩ := h b a (Limits.pullback f g) _ sq.mono_shortComplex'_f
  refine ⟨c, w ≫ pullback.fst f g, w ≫ pullback.snd f g, by simp [pullback.condition], ?_⟩
  have := Abelian.mono_cokernel_map_of_isPullback sq
  refine le_trans (add_le_add ((cor_comp_le ..).trans (by rw [hw, zero_add]; rfl)) (le_cor _ (cokernel.desc f e fe) ?_))
    (add_cor (cokernel.map _ _ _ _ sq.w)).le
  ext; simp [ge]

theorem Closed.pullback' (h : Closed P) {a b : ι} (f : P a ⟶ Z) (g : P b ⟶ Z) :
    ∃ (c : ι) (u : P c ⟶ P a) (v : P c ⟶ P b), u ≫ f = v ≫ g ∧ cor v ≤ cor f := by
  obtain ⟨c, u, v, w, l⟩ := h.pullback f g (0 : Z ⟶ 0) comp_zero comp_zero
  exact ⟨c, u, v, w, le_self_add.trans l⟩

theorem Closed.finset (h : Closed P) {a : ℕ → ι} {b : ι} (f : ∀ n, P (a n) ⟶ P b) (s : Finset ℕ) :
    ∃ (c : ι) (g : P c ⟶ P b), cor g ≤ ∑ n ∈ s, cor (f n) ∧ ∀ n, ∃ u, n ∈ s → u ≫ f n = g := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨b, 𝟙 _, by simp⟩
  | cons n s _ ih =>
    obtain ⟨c, g, l, k⟩ := ih
    obtain ⟨d, u, v, w, l'⟩ := h.pullback' (f n) g
    refine ⟨d, v ≫ g, (cor_comp_le ..).trans (by rw [Finset.sum_cons]; gcongr), fun m => ?_⟩
    rcases eq_or_ne m n with rfl | e
    · exact ⟨u, fun _ => w⟩
    · obtain ⟨u, k⟩ := k m
      exact ⟨v ≫ u, fun h => by rw [Category.assoc, k (by simpa [e] using h)]⟩

theorem exists_closed [WellPowered.{0} B] (h : ∀ Z, Covers P Z) {κ : Type} (X : κ → B) :
    ∃ (ι' : Type) (j : ι' → ι), Closed (fun a => P (j a)) ∧ ∀ k, Covers (fun a => P (j a)) (X k) := by
  choose c f hf using h
  let step (s : Set ι) : Set ι := s ∪ ⋃ (a : s) (b : s), Set.range fun A : Subobject (P a.1 ⊞ P b.1) => c (A : B)
  let s (n : ℕ) : Set ι := Nat.rec (motive := fun _ => Set ι) (Set.range fun k => c (X k)) (fun _ => step) n
  have m : Monotone s := monotone_nat_of_le_succ fun _ => Set.subset_union_left
  have sm (n : ℕ) : Small.{0} (s n).Elem := by
    induction n with
    | zero => exact small_range _
    | succ n _ => exact small_union (s n) _
  let e := equivShrink.{0} (⋃ n, s n)
  have key {Z : B} {n : ℕ} {a : ι} (h : a ∈ s n) (g : P a ⟶ Z) (z : cor g = 0) : Covers (fun a => P (e.symm a)) Z := by
    obtain ⟨b, rfl⟩ : ∃ b, (e.symm b).1 = a := ⟨e ⟨a, Set.mem_iUnion_of_mem n h⟩, by simp⟩
    exact ⟨b, g, z⟩
  refine ⟨_, fun a => e.symm a, fun a b Z i _ => ?_, fun k => key (n := 0) ⟨k, rfl⟩ _ (hf _)⟩
  obtain ⟨p, hp⟩ := Set.mem_iUnion.1 (e.symm a).2
  obtain ⟨q, hq⟩ := Set.mem_iUnion.1 (e.symm b).2
  refine key (n := max p q + 1) (.inr (Set.mem_iUnion₂.2 ⟨⟨_, m (le_max_left p q) hp⟩, ⟨_, m (le_max_right p q) hq⟩, .mk i, rfl⟩))
    (f _ ≫ (Subobject.underlyingIso i).hom) (nonpos_iff_eq_zero.1 ((cor_comp_le ..).trans ?_))
  rw [hf, zero_add]; exact (ℓ_zero (isZero_cokernel_of_epi _)).le

end RamanujanBound.Enlarge
