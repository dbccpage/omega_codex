import Gln.GaussianModel.Ramanujan.Descent.Cone
import Gln.GaussianModel.Ramanujan.Stability.Mass

noncomputable section

namespace RamanujanBound.Descent

open CategoryTheory Limits Real Set Slicing

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D] {σ : Stability D} {A B C E T X Y : D} {θ c : ℝ}

structure Line (σ : Stability D) (c : ℝ) where
  up : D ⥤ D
  [commShift : up.CommShift ℤ]
  [triangulated : up.IsTriangulated]
  [equivalence : up.IsEquivalence]
  x (E : D) : E ⟶ up.obj E
  comm {A B : D} (f : A ⟶ B) : f ≫ x B = x A ≫ up.map f
  turns : σ.Turns σ.toSlicing up.obj (π / 6)
  mass_le (E : D) : σ.mass (up.obj E) ≤ c * σ.mass E
  koszul (E : D) : Nonempty (cone (x (up.obj E)) ≅ cone (x E))
  avoids {A B C : D} : IsExt A B C → IsIso (x A) → IsIso (x B) → IsIso (x C)

attribute [instance] Line.commShift Line.triangulated Line.equivalence

structure Hereditary (σ : Stability D) (S : D → Prop) : Prop where
  lo (θ : ℝ) {E : D} : S E → S (σ.lo θ E)
  hi (θ : ℝ) {E : D} : S E → S (σ.hi θ E)
  push {θ : ℝ} {E X Y : D} (f : E ⟶ X ⊞ Y) : σ.below (θ + π) E → S E → S X → S Y → S (σ.hi θ (cone f))

theorem Hereditary.forall {ι : Sort*} {S : ι → D → Prop} (h : ∀ i, Hereditary σ (S i)) : Hereditary σ fun E => ∀ i, S i E :=
  ⟨fun θ _ s i => (h i).lo θ (s i), fun θ _ s i => (h i).hi θ (s i), fun f b s x y i => (h i).push f b (s i) (x i) (y i)⟩

theorem push_ext {f : A ⟶ B} (b : σ.below (θ + π) A) (a : σ.above θ X) {u v : σ.hi θ (cone f) ⟶ X}
    (e : toCone f ≫ σ.hiπ θ _ ≫ u = toCone f ≫ σ.hiπ θ _ ≫ v) : u = v :=
  a.hom_ext ((tri_cone f).cancel_right ((b.shift (θ := θ) 1).perp a) e)

namespace Line

variable (L : Line σ c)

abbrev fib (E : D) : D := cone (L.x E)

def fibIso (e : L.up.obj A ≅ B) : L.fib B ≅ L.fib A := coneCongr e (L.up.mapIso e) (L.comm _).symm ≪≫ (L.koszul A).some

theorem isIso_iff : IsIso (L.x E) ↔ IsZero (L.fib E) := (tri_cone _).isIso_left

theorem below_of_up (h : σ.below θ (L.up.obj E)) : σ.below (θ + π / 6) E :=
  σ.below_iff.2 fun _ a => (Perp.map_iff L.up).1 (h.perp (L.turns.above a))

theorem below_fib (h : σ.below θ E) : σ.below θ (L.fib E) :=
  have e := L.up.objObjPreimageIso E
  ((ext_cone _).below₃ (L.below_of_up (h.of_iso e.symm)) (h.of_iso e.symm)).of_iso (L.fibIso e).symm

theorem above_fib (h : σ.above θ E) : σ.above (θ - π) (L.fib E) := (ext_cone _).above₃ h (L.turns.above h).mono

theorem below_fib_of_map (f : A ⟶ B) (h : σ.below θ (L.fib A)) (k : σ.below θ (cone f)) : σ.below θ (L.fib B) := by
  have a := L.up.objObjPreimageIso A
  have b := L.up.objObjPreimageIso B
  obtain ⟨g, e⟩ := L.up.map_surjective (a.hom ≫ f ≫ b.inv)
  have k' : σ.below θ (cone (L.up.map g)) := k.of_iso (coneCongr a b (by simp [e]))
  exact ((ext_comp (L.comm g)).below₃ (L.below_of_up (k'.of_iso (coneMap ..)))
    ((ext_comp rfl).below₂ (h.of_iso (L.fibIso a)) k')).of_iso (L.fibIso b).symm

theorem avoids_lo (θ : ℝ) (h : IsIso (L.x E)) : IsIso (L.x (σ.lo θ E)) :=
  have a := (σ.above_hi θ E).of_iso (σ.isTri θ E).coneIso.symm
  L.isIso_iff.2 ((L.below_fib (σ.below_lo θ E)).isZero ((ext_comp rfl).above₁
    ((ext_comp (L.comm (σ.loι θ E))).above₂ a (.zero (L.isIso_iff.1 h))) ((L.turns.above a).of_iso (coneMap ..).symm)))

theorem avoids_hi (θ : ℝ) (h : IsIso (L.x E)) : IsIso (L.x (σ.hi θ E)) := L.avoids (σ.isExt θ E) (L.avoids_lo θ h) h

theorem avoids_biprod (h : IsIso (L.x A)) (k : IsIso (L.x B)) : IsIso (L.x (A ⊞ B)) := by
  refine ⟨L.up.map biprod.fst ≫ inv (L.x A) ≫ biprod.inl + L.up.map biprod.snd ≫ inv (L.x B) ≫ biprod.inr, ?_, ?_⟩
  · simp [← reassoc_of% L.comm]
  · simp [L.comm biprod.inl, L.comm biprod.inr, ← Functor.map_comp, ← Functor.map_add]

def Kills : ℕ → ∀ {E : D}, (T ⟶ E) → Prop
  | 0, _, e => e = 0
  | n + 1, E, e => Kills n (e ≫ L.x E)

variable {L} in
theorem Kills.comp {n : ℕ} {e : T ⟶ A} (h : L.Kills n e) (f : A ⟶ B) : L.Kills n (e ≫ f) := by
  induction n generalizing A B with
  | zero => rw [Kills] at h ⊢; rw [h, zero_comp]
  | succ n ih => rw [Kills, Category.assoc, L.comm, ← Category.assoc]; exact ih h _

structure Apart (R : ℕ) (X Y : D) : Prop where
  left : IsIso (L.x X)
  right : IsIso (L.x Y)
  kills {T A : D} (a : T ⟶ X) (u : X ⟶ A) (b : T ⟶ Y) (v : Y ⟶ A) : a ≫ u = b ≫ v → L.Kills R (a ≫ u)

end Line

structure Avoiding (σ : Stability D) (S : D → Prop) : Prop where
  lo (θ : ℝ) {E : D} : S E → S (σ.lo θ E)
  cone {A B C : D} : IsExt A B C → S A → S B → S C
  biprod {A B : D} : S A → S B → S (A ⊞ B)

theorem Line.avoiding (L : Line σ c) : Avoiding σ fun E => IsIso (L.x E) := ⟨fun θ _ => L.avoids_lo θ, L.avoids, L.avoids_biprod⟩

theorem Avoiding.forall {ι : Sort*} {S : ι → D → Prop} (h : ∀ i, Avoiding σ (S i)) : Avoiding σ fun E => ∀ i, S i E :=
  ⟨fun θ _ s i => (h i).lo θ (s i), fun t a b i => (h i).cone t (a i) (b i), fun a b i => (h i).biprod (a i) (b i)⟩

theorem Avoiding.hereditary {S : D → Prop} (H : Avoiding σ S) (t : ∀ {E}, S E → (E ⟶ E))
    (n : ∀ {A B} (a : S A) (b : S B) (f : A ⟶ B), f ≫ t b = t a ≫ f) : Hereditary σ fun E => ∃ s : S E, t s = 0 where
  lo θ E := fun ⟨s, z⟩ => ⟨H.lo θ s, (σ.below_lo θ E).hom_ext (by rw [← n _ s]; simp [z])⟩
  hi θ E := fun ⟨s, z⟩ => ⟨H.cone (σ.isExt θ E) (H.lo θ s) s, (σ.above_hi θ E).hom_ext (by rw [n s]; simp [z])⟩
  push {θ E X Y} f b := fun ⟨e, _⟩ ⟨x, zx⟩ ⟨y, zy⟩ => by
    have s := H.cone (ext_cone f) e (H.biprod x y)
    have s' := H.cone (σ.isExt θ _) (H.lo θ s) s
    refine ⟨s', push_ext b (σ.above_hi ..) (biprod.hom_ext' _ _ ?_ ?_)⟩
    · simpa [zx] using n x s' (biprod.inl ≫ toCone f ≫ σ.hiπ θ _)
    · simpa [zy] using n y s' (biprod.inr ≫ toCone f ≫ σ.hiπ θ _)

end RamanujanBound.Descent
