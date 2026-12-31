import Gln.GaussianModel.Ramanujan.LengthCategory.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp
import Mathlib.CategoryTheory.Abelian.Refinements

noncomputable section
namespace FormsAsCovers.Shear.Good
open CategoryTheory Limits RamanujanBound ZeroObject

variable {C C' : Type*} [Category C] [Abelian C] [Category C'] [Abelian C'] {δ : C → ℝ} {A B X Y Z : C} {b c s m : ℝ}

def Floor (δ : C → ℝ) (b : ℝ) (X : C) : Prop := ∀ ⦃A⦄ (i : A ⟶ X), Mono i → -b ≤ δ A

def Ceil (δ : C → ℝ) (c : ℝ) (X : C) : Prop := ∀ ⦃B⦄ (p : X ⟶ B), Epi p → δ B ≤ c

def Short (X Y Z : C) : Prop := ∃ (f : X ⟶ Y) (g : Y ⟶ Z) (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact

def sumTo (V : ℕ → C) : ℕ → C
  | 0 => 0
  | l + 1 => sumTo V l ⊞ V l

theorem exact_of_lift {S : ShortComplex C} (h : ∀ {T} (t : T ⟶ S.X₂), t ≫ S.g = 0 → ∃ l, l ≫ S.f = t) : S.Exact :=
  S.exact_iff_exact_up_to_refinements.2 fun T t z => have ⟨l, e⟩ := h t z; ⟨T, 𝟙 _, inferInstance, l, by simp [e]⟩

theorem Short.map (Φ : C ⥤ C') [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ] :
    Short X Y Z → Short (Φ.obj X) (Φ.obj Y) (Φ.obj Z) := fun ⟨_, _, _, h⟩ => ⟨_, _, _, h.map_of_exact Φ⟩

theorem Short.add (add : IsAdditive δ) : Short X Y Z → δ Y = δ X + δ Z := fun ⟨_, _, _, h⟩ => add _ h
theorem Short.of_mono (f : X ⟶ Y) [Mono f] : Short X Y (cokernel f) := ⟨_, _, _, shortExact_cokernel f⟩
theorem Short.biprod (X Z : C) : Short X (X ⊞ Z) Z := ⟨_, _, _, (ShortComplex.Splitting.ofHasBinaryBiproduct X Z).shortExact⟩

theorem Short.cokernel_comp (f : X ⟶ Y) (g : Y ⟶ Z) [Mono g] : Short (cokernel f) (cokernel (f ≫ g)) (cokernel g) :=
  have h := kernelCokernelCompSequence_exact f g
  ⟨_, _, _, .mk' (h.exact 3) ((h.exact 2).mono_g ((isZero_kernel_of_mono g).eq_of_src ..))
    (epi_of_epi_fac ((cokernel.π_desc (f ≫ g) (𝟙 Z ≫ cokernel.π g) (by simp)).trans (Category.id_comp _)))⟩

theorem Short.kernel_comp (f : X ⟶ Y) (g : Y ⟶ Z) [Epi f] : Short (kernel f) (kernel (f ≫ g)) (kernel g) :=
  have h := kernelCokernelCompSequence_exact f g
  ⟨_, _, _, .mk' (h.exact 0) (mono_of_mono_fac ((kernel.lift_ι (f ≫ g) (kernel.ι f ≫ 𝟙 X) (by simp)).trans (Category.comp_id _)))
    ((h.exact 1).epi_f ((isZero_cokernel_of_epi f).eq_of_tgt ..))⟩

attribute [local simp] pullback.lift_fst pullback.lift_snd in
theorem shortExact_pullback (f : X ⟶ Y) (g : A ⟶ Y) : (ShortComplex.mk (pullback.lift (f := f) (g := g) (kernel.ι f) 0)
    (kernel.lift (g ≫ cokernel.π f) (pullback.snd f g) (by simp [← pullback.condition_assoc])) (by ext; simp)).ShortExact := by
  refine .mk' (exact_of_lift fun t e => ?_) (mono_of_mono_fac (pullback.lift_fst ..)) ((epi_iff_surjective_up_to_refinements _).2 fun T t => ?_)
  · replace e : t ≫ pullback.snd f g = 0 := by simpa using e =≫ kernel.ι _
    exact ⟨kernel.lift f (t ≫ pullback.fst f g) (by rw [Category.assoc, pullback.condition, ← Category.assoc, e, zero_comp]), by apply pullback.hom_ext <;> simp [e]⟩
  obtain ⟨U, p, _, x, e⟩ := (ShortComplex.exact_cokernel f).exact_up_to_refinements (t ≫ kernel.ι _ ≫ g) (by simp)
  exact ⟨U, p, ‹_›, pullback.lift x (p ≫ t ≫ kernel.ι _) (by simpa using e.symm), by dsimp; ext; simp⟩

theorem Floor.mono (h : Floor δ b X) (l : b ≤ c := by linarith) : Floor δ c X := fun _ i m => by linarith [h i m]
theorem Ceil.mono (h : Ceil δ b X) (l : b ≤ c := by linarith) : Ceil δ c X := fun _ p e => (h p e).trans l
theorem Floor.sub (h : Floor δ b Y) (f : X ⟶ Y) [Mono f] : Floor δ b X := fun _ i _ => h (i ≫ f) inferInstance
theorem Ceil.quot (h : Ceil δ b X) (f : X ⟶ Y) [Epi f] : Ceil δ b Y := fun _ p _ => h (f ≫ p) inferInstance

theorem Floor.ceil (h : Floor δ b X) (add : IsAdditive δ) : Ceil δ (b + δ X) X :=
  fun _ p _ => by linarith [h (kernel.ι p) inferInstance, add.of_epi p]

theorem Ceil.floor (h : Ceil δ c X) (add : IsAdditive δ) : Floor δ (c - δ X) X :=
  fun _ i _ => by linarith [h (cokernel.π i) inferInstance, add.of_mono i]

theorem Floor.zero (add : IsAdditive δ) (h : IsZero X) : Floor δ 0 X := fun _ i _ => by rw [add.of_isZero (h.of_mono i), neg_zero]

theorem Floor.ext (add : IsAdditive δ) (t : Short X Y Z) (h : Floor δ b X) (k : Floor δ c Z) : Floor δ (b + c) Y := fun A i _ => by
  obtain ⟨f, g, w, t⟩ := t
  have := t.mono_f
  obtain ⟨l, e⟩ := t.exact.lift' (kernel.ι (i ≫ g) ≫ i) (by simp)
  linarith [h l (mono_of_mono_fac e), k (image.ι (i ≫ g)) inferInstance, add.kernel (i ≫ g)]

theorem Ceil.ext (add : IsAdditive δ) (t : Short X Y Z) (h : Ceil δ b X) (k : Ceil δ c Z) : Ceil δ (b + c) Y :=
  (((h.floor add).ext add t (k.floor add)).ceil add).mono (by linarith [t.add add])

theorem Floor.of_biprod (add : IsAdditive δ) (h : Floor δ c (X ⊞ Y)) : ∃ b, Floor δ b X ∧ Floor δ (c - b) Y := by
  have k {A B} (i : A ⟶ X) (j : B ⟶ Y) (_ : Mono i) (_ : Mono j) : -δ A ≤ c + δ B := by
    linarith [h (biprod.map i j) inferInstance, add.biprod A B]
  let S := {x | ∃ (A : C) (i : A ⟶ X), Mono i ∧ -δ A = x}
  refine ⟨sSup S, fun A i m => neg_le.1 (le_csSup ⟨_, fun _ ⟨_, i, m, e⟩ => e ▸ k i (𝟙 Y) m inferInstance⟩ ⟨A, i, m, rfl⟩), fun B j n => ?_⟩
  have : sSup S ≤ c + δ B := csSup_le ⟨_, X, 𝟙 X, inferInstance, rfl⟩ fun _ ⟨_, i, m, e⟩ => e ▸ k i j m n
  linarith

theorem Floor.sumTo (add : IsAdditive δ) {V : ℕ → C} : ∀ {n}, (∀ l < n, Floor δ b (V l)) → Floor δ (n * b) (sumTo V n)
  | 0, _ => (Floor.zero add (isZero_zero _)).mono (by simp)
  | n + 1, h => ((Floor.sumTo add fun l _ => h l (by omega)).ext add (.biprod ..) (h n (by omega))).mono (by push_cast; linarith)

theorem Floor.exists_best (add : IsAdditive δ) (h : Floor δ b X) (p : 0 < s) : ∃ (A : C) (i : A ⟶ X), Mono i ∧ Ceil δ s A ∧ Floor δ s (cokernel i) := by
  let S := {x | ∃ (A : C) (i : A ⟶ X), Mono i ∧ -δ A = x}
  obtain ⟨_, ⟨A, i, m, rfl⟩, l⟩ := exists_lt_of_lt_csSup (s := S) ⟨_, X, 𝟙 X, inferInstance, rfl⟩ (sub_lt_self (sSup S) p)
  have k : Floor δ (sSup S) X := fun A i m => neg_le.1 (le_csSup ⟨b, fun _ ⟨_, i, m, e⟩ => e ▸ neg_le.1 (h i m)⟩ ⟨A, i, m, rfl⟩)
  exact ⟨A, i, m, ((k.sub i).ceil add).mono,
    (((k.ceil add).quot (cokernel.π i)).floor add).mono (by linarith [add.of_mono i])⟩

variable [SemiLength C]

def tilt (δ : C → ℝ) (s : ℝ) (X : C) : ℝ := δ X - s * len X

theorem _root_.RamanujanBound.IsAdditive.tilt (add : IsAdditive δ) (s : ℝ) : IsAdditive (tilt δ s) := fun S h => by
  simp only [Good.tilt, add S h, len_add S h]; ring

abbrev High (δ : C → ℝ) (s b : ℝ) (X : C) : Prop := Floor (tilt δ s) b X

abbrev Low (δ : C → ℝ) (s c : ℝ) (X : C) : Prop := Ceil (tilt δ s) c X

theorem High.le (h : High δ s b X) (i : A ⟶ X) [Mono i] : -b ≤ δ A - s * len A := h i ‹_›
theorem Low.le (h : Low δ s c X) (p : X ⟶ B) [Epi p] : δ B - s * len B ≤ c := h p ‹_›

theorem High.move (h : High δ s b X) (t : ℝ) (l : len X ≤ m) (p : s ≤ t := by linarith) : High δ t (b + (t - s) * m) X := fun A i k => by
  rw [tilt]; linear_combination h.le i + mul_le_mul_of_nonneg_left ((len_le_of_mono i).trans l) (sub_nonneg.2 p)

theorem Low.move (h : Low δ s b X) (t : ℝ) (l : len X ≤ m) (p : t ≤ s := by linarith) : Low δ t (b + (s - t) * m) X := fun A i k => by
  rw [tilt]; linear_combination h.le i + mul_le_mul_of_nonneg_left ((len_le_of_epi i).trans l) (sub_nonneg.2 p)

@[simp] theorem tilt_zero : tilt δ 0 = δ := funext fun _ => by simp [tilt]
@[simp] theorem tilt_tilt (s t : ℝ) : tilt (tilt δ s) t = tilt δ (s + t) := funext fun _ => by simp only [tilt]; ring

theorem High.toFloor (h : High δ (-s) b X) (l : len X ≤ m) (p : 0 ≤ s := by linarith) : Floor δ (b + s * m) X := by simpa [High] using h.move 0 l
theorem Low.toCeil (h : Low δ s b X) (l : len X ≤ m) (p : 0 ≤ s := by linarith) : Ceil δ (b + s * m) X := by simpa [Low] using h.move 0 l

theorem Low.rank_le {t : ℝ} (h : Low δ s c X) (k : High δ t b Y) (f : X ⟶ Y) (m : ℝ) (p : s < t := by linarith)
    (l : c + b ≤ (t - s) * m := by linarith) : RamanujanBound.rank f ≤ m :=
  le_of_mul_le_mul_left (by rw [← len_image]; linarith [h.le (factorThruImage f), k.le (image.ι f)]) (sub_pos.2 p)

theorem Low.pullback {Λ b' : ℝ} (h : Low δ s c A) (add : IsAdditive δ) (f : X ⟶ Y) (g : A ⟶ Y) (x : High δ (-Λ) b X) (y : Low δ Λ b' Y)
    (l : len X + len Y - 2 * RamanujanBound.rank f ≤ m) (p : -Λ ≤ s := by linarith) (q : s ≤ Λ := by linarith) :
    Low δ s (c + b + b' + 2 * Λ * m + δ X - δ Y) (pullback f g) := by
  have t := add.tilt s
  refine (((High.move (x.sub (kernel.ι f)) s le_rfl).ceil t).ext t ⟨_, _, _, shortExact_pullback f g⟩ (((h.floor t).sub (kernel.ι _)).ceil t)).mono ?_
  have k := (Low.move (y.quot (cokernel.π f)) s le_rfl).floor t (image.ι (g ≫ cokernel.π f)) inferInstance
  rw [t.kernel (g ≫ _)]
  simp only [tilt, add.kernel f, add.cokernel f, len_kernel, len_cokernel] at k ⊢
  nlinarith [rank_le_src f, rank_le_tgt f]

theorem rank_le_pullback (f : X ⟶ Y) (g : A ⟶ Y) (u : A ⟶ Z) : RamanujanBound.rank u ≤ RamanujanBound.rank (pullback.snd f g ≫ u) + (len Y - RamanujanBound.rank f) := by
  have := (shortExact_pullback f g).epi_g
  have k := rank_sylvester (pullback.snd f g) u
  have e : RamanujanBound.rank (pullback.snd f g) = len (kernel (g ≫ cokernel.π f)) := @rank_eq_len _ _ _ _ _ _ _ _ _ _ this _ (kernel.lift_ι ..)
  rw [e, len_kernel] at k
  linarith [rank_le_tgt (g ≫ cokernel.π f), len_cokernel f]

theorem rank_ghost {f : X ⟶ Y} {g : Y ⟶ Z} (h : ∀ {T} (t : T ⟶ Y), t ≫ g = 0 → ∃ l, l ≫ f = t) (u : A ⟶ Y) (v : Y ⟶ B) :
    RamanujanBound.rank (u ≫ v) ≤ RamanujanBound.rank (u ≫ g) + RamanujanBound.rank (f ≫ v) := by
  obtain ⟨l, e⟩ := h (kernel.ι (u ≫ g) ≫ u) (by simp)
  have := rank_sylvester (kernel.ι (u ≫ g)) (u ≫ v)
  rw [rank_of_mono, len_kernel, ← reassoc_of% e] at this
  linarith [rank_comp_le_right l (f ≫ v)]

def copies (T : C) : ℕ → C
  | 0 => T
  | l + 1 => copies T l ⊞ copies T l

def orbit (ξ : End X) (p : X ⟶ Y) : ∀ l, X ⟶ copies Y l
  | 0 => p
  | l + 1 => biprod.lift (orbit ξ p l) (ξ ≫ orbit ξ p l)

theorem rank_orbit {ξ : End X} {p : X ⟶ Y} (ι : A ⟶ X) [Mono ι] (z : ι ≫ p = 0) (h : RamanujanBound.rank (ι ≫ ξ ≫ cokernel.π ι) ≤ b) :
    ∀ l, RamanujanBound.rank (ι ≫ orbit ξ p l) ≤ (2 ^ l - 1) * b
  | 0 => by show RamanujanBound.rank (ι ≫ p) ≤ _; simp [z]
  | l + 1 => by
    have e : ι ≫ biprod.lift (orbit ξ p l) (ξ ≫ orbit ξ p l) = (ι ≫ orbit ξ p l) ≫ biprod.inl + ((ι ≫ ξ) ≫ orbit ξ p l) ≫ biprod.inr := by ext <;> simp
    refine (congrArg RamanujanBound.rank e).trans_le ((rank_add_le ..).trans ((add_le_add (rank_comp_le_left ..) (rank_comp_le_left ..)).trans ?_))
    rw [← Category.assoc] at h
    rw [pow_succ]
    linarith [rank_orbit ι z (by simpa using h) l, rank_ghost (fun t z => ⟨_, Abelian.monoLift_comp ι t z⟩) (ι ≫ ξ) (orbit ξ p l)]

omit [SemiLength C]

theorem comp_orbit_succ {ξ : End X} {p : X ⟶ Y} {t : A ⟶ X} {l} : t ≫ orbit ξ p (l + 1) = 0 ↔ t ≫ orbit ξ p l = 0 ∧ t ≫ ξ ≫ orbit ξ p l = 0 :=
  show t ≫ biprod.lift (orbit ξ p l) (ξ ≫ orbit ξ p l) = 0 ↔ _ by simp [biprod.ext_to_iff]

theorem comp_orbit {ξ : End X} {p : X ⟶ Y} : ∀ {l} {t : A ⟶ X}, t ≫ orbit ξ p l = 0 → ∀ i ≤ l, t ≫ (ξ ^ i : End X) ≫ p = 0
  | 0, t, h, 0, _ => (t ≫= Category.id_comp p).trans h
  | _ + 1, _, h, 0, _ => comp_orbit (comp_orbit_succ.1 h).1 0 (by simp)
  | l + 1, t, h, i + 1, k => by
    simpa [pow_succ] using comp_orbit (l := l) (t := t ≫ ξ) ((Category.assoc ..).trans (comp_orbit_succ.1 h).2) i (by omega)

theorem Floor.copies (add : IsAdditive δ) (h : Floor δ b X) : ∀ l, Floor δ (2 ^ l * b) (copies X l)
  | 0 => h.mono
  | l + 1 => ((h.copies add l).ext add (.biprod ..) (h.copies add l)).mono (le_of_eq (by ring))

end FormsAsCovers.Shear.Good
