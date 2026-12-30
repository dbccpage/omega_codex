import Gln.GaussianModel.Ramanujan.Field.Brackets.Defs
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
namespace RamanujanBound.Brackets
open CategoryTheory Limits ZeroObject

variable {Λ K : Type} [CommRing Λ] [Field K] [Algebra Λ K] {𝓛 : Type} [SmallCategory 𝓛] [Preadditive 𝓛] {ν : 𝓛 → ℝ} {S : Set (ShortComplex 𝓛)}
  {A A' B X X' : 𝓛} {w w' c : ℝ}

variable (K ν S) in
def HasCokernelBound (x : A ⟶ X) (w : ℝ) : Prop := ∃ (Z : 𝓛) (h : X ⟶ Z), ν Z = w ∧ ∀ (D : LenCat K) (F : 𝓛 ⥤ D) [F.Additive], (∀ s ∈ S, (s.map F).ShortExact) →
  Epi (F.map h) ∧ ∀ ⦃Q⦄ (q : F.obj X ⟶ Q), F.map x ≫ q = 0 → ∃ q', F.map h ≫ q' = q

variable (K ν S) in
class HasModel : Prop where
  out : ∃ (D : LenCat K) (F : 𝓛 ⥤ D) (_ : F.Additive), (∀ s ∈ S, (s.map F).ShortExact) ∧ ∀ X, ν X = len (F.obj X)

variable (K ν S) in
structure Pair (a b : X ⟶ X) (w : ℝ) : Prop where
  left : a ≫ b = 0
  right : b ≫ a = 0
  fst : HasCokernelBound K ν S a (ν X - w)
  snd : HasCokernelBound K ν S b w

theorem Pair.symm {a b : X ⟶ X} (h : Pair K ν S a b w) : Pair K ν S b a (ν X - w) := ⟨h.2, h.1, by simpa using h.4, h.3⟩

theorem hasCokernelBound_self (x : A ⟶ X) : HasCokernelBound K ν S x (ν X) := ⟨X, 𝟙 X, rfl, fun _ _ _ _ => ⟨inferInstance, by simp⟩⟩

section
variable [HasFiniteBiproducts 𝓛] [M : HasModel K ν S]

local instance instHasBinaryBiproducts_gaussianModel : HasBinaryBiproducts 𝓛 := hasBinaryBiproducts_of_finite_biproducts _

include M in
theorem HasModel.sum (e : B ≅ X ⊞ X') : ν B = ν X + ν X' := by
  obtain ⟨D, F, _, -, l⟩ := M
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  simp [l, len_congr (F.mapIso e ≪≫ F.mapBiprod ..)]

theorem hasCokernelBound_zero_of_epi {x : A ⟶ X} (h : ∀ (D : LenCat K) (F : 𝓛 ⥤ D) [F.Additive], (∀ s ∈ S, (s.map F).ShortExact) → Epi (F.map x)) : HasCokernelBound K ν S x 0 :=
  let ⟨_, F, _, _, l⟩ := M.out
  ⟨0, 0, (l _).trans (len_of_isZero (F.map_isZero (isZero_zero _))), fun D F _ k => ⟨(F.map_isZero (isZero_zero _)).epi _, fun _ q z =>
    have := h D F k; ⟨0, by simp [zero_of_epi_comp _ z]⟩⟩⟩

theorem HasCokernelBound.sum {T : 𝓛} {f : A ⟶ X} {f' : A' ⟶ X'} {x : T ⟶ B} (h : HasCokernelBound K ν S f w) (h' : HasCokernelBound K ν S f' w') (e : B ≅ X ⊞ X') (a : A ⟶ T) (a' : A' ⟶ T)
    (u : f ≫ biprod.inl ≫ e.inv = a ≫ x := by simp) (u' : f' ≫ biprod.inr ≫ e.inv = a' ≫ x := by simp) : HasCokernelBound K ν S x (w + w') := by
  obtain ⟨Z, g, rfl, h⟩ := h; obtain ⟨Z', g', rfl, h'⟩ := h'
  refine ⟨_, e.hom ≫ biprod.map g g', M.sum (.refl _), fun D F _ k => ?_⟩
  have ⟨_, d⟩ := h D F k; have ⟨_, d'⟩ := h' D F k
  have ext {X X' : 𝓛} {Q} {p q : F.obj (X ⊞ X') ⟶ Q} (a : F.map biprod.inl ≫ p = F.map biprod.inl ≫ q) (b : F.map biprod.inr ≫ p = F.map biprod.inr ≫ q) : p = q := by
    rw [← cancel_epi (F.map (𝟙 _)), ← biprod.total]; simp [-biprod.total, a, b]
  refine ⟨⟨fun p q z => ext ((cancel_epi (F.map g)).1 ?_) ((cancel_epi (F.map g')).1 ?_)⟩, fun Q q z => ?_⟩
  · simpa [-Functor.map_comp, ← F.map_comp_assoc] using F.map (biprod.inl ≫ e.inv) ≫= z
  · simpa [-Functor.map_comp, ← F.map_comp_assoc] using F.map (biprod.inr ≫ e.inv) ≫= z
  obtain ⟨p, v⟩ := d (F.map (biprod.inl ≫ e.inv) ≫ q) (by rw [← F.map_comp_assoc, u]; simp [z])
  obtain ⟨p', v'⟩ := d' (F.map (biprod.inr ≫ e.inv) ≫ q) (by rw [← F.map_comp_assoc, u']; simp [z])
  refine ⟨F.map biprod.fst ≫ p + F.map biprod.snd ≫ p', (cancel_epi (F.map e.inv)).1 (ext ?_ ?_)⟩ <;>
    simp [-Functor.map_comp, ← F.map_comp_assoc, v, v']

theorem hasCokernelBound_id (X : 𝓛) : HasCokernelBound K ν S (𝟙 X) 0 := hasCokernelBound_zero_of_epi fun _ _ _ _ => inferInstance

theorem pair_id (X : 𝓛) : Pair K ν S (𝟙 X) 0 (ν X) := ⟨by simp, by simp, by simpa using hasCokernelBound_id X, hasCokernelBound_self _⟩

theorem Pair.extend {a b : X ⟶ X} (h : Pair K ν S a b w) (e : B ≅ X ⊞ X') : ∃ y, Pair K ν S ((e.hom ≫ biprod.fst) ≫ a ≫ biprod.inl ≫ e.inv) y w :=
  ⟨e.hom ≫ biprod.map b (𝟙 _) ≫ e.inv, by simp [reassoc_of% h.1], by simp [reassoc_of% h.2],
    by rw [M.sum e, add_sub_right_comm]; exact h.3.sum (hasCokernelBound_self (0 : X ⟶ X')) e (biprod.inl ≫ e.inv) 0,
    add_zero w ▸ h.4.sum (hasCokernelBound_id X') e (biprod.inl ≫ e.inv) (biprod.inr ≫ e.inv)⟩

abbrev diff (s : ShortComplex 𝓛) : s.X₂ ⊞ s.X₁ ⊞ s.X₃ ⟶ s.X₂ ⊞ s.X₁ ⊞ s.X₃ :=
  (biprod.snd ≫ biprod.fst) ≫ s.f ≫ biprod.inl + biprod.fst ≫ s.g ≫ biprod.inr ≫ biprod.inr

omit [HasFiniteBiproducts 𝓛] in
include M in
theorem HasModel.add {s} (m : s ∈ S) : ν s.X₂ = ν s.X₁ + ν s.X₃ := by
  obtain ⟨D, F, _, k, l⟩ := M; simp only [l]; exact len_add _ (k s m)

theorem pair_diff {s} (m : s ∈ S) : Pair K ν S (diff s) (diff s) (ν s.X₁ + ν s.X₃) := by
  have f : HasCokernelBound K ν S s.f _ := ⟨_, s.g, rfl, fun _ _ _ k => have := (k s m).epi_g; ⟨this, fun _ q z => (k s m).exact.desc' q z⟩⟩
  have g : HasCokernelBound K ν S (s.g ≫ biprod.inr) _ := (hasCokernelBound_self (0 : s.X₁ ⟶ s.X₁)).sum (hasCokernelBound_zero_of_epi (x := s.g) fun _ _ _ k => (k s m).epi_g) (.refl _) 0 (𝟙 _)
  have h : HasCokernelBound K ν S (diff s) _ := f.sum g (.refl _) (biprod.inl ≫ biprod.inr) biprod.inl
  refine ⟨by simp, by simp, ?_, ?_⟩ <;> convert h using 1
  · rw [M.sum (.refl _), M.sum (.refl _), M.add m]; ring
  ring

end

variable [Linear Λ 𝓛] {D : LenCat K} {r : ℕ}

def cons (X : 𝓛) (E : Fin r → 𝓛) : Fin (r + 1) → 𝓛 := Fin.cases X E

def consMap {E E' : Fin r → 𝓛} (f : X ⟶ X') (g : E ⟶ E') : cons X E ⟶ cons X' E' := Fin.cases f g

omit [Preadditive 𝓛] [Linear Λ 𝓛] in
@[simp] theorem consMap_comp {E E' E'' : Fin r → 𝓛} (f : A ⟶ X) (f' : X ⟶ X') (g : E ⟶ E') (g' : E' ⟶ E'') :
    consMap f g ≫ consMap f' g' = consMap (f ≫ f') (g ≫ g') := funext (Fin.cases rfl fun _ => rfl)

abbrev head (E : Fin r → 𝓛) : 𝓛 ⥤ (Fin (r + 1) → 𝓛) := ⟨(cons · E), (consMap · (𝟙 E)), fun _ => funext (Fin.cases rfl fun _ => rfl), by simp⟩

abbrev tail (X : 𝓛) : (Fin r → 𝓛) ⥤ (Fin (r + 1) → 𝓛) := ⟨cons X, consMap (𝟙 X), fun _ => funext (Fin.cases rfl fun _ => rfl), by simp⟩

theorem ne_succ {P : Fin (r + 1) → Prop} {i : Fin r} (z : P 0) (h : ∀ j ≠ i, P j.succ) : ∀ j ≠ i.succ, P j := Fin.cases (fun _ => z) (by simpa)

theorem ne_zero {P : Fin (r + 1) → Prop} (h : ∀ j : Fin r, P j.succ) : ∀ j ≠ 0, P j := Fin.cases (by simp) fun j _ => h j

theorem _root_.RamanujanBound.IsBracket.tail {B : (Fin (r + 1) → 𝓛) ⥤ D} (h : IsBracket Λ K ν S B c) (X : 𝓛) : IsBracket Λ K ν S (tail X ⋙ B) (c * ν X) where
  len_obj E := (h.len_obj _).trans (by rw [Fin.prod_univ_succ, mul_assoc]; rfl)
  map_add _ _ _ i e a b := h.map_add _ _ _ i.succ e (ne_succ rfl a) (ne_succ rfl b)
  map_smul _ _ i _ e a := h.map_smul _ _ i.succ _ e (ne_succ rfl a)
  exact f g i w m a b := h.exact (consMap (𝟙 X) f) (consMap (𝟙 X) g) i.succ w m (ne_succ (IsIso.id X) a) (ne_succ (IsIso.id X) b)

theorem _root_.RamanujanBound.IsBracket.head {B : (Fin (r + 1) → 𝓛) ⥤ D} (h : IsBracket Λ K ν S B c) (E : Fin r → 𝓛) :
    ∃ _ : (head E ⋙ B).Additive, ∀ s ∈ S, (s.map (head E ⋙ B)).ShortExact :=
  ⟨⟨h.map_add _ _ _ 0 rfl (ne_zero fun _ => rfl) (ne_zero fun _ => rfl)⟩, fun s m =>
    (h.exact (consMap s.f (𝟙 E)) (consMap s.g (𝟙 E)) 0 s.zero m (ne_zero fun j => IsIso.id (E j)) (ne_zero fun j => IsIso.id (E j))).2⟩

theorem _root_.RamanujanBound.IsBracket.hasModel {B : (Fin 1 → 𝓛) ⥤ D} (h : IsBracket Λ K ν S B 1) : HasModel K ν S :=
  let ⟨a, k⟩ := h.head Fin.elim0; ⟨D, _, a, k, fun _ => by simp [h.len_obj, cons]⟩

theorem _root_.RamanujanBound.IsBracket.rank_le {B : (Fin r → 𝓛) ⥤ D} (h : IsBracket Λ K ν S B c) {E : Fin r → 𝓛} {x : ∀ i, E i ⟶ E i} {w : Fin r → ℝ}
    (k : ∀ i, HasCokernelBound K ν S (x i) (w i)) {Q} (q : B.obj E ⟶ Q) (z : ∀ i (f : E ⟶ E), f i = x i → (∀ j ≠ i, f j = 𝟙 _) → B.map f ≫ q = 0) :
    rank q ≤ c * ∏ i, w i := by
  induction r generalizing c with
  | zero => simpa [h.len_obj] using rank_le_src q
  | succ r ih =>
    obtain ⟨X, E, rfl⟩ : ∃ X E', E = cons X E' := ⟨E 0, Fin.tail E, funext (Fin.cases rfl fun _ => rfl)⟩
    obtain ⟨Z, g : X ⟶ Z, e, u⟩ := k 0
    have ⟨_, s⟩ := h.head E
    obtain ⟨p : Epi (B.map (consMap g (𝟙 E))), u⟩ := u D _ s
    obtain ⟨q : B.obj (cons Z E) ⟶ Q, rfl : B.map (consMap g (𝟙 E)) ≫ q = _⟩ := u q (z 0 _ rfl (ne_zero fun _ => rfl))
    rw [rank_epi_comp, Fin.prod_univ_succ, ← mul_assoc, ← e]
    refine ih (h.tail Z) (E := E) (fun i => k i.succ) q fun i f a b => zero_of_epi_comp (B.map (consMap g (𝟙 E))) ?_
    simpa [-Functor.map_comp, ← B.map_comp_assoc] using z i.succ (consMap (𝟙 X) f) a (ne_succ rfl b)

end RamanujanBound.Brackets
