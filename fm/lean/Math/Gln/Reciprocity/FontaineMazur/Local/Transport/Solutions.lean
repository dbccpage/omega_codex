import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.Group

noncomputable section

open Function FontaineMazurTheory.Fine FontaineMazurTheory.Traces

namespace FontaineMazurTheory.Local.Transport

section

open AddMonoidHom

variable (C A R₀ R : Type) [AddCommGroup C] [AddCommGroup A] [AddCommGroup R₀] [AddCommGroup R]

def glue : (C × A) × A × R →+ A := (snd _ _).comp (fst _ _) - (fst _ _).comp (snd _ _)

def equations : ((C × A) × A × R₀) × ((C × A) × A × R) × ((C × A) × A × R) →+ (A × A × A) × (C × C) × R :=
  let c₀ : (C × A) × A × R₀ →+ C := (fst _ _).comp (fst _ _)
  let c : (C × A) × A × R →+ C := (fst _ _).comp (fst _ _)
  let w : (C × A) × A × R →+ R := (snd _ _).comp (snd _ _)
  ((glue C A R₀).prodMap ((glue C A R).prodMap (glue C A R))).prod
    (((c₀.prod c₀).comp (fst _ _) - (c.prodMap c).comp (snd _ _)).prod ((w.comp (fst _ _) - w.comp (snd _ _)).comp (snd _ _)))

end

variable {S : Scale ℕ} {P : ℕ → Points} {β : ∀ k, (P k).Pairing} (E : Elements S β) {C A R₀ R : ℕ → Type}
  [∀ k, AddCommGroup (C k)] [∀ k, AddCommGroup (A k)] [∀ k, AddCommGroup (R₀ k)] [∀ k, AddCommGroup (R k)]
  (Y Y₁ Y₂ : AddSubgroup (E.El fun k => C k × A k)) (B : AddSubgroup (E.El fun k => A k × R₀ k))
  (Z₁ Z₂ : AddSubgroup (E.El fun k => A k × R k))

abbrev inBox := E.prod Y B ⊓ (E.map fun k => glue (C k) (A k) (R₀ k)).ker

abbrev solutions :=
  E.prod (E.prod Y B) (E.prod (E.prod Y₁ Z₁) (E.prod Y₂ Z₂)) ⊓ (E.map fun k => equations (C k) (A k) (R₀ k) (R k)).ker

abbrev glued (c : E.El C) (m : E.El A) (w : E.El R) := E.pair (E.pair c m) (E.pair m w)

variable {E Y Y₁ Y₂ B Z₁ Z₂}

theorem mem_inBox {x} : x ∈ inBox E Y B ↔
    ∃ (c : E.El C) (m : E.El A) (w : E.El R₀), x = glued E c m w ∧ E.pair c m ∈ Y ∧ E.pair m w ∈ B := by
  refine ⟨?_, fun ⟨c, m, w, e, a, b⟩ => by simp [e, a, b, glue]⟩
  revert x
  simp only [E.forall_pair]
  rintro c m m' w ⟨mem, eq⟩
  obtain rfl : m = m' := by simpa [glue, sub_eq_zero] using eq
  exact ⟨_, _, _, rfl, by simpa using mem⟩

theorem mem_solutions {x} : x ∈ solutions E Y Y₁ Y₂ B Z₁ Z₂ ↔
    ∃ (c : E.El C) (m m₁ m₂ : E.El A) (w₀ : E.El R₀) (w : E.El R),
      x = E.pair (glued E c m w₀) (E.pair (glued E c m₁ w) (glued E c m₂ w)) ∧ (E.pair c m ∈ Y ∧ E.pair m w₀ ∈ B) ∧
      (E.pair c m₁ ∈ Y₁ ∧ E.pair m₁ w ∈ Z₁) ∧ E.pair c m₂ ∈ Y₂ ∧ E.pair m₂ w ∈ Z₂ := by
  refine ⟨?_, fun ⟨c, m, m₁, m₂, w₀, w, e, h⟩ => by simp [e, h, glue, equations]⟩
  revert x
  simp only [E.forall_pair]
  rintro c m m' w₀ c₁ m₁ m₁' w₁ c₂ m₂ m₂' w₂ ⟨mem, eq⟩
  obtain ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ : (m = m' ∧ m₁ = m₁' ∧ m₂ = m₂') ∧ (c = c₁ ∧ c = c₂) ∧ w₁ = w₂ := by
    simpa [glue, equations, sub_eq_zero] using eq
  exact ⟨_, _, _, _, _, _, rfl, by simpa using mem⟩

variable {Y' Y₁' Y₂' : AddSubgroup (E.El fun k => C k × A k)} {B' : AddSubgroup (E.El fun k => A k × R₀ k)}
  {Z Z₁' Z₂' : AddSubgroup (E.El fun k => A k × R k)}

variable (E Y Y' B B') in
def Twisted : Prop := ∃ f : ∀ k, A k →+ A k, Bijective (E.map f) ∧
  (∀ (c : E.El C) m, E.pair c m ∈ Y' ↔ E.pair c (E.map f m) ∈ Y) ∧ ∀ m (w : E.El R₀), E.pair m w ∈ B' ↔ E.pair (E.map f m) w ∈ B

def first (f : ∀ k, A k →+ A k) (k : ℕ) :
    ((C k × A k) × A k × R₀ k) × ((C k × A k) × A k × R k) × ((C k × A k) × A k × R k) →+ (C k × A k) × A k × R₀ k :=
  (((AddMonoidHom.id _).prodMap (f k)).prodMap ((f k).prodMap (.id _))).comp (.fst _ _)

theorem map_first (f : ∀ k, A k →+ A k) (c m w x) :
    E.map (first (C := C) (R₀ := R₀) (R := R) f) (E.pair (glued E c m w) x) = glued E c (E.map f m) w := by
  unfold first; simp

set_option synthInstance.maxSize 4000

variable [S.Moderate C] [S.Moderate A] [S.Moderate R₀] [S.Moderate R] [E.IsDef Y] [E.IsDef B] [E.IsDef Y'] [E.IsDef B']
  [E.IsDef Y₁'] [E.IsDef Y₂'] [E.IsDef Z₁'] [E.IsDef Z₂']

theorem dim_le_solutions (h : Twisted E Y B Y' B') (h₁ : Twisted E Y Z Y₁' Z₁') (h₂ : Twisted E Y Z Y₂' Z₂')
    (lift : ∀ (m : E.El A) (w₀ : E.El R₀), E.pair m w₀ ∈ B → ∃ w : E.El R, E.pair m w ∈ Z) :
    E.dim (inBox E Y B) ≤ E.dim (solutions E Y' Y₁' Y₂' B' Z₁' Z₂') := by
  obtain ⟨⟨f, bij, a, b⟩, ⟨f₁, bij₁, a₁, b₁⟩, f₂, bij₂, a₂, b₂⟩ := h, h₁, h₂
  refine E.dim_le_of_surjOn _ _ (E.map (first f)) fun x hx => ?_
  obtain ⟨c, m, w₀, rfl, period, box⟩ := mem_inBox.1 hx
  obtain ⟨⟨w, fine⟩, ⟨m₀, e⟩, ⟨m₁, e₁⟩, m₂, e₂⟩ := lift m w₀ box, bij.2 m, bij₁.2 m, bij₂.2 m
  exact ⟨_, mem_solutions.2 ⟨c, m₀, m₁, m₂, w₀, w, rfl, by simp only [a, b, a₁, b₁, a₂, b₂, e, e₁, e₂, period, box, fine, and_self]⟩,
    by rw [map_first, e]⟩

theorem dim_solutions_le (h : Twisted E Y B Y' B') (h₁ : Twisted E Y₁ Z₁ Y₁' Z₁') (h₂ : Twisted E Y₂ Z₂ Y₂' Z₂')
    (u₁ : ∀ (m : E.El A) (w : E.El R), E.pair (0 : E.El C) m ∈ Y₁ → E.pair m w ∈ Z₁ → m = 0 ∧ w = 0)
    (u₂ : ∀ (m : E.El A) (w : E.El R), E.pair (0 : E.El C) m ∈ Y₂ → E.pair m w ∈ Z₂ → m = 0 ∧ w = 0) :
    E.dim (solutions E Y' Y₁' Y₂' B' Z₁' Z₂') ≤ E.dim (inBox E Y B) ∧
    (E.dim (inBox E Y B) ≤ E.dim (solutions E Y' Y₁' Y₂' B' Z₁' Z₂') →
      ∀ (c : E.El C) (m : E.El A) (w₀ : E.El R₀), E.pair c m ∈ Y → E.pair m w₀ ∈ B → ∃ w : E.El R,
        (∃ m : E.El A, E.pair c m ∈ Y₁ ∧ E.pair m w ∈ Z₁) ∧ ∃ m : E.El A, E.pair c m ∈ Y₂ ∧ E.pair m w ∈ Z₂) := by
  obtain ⟨⟨f, bij, a, b⟩, ⟨f₁, bij₁, a₁, b₁⟩, f₂, bij₂, a₂, b₂⟩ := h, h₁, h₂
  have parts x (hx : x ∈ solutions E Y' Y₁' Y₂' B' Z₁' Z₂') := mem_solutions.1 hx
  simp only [a, b, a₁, b₁, a₂, b₂] at parts
  have mem : ∀ x ∈ solutions E Y' Y₁' Y₂' B' Z₁' Z₂', E.map (first f) x ∈ inBox E Y B := fun x hx => by
    obtain ⟨c, m, m₁, m₂, w₀, w, rfl, h, -⟩ := parts x hx
    exact mem_inBox.2 ⟨_, _, _, map_first .., h⟩
  have inj : ∀ x ∈ solutions E Y' Y₁' Y₂' B' Z₁' Z₂', E.map (first f) x = 0 → x = 0 := fun x hx e => by
    obtain ⟨c, m, m₁, m₂, w₀, w, rfl, -, h₁, h₂⟩ := parts x hx
    simp only [map_first, E.pair_eq_zero, map_eq_zero_iff _ bij.1] at e
    obtain ⟨⟨rfl, rfl⟩, -, rfl⟩ := e
    obtain ⟨⟨e₁, rfl⟩, e₂, -⟩ := u₁ _ _ h₁.1 h₁.2, u₂ _ _ h₂.1 h₂.2
    simp [(map_eq_zero_iff _ bij₁.1).1 e₁, (map_eq_zero_iff _ bij₂.1).1 e₂]
  refine ⟨E.dim_le_of_injOn _ _ _ mem inj, fun le c m w₀ period box => ?_⟩
  obtain ⟨x, hx, e⟩ := E.surjOn_of_injOn _ _ _ mem inj le _ (mem_inBox.2 ⟨c, m, w₀, rfl, period, box⟩)
  obtain ⟨c', m', m₁, m₂, w', w, rfl, -, h₁, h₂⟩ := parts x hx
  simp only [map_first, E.pair_inj] at e
  exact e.1.1 ▸ ⟨w, ⟨_, h₁⟩, _, h₂⟩

end FontaineMazurTheory.Local.Transport
