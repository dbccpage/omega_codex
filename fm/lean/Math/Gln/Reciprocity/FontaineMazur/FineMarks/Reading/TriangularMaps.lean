import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.DefinableDimension

open FontaineMazurTheory.Traces AddSubgroup Function

namespace FontaineMazurTheory.Fine.Elements

variable {I : Type*} {S : Scale I} {P : I → Points} {β : ∀ i, (P i).Pairing} (E : Elements S β)
  {A₁ A₂ R₁ R₂ : I → Type} [∀ i, AddCommGroup (A₁ i)] [∀ i, AddCommGroup (A₂ i)] [∀ i, AddCommGroup (R₁ i)]
  [∀ i, AddCommGroup (R₂ i)] [S.Moderate A₂] [S.Moderate R₁] [S.Moderate R₂]

theorem sub_mem_of_dim_le (J : AddSubgroup (E.El fun i => A₂ i × R₁ i)) (Y : AddSubgroup (E.El A₂))
    [E.IsDef J] [E.IsDef Y] (le : E.dim J ≤ E.dim Y + E.entropy R₁) (mem : ∀ y ∈ Y, E.pair y 0 ∈ J)
    (onto : ∀ z, ∃ x, E.pair x z ∈ J) {x x' z} (h : E.pair x z ∈ J) (h' : E.pair x' z ∈ J) : x - x' ∈ Y := by
  have top : J.map E.snd = ⊤ := top_unique fun z _ => let ⟨_, h⟩ := onto z; ⟨_, h, by simp⟩
  have sum := E.dim_map_add J E.snd
  rw [top, dim_top] at sum
  obtain ⟨y, hy, e⟩ := E.surjOn_of_injOn Y (J ⊓ E.snd.ker) (E.map fun _ => .inl _ _)
    (by simpa using mem) (by simp) (by linarith) (E.pair (x - x') 0) (by simpa using sub_mem h h')
  simp only [inl_map, pair_inj, and_true] at e
  exact e ▸ hy

variable {red : E.El A₂ →+ E.El A₁} {j : E.El A₁ →+ E.El A₂} {low : E.El R₁ →+ E.El R₂} {top : E.El R₂ →+ E.El R₁}

variable (low top) in
structure Triangular (e₁ : E.El R₁ →+ E.El R₁) (e₂ : E.El R₂ →+ E.El R₂) : Prop where
  low : ∀ z, e₂ (low z) = low (e₁ z)
  top : ∀ z, top (e₂ z) = e₁ (top z)

variable {E} {e₁ b₁ : E.El R₁ →+ E.El R₁} {e₂ b₂ : E.El R₂ →+ E.El R₂}

omit [S.Moderate R₁] [S.Moderate R₂] in
theorem Triangular.sub (h : E.Triangular low top e₁ e₂) (k : E.Triangular low top b₁ b₂) :
    E.Triangular low top (e₁ - b₁) (e₂ - b₂) := ⟨by simp [h.low, k.low], by simp [h.top, k.top]⟩

theorem Triangular.rank_le [E.IsDefHom low] [E.IsDefHom top] [E.IsDefHom e₁] [E.IsDefHom e₂]
    (h : E.Triangular low top e₁ e₂) (inj : Injective low) (onto : Surjective top)
    (zero : ∀ z, top (low z) = 0) : 2 * E.rank e₁ ≤ E.rank e₂ := by
  have first : E.dim e₁.range ≤ E.dim (e₂.range.map top) := E.dim_mono <| by
    rintro _ ⟨z, rfl⟩
    obtain ⟨z, rfl⟩ := onto z
    exact ⟨_, ⟨z, rfl⟩, h.top z⟩
  have last : E.dim e₁.range ≤ E.dim (e₂.range ⊓ top.ker) := E.dim_le_of_injOn _ _ low
    (by rintro _ ⟨z, rfl⟩; exact ⟨⟨_, h.low z⟩, zero _⟩) fun _ _ => (map_eq_zero_iff _ inj).1
  unfold rank
  linarith [E.dim_map_add e₂.range top]

omit [S.Moderate A₂] [S.Moderate R₁] [S.Moderate R₂] in
theorem triangular_comp {u₁ : E.El R₁ →+ E.El A₁} {u₂ : E.El R₂ →+ E.El A₂} {l₁ : E.El A₁ →+ E.El R₁}
    {l₂ : E.El A₂ →+ E.El R₂} {box : AddSubgroup (E.El A₂)} (apart : ∀ y, j y ∈ box → y = 0)
    (lift : ∀ y, ∃ x ∈ box, red x = y) (zero : ∀ z, top (low z) = 0)
    (form : ∀ x ∈ box, l₂ x = low (l₁ (red x)) ∧ top (l₂ (j (red x))) = l₁ (red x))
    (first : ∀ z, u₂ z - j (u₁ (top z)) ∈ box) (last : ∀ z, j (red (u₂ (low z))) - j (u₁ z) ∈ box) :
    E.Triangular low top (l₁.comp u₁) (l₂.comp u₂) where
  low z := by
    have e : red (u₂ (low z)) = u₁ z := sub_eq_zero.1 (apart _ (by simpa using last z))
    simpa [zero, e] using (form _ (first (low z))).1
  top z := by
    obtain ⟨x, mem, e⟩ := lift (u₁ (top z))
    have := congrArg top (form _ (first z)).1
    rwa [zero, map_sub, map_sub, sub_eq_zero, ← e, (form x mem).2, e] at this

end FontaineMazurTheory.Fine.Elements
