import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.Forcing

noncomputable section

open FontaineMazurTheory.Traces Filter

namespace FontaineMazurTheory.Fine.CrudeSubgroup

open Domain

variable {I : Type*} {S : Scale I} {P : I → Points} {r : S.Ruler} {β : ∀ i, (P i).Pairing} {A B : I → Type}
  [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)] {X X' : AddSubgroup (El r β A)} {d d' : r.Dim}

def Presented (X : AddSubgroup (El r β A)) (d : r.Dim) : Prop :=
  ∃ (s : Floor S P) (f : ∀ i, s.B i →+ A i), (s.D.elements r β).map (map r β f) = X ∧
    s.D.dim r β - (s.D.ker f).dim r β = d

def dimension (X : AddSubgroup (El r β A)) : r.Dim := Classical.epsilon (Presented X)

theorem presented_of [∀ i, Finite (B i)] (D : Domain S P B) (f : ∀ i, B i →+ A i)
    (h : ∀ x, (∃ y ∈ D.elements r β, map r β f y = x) ↔ x ∈ X) : Presented X (D.dim r β - (D.ker f).dim r β) :=
  ⟨⟨B, D⟩, f, AddSubgroup.ext h, rfl⟩

theorem presented_elements [∀ i, Finite (A i)] (D : Domain S P A) : Presented (D.elements r β) (D.dim r β) := by
  simpa using presented_of (X := D.elements r β) D (fun _ => .id _) (by simp)

theorem Presented.inf_comap {Y : AddSubgroup (El r β B)} (h : Presented X d) (k : Presented Y d')
    (g : ∀ i, A i →+ B i) : ∃ d, Presented (X ⊓ Y.comap (map r β g)) d := by
  obtain ⟨s, f, rfl, -⟩ := h
  obtain ⟨s', f', rfl, -⟩ := k
  refine ⟨_, presented_of (s.D.fibre s'.D (fun i => (g i).comp (f i)) f') (fun i => (f i).comp (.fst ..))
    fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨a, b, e⟩ := exists_fibre.1 ⟨z, hz, rfl, rfl⟩
    exact ⟨⟨_, a, by simp⟩, _, b, by simp [← e]⟩
  · rintro ⟨⟨a, ha, rfl⟩, b, hb, e⟩
    obtain ⟨z, hz, rfl, -⟩ := exists_fibre.2 ⟨ha, hb, (comp_map g f a).trans e.symm⟩
    exact ⟨z, hz, by simp⟩

variable [∀ i, (β i).IsLocal]

theorem Presented.compare (h : Presented X d) (k : Presented X' d') (le : X ≤ X') : d ≤ d' ∧ (d' ≤ d → X' ≤ X) := by
  obtain ⟨s, f, rfl, rfl⟩ := h
  obtain ⟨s', f', rfl, rfl⟩ := k
  have a := ((hom_fst s.D s'.D f f').cover (r := r) (β := β) fun x hx => by
    obtain ⟨y, hy, e⟩ := le ⟨x, hx, rfl⟩
    obtain ⟨z, hz, e, -⟩ := exists_fibre.2 ⟨hx, hy, e.symm⟩
    exact ⟨z, hz, e⟩).le
  have b := (hom_snd s.D s'.D f f').dim_le r β
  simp only [dim_ker_fst, dim_ker_snd] at a b
  refine ⟨by linarith, ?_⟩
  rintro ge _ ⟨y, hy, rfl⟩
  obtain ⟨z, hz, e⟩ := Cover.exists_lift ⟨hom_snd s.D s'.D f f', by rw [dim_ker_snd]; linarith⟩ hy
  obtain ⟨hx, -, e⟩ := exists_fibre.1 ⟨z, hz, rfl, e⟩
  exact ⟨_, hx, e⟩

theorem Presented.dimension_eq (h : Presented X d) : dimension X = d :=
  have k : Presented X (dimension X) := Classical.epsilon_spec ⟨d, h⟩
  le_antisymm (k.compare h le_rfl).1 (h.compare k le_rfl).1

theorem Presented.image (h : Presented X d) (g : ∀ i, A i →+ B i) : (∃ d, Presented (X.map (map r β g)) d) ∧
    dimension (X.map (map r β g)) + dimension (X ⊓ (map r β g).ker) = dimension X := by
  rw [h.dimension_eq]
  obtain ⟨s, f, e, rfl⟩ := h
  have a := presented_of (X := X.map (map r β g)) s.D (fun i => (g i).comp (f i)) (by simp [← e])
  have b := presented_of (X := X ⊓ (map r β g).ker) (s.D.ker fun i => (g i).comp (f i)) f
    (by simp [← e, mem_elements_ker]; grind)
  rw [a.dimension_eq, b.dimension_eq, dim_congr (ker (ker _ _) _) r β (s.D.ker f) (by rfl) (by simp +contextual)]
  exact ⟨⟨_, a⟩, by ring⟩

variable [∀ i, Finite (A i)] [∀ i, Finite (B i)] [a : S.Moderate A]

theorem exists_map_eq (f : ∀ i, A i →+ B i) {y : names r β B}
    (h : ∀ᶠ t in generic r β, ∀ i, ∀ a ∈ t.top.D.K i, y.1 t i a ∈ (f i).range) : ∃ x, map r β f x = cls y :=
  ((cover_range r β f (a.of_surjective _ fun i => (f i).rangeRestrict_surjective)).exists_lift
    (mem_elements (h.mono fun t h => ⟨t.top.D.isCrudeSubgroupOn₂.to_neg _, h⟩))).imp fun _ h => h.2

variable (r β) in
theorem presented_group {ι : ∀ i, A i →+ B i} {Z} (h : S.IsCrudeSubgroupOn ι Z) :
    (∃ d, Presented ((group r β Z).comap (map r β ι)) d) ∧ dimension ((group r β Z).comap (map r β ι)) =
      r.value fun i => (β i).pair ((P i).subgroupPointNoise (ι i).range) (Z i) + Real.log (Nat.card (ι i).ker) := by
  let D : Domain S P B := ⟨Z, fun i => (ι i).range, a.of_surjective _ fun i => (ι i).rangeRestrict_surjective,
    h.of_range _ fun _ b => b.2⟩
  let T : Domain S P A := ofSubgroup P (fun _ => ⊤) inferInstance
  have top : T.elements r β = ⊤ := eq_top_iff.2 <| mk_surjective.forall.2 fun x _ =>
    mem_elements (.of_forall fun t => ⟨t.top.D.isCrudeSubgroupOn₂.to_neg _, fun _ _ _ => trivial⟩)
  have e : (group r β Z).comap (map r β ι) = (D.elements r β).comap (map r β ι) :=
    AddSubgroup.ext <| mk_surjective.forall.2 fun x => by simp [map_mk, mem_elements_iff, D]
  obtain ⟨d, p⟩ := (presented_elements (r := r) (β := β) T).inf_comap (presented_elements D) ι
  rw [top, top_inf_eq] at p
  have k : (map r β ι).ker = (T.ker ι).elements r β := by ext; simp [mem_elements_ker, top]
  rw [e, ← (p.image ι).2, inf_eq_right.2 (AddSubgroup.ker_le_comap ..), k, AddSubgroup.map_comap_eq_self,
    (presented_elements _).dimension_eq, (presented_elements _).dimension_eq]
  · exact ⟨⟨d, p⟩, by simp [dim, D, T]⟩
  · exact mk_surjective.forall.2 fun y m => exists_map_eq ι (mem_elements_iff.1 m).2

end FontaineMazurTheory.Fine.CrudeSubgroup
