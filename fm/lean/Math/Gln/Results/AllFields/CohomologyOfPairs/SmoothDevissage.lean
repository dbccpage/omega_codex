import Gln.Results.AllFields.CohomologyOfPairs.Statement
import Gln.Results.Clauses.EtaleCohomology.Mixed.Devissage
import Gln.Functoriality.SmallRank.Schemes.TopForms.Statement

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace MainClauses.ArithmeticGeometry.Mixed

theorem smooth : St_Modification → St_Smooth := by
  intro hM k P bot mid base X f hf hs
  have := Devissage₂.noetherianSpace hf
  have : Finite (irreducibleComponents X) := NoetherianSpace.finite_irreducibleComponents
  obtain ⟨V, ⟨hc, hV⟩, hmax⟩ := (wellFounded_gt (α := Opens X)).has_min {V | IsClosed (V : Set X) ∧ P f V} ⟨⊥, isClosed_empty, bot f hf⟩
  by_contra hn
  obtain ⟨x, hx⟩ : ∃ x, x ∉ V := by
    by_contra h
    exact hn ((eq_top_iff.2 fun x _ => by_contra fun h' => h ⟨x, h'⟩ : V = ⊤) ▸ hV)
  let C : X.Opens := ⟨irreducibleComponent x, PerfectRingCohomology.T.comp_open (PerfectRingCohomology.T.stalk_dom f) (fun C : irreducibleComponents X => C.1) (fun C => C.2)
    (fun x => ⟨⟨_, irreducibleComponent_mem_irreducibleComponents x⟩, mem_irreducibleComponent⟩) ⟨_, irreducibleComponent_mem_irreducibleComponents x⟩⟩
  have hi : IsIrreducible (C : Set X) := isIrreducible_irreducibleComponent
  have hC : IsClosed (C : Set X) := isClosed_irreducibleComponent
  have hxC : x ∈ C := mem_irreducibleComponent
  have := PerfectRingCohomology.T.int_open (PerfectRingCohomology.T.stalk_dom f) C hi
  have hι : IsClosedImmersion C.ι := .of_isPreimmersion _ (C.range_ι ▸ hC)
  have hf' := Devissage₂.sep_comp hf C.ι
  obtain ⟨d, Y, O, g, j, π, W, hg, -, -, hj, w, -, hm, hX, -⟩ := hM k (C.ι ≫ f) hf' this
  have H := base (C.ι ≫ f) ⟨Y, g, d, hg⟩ j π W hf' (Chow.Dimension.smoothOfRelativeDimension _ d hX) w hm
  have hdis (a) (h1 : a ∈ C) (h2 : a ∈ V) : False := by
    obtain ⟨b, -, h3, h4⟩ := hi.2 _ _ V.2 hc.isOpen_compl ⟨a, h1, h2⟩ ⟨x, hxC, hx⟩
    exact h4 h3
  let V' : X.Opens := ⟨V ∪ C, V.2.union C.2⟩
  refine hmax V' ⟨hc.union hC, mid f C.ι V V' ⊤ hf ⟨hι, ?_, (eq_top_iff.2 fun a _ => .inr a.2).symm⟩ hV H⟩
    (lt_of_le_not_ge (fun a ha => .inl ha) fun h => hx (h (.inr hxC)))
  rw [C.range_ι]
  ext a
  exact ⟨fun h => ⟨.inl h, fun h' => hdis a h' h⟩, fun h => h.1.resolve_right h.2⟩

end MainClauses.ArithmeticGeometry.Mixed
