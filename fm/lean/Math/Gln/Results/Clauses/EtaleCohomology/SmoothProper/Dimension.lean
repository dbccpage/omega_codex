import Gln.Results.Clauses.Motives.ChowGeometry.SchemeDimension

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Order Topology TopologicalSpace MainClauses.ArithmeticGeometry.Chow.Dimension

namespace MainClauses.ArithmeticGeometry.Proper.Dimension

theorem dim_lt {S : Type} [TopologicalSpace S] [IrreducibleSpace S] {T : Set S} (hT : IsClosed T) (ne : T ≠ Set.univ) {e : ℕ}
    (h : topologicalKrullDim S ≤ e) : topologicalKrullDim T < e := by
  refine krullDim_lt_coe_iff.2 fun l => ?_
  let m := l.map _ (IrreducibleCloseds.map_strictMono_of_isInducing (IsInducing.subtypeVal (t := T)))
  have lt : m.last < ⟨Set.univ, IrreducibleSpace.isIrreducible_univ S, isClosed_univ⟩ :=
    lt_of_le_not_ge (fun _ _ => trivial) fun le => ne <| Set.eq_univ_of_forall fun x =>
      hT.closure_subset_iff.2 (Subtype.coe_image_subset T _) (le (Set.mem_univ x))
  have := (LTSeries.length_le_krullDim (m.snoc _ lt)).trans h
  exact Nat.lt_of_succ_le (by exact_mod_cast this)

theorem isEmpty_of_dim_lt {S : Type} [TopologicalSpace S] (h : topologicalKrullDim S < (0 : ℕ)) : IsEmpty S :=
  ⟨fun x => Nat.not_lt_zero _ (krullDim_lt_coe_iff.1 h (.singleton _ ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩))⟩

variable {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k))

include f

theorem finite [LocallyOfFiniteType f] [QuasiCompact f] : ∃ d : ℕ, topologicalKrullDim X ≤ d := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have key (x : X) : ∃ (A : CommRingCat.{0}) (i : Spec A ⟶ X) (n : ℕ), IsOpenImmersion i ∧ x ∈ Set.range i ∧ ringKrullDim A ≤ n := by
    obtain ⟨A, _, i, hA, hi, hx⟩ := exists_chart f x
    obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 hA
    exact ⟨A, i, n, hi, hx, (ringKrullDim_le_of_surjective g.toRingHom hg).trans_eq (ringKrullDim_mvPolynomial k n)⟩
  choose A i n hi hx hn using key
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => Set.range (i x)) (fun x => (i x).isOpenEmbedding.isOpen_range)
    fun x _ => Set.mem_iUnion.2 ⟨x, hx x⟩
  refine ⟨s.sup n, topologicalKrullDim_le_of_charts _ fun x => ?_⟩
  obtain ⟨y, hy, h⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ x))
  exact ⟨A y, i y, hi y, h, (hn y).trans (by exact_mod_cast Finset.le_sup hy)⟩

theorem opens [LocallyOfFiniteType f] [PreirreducibleSpace X] (U : Set X) (hU : IsOpen U) (ne : U.Nonempty) :
    topologicalKrullDim U = topologicalKrullDim X :=
  dense f U hU (hU.dense ne)

theorem smooth (d : ℕ) (h : SmoothOfRelativeDimension d f) (ne : Nonempty X) : topologicalKrullDim X = d := by
  refine (smooth_le f d).antisymm ?_
  obtain ⟨U, -, V, hV, hx, e, hs⟩ := h.exists_isStandardSmoothOfRelativeDimension ne.some
  rw [← ringKrullDim_of_appLE f d hx e hs, ← topologicalKrullDim_spec]
  exact hV.fromSpec.isOpenEmbedding.isInducing.topologicalKrullDim_le

end MainClauses.ArithmeticGeometry.Proper.Dimension
