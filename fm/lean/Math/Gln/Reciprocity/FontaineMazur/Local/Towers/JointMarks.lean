import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Cover.Quotient
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.JointGroup.Marks

open Set MeasureTheory

namespace FontaineMazurTheory.Monodromy

theorem Frobenius.IsExactCover.joint_hasMarks {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {K J Γ H : Type}
    [Group K] [CompactGroup K] [Group J] [CompactGroup J] [Group Γ] [Fintype Γ] [SheetGroup Γ] [Group H] [SheetGroup H]
    {V : Frobenius P K} {V' : Frobenius P J} {𝓠 𝓠' : Filter ℕ} {law : Cover.FrobeniusLaw Γ} {W : Cover.Places P law}
    {bad : Finset ℕ} (base : G.HasBaseCurve P) (h : V.IsExactCover G 𝓠) (marks : G.HasMarks W univ)
    (generates : V'.Generates 𝓠') (sub : law.bad ⊆ bad) (separates : ∀ p, p.Prime → p ∉ bad → V.Separates G p {1}ᶜ)
    (a : J →* K) (b : J →* Γ) (f : J →* H) (ca : Continuous a) (cb : Continuous b) (cf : Continuous f)
    (sa : Function.Surjective a) (sf : Function.Surjective f) (ker : ∀ j, a j = 1 → b j = 1 → f j = 1)
    (left : ∀ p, p.Prime → p ∉ bad → ∀ C, MeasurableSet C → V'.above p (a ⁻¹' C) = V.above p C)
    (right : ∀ p, p.Prime → p ∉ bad → ∀ C, V'.above p (b ⁻¹' C) = W.above p C) :
    ∃ (law' : Cover.FrobeniusLaw H) (W' : Cover.Places P law'), law'.bad = bad ∧
      (∀ p ∉ bad, law'.measure p = (V'.law p).map f ∧ ∀ C, MeasurableSet C → W'.above p C = V'.above p (f ⁻¹' C)) ∧
      G.HasMarks W' (Ici 0) := by
  let _ := Joint.compactGroup H
  obtain ⟨φ, m, equivariant⟩ := Joint.exists_retraction ca cb cf sa ker
  obtain ⟨M, hM⟩ := Joint.exists_improves marks
  obtain ⟨𝓜, moving, moves, fixed⟩ := h.marks
  have joint := hM.isMoving moving m (Joint.sum_volume m equivariant sf)
  have out : ∀ᶠ p in Filter.atTop, p ∉ bad := Nat.cofinite_eq_atTop ▸ bad.eventually_cofinite_notMem
  have large := hM.moves (.inl rfl) moving moves joint ca cb cf m equivariant (out.mono fun p k hp => left p hp k)
    (out.mono fun p k hp => right p hp k)
  obtain ⟨law', W', rfl, eq⟩ := Frobenius.IsCover.exists_places (f := .id H) base
    ⟨Joint.generates_push generates cf sf, _, joint, large⟩ bad continuous_id Function.surjective_id
  refine ⟨law', W', rfl, fun p good => ⟨(eq p good).1.trans Measure.map_id, fun C _ => (eq p good).2 C⟩, fun r pos => ?_⟩
  obtain ⟨s, hs⟩ := exists_rounding H pos
  refine ⟨⟨s.range, s, s.measurable, s.mem_range_self, hs⟩, fun ε hε n => large.exists_isMarks (f := .id H) joint (fun p good => ?_)
    continuous_id Function.surjective_id (fun p good => (eq p good.2).2) _ hε n _⟩
  have k := fixed p good.1 (separates p good.1 good.2)
  have old : law.Good p := ⟨good.1, fun mem => good.2 (sub mem)⟩
  exact ⟨hM.separated old k.1 m, hM.moves (.inr ⟨p, old, rfl⟩) moving k.2 joint ca cb cf m equivariant
    (fun hp => left p hp good.2) fun hp => right p hp good.2⟩

end FontaineMazurTheory.Monodromy
