import Gln.GaussianModel.Ramanujan.Variety.Dimension.Cone

noncomputable section
namespace RamanujanBound.Variety
variable {k : Type} [Field k] {X : Variety k} [X.Projective] {x y z : X.Point} {n : ℕ} {ι : Type*} [Fintype ι]

namespace Point

theorem toSpec_covBy (h : x ⋖ y) : x.toSpec ⋖ y.toSpec := by
  obtain ⟨s, m, n⟩ := Variety.exists_form (I := y.ideal) (J := x.ideal) h.lt.not_ge
  refine Dim.covBy_of_minimal n ((minimal_zeros_iff (I := x.ideal ⊔ .span {s.val})).1 ?_)
  simp only [mem_zeros, sup_le_iff, Ideal.span_singleton_le_iff_mem]
  exact ⟨⟨h.le, m⟩, fun z c l => ((h.eq_or_eq c.1 l).resolve_left fun e => n (e ▸ c.2)).ge⟩

theorem coheight_eq_dim_and_transcendenceDegree_eq (x : X.Point) : Order.coheight x = x.dim ∧ Dim.td k (X.A ⧸ x.ideal) = x.dim + Module.finrank ℤ X.G := by
  obtain ⟨n, a, b⟩ := Dim.coheight_of_grade (d := fun x : X.Point => Dim.td k (X.A ⧸ x.ideal))
    (fun x y h => Dim.strictAnti_td_quotient k (a := x.toSpec) (b := y.toSpec) h) (fun x y h => Dim.td_quotient_of_covBy k x.toSpec y.toSpec (toSpec_covBy h))
    Dim.td_quotient_closedPoint_eq_finrank x
  simpa [dim, a] using b

theorem coheight_eq (x : X.Point) : Order.coheight x = x.dim := x.coheight_eq_dim_and_transcendenceDegree_eq.1

theorem dim_le (x : X.Point) : x.dim ≤ X.dim := by
  obtain ⟨t, e⟩ := exists_finset_generic (X := X) isClosed_univ
  refine le_ciSup ⟨t.sup dim, Set.forall_mem_range.2 fun y => ?_⟩ x
  obtain ⟨x, m, l⟩ := (e y).1 trivial
  exact Finset.le_sup_of_le m (by simpa [coheight_eq] using Order.coheight_anti l)

theorem dim_anti (h : x ≤ y) : y.dim ≤ x.dim := by simpa [coheight_eq] using Order.coheight_anti h
theorem dim_lt (h : x < y) : y.dim < x.dim := by simpa [coheight_eq] using Order.coheight_strictAnti h
theorem eq_of_dim_le (h : x ≤ y) (l : x.dim ≤ y.dim) : x = y := h.eq_of_not_lt fun c => (dim_lt c).not_ge l
theorem dim_eq_zero : x.dim = 0 ↔ IsMax x := by rw [← Order.coheight_eq_zero, coheight_eq, Nat.cast_eq_zero]

theorem dim_covBy (h : x ⋖ y) : x.dim = y.dim + 1 := by
  have : Dim.td k (X.A ⧸ x.ideal) = Dim.td k (X.A ⧸ y.ideal) + 1 := Dim.td_quotient_of_covBy k x.toSpec y.toSpec (toSpec_covBy h)
  rw [x.coheight_eq_dim_and_transcendenceDegree_eq.2, y.coheight_eq_dim_and_transcendenceDegree_eq.2] at this
  omega

theorem exists_covBy (h : x < z) : ∃ y, x ⋖ y ∧ y ≤ z := Dim.exists_covBy_le (fun _ _ => dim_lt) h

theorem exists_between (h : x ≤ z) (a : z.dim ≤ n) (b : n ≤ x.dim) : ∃ y, x ≤ y ∧ y ≤ z ∧ y.dim = n := by
  induction x using WellFoundedGT.induction with | _ x ih =>
  obtain e | b := b.eq_or_lt
  · exact ⟨x, le_rfl, h, e.symm⟩
  obtain ⟨y, c, l⟩ := exists_covBy (h.lt_of_ne (by rintro rfl; omega))
  exact (ih y c.lt l (by have := dim_covBy c; omega)).imp fun _ => And.imp_left c.le.trans

theorem exists_dim_eq (h : n ≤ x.dim) : ∃ y, x ≤ y ∧ y.dim = n := by
  obtain ⟨z, l, m⟩ := x.exists_isMax
  exact (exists_between l (by simp [dim_eq_zero.2 m]) h).imp fun _ h => ⟨h.1, h.2.2⟩

theorem dim_of_minimal {s : X.Form} (hs : s.val ∉ x.ideal) (h : Minimal (fun y => x ≤ y ∧ s.val ∈ y.ideal) y) : x.dim = y.dim + 1 := by
  have : x.toSpec ⋖ y.toSpec := Dim.covBy_of_minimal hs ((minimal_zeros_iff (I := x.ideal ⊔ .span {s.val})).1 (by simpa [le_def] using h))
  exact dim_covBy ⟨this.1, fun z => this.2 (c := z.toSpec)⟩

theorem krull_one (s : X.Form) (h : x ≤ z) (hs : s.val ∈ z.ideal) : ∃ y, x ≤ y ∧ y ≤ z ∧ s.val ∈ y.ideal ∧ x.dim ≤ y.dim + 1 := by
  by_cases m : s.val ∈ x.ideal
  · exact ⟨x, le_rfl, h, m, by omega⟩
  obtain ⟨y, l, c⟩ := exists_minimal_le (isClosed_Ici.sdiff s.isOpen_chart) ⟨h, not_not.2 hs⟩
  exact ⟨y, c.1.1, l, not_not.1 c.1.2, (dim_of_minimal m (by simpa using c)).le⟩

theorem krull (s : ι → X.Form) (h : x ≤ z) (hs : ∀ i, (s i).val ∈ z.ideal) :
    ∃ y, x ≤ y ∧ y ≤ z ∧ (∀ i, (s i).val ∈ y.ideal) ∧ x.dim ≤ y.dim + Fintype.card ι := by
  suffices ∀ t : Finset ι, ∃ y, x ≤ y ∧ y ≤ z ∧ (∀ i ∈ t, (s i).val ∈ y.ideal) ∧ x.dim ≤ y.dim + t.card by simpa using this .univ
  intro t
  induction t using Finset.cons_induction with
  | empty => exact ⟨x, by simpa⟩
  | cons i t _ ih =>
    obtain ⟨y, a, b, m, l⟩ := ih
    obtain ⟨w, c, d, m', l'⟩ := krull_one (s i) b (hs i)
    exact ⟨w, a.trans c, d, (Finset.forall_mem_cons ..).2 ⟨m', fun j h => c (m j h)⟩, by rw [Finset.card_cons]; omega⟩

theorem ringKrullDim_quot (x : X.Point) : ringKrullDim (X.A ⧸ x.ideal) = (x.dim + Module.finrank ℤ X.G : ℕ) := by
  rw [Dim.ringKrullDim_quotient_eq_transcendenceDegree k, x.coheight_eq_dim_and_transcendenceDegree_eq.2]

theorem trdeg_residueField (x : X.Point) : Algebra.trdeg k x.ideal.ResidueField = (x.dim + Module.finrank ℤ X.G : ℕ) := by
  rw [Dim.trdeg_residueField, Dim.trdeg_eq, x.coheight_eq_dim_and_transcendenceDegree_eq.2]

theorem le_height (h : x ≤ y) : (x.dim - y.dim : ℕ) ≤ y.ideal.height := by
  suffices x.ideal.height + (x.dim - y.dim : ℕ) ≤ y.ideal.height from le_add_self.trans this
  induction x using WellFoundedGT.induction with | _ x ih =>
  obtain rfl | h := h.eq_or_lt
  · simp
  obtain ⟨z, c, l⟩ := exists_covBy h
  rw [dim_covBy c, Nat.sub_add_comm (dim_anti l), Nat.cast_succ, ← add_assoc, add_right_comm]
  exact (add_le_add_left (Ideal.height_add_one_le_of_lt_of_isPrime c.lt) _).trans (ih z c.lt l)

theorem exists_height_eq (y : X.Point) : ∃ x ≤ y, y.ideal.height = (x.dim - y.dim : ℕ) := by
  obtain ⟨p, e, len⟩ := y.ideal.exists_ltSeries_length_eq_height
  have l : p.head.asIdeal ≤ y.ideal := p.head_le_last.trans e.le
  let x : X.Point := .of p.head.asIdeal fun c => y.relevant (c.trans l)
  have l : x ≤ y := core_le.trans l
  refine ⟨x, l, le_antisymm ?_ (le_height l)⟩
  have a := (p.map (fun P => -(Dim.td k (X.A ⧸ P.asIdeal) : ℤ)) fun _ _ h => by simpa using Dim.strictAnti_td_quotient k h).head_add_length_le_int
  have b := ((Dim.strictAnti_td_quotient k).antitone (a := x.toSpec) (b := p.head) core_le).trans x.coheight_eq_dim_and_transcendenceDegree_eq.2.le
  change -(Dim.td k (X.A ⧸ p.head.asIdeal) : ℤ) + p.length ≤ -Dim.td k (X.A ⧸ p.last.asIdeal) at a
  rw [e, y.coheight_eq_dim_and_transcendenceDegree_eq.2] at a
  rw [← len, Nat.cast_le]
  beta_reduce at b
  omega

end Point

theorem dim_le_iff : X.dim ≤ n ↔ ∀ x : X.Point, x.dim ≤ n := ⟨fun h x => x.dim_le.trans h, ciSup_le'⟩

variable (X) in
theorem exists_dim_eq [Nonempty X.Point] : ∃ x : X.Point, x.dim = X.dim :=
  Nat.sSup_mem (Set.range_nonempty _) ⟨X.dim, Set.forall_mem_range.2 Point.dim_le⟩

theorem finite_top_dim {Z : Set X.Point} (hZ : IsClosed Z) (h : ∀ x ∈ Z, x.dim ≤ n) : {x ∈ Z | x.dim = n}.Finite :=
  (finite_minimal hZ).subset fun _ m => ⟨m.1, fun y hy l => (Point.eq_of_dim_le l ((h y hy).trans m.2.ge)).ge⟩

end RamanujanBound.Variety
