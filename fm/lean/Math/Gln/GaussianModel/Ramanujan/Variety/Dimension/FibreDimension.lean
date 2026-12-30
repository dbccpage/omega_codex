import Gln.GaussianModel.Ramanujan.Variety.Dimension.GeneralPosition

noncomputable section
namespace RamanujanBound.Variety.Map
open Function Filter Topology
variable {k : Type} [Field k] {X Y : Variety k} [X.Projective] [Y.Projective] (f : Map Y X) [f.Linear] {x : X.Point} {y z : Y.Point} {n : ℕ}

theorem surjective_of_isMax (h : ∀ x, IsMax x → ∃ y, f.pt y = x) : Surjective f.pt := fun _ => by_contra fun n =>
  (Point.exists_isMax_mem f.isClosedMap.isClosed_range.isOpen_compl n).elim fun x c => c.2.2 (h x c.2.1)

theorem dim_pt_le (y : Y.Point) : (f.pt y).dim ≤ y.dim := by
  induction y using WellFoundedGT.induction with | _ y ih =>
  by_contra! h
  obtain ⟨x, l, e⟩ := Point.exists_dim_eq h.le
  obtain ⟨z, a, rfl⟩ := f.exists_ge l
  have l : y < z := a.lt_of_ne (by rintro rfl; omega)
  exact ((ih z l).trans_lt (Point.dim_lt l)).ne e

theorem dim_le_of_surjective (h : Surjective f.pt) : X.dim ≤ Y.dim := dim_le_iff.2 (h.forall.2 fun y => (f.dim_pt_le y).trans y.dim_le)

omit [f.Linear] in
theorem exists_fibre_le (h : y ≤ z) : ∃ w, y ≤ w ∧ w ≤ z ∧ f.pt w = f.pt z ∧ y.dim + (f.pt z).dim ≤ w.dim + (f.pt y).dim := by
  induction y using WellFoundedGT.induction with | _ y ih =>
  obtain e | l := (f.pt_mono h).eq_or_lt
  · exact ⟨y, le_rfl, h, e, by rw [e]⟩
  obtain ⟨s, m, n⟩ := Variety.exists_form (I := (f.pt z).ideal) (J := (f.pt y).ideal) l.not_ge
  obtain ⟨u, a, b, m, _⟩ := Point.krull_one (f.form s) h ((f.mem_pt s.mem).1 m)
  have ne : f.pt y ≠ f.pt u := fun e => n (e ▸ (f.mem_pt s.mem).2 m)
  obtain ⟨w, c, d, e, _⟩ := ih u (a.lt_of_ne (ne_of_apply_ne _ ne)) b
  have := Point.dim_lt ((f.pt_mono a).lt_of_ne ne)
  exact ⟨w, a.trans c, d, e, by omega⟩

theorem exists_zero (s : Y.Form) (hs : Y.Ample s.deg) (h : (f.pt y).dim < y.dim) :
    ∃ z, y ≤ z ∧ f.pt z = f.pt y ∧ s.val ∈ z.ideal ∧ y.dim ≤ z.dim + 1 := by
  obtain ⟨z, ⟨l, m⟩, e⟩ : f.pt y ∈ f.pt '' (.Ici y \ s.chart) := by
    by_contra c
    obtain ⟨x, l, max, c⟩ := Point.exists_isMax_mem (f.isClosedMap _ (isClosed_Ici.sdiff s.isOpen_chart)).isOpen_compl c
    obtain ⟨z, a, rfl⟩ := f.exists_ge l
    obtain ⟨w, a, -, e, _⟩ := f.exists_fibre_le a
    obtain ⟨u, b, m, -⟩ := w.exists_zero s hs (by omega)
    exact c ⟨u, ⟨a.trans b, not_not.2 m⟩, max.eq_of_ge (e ▸ f.pt_mono b)⟩
  obtain ⟨w, a, b, c⟩ := Point.krull_one s l (not_not.1 m)
  exact ⟨w, a, (e ▸ f.pt_mono b).antisymm (f.pt_mono a), c⟩

theorem exists_dim_eq (h : f.pt y ≤ x) : ∃ z, y ≤ z ∧ f.pt z = x ∧ z.dim = x.dim := by
  obtain ⟨z, ⟨l, rfl⟩, max⟩ := exists_maximal_of_wellFoundedGT _ (f.exists_ge h)
  refine ⟨z, l, rfl, ((f.dim_pt_le z).eq_of_not_lt fun c => ?_).symm⟩
  obtain ⟨g, p, gen⟩ := Y.exists_polarises_generated
  obtain ⟨a, ha, n⟩ := gen z
  obtain ⟨w, b, e, m, -⟩ := f.exists_zero ⟨g, a, ha⟩ p.ample c
  exact n (max ⟨l.trans b, e⟩ b m)

theorem dim_pt_eq_iff : (f.pt y).dim = y.dim ↔ ∀ z, y ≤ z → f.pt z = f.pt y → z = y := by
  refine ⟨fun h z l e => (Point.eq_of_dim_le l (h ▸ e ▸ f.dim_pt_le z)).symm, fun h => ?_⟩
  obtain ⟨z, l, e, d⟩ := f.exists_dim_eq (y := y) le_rfl
  rw [← d, h z l e]

theorem dim_le_add (h : f.pt y ≤ x) (H : ∀ z, y ≤ z → f.pt z = x → z.dim ≤ x.dim + n) : y.dim ≤ (f.pt y).dim + n := by
  obtain ⟨z, l, rfl⟩ := f.exists_ge h
  obtain ⟨w, a, -, e, _⟩ := f.exists_fibre_le l
  have := H w a e
  omega

theorem eventually_dim_lt {Z : Set Y.Point} (hZ : IsClosed Z) (h : ∀ z ∈ Z, f.pt z = x → z.dim < x.dim + n) :
    ∀ᶠ x' in 𝓝 x, ∀ z ∈ Z, f.pt z = x' → z.dim < x'.dim + n := by
  induction n generalizing Z with
  | zero =>
    filter_upwards [(f.isClosedMap _ hZ).isOpen_compl.mem_nhds (x := x) fun ⟨z, m, e⟩ => (h z m e).not_ge (e ▸ f.dim_pt_le z)]
      with _ n z m e using (n ⟨z, m, e⟩).elim
  | succ n ih =>
    obtain ⟨t, e⟩ := exists_finset_generic (hZ.inter ((isClosed_Ici (a := x)).preimage f.continuous_pt))
    obtain ⟨g, hg⟩ := Y.exists_ample
    obtain ⟨m, ⟨s, d, -, av, -⟩, m0⟩ := ((hg.exists_chart t.finite_toSet isOpen_univ (by simp)).and (eventually_ne_atTop 0)).exists
    refine (ih (hZ.sdiff s.isOpen_chart) fun z hz p => ?_).mono ?_
    · obtain ⟨y, m, l⟩ := (e z).1 ⟨hz.1, p.ge⟩
      obtain ⟨a, b⟩ := (e y).2 ⟨y, m, le_rfl⟩
      have := h y a ((p ▸ f.pt_mono l).antisymm b)
      have := Point.dim_lt (l.lt_of_ne fun e => hz.2 (e ▸ av m))
      omega
    rintro _ H z hz rfl
    by_contra c
    obtain ⟨w, l, e, m, _⟩ := f.exists_zero (y := z) s (d ▸ hg.nsmul m0) (by omega)
    have := H w ⟨Point.mem_of_isClosed hZ hz l, not_not.2 m⟩ e
    omega

theorem exists_general_fibre (y : Y.Point) :
    ∃ s : X.Form, s.val ∉ (f.pt y).ideal ∧ ∀ z, y ≤ z → s.val ∉ (f.pt z).ideal → z.dim + (f.pt y).dim ≤ y.dim + (f.pt z).dim := by
  obtain ⟨U, h, o, m⟩ := eventually_nhds_iff.1 <| f.eventually_dim_lt (x := f.pt y) (n := y.dim - (f.pt y).dim + 1) (isClosed_Ici (a := y))
    fun z l _ => by have := Point.dim_anti l; omega
  obtain ⟨s, -, n, l⟩ := exists_chart o m
  exact ⟨s, n, fun z a b => by have := h _ (l b) z a rfl; have := f.dim_pt_le y; omega⟩

end RamanujanBound.Variety.Map
