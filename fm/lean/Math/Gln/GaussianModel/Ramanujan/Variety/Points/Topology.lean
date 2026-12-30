import Gln.GaussianModel.Ramanujan.Variety.Grading

noncomputable section
namespace RamanujanBound.Variety
open Topology TopologicalSpace
variable {k k' k'' : Type} [CommRing k] [CommRing k'] [CommRing k''] {X : Variety k} {Y : Variety k'} {W : Variety k''}
  {I J : Ideal X.A} {x y : X.Point} {S Z U : Set X.Point}

@[gcongr] theorem zeros_anti (h : I ≤ J) : X.zeros J ⊆ X.zeros I := fun _ hx => h.trans hx
@[simp] theorem zeros_bot : X.zeros ⊥ = .univ := by ext; simp
@[simp] theorem zeros_top : X.zeros ⊤ = ∅ := by ext x; simp [x.isPrime.ne_top]
@[simp] theorem zeros_irr : X.zeros X.irr = ∅ := by ext x; simp [x.relevant]
theorem zeros_sup : X.zeros (I ⊔ J) = X.zeros I ∩ X.zeros J := by ext; simp
theorem zeros_iSup {ι : Sort*} (I : ι → Ideal X.A) : X.zeros (⨆ i, I i) = ⋂ i, X.zeros (I i) := by ext; simp
theorem zeros_mul : X.zeros (I * J) = X.zeros I ∪ X.zeros J := Set.ext fun x => x.isPrime.mul_le
theorem zeros_inf : X.zeros (I ⊓ J) = X.zeros I ∪ X.zeros J := Set.ext fun x => x.isPrime.inf_le
@[simp] theorem zeros_radical : X.zeros I.radical = X.zeros I := Set.ext fun x => x.isPrime.radical_le_iff
theorem zeros_pow {n : ℕ} (h : n ≠ 0) : X.zeros (I ^ n) = X.zeros I := Set.ext fun _ => Ideal.IsPrime.pow_le_iff h
theorem zeros_ideal (x : X.Point) : X.zeros x.ideal = .Ici x := rfl
theorem mem_zeros_of_le (h : x ∈ X.zeros I) (l : x ≤ y) : y ∈ X.zeros I := le_trans (α := Ideal X.A) h l

theorem continuous_toSpec : Continuous (Point.toSpec (X := X)) := continuous_induced_dom
theorem isClosed_zeros (I : Ideal X.A) : IsClosed (X.zeros I) := (PrimeSpectrum.isClosed_zeroLocus (I : Set X.A)).preimage continuous_toSpec

def Form.chart (s : X.Form) : Set X.Point := {x | s.val ∉ x.ideal}

@[simp] theorem Form.mem_chart {s : X.Form} : x ∈ s.chart ↔ s.val ∉ x.ideal := .rfl
theorem Form.chart_eq (s : X.Form) : s.chart = (X.zeros (.span {s.val}))ᶜ := by ext; simp
theorem Form.isOpen_chart (s : X.Form) : IsOpen s.chart := s.chart_eq ▸ (isClosed_zeros _).isOpen_compl
theorem Form.chart_mul (s t : X.Form) : (s * t).chart = s.chart ∩ t.chart := by ext x; simp [x.isPrime.mul_mem_iff_mem_or_mem]

theorem Point.exists_form (x : X.Point) : ∃ s : X.Form, s.val ∈ X.irr ∧ s.val ∉ x.ideal := Variety.exists_form x.relevant

def vanishing (X : Variety k) (S : Set X.Point) : Ideal X.A := ⨅ x ∈ S, x.ideal

instance : X.Homog (X.vanishing S) := by unfold vanishing; infer_instance
@[simp] theorem mem_vanishing {a : X.A} : a ∈ X.vanishing S ↔ ∀ x ∈ S, a ∈ x.ideal := by simp [vanishing]
theorem le_vanishing : I ≤ X.vanishing S ↔ S ⊆ X.zeros I := le_iInf₂_iff
theorem isRadical_vanishing : (X.vanishing S).IsRadical := fun _ ⟨n, h⟩ => mem_vanishing.2 fun x hx => x.isPrime.mem_of_pow_mem n (mem_vanishing.1 h x hx)

theorem zeros_vanishing (h : IsClosed Z) : X.zeros (X.vanishing Z) = Z := by
  obtain ⟨C, hC, rfl⟩ := isClosed_induced_iff.1 h
  obtain ⟨I, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal C).1 hC
  exact (zeros_anti (I := I) (le_vanishing.2 fun _ h => h)).antisymm (le_vanishing.1 le_rfl)

theorem closure_eq_zeros (S : Set X.Point) : closure S = X.zeros (X.vanishing S) :=
  (closure_minimal (le_vanishing.1 le_rfl) (isClosed_zeros _)).antisymm <|
    (zeros_anti (le_vanishing.2 (subset_closure.trans (le_vanishing.1 le_rfl)))).trans (zeros_vanishing isClosed_closure).le

theorem isClosed_iff_zeros : IsClosed Z ↔ ∃ I, X.Homog I ∧ X.zeros I = Z :=
  ⟨fun h => ⟨_, inferInstance, zeros_vanishing h⟩, fun ⟨I, _, e⟩ => e ▸ isClosed_zeros I⟩

theorem exists_chart (h : IsOpen U) (hx : x ∈ U) : ∃ s : X.Form, s.val ∈ X.irr ∧ s.val ∉ x.ideal ∧ s.chart ⊆ U := by
  have e := zeros_vanishing h.isClosed_compl
  obtain ⟨s, hs, n⟩ := exists_form (I := X.vanishing Uᶜ ⊓ X.irr) (J := x.ideal) fun l =>
    (x.isPrime.inf_le.1 l).elim (fun l => e.le l hx) x.relevant
  exact ⟨s, hs.2, n, fun y hy => by_contra fun c => hy (mem_vanishing.1 hs.1 y c)⟩

theorem zeros_subset_iff [X.Homog I] : X.zeros I ⊆ X.zeros J ↔ J * X.irr ≤ I.radical := by
  refine ⟨fun h => ?_, fun h x hx => (x.isPrime.mul_le.1 (h.trans (x.isPrime.radical_le_iff.2 hx))).resolve_right x.relevant⟩
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun P ⟨l, p⟩ => p.mul_le.2 (or_iff_not_imp_right.2 fun n => ?_)
  exact le_trans (α := Ideal X.A) (h (a := .of P n) (le_core.2 l)) core_le

theorem zeros_eq_empty_iff [X.Homog I] : X.zeros I = ∅ ↔ X.irr ≤ I.radical := by simpa using zeros_subset_iff (I := I) (J := ⊤)

theorem irr_le_radical_span {ι : Type*} (s : ι → X.Form) :
    X.irr ≤ (Ideal.span (.range fun i => (s i).val)).radical ↔ ∀ x : X.Point, ∃ i, (s i).val ∉ x.ideal := by
  simp [← zeros_eq_empty_iff, Set.eq_empty_iff_forall_notMem, Ideal.span_le, Set.range_subset_iff]

theorem Point.closure_singleton (x : X.Point) : closure {x} = .Ici x := by simp [closure_eq_zeros, vanishing, zeros_ideal]
theorem Point.le_iff_specializes : x ≤ y ↔ x ⤳ y := by rw [specializes_iff_mem_closure, x.closure_singleton]; rfl
theorem Point.mem_of_isClosed (h : IsClosed Z) (hx : x ∈ Z) (l : x ≤ y) : y ∈ Z := (le_iff_specializes.1 l).mem_closed h hx
theorem Point.mem_of_isOpen (h : IsOpen U) (hy : y ∈ U) (l : x ≤ y) : x ∈ U := (le_iff_specializes.1 l).mem_open h hy
instance : ClosedIciTopology X.Point := ⟨fun x => isClosed_zeros x.ideal⟩

instance : T0Space X.Point := ⟨fun _ _ h => le_antisymm (Point.le_iff_specializes.2 h.specializes) (Point.le_iff_specializes.2 h.specializes')⟩

instance : QuasiSober X.Point := by
  refine ⟨fun {S} i c => ?_⟩
  obtain ⟨x, hx⟩ := i.1
  have l : X.vanishing S ≤ x.ideal := le_vanishing.1 le_rfl hx
  have : (X.vanishing S).IsPrime := isPrime_of_forms (ne_top_of_le_ne_top x.isPrime.ne_top l) fun s t h => by
    simp only [mem_vanishing] at h ⊢
    by_contra! n
    obtain ⟨y, hy, a, b⟩ := i.2 _ _ s.isOpen_chart t.isOpen_chart n.1 n.2
    exact y.isPrime.mul_notMem a b (h y hy)
  exact ⟨⟨X.vanishing S, fun h => x.relevant (h.trans l)⟩, (Point.closure_singleton _).trans (zeros_vanishing c)⟩

theorem isCompact_compl_zeros (h : I.FG) : IsCompact (X.zeros I)ᶜ := by
  classical
  have chart (s : X.Form) (hs : s.val ∈ X.irr) : IsCompact s.chart := by
    refine isCompact_of_finite_subcover fun {ι} U o c => ?_
    have e (i) := zeros_vanishing (o i).isClosed_compl
    have := (zeros_subset_iff (I := ⨆ i, X.vanishing (U i)ᶜ) (J := .span {s.val})).1 fun x hx => by
      simp only [zeros_iSup, e, Set.mem_iInter] at hx
      by_contra n
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (c (a := x) (by simpa using n))
      exact hx i hi
    obtain ⟨n, hn⟩ := this (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hs)
    obtain ⟨t, ht⟩ := Submodule.exists_finset_of_mem_iSup _ hn
    refine ⟨t, fun x hx => by_contra fun m => x.isPrime.mul_notMem hx hx (x.isPrime.mem_of_pow_mem n ?_)⟩
    exact iSup₂_le (a := x.ideal) (fun i hi => (e i).ge fun u => m (Set.mem_iUnion₂.2 ⟨i, hi, u⟩)) ht
  obtain ⟨t, rfl⟩ := h
  obtain ⟨n, s, hs⟩ := exists_forms X.irr_fg
  convert t.isCompact_biUnion fun a _ => (X.O.degrees a).isCompact_biUnion fun g _ => isCompact_iUnion fun i =>
    chart (⟨g, _, X.O.proj_mem g a⟩ * s i) (Ideal.mul_mem_left _ _ (hs.le (Ideal.subset_span ⟨i, rfl⟩)))
  ext x
  obtain ⟨i, hi⟩ := (irr_le_radical_span s).1 (hs.ge.trans Ideal.le_radical) x
  simp only [Set.mem_compl_iff, mem_zeros, Ideal.span_le, Set.not_subset, Set.mem_iUnion, Form.chart_mul]
  refine ⟨fun ⟨a, m, n⟩ => ?_, fun ⟨a, m, g, _, _, n, _⟩ => ⟨a, m, fun h => n (X.O.proj_mem_of_mem (S := x.ideal) h g)⟩⟩
  obtain ⟨g, hg⟩ := not_forall.1 (mt (X.O.mem_of_proj_mem (S := x.ideal)) n)
  exact ⟨a, m, g, X.O.mem_degrees.2 fun e => hg (e ▸ zero_mem _), i, hg, hi⟩

theorem Form.isCompact_chart (s : X.Form) : IsCompact s.chart := s.chart_eq ▸ isCompact_compl_zeros (Submodule.fg_span_singleton _)

instance : CompactSpace X.Point := ⟨by simpa using isCompact_compl_zeros X.irr_fg⟩
instance [IsNoetherianRing X.A] : NoetherianSpace X.Point := (IsInducing.induced Point.toSpec).noetherianSpace
instance [IsNoetherianRing X.A] : WellFoundedGT X.Point := StrictMono.wellFoundedGT (f := Point.ideal) fun _ _ h => h

theorem exists_minimalPrimes_le [X.Homog I] (hx : x ∈ X.zeros I) : ∃ y ≤ x, y.ideal ∈ I.minimalPrimes := by
  obtain ⟨P, hP, l⟩ := Ideal.exists_minimalPrimes_le (J := x.ideal) hx
  have := hP.1.1
  have e : X.core P = P := core_le.antisymm (hP.2 ⟨inferInstance, le_core.2 hP.1.2⟩ core_le)
  exact ⟨.of P fun h => x.relevant (h.trans l), core_le.trans l, by rwa [Point.of_ideal, e]⟩

theorem minimal_zeros_iff [X.Homog I] : Minimal (· ∈ X.zeros I) x ↔ x.ideal ∈ I.minimalPrimes := by
  refine ⟨fun h => ?_, fun h => ⟨h.1.2, fun y hy l => h.2 ⟨y.isPrime, hy⟩ l⟩⟩
  obtain ⟨y, l, hy⟩ := exists_minimalPrimes_le h.1
  rwa [← h.eq_of_le hy.1.2 l]

theorem exists_minimal_le (h : IsClosed Z) (hx : x ∈ Z) : ∃ y ≤ x, Minimal (· ∈ Z) y := by
  obtain ⟨I, _, rfl⟩ := isClosed_iff_zeros.1 h
  simpa only [minimal_zeros_iff] using exists_minimalPrimes_le hx

theorem finite_minimal [IsNoetherianRing X.A] (h : IsClosed Z) : {x | Minimal (· ∈ Z) x}.Finite := by
  obtain ⟨I, _, rfl⟩ := isClosed_iff_zeros.1 h
  simp only [minimal_zeros_iff]
  exact (Ideal.finite_minimalPrimes_of_isNoetherianRing _ I).preimage (f := Point.ideal) fun _ _ _ _ => Point.ext

theorem exists_finset_generic [IsNoetherianRing X.A] (h : IsClosed Z) : ∃ t : Finset X.Point, ∀ y, y ∈ Z ↔ ∃ x ∈ t, x ≤ y :=
  ⟨(finite_minimal h).toFinset, fun _ => ⟨fun m => (exists_minimal_le h m).imp fun _ e => ⟨by simpa using e.2, e.1⟩,
    fun ⟨_, m, l⟩ => Point.mem_of_isClosed h ((finite_minimal h).mem_toFinset.1 m).1 l⟩⟩

theorem exists_forms_of_closed (hZ : IsClosed Z) {P : X.Form → Prop} (h : ∀ x ∈ Z, ∃ s : X.Form, s.val ∉ x.ideal ∧ P s) :
    ∃ (n : ℕ) (s : Fin n → X.Form), (∀ i, P (s i)) ∧ ∀ x ∈ Z, ∃ i, (s i).val ∉ x.ideal := by
  obtain ⟨t, ht⟩ := hZ.isCompact.elim_finite_subcover (fun s : Subtype P => s.1.chart) (fun s => s.1.isOpen_chart) fun x hx =>
    (h x hx).elim fun s e => Set.mem_iUnion.2 ⟨⟨s, e.2⟩, e.1⟩
  refine ⟨_, fun i => (t.equivFin.symm i).1.1, fun i => (t.equivFin.symm i).1.2, fun x hx => ?_⟩
  obtain ⟨s, m, n⟩ := Set.mem_iUnion₂.1 (ht hx)
  exact ⟨t.equivFin ⟨s, m⟩, by simpa using n⟩

theorem exists_ideal_of_closed (hZ : IsClosed Z) (h : ∀ x ∈ Z, ∃ s : X.Form, s.val ∉ x.ideal ∧ s.val ∈ J) :
    ∃ I ≤ J, X.Homog I ∧ I.FG ∧ Disjoint Z (X.zeros I) := by
  obtain ⟨n, s, m, c⟩ := exists_forms_of_closed hZ h
  exact ⟨.span (.range fun i => (s i).val), Ideal.span_le.2 (Set.range_subset_iff.2 m), inferInstance, Submodule.fg_span (Set.finite_range _),
    Set.disjoint_left.2 fun x hx l => (c x hx).elim fun i n => n (l (Ideal.subset_span ⟨i, rfl⟩))⟩

theorem Point.ext_forms (h : ∀ s : X.Form, s.val ∈ x.ideal ↔ s.val ∈ y.ideal) : x = y :=
  Point.ext (le_antisymm (le_of_forms fun s => (h s).1) (le_of_forms fun s => (h s).2))

namespace Map
variable (f : Map Y X)

theorem preimage_chart (s : X.Form) : f.pt ⁻¹' s.chart = (f.form s).chart := Set.ext fun _ => (f.mem_pt s.mem).not

theorem continuous_pt : Continuous f.pt := continuous_iff_isClosed.2 fun Z h => by
  obtain ⟨I, _, rfl⟩ := isClosed_iff_zeros.1 h
  exact f.zeros_map (I := I) ▸ isClosed_zeros _

@[simp] theorem pt_id (x : X.Point) : (Map.id X).pt x = x := Point.ext (core_eq (I := x.ideal))

@[simp] theorem pt_comp (g : Map W Y) (w : W.Point) : (f.comp g).pt w = f.pt (g.pt w) :=
  Point.ext_forms fun s => by rw [mem_pt _ s.mem, mem_pt _ s.mem, mem_pt _ (f.map_mem s.mem)]; rfl

end Map

end RamanujanBound.Variety
