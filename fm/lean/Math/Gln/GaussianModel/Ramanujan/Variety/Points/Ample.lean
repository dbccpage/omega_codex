import Gln.GaussianModel.Ramanujan.Variety.Points.Topology

noncomputable section
namespace RamanujanBound.Variety
open Filter Function
variable {k k' : Type} [CommRing k] [CommRing k'] {X : Variety k} {Y : Variety k'} {g h : X.G} {I : Ideal X.A} {x : X.Point}

instance (g : X.G) : X.Homog (.span (X.deg g : Set X.A)) := X.homog_span fun _ h => ⟨g, h⟩

theorem Point.mem_cone : g ∈ x.cone ↔ ∃ a ∈ X.deg g, a ∉ x.ideal := .rfl

theorem generated_iff : X.Generated g ↔ X.irr ≤ (Ideal.span (X.deg g : Set X.A)).radical := by
  simp [← zeros_eq_empty_iff, Set.eq_empty_iff_forall_notMem, Ideal.span_le, Set.not_subset, Generated, Point.mem_cone]

theorem Map.mem_cone (f : Map Y X) {y : Y.Point} (hg : g ∈ (f.pt y).cone) : f.deg g ∈ y.cone :=
  hg.elim fun _ ⟨m, n⟩ => ⟨_, f.map_mem m, (f.mem_pt m).not.1 n⟩

namespace Generated
theorem zero : X.Generated 0 := fun _ => zero_mem _
theorem add (hg : X.Generated g) (hh : X.Generated h) : X.Generated (g + h) := fun x => add_mem (hg x) (hh x)
theorem nsmul (hg : X.Generated g) (n : ℕ) : X.Generated (n • g) := fun x => nsmul_mem (hg x) n
theorem sum {ι : Type*} {t : Finset ι} {d : ι → X.G} (h : ∀ i ∈ t, X.Generated (d i)) : X.Generated (∑ i ∈ t, d i) := fun x => sum_mem fun i hi => h i hi x
theorem comap (hg : X.Generated g) (f : Map Y X) : Y.Generated (f.deg g) := fun _ => f.mem_cone (hg _)

theorem exists_forms (hg : X.Generated g) : ∃ (n : ℕ) (s : Fin n → X.A), (∀ i, s i ∈ X.deg g) ∧ X.irr ≤ (Ideal.span (.range s)).radical := by
  obtain ⟨n, s, e, h⟩ := exists_forms_of_closed (X := X) isClosed_univ (P := (·.deg = g)) fun x _ => (hg x).elim fun a h => ⟨⟨g, a, h.1⟩, h.2, rfl⟩
  exact ⟨n, fun i => (s i).val, fun i => e i ▸ (s i).mem, (irr_le_radical_span s).2 fun x => h x trivial⟩

theorem of_forms {ι : Type*} {s : ι → X.A} (hs : ∀ i, s i ∈ X.deg g) (h : X.irr ≤ (Ideal.span (.range s)).radical) : X.Generated g :=
  generated_iff.2 (h.trans (Ideal.radical_mono (Ideal.span_mono (Set.range_subset_iff.2 hs))))

theorem ample (hh : X.Generated h) (H : ∀ (x : X.Point) (g : X.G), ∃ n : ℕ, g + n • h ∈ x.cone) : X.Ample h := fun x g => by
  obtain ⟨n, hn⟩ := H x g
  refine eventually_atTop.2 ⟨n, fun m l => ?_⟩
  obtain ⟨m, rfl⟩ := exists_add_of_le l
  simpa [add_smul, add_assoc] using add_mem hn (hh.nsmul m x)

end Generated

namespace Ample

theorem eventually_generated (hh : X.Ample h) (g : X.G) : ∀ᶠ n : ℕ in atTop, X.Generated (g + n • h) := by
  suffices ∀ᶠ n : ℕ in atTop, ∀ x ∈ (.univ : Set X.Point), g + n • h ∈ x.cone from this.mono fun _ h x => h x trivial
  refine isCompact_univ.induction_on (by simp) (fun _ _ l h => h.mono fun _ h x m => h x (l m))
    (fun _ _ a b => (a.and b).mono fun _ h x m => m.elim (h.1 x) (h.2 x)) fun x _ => ?_
  obtain ⟨n, ⟨a, ha, na⟩, ⟨b, hb, nb⟩, ⟨c, hc, nc⟩, pos⟩ := ((hh x g).and ((hh x 0).and ((hh x h).and (eventually_gt_atTop 0)))).exists
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (((Form.isOpen_chart ⟨_, a, ha⟩).inter
    ((Form.isOpen_chart ⟨_, b, hb⟩).inter (Form.isOpen_chart ⟨_, c, hc⟩))).mem_nhds ⟨na, nb, nc⟩), eventually_atTop.2 ⟨n + n * n, fun m l y hy => ?_⟩⟩
  obtain ⟨m, rfl⟩ := exists_add_of_le l
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r ≤ n ∧ m = n * q + r := ⟨_, _, (Nat.mod_lt m pos).le, (Nat.div_add_mod m n).symm⟩
  obtain ⟨t, rfl⟩ := exists_add_of_le hr
  convert y.cone.add_mem ⟨a, ha, hy.1⟩ (add_mem (y.cone.nsmul_mem ⟨b, hb, hy.2.1⟩ (q + t)) (y.cone.nsmul_mem ⟨c, hc, hy.2.2⟩ r)) using 1
  module

theorem generated (hh : X.Ample h) : ∀ᶠ n : ℕ in atTop, X.Generated (n • h) := by simpa using hh.eventually_generated 0

theorem add_generated (hh : X.Ample h) (hg : X.Generated g) : X.Ample (h + g) :=
  fun x l => (hh x l).mono fun n m => by simpa [add_assoc] using add_mem m (hg.nsmul n x)

theorem add (hg : X.Ample g) (hh : X.Ample h) : X.Ample (g + h) :=
  fun x l => ((hg x l).and (hh x 0)).mono fun n m => by simpa [add_assoc] using add_mem m.1 m.2

theorem nsmul (hh : X.Ample h) {n : ℕ} (hn : n ≠ 0) : X.Ample (n • h) :=
  fun x g => ((tendsto_id.atTop_mul_const' (Nat.pos_of_ne_zero hn)).eventually (hh x g)).mono fun m h => by simpa [mul_smul] using h

theorem of_nsmul {n : ℕ} (hh : X.Ample (n • h)) (hn : n ≠ 0) : X.Ample h := fun x g => by
  filter_upwards [(Nat.tendsto_div_const_atTop hn).eventually (eventually_all.2 fun i : Fin n => hh x (g + i.1 • h))] with m H
  convert H ⟨m % n, Nat.mod_lt _ (by omega)⟩ using 1
  conv_lhs => rw [← Nat.div_add_mod m n]
  module

theorem eventually (hh : X.Ample h) (g : X.G) : ∀ᶠ n : ℕ in atTop, X.Ample (g + n • h) :=
  (hh.eventually_generated (g - h)).mono fun n H => by convert hh.add_generated H using 1; abel

theorem comap (hh : X.Ample h) (f : Map Y X) (hf : Surjective f.deg) : Y.Ample (f.deg h) :=
  fun y => hf.forall.2 fun g => (hh (f.pt y) g).mono fun n H => by simpa using f.mem_cone H

theorem exists_sub (hh : X.Ample h) (g : X.G) : ∃ a b, X.Ample a ∧ X.Generated a ∧ X.Ample b ∧ X.Generated b ∧ g = a - b := by
  obtain ⟨n, ⟨a, b⟩, c, d⟩ := (((hh.eventually g).and (hh.eventually_generated g)).and ((hh.eventually 0).and (hh.eventually_generated 0))).exists
  exact ⟨_, _, a, b, c, d, by simp⟩

theorem eventually_cut (hh : X.Ample h) [X.Homog I] (fg : I.FG) (g : X.G) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∉ X.zeros I, ∃ a ∈ X.deg (g + n • h), a ∈ I ∧ a ∉ x.ideal := by
  obtain ⟨_, s, rfl⟩ := exists_forms fg
  filter_upwards [eventually_all.2 fun i => hh.eventually_generated (g - (s i).deg)] with n H x hx
  obtain ⟨i, hi⟩ : ∃ i, (s i).val ∉ x.ideal := by simpa [Ideal.span_le, Set.range_subset_iff] using hx
  obtain ⟨a, ha, n⟩ := H i x
  exact ⟨_, X.mul_mem ha (s i).mem, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩), x.isPrime.mul_notMem n hi⟩

theorem avoid (hh : X.Ample h) [X.Homog I] {T : Set X.Point} (hT : T.Finite) (d : ∀ x ∈ T, x ∉ X.zeros I) (g : X.G) :
    ∀ᶠ n : ℕ in atTop, ∃ a ∈ X.deg (g + n • h), a ∈ I ∧ ∀ x ∈ T, a ∉ x.ideal := by
  classical
  lift T to Finset X.Point using hT
  induction T using Finset.strongInduction with | H T ih
  rcases T.eq_empty_or_nonempty with rfl | ne
  · exact .of_forall fun _ => ⟨0, by simp⟩
  obtain ⟨x, hx, min⟩ := T.exists_minimal ne
  obtain ⟨s, hs, ns⟩ := exists_form (I := I ⊓ X.vanishing (T.erase x)) (J := x.ideal) fun l => (x.isPrime.inf_le.1 l).elim (d x hx) fun l => by
    obtain ⟨y, m, l⟩ := (x.isPrime.inf_le' (s := T.erase x) (f := Point.ideal)).1 (by rwa [Finset.inf_eq_iInf])
    exact Finset.ne_of_mem_erase m (le_antisymm l (min (Finset.mem_of_mem_erase m) l))
  filter_upwards [ih _ (T.erase_ssubset hx) fun y m => d y (Finset.mem_of_mem_erase m), hh x (g - s.deg)] with n ⟨a, ha, aI, na⟩ ⟨b, hb, nb⟩
  by_cases c : a ∈ x.ideal
  · refine ⟨a + b * s.val, add_mem ha (X.mul_mem hb s.mem), add_mem aI (I.mul_mem_left _ hs.1), fun y m => ?_⟩
    rcases eq_or_ne y x with rfl | n
    · rw [Ideal.add_mem_iff_right _ c]; exact y.isPrime.mul_notMem nb ns
    · have m := Finset.mem_erase.2 ⟨n, m⟩
      rw [Ideal.add_mem_iff_left _ (y.ideal.mul_mem_left _ (mem_vanishing.1 hs.2 y m))]; exact na y m
  · exact ⟨a, ha, aI, fun y m => (eq_or_ne y x).elim (· ▸ c) fun n => na y (Finset.mem_erase.2 ⟨n, m⟩)⟩

theorem exists_chart (hh : X.Ample h) {T U : Set X.Point} (hT : T.Finite) (hU : IsOpen U) (l : T ⊆ U) :
    ∀ᶠ n : ℕ in atTop, ∃ s : X.Form, s.deg = n • h ∧ s.val ∈ X.irr ∧ T ⊆ s.chart ∧ s.chart ⊆ U := by
  filter_upwards [hh.avoid (I := X.vanishing Uᶜ ⊓ X.irr) hT (fun x m => by rw [zeros_inf, zeros_vanishing hU.isClosed_compl]; simpa using l m) 0]
    with n ⟨a, ha, m, H⟩
  exact ⟨⟨_, a, ha⟩, zero_add _, m.2, H, fun y hy => by_contra fun c => hy (mem_vanishing.1 m.1 y c)⟩

end Ample

theorem Polarises.nsmul (hh : X.Polarises h) {n : ℕ} (hn : n ≠ 0) : X.Polarises (n • h) :=
  ⟨hh.ample.nsmul hn, fun {m _} p ha => hh.irrelevant (n := m * n) (by positivity) (by rwa [mul_smul])⟩

theorem Polarises.of_nsmul {n : ℕ} (hh : X.Polarises (n • h)) (hn : n ≠ 0) : X.Polarises h :=
  ⟨hh.ample.of_nsmul hn, fun p ha => Ideal.mem_radical_of_pow_mem (m := n) (hh.irrelevant p (by rw [smul_comm]; exact X.pow_mem ha n))⟩

theorem Polarises.mem_radical (hh : X.Polarises h) {a : X.A} (ha : a ∈ X.deg h) : a ∈ X.irr.radical := hh.irrelevant one_pos (by simpa)

theorem Polarises.radical_span (hh : X.Polarises h) (hg : X.Generated h) : (Ideal.span (X.deg h : Set X.A)).radical = X.irr.radical :=
  (Ideal.radical_le_radical_iff.2 (Ideal.span_le.2 fun _ => hh.mem_radical)).antisymm (Ideal.radical_le_radical_iff.2 (generated_iff.1 hg))

variable (X) in
theorem exists_ample [X.Projective] : ∃ h, X.Ample h := Projective.exists_polarises.imp fun _ h => h.ample

variable (X) in
theorem exists_polarises_generated [X.Projective] : ∃ h, X.Polarises h ∧ X.Generated h := by
  obtain ⟨h, hh⟩ := Projective.exists_polarises (X := X)
  obtain ⟨n, g, ne⟩ := (hh.ample.generated.and (eventually_ne_atTop 0)).exists
  exact ⟨_, hh.nsmul ne, g⟩

end RamanujanBound.Variety
