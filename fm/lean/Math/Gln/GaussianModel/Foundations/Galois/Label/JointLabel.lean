import Gln.GaussianModel.Foundations.Galois.Label.IndependentProducts
import Gln.GaussianModel.Foundations.Galois.Label.Extension

noncomputable section
namespace GaussianFoundations.Galois.Label
open Lin.Sub MeasureTheory Filter Topology Set
variable {L L' : Lin} {ι : Type} [Finite ι] {T U U' G : Type*} [MeasurableSpace T] [MeasurableSpace U] [MeasurableSpace U'] [MeasurableSpace G]

section
variable [Ranked L] [Ranked L'] {u : Label L T} {v : Label L U} {X : L.Sub ι}

protected def Commute (u : Label L T) (v : Label L U) : Prop := v.In u.Inv

theorem Commute.symm (c : u.Commute v) : v.Commute u := u.in_of_measurable fun V h => inv_iff.2 fun W k => by
  simpa [(v.isCompl k).sup_eq_top, inf_comm] using ((c W V h).sup_inf h (c Wᶜ V h)).le

theorem Commute.refl (u : Label L T) : u.Commute u := u.in_inv
theorem Commute.map_right (c : u.Commute v) {f : U → U'} {m} : u.Commute (v.map f m) := In.map c
theorem Commute.map_left (c : u.Commute v) {f : T → U'} {m} : (u.map f m).Commute v := c.symm.map_right.symm
@[simp] theorem commute_map {f : T → U} {g : T → U'} {m k} : (u.map f m).Commute (u.map g k) := (Commute.refl u).map_left.map_right
@[simp] theorem commute_image (φ : Emb L L') : (u.image φ).Commute (v.image φ) ↔ u.Commute v := forall_congr' fun _ => inv_image φ

theorem inv_of_coordinates {w : Label L (T × U)} (h : (w.map Prod.fst).Inv X) (k : (w.map Prod.snd).Inv X) : w.Inv X := by
  refine fun _ => measurable_induction (P := (w.Cuts · X)) prod_generate ?_ (by simp [cuts_iff]) (fun _ _ => .compl) (fun _ _ => .union)
    fun W V k h e q => (cuts_iff h).2 <| ge_of_tendsto' ((tendsto_const_nhds.inf_nhds (tendsto_powSub (w.tendsto k h e))).sup_nhds
      (tendsto_const_nhds.inf_nhds (tendsto_powSub (w.tendsto_compl k h e)))) fun n => (cuts_iff (k n)).1 (q n)
  rintro _ (⟨V, m : MeasurableSet V, rfl⟩ | ⟨V, m : MeasurableSet V, rfl⟩)
  exacts [by simpa [Cuts, m] using h V m, by simpa [Cuts, m] using k V m]

variable [Complete L]

section
variable [TopologicalSpace T] [CompactSpace T] [TopologicalSpace.PseudoMetrizableSpace T] [BorelSpace T]
  [TopologicalSpace U] [CompactSpace U] [TopologicalSpace.PseudoMetrizableSpace U] [BorelSpace U]

theorem Commute.exists_joint (c : u.Commute v) : ∃ w : Label L (T × U), w.map Prod.fst = u ∧ w.map Prod.snd = v := by
  let set (f : SimpleFunc T (Set U)) : Set (T × U) := {p | p.2 ∈ f p.1}
  let 𝒜 := set '' {f | ∀ t, MeasurableSet (f t)}
  obtain ⟨e, E⟩ : ∃ e : Set (T × U) → L.Sub Unit, ∀ f, e (set f) = u.sum (f.map v) :=
    ⟨Function.extend set (fun f => u.sum (f.map v)) ⊥, Function.Injective.extend_apply (fun f g h => by ext t s; exact Set.ext_iff.1 h (t, s)) _ _⟩
  have a : IsSetAlgebra 𝒜 := ⟨⟨.const T ∅, fun _ => .empty, rfl⟩, by rintro _ ⟨f, m, rfl⟩; exact ⟨f.map compl, fun t => (m t).compl, rfl⟩,
    by rintro _ _ ⟨f, m, rfl⟩ ⟨g, k, rfl⟩; exact ⟨f ⊔ g, fun t => (m t).union (k t), rfl⟩⟩
  have union : ∀ V ∈ 𝒜, ∀ W ∈ 𝒜, e (V ∪ W) = e V ⊔ e W := by
    rintro _ ⟨f, m, rfl⟩ _ ⟨g, k, rfl⟩
    rw [show set f ∪ set g = set (f ⊔ g) from rfl, E, E, E, ← u.sum_sup (fun _ => c _) fun _ => c _]
    exact congrArg _ (SimpleFunc.ext fun t => v.union (m t) (k t))
  have inter : ∀ V ∈ 𝒜, ∀ W ∈ 𝒜, e (V ∩ W) = e V ⊓ e W := by
    rintro _ ⟨f, m, rfl⟩ _ ⟨g, k, rfl⟩
    rw [show set f ∩ set g = set (f ⊓ g) from rfl, E, E, E, ← u.sum_inf (fun _ => c _) fun _ => c _]
    exact congrArg _ (SimpleFunc.ext fun t => v.inter (m t) (k t))
  have box {V W} (h : MeasurableSet V) (k : MeasurableSet W) : V ×ˢ W ∈ 𝒜 ∧ e (V ×ˢ W) = u V ⊓ v W := by
    rw [show V ×ˢ W = set (.piecewise V h (.const T W) (.const T ∅)) by ext p; by_cases q : p.1 ∈ V <;> simp [set, q],
      E, inf_comm, ← pow_unit (u V), ← u.sum_piecewise h]
    refine ⟨⟨_, fun t => ?_, rfl⟩, congrArg _ (SimpleFunc.ext fun t => ?_)⟩ <;> by_cases q : t ∈ V <;> simp [q, k]
  have bot : e ∅ = ⊥ := by simpa using (box .empty .empty).2
  have parts f : set f = ⋃ b ∈ f.range, (f ⁻¹' {b}) ×ˢ b := by ext; simp [set]; grind
  have gen : (inferInstance : MeasurableSpace (T × U)) = .generateFrom 𝒜 := by
    refine le_antisymm (generateFrom_prod.ge.trans (MeasurableSpace.generateFrom_mono (image2_subset_iff.2 fun _ h _ k => (box h k).1)))
      (MeasurableSpace.generateFrom_le (forall_mem_image.2 fun f m => ?_))
    exact parts f ▸ Finset.measurableSet_biUnion _ (SimpleFunc.forall_mem_range.2 fun t => (f.measurableSet_fiber _).prod (m t))
  obtain ⟨w, h⟩ := exists_of_compact a gen e union inter bot (by simpa using (box .univ .univ).2) <| forall_mem_image.2 fun f m => by
    rw [parts, ← Finset.sup_set_eq_biUnion]
    refine (Finset.sup_induction (s := f.range) (f := fun b : Set U => (f ⁻¹' {b}) ×ˢ b)
      (p := fun V => V ∈ 𝒜 ∧ ∀ ε > 0, ∃ C ∈ 𝒜, IsClosed C ∧ C ⊆ V ∧ exc (e V) (e C) ≤ ε)
      ⟨a.empty_mem, fun ε p => ⟨∅, a.empty_mem, by simp [p.le]⟩⟩ (fun V h W k => ⟨a.union_mem h.1 k.1, fun ε p => ?_⟩)
      (SimpleFunc.forall_mem_range.2 fun t => ⟨(box (f.measurableSet_fiber _) (m t)).1, fun ε p => ?_⟩)).2
    · obtain ⟨C, c, cl, s, l⟩ := h.2 _ (half_pos p); obtain ⟨C', c', cl', s', l'⟩ := k.2 _ (half_pos p)
      refine ⟨_, a.union_mem c c', cl.union cl', union_subset_union s s', ?_⟩
      grw [show e (V ⊔ W) = _ from union _ h.1 _ k.1, union _ c _ c', excess_sup_sup]; linarith
    · have h := f.measurableSet_fiber (f t)
      obtain ⟨C, s, cl, l⟩ := h.exists_isClosed_sdiff_lt (μ := u.law) (by simp) (ε := .ofReal (ε / 2)) (by simpa)
      obtain ⟨C', s', cl', l'⟩ := (m t).exists_isClosed_sdiff_lt (μ := v.law) (by simp) (ε := .ofReal (ε / 2)) (by simpa)
      have b := box cl.measurableSet cl'.measurableSet
      refine ⟨_, b.1, cl.prod cl', Set.prod_mono s s', ?_⟩
      grw [b.2, (box h (m t)).2, excess_inf_inf, excess_le_dist₂, excess_le_dist₂, u.dist_eq h cl.measurableSet, v.dist_eq (m t) cl'.measurableSet,
        symmDiff_of_ge s, symmDiff_of_ge s', Measure.real, Measure.real]
      linarith [ENNReal.toReal_lt_of_lt_ofReal l, ENNReal.toReal_lt_of_lt_ofReal l']
  refine ⟨w, ext fun V m => ?_, ext fun V m => ?_⟩
  · simpa [m, prod_univ] using (h _ (box m .univ).1).trans (box m .univ).2
  · simpa [m, univ_prod] using (h _ (box .univ m).1).trans (box .univ m).2

end

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] [SecondCountableTopology G] {a b c : Label L G} {P : Class L}

open Classical in
instance instMul : Mul (Label L G) :=
  ⟨fun a b => if h : ∃ w : Label L (G × G), w.map Prod.fst = a ∧ w.map Prod.snd = b then h.choose.map fun p => p.1 * p.2 else a⟩

instance instInv : _root_.Inv (Label L G) := ⟨fun a => a.map (·⁻¹)⟩

set_option linter.unusedSectionVars false

@[simp] theorem map_mul_map {f g : T → G} {m k} : u.map f m * u.map g k = u.map (fun t => f t * g t) (m.mul k) := by
  have h : ∃ w : Label L (G × G), w.map Prod.fst = u.map f m ∧ w.map Prod.snd = u.map g k := ⟨u.map fun t => (f t, g t), by simp⟩
  refine (dite_eq_left h).trans ?_
  rw [show h.choose = u.map fun t => (f t, g t) from ext_prod (by simp [h.choose_spec]) (by simp [h.choose_spec]), map_map]

@[simp] theorem inv_map {f : T → G} {m} : (u.map f m)⁻¹ = u.map (fun t => (f t)⁻¹) m.inv := u.map_map

theorem In.mul (h : a.In P) (k : b.In P) (c : P.Closed) : (a * b).In P := by
  classical
  change In (dite ..) P
  split_ifs with e
  exacts [(in_of_coordinates c (by rwa [e.choose_spec.1]) (by rwa [e.choose_spec.2])).map, h]

theorem In.inv (h : a.In P) : a⁻¹.In P := h.map
theorem Commute.mul_right (h : u.Commute a) (k : u.Commute b) : u.Commute (a * b) := In.mul h k u.closed_inv
theorem Commute.mul_left (h : a.Commute u) (k : b.Commute u) : (a * b).Commute u := (h.symm.mul_right k.symm).symm
theorem Commute.inv_right (h : u.Commute a) : u.Commute a⁻¹ := h.map_right
theorem Commute.inv_left (h : a.Commute u) : a⁻¹.Commute u := h.map_left
@[simp] theorem image_inv (φ : Emb L L') : a⁻¹.image φ = (a.image φ)⁻¹ := a.image_map φ

variable [CompactSpace G]

theorem isMul_iff : IsMul a b c ↔ a.Commute b ∧ a * b = c := by
  refine ⟨by rintro ⟨w, rfl, rfl, rfl⟩; simp, ?_⟩
  rintro ⟨h, rfl⟩; obtain ⟨w, rfl, rfl⟩ := h.exists_joint; exact ⟨w, by simp⟩

theorem mul_of_not (h : ¬a.Commute b) : a * b = a := dite_eq_right (by rintro ⟨w, rfl, rfl⟩; simp at h)

@[simp] theorem image_mul [Complete L'] (φ : Emb L L') : (a * b).image φ = a.image φ * b.image φ := by
  by_cases h : a.Commute b
  · obtain ⟨w, rfl, rfl⟩ := h.exists_joint; simp [image_map]
  · rw [mul_of_not h, mul_of_not (by simpa)]

theorem inv_mul (h : a.Inv X) (k : b.Inv X) : (a * b).Inv X := by
  by_cases c : a.Commute b
  · obtain ⟨w, rfl, rfl⟩ := c.exists_joint; rw [map_mul_map]; exact w.inv_le_map (inv_of_coordinates h k)
  · rwa [mul_of_not c]

theorem Commute.joint {w : Label L (U × U')} (h : u.Commute (w.map Prod.fst)) (k : u.Commute (w.map Prod.snd)) : u.Commute w :=
  in_of_coordinates u.closed_inv h k

theorem Commute.mul_assoc (h : a.Commute b) (k : a.Commute c) (l : b.Commute c) : a * b * c = a * (b * c) := by
  obtain ⟨w, rfl, rfl⟩ := l.exists_joint; obtain ⟨w, rfl, rfl⟩ := (h.joint k).exists_joint
  simp [_root_.mul_assoc]

theorem exists_joint₄ {d : Label L G} (ab : a.Commute b) (ac : a.Commute c) (ad : a.Commute d) (bc : b.Commute c) (bd : b.Commute d)
    (cd : c.Commute d) : ∃ w : Label L (G × G × G × G), w.map (·.1) = a ∧ w.map (·.2.1) = b ∧ w.map (·.2.2.1) = c ∧ w.map (·.2.2.2) = d := by
  obtain ⟨w, rfl, rfl⟩ := cd.exists_joint; obtain ⟨w, rfl, rfl⟩ := (bc.joint bd).exists_joint
  obtain ⟨w, rfl, rfl⟩ := (ab.joint (ac.joint ad)).exists_joint
  exact ⟨w, by simp⟩

theorem Commute.inv_mul_cancel_left (h : a.Commute b) : a⁻¹ * (a * b) = b := by obtain ⟨w, rfl, rfl⟩ := h.exists_joint; simp
theorem Commute.mul_inv_cancel_left (h : a.Commute b) : a * (a⁻¹ * b) = b := by obtain ⟨w, rfl, rfl⟩ := h.exists_joint; simp
theorem Commute.mul_inv_cancel_right (h : a.Commute b) : a * b * b⁻¹ = a := by obtain ⟨w, rfl, rfl⟩ := h.exists_joint; simp
theorem Commute.inv_mul_cancel_right (h : a.Commute b) : a * b⁻¹ * b = a := by obtain ⟨w, rfl, rfl⟩ := h.exists_joint; simp

end

theorem In.commute [Tensor L] {u : Label L T} {v : Label L U} {S S' : Set Site} (h : u.In (On S)) (k : v.In (On S')) (d : Disjoint S S') :
    u.Commute v := fun V => inv_of_indep fun W => On.indep (k V) (h W) d.symm

end GaussianFoundations.Galois.Label
