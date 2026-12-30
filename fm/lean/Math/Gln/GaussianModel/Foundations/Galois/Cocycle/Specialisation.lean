import Gln.GaussianModel.Foundations.Galois.Label.JointLabel
import Gln.GaussianModel.Foundations.Galois.Roots.Specialisation

noncomputable section
namespace GaussianFoundations.Galois.Label
open Lin.Sub MeasureTheory Filter Topology Set
variable {L : Lin} [Tensor L] {T U G : Type} [MeasurableSpace T] [MeasurableSpace U] [MeasurableSpace G] {u : Label L T} {Y : L.Sub Unit}
  {R S : Set Site} {π : Equiv.Perm Site}

theorem exists_measure (h : u.Inv Y) : ∃ ν : Measure T, IsFiniteMeasure ν ∧ ∀ V, MeasurableSet V → ν.real V = rk (u V ⊓ Y) := by
  have a : IsSetRing {V : Set T | MeasurableSet V} := ⟨.empty, fun _ _ => .union, fun _ _ => .diff⟩
  let c := a.addContent_of_union (fun V => ENNReal.ofReal (rk (u V ⊓ Y))) (by simp) fun {V W} v w d => by
    have := (h V v).inf_union v w d
    simp only [pow_unit, inf_comm Y] at this
    rw [← ENNReal.ofReal_add (by simp) (by simp), ← rk_sup_add_inf, ← inf_inf_distrib_right, ← u.inter v w]; simp [d.inter_eq, this]
  have z ⦃V : ℕ → Set T⦄ (v : ∀ n, MeasurableSet (V n)) (anti : Antitone V) (em : ⋂ n, V n = ∅) : Tendsto (fun n => c (V n)) atTop (𝓝 0) := by
    have := u.tendsto v .empty fun t => let ⟨n, h⟩ := iInter_eq_empty_iff.1 em t; (eventually_ge_atTop n).mono fun m l => iff_false_intro (h ∘ (anti l ·))
    simpa using! ENNReal.tendsto_ofReal ((continuous_rk.tendsto _).comp (this.inf_nhds (tendsto_const_nhds (x := Y))))
  let ν := Measure.ofMeasurable (fun V _ => c V) addContent_empty fun V v =>
    addContent_iUnion_eq_sum_of_tendsto_zero a c (fun _ _ => ENNReal.ofReal_ne_top) z v (.iUnion v)
  have e {V} (v : MeasurableSet V) : ν V = .ofReal (rk (u V ⊓ Y)) := Measure.ofMeasurable_apply V v
  exact ⟨ν, ⟨by simp [e]⟩, fun V v => by simp [Measure.real, e v]⟩

def IsIndependentOfLabel (u : Label L T) (Y : L.Sub Unit) : Prop := ∀ V, rk (u V ⊓ Y) = rk (u V) * rk Y

theorem fair_of_rk_inf_eq_mul (h : ∀ V, MeasurableSet V → rk (u V ⊓ Y) = rk (u V) * rk Y) : u.IsIndependentOfLabel Y := fun V => by
  by_cases m : MeasurableSet V <;> simp [h, m, junk]

theorem fair_of_fair_fst_snd {w : Label L (T × U)} (i : w.Inv Y) (h : ∀ V, (w.map Prod.fst).IsIndependentOfLabel (w.map Prod.snd measurable_snd V ⊓ Y))
    (h' : ∀ V, (w.map Prod.fst).IsIndependentOfLabel (w.map Prod.snd measurable_snd V)) (k : (w.map Prod.snd).IsIndependentOfLabel Y) : w.IsIndependentOfLabel Y := by
  obtain ⟨ν, _, e⟩ := exists_measure i
  have : ν = (rk Y).toNNReal • w.law := Measure.ext_prod fun {V W} v m => by
    rw [← measureReal_eq_measureReal_iff, e _ (v.prod m), measureReal_nnreal_smul_apply, ← w.rk_eq (v.prod m), Set.prod_eq,
      w.inter (measurable_fst v) (measurable_snd m), ← w.map_apply (m := measurable_fst) v, ← w.map_apply (m := measurable_snd) m, inf_assoc, h, h', k]
    simp; ring
  exact fair_of_rk_inf_eq_mul fun V v => by simp [← e V v, this, w.rk_eq v, mul_comm]

structure Generic (u : Label L T) (R S : Set Site) : Prop where
  shared : R.Countable
  countable : S.Countable
  disjoint : Disjoint R S
  on : u.In (On (R ∪ S))
  exists_class : ∃ P : Class L, (∀ k : Equiv.Perm Site, (∀ s ∈ R, k s = s) → Disjoint S (k '' S) → (u.image (perm k)).In P) ∧
    ∀ Y, P Y → u.Inv Y ∧ u.IsIndependentOfLabel Y

theorem Generic.exists_classes (h : u.Generic R S) : ∃ P : Equiv.Perm Site → Class L, (∀ k k' : Equiv.Perm Site, (∀ s ∈ R, k s = s) →
    (∀ s ∈ R, k' s = s) → Disjoint (k '' S) (k' '' S) → (u.image (perm k')).In (P k)) ∧
      ∀ k, (P k).Closed ∧ ∀ Y, P k Y → (u.image (perm k)).Inv Y ∧ (u.image (perm k)).IsIndependentOfLabel Y := by
  obtain ⟨P, m, f⟩ := h.exists_class
  refine ⟨fun k => (P.image (perm k).toHom).closure, fun k k' a b d V => Class.le_closure _ ⟨_, m (k⁻¹ * k') ?_ ?_ V, by simp [perm_mul]⟩,
    fun k => ⟨Class.closed_closure _, fun Y y => Class.closure_induction (p := fun Y => _ ∧ IsIndependentOfLabel _ Y) y ((closed_inv _ _).and ?_) ?_⟩⟩
  · simp +contextual [Equiv.symm_apply_eq, a, b]
  · rwa [← disjoint_image_iff k.injective, image_image, show (fun s => k ((k⁻¹ * k') s)) = k' by simp]
  · simp only [IsIndependentOfLabel, ofPred_forall]; exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
  · rintro _ ⟨Y, y, rfl⟩
    exact ⟨(inv_image _).2 (f Y y).1, fun V => by simpa only [image_apply, ← Hom.map_inf, Emb.rk_eq] using (f Y y).2 V⟩

inductive Events (u : Label L T) (R : Set Site) : ∀ {ι : Type}, L.Sub ι → Prop
  | mk (k : Equiv.Perm Site) (V) : (∀ s ∈ R, k s = s) → Events u R (perm k (u V))

theorem Generic.isCommutative (h : u.Generic R S) : IsCommutative R fun A => u.Events R A := by
  obtain ⟨P, m, f⟩ := h.exists_classes
  have fix {g k : Equiv.Perm Site} (a : ∀ s ∈ R, g s = s) (b : ∀ s ∈ R, k s = s) : ∀ s ∈ R, (g * k) s = s := by simp +contextual [a, b]
  have off {k : Equiv.Perm Site} (a : ∀ s ∈ R, k s = s) : Disjoint R (k '' S) := by
    simpa only [Site.image_of_fix a] using (disjoint_image_iff k.injective).2 h.disjoint
  have im (g k : Equiv.Perm Site) : (g * k) '' S = g '' (k '' S) := image_comp g k S
  constructor
  · rintro _ _ _ g ⟨k, V, a⟩ b; rw [← perm_mul]; exact ⟨_, V, fix b a⟩
  · rintro _ _ _ ⟨k, V, a⟩
    refine .of_copies h.shared (h.countable.image k) (off a) fun g c n j => ?_
    simpa [perm_mul, inf_comm, mul_comm] using ((f (g n * k)).2 _ (Class.sorted (j := n) (k := j) _ fun i l =>
      m _ (g i * k) (fix (c.fix n) a) (fix (c.fix i) a) (by rw [im, im]; exact c.pairwise l.ne') V)).2 V
  · rintro _ _ _ _ _ _ A ⟨k, V, a⟩ ⟨k', V', b⟩ x y
    replace x : On (R ∪ k '' S ∩ A) (perm k (u V)) := On.mono (On.inter x (On.copy (h.on V) a)) (by grind)
    replace y : On (R ∪ k' '' S \ A) (perm k' (u V')) := On.mono (On.inter y (On.copy (h.on V') b)) (by grind)
    have c (k : Equiv.Perm Site) := h.countable.image k
    obtain ⟨g, p, d⟩ := Site.exists_move_off (h.shared.union ((c k).mono (inter_subset_left (t := A)))) (c k) ((c k').mono (sdiff_subset (t := A)))
      (((off b).mono_right sdiff_subset).union_left (disjoint_sdiff_right.mono_left inter_subset_right))
    have a' := fix (fun s h => p s (.inl h)) a
    obtain ⟨g', p', d'⟩ := Site.exists_move_off (h.shared.union ((c k').mono (sdiff_subset (t := A)))) (c k') (c (g * k))
      ((off a').union_left (im .. ▸ d))
    rw [← rk_reindex (.prodPUnit _), tens_unit, pow_unit]
    simpa only [image_apply, perm_mul, On.fixed x p, On.fixed y p'] using
      ((f _).2 _ (m _ _ a' (fix (fun s h => p' s (.inl h)) b) (im g' k' ▸ d') V')).2 V

theorem Generic.exists_value (h : u.Generic R S) : ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (j : SitedFieldEmbedding L Ω) (v : Label Ω T), ∀ V,
    (On Rᶜ (u V) → j (u V) = v V) ∧ (∀ A, On (R ∪ A) (u V) → On A (v V)) ∧
      ∀ (k : Equiv.Perm Site) V', (∀ s ∈ R, k s = s) → u V' = perm k (u V) → v V' = perm k (v V) := by
  obtain ⟨Ω, _, c, j, φ, r, e⟩ := h.isCommutative.evaluate h.shared
  have m V : u.Events R (u V) ∨ On Rᶜ (u V) := .inl (by simpa using Events.mk (u := u) (R := R) 1 V (by simp))
  refine ⟨Ω, _, c, j, ⟨fun V => φ (u V), u.law, u.prob, fun a b => ?_, fun a => (r.rk_eq (m _)).trans (u.rk_eq a), fun a => ?_⟩,
    fun V => ⟨e, fun _ => r.on (m V), fun k V' f e => (congrArg φ e).trans (r.map_perm (m V) f)⟩⟩
  · rw [u.union a b]; exact r.map_sup (m _) (m _) (u.union a b ▸ m _) (u.inter a b ▸ m _)
  · rw [← rk_eq_zero, r.rk_eq (m _), u.junk a, rk_bot]

variable [Complete L] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] [SecondCountableTopology G] {a c x : Label L G}

theorem rk_mul_inf [a.law.IsMulRightInvariant] (o : a.In (On S)) (o' : c.In (On Sᶜ)) (y : On Sᶜ Y) (i : c.Inv Y) {V} (v : MeasurableSet V) :
    rk ((a * c) V ⊓ Y) = a.law.real V * rk Y := by
  have j V V' : Indep (a V) (c V') := On.indep_compl (o V) (o' V')
  have e := map_mul_map (u := a.prod c j) (m := measurable_fst) (k := measurable_snd)
  rw [prod_fst, prod_snd] at e
  obtain ⟨ν, _, n⟩ := exists_measure i
  have m := measurable_mul v
  rw [e, map_apply _ v, ((a.hasIntegral_prod c j m).inf (hasIntegral_on o y)).rk_eq]
  simp only [← n _ (measurable_prodMk_left m), Measure.real]
  rw [integral_toReal (measurable_measure_prodMk_left m).aemeasurable (by simp), ← Measure.prod_apply m, Measure.prod_apply_symm m]
  simp [preimage_preimage, ← measureReal_def, n]

theorem law_mul [a.law.IsMulRightInvariant] (o : a.In (On S)) (o' : c.In (On Sᶜ)) : (a * c).law = a.law := Measure.ext fun V v => by
  rw [← measureReal_eq_measureReal_iff, ← rk_eq _ v]; simpa using rk_mul_inf o o' (On _).top c.Inv.top v

theorem fair_mul_of_isMulRightInvariant [a.law.IsMulRightInvariant] (o : a.In (On S)) (o' : c.In (On Sᶜ)) (y : On Sᶜ Y) (i : c.Inv Y) : (a * c).IsIndependentOfLabel Y :=
  fair_of_rk_inf_eq_mul fun V v => by rw [rk_mul_inf o o' y i v, rk_eq _ v, law_mul o o']

variable [CompactSpace G]

theorem Generic.exists_pair (h : x.Generic R S) (f : ∀ s ∈ R, π s = s) (d : Disjoint S (π '' S)) :
    ∃ w : Label L (G × G), w.map Prod.fst = x ∧ w.map Prod.snd = x.image (perm π) ∧ w.Generic R (S ∪ π '' S) := by
  obtain ⟨P, m, p⟩ := h.exists_classes
  have p₁ := (p 1).2; rw [image_one] at p₁
  have m₁ := m 1 π (by simp) f (by simpa using d)
  obtain ⟨w, e, e'⟩ := Commute.exists_joint (u := x) (v := x.image (perm π)) fun V => (p₁ _ (m₁ V)).1
  refine ⟨w, e, e', h.shared, h.countable.union (h.countable.image π), h.disjoint.union_right ?_,
    in_of_coordinates (On.closed _) (e ▸ h.on.subset (by grind)) (e' ▸ fun V => On.mono (On.copy (h.on V) f) (by grind)),
    P 1 ⊓ P π, fun k a d => ?_, fun Y y => ?_⟩
  · simpa only [Site.image_of_fix f] using (disjoint_image_iff π.injective).2 h.disjoint
  · have b : ∀ s ∈ R, (k * π) s = s := by simp +contextual [a, f]
    simp only [image_union, disjoint_union_left, disjoint_union_right, ← image_comp] at d
    refine in_of_coordinates ((p 1).1.inf (p π).1) ?_ ?_
    · rw [← image_map, e]; exact fun V => ⟨m 1 k (by simp) a (by simpa using d.1.1) V, m π k f a d.1.2 V⟩
    · rw [← image_map, e', perm_perm]; exact fun V => ⟨m 1 _ (by simp) b (by simpa using d.2.1) V, m π _ f b d.2.2 V⟩
  · have k := (p π).2 Y y.2
    rw [← e'] at k m₁; subst e
    have i := inv_of_coordinates (p₁ Y y.1).1 k.1
    exact ⟨i, fair_of_fair_fst_snd i (fun V => (p₁ _ ((P 1).inf (m₁ V) y.1)).2) (fun V => (p₁ _ (m₁ V)).2) k.2⟩

theorem Generic.exists_solution (h : x.Generic R S) (f : ∀ s ∈ R, π s = s) (d : Disjoint S (π '' S)) (o : (x * (x.image (perm π))⁻¹).In (On Rᶜ)) :
    ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (j : SitedFieldEmbedding L Ω) (u : Label Ω G),
      u.In (On S) ∧ u * (u.image (perm π))⁻¹ = (x * (x.image (perm π))⁻¹).image j.toEmb := by
  obtain ⟨w, rfl, e, g⟩ := h.exists_pair f d
  obtain ⟨Ω, _, c, j, v, k⟩ := g.exists_value
  have e' : v.map Prod.snd = (v.map Prod.fst).image (perm π) := ext fun V m => by
    simpa [m] using (k _).2.2 π (Prod.snd ⁻¹' V) f (by simpa [m] using Label.ext_iff.1 e V m)
  refine ⟨Ω, _, c, j, v.map Prod.fst, in_of_measurable _ fun V m => by simpa [m] using (k _).2.1 S (by simpa [m] using h.on V), ?_⟩
  simp only [← e, ← e', inv_map, map_mul_map] at o ⊢
  exact ext fun V m => by simpa [m] using ((k _).1 (by simpa [m] using o V)).symm

end GaussianFoundations.Galois.Label
