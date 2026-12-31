import Gln.GaussianModel.Foundations.Galois.Label.Defs
import Gln.GaussianModel.Foundations.Sites.Independence

noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub MeasureTheory Filter Topology Set
open scoped symmDiff
variable {L L' L'' : Lin} {ι κ : Type} [Finite ι] [Finite κ] {T U U' : Type*} [m : MeasurableSpace T] [MeasurableSpace U] [MeasurableSpace U']
  {V V' : Set T}

theorem measurable_induction {C : Set (Set T)} (gen : m = .generateFrom C) {P : Set T → Prop} (basic : ∀ V ∈ C, P V) (empty : P ∅)
    (compl : ∀ V, MeasurableSet V → P V → P Vᶜ) (union : ∀ V V', MeasurableSet V → MeasurableSet V' → P V → P V' → P (V ∪ V'))
    (lim : ∀ (W : ℕ → Set T) V, (∀ n, MeasurableSet (W n)) → MeasurableSet V → (∀ t, ∀ᶠ n in atTop, t ∈ W n ↔ t ∈ V) → (∀ n, P (W n)) → P V)
    (h : MeasurableSet V) : P V := by
  subst gen
  let _ := MeasurableSpace.generateFrom C
  induction V, h using MeasurableSpace.generateFrom_induction with
  | hC V c _ => exact basic V c
  | empty => exact empty
  | compl V h p => exact compl V h p
  | iUnion W h p =>
    have k (s : Finset ℕ) : MeasurableSet (⋃ i ∈ s, W i) := s.measurableSet_biUnion fun i _ => h i
    refine lim (fun n => ⋃ i ∈ Finset.range n, W i) _ (fun _ => k _) (.iUnion h) (fun t => ?_) fun n => ?_
    · by_cases e : ∃ i, t ∈ W i
      · obtain ⟨i, e⟩ := e; filter_upwards [eventually_gt_atTop i]; aesop
      · simp_all
    · induction Finset.range n using Finset.induction with
      | empty => simpa
      | insert i s _ q => rw [Finset.set_biUnion_insert]; exact union _ _ (h i) (k s) (p i) q

theorem exists_dist_eq {α β : Type*} [MetricSpace α] [CompleteSpace α] (e : β → α) (d : β → ℝ) (b : ℕ → β)
    (z : Tendsto (fun n => d (b n)) atTop (𝓝 0)) (t : ∀ c, Tendsto (fun n => dist (e (b n)) (e c)) atTop (𝓝 (d c))) :
    ∃ x, ∀ c, dist x (e c) = d c := by
  obtain ⟨x, l⟩ := cauchySeq_tendsto_of_complete (u := fun n => e (b n)) <| Metric.cauchySeq_iff.2 fun ε p => by
    obtain ⟨k, h⟩ := (z.eventually_lt_const (half_pos p)).exists
    obtain ⟨N, h⟩ := eventually_atTop.1 ((t (b k)).eventually_lt_const h)
    exact ⟨N, fun i hi j hj => by linarith [h i hi, h j hj, dist_triangle_right (e (b i)) (e (b j)) (e (b k))]⟩
  exact ⟨x, fun c => tendsto_nhds_unique (l.dist tendsto_const_nhds) (t c)⟩

namespace Label
section
variable [Ranked L] [Ranked L'] [Ranked L''] (u : Label L T) {v : Label L T} {P Q : Class L}

@[ext] theorem ext {u v : Label L T} (h : ∀ V, MeasurableSet V → u V = v V) : u = v := by
  have e : u.event = v.event := funext fun V => by by_cases k : MeasurableSet V <;> simp [h, k, junk]
  have l : u.law = v.law := Measure.ext fun V k => by rw [← ofReal_measureReal, ← u.rk_eq k, e, v.rk_eq k, ofReal_measureReal]
  cases u; cases v; congr

include u in
theorem nonempty : Nonempty T := u.law.nonempty_of_neZero

@[simp] theorem empty : u ∅ = ⊥ := rk_eq_zero.1 (by rw [u.rk_eq .empty]; simp)
@[simp] protected theorem univ : u univ = ⊤ := rk_eq_card.1 (by simp [u.rk_eq])

theorem mono (h' : MeasurableSet V') (l : V ⊆ V') : u V ≤ u V' := by
  by_cases h : MeasurableSet V
  · rw [← sup_eq_right, ← u.union h h', union_eq_right.2 l]
  · simp [u.junk h]

protected theorem inter (h : MeasurableSet V) (h' : MeasurableSet V') : u (V ∩ V') = u V ⊓ u V' := by
  refine eq_of_le_of_rk_le (le_inf (u.mono h inter_subset_left) (u.mono h' inter_subset_right)) ?_
  have := rk_sup_add_inf (u V) (u V')
  rw [← u.union h h', u.rk_eq h, u.rk_eq h', u.rk_eq (h.union h')] at this
  linarith [u.rk_eq (h.inter h'), measureReal_union_add_inter (μ := u.law) (s := V) h']

theorem isCompl (h : MeasurableSet V) : IsCompl (u V) (u Vᶜ) := .of_eq (by simp [← u.inter h h.compl]) (by simp [← u.union h h.compl])

theorem isCompl_pow (h : MeasurableSet V) : IsCompl ((u V).pow ι) ((u Vᶜ).pow ι) :=
  .of_eq (by simp [← pow_inf, (u.isCompl h).inf_eq_bot]) (by simp [← pow_sup, (u.isCompl h).sup_eq_top])

theorem dist_eq (h : MeasurableSet V) (h' : MeasurableSet V') : dist (u V) (u V') = u.law.real (V ∆ V') := by
  rw [dist_eq_rk, ← u.union h h', ← u.inter h h', u.rk_eq (h.union h'), u.rk_eq (h.inter h'),
    ← measureReal_sdiff (inter_subset_left.trans subset_union_left) (h.inter h'), symmDiff_eq_sup_sdiff_inf]; rfl

theorem eq_bot_iff (h : MeasurableSet V) : u V = ⊥ ↔ u.law V = 0 := by rw [← rk_eq_zero, u.rk_eq h, measureReal_eq_zero_iff]

theorem tendsto {W : ℕ → Set T} (k : ∀ n, MeasurableSet (W n)) (h : MeasurableSet V) (e : ∀ t, ∀ᶠ n in atTop, t ∈ W n ↔ t ∈ V) :
    Tendsto (fun n => u (W n)) atTop (𝓝 (u V)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure (A := ∅) atTop u.law (fun n => (k n).symmDiff h)
    fun t => (e t).mono fun n e => by simp [mem_symmDiff, e]
  simpa [u.dist_eq (k _) h] using! (ENNReal.tendsto_toReal (by simp)).comp this

theorem tendsto_compl {W : ℕ → Set T} (k : ∀ n, MeasurableSet (W n)) (h : MeasurableSet V) (e : ∀ t, ∀ᶠ n in atTop, t ∈ W n ↔ t ∈ V) :
    Tendsto (fun n => u (W n)ᶜ) atTop (𝓝 (u Vᶜ)) := u.tendsto (fun n => (k n).compl) h.compl fun t => (e t).mono fun _ => not_congr

theorem induction₂ (v : Label L' T) {C : Set (Set T)} (gen : m = .generateFrom C) (p : L.Sub Unit → L'.Sub Unit → Prop)
    (closed : IsClosed {x : _ × _ | p x.1 x.2}) (bot : p ⊥ ⊥) (top : p ⊤ ⊤) (sup : ∀ {a b c d}, p a b → p c d → p (a ⊔ c) (b ⊔ d))
    (inf : ∀ {a b c d}, p a b → p c d → p (a ⊓ c) (b ⊓ d)) (basic : ∀ V ∈ C, p (u V) (v V) ∧ p (u Vᶜ) (v Vᶜ)) (V) : p (u V) (v V) := by
  by_cases h : MeasurableSet V; swap; · rwa [u.junk h, v.junk h]
  refine (measurable_induction gen basic (by simp [*]) (fun _ _ q => by simpa using q.symm) (fun V V' h h' q q' => ?_) (fun W V k h e q => ?_) h).1
  · simpa only [compl_union, union _ h h', Label.inter _ h.compl h'.compl] using And.intro (sup q.1 q'.1) (inf q.2 q'.2)
  · exact ⟨closed.mem_of_tendsto ((u.tendsto k h e).prodMk_nhds (v.tendsto k h e)) (.of_forall fun n => (q n).1),
      closed.mem_of_tendsto ((u.tendsto_compl k h e).prodMk_nhds (v.tendsto_compl k h e)) (.of_forall fun n => (q n).2)⟩

theorem in_of_measurable (h : ∀ V, MeasurableSet V → P (u V)) : u.In P := fun V => by by_cases k : MeasurableSet V <;> simp [h, k, junk]

theorem in_of_generators {C : Set (Set T)} (gen : m = .generateFrom C) (c : P.Closed) (h : ∀ V ∈ C, P (u V) ∧ P (u Vᶜ)) : u.In P :=
  u.induction₂ u gen (fun X _ => P X) ((c _).preimage continuous_fst) P.bot P.top P.sup P.inf h

theorem ext_of_generators {u : Label L T} {C : Set (Set T)} (gen : m = .generateFrom C) (h : ∀ V ∈ C, u V = v V ∧ u Vᶜ = v Vᶜ) : u = v :=
  ext fun V _ => u.induction₂ v gen Eq isClosed_diagonal rfl rfl (congrArg₂ _) (congrArg₂ _) h V

@[simp] theorem map_id {k} : u.map (fun t => t) k = u := ext fun _ h => by simp [h]
@[simp] theorem map_map {f : T → U} {g : U → U'} {k l} : (u.map f k).map g l = u.map (fun t => g (f t)) (l.comp k) :=
  ext fun _ h => by simp only [map_apply _ h, map_apply _ (l h)]; rfl
theorem image_map (φ : Emb L L') {f : T → U} {k} : (u.map f k).image φ = (u.image φ).map f k := ext fun _ h => by simp [h]
@[simp] theorem image_inj {u : Label L T} (φ : Emb L L') : u.image φ = v.image φ ↔ u = v := by simp [Label.ext_iff]

variable {u}

theorem In.mono (h : u.In P) (l : P ≤ Q) : u.In Q := fun V => l (h V)
theorem In.map (h : u.In P) {f : T → U} {k} : (u.map f k).In P := in_of_measurable _ fun _ k => by simpa [k] using h _

theorem exists_image (φ : Emb L' L) (h : ∀ V, ∃ X, φ X = u V) : ∃ v : Label L' T, v.image φ = u := by
  choose f e using h
  exact ⟨⟨f, u.law, u.prob, fun h h' => φ.eq_iff.1 (by simp [e, u.union h h']), fun h => by rw [← φ.rk_eq, e, u.rk_eq h],
    fun h => φ.eq_iff.1 (by simp [e, u.junk h])⟩, ext fun V _ => e V⟩

variable (u)

def Cuts (V : Set T) (X : L.Sub ι) : Prop := ∀ a ∈ (u V).pow ι, ∀ b ∈ (u Vᶜ).pow ι, a + b ∈ X → a ∈ X

variable {u} {X Y : L.Sub ι}

theorem exists_add (u : Label L T) (h : MeasurableSet V) (x : ι → L.M) : ∃ a ∈ (u V).pow ι, ∃ b ∈ (u Vᶜ).pow ι, a + b = x :=
  Lin.Sub.mem_sup.1 (by simp [(u.isCompl_pow (ι := ι) h).sup_eq_top])

theorem add_unique (h : MeasurableSet V) {a b a' b'} (ha : a ∈ (u V).pow ι) (hb : b ∈ (u Vᶜ).pow ι) (ha' : a' ∈ (u V).pow ι)
    (hb' : b' ∈ (u Vᶜ).pow ι) (e : a + b = a' + b') : a = a' :=
  sub_eq_zero.1 <| (u.isCompl_pow (ι := ι) h).disjoint.le_bot <|
    Lin.Sub.mem_inf.2 ⟨sub_mem ha ha', by rw [show a - a' = b' - b by grind]; exact sub_mem hb' hb⟩

theorem Cuts.compl (c : u.Cuts V X) : u.Cuts Vᶜ X := fun a ha b hb x =>
  (add_mem_cancel_right (c b (by rwa [compl_compl] at hb) a ha (by rwa [add_comm]))).1 x

theorem cuts_iff (h : MeasurableSet V) : u.Cuts V X ↔ X ≤ X ⊓ (u V).pow ι ⊔ X ⊓ (u Vᶜ).pow ι := by
  refine ⟨fun c x hx => ?_, fun l a ha b hb x => ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := u.exists_add h x
    exact Lin.Sub.mem_sup.2 ⟨a, ⟨c a ha b hb hx, ha⟩, b, ⟨(add_mem_cancel_left (c a ha b hb hx)).1 hx, hb⟩, rfl⟩
  · obtain ⟨a', ha', b', hb', e⟩ := Lin.Sub.mem_sup.1 (l x)
    exact add_unique h ha'.2 hb'.2 ha hb e ▸ ha'.1

theorem Cuts.sup_inf (h : MeasurableSet V) (c : u.Cuts V X) (c' : u.Cuts V Y) :
    (X ⊔ Y) ⊓ (u V).pow ι = X ⊓ (u V).pow ι ⊔ Y ⊓ (u V).pow ι := by
  rw [cuts_iff h] at c c'
  have l : X ⊔ Y ≤ (X ⊓ (u V).pow ι ⊔ Y ⊓ (u V).pow ι) ⊔ (u Vᶜ).pow ι := by order
  refine le_antisymm ((inf_le_inf_right _ l).trans ?_) (by order)
  rw [sup_inf_assoc_of_le _ (by order), (u.isCompl_pow (ι := ι) h).symm.inf_eq_bot, sup_bot_eq]

theorem Cuts.inf_union (h : MeasurableSet V) (h' : MeasurableSet V') (d : Disjoint V V') (c : u.Cuts V X) :
    X ⊓ (u (V ∪ V')).pow ι = X ⊓ (u V).pow ι ⊔ X ⊓ (u V').pow ι := by
  rw [u.union h h', pow_sup]
  refine le_antisymm (fun x hx => ?_) (by order)
  obtain ⟨a, ha, b, hb, rfl⟩ := Lin.Sub.mem_sup.1 hx.2
  have := c a ha b (pow_mono (u.mono h.compl d.subset_compl_left) hb) hx.1
  exact Lin.Sub.mem_sup.2 ⟨a, ⟨this, ha⟩, b, ⟨(add_mem_cancel_left this).1 hx.1, hb⟩, rfl⟩

theorem Cuts.union (h : MeasurableSet V) (h' : MeasurableSet V') (c : u.Cuts V X) (c' : u.Cuts V' X) : u.Cuts (V ∪ V') X := by
  intro a ha b hb x
  rw [← union_sdiff_self, u.union h (h'.diff h), pow_sup] at ha
  obtain ⟨a, k, a', ha', rfl⟩ := Lin.Sub.mem_sup.1 ha
  rw [add_assoc] at x
  have := c a k _ (add_mem (pow_mono (u.mono h.compl (by grind)) ha') (pow_mono (u.mono h.compl (by grind)) hb)) x
  exact add_mem this (c' a' (pow_mono (u.mono h' (by grind)) ha') b (pow_mono (u.mono h'.compl (by grind)) hb) ((add_mem_cancel_left this).1 x))

def Inv (u : Label L T) : Class L where
  Mem X := ∀ V, MeasurableSet V → u.Cuts V X
  top _ _ _ _ _ _ _ := trivial
  inf c c' V h a ha b hb x := ⟨c V h a ha b hb x.1, c' V h a ha b hb x.2⟩
  map {_ _ _ _ f X} c V h a ha b hb := by
    rintro ⟨x, hx, e⟩
    obtain ⟨a', ha', b', hb', rfl⟩ := u.exists_add h x
    exact ⟨a', c V h a' ha' b' hb' hx, add_unique h (pow_le_comap _ f ha') (pow_le_comap _ f hb') ha hb (by simpa using e)⟩
  comap {_ _ _ _ f X} c V h a ha b hb x := c V h (f.app a) (pow_le_comap _ f ha) (f.app b) (pow_le_comap _ f hb) (by simpa using x)

theorem inv_iff : u.Inv X ↔ ∀ V, MeasurableSet V → X ≤ X ⊓ (u V).pow ι ⊔ X ⊓ (u Vᶜ).pow ι := forall₂_congr fun _ => cuts_iff

theorem closed_inv (u : Label L T) : u.Inv.Closed := fun ι _ => by
  simp only [inv_iff, ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le continuous_id (by fun_prop)

@[simp] theorem inv_image (φ : Emb L L') : (u.image φ).Inv (φ X) ↔ u.Inv X := by
  simp only [inv_iff, image_apply, ← φ.map_pow, ← φ.map_inf, ← φ.map_sup, φ.le_iff]

theorem inv_le_map (u : Label L T) {f : T → U} {k} : u.Inv ≤ (u.map f k).Inv := fun _ _ _ c V h => by
  simpa only [Cuts, map_apply _ h, map_apply _ h.compl, preimage_compl] using c _ (k h)

theorem in_inv (u : Label L T) : u.In u.Inv := u.in_of_measurable fun V h => inv_iff.2 fun V' h' => by
  rw [pow_unit, pow_unit, ← u.inter h h', ← u.inter h h'.compl, ← u.union (h.inter h') (h.inter h'.compl), inter_union_compl]

theorem exists_of_finite [Fintype T] [DiscreteMeasurableSpace T] (Q : T → L.Sub Unit) (top : Finset.univ.sup Q = ⊤) (sum : ∑ t, rk (Q t) = 1) :
    ∃ u : Label L T, ∀ t, u {t} = Q t := by
  classical
  have le (s : Finset T) : rk (s.sup Q) ≤ ∑ t ∈ s, rk (Q t) := by simpa using exc_finsetSup_le_sum s Q fun _ => ⊥
  have e (s : Finset T) : rk (s.sup Q) = ∑ t ∈ s, rk (Q t) := by
    have := rk_sup_le (s.sup Q) (sᶜ.sup Q)
    rw [← Finset.sup_union, Finset.union_compl, top, rk_top, Nat.card_unique, Nat.cast_one] at this
    linarith [le s, le sᶜ, s.sum_add_sum_compl fun t => rk (Q t)]
  let μ : Measure T := ∑ t, ENNReal.ofReal (rk (Q t)) • .dirac t
  have f V : μ V = .ofReal (∑ t with t ∈ V, rk (Q t)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (by simp)]; simp [μ, indicator_apply, Finset.sum_filter]
  refine ⟨⟨fun V => ({t | t ∈ V} : Finset T).sup Q, μ, ⟨by simp [f, sum]⟩, fun _ _ => ?_, fun _ => ?_, fun h => (h .of_discrete).elim⟩, fun t => ?_⟩
  · rw [← Finset.sup_union]; congr 1; ext; simp
  · simp [Measure.real, f, ← e]
  · exact (congrArg (Finset.sup · Q) (by ext; simp)).trans (Finset.sup_singleton (b := t))

end

section
variable [Sited L] [Sited L'] {u : Label L T} {S S' : Set Site} {g h : Equiv.Perm Site}

theorem In.subset (o : u.In (On S)) (l : S ⊆ S') : u.In (On S') := fun V => On.mono (o V) l
theorem In.copy (o : u.In (On S)) (g : Equiv.Perm Site) : (u.image (perm g)).In (On (g '' S)) := fun V => On.image (o V) g
theorem In.emb (o : u.In (On S)) (σ : SitedFieldEmbedding L L') : (u.image σ.toEmb).In (On S) := fun V => σ.on (o V)
theorem In.perm_mem {F : SubField L} (o : u.In F.toClass) (g) : (u.image (perm g)).In F.toClass := fun V => F.perm_mem g (o V)
theorem In.congr (o : u.In (On S)) (e : ∀ s ∈ S, g s = h s) : u.image (perm g) = u.image (perm h) := ext fun V _ => On.congr (o V) e
theorem In.fixed (o : u.In (On S)) (e : ∀ s ∈ S, g s = s) : u.image (perm g) = u := ext fun V _ => On.fixed (o V) e
@[simp] theorem image_one : u.image (perm 1) = u := ext (by simp)
@[simp] theorem perm_perm : (u.image (perm h)).image (perm g) = u.image (perm (g * h)) := ext (by simp [perm_mul])
theorem image_perm (σ : SitedFieldEmbedding L L') : (u.image (perm g)).image σ.toEmb = (u.image σ.toEmb).image (perm g) := ext (by simp)

theorem In.exists_countable [MeasurableSpace.CountablyGenerated T] (o : u.In (On S)) : ∃ S' ⊆ S, S'.Countable ∧ u.In (On S') := by
  obtain ⟨C, c, gen⟩ := MeasurableSpace.CountablyGenerated.isCountablyGenerated (α := T)
  obtain ⟨R, r, h⟩ := Site.exists_large ((eventually_countable_ball c).2 fun V _ => (eventually_on (u V)).and (eventually_on (u Vᶜ)))
  exact ⟨S ∩ R, inter_subset_left, r.mono inter_subset_right, fun V => On.inter (o V) (u.in_of_generators gen (On.closed R) h V)⟩

theorem exists_on [MeasurableSpace.CountablyGenerated T] (u : Label L T) : ∃ S : Set Site, S.Countable ∧ u.In (On S) :=
  (In.exists_countable fun V => on_univ (u V)).imp fun _ h => h.2

end

theorem inv_of_indep [Tensor L] {u : Label L T} {X : L.Sub ι} (i : ∀ V, Indep X (u V)) : u.Inv X :=
  inv_iff.2 fun V h => by simp [← inf_pow_sup (i _) (i _), (u.isCompl h).sup_eq_top]

end Label
end GaussianFoundations.Galois
