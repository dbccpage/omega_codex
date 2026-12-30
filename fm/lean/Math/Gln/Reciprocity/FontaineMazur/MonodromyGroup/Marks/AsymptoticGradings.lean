import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Marks.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Product.LatticesInProducts

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

variable {ι ι' κ : Type*} {F : Filter ι}

section Lattice

variable {L : Type*} [CompleteMetricLattice L] {a a' b b' c : ι → L} {x : ℝ} {s : Finset κ} {f g : κ → ι → L}

variable (F) in
def AsympLE (a b : ι → L) : Prop := Tendsto (fun i => relVal (a i) (b i)) F (𝓝 0)

variable (F) in
def AsympEq (a b : ι → L) : Prop := Tendsto (fun i => dist (a i) (b i)) F (𝓝 0)

theorem relVal_sup_le_add (a b c : L) : relVal (a ⊔ b) c ≤ relVal a c + relVal b c := by
  have := relVal_inf_add_relVal_sup_le a c b c
  rw [sup_idem] at this
  linarith [relVal_nonneg (a ⊓ b) (c ⊓ c)]

theorem tendsto_zero_of_le_add {f g h : ι → ℝ} (hg : Tendsto g F (𝓝 0)) (hh : Tendsto h F (𝓝 0)) (nonneg : ∀ i, 0 ≤ f i)
    (le : ∀ i, f i ≤ g i + h i) : Tendsto f F (𝓝 0) := squeeze_zero nonneg le (by simpa using hg.add hh)

theorem tendsto_zero_of_eventually_le {f : ι → ℝ} (nonneg : ∀ i, 0 ≤ f i) (h : ∀ ε > (0 : ℝ), ∀ᶠ i in F, f i ≤ ε) :
    Tendsto f F (𝓝 0) :=
  tendsto_order.2 ⟨fun _ lt => .of_forall fun i => lt.trans_le (nonneg i),
    fun _ pos => (h _ (half_pos pos)).mono fun _ le => le.trans_lt (half_lt_self pos)⟩

theorem eventually_uniformly {p : ι × κ → Prop} : (∀ᶠ x in F ×ˢ (⊤ : Filter κ), p x) ↔ ∀ᶠ i in F, ∀ k, p (i, k) := by
  rw [← principal_univ, eventually_prod_principal_iff]; simp

namespace AsympLE

theorem of_le (h : ∀ i, a i ≤ b i) : AsympLE F a b := by
  simpa only [AsympLE, fun i => relVal_eq_zero_iff.2 (h i)] using tendsto_const_nhds

protected theorem rfl : AsympLE F a a := of_le fun _ => le_rfl

theorem trans (h : AsympLE F a b) (h' : AsympLE F b c) : AsympLE F a c :=
  tendsto_zero_of_le_add h h' (fun _ => relVal_nonneg ..) fun _ => relVal_triangle ..

theorem sup_le (h : AsympLE F a c) (h' : AsympLE F b c) : AsympLE F (fun i => a i ⊔ b i) c :=
  tendsto_zero_of_le_add h h' (fun _ => relVal_nonneg ..) fun _ => relVal_sup_le_add ..

theorem le_inf (h : AsympLE F a b) (h' : AsympLE F a c) : AsympLE F a fun i => b i ⊓ c i :=
  tendsto_zero_of_le_add h h' (fun _ => relVal_nonneg ..) fun _ => relVal_inf_le ..

theorem sup (h : AsympLE F a b) (h' : AsympLE F a' b') : AsympLE F (fun i => a i ⊔ a' i) fun i => b i ⊔ b' i :=
  (h.trans (of_le fun _ => le_sup_left)).sup_le (h'.trans (of_le fun _ => le_sup_right))

theorem inf (h : AsympLE F a b) (h' : AsympLE F a' b') : AsympLE F (fun i => a i ⊓ a' i) fun i => b i ⊓ b' i :=
  ((of_le fun _ => inf_le_left).trans h).le_inf ((of_le fun _ => inf_le_right).trans h')

theorem finsetSup_le (h : ∀ k ∈ s, AsympLE F (f k) b) : AsympLE F (fun i => s.sup (f · i)) b :=
  squeeze_zero (fun _ => relVal_nonneg ..) (fun _ => relVal_finset_sup_le_sum ..) (by simpa using tendsto_finset_sum s h)

theorem le_finsetInf (h : ∀ k ∈ s, AsympLE F a (f k)) : AsympLE F a fun i => s.inf (f · i) :=
  squeeze_zero (fun _ => relVal_nonneg ..) (fun _ => relVal_finset_inf_le_sum ..) (by simpa using tendsto_finset_sum s h)

theorem finsetSup (h : ∀ k ∈ s, AsympLE F (f k) (g k)) : AsympLE F (fun i => s.sup (f · i)) fun i => s.sup (g · i) :=
  finsetSup_le fun k hk => (h k hk).trans (of_le fun i => Finset.le_sup (f := (g · i)) hk)

theorem finsetInf (h : ∀ k ∈ s, AsympLE F (f k) (g k)) : AsympLE F (fun i => s.inf (f · i)) fun i => s.inf (g · i) :=
  le_finsetInf fun k hk => (of_le fun i => Finset.inf_le (f := (f · i)) hk).trans (h k hk)

theorem antisymm (h : AsympLE F a b) (h' : AsympLE F b a) : AsympEq F a b :=
  tendsto_zero_of_le_add h h' (fun _ => dist_nonneg) fun _ => (dist_eq_relVal_add_relVal ..).le

theorem asympEq (h : AsympLE F a b) (ha : Tendsto (fun i => val (a i)) F (𝓝 x)) (hb : Tendsto (fun i => val (b i)) F (𝓝 x)) :
    AsympEq F a b :=
  h.antisymm <| tendsto_zero_of_le_add h (sub_self x ▸ hb.sub ha) (fun _ => relVal_nonneg ..) fun i => by
    linarith [val_sub_val (a i) (b i)]

theorem map {M : Type*} [CompleteMetricLattice M] (h : AsympLE F a b) (e : BoundedLatticeHom L M) [IsDimensionScalingReading e x] :
    AsympLE F (fun i => e (a i)) fun i => e (b i) := by
  simpa only [AsympLE, IsDimensionScalingReading.relVal_map e, mul_zero] using Tendsto.const_mul x h

theorem eventually_le (h : AsympLE F a b) (pos : 0 < x) : ∀ᶠ i in F, relVal (a i) (b i) ≤ x :=
  Tendsto.eventually_le_const pos h

end AsympLE

namespace AsympEq

protected theorem rfl : AsympEq F a a := AsympLE.rfl.antisymm .rfl

theorem symm (h : AsympEq F a b) : AsympEq F b a := by simpa only [AsympEq, dist_comm] using h

theorem le (h : AsympEq F a b) : AsympLE F a b :=
  squeeze_zero (fun _ => relVal_nonneg ..)
    (fun i => by linarith [dist_eq_relVal_add_relVal (a i) (b i), relVal_nonneg (b i) (a i)]) h

theorem ge (h : AsympEq F a b) : AsympLE F b a := h.symm.le

theorem trans (h : AsympEq F a b) (h' : AsympEq F b c) : AsympEq F a c := (h.le.trans h'.le).antisymm (h'.ge.trans h.ge)

theorem sup (h : AsympEq F a b) (h' : AsympEq F a' b') : AsympEq F (fun i => a i ⊔ a' i) fun i => b i ⊔ b' i :=
  (h.le.sup h'.le).antisymm (h.ge.sup h'.ge)

theorem inf (h : AsympEq F a b) (h' : AsympEq F a' b') : AsympEq F (fun i => a i ⊓ a' i) fun i => b i ⊓ b' i :=
  (h.le.inf h'.le).antisymm (h.ge.inf h'.ge)

theorem finsetSup (h : ∀ k ∈ s, AsympEq F (f k) (g k)) : AsympEq F (fun i => s.sup (f · i)) fun i => s.sup (g · i) :=
  (AsympLE.finsetSup fun k hk => (h k hk).le).antisymm (.finsetSup fun k hk => (h k hk).ge)

theorem finsetInf (h : ∀ k ∈ s, AsympEq F (f k) (g k)) : AsympEq F (fun i => s.inf (f · i)) fun i => s.inf (g · i) :=
  (AsympLE.finsetInf fun k hk => (h k hk).le).antisymm (.finsetInf fun k hk => (h k hk).ge)

theorem map {M : Type*} [CompleteMetricLattice M] (h : AsympEq F a b) (e : BoundedLatticeHom L M) [IsDimensionScalingReading e x] :
    AsympEq F (fun i => e (a i)) fun i => e (b i) := (h.le.map e).antisymm (h.ge.map e)

theorem tendsto_val (h : AsympEq F a b) (ha : Tendsto (fun i => val (a i)) F (𝓝 x)) : Tendsto (fun i => val (b i)) F (𝓝 x) :=
  ha.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun _ => abs_val_sub_val_le ..) h)

theorem eventually_le (h : AsympEq F a b) (pos : 0 < x) : ∀ᶠ i in F, dist (a i) (b i) ≤ x :=
  Tendsto.eventually_le_const pos h

end AsympEq

end Lattice

variable {Λ : DepthSpace} {G : Ground Λ} {X : Type} [MeasurableSpace X] {𝔪 : Measure X} {Z : ι → Set X → G.Sub}
  {Ω Ω' : Set X} {s : Finset κ} {A : κ → Set X}

variable (F 𝔪 Z) in
structure AsympGrading : Prop where
  tendsto_val : ∀ ⦃Ω⦄, MeasurableSet Ω → Tendsto (fun i => val (Z i Ω)) F (𝓝 (𝔪.real Ω))
  inter : ∀ ⦃Ω Ω'⦄, MeasurableSet Ω → MeasurableSet Ω' → AsympEq F (Z · (Ω ∩ Ω')) fun i => Z i Ω ⊓ Z i Ω'

namespace AsympGrading

variable (h : AsympGrading F 𝔪 Z)
include h

theorem comp {F' : Filter ι'} {f : ι' → ι} (hf : Tendsto f F' F) : AsympGrading F' 𝔪 fun i => Z (f i) :=
  ⟨fun _ m => (h.tendsto_val m).comp hf, fun _ _ m m' => Tendsto.comp (h.inter m m') hf⟩

theorem push {Y : Type} [MeasurableSpace Y] {𝔫 : Measure Y} {f : X → Y} (hf : MeasurePreserving f 𝔪 𝔫) :
    AsympGrading F 𝔫 fun i Ω => Z i (f ⁻¹' Ω) :=
  ⟨fun _ m => hf.measureReal_preimage m.nullMeasurableSet ▸ h.tendsto_val (hf.1 m), fun _ _ m m' => h.inter (hf.1 m) (hf.1 m')⟩

theorem tendsto_val_inf (m : MeasurableSet Ω) (m' : MeasurableSet Ω') :
    Tendsto (fun i => val (Z i Ω ⊓ Z i Ω')) F (𝓝 (𝔪.real (Ω ∩ Ω'))) :=
  (h.inter m m').tendsto_val (h.tendsto_val (m.inter m'))

theorem mono (m : MeasurableSet Ω) (m' : MeasurableSet Ω') (sub : Ω ⊆ Ω') : AsympLE F (Z · Ω) (Z · Ω') := by
  simpa only [inter_eq_left.2 sub] using (h.inter m m').le.trans (.of_le fun _ => inf_le_right)

theorem empty : AsympEq F (Z · ∅) fun _ => ⊥ :=
  ((AsympLE.of_le fun _ => bot_le).asympEq (by simpa using tendsto_const_nhds) (h.tendsto_val .empty)).symm

variable [IsProbabilityMeasure 𝔪]

protected theorem univ : AsympEq F (Z · univ) fun _ => ⊤ :=
  (AsympLE.of_le fun _ => le_top).asympEq (h.tendsto_val .univ) (by simpa using tendsto_const_nhds)

theorem tendsto_relVal (m : MeasurableSet Ω) (m' : MeasurableSet Ω') :
    Tendsto (fun i => relVal (Z i Ω) (Z i Ω')) F (𝓝 (𝔪.real (Ω \ Ω'))) := by
  rw [eq_sub_of_add_eq (measureReal_diff_add_inter (s := Ω) m')]
  exact (h.tendsto_val m).sub (h.tendsto_val_inf m m')

theorem tendsto_dist (m : MeasurableSet Ω) (m' : MeasurableSet Ω') :
    Tendsto (fun i => dist (Z i Ω) (Z i Ω')) F (𝓝 (𝔪.real (Ω \ Ω') + 𝔪.real (Ω' \ Ω))) := by
  simpa only [dist_eq_relVal_add_relVal] using (h.tendsto_relVal m m').add (h.tendsto_relVal m' m)

theorem tendsto_val_sup (m : MeasurableSet Ω) (m' : MeasurableSet Ω') :
    Tendsto (fun i => val (Z i Ω ⊔ Z i Ω')) F (𝓝 (𝔪.real (Ω ∪ Ω'))) := by
  rw [eq_sub_of_add_eq (measureReal_union_add_inter (s := Ω) m')]
  exact (((h.tendsto_val m).add (h.tendsto_val m')).sub (h.tendsto_val_inf m m')).congr fun i =>
    (eq_sub_of_add_eq (val_sup_add_val_inf ..)).symm

theorem union (m : MeasurableSet Ω) (m' : MeasurableSet Ω') : AsympEq F (Z · (Ω ∪ Ω')) fun i => Z i Ω ⊔ Z i Ω' :=
  (((h.mono m (m.union m') subset_union_left).sup_le (h.mono m' (m.union m') subset_union_right)).asympEq
    (h.tendsto_val_sup m m') (h.tendsto_val (m.union m'))).symm

theorem biUnion (m : ∀ k ∈ s, MeasurableSet (A k)) : AsympEq F (Z · (⋃ k ∈ s, A k)) fun i => s.sup fun k => Z i (A k) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using h.empty
  | insert k s _ ih =>
    rw [Finset.forall_mem_insert] at m
    simp only [Finset.set_biUnion_insert, Finset.sup_insert]
    exact (h.union m.1 (s.measurableSet_biUnion m.2)).trans (AsympEq.rfl.sup (ih m.2))

theorem biInter (m : ∀ k ∈ s, MeasurableSet (A k)) : AsympEq F (Z · (⋂ k ∈ s, A k)) fun i => s.inf fun k => Z i (A k) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using h.univ
  | insert k s _ ih =>
    rw [Finset.forall_mem_insert] at m
    simp only [Finset.set_biInter_insert, Finset.inf_insert]
    exact (h.inter m.1 (s.measurableSet_biInter m.2)).trans (AsympEq.rfl.inf (ih m.2))

theorem le_finsetSup (m : MeasurableSet Ω) (mA : ∀ k ∈ s, MeasurableSet (A k)) (sub : Ω ⊆ ⋃ k ∈ s, A k) :
    AsympLE F (Z · Ω) fun i => s.sup fun k => Z i (A k) :=
  (h.mono m (s.measurableSet_biUnion mA) sub).trans (h.biUnion mA).le

theorem tendsto_val_finsetSup (m : ∀ k ∈ s, MeasurableSet (A k)) :
    Tendsto (fun i => val (s.sup fun k => Z i (A k))) F (𝓝 (𝔪.real (⋃ k ∈ s, A k))) :=
  (h.biUnion m).tendsto_val (h.tendsto_val (s.measurableSet_biUnion m))

theorem tendsto_overlap (m : ∀ k ∈ s, MeasurableSet (A k)) (disj : (s : Set κ).PairwiseDisjoint A) :
    Tendsto (fun i => ∑ k ∈ s, val (Z i (A k)) - val (s.sup fun k => Z i (A k))) F (𝓝 0) := by
  have := (tendsto_finset_sum s fun k hk => h.tendsto_val (m k hk)).sub (h.tendsto_val_finsetSup m)
  rwa [measureReal_biUnion_finset disj m, sub_self] at this

end AsympGrading

namespace IsMoving

variable {P : PrimeDepths Λ} {𝓜 : Filter (Set X → ℝ → G.Sub)} {ε : ℝ} (h : IsMoving P 𝓜 𝔪)
include h

theorem along {Z : ι → Set X → ℝ → G.Sub} (hZ : Tendsto Z F 𝓜) (u : ι → ℝ) : AsympGrading F 𝔪 fun i Ω => Z i Ω (u i) :=
  AsympGrading.comp (Z := fun (i : (Set X → ℝ → G.Sub) × ℝ) Ω => i.1 Ω i.2) ⟨h.tendsto_val, h.tendsto_inter⟩
    (hZ.prodMk (tendsto_top (f := u)))

theorem grading : AsympGrading (𝓜 ×ˢ (⊤ : Filter ℝ)) 𝔪 fun i Ω => i.1 Ω i.2 := h.along tendsto_fst _

theorem eventually_abs_val_sub_le (m : MeasurableSet Ω) (pos : 0 < ε) : ∀ᶠ Z in 𝓜, ∀ u, |val (Z Ω u) - 𝔪.real Ω| ≤ ε :=
  eventually_uniformly.1 ((h.tendsto_val m).eventually (Metric.closedBall_mem_nhds _ pos))

theorem eventually_relVal_le_of_subset (m : MeasurableSet Ω) (m' : MeasurableSet Ω') (sub : Ω ⊆ Ω') (pos : 0 < ε) :
    ∀ᶠ Z in 𝓜, ∀ u, relVal (Z Ω u) (Z Ω' u) ≤ ε := eventually_uniformly.1 ((h.grading.mono m m' sub).eventually_le pos)

theorem eventually_abs_relVal_sub_le [IsProbabilityMeasure 𝔪] (m : MeasurableSet Ω) (m' : MeasurableSet Ω') (pos : 0 < ε) :
    ∀ᶠ Z in 𝓜, ∀ u, |relVal (Z Ω u) (Z Ω' u) - 𝔪.real (Ω \ Ω')| ≤ ε :=
  eventually_uniformly.1 ((h.grading.tendsto_relVal m m').eventually (Metric.closedBall_mem_nhds _ pos))

theorem of_le {𝓝' : Filter (Set X → ℝ → G.Sub)} [ne : 𝓝'.NeBot] (le : 𝓝' ≤ 𝓜) : IsMoving P 𝓝' 𝔪 :=
  have g := h.along (tendsto_fst.mono_right le : Tendsto _ (𝓝' ×ˢ (⊤ : Filter ℝ)) _) Prod.snd
  ⟨ne, fun _ m ε pos => (h.tame m ε pos).imp fun _ h => ⟨h.1, le h.2⟩, g.1, g.2⟩

omit h in
theorem of_indexed [F.NeBot] {Z : ι → Set X → ℝ → G.Sub} (tame : ∀ ⦃Ω⦄, MeasurableSet Ω → Fine P ⊤ ⊥ F (Z · Ω))
    (g : AsympGrading (F ×ˢ (⊤ : Filter ℝ)) 𝔪 fun i Ω => Z i.1 Ω i.2) : IsMoving P (F.map Z) 𝔪 := by
  refine ⟨inferInstance, tame, fun _ m => ?_, fun _ _ m m' => ?_⟩ <;> rw [prod_map_left, tendsto_map'_iff]
  exacts [g.1 m, g.2 m m']

theorem push {Y : Type} [MeasurableSpace Y] {𝔫 : Measure Y} {f : X → Y} (hf : MeasurePreserving f 𝔪 𝔫) :
    IsMoving P (𝓜.map fun Z Ω => Z (f ⁻¹' Ω)) 𝔫 :=
  have := h.neBot
  of_indexed (fun _ m => h.tame (hf.1 m)) (h.grading.push hf)

end IsMoving

variable (X) in
theorem exists_rounding [PseudoMetricSpace X] [CompactSpace X] [OpensMeasurableSpace X] {ρ : ℝ} (pos : 0 < ρ) :
    ∃ r : SimpleFunc X X, ∀ x, dist (r x) x ≤ ρ := by
  classical
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · exact ⟨.ofIsEmpty, isEmptyElim⟩
  obtain ⟨t, cover⟩ := isCompact_univ.elim_finite_subcover (Metric.ball · ρ) (fun _ => Metric.isOpen_ball)
    fun (x : X) _ => mem_iUnion.2 ⟨x, Metric.mem_ball_self pos⟩
  suffices ∃ r : SimpleFunc X X, ∀ x ∈ ⋃ c ∈ t, Metric.ball c ρ, dist (r x) x ≤ ρ from this.imp fun _ h x => h x (cover trivial)
  clear cover
  induction t using Finset.induction with
  | empty => exact ⟨.const X x₀, by simp⟩
  | insert c t _ ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨.piecewise (Metric.ball c ρ) measurableSet_ball (.const X c) r, fun x hx => ?_⟩
    rw [Finset.set_biUnion_insert] at hx
    rw [SimpleFunc.piecewise_apply]
    split_ifs with mem
    exacts [(Metric.mem_ball'.1 mem).le, hr x (hx.resolve_left mem)]

end FontaineMazurTheory.Monodromy
