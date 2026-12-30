import Gln.GaussianModel.Foundations.Laurent.OperatorsAndLabels.JointLabels

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function Filter Topology MeasureTheory
open scoped Pointwise

class CGroup (G : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G] : Prop where
  [group : IsTopologicalGroup G]
  [compact : CompactSpace G]
  [t2 : T2Space G]
  [second : SecondCountableTopology G]
  [borel : BorelSpace G]

attribute [instance 50] CGroup.group CGroup.compact CGroup.t2 CGroup.second CGroup.borel

variable {R R' : Type} [OpField R] [OpField R'] {T U V W ι γ : Type*} [MeasurableSpace T] [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
  [MulAction Sym γ] {z : γ} {g : Sym} {G H : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G]
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [CGroup H]

instance (priority := 50) CGroup.polish : PolishSpace G := let _ := TopologicalSpace.metrizableSpaceMetric G; inferInstance
instance : CGroup (G × H) := {}
instance (K : Subgroup G) [c : IsClosed (K : Set G)] : CGroup K := { compact := isCompact_iff_compactSpace.1 c.isCompact, second := inferInstanceAs (SecondCountableTopology (K : Set G)) }
instance (K : Subgroup G) [IsClosed (K : Set G)] [K.Normal] : CGroup (G ⧸ K) := {}

instance {ι : Type} [Countable ι] {G : ι → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, CGroup (G i)] :
    CGroup (∀ i, G i) := {}

namespace Label
variable {u : Label R T} {v : Label R U} {w : Label R V} {P : Label R W} {S : Set R}

theorem Commute.symm (c : u.Commute v) : v.Commute u := fun _ _ => (c _ _).symm
@[simp] theorem Commute.refl (u : Label R T) : u.Commute u := u.commute_apply

theorem commute_iff_in : u.Commute v ↔ v.In (Subring.centralizer (range u)) := by
  rw [Label.Commute, forall_comm]; simp [In, Set.mem_centralizer_iff, commute_iff_eq]

theorem Commute.map_right (c : u.Commute v) {f : U → V} {m} : u.Commute (v.map f m) := commute_iff_in.2 (commute_iff_in.1 c).map
theorem Commute.map_left (c : u.Commute v) {f : T → V} {m} : (u.map f m).Commute v := c.symm.map_right.symm
@[simp] theorem commute_map {f : T → U} {h : T → V} {m k} : (u.map f m).Commute (u.map h k) := (Commute.refl u).map_left.map_right
@[simp] theorem commute_const (t : U) : u.Commute (const R t) := commute_iff_in.2 (in_const (zero_mem _) (one_mem _) t)
@[simp] theorem const_commute (t : U) : (const R t).Commute u := (commute_const t).symm

@[simp] theorem commute_image (φ : R →ₒ R') : (u.image φ).Commute (v.image φ) ↔ u.Commute v := by
  simp [Label.Commute, commute_map_iff φ.injective]

@[simp] theorem commute_smul : (g • u).Commute (g • v) ↔ u.Commute v := by
  simp only [Label.Commute, commute_iff_eq, smul_apply, ← smul_mul', smul_left_cancel_iff]

theorem _root_.GaussianFoundations.Laurent.Apart.labels (h : u ⫫ v) : u.Commute v := fun _ _ => Apart.commute (by apart)

theorem in_of_parts {w : Label R (T × U)} {S : AddSubgroup R} (cl : IsClosed (S : Set R)) (h : ∀ A B, w.map Prod.fst measurable_fst A * w.map Prod.snd measurable_snd B ∈ S) :
    w.In S :=
  w.in_of_generators generateFrom_prod.symm isPiSystem_prod cl (by simpa using h univ univ) <| forall_mem_image2.2 fun A a B b => by
    have := h A B; rwa [map_apply _ a, map_apply _ b, w.mul (measurable_fst a) (measurable_snd b)] at this

theorem apply_prod (w : Label R (T × U)) {A B} (a : MeasurableSet A) (b : MeasurableSet B) :
    w (A ×ˢ B) = w.map Prod.fst measurable_fst A * w.map Prod.snd measurable_snd B := by
  rw [map_apply _ a, map_apply _ b, w.mul (measurable_fst a) (measurable_snd b)]; rfl

theorem ext_parts {w w' : Label R (T × U)} (h : w.map Prod.fst = w'.map Prod.fst) (k : w.map Prod.snd = w'.map Prod.snd) : w = w' :=
  ext_of_generators generateFrom_prod.symm isPiSystem_prod <| forall_mem_image2.2 fun A a B b => by rw [apply_prod _ a b, apply_prod _ a b, h, k]

open Classical in
def pair (u : Label R T) (v : Label R U) : Label R (T × U) :=
  if h : ∃ w : Label R (T × U), w.map Prod.fst = u ∧ w.map Prod.snd = v then h.choose else const R (u.nonempty.some, v.nonempty.some)

@[simp] theorem pair_map {f : W → T} {h : W → U} {m k} : (P.map f m).pair (P.map h k) = P.map (fun t => (f t, h t)) (m.prodMk k) := by
  rw [pair]; split_ifs with e
  · exact ext_parts (e.choose_spec.1.trans (by simp)) (e.choose_spec.2.trans (by simp))
  · exact (e ⟨P.map _ (m.prodMk k), by simp⟩).elim

theorem pair_of_not (c : ¬u.Commute v) : u.pair v = const R (u.nonempty.some, v.nonempty.some) := by
  rw [pair, dite_eq_right]; rintro ⟨w, rfl, rfl⟩; simp at c

theorem in_pair {S : AddSubgroup R} (cl : IsClosed (S : Set R)) (h : ∀ A B, u A * v B ∈ S) : (u.pair v).In S := by
  rw [pair]; split_ifs with e
  · exact in_of_parts cl (by rwa [e.choose_spec.1, e.choose_spec.2])
  · exact in_const S.zero_mem (by simpa using h univ univ) _

theorem In.pair {S : Subring R} (h : u.In S) (k : v.In S) (cl : IsClosed (S : Set R)) : (u.pair v).In S :=
  in_pair (S := S.toAddSubgroup) cl fun _ _ => S.mul_mem (h _) (k _)

theorem Commute.pair_right (h : w.Commute u) (k : w.Commute v) : w.Commute (u.pair v) :=
  commute_iff_in.2 ((commute_iff_in.1 h).pair (commute_iff_in.1 k) (isClosed_centralizer _))

theorem Commute.pair_left (h : u.Commute w) (k : v.Commute w) : (u.pair v).Commute w := (h.symm.pair_right k.symm).symm

section
variable [StandardBorelSpace T] [StandardBorelSpace U]

theorem Commute.pair_fst (c : u.Commute v) {m} : (u.pair v).map Prod.fst m = u := by obtain ⟨w, rfl, rfl⟩ := c.exists_pair; simp
theorem Commute.pair_snd (c : u.Commute v) {m} : (u.pair v).map Prod.snd m = v := by obtain ⟨w, rfl, rfl⟩ := c.exists_pair; simp

theorem Commute.pair_apply (c : u.Commute v) {A B} (a : MeasurableSet A) (b : MeasurableSet B) : u.pair v (A ×ˢ B) = u A * v B := by
  rw [apply_prod _ a b, c.pair_fst, c.pair_snd]

theorem law_pair (h : u ⫫ v) : (u.pair v).law = u.law.prod v.law := .symm <| Measure.prod_eq fun A B a b => by
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness), ENNReal.toReal_mul]
  simp only [← measureReal_def, ← rank, a, b, a.prod b, h.labels.pair_apply a b]
  exact Apart.rank_mul (by apart)

@[simp] theorem image_pair (φ : R →ₒ R') : (u.pair v).image φ = (u.image φ).pair (v.image φ) := by
  by_cases c : u.Commute v
  · obtain ⟨w, rfl, rfl⟩ := c.exists_pair; simp
  · simp [pair_of_not, c]

@[simp] theorem smul_pair : g • u.pair v = (g • u).pair (g • v) := by
  by_cases c : u.Commute v
  · obtain ⟨w, rfl, rfl⟩ := c.exists_pair; simp
  · simp [pair_of_not, c]

theorem pair_apart (h : u ⫫ z) (k : v ⫫ z) : u.pair v ⫫ z := h.of₂ k (by simp +contextual)

theorem exists_triple [StandardBorelSpace V] (uv : u.Commute v) (uw : u.Commute w) (vw : v.Commute w) :
    ∃ P : Label R (T × U × V), P.map (·.1) = u ∧ P.map (·.2.1) = v ∧ P.map (·.2.2) = w := by
  obtain ⟨P, h, k⟩ := (uv.pair_right uw).exists_pair
  exact ⟨P, h, by simpa [← k] using vw.pair_fst (m := measurable_fst), by simpa [← k] using vw.pair_snd (m := measurable_snd)⟩

theorem exists_pi [Finite ι] {T : ι → Type*} [∀ i, MeasurableSpace (T i)] [∀ i, StandardBorelSpace (T i)] (u : ∀ i, Label R (T i))
    (c : ∀ i j, (u i).Commute (u j)) : ∃ P : Label R (∀ i, T i), ∀ i, P.map (· i) = u i := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ P : Label R (∀ i, T i), (∀ i, P.Commute (u i)) ∧ ∀ i ∈ s, P.map (· i) = u i from (this .univ).imp fun _ h => by simpa using h.2
  intro s; induction s using Finset.induction with
  | empty => exact ⟨const R fun i => (u i).nonempty.some, by simp⟩
  | insert i s n h =>
    obtain ⟨P, k, h⟩ := h
    refine ⟨(P.pair (u i)).map (fun p => update p.1 i p.2) measurable_update', fun j => ((k j).pair_left (c i j)).map_left,
      Finset.forall_mem_insert .. |>.2 ⟨by simp [(k i).pair_snd], fun j m => ?_⟩⟩
    conv_rhs => rw [← h j m, ← (k i).pair_fst (m := measurable_fst)]
    simp [show j ≠ i by grind]

end

theorem eq_of_open [TopologicalSpace T] [TopologicalSpace.PseudoMetrizableSpace T] [BorelSpace T] {u' : Label R T}
    (h : ∀ A, IsOpen A → u A * u' A = u A) : u = u' := by
  let _ := TopologicalSpace.pseudoMetrizableSpacePseudoMetric T
  refine ext_of_generators BorelSpace.measurable_eq isPiSystem_isOpen fun A (a : IsOpen A) => ?_
  have t (u : Label R T) := u.tendsto (B := fun n => Metric.thickening (1 / (n + 1)) Aᶜ) (fun _ => Metric.isOpen_thickening.measurableSet)
    a.measurableSet.compl <| .of_forall fun t => by
      by_cases m : t ∈ Aᶜ
      · exact .of_forall fun n => iff_of_true (Metric.self_subset_thickening (by positivity) _ m) m
      · exact (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Metric.eventually_notMem_thickening_of_infEDist_pos
          (by rwa [a.isClosed_compl.closure_eq]))).mono fun n k => iff_of_false k m
  have := tendsto_nhds_unique (((t u).mul (t u')).congr fun n => h _ Metric.isOpen_thickening) (t u)
  simpa [compl _ a.measurableSet, mul_sub, sub_mul, h A a, sub_eq_zero, eq_comm (a := u' A)] using this

instance instOne : One (Label R G) := ⟨const R 1⟩
instance instMul : Mul (Label R G) := ⟨fun a b => (a.pair b).map fun p => p.1 * p.2⟩
instance instInv : Inv (Label R G) := ⟨fun a => a.map (·⁻¹)⟩

set_option linter.unusedSectionVars false
variable {a b c d : Label R G} (φ : R →ₒ R')

theorem one_def : (1 : Label R G) = const R 1 := rfl
theorem mul_def : a * b = (a.pair b).map fun p => p.1 * p.2 := rfl
theorem inv_def : a⁻¹ = a.map (·⁻¹) := rfl
theorem one_eq_map (P : Label R W) : (1 : Label R G) = P.map fun _ => 1 := (P.map_const 1).symm
@[simp] theorem map_mul_map {f h : W → G} {m k} : P.map f m * P.map h k = P.map (fun t => f t * h t) (m.mul k) := by simp [mul_def]
@[simp] theorem inv_map {f : W → G} {m} : (P.map f m)⁻¹ = P.map (fun t => (f t)⁻¹) m.inv := by simp [inv_def]
instance : InvolutiveInv (Label R G) := ⟨by simp [inv_def]⟩

theorem mul_const (t : G) : a * const R t = a.map (· * t) := by
  simpa [map_const] using map_mul_map (P := a) (f := fun x => x) (h := fun _ => t) (m := measurable_id) (k := measurable_const)

theorem const_mul (t : G) : const R t * a = a.map (t * ·) := by
  simpa [map_const] using map_mul_map (P := a) (h := fun x => x) (f := fun _ => t) (m := measurable_const) (k := measurable_id)

instance : MulOneClass (Label R G) where
  one_mul := by simp [one_def, const_mul]
  mul_one := by simp [one_def, mul_const]

@[simp] protected theorem inv_one : (1 : Label R G)⁻¹ = 1 := by simp [inv_def, one_def]
@[simp] theorem image_one : (1 : Label R G).image φ = 1 := image_const ..
@[simp] theorem image_mul : (a * b).image φ = a.image φ * b.image φ := by simp [mul_def]
@[simp] theorem image_inv : a⁻¹.image φ = (a.image φ)⁻¹ := by simp [inv_def]
@[simp] protected theorem smul_inv : g • a⁻¹ = (g • a)⁻¹ := by simp [inv_def]
@[simp] protected theorem smul_one : g • (1 : Label R G) = 1 := smul_const _
@[simp] protected theorem smul_mul : g • (a * b) = g • a * g • b := by simp [mul_def]
theorem mul_apart (h : a ⫫ z) (k : b ⫫ z) : a * b ⫫ z := map_apart (pair_apart h k)
theorem inv_apart (h : a ⫫ z) : a⁻¹ ⫫ z := map_apart h
theorem In.inv (h : a.In S) : a⁻¹.In S := h.map
theorem in_mul {S : AddSubgroup R} (cl : IsClosed (S : Set R)) (h : ∀ A B, a A * b B ∈ S) : (a * b).In S := (in_pair cl h).map
theorem In.mul {S : Subring R} (h : a.In S) (k : b.In S) (cl : IsClosed (S : Set R)) : (a * b).In S := (h.pair k cl).map
theorem Commute.mul_right (h : u.Commute a) (k : u.Commute b) : u.Commute (a * b) := (h.pair_right k).map_right
theorem Commute.mul_left (h : a.Commute u) (k : b.Commute u) : (a * b).Commute u := (h.pair_left k).map_left
@[simp] theorem commute_inv : u.Commute a⁻¹ ↔ u.Commute a := ⟨fun h => inv_inv a ▸ h.map_right, (·.map_right)⟩
@[simp] theorem inv_commute : a⁻¹.Commute u ↔ a.Commute u := ⟨fun h => inv_inv a ▸ h.map_left, (·.map_left)⟩

macro_rules | `(tactic| apart_step) => `(tactic| with_reducible first | apply Label.pair_apart | apply Label.mul_apart | apply Label.inv_apart)

theorem Commute.mul_assoc (ab : a.Commute b) (ac : a.Commute c) (bc : b.Commute c) : a * b * c = a * (b * c) := by
  obtain ⟨P, rfl, rfl, rfl⟩ := exists_triple ab ac bc; simp [_root_.mul_assoc]

structure IsMul (a b c : Label R G) : Prop where
  commute : a.Commute b
  eq : a * b = c

theorem isMul_iff : IsMul a b c ↔ a.Commute b ∧ a * b = c := ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

@[simp] theorem isMul_image : IsMul (a.image φ) (b.image φ) (c.image φ) ↔ IsMul a b c := by
  simp only [isMul_iff, ← image_mul, image_inj, commute_image]

namespace IsMul
variable (h : IsMul a b c)
include h

theorem commute_left : a.Commute c := h.eq ▸ (Commute.refl a).mul_right h.commute
theorem commute_right : b.Commute c := h.eq ▸ h.commute.symm.mul_right (.refl b)
theorem inv : IsMul b⁻¹ a⁻¹ c⁻¹ := by obtain ⟨k, rfl⟩ := h; obtain ⟨P, rfl, rfl⟩ := k.exists_pair; simp [isMul_iff]
theorem div_left : IsMul a⁻¹ c b := by obtain ⟨k, rfl⟩ := h; obtain ⟨P, rfl, rfl⟩ := k.exists_pair; simp [isMul_iff]
theorem div_right : IsMul c b⁻¹ a := by obtain ⟨k, rfl⟩ := h; obtain ⟨P, rfl, rfl⟩ := k.exists_pair; simp [isMul_iff]

theorem map (π : G →* H) {m} : IsMul (a.map π m) (b.map π m) (c.map π m) := by
  obtain ⟨k, rfl⟩ := h; obtain ⟨P, rfl, rfl⟩ := k.exists_pair; simp [isMul_iff]

theorem pair {a' b' c' : Label R H} (h' : IsMul a' b' c') (aa : a.Commute a') (ab : a.Commute b') (ba : b.Commute a') (bb : b.Commute b') :
    IsMul (a.pair a') (b.pair b') (c.pair c') := by
  obtain ⟨k, rfl⟩ := h; obtain ⟨k', rfl⟩ := h'
  obtain ⟨P, p, q⟩ := ((k.pair_right ab).pair_left (ba.symm.pair_right k')).exists_pair
  obtain ⟨A, rfl, rfl⟩ := aa.exists_pair; obtain ⟨B, rfl, rfl⟩ := bb.exists_pair
  simp at p q; simp [isMul_iff, ← p, ← q, Prod.mul_def]

end IsMul

theorem isMul_iff_apply : IsMul a b c ↔
    a.Commute b ∧ ∀ A B C, MeasurableSet A → MeasurableSet B → MeasurableSet C → A * B ⊆ C → a A * b B * c C = a A * b B := by
  refine isMul_iff.trans (and_congr_right fun k => ⟨?_, fun h => eq_of_open fun C o => ?_⟩)
  · rintro rfl A B C ma mb mc s
    rw [← k.pair_apply ma mb, mul_def, map_apply _ mc, Label.mul _ (ma.prod mb) (measurable_mul mc), inter_eq_left.2]
    exact fun p m => s (mul_mem_mul m.1 m.2)
  rw [mul_def, map_apply _ o.measurableSet]
  refine mem_of_local _ (S := (AddMonoidHom.mulRight (c C)).eqLocus (.id R)) (isClosed_eq (continuous_mul_const _) continuous_id) fun p m => ?_
  obtain ⟨A, B, oa, ob, pa, pb, s⟩ := isOpen_prod_iff.1 (o.preimage continuous_mul) p.1 p.2 m
  refine ⟨_, (oa.prod ob).mem_nhds ⟨pa, pb⟩, fun E l e => (?_ : _ * c C = a.pair b E)⟩
  rw [← inter_eq_left.2 (l.trans inter_subset_right), ← Label.mul _ e (oa.prod ob).measurableSet, k.pair_apply oa.measurableSet ob.measurableSet,
    mul_assoc, h A B C oa.measurableSet ob.measurableSet o.measurableSet (mul_subset_iff.2 fun _ x _ y => s (mk_mem_prod x y))]

end Label
end GaussianFoundations.Laurent
