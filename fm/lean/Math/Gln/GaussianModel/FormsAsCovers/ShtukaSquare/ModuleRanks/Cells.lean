import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Main

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks
open Grand GaussianFoundations GaussianFoundations.Galois 𝔸 Diagonal Hodge Different Filter Topology FormsAsCovers.Blur.True
open Matrix hiding vec
open GaussianFoundations.Ideles (Adele)
open scoped MatrixGroups Pointwise
variable {n q : ℕ} [HasField n] [Fact q.Prime] (ι : Fld n →+* ℚ_[q])

theorem exists_component : ∃ φ : Adele (Fld n) →+* ℚ_[q], Continuous φ ∧ ∀ x, part ι (adelicCoordinates n x) = φ ∘ x := by
  let e := Restriction.adele n
  let f : 𝔸 →+* ℚ_[q] := (𝔸.ev q).comp (.snd ℝ 𝔸f)
  let φ : Adele (Fld n) →+ ℚ_[q] := .mk' (fun x => ∑ a, ι (fieldBasis n a) * f (e.repr x a)) (by simp [mul_add, Finset.sum_add_distrib])
  have lift (r x) : φ (e.lift r * x) = f r * φ x := by simp [φ, e.repr_lift_mul, Finset.mul_sum, mul_left_comm]
  have emb (c) : φ (e.emb c) = ι c := LinearMap.congr_fun ((fieldBasis n).ext (f₁ := (φ.comp e.emb.toAddMonoidHom).toRatLinearMap) (f₂ := ι.toAddMonoidHom.toRatLinearMap)
    fun a => by simp [φ, e.repr_basis, Pi.single_apply]) c
  have cont : Continuous fun x => ∑ a, ι (fieldBasis n a) * f (e.repr x a) := continuous_finsetSum _ fun a _ =>
    continuous_const.mul ((continuous_ev q).comp (continuous_snd.comp ((continuous_apply a).comp (adeleCoordEquiv n).continuous)))
  refine ⟨{ φ with map_one' := by simpa using emb 1, map_mul' x y := ?_ }, cont, fun x => funext fun i => ?_⟩
  · change φ _ = φ x * φ y
    induction x using e.induction with
    | add _ _ h k => simp only [add_mul, map_add, h, k]
    | pure r c => induction y using e.induction with
      | add _ _ h k => simp only [mul_add, map_add, h, k]
      | pure r' c' => rw [mul_mul_mul_comm, ← map_mul, ← map_mul, lift, lift, lift, emb, emb, emb, map_mul, map_mul]; ring
  change ∑ j, proj ι i j * f (adelicCoordinates n x j) = φ (x i)
  rw [← (restrictionIndexEquiv n).sum_comp, Fintype.sum_prod_type]; simp [proj_restrictionIndexEquiv]; rfl

theorem lift_resMat {φ : Adele (Fld n) →+* ℚ_[q]} (h : ∀ x, part ι (adelicCoordinates n x) = φ ∘ x) (A) :
    (∀ v, part ι (resMat n A *ᵥ v) = A.map φ *ᵥ part ι v) ∧ ∀ y, resMat n A *ᵥ lift ι y = lift ι (A.map φ *ᵥ y) := by
  have key (A) : ∀ v, part ι (resMat n A *ᵥ v) = A.map φ *ᵥ part ι v := (adelicCoordinates n).surjective.forall.2 fun x => by
    rw [resMat_adelicCoordinates, h, h]; exact funext (φ.map_mulVec A x)
  have adj : ∀ x v, (twist n).1 *ᵥ x ⬝ᵥ resMat n A *ᵥ v = (twist n).1 *ᵥ resMat n Aᵀ *ᵥ x ⬝ᵥ v := (adelicCoordinates n).surjective.forall₂.2 fun x v => by
    rw [resMat_adelicCoordinates, resMat_adelicCoordinates, dotProduct_comm, dotProduct_comm (_ *ᵥ _), ← adelicLinearForm₂_dot, ← adelicLinearForm₂_dot, dotProduct_mulVec, vecMul_transpose]
  refine ⟨key A, fun y => dotProduct_eq _ _ ((mulEquiv (twist n)).surjective.forall.2 fun x => ?_)⟩
  change _ ⬝ᵥ (twist n).1 *ᵥ x = _ ⬝ᵥ (twist n).1 *ᵥ x
  rw [dotProduct_comm, adj, dotProduct_comm (lift ι _), twist_dot_lift, twist_dot_lift, key, dotProduct_mulVec, transpose_map, mulVec_transpose]

def component : Adele (Fld n) →+* ℚ_[q] := (exists_component ι).choose

theorem part_acoord (x) : part ι (adelicCoordinates n x) = component ι ∘ x := (exists_component ι).choose_spec.2 x

def marker : Fin (frank n) → Adele (Fld n) := (adelicCoordinates n).symm (lift ι 1)

theorem mul_marker (x) : adelicCoordinates n (x * marker ι) = lift ι (component ι ∘ x) := by
  have := (lift_resMat ι (part_acoord ι) (diagonal x)).2 1
  rw [← (adelicCoordinates n).apply_symm_apply (lift ι 1), resMat_adelicCoordinates] at this
  convert this using 2 <;> funext i <;> simp [mulVec_diagonal, marker]

theorem component_marker {q' : ℕ} [Fact q'.Prime] (ι' : Fld n →+* ℚ_[q']) (i) : component ι (marker ι' i) = part ι (lift ι' 1) i := by
  rw [← (adelicCoordinates n).apply_symm_apply (lift ι' 1), part_acoord]; rfl

variable [NeZero n] [NeZero (2 * frank n - 2)]

omit [NeZero n] in
theorem exists_place : ∃ v, ∀ x y, component ι x = component ι y → GaussianFoundations.Ideles.ev v x = GaussianFoundations.Ideles.ev v y := by
  let i : Fin (frank n) := ⟨0, two_pos.trans_le Bridge.two_le⟩
  obtain ⟨v, z⟩ : ∃ v, GaussianFoundations.Ideles.ev v (marker ι i) ≠ 0 := by
    by_contra! h
    have : marker ι i = 0 := GaussianFoundations.Ideles.Adele.ext (by simp [marker, adelicCoordinates_symm_apply, lift_apply, Prod.mk_zero_zero]) (by simpa)
    simpa [this] using component_marker ι ι i
  refine ⟨v, fun x y e => mul_right_cancel₀ z ?_⟩
  have := (adelicCoordinates n).injective ((mul_marker ι fun _ => x).trans ((congrArg _ (funext fun _ => e)).trans (mul_marker ι fun _ => y).symm))
  simpa using congrArg (GaussianFoundations.Ideles.ev v) (congrFun this i)

omit [NeZero n] [NeZero (2 * frank n - 2)] in
instance instSecondCountableTopologySpecialLinearGroupFinPadic {k} : SecondCountableTopology SL(k, ℚ_[q]) :=
  have : SecondCountableTopology (Matrix (Fin k) (Fin k) ℚ_[q]) := inferInstanceAs (SecondCountableTopology (Fin k → Fin k → ℚ_[q]))
  (IsEmbedding.subtypeVal (p := fun A : Matrix (Fin k) (Fin k) ℚ_[q] => A.det = 1)).secondCountableTopology

theorem place_ne {q' : ℕ} [Fact q'.Prime] (ι' : Fld n →+* ℚ_[q']) (ne : q ≠ q') : (exists_place ι).choose ≠ (exists_place ι').choose := fun e => by
  have a := (exists_place ι).choose_spec (marker ι' ⟨0, two_pos.trans_le Bridge.two_le⟩) 0
  have b := (exists_place ι').choose_spec (marker ι' ⟨0, two_pos.trans_le Bridge.two_le⟩) 1
  rw [e] at a
  simpa using (a (by simp [component_marker, part_lift_ne _ _ ne])).symm.trans (b (by simp [component_marker]))

variable {P : Type} [Fintype P] [DecidableEq P] {q : P → ℕ} [∀ p, Fact (q p).Prime] (ι : ∀ p, Fld n →+* ℚ_[q p]) (inj : q.Injective)

instance {k m} : Countable (Depth q k m) := by
  choose s e using fun l : Depth q k m =>
    eq_sUnion_finset_of_isTopologicalBasis_of_isCompact_open _ (TopologicalSpace.isBasis_countableBasis _) _ l.isCell.compact l.isCell.isOpen
  exact Function.Injective.countable (f := s) fun a b h => Depth.ext (SetLike.coe_injective (by rw [e, e, h]))

theorem group_le {q : Bool → ℕ} [∀ p, Fact (q p).Prime] (ι : ∀ p, Fld n →+* ℚ_[q p]) (inj : q.Injective) {g}
    (m : g ∈ Periods.group (exists_place (ι true)).choose (exists_place (ι false)).choose) : ∃ h, (labels ι inj h).1 = g := by
  obtain ⟨g, ⟨det, arch, away⟩, rfl⟩ := Periods.mem_group.1 m
  let h : Special q (frank n) := fun p => .map (component (ι p)) ⟨g, congrArg Units.val det⟩
  have ne := inj.ne (Bool.false_ne_true)
  refine ⟨Pi.mulSingle true (h true) * Pi.mulSingle false (h false), Units.ext (ext_iff_mulVec.2 ((adelicCoordinates n).surjective.forall.2 fun x => ?_))⟩
  have z {S : Type} [CommRing S] (ψ : Adele (Fld n) →+* S) (e : g.1.map ψ = 1) (i) : ψ ((g.1 *ᵥ x - x) i) = 0 := by simp [ψ.map_mulVec, e]
  have key : g.1 *ᵥ x - x = (g.1 *ᵥ x - x) * (marker (ι false) + marker (ι true)) := funext fun i => GaussianFoundations.Ideles.Adele.ext
    (by rw [Pi.mul_apply, map_mul, z _ (congrArg Units.val arch), zero_mul]) fun w => by
      rw [Pi.mul_apply, map_mul]
      by_cases! k : ∃ p, w = (exists_place (ι p)).choose
      · obtain ⟨p, rfl⟩ := k
        rw [(exists_place (ι p)).choose_spec ((marker (ι false) + marker (ι true)) i) 1 (by cases p <;> simp [component_marker, part_lift_ne _ _ ne, part_lift_ne _ _ ne.symm]), map_one, mul_one]
      rw [z _ (congrArg Units.val (away w (k _) (k _))), zero_mul]
  replace key := congrArg (adelicCoordinates n) key
  have comp (p) : component (ι p) ∘ (g.1 *ᵥ x - x) = (h p).1 *ᵥ part (ι p) (adelicCoordinates n x) - part (ι p) (adelicCoordinates n x) := by
    rw [part_acoord]; exact funext fun i => (map_sub ..).trans (congrArg (· - _) (RingHom.map_mulVec ..))
  rw [mul_add, map_add, mul_marker, mul_marker, comp, comp, map_sub (adelicCoordinates n), sub_eq_iff_eq_add'] at key
  rw [map_mul, labels_single, labels_single, Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec, label_mulVec, label_mulVec, map_add (part _), part_lift_ne _ _ ne.symm,
    add_zero, restrictScalarsGL_adelicCoordinates, key, add_assoc]

omit [NeZero (2 * frank n - 2)] in
theorem exists_cell {U : Set (Label n)} (h : U ∈ 𝓝 1) : ∃ E ⊆ U, IsCompact E ∧ 1 ∈ E ∧ (∀ p, E ⊆ away (ι p)) ∧ E ⊆ Subtype.val ⁻¹' special n ∧
    ∀ V ∈ 𝓝 1, ∃ U' ∈ 𝓝 1, U' ∩ Subtype.val ⁻¹' special n ⊆ labels ι inj '' V * E := by
  let up (g : special n) := (resEquiv n).symm ⟨g, special_le g.2⟩
  have res (g) : resGL n (up g) = g := restrictScalarsGL_symm ..
  have det (g) : (up g).1.det = 1 := by
    obtain ⟨x, m, k⟩ := g.2
    rw [← restrictScalarsGL_injective n (k.trans (res g).symm)]; exact congrArg Units.val m
  let c (g : special n) : Special q (frank n) := fun p => .map (component (ι p)) ⟨_, det g⟩
  have cc : Continuous c := continuous_pi fun p => ((Units.continuous_val.comp ((resEquiv n).symm.continuous.comp (continuous_subtype_val.subtype_mk _))).matrix_map
    (exists_component (ι p)).choose_spec.1).subtype_mk _
  have c1 : c 1 = 1 := funext fun p => Subtype.ext <| show (up 1).1.map (component (ι p)) = 1 by rw [show up 1 = 1 from map_one (resEquiv n).symm]; simp
  let i (g : special n) : Label n := ⟨g, special_le g.2, absDet_special _ g.2⟩
  let x (g) := (labels ι inj (c g))⁻¹ * i g
  have cx : Continuous x := ((continuous_labels ι inj).comp cc).inv.mul (continuous_subtype_val.subtype_mk _)
  have x1 : x 1 = 1 := by simp only [x, c1, map_one, inv_one, one_mul]; rfl
  have closed : IsClosed (special n : Set (GL (Fin n) 𝔸)) := by
    have := ((isClosed_linearGL n).isClosedEmbedding_subtypeVal.comp (resEquiv n).toHomeomorph.isClosedEmbedding).isClosedMap _
      (isClosed_eq Matrix.GeneralLinearGroup.continuous_det (continuous_const (y := 1)))
    exact (congrArg IsClosed (Set.image_congr' (val_resEquiv n))).mp this
  have : LocallyCompactSpace (special n) := closed.locallyCompactSpace
  obtain ⟨K, near, sub, compact⟩ := local_compact_nhds (cx.tendsto' 1 1 x1 h)
  refine ⟨x '' K, Set.image_subset_iff.2 sub, compact.image cx, ⟨1, mem_of_mem_nhds near, x1⟩, fun p => Set.image_subset_iff.2 fun g _ => ?_,
    Set.image_subset_iff.2 fun g _ => (special n).mul_mem (inv_mem (labels_mem (H := (special n).subgroupOf _) ι inj fun _ => label_special ..)) g.2, fun V m => ?_⟩
  · change (labels ι inj (c g))⁻¹ * i g ∈ away (ι p)
    rw [labels_eq ι inj _ p, _root_.mul_inv_rev, mul_assoc, ← map_inv (label _)]
    refine mul_mem (inv_mem (labels_mem_away ι inj (by simp))) ?_
    have ⟨a, b⟩ := lift_resMat (ι p) (part_acoord _) (up g).1
    rw [← val_restrictScalarsGL, res] at a b
    have inv (y) : ((c g p)⁻¹).toGL.1 *ᵥ (up g).1.map (component (ι p)) *ᵥ y = y := (mulVec_mulVec ..).trans ((congrArg (·.1 *ᵥ y) (inv_mul_cancel (c g p))).trans (one_mulVec y))
    have eq (v) : (label (ι p) (c g p)⁻¹ * i g).1.1 *ᵥ v = (embed (ι p) ((c g p)⁻¹).toGL).1 *ᵥ g.1.1 *ᵥ v := (mulVec_mulVec ..).symm
    exact ⟨fun v => by rw [eq, part_embed, a, inv], fun y => by rw [eq, b, embed_mulVec, part_lift, inv, map_sub, add_sub_cancel]⟩
  obtain ⟨W, nhds, le⟩ := (mem_nhds_subtype ..).1 (inter_mem near (cc.tendsto' 1 1 c1 m))
  exact ⟨Subtype.val ⁻¹' W, continuous_subtype_val.tendsto (1 : Label n) nhds, fun g k =>
    have l := @le ⟨g, k.2⟩ k.1; ⟨_, ⟨_, l.2, rfl⟩, _, ⟨_, l.1, rfl⟩, mul_inv_cancel_left ..⟩⟩

end FormsAsCovers.Blur.ModuleRanks
