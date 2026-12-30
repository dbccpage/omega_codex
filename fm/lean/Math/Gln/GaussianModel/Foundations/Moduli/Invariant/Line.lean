import Gln.GaussianModel.Foundations.Moduli.Invariant.Field

noncomputable section
namespace GaussianFoundations.Moduli
open Lin.Sub Filter Topology Galois Set Invariants
open Lines (Flags)
variable {Ω : Lin} [Tensor Ω] {α β β' ι κ : Type} [Finite α] [Finite β] [Finite β'] [Finite ι] [Finite κ] {R : Set Site} {t : ℝ}

theorem Invariants.integral_eq {E : Flag (Ω.Sub ι)} (h : E.LawSupportedIn (Icc 0 1)) (Z) : ∫ a in (0 : ℝ)..1, rk (E a ⊓ Z) = E.meanOn Z := by
  obtain ⟨top, bot⟩ := Flag.lawSupportedIn_Icc_iff.1 h
  rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_indicator measurableSet_Ioc, Flag.meanOn]
  congr 1; ext s
  rcases le_or_gt s 0 with l | l
  · simp [l, top_unique (top ▸ E.antitone l)]
  · simp +contextual [l, l.not_ge, bot]

namespace Rough
variable {V : Rough Ω β} {V' : Rough Ω β'} {k : Class Ω}

def HasLeg.gen (h : V.HasLeg t) (a : ℝ × ℝ × ℝ) : h.leg.lin.Sub Unit := h.leg.induce ((V.step a ⊓ V.A t).right Unit)

omit [Tensor Ω] in
theorem HasLeg.lift_gen (h : V.HasLeg t) (p : 0 < t) (a) : h.leg.lift (h.gen a) = (V.step a ⊓ V.A t).right Unit :=
  HasLeg.lift_steps (p := ⟨t, p, fun _ => a⟩) h

theorem HasLeg.eval_eq (h : V.HasLeg t) (p : 0 < t) (o : V.In (On R)) (l : k ≤ On Rᶜ) (e : Expr k (fun _ : ℝ × ℝ × ℝ => Unit) ι) :
    e.eval ((h.times o).toPHom.restrict l) h.gen = (h.leg.lax e.K).relImage (h.leg.induce (V.steps ⟨t, p, fun a => e.g a.1⟩)) := by
  refine congrArg (h.leg.lax e.K).relImage (Lin.Sub.ext fun x => ?_)
  obtain ⟨x, rfl⟩ := h.leg.cls_surjective x
  rw [← h.leg.flat_mem_lift (h.leg.induce _), HasLeg.lift_steps (p := ⟨t, p, _⟩) h, mem_sigma]
  refine (forall_congr' fun a => (h.leg.flat_mem_lift (h.gen (e.g a)) (t := fun i => x ⟨a, i⟩)).symm).trans ?_
  simp only [h.lift_gen p, steps, mem_right, Lin.Sub.mem_pi, Sigma.forall]; rfl

theorem Built.exists_value {Y} (b : V.Built k t ι Y) (h : V.HasLeg t) (p : 0 < t) (o : V.In (On R)) (l : k ≤ On Rᶜ) :
    ∃ (α : Type) (_ : Finite α) (j : α → _) (K : _), k K ∧ V.value ⟨t, p, j⟩ K = Y := by
  suffices ∃ e : Expr k (fun _ : ℝ × ℝ × ℝ => Unit) ι, h.leg.lift (e.eval ((h.times o).toPHom.restrict l) h.gen) = Y by
    obtain ⟨e, rfl⟩ := this
    exact ⟨_, _, fun a => e.g a.1, e.K, e.const, by rw [h.eval_eq p, HasLeg.lift_value (p := ⟨t, p, _⟩) h]⟩
  induction b with
  | @step Y a m =>
    obtain ⟨q, u⟩ : ∃ q, V.step q ⊓ V.A t = Y ⊓ V.A t := by
      have := le_inf_iff.1 (h.le t)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl
      exacts [⟨(a, 0, 0), by simp only [Rough.step]; order⟩, ⟨(t, a, 0), by simp only [Rough.step]; order⟩, ⟨(t, 0, a), by simp only [Rough.step]; order⟩]
    exact (Expr.exists_gen k (fun _ => Unit) q).imp fun e v => by rw [v, h.lift_gen p, u]
  | const c => exact (Expr.exists_const _ c).imp fun e v => by rw [v]; exact lift_lax ..
  | inf _ _ a b =>
    obtain ⟨e, rfl⟩ := a; obtain ⟨e', rfl⟩ := b
    exact (e.exists_inf e').imp fun e v => by rw [v, h.leg.lift_inf]
  | map f _ a => obtain ⟨e, rfl⟩ := a; exact (e.exists_map f).imp fun e v => by rw [v, h.leg.lift_map, mat_eq]
  | comap f _ a => obtain ⟨e, rfl⟩ := a; exact (e.exists_comap f).imp fun e v => by rw [v, h.leg.lift_comap, mat_eq]

omit [Tensor Ω] in
theorem Built₂.built {n Y Y'} (b : V.Built₂ V' k t n ι Y Y') : V.Built k t ι Y := by
  induction b with
  | step m => exact .step (List.mem_map_of_mem (f := Prod.fst) m)
  | const c => exact .const c
  | inf _ _ a b => exact a.inf b
  | map f _ a => exact a.map f
  | comap f _ a => exact a.comap f

omit [Tensor Ω] in
theorem Valid.built_value (h : V.Valid) (p : Pattern α) {K : Ω.Sub (α ⊕ κ)} (c : k K) : V.Built k p.t κ (V.value p K) :=
  let ⟨_, b⟩ := exists_built_steps p; (((b k h h).built.comap _).inf (.const c)).map _

theorem isShadow_iff (r : InvariantExpression Ω ι) (h : V.HasLeg r.p.t) (o : V.In (On R)) (k : On Rᶜ r.rel) (d : Disjoint r.S R) {E} :
    V.IsShadow r.p.t r.S (V.value r.p r.rel) E ↔ Nullstellensatz.IsShadow (On r.S ·) (r.meet V.type) E := by
  have e {Z} (z : On r.S Z) : exc (V.value r.p r.rel ⊓ (Z.left r.κ).tens (V.A r.p.t)) (V.zero.right _) /
      (Nat.card r.κ * exc (V.A r.p.t) V.zero) = r.meet V.type Z := by
    replace z := On.compl z d.symm
    have i := rk_tens (On.indep_compl o.1 (Class.left _ (κ := r.κ) z)).symm
    have a := h.leg.lift_le ((h.leg.lax r.rel).relImage (h.leg.induce (V.steps r.p)))
    have b := h.leg.le_lift ((h.leg.lax r.rel).relImage (h.leg.induce (V.steps r.p)))
    rw [h.lift_value] at a b; rw [tens, rk_left, inf_comm] at i
    rw [r.meet_type h o k z, excess_eq_rank_sub_rank_inf₂, tens, ← inf_assoc, inf_of_le_left (inf_le_of_left_le (b := (Z.left r.κ).left β) a), inf_right_comm, inf_of_le_right b, i]; ring
  constructor
  · rintro ⟨m, s, l, q⟩
    simp only [integral_eq s, e (m _)] at l q
    exact ⟨m, fun z => e z ▸ l _ z, q, by simpa [(Flag.lawSupportedIn_Icc_iff.1 s).1] using (q 0).symm⟩
  · intro i
    have s := i.lawSupportedIn_of_supermodular (Flag.isLat_class _) (r.supermodular h.supermodular)
    exact ⟨i.mem, s, fun Z z => by simpa only [e z, integral_eq s] using i.le z, fun b => by simpa only [e (i.mem b), integral_eq s] using i.eq b⟩

theorem HasLeg.of_part (h : V'.HasLeg t) (f : Mat β β')
    (e : V = ⟨V'.zero.comap f, V'.unit, fun t => (V'.A t).comap f, fun t => (V'.x t).comap f, fun t => (V'.m t).comap f⟩)
    (full : exc (V.A t) V.zero = exc (V'.A t) V'.zero) : V.HasLeg t ∧ ∀ {α : Type} [Finite α] (p : Pattern α), p.t = t → V.type p = V'.type p := by
  have m : Monotone (comap (L := Ω) f) := fun _ _ => comap_mono f
  have v : V.Valid := e ▸ ⟨h.unit_pos, m.comp h.mono, m.comp_antitone h.anti_x, m.comp_antitone h.anti_m, fun t => m (h.zero_le t), fun t => m (h.le t)⟩
  have h' : V.HasLeg t := ⟨v, (v.zero_le_A t).lt_of_ne fun e => h.pos.ne' (by rw [← full, e, excess_self₃])⟩
  refine ⟨h', ?_⟩
  rintro α _ p rfl; ext K
  obtain ⟨R, r, o, o'⟩ := Site.exists_large (v.eventually_on.and h.eventually_on)
  obtain ⟨g, k⟩ := exists_on_compl r K
  rw [← V.type_perm p g, ← V'.type_perm p g]; generalize perm g K = K at k
  have z : (V'.zero.right α).comap (f.right α) = V.zero.right α := by ext; simp [e]
  have a : ((V'.A p.t).right α).comap (f.right α) = (V.A p.t).right α := by ext; simp [e]
  have key (Y : h.leg.lin.Sub α) : V.zero.right α ≤ (h.leg.lift Y).comap (f.right α) ∧
      exc ((h.leg.lift Y).comap (f.right α)) (V.zero.right α) = exc (V.A p.t) V.zero * rk Y := by
    have l := comap_mono (f.right α) (h.leg.le_lift Y); have l' := comap_mono (f.right α) (h.leg.lift_le Y)
    have u := excess_comap_le₄ (f.right α) ((V'.A p.t).right α) (h.leg.lift Y)
    refine ⟨z ▸ l, ?_⟩
    rw [full, ← h.excess_tripod_lift, ← z]; refine (excess_comap_le₄ ..).antisymm ?_
    rw [excess_of_ge₂ l', excess_of_ge₂ (h.leg.lift_le Y), a] at u
    rw [excess_of_ge₂ h.lt.le, excess_of_ge₂ h'.lt.le] at full
    rw [excess_of_ge₂ l, excess_of_ge₂ (h.leg.le_lift Y), z]; simp only [rk_right] at u ⊢; linear_combination u - Nat.card α * full
  have c : h'.leg.lift (h'.leg.lax K) = (h.leg.lift (h.leg.lax K)).comap (f.right α) := by
    refine eq_of_le_of_rk_le ?_ ?_
    · rw [lift_lax, lift_lax]
      refine sup_le (fun x m => mem_comap.2 (SetLike.le_def.1 le_sup_left ?_)) (z.ge.trans (comap_mono _ le_sup_right))
      exact ⟨mem_left.2 fun b => by simpa [Mat.app_pi] using f.app_mem (mem_left.1 m.1) b, a.ge m.2⟩
    · have u := (key (h.leg.lax K)).2; have w := h'.excess_tripod_lift (h'.leg.lax K)
      rw [excess_of_ge₂ (key _).1, show rk (h.leg.lax K) = _ from (h.times o').rk_eq k] at u
      rw [excess_of_ge₂ (h'.leg.le_lift _), show rk (h'.leg.lax K) = _ from (h'.times o).rk_eq k] at w; linarith
  rw [h'.type_eq o k, h.type_eq o' k]; refine mul_left_cancel₀ h'.pos.ne' ?_
  rw [← (key _).2, ← h'.excess_tripod_lift, Subquot.lift_inf, Subquot.lift_inf, Lin.Sub.comap_inf, c, h.lift_steps, h'.lift_steps]
  congr 2; ext; simp [e, steps, Rough.step]

end Rough

variable [Complete Ω] [Tripod.Theory] (A : Flags Ω) [a : A.IsLine]

theorem Invariants.type_truncate {F} (p : 0 < t) (full : exc ((truncate A F).A t) (truncate A F).zero = A.unit * t) : (truncate A F).HasLeg t ∧
    ∀ {ι : Type} [Finite ι] (r : InvariantExpression Ω ι), r.p.t = t → r.meet (truncate A F).type = r.meet (.lim atTop (truncate A)) := by
  have c := Tripod.cauchy_truncate A
  have : ∀ᶠ G in atTop, (truncate A F).HasLeg t ∧ ∀ {α : Type} [Finite α] (p : Pattern α), p.t = t → (truncate A F).type p = (truncate A G).type p := by
    filter_upwards [Tripod.Truncations.full a.tripod p.le, c.approx (α := Unit) ⟨t, p, 0⟩ one_pos, eventually_ge_atTop F] with G e h l
    exact h.1.of_part (.push fun i => ⟨i.1, l i.2⟩) (by simp only [truncate, Lines.Ind.on, ← Lines.Ind.part_comp]; rfl) (full.trans e.symm)
  refine ⟨this.exists.choose_spec.1, fun r e => ?_⟩
  have e K := tendsto_nhds_unique (c.tendsto_type r.p K) (tendsto_const_nhds.congr' (this.mono fun _ h => congrFun (h.2 _ e) K))
  ext; simp only [InvariantExpression.meet_eq, e]

theorem invariants_eq (k : SubField Ω) : invariants k A = (TripodRankType.lim atTop (truncate A)).field k := by
  have i := (Tripod.cauchy_truncate A).lim_in (F := ⊤) (by simp [Rough.In])
  refine le_antisymm (sInf_le ⟨TripodRankType.le_field, ?_⟩) (le_sInf fun M h => TripodRankType.field_le h.1 fun ι _ r m s => ?_)
  · rintro t p F full ι _ E ⟨κ, _, _, R, S, Y, -, c, d, o, b, s⟩
    obtain ⟨h, e⟩ := type_truncate A p full
    obtain ⟨α, _, j, K, m, rfl⟩ := b.exists_value h p o inf_le_right
    let r : InvariantExpression Ω ι := ⟨⟨t, p, j⟩, K, S, c⟩
    rw [← ((Rough.isShadow_iff r h o m.2 d).1 s).shadowOf_eq, e r rfl]; exact TripodRankType.shadow_mem r m.1
  · obtain ⟨F, full⟩ := (Tripod.Truncations.full a.tripod r.p.pos.le).exists
    obtain ⟨l, e⟩ := type_truncate A r.p.pos full
    obtain ⟨R, c, o⟩ := l.exists_on
    obtain ⟨T, t, o'⟩ := exists_on r.rel
    obtain ⟨g, d⟩ := Site.exists_disjoint (r.countable.union t) c
    rw [image_union, disjoint_union_right] at d
    replace o' := On.compl (On.image o' g) d.2
    rw [← M.perm_iff g, ← r.shadow_copy i]
    exact h.2 _ r.p.pos F full ι _ ⟨r.κ, _, inferInstance, R, _, _, c, r.countable.image g, d.1.symm, o, l.built_value r.p ⟨k.perm_mem g m, o'⟩,
      (Rough.isShadow_iff (r.copy g) l o o' d.1.symm).2 (e (r.copy g) rfl ▸ (r.copy g).isShadow i)⟩ s

end GaussianFoundations.Moduli
