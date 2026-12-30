import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.ValuedFields.Fibre
import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.ValuedFields.IntegralOperators
import Gln.GaussianModel.Foundations.Laurent.RichFields.Basic

noncomputable section
namespace SteinbergForms.Absolute.Valued
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology
open GaussianFoundations.Laurent (Op Sym Lies Nominal exists_lies)
open scoped GaussianFoundations.Laurent
variable {R X : Type} [Ring R] [MulSemiringAction Sym R] {k N : Lin} [Tensor k] [Ranked N] {S : Set Site}

theorem exists_countable_perm (c : S.Countable) (g : Sym) : ∃ (h : Sym) (U : Set Site), U.Countable ∧ (∀ s ∈ S, h s = g s) ∧ ∀ s ∈ Uᶜ, h s = s := by
  classical
  let U := ⋃ n : ℤ, ⇑(g ^ n) ⁻¹' S
  have i s : g s ∈ U ↔ s ∈ U := by
    simp only [U, Set.mem_iUnion]; exact (Equiv.addRight 1).exists_congr (by simp [zpow_add_one])
  exact ⟨.ofSubtype (g.subtypePerm i), U, Set.countable_iUnion fun _ => c.preimage (Equiv.injective _),
    fun s m => Equiv.Perm.ofSubtype_subtypePerm_of_mem _ (Set.mem_iUnion.2 ⟨0, m⟩), fun s m => Equiv.Perm.ofSubtype_apply_of_not_mem _ m⟩

theorem norm_inside (a b c : Op N) : ‖a * b * c‖ ≤ ‖b‖ := (Op.rank_le_left ..).trans (Op.rank_le_right ..)

theorem exists_swap {C : SubField k} (r : C.Rich) (s : Finset (Op k)) (o : ∀ a : Op k, old C a.graph) (g : Sym) (c : S.Countable) (f : ∀ s ∈ S, g s = s)
    {ε : ℝ} (p : 0 < ε) : ∃ θ : (Op k)ˣ, C θ.1.graph ∧ Lies Sᶜ θ.1 ∧ ∀ a ∈ s, ‖a - θ⁻¹ * g • a * θ‖ ≤ ε := by
  obtain ⟨_, m, o, i, d⟩ := r.exists_swap_family (X := fun a : s => a.1.graph) (fun _ => o _) g c f p
  obtain ⟨_, ⟨θ, rfl⟩, rfl⟩ := Op.exists_unit i
  refine ⟨θ, m, Op.lies_iff.2 o, fun a n => ?_⟩
  have := d ⟨a, n⟩
  rw [(Op.turn_graph (y := θ.1 * a * θ⁻¹.1) θ.isUnit).2 (by simp), ← Op.graph_smul, Op.dist_graph] at this
  rw [show a - θ⁻¹.1 * g • a * θ = θ⁻¹.1 * (θ.1 * a * θ⁻¹.1 - g • a) * θ by simp [mul_sub, sub_mul, mul_assoc]]
  exact (norm_inside ..).trans (by linarith)

theorem exists_lies_of_generators [MulAction Sym X] [Nominal X] {γ : X → R} (e : ∀ (g : Sym) x, γ (g • x) = g • γ x) {r} (m : r ∈ Subring.closure (.range γ)) :
    ∃ S : Set Site, S.Countable ∧ Lies S r ∧ ∀ g : Sym, g • r ∈ Subring.closure (γ '' {x | Lies (g '' S) x}) := by
  obtain ⟨S, c, m⟩ : ∃ S : Set Site, S.Countable ∧ r ∈ Subring.closure (γ '' {x | Lies S x}) := by
    have mono {S T : Set Site} (l : S ⊆ T) := Subring.closure_mono (Set.image_mono (f := γ) (s := {x | Lies S x}) (t := {x | Lies T x}) fun _ h => Lies.mono h l)
    induction m using Subring.closure_induction with
    | mem _ m => obtain ⟨x, rfl⟩ := m; exact (exists_lies x).imp fun _ h => ⟨h.1, Subring.subset_closure ⟨x, h.2, rfl⟩⟩
    | zero | one => exact ⟨∅, by simp⟩
    | neg _ _ a => simpa using a
    | add _ _ _ _ a b => obtain ⟨S, c, a⟩ := a; obtain ⟨T, d, b⟩ := b; exact ⟨_, c.union d, add_mem (mono le_sup_left a) (mono le_sup_right b)⟩
    | mul _ _ _ _ a b => obtain ⟨S, c, a⟩ := a; obtain ⟨T, d, b⟩ := b; exact ⟨_, c.union d, mul_mem (mono le_sup_left a) (mono le_sup_right b)⟩
  refine ⟨S, c, ⟨S, .rfl, c, fun g f => RingHom.eqOn_set_closure (f := MulSemiringAction.toRingHom _ _ g) (g := .id R) ?_ m⟩,
    fun g => (Subring.closure_le (t := .comap (MulSemiringAction.toRingHom _ R g) (.closure (γ '' {x | Lies (g '' S) x})))).2 ?_ m⟩
  · rintro _ ⟨x, l, rfl⟩; simp [← e, Lies.fixed l f]
  · rintro _ ⟨x, l, rfl⟩; exact Subring.subset_closure ⟨_, Lies.image l g, e g x⟩

theorem commute_of_generators [MulAction Sym X] [Nominal X] {γ : X → R} (e : ∀ (g : Sym) x, γ (g • x) = g • γ x) (m : ∀ r, r ∈ Subring.closure (.range γ))
    (c : ∀ {x y}, x ⫫ y → Commute (γ x) (γ y)) {a b : R} : a ⫫ b → Commute a b := by
  rintro ⟨_, ⟨S, l, s, f⟩, T, l', t, f'⟩
  obtain ⟨A, p, -, u⟩ := exists_lies_of_generators e (m a)
  obtain ⟨B, q, -, v⟩ := exists_lies_of_generators e (m b)
  obtain ⟨g, h, i, j, d⟩ := Site.exists_move_apart s t p q (disjoint_compl_right.mono l l')
  have key {s : Set R} {a b} (m : a ∈ Subring.closure s) (h : ∀ a ∈ s, Commute b a) : Commute b a :=
    (Subring.closure_le (t := .centralizer {b})).2 (fun a m _ e => e ▸ h a m) m b rfl
  rw [← f g i, ← f' h j]
  exact key (v h) (Set.forall_mem_image.2 fun y n => (key (u g) (Set.forall_mem_image.2 fun x m => c (Lies.apart n m d.symm))).symm)

theorem Exchangeable.of_constants [Complete k] [IsRich k] [Nominal R] (comm : ∀ {a b : R}, a ⫫ b → Commute a b) (α : Op k →+* R) (e : ∀ (g : Sym) b, α (g • b) = g • α b)
    (h : ∀ r, r ∈ Subring.closure {r : R | ∀ U : Set Site, U.Countable → ∀ ε > 0, ∃ a b q, Lies Uᶜ q ∧ ∀ T : Mod R, ‖T.act (r - α a * q * α b)‖ ≤ ε}) :
    Exchangeable R := by
  refine ⟨comm, fun {ι _ K} T g₀ y => ?_⟩
  obtain ⟨s, y'⟩ := y.formula.exists_finset
  obtain ⟨S, c, l⟩ := exists_lies fun a : s => a.1
  obtain ⟨g, U, u, same, fix⟩ := exists_countable_perm c g₀
  rw [show K (T.copy g₀) = K (T.copy g) from y'.agree (fun a m => ((l.apply ⟨a, m⟩).congr same).symm) T]
  choose V sub count lies using fun r : {r : R // Lies Uᶜ r} => r.2.exists_countable
  choose θ _ off near using fun i : Finset (Op k) × Finset {r : R // Lies Uᶜ r} × ℕ =>
    exists_swap rich_top i.1 (fun _ => Nullstellensatz.Constants.le_baseConstantPart trivial) g (i.2.1.countable_toSet.biUnion fun r _ => count r)
      (fun s m => fix s (Set.iUnion₂_subset (fun r _ => sub r) m)) (Nat.one_div_pos_of_nat (n := i.2.2))
  let 𝓕 : Filter (Finset (Op k) × Finset {r : R // Lies Uᶜ r} × ℕ) := atTop ×ˢ atTop ×ˢ atTop
  let η i := Units.map (T.act.comp α).toMonoidHom (θ i)
  let f i : R →+* Op T.N := (MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct (η i)⁻¹)).comp (T.copy g).act
  have eq i r : f i r = T.act (α (θ i)⁻¹.1 * g • r * α (θ i)) := by simp [f, η, ConjAct.units_smul_def]
  let P r := ∀ ε > 0, ∀ᶠ i in 𝓕, ‖T.act r - f i r‖ ≤ ε
  have two {a b c} (p : P a) (q : P b) (l : ∀ i, ‖T.act c - f i c‖ ≤ ‖T.act a - f i a‖ + ‖T.act b - f i b‖) : P c := fun ε z => by
    filter_upwards [p _ (half_pos z), q _ (half_pos z)] with i _ _; linarith [l i]
  have mul {a b} (p : P a) (q : P b) : P (a * b) := two p q fun i => by
    grw [← Op.rank_le_left (T.act a - _) (T.act b), ← Op.rank_le_right (f i a) (T.act b - _), ← Op.rank_add_le]; simp [mul_sub, sub_mul]
  have small b : ‖T.act (α b)‖ ≤ ‖b‖ := hasBases_id.norm_le ((T.act.comp α).comp (Subring.subtype _)) ⟨b, mem_integralOperators_id b⟩
  have const b : P (α b) := fun ε z => by
    filter_upwards [(eventually_ge_atTop {b}).prod_inl _, ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds z)).prod_inr _).prod_inr _] with i m l
    rw [eq, ← e, ← map_mul, ← map_mul, ← map_sub, ← map_sub]
    exact (small _).trans ((near i b (by simpa using m)).trans l)
  have far {q} (l : Lies Uᶜ q) : P q := fun ε z => by
    filter_upwards [((eventually_ge_atTop {⟨q, l⟩}).prod_inl _).prod_inr _] with i m
    have := comm (((lies ⟨q, l⟩).mono (Set.subset_biUnion_of_mem (by simpa using m))).apart ((off i).of (y := α (θ i)) (by simp +contextual [← e])) disjoint_compl_right)
    rw [eq, l.fixed fix, mul_assoc, this, ← mul_assoc, ← map_mul]; simpa [← Op.rk_range] using z.le
  have all r : P r := by
    induction h r using Subring.closure_induction with
    | zero => simpa using const 0
    | one => simpa using const 1
    | neg _ _ p => simpa using mul (const (-1)) p
    | mul _ _ _ _ p q => exact mul p q
    | add _ _ _ _ p q => exact two p q fun i => by simpa only [map_add, add_sub_add_comm] using Op.rank_add_le ..
    | mem r m =>
      intro ε z
      obtain ⟨a, b, q, l, d⟩ := m U u (ε / 3) (by positivity)
      filter_upwards [mul (mul (const a) (far l)) (const b) (ε / 3) (by positivity)] with i n
      generalize α a * q * α b = t at d n
      rw [show T.act r - f i r = T.act (r - t) + (T.act t - f i t) + -1 * f i (r - t) by simp]
      grw [Op.rank_add_le, Op.rank_add_le, Op.rank_le_right, d T, n, show ‖f i (r - t)‖ ≤ _ from d ⟨_, f i⟩]; linarith
  refine y.rk_of_conj (l := 𝓕) (θ := η) fun r => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε z => (all r ε z).mono fun i l => ?_
  exact mem_closedBall_zero_iff.2 ((Real.norm_of_nonneg (rk_nonneg _)).trans_le l)

end SteinbergForms.Absolute.Valued
