import Gln.GaussianModel.Ramanujan.Field.DeFinetti.SumOverOrders
import Gln.GaussianModel.Ramanujan.Field.DeFinetti.IndependentTests
import Gln.GaussianModel.Ramanujan.Field.DeFinetti.SymmetricSystemField

noncomputable section
namespace RamanujanBound.DeFinettiTheory
open GaussianFoundations Lin.Sub Filter Equiv
open GaussianFoundations.Laurent (Op OpField Lies)

variable {π σ g : Perm Site} {S T : Set Site}

theorem moved_conj (g π : Perm Site) : moved (g * π * g⁻¹) = g '' moved π := by ext; simp [moved, ← Equiv.eq_symm_apply]

theorem moved_inv (π : Perm Site) : moved π⁻¹ = moved π := by ext; simp [moved, Equiv.symm_apply_eq, eq_comm (a := π _)]

theorem conj_eq (f : ∀ s ∈ moved π, g s = s) : g * π * g⁻¹ = π :=
  mul_inv_eq_of_eq_mul (Perm.Disjoint.commute fun s => or_iff_not_imp_right.2 (f s))

theorem conj_congr (f : ∀ s ∈ moved π, σ s = g s) : σ * π = g * π * g⁻¹ * σ := by
  conv_rhs => rw [← conj_eq (g := g⁻¹ * σ) (π := π) (by simp +contextual [f])]
  group

theorem exists_finitary (g : Perm Site) (A : Finset Site) : ∃ π : Perm Site, (moved π).Finite ∧ moved π ⊆ moved g ∧ ∀ s ∈ A, π s = g s := by
  induction A using Finset.induction with
  | empty => exact ⟨1, by simp [moved]⟩
  | insert a A n h =>
    obtain ⟨π, f, m, e⟩ := h
    refine ⟨swap (π a) (g a) * π, ((f.insert a).insert (g a)).subset ?_, ?_, ?_⟩
    all_goals simp only [Set.subset_def, moved, Set.mem_ofPred_eq, Perm.mul_apply, swap_apply_def, Set.mem_insert_iff] at *
    all_goals have := π.injective; have := g.injective; grind

namespace Limit
variable {R G J : Type} [OpField R] [MulAction (Perm Site) G] {l : Filter J} {N : J → Lin} [∀ i, Ranked (N i)] {Z : Registers R G l N} (Y : Limit Z)
  {x y : G} {A : Form G} {p : ℝ}

theorem ρ_op (a x) : Commute (Y.ρ a) (Y.op x) := by
  simpa [sub_eq_zero, commute_iff_eq] using Y.rel (.of (.inl a) * .of (.inr x) - .of (.inr x) * .of (.inl a)) fun g =>
    (Z.commute_ρ a (g • x)).mono fun _ h => by simp [h.eq]

theorem op_mul (h : ∀ g : Perm Site, ∀ᶠ i in l, Z.op i (g • x) * Z.op i (g • y) = 0) (g : Perm Site) : Y.op (g • x) * Y.op (g • y) = 0 := by
  simpa using Y.rel (.of (.inr (g • x)) * .of (.inr (g • y))) fun k => by simpa [mul_smul] using h (k * g)

abbrev innerSymmetryTests : Tests Y.L G where
  supp x := Z.supp x
  op := Y.op
  Test := Z.Test
  commute {x y} d := by
    simpa [sub_eq_zero, commute_iff_eq] using Y.rel (.of (.inr x) * .of (.inr y) - .of (.inr y) * .of (.inr x)) fun g =>
      (Z.commute (x := g • x) (y := g • y) (by simpa [Z.supp_smul, Finset.disjoint_image g.injective] using d)).mono fun _ h => by simp [h.eq]
  exists_prev t := (Z.exists_prev t).imp fun _ h => ⟨h.1, h.2.1, by simpa using Y.op_mul h.2.2 1⟩
  indep t d := Y.indep t (by simpa using d)

variable {Y}

theorem once_map (h : Y.innerSymmetryTests.Once S A p) (g : Perm Site) : Y.innerSymmetryTests.Once (g '' S) (A.map (g • ·)) p := by
  induction h with
  | one => exact .one
  | of t s => exact .of (Z.test_smul g t) (by simpa [Z.supp_smul] using s)
  | mul _ _ d s t a b => exact a.mul b (Set.disjoint_image_of_injective g.injective d) (Set.image_mono s) (Set.image_mono t)
  | add _ _ d s t a b => exact a.add b (Set.disjoint_image_of_injective g.injective d) (Set.image_mono s) (Set.image_mono t)

theorem eventually_once (h : Y.innerSymmetryTests.Once S A p) : ∀ᶠ I : Finset Site in atTop, Y.innerSymmetryTests.Once (S ∩ I) A p := by
  induction h with
  | one => exact .of_forall fun _ => .one
  | @of _ a _ t s => exact (eventually_ge_atTop (Z.supp a)).mono fun _ l => .of t (Set.subset_inter s l)
  | mul _ _ d s t a b => exact (a.and b).mono fun _ h => h.1.mul h.2 (d.mono inf_le_left inf_le_left) (by gcongr) (by gcongr)
  | add _ _ d s t a b => exact (a.and b).mono fun _ h => h.1.add h.2 (d.mono inf_le_left inf_le_left) (by gcongr) (by gcongr)

variable (Y)

inductive Gen (S : Set Site) : (Perm Site → Op Y.L) → Prop
  | old {a : R} {π : Perm Site} : Lies S a → (moved π).Finite → moved π ⊆ S → Gen S fun g => Y.ρ (g • a) * Y.τ (g * π * g⁻¹)
  | new {x : G} : ↑(Z.supp x) ⊆ S → Gen S fun g => Y.op (g • x)

theorem swap_op (a) (f : (moved π).Finite) (e : ∀ s ∈ Z.supp x, π s = g s) : Y.ρ a * Y.τ π * Y.op x = Y.op (g • x) * (Y.ρ a * Y.τ π) := by
  rw [mul_assoc, Y.τ_op x f, (Y.ρ_op ..).left_comm]; congr 2
  rw [← inv_smul_eq_iff, ← mul_smul, Z.smul_eq (by simp +contextual [e])]

variable {Y} in
theorem Gen.commute_op {r} (h : Y.Gen S r) (d : Disjoint S (Z.supp x)) : Commute (r 1) (Y.op x) := by
  cases h with
  | old _ f m => simpa [commute_iff_eq] using Y.swap_op (g := 1) (x := x) _ f fun s n => by_contra fun h => Set.disjoint_left.1 d (m h) n
  | new m => simpa using Y.innerSymmetryTests.commute (d.mono_left m)

def symmetric : Symmetric Y.L where
  gen S := {r | Y.Gen S r}
  test S := {P | ∃ A p, Y.innerSymmetryTests.Once S A p ∧ P = fun g => A.act (fun x => Y.op (g • x)) ⊤}
  gen_mono _ _ l := by rintro _ (⟨o, f, m⟩ | m); exacts [.old (o.mono l) f (m.trans l), .new (m.trans l)]
  test_mono _ _ l _ := fun ⟨A, p, o, e⟩ => ⟨A, p, o.mono l, e⟩
  gen_copy h := by
    rintro _ (⟨o, f, m⟩ | @⟨x, m⟩)
    · rename_i π
      simpa [mul_smul, mul_assoc] using Gen.old (Y := Y) (π := h * π * h⁻¹) (o.image h) (moved_conj h π ▸ f.image h) (moved_conj h π ▸ Set.image_mono m)
    · simpa [mul_smul] using Gen.new (Y := Y) (x := h • x) (by simpa [Z.supp_smul] using m)
  test_copy h _ := fun ⟨_, p, o, e⟩ => ⟨_, p, once_map o h, by simp [e, mul_smul]⟩
  gen_fixed f := by
    rintro _ (⟨o, -, m⟩ | m)
    · simp [o.fixed f, conj_eq fun _ n => f _ (m n)]
    · simp [Z.smul_eq fun _ n => f _ (m n)]
  test_fixed f _ := fun ⟨_, _, o, e⟩ => e ▸ o.congr (fun x m => by simp [Z.smul_eq fun _ n => f _ (m n)]) _
  top _ := ⟨_, _, .one, rfl⟩
  commute d r h r' h' := by
    obtain @⟨b, σ, o', f', m'⟩ | m := id h'; swap; simpa using Gen.commute_op h (d.mono_right m)
    obtain @⟨a, π, o, f, m⟩ | m := h; swap; simpa using (Gen.commute_op h' (d.symm.mono_right m)).symm
    have : Commute (Y.τ π) (Y.τ σ) := by
      rw [commute_iff_eq, Y.τ_mul f f', Y.τ_mul f' f, (Perm.Disjoint.commute fun x => or_iff_not_and_not.2 fun n => Set.disjoint_left.1 d (m n.1) (m' n.2)).eq]
    simpa using (((o.apart o' d).commute.map Y.ρ).mul_right (Y.ρ_τ a σ)).mul_left ((Y.ρ_τ b π).symm.mul_right this)
  stable d r h _ := fun ⟨A, _, o, e⟩ => by
    simp only [e, one_smul, stable_iff]
    exact (o.img_act (fun _ m => Gen.commute_op h (d.mono_right m)) ⊤).trans_le (A.act_mono _ le_top)
  apart d := by
    rintro _ ⟨A, p, a, rfl⟩ _ ⟨B, q, b, rfl⟩
    refine ⟨⟨_, _, a.mul b d le_sup_left le_sup_right, funext fun g => ?_⟩, ⟨_, _, a.add b d le_sup_left le_sup_right, rfl⟩, ?_⟩
    · simpa using (Tests.act_mul (once_map a g) (once_map b g) (Set.disjoint_image_of_injective g.injective d)).symm
    · simpa only [one_smul, ← Tests.rk_act a, ← Tests.rk_act b] using Tests.rk_inf a b d
  inner g U c f := by
    have (t : Finset R) : ∃ θ : R, IsUnit θ ∧ Lies Uᶜ θ ∧ ∀ a ∈ t, θ * a = g • a * θ := by
      obtain ⟨x, m⟩ := Set.countable_iff_exists_subset_range.1 t.countable_toSet
      exact (OpField.swaps g U x c f).imp fun _ h => ⟨h.1, h.2.1, fun _ n => (m n).elim fun i e => e ▸ h.2.2 i⟩
    choose θ u o sw using this
    choose π fin m ag using exists_finitary g
    refine ⟨.map (fun t h => Y.ρ (h • θ t.1) * Y.τ (h * π t.2 * h⁻¹)) (atTop ×ˢ atTop), frequently_map.2 (.of_forall fun ⟨t, I⟩ => ⟨?_, ?_⟩), fun S _ => ⟨?_, ?_⟩⟩
    · have i := moved_inv _ ▸ fin I
      simpa using ((u t).map Y.ρ).mul (isUnit_iff_exists.2 ⟨Y.τ (π I)⁻¹, by simp [Y.τ_mul (fin I) i, Y.τ_mul i (fin I), Y.τ_one]⟩ : IsUnit (Y.τ (π I)))
    · obtain ⟨T, l, c, o⟩ := (o t).exists_countable
      exact ⟨_, Set.union_subset l fun s n k => m I n (f s k), c.union (fin I).countable, .old (o.mono le_sup_left) (fin I) le_sup_right⟩
    all_goals simp only [eventually_map, one_smul, one_mul, inv_one, mul_one]
    · rintro _ (@⟨a, σ, -, k, -⟩ | @⟨x, -⟩) <;> simp only [one_smul, one_mul, inv_one, mul_one]
      · filter_upwards [(eventually_ge_atTop {a}).prod_mk (eventually_ge_atTop k.toFinset)] with t h
        rw [(Y.ρ_τ ..).symm.mul_mul_mul_comm, (Y.ρ_τ ..).symm.mul_mul_mul_comm, ← map_mul, ← map_mul, sw _ a (by simpa using h.1), Y.τ_mul (fin _) k,
          Y.τ_mul (moved_conj g _ ▸ k.image g) (fin _), conj_congr fun s n => ag _ s (h.2 (k.mem_toFinset.2 n))]
      · exact ((eventually_ge_atTop (Z.supp x)).prod_inr _).mono fun t h => Y.swap_op _ (fin _) fun s n => ag _ s (h n)
    rintro _ ⟨A, p, a, rfl⟩
    refine ((eventually_once a).prod_inr _).mono fun t h => ?_
    have i := moved_inv _ ▸ fin t.2
    have v : IsUnit (Y.τ (π t.2)) := isUnit_iff_exists.2 ⟨Y.τ (π t.2)⁻¹, by simp [Y.τ_mul (fin _) i, Y.τ_mul i (fin _), Y.τ_one]⟩
    simp only [one_smul, turn_eq_image]
    rw [← img, h.img_act fun x l => Y.swap_op _ (fin _) fun s n => ag _ s (l n).2, img_top,
      Op.range_eq_top.2 (Op.isUnit_iff_bijective.1 (((u _).map Y.ρ).mul v)).2]

end Limit
end RamanujanBound.DeFinettiTheory
