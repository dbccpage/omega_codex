import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Basic
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Ultrapower
import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.TowerRegularity

noncomputable section
namespace FormsAsCovers.Summit.Near
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology RamanujanBound
open GaussianFoundations.TestsBoundedBy (even odd)
open FormsAsCovers.Near.Lift (IsThick)

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} (Y : X.Over) (H : (convex P).Convex)

theorem exists_chart_eq : ∃ x, Y.all.IsChart H x ∧ ∀ i, Y.all.value ((Y.all.axes H).x i) = x i :=
  (Y.all.exists_params (g' := (convex P).polar H) H.2).choose_spec.2.1.imp fun _ h =>
    ⟨h.1, fun i => (congrArg _ (h.2.2 i)).trans (Tests.Filtration.value_of (h.2.1 i))⟩

def Nef : AddSubmonoid (Deg H) := ((convex P).Convex.comap (Deg H).subtype).toAddSubmonoid

abbrev frame : FormsAsCovers.Near.Lift.Frame Y.Ring (Y.all.axes H) where
  val := Y.all.value
  nef := Nef H
  mem := H.2
  absorbs g := by
    obtain ⟨c, k, -⟩ := g.2
    obtain ⟨m, l⟩ := exists_nat_ge c
    exact ⟨m, show g.1 + m • H.1 ∈ (convex P).Convex by convert add_mem k ((convex P).Convex.smul_mem (sub_nonneg.2 l) H.2) using 1; module⟩
  central i b := let ⟨_, _, e⟩ := exists_chart_eq Y H; e i ▸ (Subring.mem_center_iff.1 (Subtype.prop _) b).symm
  span := by
    obtain ⟨_, ⟨_, x, q, p, rfl⟩, e⟩ := exists_chart_eq Y H
    choose b s using fun n => (p n).exists_one (q.polytope n)
    refine ⟨fun i n => b n i, funext fun n => .trans ?_ (s n)⟩
    simp only [e, Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ => Subring.mem_center_iff.1 (x n i).2 _

instance [NeZero d] : FineAxes (Y.all.axes H) := Tests.Limit.fineAxes (Y.all.cox H).toAmple (Y.all.regular H)

structure Room where
  L : Type
  [field : OpField L]
  j : UltraPower Y.K late →ₒ L
  σ : Y.Ring →+* L
  S : Set Site
  thick : IsThick (T := Y.tower) j σ S

attribute [instance] Room.field

namespace Room
variable {Y} (𝕊 : Room Y) {g h : 𝔖} {T : Set Site}

instance : Algebra ℚ 𝕊.L := algebraAlong ℚ 𝕊.j

abbrev Source := FormsAsCovers.Near.Lift.Source (frame Y H) 𝕊.σ 𝕊.S

theorem map_indicator {A : Set ℕ} (m : A ∈ late) : 𝕊.σ (A.indicator 1) = 1 := by
  have pos : 2⁻¹ ≤ excess Y.K 1 {(1 : Y.F)} ∅ := le_excess fun y r p l => by
    rw [Submodule.span_empty, bot_sup_eq] at l
    obtain ⟨a, small, w, e⟩ := Variety.exists_of_Rk_lt (r := r + 2⁻¹) (l.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by simp)))
    have := (norm_sub_norm_le ..).trans (e ▸ rank_mul_le_left y w)
    simp at this; linarith
  obtain ⟨c, o, big, inj⟩ := 𝕊.thick.diffuse (A.indicator (1 : ℕ → Y.F)) (μ := (excess Y.K · {(1 : Y.F)} ∅))
    (fun Λ _ => mem_of_superset m fun n k => (congrArg (fun v : Y.F => excess Y.K Λ {v} ∅) (indicator_of_mem k 1)).ge) one_pos
  have e : (fun n => UltraPower.diag late (A.indicator (1 : ℕ → Y.F) n)) = (A.indicator 1 : Y.Ring) := funext fun n => by by_cases k : n ∈ A <;> simp [k]
  have far := o.apart (𝕊.thick.lies (Z := ∅) (s := (1 - A.indicator 1 : Y.Ring)) fun n => .of_fixed fun g =>
    show g • (1 - A.indicator 1 : Y.Ring) n = _ by by_cases k : n ∈ A <;> simp [k]) (disjoint_halves.mono_right (by simpa using 𝕊.thick.subset))
  have z := inj 1 (by simp) Subsingleton.pairwise (𝕊.σ (1 - A.indicator 1)) fun _ => by
    refine (congrArg (· * _) ((one_smul 𝔖 _).trans (congrArg (𝕊.σ · * c) e))).trans ((far.commute.right_comm _).trans (mul_eq_zero_of_left ?_ c))
    exact (map_mul 𝕊.σ ..).symm.trans ((congrArg 𝕊.σ (funext fun n => by by_cases k : n ∈ A <;> simp [k])).trans (map_zero _))
  refine (sub_eq_zero.1 (.trans (by simp) (norm_eq_zero.1 ((mul_eq_zero.1 (far.rank_mul.symm.trans (norm_eq_zero.2 z))).resolve_left fun e => ?_) :
    𝕊.σ (1 - A.indicator 1) = 0))).symm
  linarith [big 1 one_pos]

theorem exists_act : ∃ f : Y.Fn →+* 𝕊.L, ∀ s, f (Y.fn s) = 𝕊.σ s := by
  refine ⟨_, Y.fn.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv (UltraPower.mk_surjective late)) ⟨𝕊.σ, fun s (z : _ = _) => ?_⟩⟩
  refine norm_le_zero_iff.1 (le_of_not_gt fun pos => ?_)
  obtain ⟨e, -, r⟩ := exists_idempotent (UltraPower Y.F late) (r := ‖𝕊.σ s‖ / 2) (by positivity) (by linarith [Laurent.rank_le_one (𝕊.σ s)])
  have one := 𝕊.map_indicator (A := {n | ‖s n‖ ≤ ‖e‖}) ((UltraPower.tendsto_rank late s).eventually_le_const (by simpa [z, r] using pos))
  choose b a k using fun n => exists_sum_factor (x := s n * {n | ‖s n‖ ≤ ‖e‖}.indicator 1 n) (y := e) one_pos (by by_cases k : ‖s n‖ ≤ ‖e‖ <;> simp [k])
  have := congrArg 𝕊.σ (show (b · 0) * (Pi.constRingHom ℕ _ e * (a · 0) * (s * {n | ‖s n‖ ≤ ‖e‖}.indicator 1)) = s * {n | ‖s n‖ ≤ ‖e‖}.indicator 1 from
    funext fun n => (Finset.sum_range_one _).symm.trans (k n))
  simp only [map_mul, one, mul_one] at this
  have l : ‖𝕊.σ s‖ ≤ ‖𝕊.σ.comp (Pi.constRingHom ℕ _) e‖ := by grw [← this, rank_mul_le_right, rank_mul_le_left, rank_mul_le_left]; rfl
  rw [norm_hom] at l; linarith

def act : Y.Fn →+* 𝕊.L := 𝕊.exists_act.choose

@[simp] theorem act_fn (s) : 𝕊.act (Y.fn s) = 𝕊.σ s := 𝕊.exists_act.choose_spec s

theorem smul_act (p : ∀ t, h (even t) = even (g t)) (q : ∀ t ∈ 𝕊.S, h t = t) : ∀ a, h • 𝕊.act a = 𝕊.act (g • a) :=
  (UltraPower.mk_surjective late).forall.2 fun s => by rw [UltraPower.smul_mk, act_fn, act_fn]; exact 𝕊.thick.smul p q s

theorem lies_act {a} (o : Lies T a) : Lies (𝕊.S ∪ even '' T) (𝕊.act a) := by
  obtain ⟨s, rfl⟩ := UltraPower.mk_surjective late a
  obtain ⟨U, c, l⟩ := exists_lies s
  obtain ⟨g, e, k⟩ := (o.mono (show T ⊆ (U \ T)ᶜ from fun _ m n => n.2 m)).exists_copy (c.mono sdiff_subset) l
  have a : Lies _ (𝕊.σ s) := 𝕊.thick.lies l.apply
  have b : Lies _ (𝕊.σ (g • s)) := 𝕊.thick.lies k.apply
  rw [← act_fn] at a b
  rw [show Y.fn (g • s) = _ from (UltraPower.smul_mk ..).symm.trans e] at b
  refine (a.inter b).mono ?_
  rw [← union_inter_distrib_left, ← image_inter even.injective]; gcongr; grind

theorem across (a b) : Grand.Lift.Across (range odd) (𝕊.σ a) (𝕊.σ b) := by
  let := algebraAlong ℚ (emb Y.C Y.Fn)
  let c : Consts (UltraPower Y.K late) Y.Fn := ⟨(UltraPower.diag late).comp (emb _ _)⟩
  simpa using FormsAsCovers.Near.Lift.across_of_ambient (j := 𝕊.j) (σ := 𝕊.act)
    ⟨𝕊.thick.countable, 𝕊.thick.subset, fun a => (𝕊.act_fn _).trans (𝕊.thick.const a), 𝕊.smul_act, 𝕊.lies_act⟩ (Y.fn a) (Y.fn b)

theorem lies_scalar (x : Subring.center Y.Ring) : Lies 𝕊.S (𝕊.σ x) := by
  simpa using 𝕊.lies_act (T := ∅) (a := Y.fn x) (.of_fixed (FormsAsCovers.Near.Lift.fixed_of_central (Subring.mem_center_iff.2
    ((UltraPower.mk_surjective late).forall.2 fun s => Commute.map (Subring.mem_center_iff.1 x.2 s) Y.fn))))

abbrev ambient : FormsAsCovers.Near.Lift.Ambient (frame Y H) 𝕊.L where
  σ := 𝕊.σ
  S := 𝕊.S
  countable := 𝕊.thick.countable
  subset := 𝕊.thick.subset
  lies a := (𝕊.thick.lies_even a).mono (union_subset_union_right _ disjoint_halves.subset_compl_right)
  across := 𝕊.across
  scalar i := let ⟨x, _, e⟩ := exists_chart_eq Y H; (congrArg (Lies 𝕊.S <| 𝕊.σ ·) (e i)).mpr (𝕊.lies_scalar (x i))

end Room
end FormsAsCovers.Summit.Near
