import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.Tower
import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.Main
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Limit.Main

noncomputable section
namespace FormsAsCovers.Near.Lift
open GaussianFoundations.Laurent QuaternionForms Set Filter RamanujanBound Grand Grand.GradedComplexes Tests Tests.Sec
open Grand.Variety (late Values ev emb Consts IsAmbient disjoint_halves)
open Grand.Lift (home)
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped Grand.Lift
variable {K L P : Type} [OpField K] [Algebra ℚ K] [OpField L] {d : ℕ} (T : Tower K d P) (H : T.space.Convex)

theorem fixed_of_central {x : L} (h : x ∈ Subring.center L) (g : 𝔖) : g • x = x := by
  obtain ⟨θ, u, -, e⟩ := exists_swap_of_countable g (fun _ : Unit => x) countable_empty (by simp)
  exact u.mul_right_cancel ((e ()).symm.trans (Subring.mem_center_iff.1 h θ))

def toFun : T.whole.Alg H →+* T.Ring := Ideal.Quotient.lift _ (Rees.val _) fun _ m => by
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 m
  rw [map_mul, Rees.val_of]; exact mul_zero _

variable {T H} in
theorem toFun_of {g : Space.under H} {a} (h : a ∈ T.whole.sec g) : toFun T H (T.whole.of g a) = a :=
  (congrArg _ (Filtration.of_eq h)).trans (Rees.val_of (F := T.whole.part H) g a h)

theorem exists_chart_eq : ∃ (Q : T.Deg) (x : ∀ n, _), T.Near H Q ∧ (∀ n, IsParams (T.X n) (Q n) (x n)) ∧ ∀ i, toFun T H ((T.whole.axes H).x i) = Tower.scalar (x · i) := by
  obtain ⟨_, ⟨Q, x, q, p, rfl⟩, m, e⟩ := (T.whole.exists_params (g' := Space.polar H) H.2).choose_spec.2.1
  exact ⟨Q, x, q, p, fun i => (congrArg _ (e i)).trans (toFun_of (m i))⟩

abbrev frame : Frame T.Ring (T.whole.axes H) where
  val := toFun T H
  nef := (T.whole.cox H).nef.toAddSubmonoid
  mem := H.2
  absorbs g := by
    obtain ⟨c, k, -⟩ := g.2
    obtain ⟨m, l⟩ := exists_nat_ge c
    exact ⟨m, show g.1 + m • H.1 ∈ T.space.Convex by convert add_mem k (T.space.Convex.smul_mem (sub_nonneg.2 l) H.2) using 1; module⟩
  central i b := let ⟨_, _, _, _, e⟩ := exists_chart_eq T H; e i ▸ (Subring.mem_center_iff.1 (Subtype.prop _) b).symm
  span := by
    obtain ⟨_, x, _, p, e⟩ := exists_chart_eq T H
    choose b s using fun n => (p n).exists_one (T.polytope ‹_› n)
    refine ⟨fun i n => b n i, funext fun n => .trans ?_ (s n)⟩
    simp only [e, Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ => Subring.mem_center_iff.1 (x n i).2 _

instance [NeZero d] : FineAxes (T.whole.axes H) := Limit.fineAxes (T.whole.cox H).toAmple (T.whole.regular H)

variable {T H}

theorem exists_vol [NeZero d] (p : 0 ≤ H.1) : ∃ V : PolyFun (Space.under H), ∀ g : (frame T H).nef, V g = T.vol g := by
  obtain ⟨R, _, _, _, O, e⟩ := T.exists_complex H fun g => by
    obtain ⟨n, h⟩ := (frame T H).absorbs g
    exact ⟨_, h, le_add_of_nonneg_right (nsmul_nonneg p n)⟩
  exact ⟨hilbert O, fun g => e g g.2⟩

namespace Embedded
variable (X : Embedded T H)

abbrev ambient : Ambient (frame T H) X.L where
  σ := X.σ
  S := X.S
  countable := X.thick.countable
  subset := X.thick.subset
  lies a := (X.thick.lies_even a).mono (union_subset_union_right _ disjoint_halves.subset_compl_right)
  across := X.across
  scalar i := by
    obtain ⟨_, x, _, _, e⟩ := exists_chart_eq T H
    simpa [e] using X.thick.lies (Z := ∅) (s := Tower.scalar (x · i)) fun n => .of_fixed (fixed_of_central (x n i).2)

theorem sees_Γ (g : (frame T H).nef) : ∃ k, X.f.Sees k (T.Γ id g) := g.2.elim fun _ u => Tower.Γ_eq u ▸ X.sees u g.1.2.choose_spec.2

def source [NeZero d] (p : 0 ≤ H.1) : Source (frame T H) X.σ X.S where
  sec g := X.f.up (T.Γ id g)
  act_mem {g g' _ _} m := by
    obtain ⟨a, k, rfl⟩ := Filtration.exists_of m
    refine fun n => X.f.up_le (W := .comap (each (X.σ ((frame T H).val (T.whole.of (g'.1 - g) a)))) (X.f.up (T.Γ id g'))).2 (fun v n => Submodule.mem_comap.2 ?_) n
    rw [DistribSMul.toLinearMap_apply, ← X.comm, show (frame T H).val _ = a from toFun_of k]
    exact X.f.mem_up (by simpa using Tower.smul_mem_Γ (ι := id) le_rfl k n)
  exact g := by
    obtain ⟨Q, x, q, h, e⟩ := exists_chart_eq T H
    obtain ⟨R, u⟩ := g.2
    have near (k : ℕ) := T.add u (Tower.near_nsmul q k)
    have eq (k : ℕ) : T.Γ id (g + k • (frame T H).h : (frame T H).nef) = _ := Tower.Γ_eq (near k)
    have d (c : _ → T.AmbientModule₃) : kos (T.whole.axes H) (toFun T H) c = Koszul.d (fun i => Tower.scalar (x · i)) c :=
      funext fun _ => by simp only [kos_apply, e]; rfl
    simp only [eq]
    refine X.f.acyclic X.comm (folds _ (RingHom.pi fun n => (emb (UltraPower K late) (T.X n).Lim).toRingHom) fun _ i => ((frame T H).central i _).symm)
      (fun k => fg_limΓ (near k)) (fun k => eq k ▸ X.sees_Γ _) (fun _ _ k w m => ?_) (fun k i w m => ?_) fun c m z => ?_
    · simpa only [zero_add] using! (Tower.Maps.of_mem (Q := 0) fun n => (T.X n).const_mem _).smul (near k) m
    · exact (congrArg (· • w ∈ _) (e i)).mpr (Tower.smul_scalar_mem (fun n => (h n).mem i) m)
    · simpa only [d] using! Tower.koszul_limΓ h u m ((d c).symm.trans z)
  chi := (exists_vol p).choose
  generators g := g.2.elim fun _ u => (X.generators u).imp fun _ h => ⟨h.1.trans (congrArg _ (Tower.Γ_eq u).symm), fun ξ m => (h.2 ξ m).apply⟩
  rank g := g.2.elim fun _ u => by
    rw [(X.sees_Γ g).choose_spec.rank, (exists_vol p).choose_spec]
    exact (congrArg (Rk · ⊥ |>.toReal) (Tower.Γ_eq u)).trans ((congrArg _ (Tower.Rk_limΓ u)).trans (ENNReal.toReal_ofReal (Tower.vol_nonneg u)))
  seen g := ⟨_, (X.sees_Γ g).choose_spec.seen⟩

theorem thick_lift {β ν ℛ} (Y : Lifting X.ambient β ν ℛ) : IsThick (Y.j.comp X.j) (Y.T.comp X.ambient.toOwnSubring) homes := by
  have le : {home} ⊆ homes := singleton_subset_iff.2 (.inl rfl)
  have lies {Z} {s : T.Ring} (o : ∀ n, Lies Z (s n)) : Lies ({home} ∪ even '' Z) (Y.T (X.ambient.toOwnSubring s)) :=
    Y.like.lies _ ((X.thick.lies o).mono (union_subset_union_left _ X.thick.subset))
  refine ⟨countable_odd_index_set, odd_index_set_subset_range_odd, fun a => ?_, fun {g f} p q s => ?_, fun o => (lies o).mono (union_subset_union_left _ le), fun v _ l => ?_⟩
  · have e : X.ambient.own.subtype (X.ambient.toOwnSubring fun _ => emb _ _ a) = _ := X.thick.const a
    exact (Y.like.const _ (e ▸ (Variety.lies_ev _).mono disjoint_halves.subset_compl_right)).trans ((congrArg _ e).trans (Variety.map_ev ..))
  · obtain ⟨f', p', q'⟩ := Grand.Lift.exists_even g
    refine ((lies fun _ => Nominal.lies _).congr ?_).trans (Y.like.smul _ (X.ambient.toOwnSubring (g • s)) (forall_mem_range.1 q')
      (X.thick.smul p' (fun _ m => q' _ (X.thick.subset m)) s))
    rintro t (rfl | ⟨t, -, rfl⟩); exacts [(q _ (le rfl)).trans (q' _ ⟨_, rfl⟩).symm, (p t).trans (p' t).symm]
  refine (Diffuse.like (y := X.ambient.toOwnSubring _) (X.thick.diffuse v l) Y.like X.thick.countable X.thick.subset (X.thick.lies_even _) fun c o => ?_).mono le
  replace o := o.mono disjoint_halves.subset_compl_right
  exact ⟨fun b _ e f _ far => ((lies_move e o).apart (Grand.Lift.lies_range f b)
    (disjoint_left.2 <| by rintro _ ⟨t, m, rfl⟩ ⟨u, q⟩; exact far t m u q.symm)).commute,
    o.mono subset_union_right⟩

end Embedded
end FormsAsCovers.Near.Lift
