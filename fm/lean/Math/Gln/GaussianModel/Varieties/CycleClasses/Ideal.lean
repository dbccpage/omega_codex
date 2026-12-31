import Gln.GaussianModel.Varieties.CycleClasses.EulerKoszulRelation
import Gln.GaussianModel.Varieties.CycleClasses.ModulesWithClass
import Gln.GaussianModel.Varieties.CycleClasses.Tests

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Class
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety TensorProduct Module Family
open Omega (rows)

variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {X : Variety Qbar} {S : Blocks} [e : Embedded X S]

variable (X) in
def toRing : X.A ≃ₐ[Qbar] S.Ring := (exists_ringEquiv X).choose

@[simp] theorem toRing_reduce (f) : toRing X (e.reduce f) = S.reduce f := (exists_ringEquiv X).choose_spec f

theorem map_toRing (g) : (X.deg (e.degree g)).map (toRing X).toLinearMap = S.sections g := by
  rw [e.deg_eq, ← Submodule.map_comp]; exact congrArg (Submodule.map · _) (LinearMap.ext toRing_reduce)

variable (R) in
def ofIdeal (I : Ideal X.A) : Submodule R (Unit → R ⊗[Qbar] S.Ring) := .pi .univ fun _ => ((I.restrictScalars Qbar).map (toRing X).toLinearMap).baseChange R

abbrev formsIn (I : Ideal X.A) (g : S.ι → ℤ) := I.restrictScalars Qbar ⊓ X.deg (e.degree g)

instance (I : Ideal X.A) (g) : Module.Finite Qbar (formsIn I g) := have := Module.Finite.iff_fg.2 (X.fg_deg (e.degree g)); Submodule.finiteDimensional_inf_right ..

theorem rows_ofIdeal (I : Ideal X.A) (g) : rows S R Unit g ⊓ ofIdeal R I = .pi .univ fun _ => ((formsIn I g).map (toRing X).toLinearMap).baseChange R := by
  rw [Submodule.map_inf _ (toRing X).injective, map_toRing]; ext
  simp only [rows, ofIdeal, Submodule.mem_inf, Submodule.mem_pi, Marked.mem_baseChange, forall_and, and_comm]

theorem rdim_rows_inf_ofIdeal (I : Ideal X.A) (g) : rdim R ↥(rows S R Unit g ⊓ ofIdeal R I) = finrank Qbar (formsIn I g) := by
  rw [rows_ofIdeal, rdim_pi_univ_eq_sum, Fintype.sum_unique, rdim_baseChange_eq_finrank]; exact congrArg _ ((toRing X).toLinearEquiv.finrank_map_eq _)

variable (X) in
abbrev meet (t : Set S.Mark) (u : S.ι → ℕ) : Ideal X.A := ⨅ m ∈ t, (m.ideal u).map e.reduce

variable (X) in
theorem sols_marks (t : Set S.Mark) (u) : sols u ((·, 1) '' t : Problem S R Unit) = ofIdeal R (meet X t u) := by
  have (J : Ideal (S.Poly Qbar)) (a : S.Ring) : (toRing X).symm a ∈ J.map e.reduce ↔ a ∈ J.map S.reduce := by
    simp [Ideal.mem_map_iff_of_surjective _ e.surjective, Ideal.mem_map_iff_of_surjective S.reduce Ideal.Quotient.mk_surjective, AlgEquiv.eq_symm_apply]; rfl
  ext v
  simp only [mem_sols, Set.forall_mem_image, ofIdeal, Submodule.mem_pi, Marked.mem_baseChange, Submodule.mem_map_equiv (e := (toRing X).toLinearEquiv)]
  simpa [this, ← Algebra.TensorProduct.one_def, Unique.forall_iff] using ⟨fun h l m k => h k l, fun h m k l => h l m k⟩

variable (R) in
theorem realises_ideal (I : Ideal X.A) [X.Homog I] : ∃ ι, Realises ((X.O.sub I).times R R) (ofIdeal R I) ι := by
  let f : X.O.sub I →ₗ[Qbar] S.Ring := (toRing X).toLinearMap ∘ₗ (X.O.incl I).hom.restrictScalars Qbar
  let j : X.O.sub I ⊗[Qbar] R →ₗ[Qbar] R ⊗[Qbar] S.Ring := (TensorProduct.comm ..).toLinearMap ∘ₗ f.rTensor R
  have hj (a r) : j (a ⊗ₜ r) = r ⊗ₜ toRing X a.1 := rfl
  let _ := Variety.Rep.instModuleCarrier ((X.O.sub I).times R R)
  refine ⟨⟨⟨fun m _ => j m, fun _ _ => funext fun _ => j.map_add ..⟩, fun r m => funext fun _ => ?_⟩,
    fun _ _ h => Module.Flat.rTensor_preserves_injective_linearMap f ((toRing X).injective.comp Subtype.val_injective) ((TensorProduct.comm ..).injective (congrFun h ())),
    fun f m _ => ?_, fun g => ?_⟩
  · exact TensorProduct.inductionOn (motive := fun z => j ((X.O.sub I).actTimes R R r z) = r • j z) m (fun _ _ => rfl) fun _ _ a b => by simp only [map_add, a, b, smul_add]
  · exact TensorProduct.inductionOn (motive := fun z => j (e.reduce f • z) = j z * 1 ⊗ₜ S.reduce f) m
      (fun a r => show r ⊗ₜ toRing X (e.reduce f * a.1) = _ by simp [hj, mul_comm]) fun _ _ a b => by simp only [map_add, a, b, smul_add, add_mul]
  rw [rows_ofIdeal]
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun m h _ _ => ?_) fun z h => ?_
  · exact Mod.times_induction (M := X.O.sub I) (P := (j · ∈ ((formsIn I g).map (toRing X).toLinearMap).baseChange R)) h
      (fun a m r => Submodule.tmul_mem_baseChange_of_mem r ⟨a.1, ⟨a.2, m⟩, rfl⟩) fun _ _ a b => by rw [map_add]; exact add_mem a b
  obtain ⟨y, k⟩ := h () trivial
  suffices z () ∈ ((X.O.sub I).timesDeg R (e.degree g)).map j from this.imp fun _ h => ⟨h.1, funext fun _ => h.2⟩
  rw [← k]
  exact y.inductionOn (fun r ⟨_, a, m, k⟩ => ⟨_, Mod.tmul_mem_times (M := X.O.sub I) (m := ⟨a, m.1⟩) m.2 r, (hj ..).trans (congrArg _ k)⟩) fun _ _ a b => by
    rw [map_add]; exact add_mem a b

instance spaced_ideal (I : Ideal X.A) [X.Homog I] : Spaced ((X.O.sub I).times R R) := (realises_ideal R I).choose_spec.spaced fun g => by
  rw [rows_ofIdeal]; exact .equiv (piEquiv _).symm

theorem dim_ideal (I : Ideal X.A) [X.Homog I] (g) : dim ((X.O.sub I).times R R) (e.degree g) = finrank Qbar (formsIn I g) :=
  ((realises_ideal R I).choose_spec.dim g).trans (rdim_rows_inf_ofIdeal I g)

theorem dim_marks {t : Set S.Mark} (f : t.Finite) (u g) : dim (rep X u ((·, 1) '' t : Problem S R Unit)) (e.degree g) = finrank Qbar (formsIn (meet X t u) g) := by
  rw [(realises_rep X u (f.image _)).choose_spec.dim, sols_marks X, rdim_rows_inf_ofIdeal]

theorem exists_toMarks {I : Ideal X.A} [X.Homog I] {t : Set S.Mark} (f : t.Finite) {u} (l : I ≤ meet X t u) :
    ∃ v : (X.O.sub I).times R R ⟶ rep X u ((·, 1) '' t : Problem S R Unit), Function.Injective v.hom := by
  obtain ⟨⟨_, r⟩, ι, q⟩ := And.intro (realises_ideal R I) (realises_rep X u (W := ((·, 1) '' t : Problem S R Unit)) (f.image _))
  rw [sols_marks X] at q
  exact (r.exists_hom q .id (fun _ _ _ => rfl) fun g v m => ⟨m.1, fun k t => Submodule.baseChange_mono R (Submodule.map_mono (Submodule.restrictScalars_mono Qbar l)) (m.2 k t)⟩).imp
    fun v h _ _ k => r.inj ((h _).symm.trans ((congrArg ι k).trans (h _)))

variable (γ : Germs F R)

abbrev share (I : Ideal X.A) (a : S.ι → ℝ) (i : ℕ) : ℝ := finrank Qbar (formsIn I fun j => ⌈a j * (S.units (γ.n i) j : ℕ)⌉) / S.volAt (γ.n i)

theorem share_mono {I J : Ideal X.A} (l : I ≤ J) (a i) : share γ I a i ≤ share γ J a i :=
  div_le_div_of_nonneg_right (Nat.cast_le.2 (Submodule.finrank_mono (inf_le_inf_right _ l))) (γ.volAt_pos S i).le

variable (X) in
theorem tendsto_share {t : Set S.Mark} (f : t.Finite) (a) :
    Tendsto (fun i => share γ (meet X t (S.units (γ.n i))) a i) γ.filter (𝓝 (γ.dim (α := Unit) ((·, 1) '' t) a)) := by
  have := f.to_subtype
  rw [Set.image_eq_range]
  exact (γ.tendsto_dim (fun m : t => m.1) _ (fun _ _ => 1) (by simp) a).congr fun i => congrArg (· / _) (by rw [← rdim_rows_inf_ofIdeal (R := R), ← sols_marks, Set.image_eq_range]; rfl)

structure CutsOut (s : Set S.Mark) (I : ℕ → Ideal X.A) [∀ i, X.Homog (I i)] : Prop where
  sub : ∀ m ∈ s, ∀ᶠ i in γ.filter, I i ≤ (m.ideal (S.units (γ.n i))).map e.reduce
  tendsto : ∀ᶠ a in atTop, Tendsto (fun i => share γ (I i) a i) γ.filter (𝓝 (γ.dim (α := Unit) ((·, 1) '' s) a))
  good : ∀ᶠ a : S.ι → ℝ in atTop, ∀ i, (X.O.sub (I i)).Good (e.degree fun j => ⌈a j * (S.units (γ.n i) j : ℕ)⌉)

theorem tendsto_const_atTop : Tendsto (fun (j : ℤ) (_ : S.ι) => (j : ℝ)) atTop atTop :=
  tendsto_atTop.2 fun a => eventually_all.2 fun k => tendsto_intCast_atTop_atTop.eventually_ge_atTop (a k)

namespace CutsOut
variable {γ} {s : Set S.Mark} {I : ℕ → Ideal X.A} [∀ i, X.Homog (I i)]

theorem tendsto_of_le (sub : ∀ m ∈ s, ∀ᶠ i in γ.filter, I i ≤ (m.ideal (S.units (γ.n i))).map e.reduce) {a}
    (h : ∀ ε > 0, ∃ t ⊆ s, t.Finite ∧ ∀ᶠ i in γ.filter, share γ (meet X t (S.units (γ.n i))) a i ≤ share γ (I i) a i + ε) :
    Tendsto (fun i => share γ (I i) a i) γ.filter (𝓝 (γ.dim (α := Unit) ((·, 1) '' s) a)) := by
  refine tendsto_order.2 ⟨fun b k => ?_, fun b k => ?_⟩
  · obtain ⟨c, p, k⟩ := exists_between k
    obtain ⟨t, l, f, h⟩ := h _ (sub_pos.2 p)
    filter_upwards [h, (tendsto_share X γ f a).eventually_const_lt (k.trans_le (γ.dim_anti (Set.image_mono l)))] with i h k
    linarith
  · obtain ⟨u, k⟩ := ((γ.tendsto_dim_part _ a).eventually_lt_const k).exists
    obtain ⟨t, l, f, h⟩ := (Problem.part_finite _ u).exists_subset_finite_image_eq (Problem.part_subset _ u)
    filter_upwards [(tendsto_share X γ f a).eventually_lt_const (h ▸ k), f.eventually_all.2 fun m k => sub m (l k)] with i h k
    exact (share_mono γ (le_iInf₂ k) a i).trans_lt h

variable (h : CutsOut γ s I)
include h

theorem isCycle : γ.IsCycle (α := Unit) ((·, 1) '' s) := (eventually_forall_ge_atTop.2 (h.tendsto.and h.good)).mono fun a H => by
  replace H (n : ℕ) := H (a · + n) fun _ => le_add_of_nonneg_right n.cast_nonneg
  refine γ.defect_nonneg.antisymm' <| le_of_tendsto_of_tendsto' (γ.tendsto_defect_part _ a) (by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum .univ fun (T : Finset (Fin (S.width + 1))) _ =>
      tendsto_sub_nhds_zero_iff.2 (γ.tendsto_dim_part (α := Unit) ((·, 1) '' s) (a · + T.card))) fun u => ?_
  obtain ⟨t, l, f, k⟩ := (Problem.part_finite _ u).exists_subset_finite_image_eq (Problem.part_subset _ u)
  have := f.to_subtype
  have d := γ.tendsto_defect (α := Unit) (fun m : t => m.1) (fun _ => 1) (fun _ _ => 1) (by simp) a
  rw [← Set.image_eq_range (·, 1)] at d
  rw [← k]
  refine le_of_tendsto_of_tendsto d (tendsto_finsetSum _ fun T _ => (tendsto_share X γ f _).sub (H _).1) ((f.eventually_all.2 fun m k => h.sub m (l k)).mono fun i l => ?_)
  obtain ⟨v, inj⟩ := exists_toMarks (R := R) f (le_iInf₂ l)
  have q : Seq _ _ (Rep.coker v) := ⟨v, Rep.toCoker v, inj, LinearMap.exact_map_mkQ_range _, Submodule.mkQ_surjective _⟩
  have b := (q.defect (e.axes (S.units (γ.n i))).form (e.degree fun j => ⌈a j * (S.units (γ.n i) j : ℕ)⌉)).2.1
  rw [defect_of_good (M := (X.O.sub (I i)).times R R) _ fun n => degree_add e _ n ▸ Rep.Present.good ((H n).2 i) R, add_zero, defect_rep _ (f.image _)] at b
  simp only [share, ← sub_div, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right (le_of_eq_of_le (by rw [Set.image_eq_range]; rfl) (b.trans ((defect_le ..).trans_eq (Finset.sum_congr rfl fun T _ => ?_)))) (γ.volAt_pos S i).le
  rw [degree_add_sum, ← dim_marks (R := R) f, ← dim_ideal (R := R), q.dim, add_sub_cancel_left]

theorem exists_follows (c : s.Countable) : ∃ P, ∀ᶠ g in atTop, Follows (X := X) (α := Unit) γ g ((·, 1) '' s) P ∧
    Fills (nullVolumeOrder S γ) g (axesAt X γ id) ⟨fun i => (X.O.sub (I i)).times R R⟩ (reps X γ P) := by
  have := c.to_subtype
  obtain ⟨v, lim⟩ := (atTop : Filter (Finset s)).exists_seq_tendsto
  let t (i) := {m ∈ Subtype.val '' SetLike.coe (v (γ.n i)) | I i ≤ (m.ideal (S.units (γ.n i))).map e.reduce}
  have f (i) : (t i).Finite := ((Finset.finite_toSet _).image _).sep _
  have mem (m) (k : m ∈ s) : ∀ᶠ i in γ.filter, m ∈ t i := (((lim.comp γ.tendsto).eventually_ge_atTop {⟨m, k⟩}).mono fun i l => ⟨⟨m, k⟩, l (by simp), rfl⟩).and (h.sub m k)
  have T {a} (l : Tendsto (fun i => share γ (I i) a i) γ.filter (𝓝 (γ.dim (α := Unit) ((·, 1) '' s) a))) :
      Tendsto (fun i => share γ (meet X (t i) (S.units (γ.n i))) a i) γ.filter (𝓝 (γ.dim (α := Unit) ((·, 1) '' s) a)) := by
    refine tendsto_order.2 ⟨fun b k => (l.eventually_const_lt k).mono fun i k => k.trans_le (share_mono γ (le_iInf₂ fun _ m => m.2) a i), fun b k => ?_⟩
    obtain ⟨u, k⟩ := ((γ.tendsto_dim_part _ a).eventually_lt_const k).exists
    obtain ⟨t, l, f, h⟩ := (Problem.part_finite _ u).exists_subset_finite_image_eq (Problem.part_subset _ u)
    filter_upwards [(tendsto_share X γ f a).eventually_lt_const (h ▸ k), f.eventually_all.2 fun m k => mem m (l k)] with i h k
    exact (share_mono γ (biInf_mono k) a i).trans_lt h
  have int (j : ℤ) (i) : j • (axesAt X γ id i).deg = e.degree fun k => ⌈(j : ℝ) * (S.units (γ.n i) k : ℕ)⌉ := zsmul_unit ..
  refine ⟨fun i => (·, 1) '' t i, (tendsto_const_atTop.eventually_forall_ge_atTop (h.tendsto.and h.isCycle)).mono fun g H => ?_⟩
  replace H (j : ℤ) (l : g ≤ j) := H (fun _ => j) fun _ => Int.cast_le.2 l
  exact ⟨⟨fun i => (f i).image _, Set.forall_mem_image.2 fun m k => ⟨fun _ => 1, by simp, (mem m k).mono fun i k => ⟨m, k, rfl⟩⟩,
      fun j l => (T (H j l).1).congr fun i => by rw [int, dim_marks (f i)], fun j l => (H j l).2⟩,
    fills_of (fun i => exists_toMarks (f i) (le_iInf₂ fun _ m => m.2)) fun j l => (Order.times_iff _ (γ.volAt_pos S)).2
      ⟨_, by simpa only [sub_self] using (T (H j l).1).sub (H j l).1, fun i => by beta_reduce; rw [int, dim_marks (f i), dim_ideal, sub_div]⟩⟩

end CutsOut
end GaussianVarieties.Class
