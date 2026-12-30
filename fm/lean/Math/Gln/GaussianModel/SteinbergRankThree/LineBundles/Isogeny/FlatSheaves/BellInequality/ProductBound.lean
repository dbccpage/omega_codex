import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.BellInequality.AxisInterpolation
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.BellInequality.GridUniqueness
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers.Bell
open Function
open scoped UpperHalfPlane
variable {S M ι : Type} [Ring S] [Algebra ℂ S] [AddCommGroup M] [Module S M] [Module ℂ M] [IsScalarTower ℂ S M] [Fintype ι] [DecidableEq ι]
  {τ : Bool → ℍ} (T : Bell τ) (F : Sheaf S M ι τ) (e : Bool ↪ ι)

variable (S M) in
def late (f : Bool) : Submodule S (T.Point → M) := .pi {p | p (f, !f) < T.e f} ⊥

theorem eq_zero_of_mem_axis_inter {f : Bool} {w : T.Point → M} (a : w ∈ T.axis F e f f) (b : w ∈ T.axis F e f !f) (z : w ∈ T.late S M f) : w = 0 := by
  ext p
  have n : (f, f) ≠ (f, !f) := by simp
  simpa using F.grid_eq_zero (f := f) (s := Pi.single (e f) 1) (t := Pi.single (e !f) 1) (.of_dot (v := Pi.single (e !f) 1) (by simp) (by simp) (by simp)) T
    (w := fun x y => w (update (update p (f, f) x) (f, !f) y))
    (fun y => by simpa [degree, twist, update_comm n] using mem_axis.1 a (update p (f, !f) y))
    (fun x => by simpa [degree, twist] using mem_axis.1 b (update p (f, f) x)) (fun x y l => z _ (by simpa)) (p (f, f)) (p (f, !f))

def corner : Submodule S (T.Point → M) := T.axis F e true true ⊓ T.axis F e false false ⊓ (T.late S M true ⊓ T.late S M false)

theorem disjoint_corner :
    Disjoint (T.axis F e true false ⊔ T.axis F e false true) (T.corner F e ⊓ (T.axis F e true true).comap (T.fill F e false true)) := by
  refine Submodule.disjoint_def.2 fun w m ⟨⟨⟨a, b⟩, z, z'⟩, k⟩ => T.eq_zero_of_mem_axis_inter F e b ?_ z'
  suffices w - T.fill F e false true w = 0 from sub_eq_zero.1 this ▸ T.fill_mem F e false true w
  refine T.eq_zero_of_mem_axis_inter F e (sub_mem a k) ?_ (sub_mem z fun p l => fill_eq_zero fun x => z _ (by simpa using l))
  obtain ⟨u, c, v, d, rfl⟩ := Submodule.mem_sup.1 m
  simpa [fill_eq d] using sub_mem c (fill_mem_of_mem (f := false) (i := true) (by simp) (by simp) c)

variable [HasDim S] [FinMod S M]

theorem le_realDim_corner : (∏ f, T.a f * (T.side - T.e f : ℝ)) * size S M ≤ realDim (T.corner F e) := by
  refine (T.box_le_realDim (fun k => if k.2 = k.1 then 0 else T.e k.1) (fun k => if k.2 = k.1 then T.degree k.1 k.2 else T.side)
    (fun k => by split <;> simp [degree_le]) fun v z => ?_).trans_eq' ?_
  · have k (f) : T.fill F e true true (T.fill F e false false v) ∈ T.late S M f := fun p l =>
      fill_eq_zero fun x => fill_eq_zero fun y => z _ fun b => Nat.not_le.2 l (by cases f; exacts [(b (false, true)).1, (b (true, false)).1])
    exact ⟨_, ⟨⟨T.fill_mem F e _ _ _, fill_mem_of_mem (by simp) (by simp) (T.fill_mem F e _ _ _)⟩, k _, k _⟩,
      fun p b => (fill_of_lt (b (true, true)).2).trans (fill_of_lt (b (false, false)).2)⟩
  · congr 1; simp [Fintype.prod_prod_type, degree, e_le, mul_comm]

variable {u : ℝ} (h : ∀ c c', (T.degree true true - u) * size S M ≤
  realDim (plane (F.Γ true (Pi.single (e true) 1) (T.degree true true) c) (F.Γ false (Pi.single (e true) 1) 1 c')))
include h

theorem excess_fill_le : excess (T.axis F e true true) ((T.axis F e true true).comap (T.fill F e false true)) ≤ T.side ^ 4 * u * size S M := by
  have A := F.flat true (s := Pi.single (e true) 1) (by simp)
  have B := F.flat false (s := Pi.single (e true) 1) (by simp)
  let L (p : T.Point) := F.Γ true (Pi.single (e true) 1) (T.degree true true) (T.twist true true p)
  let K (p : T.Point) := (plane (L p) (F.Γ false (Pi.single (e true) 1) 1 (T.twist false true p + ∑ j, T.grid false (T.node false true j)))).map
    (.pi fun x => LinearMap.proj 0 ∘ₗ .proj (T.grid true x))
  refine (excess_mono le_rfl fun w m => mem_axis.2 fun p => ?_).trans <|
    (excess_iInf_le _ fun p => (K p).comap (.funLeft S M (update p (true, true)))).trans <|
    (Finset.sum_le_card_nsmul _ _ (u * size S M) fun p _ => ?_).trans_eq (by simp [mul_assoc])
  · choose Φ m k using fun j => (Submodule.mem_iInf _).1 m (update p (false, true) (T.node false true j))
    simp only [L, SetLike.mem_coe, twist_update, T.twist_update_of_ne (show true ≠ false by simp)] at m
    refine ⟨∑ j, fun y => (F.Γ false (Pi.single (e true) 1)).lag (τ false) (T.twist false true p) (T.grid false ∘ T.node false true) j
      (T.grid false (p (false, true))) (Φ j y 0), sum_mem fun j _ => ?_, fun x => ?_⟩
    · simp only [Line.lag, LinearMap.smul_apply, comp_apply, B.T_apply ((m j).2 _)]
      exact Submodule.smul_of_tower_mem _ (_ : ℂ) ((m j).1 _)
    · have k (j) : Φ j (T.grid true x) 0 = _ := congrFun (k j) x
      simp [fill, k, twist_update_of_ne, update_comm (show (false, true) ≠ (true, true) by simp)]
  · have : FinDim (L p) := A.finDim ..
    rw [excess_comap]
    refine (excess_mono (B := (L p).map (.funLeft S M (T.grid true))) (Submodule.map_le_iff_le_comap.2 (iInf_le _ p)) le_rfl).trans ?_
    rw [excess_of_ge (by rintro _ ⟨Φ, m, rfl⟩; exact ⟨_, m.1 0, rfl⟩), show realDim (K p) = _ from realDim_map_eq fun Φ m z => ?_]
    · grw [realDim_map_le, ← h, A.realDim_eq_mul_size]; linarith
    · exact A.plane_eq_zero m (T.apart true) (by simp [degree_le]) fun x =>
        B.eq_zero (m.2 _) (y := fun _ : Unit => 0) Subsingleton.pairwise le_rfl fun _ => congrFun z x

theorem le_value_of_count : (T.bound - T.side ^ 4 * u) * size S M ≤ T.value F e := by
  have a := (excess_mono (A := T.corner F e) (inf_le_left.trans inf_le_left) le_rfl).trans (T.excess_fill_le F e h)
  have b := (realDim_sup_of_disjoint (T.disjoint_corner F e)).ge.trans (realDim_mono (sup_le_sup_left (inf_le_left.trans inf_le_left) _))
  have c := add_le_add (T.le_realDim_axis F e true false) (T.le_realDim_axis F e false true)
  have d := add_le_add (T.realDim_axis_inf_le F e true false) (T.realDim_axis_inf_le F e false true)
  simp only [degree, reduceIte, reduceCtorEq] at c d
  rw [excess_eq] at a
  simp only [bound, value]
  linarith [T.le_realDim_corner F e, realDim_sup_add_realDim_inf (T.axis F e true false) (T.axis F e false true)]

end Bell
