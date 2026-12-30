import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Defs

noncomputable section
namespace SteinbergRankThree.Descent.Base.Flow
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Variety Filter Topology
variable {G : HaarGroup} {B : Base G} (Φ : B.Flow) {X Y : Sys B.Ω} {ι : Type} [Finite ι] {s w η : ℝ}

theorem const_iff (s) (K' : B.Ω.Sub ι) : B.V.const K' ↔ ∃ K, B.V.const K ∧ (Φ.fn s).emb K = K' :=
  ⟨fun c => (Φ.onto s c).imp fun _ h => ⟨h.1, (Surface.Var.Map.ofHom_const _ _ h.1).trans h.2⟩, fun ⟨_, c, e⟩ => e ▸ (Φ.fn s).const c⟩

theorem over_sys (x : X.Over B.V.const B.V.field) (s) : (Φ.sys s X).Over B.V.const B.V.field :=
  x.map _ B.V.le (fun _ => (Φ.fn s).const) fun _ => (Φ.fn s).field

theorem sys_mul (x : X.Over B.V.const B.V.field) (y : Y.Over B.V.const B.V.field) : Φ.sys s (X * Y) = Φ.sys s X * Φ.sys s Y :=
  Sys.map_mul _ B.V.le x y

theorem sys_pow (x : X.Over B.V.const B.V.field) (m : ℕ) : Φ.sys s (X ^ m) = Φ.sys s X ^ m := Sys.map_pow _ B.V.le x m

theorem hull_sys (x : X.Over B.V.const B.V.field) (Λ) : (Φ.sys s X).hull B.V.const Λ = X.hull B.V.const Λ :=
  Sys.hull_map _ B.V.le (Φ.const_iff s) x Λ

theorem finite_sys (x : B.V.Finite X) (s) : B.V.Finite (Φ.sys s X) := (Φ.fn s).towerHom.finite x

theorem cls_sys (x : B.V.Finite X) : B.V.cls (Φ.sys s X) = Φ.cl s (B.V.cls X) := ((Φ.fn s).towerHom.cl_cls x).symm

theorem cl_H : Φ.cl s B.H = Real.exp s • B.H := by simp [cl]

theorem dot_cl (a b) : Φ.cl s a ⬝ Φ.cl s b = Real.exp s ^ 2 * (a ⬝ b) := by simp [cl]

theorem H_dot_cl (b) : B.H ⬝ Φ.cl s b = Real.exp s * (B.H ⬝ b) :=
  mul_left_cancel₀ (Real.exp_pos s).ne' (by rw [← smul_dot, ← Φ.cl_H, Φ.dot_cl]; ring)

theorem width_sys (x : B.V.Width X w) (s) : B.V.Width (Φ.sys s X) (Real.exp s * w) := by
  obtain ⟨ι, _, L, α, l, le, rfl⟩ := x
  choose T m e _ h using fun i => (Φ.fn s).map_pad (l.mem i)
  have p := Real.exp_pos s
  refine ⟨ι, ‹_›, T, fun i => (Scaling.exp s).app (α i), ⟨m, fun i => ⟨B.v.subset (m i), ?_, ?_⟩, fun i => (l.fixes i).scaling fun _ => id, fun i => ?_⟩, ?_, ?_⟩
  · exact (closure_mono (Function.support_subset_iff'.2 fun u z => by simp [Function.notMem_support.1 z])).trans (l.fits i).small
  · rw [e, Scaling.peak_app, mul_left_comm]; exact mul_le_mul_of_nonneg_left (l.fits i).wide p.le
  · rw [← Divisor.area_pos, Scaling.area_app]; exact mul_pos (pow_pos p 2) (Divisor.area_pos.2 (l.ne_zero i))
  · grw [← le, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun i _ => by rw [e, Scaling.peak_app, Scaling.exp_scale]; ring).le
  · simp only [← h]
    exact (Sys.map_prod _ B.V.le fun i _ => B.v.over_pad (l.mem i) (l.fits i) (l.ne_zero i)).symm

def pads (s η : ℝ) : Filter (Sys B.Ω × ℝ) := (B.V.pads η).map fun p => (Φ.sys s p.1, p.2 / Real.exp s ^ 2)

theorem pads_neBot (p : 0 < η) (s) : (Φ.pads s η).NeBot := (B.V.pads_neBot p).map _

theorem pads_le (s η) : Φ.pads s η ≤ B.V.pads (Real.exp s * η) := fun Q q => B.v.tower.eventually_pads.2 fun T m e => by
  obtain ⟨U, u, w, -, h⟩ := (Φ.fn s).map_pad m
  have := B.v.tower.eventually_pads.1 q U u (e ▸ w)
  have t := (Scaling.exp (G := G) s).tendsto_app ⊥
  filter_upwards [t.eventually this] with α a
  rw [← h, Scaling.area_app, mul_comm, ← div_div] at a
  exact a

end SteinbergRankThree.Descent.Base.Flow
