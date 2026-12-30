import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.NeutralBundle

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι : Type} [AddCommGroup U]
  [Module ℝ U] [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] [Finite ι] {k : Type} [Field k] [Module k L.M] [Scalars k L] [c.C.toClass.HasScalars k]
  {W : Stages c U I} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {K : Lin} [Ranked K] [Module k K.M] [Linear k K]

theorem exists_projection (V : Submodule ℝ U) [IsProbeSpace V] : ∃ p : ShiftEquivariantMap U U, (∀ x, p x ∈ V) ∧ ∀ x ∈ V, p x = x := by
  obtain ⟨q, pos⟩ := Form.exists_posDef U
  let O := LinearMap.BilinForm.orthogonal q.bil V
  have d : Disjoint V O := Submodule.disjoint_def.2 fun x m o => by_contra fun n => (pos x n).ne' ((q.bil_self x).symm.trans (o x m))
  have s := ((LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint fun x v h => (q.bil_comm v x).trans h).2 d).sup_eq_top
  have ex x : ∃ y ∈ V, x - y ∈ O := by
    obtain ⟨y, m, z, o, rfl⟩ := Submodule.mem_sup.1 (s.ge (Submodule.mem_top (x := x)))
    exact ⟨y, m, by rwa [add_sub_cancel_left]⟩
  choose p m o using ex
  have u {x y} (h : y ∈ V) (h' : x - y ∈ O) : p x = y :=
    sub_eq_zero.1 (Submodule.disjoint_def.1 d _ (sub_mem (m x) h) (by simpa only [sub_sub_sub_cancel_left] using sub_mem h' (o x)))
  refine ⟨⟨⟨⟨p, fun x y => u (add_mem (m x) (m y)) (add_sub_add_comm x .. ▸ add_mem (o x) (o y))⟩,
    fun t x => u (V.smul_mem t (m x)) (smul_sub t x _ ▸ O.smul_mem t (o x))⟩, fun z x => u (IsProbeSpace.shift_mem z (m x)) fun v h => ?_⟩, m,
    fun x h => u h (by simp)⟩
  have := q.bil_shift (Probe.shift z⁻¹ v) (x - p x) z
  rw [show q.bil (Probe.shift z⁻¹ v) (x - p x) = 0 from o x _ (IsProbeSpace.shift_mem _ h)] at this
  simpa [Probe.shift_shift] using this

namespace Stages

theorem Neutral.exists_gives (N : W.Neutral 𝒰) (sw : c.C.HasSwaps) (Λ : W.Limit 𝒰 k K)
    (form : ∀ {ι : Type} [Finite ι] {X : W.Family ι}, W.Fin X → ∀ n, ∃ g : Form U, ∀ x, g x = (W n).ht x (X n))
    (best : ∀ {ι : Type} [Finite ι] {X : W.Family ι}, W.Has X →
      ∃ (Y : W.Family ι) (V : Submodule ℝ U), IsProbeSpace V ∧ W.Fin Y ∧ Tendsto (fun n => (W n).dist (Y n) (X n)) 𝒰 (𝓝 0) ∧ W.BestOn 𝒰 Y V ∧
        ∀ (x) (X' : W.Family ι) (C), W.Fin X' → Tendsto (fun n => (W n).dist (X' n) (X n)) 𝒰 (𝓝 0) → (∀ᶠ n in 𝒰, (W n).ht x (X' n) ≤ C) → x ∈ V) :
    ∃ F, Λ.Gives F := by
  choose view le tends slopes using fun x => Λ.exists_view N x sw
  have ex (ι : Type) [Finite ι] (Y : K.Sub ι) : ∃ (X : W.Family ι) (V : Submodule ℝ U), IsProbeSpace V ∧ Λ.To X Y ∧ W.Fin X ∧ W.BestOn 𝒰 X V ∧
      ∀ x, Λ.Bounded x Y ↔ x ∈ V := by
    obtain ⟨A, a⟩ := Λ.exists_to Y
    obtain ⟨X, V, p, f, d, b, all⟩ := best a.has
    exact ⟨X, V, p, a.congr f.1 d, f, b, fun x => ⟨fun ⟨X', C, t, f, l⟩ => all x X' C f (t.dist_zero a) l,
      fun m => let ⟨C, l⟩ := (b.best m).bounded f N.size; ⟨X, C, a.congr f.1 d, f, l⟩⟩⟩
  choose X V probes lim fin best iff using ex
  have ht {ι : Type} [Finite ι] {Y : K.Sub ι} {x} (m : x ∈ V ι Y) := tends x (lim ι Y) (fin ι Y) ((best ι Y).best m)
  refine ⟨⟨Λ.bounded N, view, fun x => Class.scalar _, fun Y => (iff ..).2 (zero_mem _), fun a b => (iff ..).2 (add_mem ((iff ..).1 a) ((iff ..).1 b)),
    fun t a => (iff ..).2 (Submodule.smul_mem _ t ((iff ..).1 a)), fun z a => (iff ..).2 ((probes ..).shift_mem z ((iff ..).1 a)),
    fun {ι} _ Y => ?_, fun {ι} _ x t => isClosed_of_closure_subset fun Y m => ?_⟩,
    N, fun t f l => ⟨⟨_, _, t, f, l⟩, le _ t f l⟩, fun Y => ⟨_, lim _ Y, fin .., (best _ Y).mono fun x => (iff ..).1⟩, slopes _⟩
  · obtain ⟨p, m, e⟩ := exists_projection (V ι Y)
    choose g eq using form (fin ι Y)
    refine ⟨⟨fun x => GaussianFoundations.ht ((view (p x)).ev Y), isClosed_forms.mem_of_tendsto (b := 𝒰) (f := fun n => ⇑(Form.comap p (g n)))
      (tendsto_pi_nhds.2 fun x => (ht (m x)).congr fun n => (eq n _).symm) (.of_forall fun _ => Form.mem _)⟩,
      fun x => ht_nonneg ((view _).bdl ((iff ..).2 (m x))), fun x b => congrArg (fun x => GaussianFoundations.ht ((view x).ev Y)) (e x ((iff ..).1 b))⟩
  · have (ε : ℝ) : ∃ E : K.Sub ι, 0 < ε → ∀ᶠ n in 𝒰, (W n).dist (X ι E n) (X ι Y n) ≤ ε ∧ (W n).ht x (X ι E n) ≤ t + ε := by
      by_cases p : 0 < ε
      · obtain ⟨E, ⟨b, l⟩, d⟩ := Metric.mem_closure_iff.1 m ε p
        exact ⟨E, fun _ => (((lim ι E).tendsto_dist (lim ι Y)).eventually_le_const (dist_comm Y E ▸ d)).and
          ((ht ((iff ..).1 b)).eventually_le_const (by linarith))⟩
      · exact ⟨Y, (p · |>.elim)⟩
    choose E e using this
    obtain ⟨ε, -, z, e⟩ := exists_slow_pos e
    have f := Fin.splice (fun ε => fin ι (E ε)) ε
    have a := (lim ι Y).congr f.1 (squeeze_zero' (.of_forall fun n => Stage.dist_nonneg ..) (e.mono fun _ => And.left) z)
    have b {δ : ℝ} (p : 0 < δ) : ∀ᶠ n in 𝒰, (W n).ht x (X ι (E (ε n)) n) ≤ t + δ := by
      filter_upwards [e, z.eventually_le_const p] with n e _; linarith [e.2]
    exact ⟨⟨_, _, a, f, b one_pos⟩, le_of_forall_pos_le_add fun _ p => le x a f (b p)⟩

end Stages
end GaussianFoundations.Points.Construction.Flat
