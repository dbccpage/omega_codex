import Gln.GaussianModel.RationalPoints.Construction.BellInequality.GradedSheaves.Defs
import Gln.GaussianModel.RationalPoints.Construction.BellInequality.GradedSheaves.Labels.Events
import Gln.GaussianModel.RationalPoints.Construction.BellInequality.GradedSheaves.Labels.LimitLabels
import Gln.GaussianModel.RationalPoints.Construction.BellInequality.Comparison.Main
import Gln.GaussianModel.RationalPoints.Construction.Transport.Stages.Degeneration

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport.Scene
open Filter Topology Finset Galois Poincare Plane Flat.Stages
variable {k : Type} [Field k] [Ground k] [Uncountable k] [CharZero k] {L : Lin} [World L] [Module k L.M] [Scalars k L]
  [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.Equipped k] [c.spectrum.Growth] {π : c.spectrum.Zero} {e : c.spectrum.N}
  {D : ℝ} (S : Scene k e D) {K K₀ : Lin} [Ranked K] [Complete K] [Module k K.M] [Linear k K] [Ranked K₀] [Complete K₀] [Module k K₀.M] [Linear k K₀]

abbrev marked {Λ : S.stages.Limit (hyperfilter ℕ) k K} {F} (G : Λ.Gives F) : S.stages.Marked k (hyperfilter ℕ) :=
  { lin := K, limit := Λ, sheaf := F, gives := G, chern := fun n j => toChern (S.near n j), label := S.label Λ, labels := S.labels Λ }

theorem centred (minimal : Zeros.Spectrum.N.Minimal π e) : S.stages.Centred (hyperfilter ℕ) (fun n j => toChern (S.near n j))
    (fun n j => (S.seat n j.1).centre.1) (Pi.single 0 ⟨e, e.self_mem_ideal⟩) (Pi.single 1 ⟨e, e.self_mem_ideal⟩) e := by
  refine ⟨tendsto_const_nhds.congr fun n => .symm (((S.stages n).sum_congr fun j => mul_eq_zero_of_right _ ?_).trans (S.stages n).sum_zero), S.moment⟩
  have axis (i : Fin 2) : Pi.single i ⟨e, e.self_mem_ideal⟩ = realVectorEmbedding e (Pi.single i 1) :=
    funext fun a => Subtype.ext (by by_cases h : a = i <;> simp [h])
  have real : (S.near n j).1.realPart = _ := S.real_near n j
  rw [show (S.stages n j).form - (S.seat n j.1).centre.1 = (S.near n j).1 from add_sub_cancel_right .., axis, axis]
  generalize S.near n j = g at real
  have := Form.kappa_real (Pi.single 0 1) (Pi.single 1 1) minimal g.1.isSymm_matrix
  rw [← Form.realPart_eq, real] at this
  rw [this, ← g.1.bil_self, ← g.1.bil_self, Form.bil_realVectorEmbedding, Form.bil_realVectorEmbedding]
  simp [toChern_apply, mat]

theorem framed {bot top : S.stages.Family Unit} (b : ∀ n j, (S.seat n j.1).step 0 = bot n j) (t : ∀ n j, (S.seat n j.1).step (S.seat n j.1).chain.n = top n j) :
    ∃ i B, (S.stages.frame bot top i).Flat (hyperfilter ℕ) B := by
  have on n m j : On S.sites ((S.seat n m).step j) := Class.pack _ (S.on n m) (On.mono ((S.seat n m).on_sum j) S.subset)
  refine ⟨fun n j x => ?_, 1, S.isFlat.size, ?_⟩
  · rw [← b, ← t]
    exact ⟨(S.seat n j.1).isSubbundlePair_step (Nat.zero_le _) x, (S.stages n j).subq x, (S.seat n j.1).step_mono (Nat.zero_le _), (S.seat n j.1).step_mono j.2.2, on .., on .., on .., on ..⟩
  exact S.eventually_good.imp fun _ h q p => (h q p).mono fun n h => ⟨S.cover n, h.1, h.2.1, h.2.2, fun j => ⟨b n j, t n j⟩⟩

variable {S} (h : S.Splits)

theorem Splits.framed : h.degeneration.Framed (hyperfilter ℕ) :=
  ⟨h.scene.framed (fun n j => (h.seat n j.1).step_zero) fun n j => (h.seat n j.1).step_last, S.framed (fun _ _ => rfl) fun _ _ => rfl⟩

def Splits.link (minimal : Zeros.Spectrum.N.Minimal π e) {Λ₀ : h.scene.stages.Limit (hyperfilter ℕ) k K₀} {Λ : S.stages.Limit (hyperfilter ℕ) k K} {F₀ F}
    (G₀ : Λ₀.Gives F₀) (G : Λ.Gives F) : Link (h.scene.marked G₀) (S.marked G) (Pi.single 0 ⟨e, e.self_mem_ideal⟩) (Pi.single 1 ⟨e, e.self_mem_ideal⟩) e where
  toDegeneration := h.degeneration
  flat₀ := ⟨1, ENNReal.ofReal_one ▸ h.scene.isFlat⟩
  flat := ⟨1, ENNReal.ofReal_one ▸ S.isFlat⟩
  centred₀ := h.scene.centred minimal
  centred := S.centred minimal
  spec := (h.degeneration.exists_gr Λ₀ Λ).choose
  to_gr t := (h.degeneration.exists_gr Λ₀ Λ).choose_spec.2 t

end GaussianFoundations.Points.Construction.Transport.Scene
