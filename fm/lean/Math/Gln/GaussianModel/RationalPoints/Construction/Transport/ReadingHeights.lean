import Gln.GaussianModel.RationalPoints.Construction.Transport.Trivialization
import Gln.GaussianModel.RationalPoints.Construction.Transport.Modules.Main
import Gln.GaussianModel.RationalPoints.Construction.Transport.Stages.Main

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport.Scene
open Filter Finset SlopeInstability Plane Topology
variable {k : Type} [Field k] [Ground k] [Uncountable k] [CharZero k] {L : Lin} [World L] [Module k L.M] [Scalars k L]
  [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.Equipped k] [c.spectrum.Growth] {e : c.spectrum.N} {D C s : ℝ} (S : Scene k e D)
  {K : Lin} [Ranked K] [Module k K.M] [Linear k K] {F : Type} [Finite F] {t : Fin 2 → ℤ} {N : ℕ → ℕ+}

theorem sub (n j) (w : S.layout.Offset n) : S.layout.Subsheaves₂ n j ((S.layout.fibres n j).lo w) ∧ (S.layout.fibres n j).lo w ≤ (S.layout.fibres n j).hi w :=
  have f := (S.seat n j.1).fair w
  ⟨⟨f.on _, (f.fin _ 0).1⟩, f.mono (Nat.le_succ _)⟩

abbrev degree (x : Fin 2 → e.ideal) (n) (j : S.J n) : Adding L :=
  adding (S.seat n j.1).ω.toSheaf S.base (ShiftEquivariantMap.ofMatrix e.ideal (S.seat n j.1).L x) (((S.seat n j.1).setting.chern j.2).1 (ShiftEquivariantMap.ofMatrix e.ideal (S.seat n j.1).L x))

theorem rk_top (n j) : rk ((S.layout.fibres n j).top fun p : F × S.layout.Offset n => p.2) - rk (S.layout.bot (F := F) n j) =
    Nat.card F * Nat.card (S.layout.Offset n) * S.layout.size n j := by
  let := Fintype.ofFinite (F × S.layout.Offset n)
  rw [rk_pi, rk_pi, ← sum_sub_distrib, ← Nat.cast_mul, ← Nat.card_prod, Nat.card_eq_fintype_card, ← nsmul_eq_mul]
  refine sum_eq_card_nsmul fun p _ => ?_
  simp only [Fibres.of_hi, Fibres.of_lo, ((S.seat n j.1).fair p.2).rk_eq, Chain.rank]
  exact (sub_sub_sub_cancel_right ..).symm

variable {S} {Λ : S.stages.Limit (hyperfilter ℕ) k K} {W : FlatSheaf k (Fin 2 → e.ideal) K}

variable (Λ) in
def General.lines (h : S.General) : Lines k K := (S.limit Λ).lines S.sub h.trivial

namespace General
variable (h : S.General) (g : Λ.Gives W) (l : S.layout.Level t) (short : t 0 ^ 2 + t 1 ^ 2 ≤ 2) (scale : S.layout.Scale N s) {ξ : LineBundle (Points.M k)} {z : F → tors k}
include h g

section
include short

theorem ht_values (big : Enough ξ z) (a) : W.Fin (whole e a) (((S.limit Λ).levelValueSpace S.sub l scale).values ξ z) ∧
    W.ht (whole e a) (((S.limit Λ).levelValueSpace S.sub l scale).values ξ z) ≤ D * ‖∑ i, (t i : ℝ) • (whole e a i).1‖ ^ 2 / ‖e‖ ^ 2 / s ^ 2 := by
  obtain ⟨δ, C, u, -, small, lim, le, many⟩ := h.exists_many short a
  obtain ⟨X, Y, p, v, large, fin, high⟩ := (S.limit Λ).exists_val S.sub (D := S.degree (whole e a)) l.one scale big small
    (fun n j => ⟨adding_le .., many n j⟩)
    fun n j w => ⟨((S.seat n j.1).fair w).on _, Class.iInf_apply.2 (((S.seat n j.1).fair w).fin _)⟩
  rw [SectionValueSpace.values_apply, SectionValueSpace.greatest_eq _ big, ← SectionValueSpace.eq_full _ big v (big.le_rk large)]
  refine S.ht_le g p (lim.div_const _) (fun n j _ => Class.iInf_apply.1 (fin n j).2 _) ?_
  filter_upwards [high, scale.eq] with n high eq
  grw [← le n]
  refine (S.layout.sum_mono (n := n) fun j => (div_le_iff₀' (by simp)).2 ((high j).trans_eq ((div_mul_eq_mul_div ..).trans (mul_div_assoc ..)))).trans_eq ?_
  simp only [Layout.sum, Finset.sum_div, eq]; exact sum_congr rfl fun _ _ => by ring

theorem fin_values (x) : ((S.limit Λ).levelValueSpace S.sub l scale).values.ValuesInClass (W.Fin x) := fun {ξ _ _ _ _} d pos i le =>
  W.fin_of_span (by rintro _ ⟨j, rfl⟩; convert (h.ht_values (ξ := ξ) g l short scale ⟨i, by omega, by omega⟩ (Pi.single j 1)).1; exact whole_single j)
    ((span_realVectorEmbedding (e := e) (I := Fin 2)).ge Submodule.mem_top)

theorem neutral_values {a} (zero : D = 0 ∨ t ⬝ᵥ a = 0) (v : e.ideal) : ((S.limit Λ).levelValueSpace S.sub l scale).values.ValuesInClass (W.Neutral fun i => (a i : ℝ) • v) :=
  fun {ξ _ _ _ _} d pos i le => by
    obtain ⟨_, φ, rfl⟩ := v
    have := h.ht_values (ξ := ξ) g l short scale ⟨i, by omega, by omega⟩ a
    convert W.neutral_mul φ (W.neutral_iff_le.2 ⟨this.1, this.2.trans_eq ?_⟩)
    · exact Subtype.ext (smul_mul_assoc ..).symm
    rcases zero with rfl | zero
    · simp
    · simp only [whole, realVectorEmbedding_apply, smul_smul, ← sum_smul, show ∑ i, (t i : ℝ) * a i = 0 from mod_cast zero]; simp

end

def reading : FlatSheafReading Unit W := (h.lines Λ).reading
  (Fin.forall_fin_two.2 ⟨fun x _ => h.fin_values g _ (by simp) _ x, fun x _ => h.fin_values g _ (by simp) _ x⟩)
  (Fin.forall_fin_two.2 ⟨fun x e _ => (show x = fun i => ((![0, 1] i : ℤ) : ℝ) • x 1 by simpa [funext_iff]) ▸ h.neutral_values g _ (by simp) _ (.inr (by simp)) _,
    fun x e _ => (show x = fun i => ((![1, 0] i : ℤ) : ℝ) • x 0 by simpa [funext_iff]) ▸ h.neutral_values g _ (by simp) _ (.inr (by simp)) _⟩)
  fun x e _ => (show x = fun i => ((![1, 1] i : ℤ) : ℝ) • x 1 by simpa [funext_iff]) ▸ h.neutral_values g _ (by simp) _ (.inr (by simp)) _

theorem neutral_line (zero : D = 0) (H i x) : W.Neutral x ((h.lines Λ).divisible.div H fun p => line (p i)) := by
  have (a : Fin 2 → ℤ) (v : e.ideal) := Lines.mem_axis (Λ := h.lines Λ) (i := i) (K := W.Neutral fun i => (a i : ℝ) • v)
    (by fin_cases i <;> exact fun _ => h.neutral_values g _ (by simp) _ (.inl zero) v) H
  convert W.neutral_add (this ![1, 0] (x 0)) (this ![0, 1] (x 1))
  simp [funext_iff]

end General
end GaussianFoundations.Points.Construction.Transport.Scene
