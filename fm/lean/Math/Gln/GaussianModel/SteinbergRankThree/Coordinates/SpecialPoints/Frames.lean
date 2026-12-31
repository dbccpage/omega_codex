import Gln.GaussianModel.SteinbergRankThree.Coordinates.SpecialPoints.StandardVertex
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.PolynomialSequences
import Gln.GaussianModel.SteinbergRankThree.Line.Frames.TameBasis

noncomputable section

namespace SteinbergRankThree.Coordinates.Cube
open Filter Topology GaussianFoundations Maass Maass.Adic Polynomial Real
open scoped Matrix

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] {𝔉 : Type} [Field 𝔉] [NumberField 𝔉] {v : Ideles.Place 𝔉}
  (Q : Line.Embedding v F) (z : Fin 3 → F) {σ : Scale} (m : σ → ℕ) (w : ℝ)

def poly₁ (i : σ) : (Fin ⌈w * unitDeg m i⌉₊ → F) →ₗ[F] F[X] := Fintype.linearCombination F fun k => binom z (m i) k

def jets (B : Line.Div v) (i : σ) : Matrix {p : 𝔉 × ℕ // p.2 < Line.orders (m i) (σ.N i) B p.1} (Fin ⌈w * unitDeg m i⌉₊) F :=
  .of fun p k => (taylor (Q.pos p.1.1) (binom z (m i) k)).coeff p.1.2

variable {Q z m w}

theorem taylor_poly₁ (i x y n) : (taylor y (poly₁ z m w i x)).coeff n = ∑ k : Fin _, (taylor y (binom z (m i) k)).coeff n * x k := by
  simp [poly₁, Fintype.linearCombination_apply, mul_comm]

namespace Standard
variable [IsUltrametricDist F] (h : Standard Q z)
include h

theorem bounded_taylor (P : σ.Poly fun i => ℓ ^ m i) :
    Bounded fun i => .of fun (p : Line.disc v (m i) × ℕ) (k : Fin ⌈w * unitDeg m i⌉₊) => (taylor (Q.pos p.1) (binom z (m i) k)).coeff p.2 := by
  refine ⟨1 + w, (eventually_slack_le P w (slack 1) one_pos).mono fun i s ⟨c, n⟩ k => ?_⟩
  obtain ⟨y, e⟩ := h.range_dot.superset (subset_closure ⟨c, rfl⟩)
  have := h.distorts.taylor_binom_le (m := m i) (x := y) (by rw [mem_rowBall_iff_norm_le, ← h.norm_dot, e]; exact h.mem_disc.1 c.2) zero_le_one k n
  rw [one_pow, mul_one, e] at this
  have q : (0 : ℝ) < ℓ := h.base ▸ Q.base_pos
  have l := (Nat.lt_ceil.1 k.2).le
  rw [add_mul, exp_add]
  refine this.trans (mul_le_mul (by grw [l, s]) ?_ (exp_nonneg _) (exp_nonneg _))
  grw [h.distorts.potential_le zero_le_one, l]; simp [unitDeg, ← mul_assoc, q.ne']

theorem bounded_jets (P : σ.Poly fun i => ℓ ^ m i) (B) : Bounded (jets Q z m w B) :=
  (h.bounded_taylor P).imp fun _ b => b.mono fun _ b p => b (⟨p.1.1, (Line.of_orders_ne_zero p.2.ne_bot).1⟩, p.1.2)

theorem moderate_iff (P : σ.Poly fun i => ℓ ^ m i) (x) :
    Moderate x ↔ Moderate fun i (p : Line.disc v (m i) × ℕ) => (taylor (Q.pos p.1) (poly₁ z m w i (x i))).coeff p.2 := by
  refine ⟨fun b => by simp only [taylor_poly₁]; exact (h.bounded_taylor P).moderate b, fun ⟨C, b⟩ => ⟨1 + C, ?_⟩⟩
  filter_upwards [b, eventually_slack_le P w (slack 1) one_pos] with i b s k
  have c : Set.range (dot z) ⊆ {y | y ∈ Metric.closedBall 0 (ℓ ^ m i) → ‖(poly₁ z m w i (x i)).eval y‖ ≤ exp (C * σ.N i)} :=
    h.range_dot ▸ closure_minimal (Set.range_subset_iff.2 fun c l => by simpa using b (⟨c, h.mem_disc.2 (by simpa using l)⟩, 0))
      (isClosed_imp (IsUltrametricDist.isOpen_closedBall _ (pow_pos (h.base ▸ Q.base_pos) _).ne') (isClosed_le (by fun_prop) continuous_const))
  have := h.distorts.norm_coef₁_le (m := m i) le_rfl (by simp) (q := poly₁ z m w i (x i)) (r := exp (C * σ.N i)) (fun y l n => by
    cases n; exacts [by simpa using c ⟨y, rfl⟩ (by simpa [h.norm_dot] using mem_rowBall_iff_norm_le.1 l), by simp [exp_nonneg]]) k
  grw [add_mul, exp_add, ← s, ← (Nat.lt_ceil.1 k.2).le, ← this]
  simp [poly₁, Fintype.linearCombination_apply, h.distorts.coef₁_binom, Fin.val_inj]

variable {K : Lin} [Tensor K] [Complete K] [IsRich K] {𝒜 : Adic σ F K} {C : Curve K (Line.Shift v) (Away v)}

omit [IsUltrametricDist F] in
theorem isLevel (l : Line.IsLevel v σ (m ·)) : IsLevel m := ⟨tendsto_natCast_atTop_iff.1 l.tendsto, l.poly.mono <| .of_forall fun i => by
  rw [h.pnorm]; exact Nat.pow_le_pow_left (Nat.le_self_pow three_ne_zero _) _⟩

theorem exists_frame (line : Line.IsLine Q 𝒜 (m ·) C) (full : C.IsFull) (p : 0 < w) (S : Set Site) (c : S.Countable) :
    ∃ T, (T ∈ C.frames ∧ T.width = w ∧ ∃ R : Chart _, T.sites = R.sites ∧ ∀ B, T.K B = 𝒜.ker R (Kills (jets Q z m w B))) ∧ Disjoint T.sites S := by
  have := charZero_of_injective_algebraMap (algebraMap ℚ_[ℓ] F).injective
  have P := (h.isLevel line.level).poly
  have u (i) : (0 : ℝ) < unitDeg m i := mod_cast unitDeg_pos m i
  obtain ⟨R, d, t⟩ := 𝒜.exists_chart (ι := fun i => Fin ⌈w * unitDeg m i⌉₊) (((Scale.Poly.const ⌈w⌉₊).mul (.mul .N (P.pow 3))).mono <| .of_forall fun i => by
    grw [Fintype.card_fin, Nat.ceil_le, Nat.cast_mul, ← Nat.le_ceil, unitDeg, pow_mul']) (.of_forall fun i => ⟨0, Nat.ceil_pos.2 (mul_pos p (u i))⟩) c
  obtain ⟨T, a, b, s, k⟩ := line.exists_frame_of_basis full p R (t ▸ ne_of_apply_ne rk (by simp)) (poly₁ z m w) (fun i => by
    refine le_antisymm ?_ fun q l => ⟨fun k => coef₁ z (m i) k q, ?_⟩
    · rw [poly₁, Fintype.range_linearCombination, Submodule.span_le, Set.range_subset_iff]
      exact fun k => mem_degreeLT.2 ((degree_le_of_natDegree_le (natDegree_binom_le ..)).trans_lt (by simp))
    · exact (Finset.sum_range fun k => coef₁ z (m i) k q • binom z (m i) k).symm.trans (h.distorts.sum_coef₁ (by simpa using mem_degreeLT.1 l))) (by
    convert (tendsto_nat_ceil_mul_div_atTop p.le).comp (tendsto_atTop_mono (g := fun i => (unitDeg m i : ℝ))
      (fun i => mod_cast Nat.le_of_dvd (unitDeg_pos m i) ⟨_, rfl⟩) σ.tendsto_cast) using 2 with i
    rw [Fintype.card_fin]; congr 1; simp [h.pnorm, unitDeg]; ring) (h.moderate_iff P)
  exact ⟨T, ⟨a, b, R, s, fun B => by simp only [k, taylor_poly₁]; rfl⟩, s ▸ d.symm⟩

end Standard
end SteinbergRankThree.Coordinates.Cube
