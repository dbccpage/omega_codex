import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Scalars.ConvergentSums
import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.Koszul
import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.Colourings
import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.RegularModules.Basic
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.CanonicalBundle

noncomputable section

namespace SteinbergRankThree.Lam.Terms

open GaussianFoundations Maass RankTwoForms Half Filter

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {Q Q' : Terms σ Hs G} {u v w : ℝ}

structure HasWidth (Q : Terms σ Hs G) (w : ℝ) : Prop where
  nonneg : 0 ≤ w
  mem : Q.In (canonical w)
  le : Q.IsBoundedByWeight fun i z => canon z ^ expo w i

theorem hasWidth_one : (one : Terms σ Hs G).HasWidth 0 := ⟨le_rfl, canonical_zero (σ := σ) ▸ in_one, by simp [IsBoundedByWeight]⟩

namespace HasWidth

theorem mul (h : Q.HasWidth v) (k : Q'.HasWidth w) (e : u = v + w) : (Q.mul Q').HasWidth u :=
  e ▸ ⟨add_nonneg h.1 k.1, (h.mem.mul k.mem).same (canonical_add h.1 k.1).symm,
    (h.le.mul k.le).mono ((scaledExponent_add h.1 k.1).mono fun i e z => by rw [e, pow_add])⟩

theorem pow (h : Q.HasWidth w) : ∀ n : ℕ, (Q.pow n).HasWidth (n * w)
  | 0 => by simpa [Terms.pow] using hasWidth_one
  | n + 1 => h.mul (h.pow n) (by push_cast; ring)

theorem op_mem (h : Q.HasWidth v) {L : Label K Hs Γ G} {s} (m : s ∈ L.sections (canonical w)) (p : 0 ≤ w) (e : u = v + w) :
    Q.op L.toCuts s ∈ L.sections (canonical u) := h.mem.op_mem (e ▸ canonical_add h.1 p) m

end HasWidth

variable (K) in
theorem exists_generators : ∃ m : ℕ, ∀ u > 0, ∃ Q : Fin m → Terms σ Hs G, (∀ c, (Q c).HasWidth u) ∧ ∀ L : Label K Hs Γ G, ∀ w > 2 * m * u,
    L.sections (canonical (u + w)) ≤ ⨆ c, (L.sections (canonical w)).map ((Q c).op L.toCuts) := by
  let N := polarisation.net G
  refine ⟨N.m, fun u p => ?_⟩
  have s := N.isScalar (σ := σ) (half_pos p)
  have j (v) : (N.cocycle (σ := σ) (v / 2)).Same (canonical v) := by
    simpa [N, mul_div_cancel₀] using cocycle_polarisation (σ := σ) (v / 2)
  refine ⟨fun c => ⟨_, _, _, (s c).measurable, fun a _ => (N.isFn c a).pow _, (s c).isMult, (s c).small⟩,
    fun c => ⟨p.le, .same (fun γ => ?_) (j u), fun a R => ?_⟩, fun L w l => ?_⟩
  · exact (N.permutes γ).imp fun e h a => ⟨(h c a).1, by simp [(h c a).2, mul_pow]⟩
  · filter_upwards [eventually_exponent_nat_mul 2 (u / 2)] with i e z _
    rw [Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero] at e
    rw [e, pow_mul, nnnorm_pow]; gcongr; exact N.le c a z
  have q : 0 < w := lt_of_le_of_lt (by positivity) l
  have e {v} (o : 0 ≤ v) : L.T (canonical (w / 2) * N.cocycle (v / 2)) (metric (w / 2) * N.weight (v / 2)) = L.sections (canonical (v + w / 2)) := by
    refine (Label.T_eq_sections ((isMetric_metric _).mul (polarisation.isMetric _)) ((keeps_metric _).mul (N.keeps_weight _))).trans ?_
    exact Label.sections_congr (add_comm v _ ▸ ((Cocycle.Same.refl _).mul (j v)).trans (canonical_add (half_pos q).le o).symm)
  have h := (N.regular L (isWide_metric (half_pos q)) (keeps_metric _)).eq_iSup (v := w / 2 / 2) (by positivity) (half_pos p) (by dsimp only; linarith)
  rw [← add_div, e (by positivity), e (by positivity), add_right_comm, add_halves, add_comm] at h
  exact h.le

variable (K) in
theorem exists_monomials : ∃ C : ℝ, ∀ u > 0, ∀ a : ℕ, ∃ (ι : Type) (_ : Finite ι) (Q : ι → Terms σ Hs G), (∀ c, (Q c).HasWidth (a * u)) ∧
    ∀ L : Label K Hs Γ G, ∀ w ≥ C * u, L.sections (canonical (a * u + w)) ≤ ⨆ c, (L.sections (canonical w)).map ((Q c).op L.toCuts) := by
  obtain ⟨m, h⟩ := exists_generators K
  refine ⟨2 * m + 1, fun u p a => ?_⟩
  obtain ⟨Q, q, h⟩ := h u p
  induction a with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ => one, by simpa using hasWidth_one, fun L w _ s m => ?_⟩
    rw [Nat.cast_zero, zero_mul, zero_add] at m
    exact Submodule.mem_iSup_of_mem () ⟨s, m, (op_one _ s).trans (Label.mem_sections.1 m).1⟩
  | succ a k =>
    obtain ⟨ι, _, Q', q', k⟩ := k
    refine ⟨Fin m × ι, inferInstance, fun c => (Q c.1).mul (Q' c.2), fun c => (q _).mul (q' _) (by push_cast; ring), fun L w l => ?_⟩
    rw [show (a + 1 : ℕ) * u + w = u + (a * u + w) by push_cast; ring]
    refine (h L _ (by linarith [show 0 ≤ a * u by positivity])).trans (iSup_le fun c => Submodule.map_le_iff_le_comap.2 ((k L w l).trans ?_))
    exact iSup_le fun b => Submodule.map_le_iff_le_comap.2 fun s m => Submodule.mem_iSup_of_mem (c, b) ⟨s, m, op_mul ..⟩

end SteinbergRankThree.Lam.Terms
