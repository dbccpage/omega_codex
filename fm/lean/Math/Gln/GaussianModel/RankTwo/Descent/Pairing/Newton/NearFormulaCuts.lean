import Gln.GaussianModel.RankTwo.Descent.Pairing.Defs
import Gln.GaussianModel.RankTwo.Foundations.Cuts.Basic
import Gln.GaussianModel.RankTwo.Points.Values.SystemLattices

namespace RankTwoForms.Descent.Newton
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Points
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Quadrics S f}
  {L L' : Samp K.Res Q.P} {X Z : Sys (Fun K)} {a x x' u u' v v' u₁ u₂ v₁ v₂ ε ε₁ ε₂ δ τ : ℝ} {U : Set Lattices.Lat} {p : ℝ × ℝ}

theorem rect_mul (h : Q.HasRect L x U a p u₁ v₁ ε₁) (h' : Q.HasRect L' x' U a p u₂ v₂ ε₂) (e : u₁ + u₂ = u := by ring) (e' : v₁ + v₂ = u' := by ring)
    (l : ε₁ + ε₂ ≤ ε := by linarith) : Q.HasRect (L * L') (x * x') U a p u u' ε := by
  obtain ⟨⟨η, s, h⟩, η', s', h'⟩ := And.intro h h'
  exact ⟨η + η', by linarith, (h.mul h').mono (le_of_eq (by rw [← e]; ring)) (le_of_eq (by rw [← e']; ring))⟩

theorem rect_zero (h : L.RankLE (Q.above U) x) (s : L.shortfall (Q.above U) x ≤ ε * x) (x0 : 0 < x) (e : 0 ≤ ε) : Q.HasRect L x U a p 0 0 ε := by
  have ⟨η, small, g⟩ : ∃ η, η * (Q.above U).mass ≤ ε ∧ L.Generates (Q.above U) x η := by
    obtain m | m := (Q.above U).mass_nonneg.eq_or_lt
    · exact ⟨0, by simpa, h.generates (by rw [← m, mul_zero]; exact L.mean_rank_nonneg _)⟩
    · exact ⟨ε / _, (div_mul_cancel₀ _ m.ne').le, x0, by positivity, h, s.trans_eq (by field_simp)⟩
  exact ⟨η, small, by simpa using (g.hasCut (V := Q.blockFibre p a 0) (by simp)).hasDoubleCut (V' := Q.blockFibre p 0 a) (by simp)⟩

theorem rect_lattice {L} (l : Q.IsLattice Q.w X L) (x : 0 < X.rank) : Q.HasRect (L.map red) X.rank U a p 0 0 0 :=
  have r := ((l.hasRank Q.generic).map red).restrict (Q.plane ⁻¹' U)
  rect_zero r.le (by rw [zero_mul]; exact Eq.le r.ge) x le_rfl

def Splits (Q : Quadrics S f) (U : Set Lattices.Lat) (a : ℝ) (p : ℝ × ℝ) (u u' v v' ε : ℝ) (Z : Sys (Fun K)) : Prop :=
  ∃ (L : _) (G : Samp K.Res Q.P), Q.IsLattice Q.w Z L ∧ G.IsSub (L.map red) ∧ Q.HasRect G Z.rank U a p u u' ε ∧
    Q.HasRect (L.map red) Z.rank Uᶜ a p v v' ε ∧ Q.above Uᶜ G.rank ≤ ε * Z.rank

theorem Splits.over (h : Splits Q U a p u u' v v' ε Z) : Z.Over (Fun.const K).range ⊤ := by
  obtain ⟨_, _, ⟨_, ⟨N, A, _, _, -, rfl, -⟩, -⟩, -, ⟨_, _, r⟩, -⟩ := h
  exact Sys.over_sys.2 ⟨SitedFieldEmbedding.range_self .., trivial, by simpa using r.left.generates.pos⟩

theorem Splits.mul (h : Splits Q U a p u u' v v' ε Z) (x : X.Over (Fun.const K).range (fnField S f)) : Splits Q U a p u u' v v' ε (Z * X) := by
  obtain ⟨⟨L, G, l, s, r, r', small⟩, L', l', e⟩ := And.intro h (Q.generic.exists_isLattice x)
  refine ⟨L * L', G * L'.map red, l.mul l', ?_⟩
  rw [Samp.map_mul, Sys.rank_mul, Samp.rank_mul']
  refine ⟨s.mul_right _, rect_mul r (rect_lattice l' x.pos), rect_mul r' (rect_lattice l' x.pos), ?_⟩
  simpa [e, mul_assoc] using mul_le_mul_of_nonneg_right small x.pos.le

theorem exists_splits (Q : Quadrics S f) (σ c) (u : MeasurableSet U) (δ0 : 0 < δ) (τ0 : 0 < τ) : ∃ s, Member.total s ≤ τ ∧
    ∀ ⦃a p X F⦄, Q.Typed σ X U a p δ → Q.Framed F c a p δ → Splits Q U a p ((1 - δ) * (c 0 + σ.1)) ((1 - δ) * (c 1 + 2 * σ.2))
      ((1 - δ) * (c 0 + 2 * σ.1)) ((1 - δ) * (c 1 + σ.2)) (3 * δ) (X * F * sysOver S f (S.prod s)) := by
  obtain ⟨s, total, J, sub, near⟩ := Q.separate u (lt_min δ0 τ0)
  refine ⟨s, total.trans (min_le_right ..), fun a p X F ⟨_, _, L, l, r₁, r₂⟩ ⟨_, L', l', r⟩ => ?_⟩
  have plain := Q.isLattice_plain Q.w s
  have rank : (sysOver S f (S.prod s)).rank = (2 ^ s.card)⁻¹ := by
    rw [← plain.mean_rank Q.generic, show (Q.plain s).rank = _ from funext fun _ => Q.rank_plain]; simp
  have pos : 0 < (sysOver S f (S.prod s)).rank := by rw [rank]; positivity
  have key {V} {φ : Q.P → ℝ} (b : Bdd φ) (h : ∀ z, Q.plane z ∈ V → 2 ^ s.card * φ z ≤ |2 ^ s.card * J.rank z - U.indicator 1 (Q.plane z)|) :
      Q.above V φ ≤ δ * (sysOver S f (S.prod s)).rank := by
    have : Bdd fun z => U.indicator (1 : Lattices.Lat → ℝ) (Q.plane z) := ((Bdd.const 1).indicator U).comp _
    rw [rank, le_mul_inv_iff₀' (by positivity), ← Weight.const_mul]
    exact ((Weight.restrict_mono _ h).trans (Weight.apply_le (Q.w.restrict_le _) fun _ => abs_nonneg _)).trans (near.trans (min_le_left ..))
  have l := l.mul l'
  refine ⟨_, (L * L').map red * J, l.mul plain, by rw [Samp.map_mul _ (Q.plain s)]; gcongr, ?_, ?_, ?_⟩
  · simp only [Samp.map_mul, Sys.rank_mul]
    refine rect_mul (rect_mul r₁ (r U u) rfl rfl le_rfl)
      (rect_zero ((((plain.hasRank Q.generic).le.map red).sub sub).restrict _) (key (by fun_prop) fun z m => ?_) pos δ0.le)
    rw [rank, abs_sub_comm, posPart_def, mul_max_of_nonneg _ _ (by positivity)]; simp [m, mul_sub, -tsub_le_iff_right, le_abs_self]
  · simp only [Samp.map_mul, Sys.rank_mul]
    exact rect_mul (rect_mul r₂ (r _ u.compl) rfl rfl le_rfl) (rect_lattice plain pos)
  · have := (X * F).rank_nonneg
    have k := key (V := Uᶜ) (φ := J.rank) (by fun_prop) fun z (m : _ ∉ U) => by simp [m, -abs_mul, le_abs_self]
    grw [mul_comm _ J, Samp.rank_mul', (((l.hasRank Q.generic).le.map red).restrict _).mean_mul_le J.rank_nonneg, Sys.rank_mul _ (sysOver ..)]
    linear_combination (X * F).rank * (k + 2 * δ * pos.le)

end RankTwoForms.Descent.Newton
