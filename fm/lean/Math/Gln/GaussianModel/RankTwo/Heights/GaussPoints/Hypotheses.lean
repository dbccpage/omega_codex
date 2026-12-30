import Gln.GaussianModel.RankTwo.Heights.GaussPoints.GenericCut
import Gln.GaussianModel.RankTwo.Points.Cuts.ExactBlocks
import Gln.GaussianModel.RankTwo.Points.Skew.Irreducible
import Gln.GaussianModel.RankTwo.Points.Values.LangtonTheorem
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.NearLegRotation

namespace RankTwoForms.Heights.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Points ValuedField Samp

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {γ : Weight Q.P} {b : ℝ} {u : MainLog} {M : Samp K Q.P}

variable (Q γ) in
def IsLow (M : Samp K Q.P) (b : ℝ) : Prop := ∃ X, Low S b X ∧ Q.IsLattice γ (sysOver S f X) M

variable (Q γ) in
structure Rules : Prop where
  generic : Q.IsGeneric γ
  irreducible : Q.Irreducible γ
  steady : Q.Steady γ
  sharpTurn : Q.SharpTurn γ (.of · ·) (IsLow Q γ)
  keeps : Q.KeepsShares γ

theorem exists_values {X} (l : Q.IsLattice γ X M) : ∃ A, Q.Values γ A M.kernel := by
  have key {N A X} [HasLim A] (h : Q.Values γ X A) : ∃ Y, Q.Values γ Y (sampledSystem₂ N A).kernel :=
    let ⟨g, _, e⟩ := exists_perm N A; ⟨_, e ▸ (Tracks.inf (Q.values_const γ N) h).copy g⟩
  obtain ⟨_, ⟨N, A, B, _, b, -, rfl⟩, i⟩ := l
  obtain ⟨N', R, -, rfl⟩ := iso_iff.1 i
  exact key (Tracks.image b (Q.values_const γ R))

theorem isLow_twist (h : Q.IsGeneric γ) (u) : IsLow (Q.twist (.act S (ratio u))) γ M b ↔ IsLow Q γ M (u.1.exp * b) := by
  refine ⟨fun ⟨X, x, l⟩ => ⟨_, ⟨S.alg_act x.alg _, ?_⟩, (h.isLattice_twist (.act S (ratio u)) x.over).1 l⟩,
    fun ⟨X, x, l⟩ => ⟨_, ⟨S.alg_act x.alg (ratio u)⁻¹, ?_⟩, (h.isLattice_twist (.act S (ratio u)) (S.alg_act x.alg _).rat.over).2 ?_⟩⟩
  · grw [S.deg_act x.alg, ratio_scale_zero, x.deg]
  · simpa [S.deg_act x.alg, u.1.exp_pos, inv_mul_le_iff₀] using x.deg
  · obtain ⟨N, A, rfl⟩ := X.exists_rep
    simpa [Symmetry.act] using l

theorem member_twist {δ r : ℝ} (u) (d : 0 < δ) (t) : (Q.twist (.act S (ratio u))).member (.turn (.of δ r) t) = Q.member (.turn (.of (u.1.exp * δ) r) (t + (u.2, 0))) :=
  congrArg Q.member <| by ext : 1 <;> simp [ratio, funext_iff, Leg.ext_iff, Prod.ext_iff, Real.log_mul, d.ne', add_comm]

namespace Rules
variable (h : Rules Q γ)
include h

theorem sharp : Q.Sharp γ (.of · ·) (IsLow Q γ) := h.sharpTurn.sharp

theorem knife {b c ε B : ℝ} (p : 0 < b) (l : b < c) (e : 0 < ε) (k : 2 * c ≤ ε * B) : ∀ᶠ n : ℕ in hyperfilter ℕ, ∀ᶠ r in atTop, ∃ M, IsLow Q γ M c ∧
    (M.map red).HasCut γ ((Q.member (.of (B / n) r) ^ n).map red) (b / (B * (1 / 2) ^ n)) (γ M.rank) ε :=
  (eventually_hasCut h.generic h.keeps p l e k).mono fun _ e => e.mono fun _ ⟨X, M, x, l, c⟩ => ⟨M, ⟨X, x, l⟩, by rwa [l.mean_rank h.generic, rank_sysOver]⟩

theorem twist (u) : Rules (Q.twist (.act S (ratio u))) γ := by
  refine ⟨h.generic.twist _, (h.generic.twist _).irreducible fun s k _ Y l _ => ?_, fun _ _ p m => h.steady p (m · * _), fun η e => ?_, h.keeps.twist h.generic _⟩
  · obtain ⟨A, a⟩ := exists_values (Q.isLattice_plain γ (s.map (Symmetry.act S (ratio u)).member))
    rw [Sample.plain_twist]; exact h.irreducible a (by within)
  filter_upwards [h.sharpTurn η e] with k w R R0
  filter_upwards [w (max (u.1.exp * R) (R / u.1.exp)) (by positivity)] with r w δ ⟨lo, hi⟩ t X x b b0 rank low
  have d := (inv_pos.2 R0).trans_le lo
  rw [member_twist u d, ← mul_div_mul_left b _ u.1.exp_ne_zero, mul_left_comm]
  exact w _ ⟨by grw [← le_max_right, ← lo]; simp [div_eq_mul_inv], le_max_of_le_left (by gcongr)⟩ _ (by positivity) rank ((isLow_twist h.generic u).1 low)

theorem steady_lattice {X} (l : Q.IsLattice γ X M) : M.Steady γ := have := h.generic.isMean; (exists_values l).elim fun _ => h.steady.allSteady

theorem exists_hasRank {X Y} (l : Q.IsLattice γ X M) (i : IsSub Y (M.map red)) : ∃ y, Y.HasRank γ y := by
  have := h.generic.isMean
  obtain ⟨⟨A, a⟩, J, -, rfl⟩ := And.intro (exists_values l) (isSub_iff.1 i)
  obtain ⟨J, rfl⟩ := red_surjective J
  simp only [hasRank_iff_tendsto]
  refine Skew.const_of_near (by fun_prop) fun ε e => ?_
  obtain ⟨θ, (p : 0 < θ), near⟩ := (eventually_mem_nhdsWithin.and ((γ.steady_iff.1 (h.steady_lattice l).steady J).eventually_le_const
    (lt_add_of_pos_right _ e))).exists
  obtain ⟨c, t⟩ := h.irreducible a (Y := lat J) (Z := ball θ) (by within)
  have := bdd_excMod θ (fun _ => J) M.kernel p
  refine ⟨fun z => excMod θ J (M.kernel z), fun z => excMod θ J (M.kernel z) - exc (red J) (red (M.kernel z)),
    ⟨c / θ, by simpa only [excMod, sup_comm] using t.div_const θ⟩, by fun_prop, ?_, fun z => ?_⟩
  · rw [γ.map_sub]; exact sub_le_iff_le_add'.2 near
  · rw [rank_sampledSystem, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (red_le_excMod ..))]

end Rules
end RankTwoForms.Heights.Gauss
