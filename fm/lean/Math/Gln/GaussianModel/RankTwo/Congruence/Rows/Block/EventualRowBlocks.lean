import Gln.GaussianModel.RankTwo.Congruence.Rows.Block.Main
import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.Types.Leaves
import Gln.GaussianModel.RankTwo.Descent.Module
import Gln.GaussianModel.RankTwo.Leaf.Columns.KernelSystems

noncomputable section
namespace RankTwoForms.Congruence
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Lattices Filter Topology Points Points.Blocks Finset Leaf Leaf.Column

variable {τ τ' : Scale} {L E K : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor E] [Tensor K] [ValuedField K] {𝒜 : Leaf.Line τ' E} {𝓛 : Leaf 𝒜}

theorem exists_marked_powKer {T : Setting K 𝓛} {X : Marked 𝓛} {r b : ℝ} {k} {σ : Fin k → _} (h : T.Sized X r fun _ => b) (c : Copies 𝒜.sites X.sites σ) (s) :
    ∃ Z : Marked 𝓛, (∀ a ∉ s, Disjoint (σ a '' X.sites) Z.sites) ∧ T.V.tube Z = (fun z => powKer σ (T.V.tube X z) s) ∧ T.Sized Z (r ^ #s) fun _ => #s * b := by
  induction s using cons_induction with
  | empty => exact ⟨.one 𝓛, by simp, by simp [powKer], by simp, by simp, Marked.Sharp.one.mono (by simp)⟩
  | cons a s n l =>
    obtain ⟨Z, d, e, z⟩ := l
    have x : T.Sized (X.copy (σ a) (c.fix a)) r fun _ => b := ⟨h.pos, h.rank, h.sharp.copy _ _⟩
    refine ⟨(X.copy (σ a) (c.fix a)).mul Z (d a n), fun i m => ?_, (Place.tube_mul _ _ _ _).trans (by simp [e, powKer]), ?_⟩
    · rw [mem_cons, not_or] at m; exact (c.pairwise m.1).union_right (d i m.2)
    · convert x.mul z (d a n) using 2 <;> rw [card_cons] <;> push_cast <;> ring

theorem Leaves.excMod_powKer_member_tube_lt {F : Far W} {Y : Rules W} {Φ} (𝒯 : Leaves F Y Φ 𝓛) {k} {σ : Fin k → _} (av : Avoids σ Y.sites Φ.sites) (m) {ε} (z : 0 < ε) :
    ∀ᶠ i in F.𝒰, (Rows.mean (𝒯.T i).𝒰 fun g => ultrafilterLimitMean ((𝒯.T i).S.point (𝒯.T i).ρ) fun q =>
      excMod 1 (powKer σ (𝒯.world i (Y.member ⟨g, (F.p i).leg, 1, 0⟩ m))) (powKer σ ((𝒯.T i).V.tube (𝒯.member i m) (g, q)))) < ε := by
  filter_upwards [((𝒯.honest m one_pos).const_mul (k : ℝ)).eventually_lt_const (u := ε) (by simpa)] with i near
  refine lt_of_le_of_lt ?_ near
  have le g q := Rows.Block.excMod_powKer av ((𝒯.world i).on (X := Y.member ⟨g, (F.p i).leg, 1, 0⟩ m) (Y.on _))
    (𝒯.sites_member i m ▸ (𝒯.T i).V.on_tube (𝒯.member i m) (g, q)) one_pos univ
  simp only [← Weight.const_mul, distMod, excMod_eq_excess _ _ one_pos, card_fin] at le ⊢
  refine Weight.mono _ fun g => Weight.mono _ fun q => (le g q).trans ?_
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (exc_nonneg _ _)) k.cast_nonneg

def Rows.Block.polysOf (V : Place 𝓛.toFunctions K) : Rows.Block.Polys τ' K V.p :=
  ⟨V.polys.toActs, V.polys.sites, V.polys.countable, V.polys.on, V.abs, V.ultra, V.abs_emb, V.integral⟩

theorem typical_isRow {Y : Coordinate W} (u : Line.UnitDegree Y.toRules) (Φ : Frame W (.N τ)) (off : Disjoint Φ.sites Y.sites) :
    ∀ᶠ F in typicalFar W, ∀ {τ' : Scale} {E : Lin} [Tensor E] {𝒜 : Leaf.Line τ' E} {𝓛 : Leaf 𝒜} (𝒯 : Leaves F Y.toRules Φ 𝓛) (n₂ : ℝ),
      ∀ t : LegTurn, ∀ n₁ > 0, ∀ D > 0, ∀ θ ∈ Set.Ioc 0 1, ∀ η > 0, ∀ᶠ p in Descent.late, ∃ V, (𝒯.primes n₁ n₂).IsRow V θ η ∧ V.degree = D / n₁ ∧
        V.rank = 1 / 2 ^ ⌊D / p.1⌋₊ ∧ ∀ i, sampledSystem₂ ⊤ (V.kernel i) = sampledSystem₂ ⊤ ((𝒯.T i).V.tube (𝒯.member i ((skew p.1 p.2).turn t))) ^ ⌊D / p.1⌋₊ := by
  choose σ cp _ using fun k => exists_copies (α := Fin k) Φ.finite.countable Y.countable Set.countable_empty off
  have av k : Avoids (σ k) Y.sites Φ.sites := ⟨(cp k).pairwise, (cp k).shared⟩
  filter_upwards [Rows.Block.typical_rowBlock u Φ av] with F rule τ' E _ 𝒜 𝓛 𝒯 n₂ t n₁ hn D hD θ hθ η hη
  refine eventually_curry_iff.2 ?_
  filter_upwards [rule _ 𝒯.passes D hD θ hθ, self_mem_nhdsWithin,
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (Rows.Block.tendsto_count hD)).eventually_ge_atTop (D / n₁)] with δ rule (hδ : 0 < δ) large
  dsimp only [Function.comp] at large ⊢; generalize ⌊D / δ⌋₊ = k at *
  filter_upwards [rule k rfl, eventually_gt_atTop 0, ((tendsto_const_nhds (x := δ)).div_atTop tendsto_id |>.const_mul (k : ℝ)).eventually_le_const
    (u := η) (by simpa)] with r rule hr small
  let A i := (𝒯.T i).V.tube (𝒯.member i ((skew δ r).turn t))
  have on i z : On Y.sites (A i z) := 𝒯.sites_member i _ ▸ Place.on_tube ..
  choose Z _ eq sized using fun i => exists_marked_powKer (σ := σ k) (𝒯.sized i ((skew δ r).turn t)) (by rw [𝒯.sites, 𝒯.sites_member]; exact cp k) univ
  simp only [card_fin, one_div_pow] at sized
  refine ⟨⟨fun i => (𝒯.T i).V.tube (Z i), 1 / 2 ^ k, D / n₁, by positivity, by positivity, by grw [large]; simp⟩,
    ⟨.of_forall fun i => ⟨Z i, rfl, (sized i).pos, (sized i).rank, (sized i).sharp.mono (.of_forall fun _ => by simpa [div_pos hδ hr] using small)⟩, ?_⟩,
    rfl, rfl, fun i => by simpa [eq] using ((av k).sampledSystem_top_pow (on i) univ).symm⟩
  filter_upwards [rule (.real δ * .exp (0, t), .real (δ / r)) (by simp [hδ]) (Leg.coe_real (div_pos hδ hr))] with n rule
  filter_upwards [rule, Ioo_mem_nhdsGT one_pos] with ϱ rule hϱ
  filter_upwards [rule, 𝒯.prime, 𝒯.test, 𝒯.excMod_powKer_member_tube_lt (av k) ((skew δ r).turn t) (ε := θ ^ 3 * (1 / 2 ^ k) / 8) (by have := hθ.1; positivity)]
    with i rule prime test near
  have e g : Y.member ⟨g, (F.p i).leg, 1, 0⟩ ((skew δ r).turn t) = Y.val ⟨g, .real δ * .exp (0, t) * (F.p i).leg, .real (δ / r), 0⟩ := by
    simp [Rules.member, Member.problem]
  have same : (𝒯.T i).V.polys.sites = Φ.sites := by simp only [← 𝒯.sites, (𝒯.T i).V.models.sites]
  simp only [e] at near
  rw [show n₁ * (D / n₁) = D from mul_div_cancel₀ _ hn.ne']
  exact rule (𝒜 := Rows.Block.polysOf (𝒯.T i).V) (𝓕 := (𝒯.T i).V.factors) (φ := 𝒯.world i) ⟨prime, test, same, 𝒯.polys i, 𝒯.kernel i⟩ ⟨rfl, ϱ, hϱ, rfl⟩
    (Tube.tubeContinuous (𝒯.T i).V (Z i) ((𝒯.T i).generic _)) (fun z => by simpa only [eq, Rows.Block.polysOf, same] using (av k).on (on i z))
    (by simpa only [eq] using near)

end RankTwoForms.Congruence
