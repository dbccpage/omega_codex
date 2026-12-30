import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.NearScales.RuzsaBalancedLattices
import Gln.GaussianModel.RankTwo.Descent.Modules.ValuedFields

noncomputable section
namespace RankTwoForms.Heights.Complete
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Descent Filter Topology Set

variable {Ω k K : Lin} [Tensor Ω] [GaussianFoundations.Complete Ω] [Tensor k] [GaussianFoundations.Complete k] [IsRich k] [Tensor K] [ValuedField K] {S : GenericSurface Ω}
  {f : SitedFieldEmbedding S.const.lin k} {I P : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {γ : Weight P} [γ.IsMean] {A B : Samp K P} {θ ε η u z ρ b : ℝ}

variable (γ) in
structure IsTriple (A B : Samp K P) (θ η u z ρ : ℝ) : Prop where
  box : (A * B).hullAt γ θ (u * z / ρ / η) ≤ (1 + η) * (u * z / ρ * γ (A * B).rank)
  later : ∃ C : Samp K P, ∃ κ > 0, ∃ c > 0, (∀ x, C.rank x = c) ∧ (C * B).BalancedAt γ θ η (z * κ) ∧
    (A * C).hullAt γ θ (u⁻¹ * κ / η) ≤ (1 + η) * (u⁻¹ * κ * γ (A * C).rank)

theorem IsTriple.mono (h : IsTriple γ A B θ η u z ρ) (l : η ≤ ε) (p : 0 < θ) (e : 0 < η) (pu : 0 < u) (pz : 0 < z) (r : 0 < ρ) : IsTriple γ A B θ ε u z ρ := by
  have this {X : Samp K P} {μ} (_ : 0 < μ) (h : X.hullAt γ θ (μ / η) ≤ (1 + η) * (μ * γ X.rank)) : X.hullAt γ θ (μ / ε) ≤ (1 + ε) * (μ * γ X.rank) := by
    have := e.trans_le l; have := γ.nonneg X.rank_nonneg
    exact (X.hullAt_mono γ le_rfl (by gcongr)).trans (h.trans (by gcongr))
  obtain ⟨C, κ, κ0, c, c0, rank, flat, up⟩ := h.later
  exact ⟨this (by positivity) h.box, C, κ, κ0, c, c0, rank, flat.mono le_rfl l, this (by positivity) up⟩

variable (K γ) in
theorem eventually_triple (e : 0 < ε) : ∃ η > 0, ∀ {A B : Samp K P} {θ u z ρ b : ℝ}, 0 < θ → 1 / 2 ≤ u → 0 < z → 0 < ρ → 0 < b → (∀ x, A.rank x = ρ) →
    (∀ x, B.rank x = b) → A.BalancedAt γ θ η ρ⁻¹ → IsTriple γ A B θ η u z ρ → u * ((1 - ε) * z) * b ≤ (A * B).hullAt γ θ (u * z / ρ) ∧
      ∃ C : Samp K P, ∃ κ > 0, ∃ c > 0, (∀ x, C.rank x = c) ∧ (A * C).hullAt γ θ (2 * u⁻¹ * κ) ≤ (A * C).hullAt γ θ (u⁻¹ * κ) + κ * c * (ε * ρ) ∧
        (1 - ε) * (z * κ * (c * b)) ≤ (C * B).hullAt γ θ (z * κ) := by
  have e4 : 0 < ε / 4 := by positivity
  obtain ⟨η, η0, ruzsa⟩ := Near.ruzsa_at K γ e4
  obtain ⟨δ, δ0, l⟩ := exists_between (lt_min η0 (lt_min e4 one_half_pos))
  simp only [lt_min_iff] at l
  refine ⟨δ, δ0, fun {A B θ u z ρ b} p half pz r pb rA rB flat h => ?_⟩
  have pu := one_half_pos.trans_le half
  have mean {X Y : Samp K P} {x y} (a : ∀ z, X.rank z = x) (b : ∀ z, Y.rank z = y) : γ (X * Y).rank = x * y :=
    (γ.congr (g := fun _ => x * y) (by simp [a, b])).trans (by simp)
  obtain ⟨C, κ, κ0, c, c0, rC, both, up⟩ := h.later
  have box := (h.mono l.1.le p δ0 pu pz r).box
  have up' : (A * C).hullAt γ θ (u⁻¹ * κ / η) ≤ (1 + η) * (u⁻¹ * κ * γ (A * C).rank) :=
    have := l.1.le; ((A * C).hullAt_mono γ le_rfl (by gcongr)).trans (up.trans (by rw [mean rA rC]; gcongr))
  have a := (ruzsa p (inv_pos.2 r) (by positivity) (by positivity) r c0 pb rA rC rB (flat.mono le_rfl l.1.le)
    (by convert both.mono le_rfl l.1.le using 1; field_simp) up' box).mono le_rfl (by linarith : ε / 4 ≤ ε)
  have a' := ruzsa p (inv_pos.2 r) (by positivity) (by positivity) r pb c0 rA rB rC (flat.mono le_rfl l.1.le)
    (by rw [mul_comm B]; convert both.mono le_rfl l.1.le using 1; field_simp) box up'
  replace both := both.mono le_rfl (by linarith : δ ≤ ε)
  rw [Samp.BalancedAt] at a a' both; rw [mean rA rB] at a; rw [mean rA rC] at a' up; rw [mean rC rB] at both
  refine ⟨le_trans (le_of_eq (by field_simp)) a, C, κ, κ0, c, c0, rC, ?_, both⟩
  have inv : u⁻¹ ≤ 2 := by rwa [inv_le_comm₀ pu two_pos, ← one_div]
  have := (A * C).hullAt_mono γ (le_refl θ) ((le_div_iff₀ δ0).2 (by nlinarith [mul_pos (inv_pos.2 pu) κ0]) : 2 * u⁻¹ * κ ≤ u⁻¹ * κ / δ)
  linarith [mul_le_mul_of_nonneg_left (mul_le_mul inv (by linarith : δ + ε / 4 ≤ ε / 2) (by positivity) two_pos.le) (by positivity : 0 ≤ κ * c * ρ)]

variable (S) in
theorem rank_prod_pos (s) : 0 < (S.prod s).rank := by rw [S.rank_prod]; positivity

omit [ValuedField K] in
theorem rank_plain {v : P → Member → K.Sub Unit} (o : ∀ z m, On S.sites (v z m)) (r : ∀ z m, rk (v z m) = 1 / 2) (s x) : (plain v s).rank x = (S.prod s).rank := by
  obtain ⟨R, A, a, c, -⟩ := exists_isCopy S (fun _ : Unit => v) s countable_empty
  have := HasLim.of_on c.countable (c.on_value (fun _ => o) ())
  rw [← c.sample_top_eq_plain (fun _ => o) (), c.rank]; simp [excess_of_ge₂, c.rk_value (fun _ => o) fun _ => r]

variable (𝒱 : Valued S f 𝒰 (fun _ => K) fun _ => γ) (Y : Presented k S) (M : I → Space K P)

structure IsLimit : Prop where
  top : Y.source = ⊤
  valid (i) : (M i).Valid
  source (i) : (M i).source = ⊤
  sites (i) : (M i).sites ⊆ Y.sites

namespace IsLimit
variable {Y M} (h : IsLimit Y M)

def target : Target (fun _ : I => K) (fun _ => P) Y.sites where
  N i := (M i).source
  ker i := (M i).kernel
  r i := (M i).rank
  pos i := (h.valid i).rank_pos
  le i _ := h.source i ▸ le_top
  rank i z := by rw [← (h.valid i).rank_eq z, h.source, excess_of_ge₂ le_top]
  flat _ := flat_of_tensor _
  flat_ker _ _ := flat_of_tensor _
  countable := Y.countable
  on i := On.mono (h.valid i).source_on (h.sites i)
  on_ker i z := On.mono ((h.valid i).kernel_on z) (h.sites i)

theorem source_eq : Y.source = 𝒱.lim h.target.N := by simp [target, h.source, h.top, Valued.lim]

theorem takes {J : k.Sub Unit} {x A a} {d e : ℝ} (r : 𝒱.stages.const.Rep J x) (v : 𝒱.Values A a) (o : On Y.sitesᶜ A) (o' : ∀ i z, On Y.sitesᶜ (a i z))
    (near : ∀ η > 0, ∀ᶠ j in 𝒱.l, ∃ Z, dist (x j) Z ≤ η ∧ exc ⊤ Z ≤ d + η ∧
      (γ fun z => exc Z (redMod j.1 ((M j.2).kernel z) ⊔ redMod j.1 (a j.2 z))) / (M j.2).rank ≤ e + η) :
    𝒱.stages.Takes h.target.reduce J A e ∧ exc ⊤ J ≤ d := by
  obtain ⟨Z, z⟩ := exists_diagonal_pos near fun _ l h => ⟨h.1.trans l, by linarith [h.2.1], by linarith [h.2.2]⟩
  have rep := 𝒱.stages.const.congr r ((nhds_basis_Icc_pos _).tendsto_right_iff.2 fun η p => (z η p).mono fun j h =>
    ⟨by linarith [dist_nonneg (x := x j) (y := Z j)], h.1.trans (zero_add η).ge⟩)
  exact ⟨.intro o rep (fun j => by simp [target, h.source]) v (fun _ => Galois.Point.on _ (o' ..)) fun η p => (z η p).mono fun j h => by
    simpa only [Target.share, pow_unit] using! h.2.2,
    le_of_forall_pos_le_add fun η p => le_of_tendsto (𝒱.stages.const.exc 𝒱.stages.const.top rep) ((z η p).mono fun _ h => h.2.1)⟩

theorem flat (p : 𝒱.stages.Presents h.target.reduce Y) (half : 1 / 2 ≤ Y.unit)
    (balanced : ∀ η > 0, ∀ᶠ j in 𝒱.l, (M j.2).toSample₂.BalancedAt γ j.1 η (M j.2).rank⁻¹)
    (boxes : ∀ η > 0, ∃ᶠ z in atTop, ∃ s A J, IsBox S z η (S.prod s) ∧ sys ⊤ A = S.prod s ∧ p.meaning.Takes J A ((S.prod s).rank * η) ∧
      exc Y.source J ≤ Y.unit * ((1 + η) * z ^ 2) * (S.prod s).rank ∧
      ∀ᶠ j in 𝒱.l, IsTriple γ (M j.2).toSample₂ (plain (𝒱.value j.2) s) j.1 η Y.unit (z ^ 2) (M j.2).rank) :
    p.meaning.Generates ∧ p.meaning.HasHull Y.unit⁻¹ Y.unit⁻¹ := by
  have pu := Y.pos
  have main (ε : ℝ) (e : 0 < ε) : ∃ᶠ z in atTop, ∃ s A J, IsBox S z ε (S.prod s) ∧ sys ⊤ A = S.prod s ∧ p.meaning.Takes J A ((S.prod s).rank * ε) ∧
      exc Y.source J ≤ Y.unit * ((1 + ε) * z ^ 2) * (S.prod s).rank ∧
      𝒱.Above h.target s (Y.unit * z ^ 2) (Y.unit * ((1 - ε) * z ^ 2) * (S.prod s).rank) ∧ 𝒱.HasLaterFrame h.target s (z ^ 2) Y.unit⁻¹ ε ε := by
    obtain ⟨η, η0, triple⟩ := eventually_triple K γ e
    refine ((boxes _ (lt_min e η0)).and_eventually (eventually_gt_atTop 0)).mono fun z ⟨⟨s, A, J, box, eq, takes, up, all⟩, z0⟩ => ?_
    have l := min_le_left ε η; have b := rank_prod_pos S s
    have := (all.and ((balanced η η0).and 𝒱.pos)).mono fun j ⟨t, flat, p⟩ => triple p half (pow_pos z0 2) (h.valid _).rank_pos b
      (congrFun (h.valid _).rank_toSample) (rank_plain (𝒱.on_value _) (𝒱.rk_value _) s) flat (t.mono (min_le_right ..) p (lt_min e η0) pu (pow_pos z0 2) (h.valid _).rank_pos)
    exact ⟨s, A, J, box.imp fun _ h => ⟨h.1.mono l l, h.2⟩, eq, p.meaning.mono_err takes (by gcongr), up.trans (by gcongr),
      fun _ p => this.mono fun _ h => h.1.trans (le_add_of_nonneg_right p.le), this.mono fun _ h => h.2⟩
  refine ⟨Valued.generates p (h.source_eq 𝒱) fun ε e => (main ε e).mono fun z ⟨s, _, _, box, _, _, _, above, _⟩ => ⟨s, box, above⟩, ?_⟩
  simpa using Valued.hasHull (γ := 0) (e := 0) (ν := Y.unit⁻¹) p (h.source_eq 𝒱) (inv_pos.2 pu) (fun η e => (balanced η e).mono fun j b => by
    change _ ≤ ((M j.2).toSample₂ * 1).hullAt γ j.1 (_ / (M j.2).rank) + η
    simpa [Samp.BalancedAt, (h.valid _).rank_toSample, (h.valid _).rank_pos.ne', pu.ne'] using b) (by simpa only [sub_zero, zero_add] using main)

end IsLimit
end RankTwoForms.Heights.Complete
