import Gln.GaussianModel.RankTwo.Points.Balance.Frames.Balanced
import Gln.GaussianModel.RankTwo.Points.Grid.Filling.Main
import Gln.GaussianModel.RankTwo.Points.RandomPoints.Sequences
import Gln.GaussianModel.RankTwo.Points.Rows.Main
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.PresurfaceIsGeneric

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Planes ValuedField Component Filter Topology Balance

section
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {w : Weight Q.P} {𝒩 : Nets K w} {G : Grids K w} {X : Samp K Q.P} {a b η : ℝ}

theorem Balance.fills_swap (h : G.Fills X a b η) : G.swap.Fills X b a η := eventually_map.2 <| Eventually.mono h fun C h s t p q => by
  simpa only [Grid.van, mul_comm (s.card : ℝ), ← Cone.van_swap _ _ t s] using h t s q p

def Sample.Turns (Q : Sample S f) : Prop := ∀ ⦃m m' : Member⦄, m.g = m'.g → m.scale = m'.scale → ∃ t, Q.member m = Q.member (m'.turn t)

theorem Balance.hasBlocks (lim : 𝒩.IsLimit G) (turns : Q.Turns) (h : Grid.BlocksFill G Q.member) : HasBlocks Q 𝒩 G := fun R ξ x => by
  obtain ⟨η, ⟨l, e1⟩, (e : 0 < η)⟩ := (((eventually_small (f := ((R + 1) * ·)) (c := ξ) (by simpa)).and (eventually_small (f := fun x => x) one_pos)).and
    self_mem_nhdsWithin).exists
  obtain ⟨s, m, both⟩ := h.both_turn R _ (pow_pos e 2)
  filter_upwards [eventually_bind.1 ((h.small_turn R _ (half_pos x)).and m), self_mem_nhdsWithin] with δ H (d : 0 < δ)
  filter_upwards [H.curry.self_of_nhds, eventually_gt_atTop 0, eventually_ge_atTop (R / ξ)] with r ⟨row, m⟩ r0 big
  suffices k : ∀ t, IsBlock Q 𝒩 G ((skew δ r).turn t) 0 R ξ ∧ IsBlock Q 𝒩.swap G.swap ((skew δ r).mirror.turn t) 1 R ξ by
    simp only [IsBlock, Member.turn_scale] at k ⊢
    exact fun u g => ⟨fun e => (turns g e).elim fun t h => e ▸ h ▸ (k t).1, fun e => (turns g e).elim fun t h => e ▸ h ▸ (k t).2⟩
  intro t
  have q := div_pos d r0
  have e2 : η ^ 2 ≤ 1 := pow_le_one₀ e.le e1
  replace row := row t
  simp only [IsBlock, Member.turn_scale, ← forall_and, Member.mirror_of, Member.of_zero d, Member.of_one d, show (0 : Fin 2).rev = 1 from rfl,
    show (1 : Fin 2).rev = 0 from rfl, Member.of_zero q, Member.of_one q] at row both ⊢
  intro j le
  have p : 0 ≤ j * δ := by positivity
  have z : (0 : ℕ) * δ ≤ R := by simpa using p.trans le
  have cross : j * (δ / r) ≤ ξ := by rw [← mul_div_assoc, div_le_iff₀' r0]; exact le.trans ((div_le_iff₀ x).1 big)
  have A := both _ m _ m t t 0 j z le; have B := both _ m _ m t t j 0 le z
  rw [pow_zero, one_mul] at A; rw [pow_zero, mul_one] at B
  exact ⟨⟨((lim.fills A (by simp) p e2).thick (by simp) p e e1).mono (by grw [le, l]), cross, _, by linarith, _, half_le_self x.le, (row j le).1⟩,
    ((lim.swap.fills (fills_swap B) (by simp) p e2).thick (by simp) p e e1).mono (by grw [le, l]), cross, _, by linarith, _, half_le_self x.le, (row j le).2⟩

theorem Balance.hasDegrees (lim : 𝒩.IsLimit G) (rows : ∀ s M, (Q.plain s).Iso M → G.RowBound M (Member.degree s 0))
    (columns : ∀ s, G.swap.RowBound (Q.plain s) (Member.degree s 1)) : HasDegrees Q 𝒩 :=
  ⟨fun s M i => i.rank_eq ▸ lim.deg (rows s M i), fun s => lim.swap.deg (columns s)⟩

theorem Sample.IsGeneric.poised (h : Q.IsGeneric w) (st : Q.Steady w) (turns : Q.Turns) (fill : Grid.BlocksFill G Q.member)
    (rows : ∀ s M, (Q.plain s).Iso M → G.RowBound M (Member.degree s 0)) (columns : ∀ s, G.swap.RowBound (Q.plain s) (Member.degree s 1)) : Q.Poised w :=
  let ⟨_, lim⟩ := Nets.exists_isLimit G; Balance.poised h st lim (hasDegrees lim rows columns) (hasBlocks lim turns fill)

end

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (F : Far W) [Tensor Ω] [Complete Ω] {S : GenericSurface Ω}
  {Y : Coordinate W} (R : S.Realises Y) (f : SitedFieldEmbedding S.const.lin F.K)

theorem Far.sample_turns : (F.sample R f).Turns := fun _ _ g s => (Member.exists_turn g s).imp fun _ n => by
  simp only [Sample.member, Far.value, Far.member, Rules.member, Y.val_eq (n _)]

theorem Far.sample_steady : (F.sample R f).Steady F.w := fun _ _ p m =>
  have σ : F.w.IsSigma Measurable := ⟨fun _ => measurable_const, .add, fun c h => h.const_mul c, fun m b t =>
    ⟨measurable_of_tendsto_metrizable m (tendsto_pi_nhds.2 t), F.isLimit_w.tendsto_apply m b t⟩⟩
  σ.allSteady fun C g _ t => ((ValuedLimit.Definable.block (F.definable_value Y.toRules) p m).prod (.const C)).measurable_test g t

variable {F R f} [IsRich L] {G : Grids F.K F.w} {Γ : G.Gauss F.gauss}

theorem Far.Embeds.rows_plain (e : F.Embeds R f) (h : (F.sample R f).IsGeneric F.w) (c : F.Carries Γ) (s M) (i : ((F.sample R f).plain s).Iso M) :
    G.RowBound M (Member.degree s 0) :=
  (e.rows h c ⟨S.over_prod s, S.Formula.inf (S.formula_const (S.over_prod s).source) (S.spanning.alg s).formula, fun _ => S.tilt_prod s 0⟩
    (((F.sample R f).isLattice_plain _ s).iso i)).2.1

theorem Far.Embeds.poised (e : F.Embeds R f) (h : (F.sample R f).IsGeneric F.w) (c : F.Carries Γ) (fill : Grid.BlocksFill G (Blocks.plainMember F Y.toRules))
    (columns : ∀ s, G.swap.RowBound ((F.sample R f).plain s) (Member.degree s 1)) : (F.sample R f).Poised F.w :=
  h.poised (F.sample_steady R f) (F.sample_turns R f) fill (e.rows_plain h c) columns

end RankTwoForms.Points
