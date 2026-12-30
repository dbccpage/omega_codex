import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Limits.MarkedPointConvergence
import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Limits.SequenceTerms
import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.TubeLattices
import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.Types.Leaves
import Gln.GaussianModel.RankTwo.Points.Values.SystemLattices

noncomputable section
namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Descent ValuedField Filter MeasureTheory Congruence Column
open Lattices hiding move Lat

variable {τ τ' : Scale} {L E Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor E] {𝒜 : Leaf.Line τ' E} {𝓛 : Leaf 𝒜} {F : Far W}
  {Y : Coordinate W} {Φ : Frame W (.N τ)} (𝒯 : Leaves F Y.toRules Φ 𝓛) [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {R : S.Realises Y}
  {f : SitedFieldEmbedding S.const.lin F.K} {s : Multiset Member} {b : ℝ}

def product (s : Multiset Member) (i : F.I) : Samp (𝒯.K i) (G × Pt) := (s.map fun m => sampledSystem₂ ⊤ ((𝒯.T i).V.tube (𝒯.member i m))).prod

theorem exists_sized (s i) : ∃ C, (𝒯.T i).Sized C ((1 / 2) ^ s.card) (fun _ => Member.degree s 1) ∧ sampledSystem₂ ⊤ ((𝒯.T i).V.tube C) = product 𝒯 s i := by
  induction s using Multiset.induction with
  | empty => exact ⟨.one 𝓛, ⟨by simp, by simp, .one⟩, by simp [product, Samp.one_def]⟩
  | cons m s h =>
    obtain ⟨C, h, e⟩ := h
    refine ⟨(𝒯.member i m).times C, ?_, by rw [Place.sampledSystem_tube_times, e]; simp [product]⟩
    simpa only [Member.degree, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, pow_succ'] using
      (𝒯.sized i m).mul (Y := C.fresh _) ⟨h.pos, h.rank, h.sharp.fresh _⟩ (C.disjoint_fresh (𝒯.member i m).countable)

theorem based_product (i) (l : Member.degree s 1 ≤ b) : Based (𝒯.T i) b (product 𝒯 s i) :=
  have ⟨_, h, e⟩ := exists_sized 𝒯 s i
  Based.mono ⟨_, _, inferInstance, h.rebased, e⟩ l

theorem based_of_rebases {i X} (h : Rebases (product 𝒯 s i) X) (l : Member.degree s 1 ≤ b) : Based (𝒯.T i) b X := by
  obtain ⟨⟨A, _, Λ, β, w, a, rfl⟩, C, c, e⟩ := And.intro h (exists_sized 𝒯 s i)
  obtain ⟨g, -, k⟩ := sample_eq_iff.1 (e.trans a.symm)
  simp only [top_inf_eq] at k
  exact Based.mono ⟨_, _, inferInstance, ⟨C, g, Λ, β, c, w, by simp only [k]⟩, rfl⟩ l

theorem eventually_degree_le (d : 0 ≤ b) (ω) : ∀ᶠ p in late, Member.degree (turned ω p 0 b) 1 ≤ b :=
  eventually_curry_iff.2 <| eventually_mem_nhdsWithin.mono fun δ (p : 0 < δ) => (eventually_gt_atTop 0).mono fun r q => by
    simpa [turned, Member.degree, p, q] using (le_div_iff₀ p).1 (Nat.floor_le (div_nonneg d p.le))

structure Supplies : Prop where
  plain (ω) ⦃U⦄ : MeasurableSet U → volume.real U ∈ Set.Ioo 0 1 → ∀ D > 0, ∀ ζ > 0, ∀ᶠ p in late,
    AreBlocks F.𝒰 (fun i => level (𝒯.T i) (𝒯.T i).ρ) (fun i => Based (𝒯.T i)) (fun i => quadric (𝒯.T i)) (product 𝒯 (turned ω p 0 D)) U D D 1 ζ ζ
  spanned (ω) : ∀ D > 0, ∀ ζ > 0, ∀ᶠ p in late, AreSpanned F.𝒰 (fun i => level (𝒯.T i) (𝒯.T i).ρ) (fun i => Based (𝒯.T i)) (product 𝒯 (turned ω p 0 D)) ζ
  cell ⦃U⦄ : MeasurableSet U → volume.real U ∈ Set.Ioo 0 1 → ∀ η > 0, ∃ Λ > 0, ∀ D > 0, ∀ ζ > 0, ∃ B s,
    Member.degree s 1 ≤ D * volume.real U + ζ ∧ (∀ i, Rebases (product 𝒯 s i) (B i)) ∧
    AreBlocks F.𝒰 (fun i => level (𝒯.T i) (𝒯.T i).ρ) (fun i => Based (𝒯.T i)) (fun i => quadric (𝒯.T i)) B U D 0 Λ η ζ ∧
    AreSpanned F.𝒰 (fun i => level (𝒯.T i) (𝒯.T i).ρ) (fun i => Based (𝒯.T i)) B ζ

theorem HasColumnBlocks.supplies (h : HasColumnBlocks (F.sample R f) F.w F.plane) : Supplies 𝒯 := by
  obtain ⟨ℬ, members⟩ := exists_bridge 𝒯.passes (fun i => (𝒯.T i).S.point (𝒯.T i).ρ) 𝒯.world 𝒯.test 𝒯.prime
  have plain (s) : ℬ.Converges ((F.sample R f).plain s) (product 𝒯 s) := by
    induction s using Multiset.induction with
    | empty => exact .one
    | cons m s h =>
      unfold product; simp only [Multiset.map_cons, Multiset.prod_cons, Sample.plain_cons]
      exact .mul ⟨⟨_, one_half_pos, fun _ => Sample.rank_member (Q := F.sample R f) ..⟩, _, _, _,
        members m _ (fun i z => 𝒯.sites_member i m ▸ (𝒯.T i).V.on_tube _ z) fun _ => 𝒯.honest m, rfl, fun _ => rfl⟩ h
  have reach : ℬ.Reaches (InProduct (F.sample R f)) fun i => Based (𝒯.T i) := fun _ _ ⟨s, l, iso⟩ =>
    ((plain s).exists_iso iso).imp fun _ => .imp_right fun k i _ l' => based_of_rebases 𝒯 (k i) (l.trans l')
  refine ⟨fun ω U u v D d ζ z => ((h.plain ω u v D d _ (half_pos z)).and (eventually_degree_le d.le ω)).mono fun p k => ?_,
    fun ω D d ζ z => (h.spanned ω D d _ (half_pos z)).mono fun p k => (plain _).areSpanned reach k (half_lt_self z), fun U u v η e => ?_⟩
  · exact (plain _).areBlocks reach k.1 (fun i => based_product 𝒯 i (by linarith [k.2])) u v (half_lt_self z) (half_lt_self z)
  obtain ⟨Λ, pos, k⟩ := h.cell u v _ (half_pos e)
  refine ⟨Λ, pos, fun D d ζ z => ?_⟩
  obtain ⟨B₀, k, k'⟩ := k D d _ (half_pos z)
  obtain ⟨s, l, iso⟩ := k.degree
  obtain ⟨B, c, r⟩ := (plain s).exists_iso iso
  exact ⟨B, s, by linarith, r, c.areBlocks reach k (fun i => based_of_rebases 𝒯 (r i) (by linarith)) u v (half_lt_self z) (half_lt_self e),
    c.areSpanned reach k' (half_lt_self z)⟩

end RankTwoForms.Leaf.Near
