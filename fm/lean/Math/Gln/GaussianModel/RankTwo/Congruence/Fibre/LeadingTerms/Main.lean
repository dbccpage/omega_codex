import Gln.GaussianModel.RankTwo.Congruence.Fibre.LeadingTerms.AlongSequence

namespace RankTwoForms.Congruence.Fibre.Choice
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points ValuedField Heights.Complete Filter Topology MeasureTheory RankTwoForms.Congruence.Fibre.Keeps
open RankTwoForms.Integers (Piece DegreeLe Model)
variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W}
  {Φ : Far W} {𝓢 : Component.Surface Φ.K Φ.Pt} {f : SitedFieldEmbedding S.const.lin Φ.K} {𝓒 : Class (Data.lin Φ.K)} {φ : Lattices.Lat → ℝ} {𝓕 : Frames 𝓢}

theorem InPiece.supplies {X a b} (p : InPiece Y 𝓢 f 𝓒 X a b) (c : Concrete 𝓢) (h : p.N.HasFrames Y f 𝓒) : Supplies 𝓢 X {U | 𝓒 (p.presents.φ.act U)} := by
  obtain ⟨N, M₀, _, _, _, mem, p⟩ := p
  dsimp only at h ⊢
  rw [← p.act] at mem
  have inf {U V} (u : 𝓒 (p.φ.act U)) (v : 𝓒 (p.φ.act V)) : 𝓒 (p.φ.act (U ⊓ V)) := act_inf p.bijective.1 U V ▸ 𝓒.inf u v
  refine ⟨⟨fun U u V v => by simpa [act_sup] using 𝓒.sup u v, fun _ u _ v => inf u v⟩, mem.1, fun t u => by simpa using h.twist t u,
    fun {w o U b Λ ε} e m r i v l pos => ?_, fun {U ρ δ k γ η} u flat r d k0 g e => ?_⟩
  · obtain ⟨M, mem, i', v', near, share⟩ := p.surjective.exists.1 (h.complete (w := w) mem (by rwa [c.w, c.g]) m r (p.le_iff.2 i) (v.act _) l pos)
    rw [p.le_iff] at i'; rw [p.within_iff] at v'
    have bdd : Bdd fun z => o (𝓢.plane z) := .of_mem fun _ => r _
    rw [p.len_eq U M, p.len_eq X.lat U] at near
    rw [c.plane, Function.comp_def, p.lenShare_eq (e.imp_right (·.1)) X.lat M _ (b := bdd), p.lenShare_eq (e.imp_right (·.1)) X.lat U _ (b := bdd)] at share
    exact ⟨M, mem, i', v', le_of_add_le_of_nonneg_right near (len_nonneg ..), share⟩
  obtain ⟨M, m, flat⟩ := p.surjective.comp_left.exists.1 (h.flat (X := fun j => p.φ.act (U j)) mem (fun j => ⟨(u j).1, p.le_iff.2 (u j).2.1, (u j).2.2.act _⟩)
    (by rwa [c.g, p.flat_iff (.inr rfl)]) r d k0 g e)
  simp only [Function.comp_def, p.le_iff, p.within_iff, c.g, p.flat_iff (.inr rfl)] at m flat
  refine ⟨M, fun j => ?_, flat⟩
  obtain ⟨m, i, v, near⟩ := m j
  obtain ⟨-, i', v'⟩ := u j
  rw [← act_twist, p.len_eq (M j) (U j), p.len_eq (twist k (U j)) (M j) ((Within.of_le ((twist_le _ k0.le).trans i')).trans v)] at near
  exact ⟨m, i, v, near⟩

variable (Y f 𝓒 𝓕) in
def HasBounded : Prop := ∀ a > 0, ∀ b > 0, ∃ (I : Type) (𝒰 : Ultrafilter I) (_ : Unbounded (𝒰 : Filter I)) (X : I → Heights.Complete.Frame Φ.K Φ.Pt),
  (∀ i, (X i).Valid) ∧ Tendsto X 𝒰 (𝓕.frames a b) ∧ 𝓢.IsFrame 𝒰 (fun i => (X i).toSample₂) (fun i => (X i).κ) a b ∧ Tendsto (fun i => (X i).κ) 𝒰 atTop ∧
    ∀ ε > 0, ∀ᶠ i in 𝒰, Nonempty (InPiece Y 𝓢 f 𝓒 (X i) (a + ε) (b + ε))

variable (con : Concrete 𝓢) (bounded : HasBounded Y f 𝓒 𝓕) (frames : ∀ N : Piece S, N.HasFrames Y f 𝓒)
  (steady : ∀ {a b}, 0 < a → 0 < b → ∀ᶠ X in 𝓕.late a b, X.1.Steady 𝓢.g)
include con bounded frames steady

theorem exists_stage (𝒦 : Kinds φ) {k 𝒴 ℓ} (ε) (v : (𝒦.kind k).Valid) (y : 𝒴 ∈ 𝓕.complete (𝒦.kind k)) (l : ℓ ∈ Set.Ioc 0 1) :
    ∃ s : Stage Y 𝓢 f 𝓒 𝒦 k ℓ, (s.X, s.U) ∈ 𝒴 ∧
      (Chooses 𝓕 (𝒦.r k) (𝒦.C k) (𝒦.n k) ε (𝒦.level k) → Chosen 𝓢 s.X (𝒦.r k) (𝒦.C k) (𝒦.n k) ε ℓ ![𝒦.level k, 0] s.U s.M s.N) := by
  obtain ⟨I, 𝒰, _, X, x, late, frame, large, piece⟩ := bounded _ v.a _ v.b
  obtain ⟨i, large, ⟨p⟩, steady, ⟨U, -, y', -, holds⟩, h⟩ := ((large.eventually_ge_atTop k).and <| (piece ℓ l.1).and <|
    ((tendsto_pair.comp late).eventually (steady v.a v.b)).and <| (late.eventually (𝓕.eventually_exists v (Eventually.and y (𝓕.eventually_holds _ one_pos)))).and <|
      eventually_imp_distrib_left.2 fun h : Chooses 𝓕 (𝒦.r k) (𝒦.C k) (𝒦.n k) ε (𝒦.level k) => h 𝒰 X x late frame 𝒴 y ℓ l).exists
  have s := p.supplies con (frames _)
  by_cases c : Chooses 𝓕 (𝒦.r k) (𝒦.C k) (𝒦.n k) ε (𝒦.level k)
  · have := (x i).hasLim
    obtain ⟨U, M, N, y, m, n, h⟩ := h c _ s steady
    refine ⟨⟨X i, U, N, M, x i, p, large, h.source, h.le_top, ?_⟩, y, fun _ => h⟩
    rintro (_ | j); exacts [⟨n, h.le, (h.between 0).within.trans (.of_le (h.le_top 0))⟩, ⟨m j, (h.between j).le, (h.between j).within⟩]
  · exact ⟨⟨X i, U, (X i).lat, fun _ => (X i).lat, x i, p, large, holds.le, fun _ => le_rfl, by rintro (_ | _) <;> exact ⟨s.lat_mem, le_rfl, .rfl⟩⟩, y', (c · |>.elim)⟩

theorem hasLeads (R : S.Realises Y) (fibres : Fibres 𝓕) (absorbs : Absorbs (Φ.sample R f) 𝓕) (models : Integers.HasModels Y Φ f 𝓒) : HasLeads S Y 𝓕 := by
  obtain ⟨slow, top, absorbs⟩ := absorbs
  obtain ⟨ν, top', choose⟩ := GaussianFoundations.exists_slow fun ν : ℕ => chooses fibres ν (Nat.one_div_pos_of_nat (n := ν))
  refine ⟨fun r => min (slow r) (min (ν r) (r / 2)), tendsto_inf_atTop _ top (tendsto_inf_atTop _ (tendsto_natCast_atTop_atTop.comp top')
    (tendsto_id.atTop_div_const two_pos)), fun φ type small 𝒦 𝒴 le y => ?_⟩
  simp only [le_min_iff, eventually_and, le_div_iff₀' (two_pos (α := ℝ))] at le
  obtain ⟨ℓ₀, 𝒳₀, m₀, h₀⟩ := absorbs φ type small 𝒦 le.1
  obtain ⟨ℓ₁, 𝒳₁, m₁, h₁⟩ := absorbs _ isType_zero (by simp) (reference 𝒦) le.1
  have (k : ℕ) : ∃ ℓ ∈ Set.Ioc 0 1, ℓ ≤ ℓ₀ k ∧ ℓ ≤ ℓ₁ k ∧ 𝒦.C k * ℓ ≤ 1 / 𝒦.r k ^ 2 := by
    have := 𝒦.one_le k; have := 𝒦.le_C k; have := (m₀ k).1; have := (m₁ k).1
    exact ⟨min 1 (min (ℓ₀ k) (min (ℓ₁ k) (1 / 𝒦.r k ^ 2 / 𝒦.C k))), ⟨by positivity, by simp⟩, by simp, by simp, (le_div_iff₀' (by positivity)).1 (by simp)⟩
  choose ℓ l l₀ l₁ tiny using this
  choose s mem h using fun k => exists_stage con bounded frames steady 𝒦 (1 / (ν (𝒦.r k) + 1)) (valid_kind 𝒦 small k)
    (inter_mem (y k) (𝓕.tendsto_frames _ (inter_mem (m₀ k).2 (m₁ k).2))) (l k)
  have chosen := ((𝒦.tendsto_r.eventually choose).and <| le.2.1.and <| le.2.2.and <| (tendsto_inv_sq 𝒦).eventually_le_const (u := 1 / 32) (by simp)).mono
    fun k ⟨c, a, b, r⟩ => h k (c _ le_rfl _ a _ _ (isFar 𝒦 small type b) (by linarith [integral_sq_le 𝒦 small type k, min_le_right (∫ Λ, φ Λ ^ 2) (1 / 16)]))
  obtain ⟨𝓜, B⟩ := models (fun k => (s k).piece.N) (fun k => (s k).piece.family (s k).M (s k).N)
    fun k j => ⟨((s k).mem j).1, (s k).piece.lattice ((s k).mem j).2.1 ((s k).mem j).2.2⟩
  refine ⟨_, fun k => (mem k).1, 𝓜, nonempty_leads R con type small s (fun k => (B k).some) le.2.2
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (top'.comp 𝒦.tendsto_r)) (fun k => (l k).1) tiny chosen fun c => Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · exact h₀ _ _ _ c (fun k => (s k).valid) (chosen.mono fun k h => ⟨(mem k).2.1, (h.between 0).deeper (s k).valid le_rfl (l₀ k), h.le_top 0, h.le⟩)
  · exact { h₁ _ _ _ c (fun k => (s k).valid) (chosen.mono fun k h => ⟨(mem k).2.2, (h.between 1).deeper (s k).valid le_rfl (l₁ k), h.le_top 1, h.le⟩) with }

end RankTwoForms.Congruence.Fibre.Choice
