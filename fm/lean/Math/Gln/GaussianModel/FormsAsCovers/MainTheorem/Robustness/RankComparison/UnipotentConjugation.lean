import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.UnipotentTwists

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Diagonal Diagonal.PartialClassEmbedding
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {l : Filter ι} {H : P → ℝ} {E : ι → P → ℝ} {h : ι → (convex P).Convex} {A : ι → Native X}
  {Γ : ∀ i, Deg (h i) → (A i).Sub} {B : (P → ℝ) → Set X.self.Fn} {L : Set X.self.Fn} {F : Set X.F} {𝓣 : Finset ℝ} {δ : ℝ≥0} {τ : ℝ} {Φ : ℝ → ℝ → ∀ i, (A i).Sub}

local notation "𝔽" => X.self.Fn

theorem AreFractions.tendsto {z : ι → 𝔽} (f : AreFractions l H z) : Tendsto z l (X.self.nearby H) := (Model.Over.hasBasis_nearby H).tendsto_right_iff.2 fun ε p =>
  (f ε p).mono fun _ ⟨τ, ⟨s, m, (e : X.self.fn s = _)⟩, t, n, (k : X.self.fn t = _)⟩ => ⟨s, m, t, n, by rw [e, isUnit_iff_rank.1 τ.isUnit]; linarith, by simpa [e, k] using p.le⟩

theorem AreFractions.inv {u : ι → 𝔽ˣ} (f : AreFractions l 0 fun i => (u i).1) : AreFractions l 0 fun i => (u i)⁻¹.1 := fun ε p => (f ε p).mono fun _ => .inv

variable (F L) in
structure Turns where
  {κ : Type}
  l : Filter κ
  [neBot : l.NeBot]
  θ : κ → Twister X
  u : κ → 𝔽ˣ
  narrow : AreFractions l 0 fun k => (u k).1
  base (k) : ∀ s ∈ L, (θ k).fn s = ev s ∧ Commute (ev s) (u k)
  near (c : X.F) : ∃ f : κ → F, Agree l (fun k => (u k)⁻¹.1 * (θ k).fn (X.self.embed c) * u k) (X.self.embed <| f ·)

attribute [instance] Turns.neBot

set_option maxHeartbeats 600000 in
theorem IsKept.turn (g : IsKept l H E A Γ B 𝓣 δ Φ F) (k : IsRay l H A Γ) (T : Turns L F) (base : IsBase E h B) (sub : ∀ D, B D ⊆ L) :
    IsKept (T.l.curry l) H (E ·.2) (A ·.2) (Γ ·.2) B 𝓣 δ (fun t b p => (Φ t b p.2).map ((A p.2).y (T.u p.1))) .univ fun p => (T.θ p.1).fn := by
  have lim : Tendsto Prod.snd (T.l.curry l) l := tendsto_snd.mono_left curry_le_prod
  refine ⟨g.nonneg, fun t x b y => ?_, fun t x b y c z le beside p s m => ?_, fun r o t x b y le beside ε pos => ?_⟩
  · obtain ⟨c, inside⟩ := g.inside t x b y
    have keeps := (k.comp lim).keeps (t := 0) (a := c) (z := fun p => (T.u p.1).1)
      (fun ε p => by rw [zero_smul]; exact (tendsto_fst.mono_left curry_le_prod).eventually (T.narrow ε p)) le_rfl (lt_add_one _)
    exact ⟨0 + c + 1, tendsto_nhds_bot_mono' (((inside.comp lim).add keeps).mono_right (by simp)) fun p =>
      (Gauge.triangle _ _ ((ray Γ c p.2).map ((A p.2).y (T.u p.1))) _).trans (add_le_add (Gauge.map_le ..) le_rfl)⟩
  · rintro _ ⟨v, o, rfl⟩
    obtain ⟨e, comm⟩ := T.base p.1 s (sub _ m)
    rw [e]; exact ⟨_, g.base t x b y c z le beside p.2 (ev s) (base.copy _ _ m) o, LinearMap.congr_fun (comm.symm.map (A p.2).y) v⟩
  choose f near using T.near
  have cv := Divisors.smul_mem (sub_nonneg.2 le) k.nef
  have zero : IsConvex (0 : P → ℝ) := Divisors.unit_mem (zero_mem _)
  set m := (X.self.nearby ((t - r) • H)).comap X.self.embed
  have snd : Tendsto Prod.snd (m.curry T.l) T.l := tendsto_snd.mono_left curry_le_prod
  have twist : Tendsto (fun p => (T.θ p.2).fn (X.self.embed p.1)) (m.curry T.l) (X.self.nearby ((t - r) • H)) := (Model.Over.hasBasis_nearby _).tendsto_right_iff.2 fun ε p =>
    eventually_curry_iff.2 <| (tendsto_comap.eventually_mem ((Model.Over.hasBasis_nearby _).mem_of_mem p)).mono fun c ⟨σ, a, β, b, large, small⟩ => .of_forall fun j => by
      obtain ⟨⟨σ', a, e : X.self.fn _ = _⟩, β', b, o : X.self.fn _ = _⟩ := And.intro ((T.θ j).isTwist.exact _ (X.self.fn σ) ⟨σ, a, rfl⟩) ((T.θ j).isTwist.exact _ (X.self.fn β) ⟨β, b, rfl⟩)
      exact ⟨σ', a, β', b, by rwa [e, norm_hom], by rwa [e, o, ← map_mul, ← map_sub, norm_hom]⟩
  have conj := Model.Over.nearby_mul (Divisors.add_mem zero cv) zero (Model.Over.nearby_mul zero cv (T.narrow.inv.tendsto.comp snd) twist) (T.narrow.tendsto.comp snd)
  simp only [add_zero, zero_add, Pi.mul_def, Function.comp] at conj
  have moved := Model.Over.nearby_congr (b := fun p => X.self.embed (f p.1 p.2)) conj (by
    intro s v; rw [mem_map, mem_curry_iff]; exact .of_forall fun c => near c v)
  replace moved : Tendsto (fun p => (f p.1 p.2).1) (m.curry T.l) m := tendsto_comap_iff.2 moved
  refine (eventually_curry_iff.1 (moved.eventually (g.takes r o t x b y le beside _ (half_pos pos)))).mono fun c takes _ => eventually_curry_iff.2 ?_
  filter_upwards [takes, Tendsto.eventually_le_const (half_pos pos) (near c)] with j takes near
  refine (takes (f c j).2).mono fun i w => ?_
  replace w := w.map (T.u j)
  rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← map_mul] at w ⊢
  exact add_halves ε ▸ w.near (le_trans (by simp [mul_sub, mul_assoc]) ((OpField.rank_mul_le_right (T.u j).1 _).trans near))

end FormsAsCovers.Summit.Robustness.Compare
