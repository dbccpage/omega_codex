import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.ComponentFrames
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Units.Main
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.HullInvariance.Main
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.NearScales.Defs
import Gln.GaussianModel.RankTwo.MainComponent.Ruzsa.Defs

noncomputable section
namespace RankTwoForms.Heights.ExactFrameFilter
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Points Component ValuedField

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {ℋ : Huge S j}
  {𝓢 : Surface ℋ.K ℋ.Q.toSample.P} {a b : ℝ}

theorem pair_pos (p : 0 < a) (q : 0 < b) : ∀ i, 0 < ![b, a] i := by simp [p, q]

variable (F : ℋ.Fits 𝓢) (B : ∀ i, (cuttingBlockFilter 𝓢 i).NeBot)

def raw : Raw 𝓢 where
  late a b := late 𝓢 ![b, a]
  isFrame p q := have ⟨𝒰, u, le, h⟩ := exists_isFrame F; have g := gives_floor (pair_pos p q · |>.le)
    ⟨_, 𝒰, u, _, _, ((tendsto_frame F g (pair_pos p q)).mono_left le).mono_right (flats_le_frameFilter (pair_pos p q)), (h g).2 p q⟩
  closed p q := bind_frameFilter_le_of_tendsto (pair_pos p q) fun i => .mono_left (Continuous.tendsto' (by fin_cases i <;> simp <;> fun_prop) _ _ (by simp)) nhdsWithin_le_nhds
  mul p q p' q' := by simpa using (ready F B).mul (pair_pos p q) (pair_pos p' q')
  hull_le {a b Λ ε} p q l e := of_small <| by
    filter_upwards [small id 1 one_pos, small (fun η => (1 + η) * (b * a) + η * (2 * Λ)) (a * b + ε) (by simpa [mul_comm])] with η (o : η < 1) le z
    refine .filter_mono frameFilter_le_pads ?_
    filter_upwards [eventually_pos, pads_le_box (γ := η / 3) 0 (pair_pos p q) (by positivity) (eventually_below (p := b) (q := a) η)] with X ⟨x, _⟩ h
    have := x.pos
    grw [x.hull_add F.fits, h _ (by positivity)]
    linear_combination X.2 * 𝓢.w X.1.rank * le.le
  le_hull {a b θ ε} p q t e := (eventually_balanced t (div_pos e (mul_pos p q))).mono fun X (h : Samp.BalancedAt _ _ _ _ (b * a * _)) =>
    le_trans (le_of_eq (by field_simp)) (mul_comm b a ▸ h)

theorem pad_of_isLattice {Z Y} (z : Z.Over S.const ⊤) (l : ℋ.Q.IsLattice 𝓢.w (sysOver S ((ℋ.emb 0).comp j) Z) Y) (y : IsAlg 𝓢 Y) : (raw F B).Pad Y :=
  fun ξ e => (eventually_hull_pad F.fits z l y ξ e).imp fun _ h a p b q => frameFilter_le_pads (h a p b q)

theorem pad_plain (s) : (raw F B).Pad (ℋ.Q.plain s) := pad_of_isLattice F B (S.over_prod s) (ℋ.Q.isLattice_plain _ s) (isAlg_plain 𝓢 s)

def frames : Complete.Frames 𝓢 where
  __ := raw F B
  rigid _ _ := by
    filter_upwards [Complete.tendsto_pair.eventually (frameFilter_le_pads eventually_pos), Complete.eventually_valid] with X ⟨x, _⟩ v k _ Y l
    have := v.hasLim
    exact IsAlg.rigid (N := X.source) x F.fits k l
  Pad := (raw F B).Pad
  pad_one := by simpa using pad_plain F B 0
  hull_pad {V ε} h e := by
    obtain ⟨C, h⟩ := h ε e
    refine ⟨max C 0, fun a p b q => ?_⟩
    obtain ⟨p, _⟩ := max_le_iff.1 p
    obtain ⟨q, _⟩ := max_le_iff.1 q
    filter_upwards [h a p b q, frameFilter_le_pads eventually_pos] with X h ⟨_, _⟩
    exact le_trans (𝓢.g.hull_le_hull fun J _ => by gcongr; exact le_add_of_nonneg_left (𝓢.w.share_nonneg ..)) h
  points := (raw F B).points F.fits (pad_plain F B)
  gauss c a b t e v p := (raw F B).gauss (fun _ _ _ _ a b h e => eventually_mem_nhdsWithin.mono fun _ => (ready F B).exactFrameFilterProperties_of_flat.units a b h e) c a b t e v p
  units a b h e := eventually_mem_nhdsWithin.mono fun _ => (ready F B).exactFrameFilterProperties_of_flat.units a b h e

@[simp] theorem frames_filter_eq_swap : (frames F B).late a b = late 𝓢 ![b, a] := rfl

theorem frames_algebraic : (frames F B).Algebraic ℋ.Q.toSample where
  absorbs p q l e z m y := by
    filter_upwards [Complete.tendsto_pair.eventually (frameFilter_le_pads (eventually_hull_mul F.fits (pair_pos p q) l.le e z m)), Complete.eventually_valid] with X h v
    simpa [Complete.Frame.pair, v.rank_toSample] using h _ y.isLattice
  fibre {a b ε} p q e := fun h => by
    obtain ⟨X, tame, ⟨x, k, flat⟩, h⟩ := ((frequently_isTame F (pair_pos p q) e).and_eventually <| (eventually_isFlat 1 (div_pos e (mul_pos p q))).and <|
      flats_le_frameFilter (pair_pos p q) (Complete.eventually_copies.1 h)).exists
    obtain ⟨N, n, -, r, eq⟩ := Space.exists_off x.rank x.pos Set.countable_empty
    refine h ⟨N, X.2⟩ (Prod.ext eq rfl) ⟨n, k⟩ ?_
    dsimp only
    rw [eq, r]
    exact ⟨le_trans (le_of_eq (by simp; field_simp)) flat, tame.columns (.refl _), tame.piece⟩

theorem frames_blocks : (frames F B).Blocks := fun a b A p q r => by
  obtain ⟨𝒰, u, le, h⟩ := exists_isFrame F
  have g := gives_floor (pair_pos p q · |>.le)
  have k := gives_floor (a := ![0, A]) (by simp [r.le])
  have s : Gives _ ![b, a + A] := (by simp : ![b, a] + ![0, A] = ![b, a + A]) ▸ g.add k
  have e {n n'} (d : Seed ℋ) : d.frame (n + n') = d.frame n * block ℋ n' d.pair := by rw [Seed.frame, block_add, mul_assoc]
  have t {n a b} (g : Gives n ![b, a]) (p q) := ((tendsto_frame F g (pair_pos p q)).mono_left le).mono_right (flats_le_frameFilter (pair_pos p q))
  refine ⟨_, 𝒰, u, _, _, _, (h g).2 p q, (h k).1, ?_, t g p q, (t s (add_pos p r) q).congr fun d => by rw [e], fun a' p b' q 𝒳 m => ?_⟩
  · convert (h s).2 (add_pos p r) q using 1 <;> first | rfl | exact (funext e).symm
  exact le (tendsto_pair.eventually (eventually_curry_iff.2 (tendsto_block F B k (pair_pos p q) (𝒳 := 𝒳) (by simpa [add_comm] using m)) :
    ∀ᶠ d in (𝓝[>] 0).curry atTop, ∀ᶠ X in late 𝓢 ![b', a'], (block ℋ _ d * X.1, X.2) ∈ 𝒳))

end RankTwoForms.Heights.ExactFrameFilter
