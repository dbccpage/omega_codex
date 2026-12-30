import Gln.GaussianModel.RankTwo.SignComparison.Twist.CastelnuovoFrames
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Main

noncomputable section
namespace RankTwoForms.Same.Twist
open GaussianFoundations GaussianFoundations.Galois Maass Points Heights Heights.Complete Heights.ExactFrameFilter Filter Topology

section
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝓢 : Component.Surface K P} (𝓕 : Frames 𝓢) {l : Filter (Samp K P × ℝ)} {a b : ℝ}

def after (l : Filter (Samp K P × ℝ)) : Filter (Frame K P × Frame K P) :=
  ((𝓝[>] 0).bind fun ζ => (copies l).curry (𝓕.frames ζ ζ)) ⊓ 𝓟 {y | Disjoint y.1.sites y.2.sites}

theorem eventually_after {q : Frame K P × Frame K P → Prop} : (∀ᶠ y in after 𝓕 l, q y) ↔
    ∀ᶠ ζ in 𝓝[>] 0, ∀ᶠ X in copies l, ∀ᶠ T in 𝓕.frames ζ ζ, Disjoint X.sites T.sites → q (X, T) := by
  simp only [after, eventually_inf_principal, eventually_bind, eventually_curry_iff]; rfl

theorem copies_mono {l' : Filter (Samp K P × ℝ)} (h : l ≤ l') : copies l ≤ copies l' := inf_le_inf_right _ (comap_mono h)

theorem after_le_pairs (h : l ≤ 𝓕.late a b) : after 𝓕 l ≤ 𝓕.pairs a b := fun _ s =>
  (eventually_after 𝓕).2 (((Frames.eventually_pairs 𝓕).1 s).mono fun _ s => copies_mono h s)

theorem tendsto_fst_after : Tendsto Prod.fst (after 𝓕 l) (copies l) := fun _ s =>
  (eventually_after 𝓕).2 (.of_forall fun _ => Eventually.mono s fun _ h => .of_forall fun _ _ => h)

end

variable {Ω E : Lin} [Tensor Ω] [GaussianFoundations.Complete Ω] [Tensor E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} (ℋ : Huge S j) {a b : ℝ}

def seeded (a b : ℝ) : Filter (Samp ℋ.K ℋ.Q.P × ℝ) := (seeds ℋ).map fun d => (d.frame fun i δ => ⌊![b, a] i / δ⌋₊, d.κ)

variable {ℋ} [GaussianFoundations.Complete E] [IsRich E] {𝓢 : Component.Surface ℋ.K ℋ.Q.toSample.P}

theorem seeded_le_frames_filter (F : ℋ.Fits 𝓢) (p : 0 < a) (q : 0 < b) : seeded ℋ a b ≤ F.frames.late a b :=
  (tendsto_frame F (gives_floor (pair_pos p q · |>.le)) (pair_pos p q)).mono_right (flats_le_frameFilter (pair_pos p q))

theorem copies_le_tame (F : ℋ.Fits 𝓢) {n} (g : Gives n ![b, a]) (p : 0 < a) (q : 0 < b) :
    copies ((seeds ℋ).map fun d => (d.frame n, d.κ)) ≤ tame F.frames a b := fun s h => by
  let I := {x : Seed ℋ × Frame ℋ.K ℋ.Q.P // x.2.pair = (x.1.frame n, x.1.κ) ∧ x.2.Valid}
  suffices ∀ᶠ x : I in (seeds ℋ).comap (·.1.1), x.1.2 ∈ s from
    eventually_copies.2 (eventually_map.2 ((eventually_comap.1 this).mono fun d h X e x => h ⟨(d, X), e, x⟩ rfl))
  refine mem_iff_ultrafilter.2 fun 𝒰 le => ?_
  replace le : Tendsto (fun x : I => x.1.1) 𝒰 (seeds ℋ) := tendsto_iff_comap.2 le
  have t := tendsto_stage.comp le
  have u : Unbounded (𝒰 : Filter I) := ⟨_, tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero.comp (tendsto_δ.comp t))⟩
  refine eventually_tame.1 h I 𝒰 u (·.1.2) (·.2.2) (tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 (.of_forall (·.2.2))⟩) ?_
  · exact (((tendsto_frame F g (pair_pos p q)).mono_right (flats_le_frameFilter (pair_pos p q))).comp le).congr (·.2.1.symm)
  have d : Component.Degrees 𝒰 a b (fun x => pairAt x.1.1.δ x.1.1.r 0) (n 0 ·.1.1.δ) (n 1 ·.1.1.δ) :=
    ⟨((g.tendsto 1).comp le).congr fun x => by simp [x.1.1.valid.δ], ((g.tendsto 0).comp le).congr fun x => by simp [x.1.1.valid.δ]⟩
  have e (d : Seed ℋ) : ℋ.Q.plain (Component.pair (pairAt d.δ d.r 0) (n 0 d.δ) (n 1 d.δ)) = block ℋ n d.pair := by
    rw [← Huge.plain_blocks, plain_zero d.pair]
  have e' (x : I) : x.1.2.toSample₂ = x.1.1.frame n ∧ x.1.2.κ = x.1.1.κ := Prod.ext_iff.1 x.2.1
  simpa only [e, e', Prod.fst_zero, Real.exp_zero, div_one, Function.comp] using
    (F.bases (u := fun _ => 0) (c := 0) t (·.1.1.valid) (by simp) (·.1.1.seed)).isFrame F.fits d p q

theorem seeded_le_tame (F : ℋ.Fits 𝓢) (p : 0 < a) (q : 0 < b) : copies (seeded ℋ a b) ≤ tame F.frames a b :=
  copies_le_tame F (gives_floor (pair_pos p q · |>.le)) p q

theorem after_le_tamePairs (F : ℋ.Fits 𝓢) (p : 0 < a) (q : 0 < b) : after F.frames (seeded ℋ a b) ≤ tamePairs F.frames a b := fun _ s =>
  (eventually_after _).2 ((eventually_tamePairs.1 s).mono fun _ s => seeded_le_tame F p q s)

def whole (A : ℝ) : Filter (ℝ × ℝ) := (atTop.curry atTop).map fun x : ℕ × ℝ => (A / x.1, x.2)

instance (A : ℝ) : (whole A).NeBot :=
  have : (atTop.curry atTop : Filter (ℕ × ℝ)).NeBot := (frequently_true_iff_neBot _).1 (by simp only [frequently_curry_iff, frequently_const])
  map_neBot

theorem whole_le {A : ℝ} (p : 0 < A) : whole A ≤ (𝓝[>] 0).curry atTop := fun _ s =>
  have t : Tendsto (fun n : ℕ => A / n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat A, (eventually_gt_atTop 0).mono fun _ _ => Set.mem_Ioi.2 (by positivity)⟩
  eventually_map.2 (eventually_curry_iff.2 (t.eventually (eventually_curry_iff.1 s)))

end RankTwoForms.Same.Twist
