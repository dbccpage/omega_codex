import Gln.GaussianModel.RankTwo.Congruence.Fibre.LeadingTerms.Defs
import Gln.GaussianModel.RankTwo.Congruence.Fibre.LeadingTerms.BoundedLattices.LatticesInPieces
import Gln.GaussianModel.RankTwo.Congruence.Fibre.LeadingTerms.BoundedLattices.Approximation
import Gln.GaussianModel.RankTwo.MainComponent.Frames.Main

noncomputable section
namespace RankTwoForms.Congruence.Fibre.Bounded
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Points Component Heights Filter Topology
open RankTwoForms.Integers (Piece DegreeLe)

variable {Ω E K : Lin} [Tensor Ω] [GaussianFoundations.Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f} {a b : ℝ}

structure Enough (𝓢 : Surface K Q.P) (𝓒 : K.Mod Unit → Prop) : Prop where
  rank (N : Piece S) : ∀ᶠ z in 𝓢.ae, exc (f N.C) (N.eval f (Q.value z)) = N.sys.rank
  flat : ∀ ε > 0, ∃ δ > 0, ∀ (N : Piece S) {μ k θ : ℝ}, 0 < N.sys.rank → 0 < μ → 0 < k → 0 < θ →
    (1 - δ) * μ * N.sys.rank ≤ 𝓢.w.hullAt k μ (lat (f N.C)) (fun z => N.eval f (Q.value z)) →
    ∃ M, 𝓒 M ∧ M ≤ lat (f N.C) ∧ lat (f N.C) ≲ M ∧ (1 - ε) * μ * N.sys.rank ≤ 𝓢.w.hullAt θ μ M fun z => N.eval f (Q.value z)

def Lattice (𝓢 : Surface K Q.P) (𝓒 : K.Mod Unit → Prop) (O : Sys Ω) (X : Space K Q.P) : Prop :=
  ∃ N φ M, Shows 𝓢.ae N φ X ∧ N.sys = O ∧ Function.Bijective φ ∧ φ.act (lat (f N.C)) = M ∧ 𝓒 M ∧ M ≤ lat (f N.C) ∧ lat (f N.C) ≲ M

theorem Lattice.mul {𝓢 : Surface K Q.P} {𝓒 O X} (h : Lattice 𝓢 𝓒 O X) (s) : ∃ Y, Lattice 𝓢 𝓒 (O * S.prod s) Y ∧ Y.Valid ∧ Y.toSample₂ = X.toSample₂ * Q.plain s := by
  obtain ⟨N, φ, M, h, rfl, k⟩ := h
  obtain ⟨N', Y, h, c, e, y⟩ := h.mul s
  exact ⟨Y, ⟨N', φ, M, h, e, c ▸ k⟩, h.valid, y⟩

variable [Tensor E] {j : SitedFieldEmbedding S.const.lin E} {ℋ : Heights.Huge S j} {𝓢 : Surface ℋ.K ℋ.Q.toSample.P} {𝓒 : ℋ.K.Mod Unit → Prop} (F : ℋ.Fits 𝓢)
include F

theorem Shows.reduces {N : Piece S} {X} (h : Shows 𝓢.ae N 1 X) : ℋ.Reduces 0 ((fn S j).sysMap N.sys) X.toSample₂ := by
  have k {v : Weight _} (l : v.ae ≤ 𝓢.ae) : (ℋ.sample 0).Values v (Fun.map (ℋ.emb 0) (fn S j (N.eval S.const.incl S.member))) X.kernel := by
    have := Tracks.of_dist (values_eval ℋ.Q.toSample N v) (B := X.kernel) (tendsto_const_nhds.congr' (l (h.kernel.mono fun z h => by simp [h])))
    rw [← map_fnOver] at this
    simp only [Sample.Values, ratio_zero, mul_one]; exact this
  rw [sys_eq, SitedFieldEmbedding.sysMap_sys, show fn S j _ = _ from fnOver_const S j (S.const.incl_mem N.C), Heights.Huge.reduces_iff]
  exact ⟨_, ⟨h.valid.hasLim, k (F.w_eq ▸ le_sup_left), k (F.g_eq ▸ le_sup_right)⟩, by simp [Space.toSample₂, h.source]⟩

theorem Enough.frequently (H : Enough 𝓢 𝓒) : ∃ᶠ x in stages S, x.Valid S ∧
    ∃ Y, Lattice 𝓢 𝓒 (x.base S) Y ∧ ℋ.Holds 0 ((fn S j).sysMap (x.base S)) Y ∧ ∃ N R, ExactFrameFilter.Rebases x.w Y N R ∧ ℋ.IsSeed x 0 N := by
  choose! d d0 flat using H.flat
  refine (frequently_layer (d := fun w ε => d (ε / (w * w))) fun w _ ε _ => d0 _ (by positivity)).mp (eventually_valid.mono ?_)
  rintro x v ⟨big, s, s', ν, ν', p, l, e⟩
  have ⟨w0, _, _, _, _, o, _⟩ := v
  obtain ⟨N₀, n⟩ := e ▸ exists_layer ℋ.Q.toSample s s' p l
  obtain ⟨Z, z⟩ := exists_shows (H.rank N₀) (n ▸ o.pos)
  obtain ⟨N, X, h, -, e, prod⟩ := z.mul (blocks x.δ x.r x.n x.n)
  rw [n, ← Stage.base] at e
  have pos := e ▸ v.over_base.pos
  have val := values_eval ℋ.Q.toSample N 𝓢.w
  have lat : ℋ.Q.IsLattice 𝓢.w (sysOver S ((ℋ.emb 0).comp j) N.sys) (sampledSystem₂ ((ℋ.emb 0).comp j N.C) fun z => N.eval ((ℋ.emb 0).comp j) (ℋ.Q.value z)) := by
    simpa [sys_eq, fnOver_const S _ (S.const.incl_mem N.C)] using (Sample.evaluates_sys val ((ℋ.emb 0).comp j N.C)).isLattice
  have hull := lat.hull_sysOver (Λ := x.w * x.w * x.κ) F.fits.generic (e ▸ v.over_base)
  rw [Samp.hull_sampled _ _ _ (by positivity)] at hull
  obtain ⟨k, k0, le⟩ := ((eventually_gt_atTop 0).and ((Weight.tendsto_hullAt_atTop (F.fits.generic.smallLosses val) (x.w * x.w * x.κ) _).eventually_const_le
    (hull ▸ mul_lt_mul_of_pos_left (e ▸ big) pos))).exists
  obtain ⟨M, c, i, within, flat⟩ := flat _ (by positivity) N pos (by positivity) k0 w0 ((mul_comm ..).trans_le le)
  obtain ⟨φ, Y, y, bij, act, iso, le⟩ := h.rebase (w := 𝓢.w) le_sup_left i within
  have holds : ℋ.Holds 0 ((fn S j).sysMap (x.base S)) Y := ⟨y.valid, _, e ▸ h.reduces F, iso⟩
  obtain ⟨Y', R, r, -, fib⟩ := ExactFrameFilter.exists_rebases (Λ := x.w * x.w * x.κ) y.valid ((holds.isAlg F).steady (F.w_eq ▸ F.steady)) Set.countable_empty (by simp) w0
    (by positivity)
  have holds' : ℋ.Holds 0 _ Y' := ⟨r.valid', holds.lattice.iso r.iso⟩
  refine ⟨v, Y, ⟨N, φ, M, y, e, bij, act, c, i, within⟩, holds, Y', R, r, holds', ⟨_, n ▸ z.reduces F, by simp [z.valid.rank_toSample, ← z.rank, n], ?_⟩, ?_⟩
  · rw [plain_zero, ← prod]; exact iso.trans r.iso
  · have := v.over_base.pos
    grw [← F.w_eq, ← fib, ← le _ w0 _ (by positivity), ← flat, holds'.rank_eq, SitedFieldEmbedding.rank_sysMap, e, Sys.hull_le v.over_base.source (by positivity)]
    exact le_of_eq (by field_simp)

theorem Enough.exists_frame [GaussianFoundations.Complete E] [IsRich E] (H : Enough 𝓢 𝓒) (p : 0 < a) (q : 0 < b) :
    ∃ (I : Type) (𝒰 : Ultrafilter I) (_ : Unbounded (𝒰 : Filter I)) (X : I → Heights.Complete.Frame ℋ.K ℋ.Q.P), (∀ i, (X i).Valid) ∧
      Tendsto X 𝒰 (Heights.Complete.copies (ExactFrameFilter.late 𝓢 ![b, a])) ∧ 𝓢.IsFrame 𝒰 (fun i => (X i).toSample₂) (fun i => (X i).κ) a b ∧ Tendsto (fun i => (X i).κ) 𝒰 atTop ∧
      ∀ ε > 0, ∀ᶠ i in 𝒰, ∃ (N : Piece S) (M : _), DegreeLe S N.sys 0 (b + ε) ∧ DegreeLe S N.sys 1 (a + ε) ∧ N.sys.rank = (X i).rank ∧ 𝓒 M ∧
        M ≤ lat ((ℋ.emb 0).comp j N.C) ∧ lat ((ℋ.emb 0).comp j N.C) ≲ M ∧ Nonempty (Presents 𝓢 (X i) M fun z => N.eval ((ℋ.emb 0).comp j) (ℋ.Q.value z)) := by
  have k {P : Stage Ω → Prop} (h : ∃ᶠ x in stages S, P x) : ∃ (I : Type) (x : I → Stage Ω), ((stages S).comap x).NeBot ∧ ∀ i, P (x i) :=
    ⟨Subtype P, Subtype.val, comap_neBot_iff_frequently.2 (h.mono fun x h => ⟨⟨x, h⟩, rfl⟩), Subtype.prop⟩
  obtain ⟨I, x, _, h⟩ := k (H.frequently F)
  choose v Y y holds near using h
  obtain ⟨𝒰, t⟩ := Ultrafilter.exists_le ((stages S).comap x)
  have t := tendsto_iff_comap.2 t
  have u : Unbounded (𝒰 : Filter I) := ⟨_, tendsto_nat_floor_atTop.comp (tendsto_κ.comp t)⟩
  choose X lat valid e using fun i => (y i).mul (box a b (x i).δ (x i).r)
  have d {a : ℝ} (p : 0 < a) := (tendsto_floor (S := S) (tendsto_const_nhds (x := a)) (by simp [p.le])).comp t
  have frame := (bases F t v near).isFrame (j := fun i => ⌊b / (x i).δ⌋₊) (k := fun i => ⌊a / (x i).δ⌋₊) F.fits
    ⟨(d p).congr (by simp [fun i => (v i).δ]), (d q).congr (by simp [fun i => (v i).δ])⟩ p q
  simp only [← Heights.Huge.plain_blocks, plain_zero] at frame
  have valid (i) : Heights.Complete.Frame.Valid ⟨X i, (x i).κ⟩ := ⟨valid i, (v i).κ⟩
  refine ⟨I, 𝒰, u, _, valid, tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 (.of_forall valid)⟩, by simpa only [e], tendsto_κ.comp t, fun ε e => ?_⟩
  · exact (tendsto_sampledSystem_mul_plain F t holds (frame.elim fun _ h => h.1.flat h.2)).congr fun i => by simp [Heights.Complete.Frame.pair, e]
  filter_upwards [t.eventually (eventually_all.2 fun i => eventually_tilt p.le q.le i e)] with i d
  obtain ⟨N, φ, M, h, e, bij, act, c, le, within⟩ := lat i
  exact ⟨N, M, e ▸ d 0, e ▸ d 1, h.rank, c, le, within, ⟨φ, bij, by rwa [← h.source] at act, h.kernel⟩⟩

end RankTwoForms.Congruence.Fibre.Bounded
