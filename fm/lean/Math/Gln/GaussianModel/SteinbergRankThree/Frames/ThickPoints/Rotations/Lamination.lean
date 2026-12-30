import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.DeepJetRank.Main
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.Division
import Gln.GaussianModel.SteinbergRankThree.Frames.ReaderField.GenericTranslates

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Rotations

namespace Rotations
variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {G : HaarGroup} {P P' : Type} [MulAction G P] [MulAction G P'] {S : Surface Ω G P}
  {S' : Surface Ω' G P'} (e : S.Ext S') {x : P} {V : Set G} {τ s t N N' : ℝ}

theorem Turns.ext {T} (m : ∀ i, T i ∈ S.frames) (d : Pairwise fun i j => Disjoint (T i).sites (T j).sites) (h : Turns ⊤ x V τ T s t N) (l : N ≤ N') :
    Turns e.emb.range (e.pt x) V τ (fun i => e.frame (T i)) s t N' := by
  rintro _ _ _ E E' φ φ' α β β' η ε ⟨U, u, rfl⟩ ⟨Y, y, rfl⟩ ⟨Z, z, rfl⟩
  simp only [e.sites_eq (m _), e.space_eq (m _), ← map_smul e.pt, e.K_eq (m _), e.D_eq (m 0) (m 2) (d (by decide)), e.D_eq (m 0) (m 3) (d (by decide)),
    ← e.emb.map_inf, ← e.emb.map_sup, e.emb.excess_hom_eq, e.emb.le_iff, e.emb.on_iff]
  intro a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ b₁ b₂ b₃ b₄ b₅ b₆
  obtain ⟨n, u, k, h⟩ := h u y z a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ b₁ b₂ b₃ b₄ b₅ b₆
  exact ⟨n, u, k.trans l, h⟩

theorem Divides.ext {T T'} (m : T ∈ S.frames) (m' : T' ∈ S.frames) (d : Disjoint T.sites T'.sites) (h : Divides ⊤ x V τ T T') :
    Divides e.emb.range (e.pt x) V τ (e.frame T) (e.frame T') := by
  rintro _ _ E E' E'' β β' a ⟨Y, y, rfl⟩ ⟨Z, z, rfl⟩
  simp only [e.sites_eq m, e.sites_eq m', e.space_eq m, e.space_eq m', e.K_eq m, e.D_eq m m' d, ← e.emb.map_inf, ← e.emb.map_sup, e.emb.excess_hom_eq,
    e.emb.le_iff, e.emb.on_iff]
  exact h y z

end Rotations

open Lam
variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {S₀ : Surface K 𝔾 Point}

theorem Lam.Framing.eventually_shows (F : Framing K) : ∀ᶠ V in (𝓝 (1 : 𝔾)).smallSets, ∀ x, ∃ g p, place g p = x ∧ Shows F g V := by
  obtain ⟨w, m⟩ := F.label.nonempty
  obtain ⟨A, B, a, b, a', b', l⟩ := isOpen_prod_iff.1 (F.label.isOpen_window.preimage (f := fun q : G × G => q.1 * q.2⁻¹) (by fun_prop)) w 1 (by simpa)
  filter_upwards [eventually_smallSets_subset.2 ((G.isOpenEmbedding_toGt.isOpenMap _ b).mem_nhds ⟨1, b', map_one _⟩)] with V v x
  obtain ⟨g, p, rfl⟩ := exists_place x
  obtain ⟨γ, k, -⟩ := (IsLamination.cocompact (P := Half.Hs) (Γ := Γ) a ⟨w, a'⟩).choose_spec g p
  exact ⟨_, _, place_smul γ .., v.trans (Set.image_subset_iff.2 fun h m => ⟨_, l (Set.mk_mem_prod k m), by simp [onLeaf]⟩)⟩

theorem Surface.AtGeneric.rotates (X : S₀.AtGeneric) (h : S₀.frames = Lam.frames K) : X.v.Rotates := by
  obtain ⟨_, m, -⟩ := S₀.exists_frame one_pos
  obtain ⟨F₀, -⟩ := h ▸ m
  replace m (F : Framing K) : F.frame ∈ S₀.full.frames := S₀.subset_full (h ▸ F.frame_mem)
  obtain ⟨C, w, turns⟩ := exists_turns K
  obtain ⟨V, v, turns, divides, shows⟩ := (turns.and ((exists_divides K).and F₀.eventually_shows)).exists_mem_of_smallSets
  obtain ⟨N, ⟨divides, n₁⟩, n₂⟩ := ((tendsto_natCast_atTop_atTop.eventually (divides.and (eventually_ge_atTop (rate * w)))).and (eventually_ge_atTop C)).exists
  have r := rate_pos
  refine ⟨N, V, v, (fun F : Framing K => X.e.frame F.frame) '' {F | F.label.window = F₀.label.window},
    Set.image_subset_iff.2 fun F _ => X.frames_eq ▸ X.e.mem (m F), fun w R c => ?_, X.e.tendsto_generic.frequently (.of_forall fun x => ⟨?_, ?_⟩)⟩
  · obtain ⟨F, a, b, d⟩ := F₀.label.exists_framing_disjoint (w := (w ⊔ 1) / rate) (by positivity) c
    exact ⟨_, ⟨F, b, rfl⟩, by simp [X.e.width_eq (m F), a, mul_div_cancel₀ _ r.ne'], X.e.sites_eq (m F) ▸ d.symm⟩
  · rw [Ground.Rational, X.frames_eq, X.image_eq, X.const_eq]
    rintro _ ⟨T, m, rfl⟩ ψ; exact X.e.K_eq m .. ▸ X.e.emb.range_self _
  intro T τ k d
  choose F a b using (k · |>.1)
  obtain rfl := funext b
  simp only [X.e.width_eq (m _), X.e.sites_eq (m _)] at k d
  rw [X.const_eq]
  refine ⟨Divides.ext X.e (m _) (m _) (d (by decide)) (divides _ _ (d (by decide)) (k 0).2 (k 3).2 _ x), fun {s t} s₀ t₀ l => ?_⟩
  obtain ⟨g, p, rfl, c⟩ := shows x
  refine Turns.ext X.e (fun _ => m _) d (turns ⟨F, d⟩ _ g p (fun i => le_of_mul_le_mul_left ((k i).2.trans' ?_) r) (fun i => by rwa [Shows, a i]) s₀ t₀ l) ?_
  · rw [← mul_assoc]; gcongr; linarith
  · gcongr; exact (one_le_div s₀).2 (by linarith)

end SteinbergRankThree
