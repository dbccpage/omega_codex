import Gln.GaussianModel.SteinbergRankThree.Surface.Copies.Basic
noncomputable section
namespace SteinbergRankThree.Frame.IsCopy
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.Copying Filter Topology Function

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P P' I : Type} [MulAction G P] [MulAction G P'] {S A : Set Site}

theorem exists_large {T U : Frame Ω G P} (h : T.IsCopy U) (s : S.Countable) (t : T.sites ⊆ S) (t' : U.sites ⊆ S) (n : A.Infinite) (d : Disjoint S A)
    (E : Finset (Key G P)) {δ : ℝ} (p : 0 < δ) : ∃ (Q Q' : Ω.Sub Unit) (Δ : _), On A Q ∧ On A Q' ∧ On (S ∪ A) Δ ∧
      T.unit * rk Q = U.unit * rk Q' ∧ 1 / 2 ≤ rk Q + rk Q' ∧ ∀ k ∈ E, dist (relImage Δ (T.term k ⊓ Q)) (U.term k ⊓ Q') ≤ δ * rk Q := by
  have o (k) := On.mono (T.on_term k) t
  have o' (k) := On.mono (U.on_term k) t'
  obtain ⟨A', Q, Q', Θ, -, _, _, _, -, q, u, -, near⟩ := h.exists_iso (fun k : E => k.1) p s
  obtain ⟨R, R', r, r', u, l, Δ, -, near⟩ := Sends.large rich_top ⟨Θ, trivial, near⟩ s (fun _ => o _) (fun _ => o' _) ⟨trivial, by sites⟩
    ⟨trivial, by sites⟩ q.1 u
  obtain ⟨_, b, x, y, z⟩ := Site.exists_large ((eventually_on R).and ((eventually_on R').and (eventually_on Δ)))
  obtain ⟨g, f, m⟩ := exists_into (Ω := Ω) s b n d
  refine ⟨_, _, _, (m x).2 r.2, (m y).2 r'.2, (m z).1, by simpa, by simpa only [Emb.rk_eq], fun k j => ?_⟩
  simpa only [Hom.map_relImage, Hom.map_inf, On.fixed (o _) f, On.fixed (o' _) f, Emb.rk_eq] using ((perm g).dist_eq ..).trans_le (near ⟨k, j⟩)

variable {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, Complete (K i)] [∀ i, IsRich (K i)] {T U : ∀ i, Frame (K i) G P}

private theorem exists_limit (h : ∀ᶠ i in 𝒰, (T i).IsCopy (U i)) (s : S.Countable) (t : ∀ i, (T i).sites ⊆ S) (t' : ∀ i, (U i).sites ⊆ S) {v v' : ℝ}
    (u : Tendsto (fun i => (T i).unit) 𝒰 (𝓝 v)) (u' : Tendsto (fun i => (U i).unit) 𝒰 (𝓝 v')) (pos : 0 < v') (E : I → Finset (Key G P))
    {δ : I → ℝ} (p : ∀ i, 0 < δ i) {ε : ℝ} (e : Tendsto δ 𝒰 (𝓝 ε)) : ∃ (Q Q' : (FieldUltraproduct 𝒰 K).Sub Unit) (Δ : _), On Sᶜ Q ∧ On Sᶜ Q' ∧ Q ≠ ⊥ ∧
      v * rk Q = v' * rk Q' ∧ ∀ k : I → Key G P, (∀ᶠ i in 𝒰, k i ∈ E i) →
        dist (relImage Δ (ulim 𝒰 (fun i => (T i).term (k i)) ⊓ Q)) (ulim 𝒰 (fun i => (U i).term (k i)) ⊓ Q') ≤ ε * rk Q := by
  obtain ⟨A, a, n, d⟩ := exists_infinite s
  have this (i) : ∃ (Q Q' : (K i).Sub Unit) (Δ : _), On A Q ∧ On A Q' ∧ On (S ∪ A) Δ ∧ ((T i).IsCopy (U i) → (T i).unit * rk Q = (U i).unit * rk Q' ∧
      1 / 2 ≤ rk Q + rk Q' ∧ ∀ k ∈ E i, dist (relImage Δ ((T i).term k ⊓ Q)) ((U i).term k ⊓ Q') ≤ δ i * rk Q) := by
    by_cases h : (T i).IsCopy (U i)
    · simpa only [h, true_imp_iff] using h.exists_large s (t i) (t' i) n d (E i) (p i)
    · exact ⟨⊤, ⊤, ⊤, by simp [h]⟩
  choose Q Q' Δ q q' θ k using this
  replace k := h.mono k
  have := HasLim.of_on a q; have := HasLim.of_on a q'; have := HasLim.of_on (s.union a) θ
  have r := tendsto_rk_ultralimit 𝒰 Q; have r' := tendsto_rk_ultralimit 𝒰 Q'
  have v := tendsto_nhds_unique_of_eventuallyEq (u.mul r) (u'.mul r') (k.mono fun _ k => k.1)
  refine ⟨ulim 𝒰 Q, ulim 𝒰 Q', ulim 𝒰 Δ, On.compl (on_ultralimit (.of_forall q)) d, On.compl (on_ultralimit (.of_forall q')) d, fun z => ?_, v, fun j m => ?_⟩
  · have := ge_of_tendsto (r.add r') (k.mono fun _ k => k.2.1)
    rw [z, rk_bot] at this v; nlinarith
  have := HasLim.of_on s fun i => On.mono ((T i).on_term (j i)) (t i)
  have := HasLim.of_on s fun i => On.mono ((U i).on_term (j i)) (t' i)
  obtain ⟨_, x⟩ := ultralimit_natural₂ 𝒰 Δ (fun i => (T i).term (j i) ⊓ Q i) relImage (by simp)
  simp only [← ultralimit_inf, ← x]
  exact le_of_tendsto_of_tendsto (tendsto_dist_ultralimit ..) (e.mul r) ((k.and m).mono fun _ k => k.1.2.2 _ k.2)

theorem of_ultralimit {T' U' : Frame (FieldUltraproduct 𝒰 K) G P'} (h : ∀ᶠ i in 𝒰, (T i).IsCopy (U i)) (c : (⋃ i, (T i).sites).Countable)
    (c' : (⋃ i, (U i).sites).Countable) (w : U'.width = T'.width) (u : Tendsto (fun i => (T i).unit) 𝒰 (𝓝 T'.unit))
    (u' : Tendsto (fun i => (U i).unit) 𝒰 (𝓝 U'.unit)) (s : T'.space = ulim 𝒰 fun i => (T i).space) (s' : U'.space = ulim 𝒰 fun i => (U i).space)
    (e : ∀ x ψ, ∃ (y : I → P) (φ : I → Profile G),
      T'.K x ψ = ulim 𝒰 (fun i => (T i).K (y i) (φ i)) ∧ U'.K x ψ = ulim 𝒰 fun i => (U i).K (y i) (φ i)) : T'.IsCopy U' := by
  have : ∀ k, ∃ E : I → Key G P, T'.term k = ulim 𝒰 (fun i => (T i).term (E i)) ∧ U'.term k = ulim 𝒰 fun i => (U i).term (E i)
    | .K x ψ => have ⟨y, φ, e⟩ := e x ψ; ⟨fun i => .K (y i) (φ i), e⟩
    | .space => ⟨fun _ => .space, s, s'⟩
    | .zero => ⟨fun _ => .zero, by simp⟩
  choose E e e' using this
  refine of_sends w fun J _ B δ p => ?_
  obtain ⟨S, s, t, t', a, a'⟩ := Site.exists_large ((Site.eventually_subset c).and ((Site.eventually_subset c').and
    ((Site.eventually_subset T'.countable).and (Site.eventually_subset U'.countable))))
  obtain ⟨Q, Q', Δ, q, q', n, v, near⟩ := exists_limit h s (Set.iUnion_subset_iff.1 t) (Set.iUnion_subset_iff.1 t') u u' U'.unit_pos
    (fun i => (Set.finite_range fun j => E (B j) i).toFinset) (fun _ => p) tendsto_const_nhds
  exact ⟨Q, Q', n, v, fun _ => ⟨On.indep_compl (On.mono (on_term ..) a) q, On.indep_compl (On.mono (on_term ..) a') q'⟩, Δ, trivial,
    fun j => by simpa only [e, e'] using near (E (B j)) (by simp)⟩

theorem exact_ultrapower₂ [Countable I] {T U : Frame Ω G P} (h : T.IsCopy U) {𝒰 : Ultrafilter ℕ} (l : (𝒰 : Filter ℕ) ≤ atTop) (E : I → Key G P) :
    NearIso ⊤ 0 (T.map (udiag 𝒰 Ω)).space (fun i => (T.map (udiag 𝒰 Ω)).term (E i)) (U.map (udiag 𝒰 Ω)).space
      fun i => (U.map (udiag 𝒰 Ω)).term (E i) := by
  classical
  intro R c
  obtain ⟨f, e⟩ := (((Set.countable_range E).insert .space).insert .zero).exists_eq_range (by simp)
  obtain ⟨Q, Q', Δ, q, q', n, v, near⟩ := exists_limit (𝒰 := 𝒰) (K := fun _ => Ω) (.of_forall fun _ => h) ((T.countable.union U.countable).union c)
    (by sites) (by sites) tendsto_const_nhds tendsto_const_nhds U.unit_pos (fun i => (Finset.Iic i).image f) (fun _ => Nat.one_div_pos_of_nat)
    (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left l)
  have near : ∀ k ∈ Set.range f, relImage Δ ((T.map (udiag 𝒰 Ω)).term k ⊓ Q) = (U.map (udiag 𝒰 Ω)).term k ⊓ Q' := Set.forall_mem_range.2 fun n => by
    simpa using near (fun _ => f n) (l ((eventually_ge_atTop n).mono fun _ l => Finset.mem_image_of_mem f (Finset.mem_Iic.2 l)))
  simp only [← e, Set.forall_mem_insert, Set.forall_mem_range, term_zero, term_space, bot_inf_eq] at near
  obtain ⟨Θ, -, i, d⟩ := Copying.exists_iso (Δ := Δ) (M := (T.map (udiag 𝒰 Ω)).space ⊓ Q) (M' := (U.map (udiag 𝒰 Ω)).space ⊓ Q') rich_top trivial trivial
      trivial <| by
    rw [(On.indep (on_space _) q' (by rw [map_sites]; sites)).rk_inf, (On.indep (on_space _) q (by rw [map_sites]; sites)).rk_inf]
    simp only [rk_space, map_unit, map_width, h.width]; linear_combination -T.width ^ 2 * v
  refine ⟨Q, Q', Θ, trivial, trivial, trivial, by sites, by sites, n, fun z => ?_, i, fun i => ?_⟩
  · simp [z, n, T.unit_pos.ne'] at v
  · simpa only [near, excess_self₃, rk_bot, mul_zero, zero_mul, add_zero] using d _ (inf_le_inf_right Q (term_le _ (E i)))

end SteinbergRankThree.Frame.IsCopy
