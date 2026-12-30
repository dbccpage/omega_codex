import Gln.GaussianModel.QuaternionForms.Disc.ChangeOfGroup.Zeros

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Green
open scoped ENNReal

variable {F F' E D D' : Type} [VField F] [VComplete F] [VField F'] [VComplete F'] [VField E]
  [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D']
  {S : Scaling F D} {S' : Scaling F' D'} {φ : 𝒪 F →ᵣ 𝒪 F'} {π : ScaledHom D' D} {e : Const F →ᵣ 𝒪 E} {e' : Const F' →ᵣ 𝒪 E}

namespace Change

variable (h : S'.NearQuot S φ π) (Δ : Disc S) (Δ' : Disc S') {x y : Point e'} {A B C P Q : Profile D}

theorem G_conv (s : Surjective π) (x y : Point e) : Δ.G (P.adj.conv B) x y = ∫⁻ σ, Δ.G P (S.move (π σ) y) x ∂(B.comap π).measure := by
  rw [← Δ.G_adj, Profile.adj_conv, Profile.adj_adj, PreDisc.G, Profile.lintegral_adj_conv, ← B.map_measure_comap s, lintegral_map _ π.measurable]
  · simp only [Δ.G_move_left]; rfl
  · exact ((Profile.lowerSemicontinuous_lintegral _).comp (g := P.sharp) (by fun_prop)).measurable

section
variable [VComplete E] (d : x.depth ≠ 0) (d' : y.depth ≠ 0) (t : y.depth ≠ ∞)
include d d' t

theorem sandwich (l : P ⋐ Q) (a : A ⋐ B) (c : B ⋐ C) (r : ℝ≥0∞) :
    ((∀ σ, π σ ∈ tsupport Q → Δ'.G (C.comap π) (S'.move σ x) y ≤ r) →
      Δ.G (P.adj.conv B) (down h.toAbove x) (down h.toAbove y) ≤ r * (φ.depth * .ofReal Q.mass)) ∧
    ((∀ σ, π σ ∈ tsupport Q → r ≤ Δ'.G (A.comap π) (S'.move σ x) y) →
      r * (φ.depth * .ofReal P.mass) ≤ Δ.G (Q.adj.conv B) (down h.toAbove x) (down h.toAbove y)) := by
  have far {F D : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {S : Scaling F D} (Δ : Disc S)
      {P Q} (l : P ⋐ Q) {p : Pair F → Prop} (k : ∀ᶠ f in far, p f) : ∃ f, Δ.IsEqn P Q f ∧ p f :=
    let ⟨f, _, s⟩ := Δ.exists_eqn l (); let ⟨_, k⟩ := far_copy k f; ⟨_, PreDisc.isEqn_smul.2 s, k⟩
  obtain ⟨m, τ, J, j, ν⟩ := exists_lattice Δ'.toPreDisc (B.comap π) d' t
  obtain ⟨_, l₁, l₂⟩ := l.exists_between
  obtain ⟨f, s, k, p, q⟩ := far Δ l₁ ((eventually_zeros (P := P) h Δ Δ' d l₂).and (far_hom (j.len_eq.and (far_apart τ)) ((snd x).comp (up h.toAbove))))
  obtain ⟨μ, mass, ae, k⟩ := k s
  rw [Act.len_pad q, ν, lintegral_map (by fun_prop) (continuous_ev S' d').measurable, lintegral_smul_measure, smul_eq_mul, Fintype.card_fin,
    Nat.cast_succ, ENNReal.mul_inv_cancel_left (by simp) (by simp), sup_comm] at p
  simp only [NHom.comp_apply, Pt.len_pt, ev_snd, pair_up, down_move] at p
  replace k := (far_hom k (snd y)).and ((action_snd Δ'.toSeriesSpace y).and (far_apart Δ'.frames))
  simp only [G_conv Δ h.surjective]
  refine ⟨fun o => ?_, fun o => ?_⟩
  · obtain ⟨_, c₁, c₂⟩ := c.exists_between
    obtain ⟨g, u, k, i, z⟩ := far Δ' (c₁.comap π) k
    grw [← mass.2, ← lintegral_const]
    refine (lintegral_mono fun _ => Δ.G_le_len s.vanishes).trans (p.ge.trans (.trans (SLen.anti_right ?_) (k.le.trans (lintegral_mono_ae ?_))))
    · exact sup_le_sup_left (img_le.2 (i ▸ u.vanishes.mem_ker z y)) _
    filter_upwards [ae] with _ ⟨σ, m, e⟩
    simpa [e] using (Δ'.len_le_G u.spans (c₂.comap π) (by simpa using d) d').trans (o σ m)
  · obtain ⟨g, u, k, i, z⟩ := far Δ' (a.comap π) k
    grw [mass.1, ← lintegral_const]
    refine (lintegral_mono_ae ?_).trans (k.ge.trans (.trans (SLen.anti_right (sup_le_sup_left (i ▸ u.spans.ker_le z y) _)) (p.le.trans
      (lintegral_mono fun _ => Δ.len_le_G s.spans l₂ (by simpa using down_ne_zero h.toAbove d') (down_ne_zero _ d)))))
    filter_upwards [ae] with _ ⟨σ, m, e⟩
    simpa [e] using (o σ m).trans (Δ'.G_le_len u.vanishes)

theorem G_le (l : A ⋐ C) : Δ.G A (down h.toAbove x) (down h.toAbove y) ≤ φ.depth * Δ'.G (C.comap π) x y ∧
    φ.depth * Δ'.G (A.comap π) x y ≤ Δ.G C (down h.toAbove x) (down h.toAbove y) := by
  obtain ⟨B, a, c⟩ := l.exists_between
  obtain ⟨A', a₁, a₂⟩ := a.exists_between
  obtain ⟨C', c₁, c₂⟩ := c.exists_between
  have s (P : Profile D) : Tendsto P.sharp (𝓝 1) (𝓝 P) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨U, u, o, i⟩ := eventually_nhds_iff.1 (((s _).eventually a₁.eventually_right).and ((s _).eventually c₂.eventually_left))
  obtain ⟨β, n, i, k⟩ := ((Profile.thin_ne_zero 1).and ((Profile.thin_subset (o.mem_nhds i)).and
    (B.tendsto_thin_adj_conv.eventually (a.eventually_right.and c.eventually_left)))).exists
  rw [← Profile.mass_pos] at n
  have m := Profile.continuous_mass.tendsto β
  have near := (Profile.eventually_subset o i).and ((m.eventually_const_lt n).and
    ((Profile.tendsto_smul (inv_pos.2 n) (m.inv₀ n.ne') tendsto_const_nhds).eventually (k.1.eventually_right.and k.2.eventually_left)))
  have e {m : ℝ} (p : 0 < m) r : φ.depth * r = .ofReal m⁻¹ * (r * (φ.depth * .ofReal m)) := by
    rw [ENNReal.ofReal_inv_of_pos p, ← mul_assoc r, mul_comm (r * _), ENNReal.inv_mul_cancel_left (by simpa) (by simp), mul_comm]
  constructor
  · obtain ⟨Q, l, i, p, k, -⟩ := (β.frequently_outside.and_eventually near).exists
    grw [Δ.G_mono k.le, Δ.G_smul, e p]
    refine mul_le_mul_right ((sandwich h Δ Δ' d d' t l a₂ c₁ _).1 fun σ m => ?_) _
    rw [Δ'.G_move_left, ← Profile.comap_sharp]; exact Δ'.G_mono ((u _ (i m)).2.comap π).le
  · obtain ⟨P, l, -, p, -, k⟩ := (β.frequently_inside.and_eventually near).exists
    grw [← Δ.G_mono k.le, Δ.G_smul, e p]
    refine mul_le_mul_right ((sandwich h Δ Δ' d d' t l a₂ c₁ _).2 fun σ m => ?_) _
    rw [Δ'.G_move_left, ← Profile.comap_sharp]; exact Δ'.G_mono ((u _ (i m)).1.comap π).le

end

theorem G_eq (d : x.depth ≠ 0) (d' : y.depth ≠ 0) (P) :
    Δ.G P (down h.toAbove x) (down h.toAbove y) = ∫⁻ σ, .ofReal (P σ) ∂(φ.depth • (Δ'.green x y).map π) := by
  wlog c : VComplete E generalizing E
  · let j := (Completed.of E).int
    have := this (x := x.map j) (y := y.map j) (by simpa [j, Point.depth, NHom.depth_comp] using d) (by simpa [j, Point.depth, NHom.depth_comp] using d')
      inferInstance
    rw [Δ'.green_map j (by simp [j]) (by simp [j])] at this
    simpa [j] using (Δ.G_map (x := down h.toAbove x) (y := down h.toAbove y) j (by simp [j]) (by simp [j])).symm.trans this
  have k (P : Profile D) : ∫⁻ σ, .ofReal (P σ) ∂(φ.depth • (Δ'.green x y).map π) = φ.depth * Δ'.G (P.comap π) x y := by
    rw [lintegral_smul_measure, lintegral_map (by fun_prop) π.measurable]; rfl
  by_cases t : y.depth = ∞
  · rw [k, Δ'.G_origin_right t, Δ.G_origin_right (by rw [depth_down, t, ENNReal.top_mul h.depth_ne_zero]), depth_down, P.mass_comap h.surjective]; ring
  refine le_antisymm (lintegral_le_of_inside fun A l => ?_) (lintegral_le_of_inside fun A l => ?_) <;> rw [k]
  exacts [(G_le h Δ Δ' d d' t l).1, (G_le h Δ Δ' d d' t l).2]

include h in
theorem green_down {x y : Point e} {x' y' : Point e'} (p : ∀ a, x' (φ a) = x a) (q : ∀ a, y' (φ a) = y a) :
    Δ.green x y = φ.depth • (Δ'.green x' y').map π := by
  obtain rfl : e'.comp (forth h.toAbove) = e := NHom.ext fun a => by simpa [map_const h.toAbove] using p (𝒪.ofConst F a)
  obtain rfl : down h.toAbove x' = x := Point.ext p
  obtain rfl : down h.toAbove y' = y := Point.ext q
  by_cases! d : x'.depth = 0 ∨ y'.depth = 0
  · rw [Δ'.green_of_depth d, Δ.green_of_depth (by simpa only [depth_down, mul_eq_zero, h.depth_ne_zero, or_false])]; simp
  refine green_eq Δ (down_ne_zero _ d.2) (h.surjective.forall.2 fun σ o => ?_) (G_eq h Δ Δ' d.1 d.2)
  rw [← down_move] at o
  obtain ⟨τ, n, o⟩ := Δ'.exists_move h (x := x') (y := S'.move σ y') (by simpa using d.2) fun a => congr($o a)
  rw [Measure.smul_apply, Measure.map_apply π.measurable (.singleton _),
    measure_mono_top (by simp [n]) (Δ'.green_pole d.2 (o.trans (S'.move_move ..)))]
  exact ENNReal.mul_top h.depth_ne_zero

end Change

namespace Disc
open Change

theorem greenPt_eq (Δ Δ' : Disc S) : Δ.greenPt = Δ'.greenPt := funext fun p => by
  have h : S.IsQuot S (.id _) (.id D) := ⟨⟨by simp, by simp, by simp, surjective_id, by simp⟩, fun _ => ⟨_, rfl⟩⟩
  have := green_down h.nearQuot Δ Δ' (x := (ConfigurationRing.var F 0).map p.hom) (y := (ConfigurationRing.var F 1).map p.hom) (fun _ => rfl) fun _ => rfl
  simpa [PreDisc.green, show ((ConfigurationRing.var F 0).map p.hom).pair ((ConfigurationRing.var F 1).map p.hom) = p.hom from ConfigurationRing.hom_ext (by simp) (by simp),
    show ⇑(ScaledHom.id D) = id from rfl] using this

theorem nonempty_comp (Δ : Disc S) (h : IsOpenEmbedding π) : Nonempty (Disc (S.comp π h.injective)) := ⟨Change.sub Δ h⟩

set_option linter.unusedVariables false

theorem green_comp (Δ : Disc S) (h : IsOpenEmbedding π) {S' : Scaling F D'} (k : ∀ σ, S' σ = S (π σ)) (Δ' : Disc S') {x y : Point e}
    (d : x.depth ≠ ∞ ∨ y.depth ≠ ∞) : Δ'.green x y = (π.index : ℝ≥0∞) • (Δ.green x y).comap π := by
  obtain rfl : S' = S.comp π h.injective := by cases S'; congr; exact funext k
  rw [← green_sub Δ h, PreDisc.green, greenPt_eq Δ' (Change.sub Δ h)]; rfl

theorem green_covers (Δ : Disc S) (Δ' : Disc S') (h : S'.NearQuot S φ π) {x y : Point e} {x' y' : Point e'} (p : ∀ a, x' (φ a) = x a)
    (q : ∀ a, y' (φ a) = y a) (d : x.depth ≠ ∞ ∨ y.depth ≠ ∞) : Δ.green x y = φ.depth • (Δ'.green x' y').map π := green_down h Δ Δ' p q

theorem crossing_covers (Δ : Disc S) (Δ' : Disc S') (h : S'.NearQuot S φ π) : Δ.crossing = (Δ'.crossing.map π).restrict {1}ᶜ := by
  have := green_down h Δ Δ' (x := (Point.id F).map φ) (y := (Point.id F).map φ) (x' := .id F') (y' := .id F') (fun _ => rfl) fun _ => rfl
  rw [Δ.green_map φ h.depth_ne_zero h.depth_ne_top] at this
  apply_fun (φ.depth⁻¹ • ·) at this
  simp only [smul_smul, ENNReal.inv_mul_cancel h.depth_ne_zero h.depth_ne_top, one_smul] at this
  simp only [PreDisc.crossing, this, Measure.restrict_map π.measurable (MeasurableSet.singleton 1).compl]
  rw [Measure.restrict_restrict_of_subset (by simp)]

end Disc
end QuaternionForms
