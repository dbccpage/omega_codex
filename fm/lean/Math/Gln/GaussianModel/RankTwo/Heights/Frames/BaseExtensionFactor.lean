import Gln.GaussianModel.RankTwo.Heights.Frames.GaussBalancedLattice
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Main

namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Points Set

namespace Space
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {v : Weight P} {m : P → ℝ} {e c r : ℝ} {T : Set Site} {N F : Space K P}

theorem HasExponent.exists_off (h : N.HasExponent v m e) (n : N.Valid) (c : T.Countable) :
    ∃ D : Space K P, D.Valid ∧ Disjoint T D.sites ∧ D.toSample₂ = N.toSample₂ ∧ D.HasExponent v m e := by
  obtain ⟨g, d⟩ := Site.exists_disjoint n.countable c
  obtain ⟨I, i, w, o, s, k⟩ := h
  have := n.hasLim
  have l : ValuedField.lat (perm g N.source) = move g N.lat := by simp
  refine ⟨⟨g '' N.sites, perm g N.source, fun z => perm g (N.kernel z), N.rank⟩,
    ⟨n.countable.image g, On.image n.source_on g, fun z => On.image (n.kernel_on z) g, by simpa using n.rank_eq, n.rank_pos⟩, d, by simp [toSample₂],
    move g I, l.ge.trans' ((move g).mono i), (Within.of_le l.le).trans (w.move g), Lies.image o g, ?_, ?_⟩
  · simpa only [share, vanish, lat, l, ← v.lenShare_move g _ I, move_vanish] using s
  · simpa only [lat, l, ← move_twist, ← move_sub, ← Hom.map_sup, len_move] using k

theorem hasExponent_one {θ : ℝ} (p : ∀ _ : P, 0 ≤ θ) (l : 0 ≤ e) : (1 : Space K P).HasExponent v (fun _ => θ) e := by
  refine ⟨twist (max θ 0) (1 : Space K P).lat, twist_le _ (by simp), by within, by simp, ?_, ?_⟩
  · rwa [share, v.lenShare_eq_zero fun _ => twist_le_vanish (by simp), zero_div]
  · refine le_of_eq_of_le (b := v fun _ => 0) (congrArg v (funext fun z => ?_)) (by simpa)
    rw [max_eq_left (p z)]; exact len_of_le le_sup_left

theorem exists_descends {α : Type} [Finite α] {N : α → Space K P} {J : α → K.Mod Unit} (f : F.Valid) (n : ∀ k, (N k).Valid) (t : T.Countable)
    (d : Disjoint T F.sites) (s : ∀ k, (N k).sites ⊆ T) (w : ∀ k, (N k * F).lat ≲ J k) (o : ∀ k, Lies (N k * F).sites (J k)) (lo : 0 < r) (hi : r ≤ rk F.source)
    (p : 0 < c) : ∃ Γ ≤ F.source, On Tᶜ Γ ∧ rk Γ = r ∧ ∀ k v m e, (∀ τ > 0, ∀ Y, IsHallMin F.sites F.lat ((1 - τ) * r) (N k).lat (J k) Y →
      τ * (N k).share v m Y ≤ (N k * F).share v m (J k) + e) → (N k).Descends F Γ v m (J k) e c := by
  have pen (k) := isPencil (n k) f (d.mono_left (s k)) (w k)
  obtain ⟨ε, small, e, -⟩ := ((eventually_all.2 fun k => eventually_small (r * (c * (N k).rank)) (mul_pos lo (mul_pos p (n k).rank_pos))).and (eventually_small 1)).exists
  obtain ⟨G, Q, g, _, hall⟩ := exists_hall_family (fun k => (pen k).within) f.countable t (r := r) (by simpa) e f.lies fun k => (pen k).off
  have le : span G ≤ F.source := by simpa using span.mono g.le
  have eq : ValuedField.lat (span G) = G := Eq.trans (by have := sub.mono le; simp only [lat, ValuedField.lat]; order) g.saturated
  have := g.on_sites; have := f.lies
  refine ⟨span G, le, by sites, g.rk_eq, fun k v m e h τ ⟨t₀, t₁⟩ => ?_⟩
  have := sub_pos.2 t₁; have := (n k).lies; have := s k
  obtain ⟨Y, y⟩ := (pen k).exists_isHallMin ((1 - τ) * r)
  have a : Lies (N k).sites Y := y.lies (n k).lies (union_comm .. ▸ o k)
  have := y.within; have i := y.le; have := (pen k).within; have := y.isPencil.within
  refine ⟨Y, i, a, fun I i o l => le_of_len (by within) ?_, h τ t₀ Y y, ?_⟩
  · exact nonpos_of_mul_nonpos_right ((y.mul_len_le i (by sites)).trans_eq (len_of_le (le_sup_of_le_right ((mul_comm _ I).trans_le l)))) (by positivity)
  · rw [eq, g.rk_eq, mul_comm _ G, mul_comm Y, mul_eq_smul, mul_eq_smul]
    have l₁ : G • Y ≤ G • (N k).lat := smul_le_right i
    have l₂ : G • (N k).lat ≤ F.lat • (N k).lat := smul_le_left g.le
    have l₃ : G • (N k).lat ≲ G • Y := (Within.refl G).smul y.within
    have h₁ := len_split (J k) l₁
    rw [len_smul_right G (N k).lat Y, ← eq, fibreRank_lat, g.rk_eq, eq] at h₁
    linarith [len_eq_of_le_left l₁ (J k), len_mono_left (smul_le_left (Y := Y) g.le) (J k), (hall k).2.2, (small k).2,
      (pen k).le_hallLen (r := r) fun Z i w o => (y.eq.trans_le ((pen k).hallLen_le ((1 - τ) * r) i w o)).trans
        (by linarith [mul_nonneg (mul_pos t₀ lo).le (len_nonneg (N k).lat Z)])]

end Space

namespace Legs
variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}

open Classical Pointwise in
theorem HasFrames.hasSpectators (F : 𝓛.HasFrames) (base : 𝓛.HasBases) (sees : 𝓛.SeesPoints) (huge : ∀ z ≤ 1 / 8, Tendsto Prod.snd (bases S j z) atTop) :
    𝓛.HasSpectators := by
  intro H p ε ε0
  obtain ⟨ξ, ⟨x, x₁⟩, -, x₂⟩ := ((eventually_small 1).and (eventually_small (ε / 7 / H))).exists
  rw [le_div_iff₀ p] at x₂
  obtain ⟨τ, ⟨t0, t₁⟩, -, t₂⟩ := ((eventually_small (ε / 8)).and (eventually_small ((ξ / 6) ^ 2 / 13))).exists
  have t₃ : 13 * τ ≤ ξ := by nlinarith
  obtain ⟨A, a, big⟩ : ∃ A > 0, τ * A = 2 * H + 5 := ⟨(2 * H + 5) / τ, by positivity, by field_simp⟩
  have fin : 𝓛.means.Finite := by simp [Huge.means]
  filter_upwards [F.of_stable sees p t0 (by linarith), eventually_small 1] with σ h ⟨q, σ₁⟩
  filter_upwards [h, eventually_small τ] with ζ h ⟨ζ0, ζ₁⟩
  filter_upwards [eventually_small ζ] with δ ⟨_, δ₁⟩ s s' t P P' deg
  obtain ⟨z, h, st, z0, -⟩ := (h.and ((fin.eventually_all.2 fun v m => F.exists_stable sees m p t0 (by linarith) a).and (eventually_small 1))).exists
  obtain ⟨y, y0, ne⟩ := base z z0 z z0
  have key (v) (mem : v ∈ 𝓛.means) : ∀ᶠ O in bases S j ζ, ∀ᶠ O' in bases S j ζ, 𝓛.Likely (2 * τ + 2 * τ) fun u => ∀ M M', 𝓛.IsBaseOn u σ ζ s O M →
      𝓛.IsBaseOn u σ ζ s' O' M' → ∀ Z ∈ t, ∀ X, 𝓛.Holds u Z X → Disjoint X.sites M.sites → Disjoint (X * M).sites M'.sites → ∀ m e, (∀ z, m z ∈ Icc 0 H) →
      (∃ Z ∈ insert 1 t, ∃ D, 𝓛.Holds u Z D ∧ D.HasExponent v m e) → ∀ J ≤ (X * M * M').lat, Lies (X * M * M').sites J → ∀ τ > 0, ∀ Y,
      IsHallMin M'.sites M'.lat ((1 - τ) * (O'.2 / O.2 * M'.rank)) (X * M).lat J Y → τ * (X * M).share v m Y ≤ (X * M * M').share v m J + (3 * e + ε) := by
    obtain ⟨B, C, d, c, st⟩ := st v mem y y0 ne
    have h {s} (P : Plain ζ δ (fun _ => σ) s) := h y y0 ne s (P.mono le_rfl δ₁) v mem B C _ (by positivity) d.over c st
    have d := (P.degrees.mul P'.degrees).mul d
    filter_upwards [h P, Heights.eventually_isUpperBaseAt (insert 1 t * t * {prod S j s * prod S j s' * B})] with O k l
    filter_upwards [h P', Heights.eventually_isUpperBaseAt ∅] with O' k' l'
    refine (k.and k').mono fun u ⟨k, k'⟩ M M' b b' Z i X n d₁ d₂ m e bdd ⟨Z', i', D₀, n₀, exp⟩ J le o τ' _ Y y => ?_
    have := l.pos; have := l'.pos
    have pl := 𝓛.isLattice_plain u
    have N := n.mul b.toHolds d₁
    have count := (N.mul b'.toHolds d₂).valid.countable
    obtain ⟨C', c, d₃, near⟩ := (((pl s).mul (pl s')).mul (c u)).exists_holds d.over count
    obtain ⟨D, w, d₄, eq, exp⟩ := exp.exists_off n₀.valid (count.union c.valid.countable)
    have n' : 𝓛.Holds u Z' D := ⟨w, eq ▸ n₀.lattice⟩
    simp only [Space.mul_sites, disjoint_union_left] at d₃ d₄
    have k : (M.toSample₂ * C'.toSample₂).BalancedAt v H (13 * τ) (A ^ 2 * O.2) :=
      ((near v mem).mul_left _).balancedAt (by convert (pl s').balancedAt (k M b) mem using 1; ac_rfl)
    have k' : (M'.toSample₂ * C'.toSample₂).BalancedAt v H (13 * τ) (A ^ 2 * O'.2) :=
      ((near v mem).mul_left _).balancedAt (by convert (pl s).balancedAt (k' M' b') mem using 1; ac_rfl)
    have e₁ : Disjoint (X * M).sites C'.sites := by simp [d₃]
    have e₂ : Disjoint D.sites (X * M * C').sites := .symm (by simp [d₄])
    have NC := N.mul c e₁
    have k : (X * M * C').toSample₂.BalancedAt v H (13 * τ) (A ^ 2 * O.2) := by
      rw [Space.toSample_mul N.valid c.valid e₁, Space.toSample_mul n.valid b.valid d₁, mul_rotate]; exact n.lattice.balancedAt k mem
    have all : 𝓛.Holds u (O.1 * (Z' * Z * (prod S j s * prod S j s' * B))) (D * (X * M * C')) := by convert n'.mul NC e₂ using 1; ac_rfl
    have deg' : Degrees S j (fun _ => H) Z' := by obtain rfl | i := Finset.mem_insert.1 i'; exacts [Degrees.one.mono fun _ => p.le, deg _ i]
    obtain ⟨R, -, r⟩ := (l.fits (e := 13 * τ) (θ := H) (μ := A ^ 2) (ξ := ξ) (Finset.mul_mem_mul (Finset.mul_mem_mul i' i) (Finset.mem_singleton_self _)) ((deg'.mul (deg _ i)).mul d)
      ((mul_self_le_mul_self (b := (1 + 2 * τ) * A) (by positivity) (by linarith)).trans (by rw [← sq, mul_pow]; gcongr; nlinarith)) all.lattice mem
      (by rw [Space.toSample_mul w NC.valid e₂, mul_comm D.toSample₂]; exact n'.lattice.balancedAt k mem) (by linarith) (by linarith) x₁).exists_isRel all
    have := Huge.isMean_of_mem mem
    have sparse := exp.sparse w NC.valid e₂ (r v mem) (k.mono le_rfl t₃) bdd
    rw [mul_comm D, mul_assoc (X * M)] at sparse
    refine (sparse.share_le (η := ξ) (ρ := O'.2 / O.2) N.valid b'.valid (c.valid.mul w d₄.2) d₂ (by simp [d₃, d₄]) bdd le o ?_ (τ := τ') (Y := Y) (by rwa [mul_assoc (1 - τ')])).trans (by linarith)
    rw [Space.toSample_mul b'.valid (c.valid.mul w d₄.2) (by simp [d₃, d₄]), Space.toSample_mul c.valid w d₄.2, ← mul_assoc M'.toSample₂]
    convert (n'.lattice.balancedAt k' mem).mono le_rfl t₃ using 1; field_simp
  filter_upwards [key _ Huge.w_mem, key _ Huge.γ_mem, Heights.eventually_isUpperBaseAt ∅, (huge ζ (by linarith)).eventually_ge_atTop ((1 - ζ) * σ ^ 2 * (1 / 2) ^ s'.card)⁻¹]
    with O k k' l large
  filter_upwards [k, k', Heights.eventually_isUpperBaseAt ∅] with O' k k' l'
  refine ((k.and k').of_le (by linarith)).mono fun u ⟨k, k'⟩ M M' b b' T c i d α _ X J n o => ?_
  have := l.pos; have := l'.pos; have r := b'.valid.rank_pos
  have d₁ (a) : Disjoint (X a).sites M.sites := (subset_sdiff.1 (n a).2).2
  have s (a) : (X a * M).sites ⊆ T := union_subset (subset_sdiff.1 (n a).2).1 i
  choose Z mem n using fun a => (n a).1
  have hi : O'.2 / O.2 * M'.rank ≤ rk M'.source := by
    have := b'.valid.hasLim
    have k := (b'.balanced one_pos (by simpa)).trans ((Samp.hullAt_le_hull ..).trans (Samp.hull_le_size ..))
    simp [Samp.rank_mul', b'.valid.rank_toSample] at k
    rw [Space.toSample₂, Samp.size_sampled] at k
    rw [inv_le_comm₀ (mul_pos (mul_pos (by linarith) (by positivity)) (by positivity)) l.pos, one_div, inv_pow] at large
    linear_combination k + O'.2 * M'.rank * large
  obtain ⟨Γ, le, off, eq, h⟩ := Space.exists_descends (c := ε * O.2) b'.valid (fun a => (n a).valid.mul b.valid (d₁ a)) c d s (fun a => ⟨H, (o a).1.1⟩)
    (fun a => (o a).2) (by positivity) hi (by positivity)
  refine ⟨Γ, le, off, by rw [eq]; field_simp, fun a v m e test bdd => h a v m _ ?_⟩
  obtain ⟨rfl, ⟨θ, rfl⟩, e0⟩ | ⟨rfl, Z', i, exp⟩ := test
  · exact k' M M' b b' _ (mem a) _ (n a) (d₁ a) (d.mono_left (s a)) _ e bdd ⟨1, by simp, 1, .one, Space.hasExponent_one (fun z => (bdd z).1) e0⟩ _ (o a).1.2 (o a).2
  · exact k M M' b b' _ (mem a) _ (n a) (d₁ a) (d.mono_left (s a)) _ e bdd ⟨Z', by simp [i], exp⟩ _ (o a).1.2 (o a).2

end RankTwoForms.Heights.Legs
