import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.CoverHypotheses

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Whole
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Covers
open Grand.Variety (late)
open QuaternionForms (move)
open scoped Grand.Volume
variable {P : Type} [Divisors P] {d n N k K : ℕ} [NeZero d] {X : Summit.Model P d} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {c : Polytopes.Ready L n} (D : Data X c)

theorem eventually_rat {y : ℝ} (z : 0 < y) : ∀ᶠ x : ℚ in 𝓝[>] 0, (x : ℝ) ∈ Ioo 0 y :=
  (eventually_mem_nhdsWithin.mono fun _ => Rat.cast_pos.2).and (nhdsWithin_le_nhds ((Rat.continuous_coe_real.tendsto 0).eventually_lt_const (by simpa)))

variable (c) in
abbrev Key := ℚ × ℚ × (ℕ → c.M.X.F)

def stops (l a : ℚ) (𝓢 : Finset ℚ) : Finset ℚ := 𝓢.biUnion fun t => {t, l * t, l * (t + a)}

structure Opens (l a : ℚ) (𝓢 : Finset ℚ) (θ : ℝ) (F : Set (Middle.Ratio c.toSetup)) (G : Finset (Key c)) : Prop where
  rows : ∀ t ∈ 𝓢, (t, l * t, 1) ∈ G ∧ (l * t, l * (t + a), fun i => c.M.x (a • c.γ i)) ∈ G
  letters : ∀ p ∈ F, ∃ f : ℕ → c.M.X.F, ‖p.num - .mk late (move sharing <| f ·) * p.den‖ < θ ∧ (l * p.src, l * p.tgt, f) ∈ G

omit [NeZero d] in
theorem isKey_move {Q Z θ t J} {f : c.M.X.F} : IsKey X Q Z θ t (D.hosts.hom (move J f)) ↔ IsKey X Q Z θ t (D.hosts.hom f) := by
  obtain ⟨g, e⟩ : ∃ g : Laurent.Sym, move J f = g • f := ⟨_, rfl⟩
  rw [e, map_smul]; exact ⟨fun h => by simpa using h.copy g⁻¹, .copy g⟩

omit [NeZero d] in
set_option maxHeartbeats 800000 in
theorem exists_keys {l : ℚ} (long : (l : ℝ) ∈ Ioc 1 2) : ∀ᶠ j in atTop, ∀ ⦃Z⦄, Z ∈ D.bases → ∀ ⦃𝓢 a θ⦄, (∀ t ∈ 𝓢, 0 ≤ t) → 0 ≤ a → 0 < θ → ∀ᶠ w : ℚ in 𝓝[>] 0, ∀ ⦃F : Set (Middle.Ratio c.toSetup)⦄, F.Finite →
    (∀ p ∈ F, p.src ∈ 𝓢 ∧ p.tgt ∈ 𝓢 ∧ p.e ∈ Ioo 0 w ∧ 1 - w ≤ ‖p.den‖ ∧ p.IsShared) → ∃ G, Opens l a 𝓢 θ F G ∧ G.card ≤ 𝓢.card + 𝓢.card + F.ncard ∧
      ∀ g ∈ G, g.1 ∈ stops l a 𝓢 ∧ g.2.1 ∈ stops l a 𝓢 ∧ ∀ᶠ i in late, IsKey X (D.π (c.Θ.Q D.χ j)) Z θ (g.2.1 - g.1) (D.hosts.hom (g.2.2 i)) :=
  (D.eventually_key long).mono fun j key Z base 𝓢 a θ pos a0 θ0 => by
  classical
  filter_upwards [eventually_rat (half_pos θ0), (𝓢 ×ˢ 𝓢).eventually_all.2 fun t _ => eventually_imp_distrib_left.2 fun h : t.2 < t.1 => Ioo_mem_nhdsGT (sub_pos.2 h)]
    with w small gap F fin spec
  have := fin.fintype
  have one {t} := IsKey.one (X := X) (Z := Z) (t := t) (D.hosts.holds.nonneg j) θ0.le
  have rank (p : F) : 1 - θ / 2 < ‖p.1.den‖ := by linarith only [small.2, (spec p p.2).2.2.2.1]
  have mem {t} (m : t ∈ 𝓢) : t ∈ stops l a 𝓢 ∧ l * t ∈ stops l a 𝓢 ∧ l * (t + a) ∈ stops l a 𝓢 := by refine ⟨?_, ?_, ?_⟩ <;> exact Finset.mem_biUnion.2 ⟨t, m, by simp⟩
  choose f near using fun p : F => exists_letter (spec p p.2).2.2.2.2
  refine ⟨𝓢.image (fun t => (t, l * t, 1)) ∪ 𝓢.image (fun t => (l * t, l * (t + a), fun i => c.M.x (a • c.γ i))) ∪ .image (fun p : F => (l * p.1.src, l * p.1.tgt, f p)) .univ,
    ⟨fun t m => ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ m)), Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m))⟩,
      fun p m => ⟨_, (near ⟨p, m⟩).trans_lt (by linarith only [rank ⟨p, m⟩, θ0]), Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨p, m⟩ : F)))⟩⟩, ?_, ?_⟩
  · grw [Finset.card_union_le, Finset.card_union_le, Finset.card_image_le, Finset.card_image_le, Finset.card_image_le, Finset.card_univ, ← Nat.card_eq_fintype_card]; rfl
  simp only [Finset.forall_mem_union, Finset.forall_mem_image, Rat.cast_mul, ← mul_sub]
  refine ⟨⟨fun t m => ⟨(mem m).1, (mem m).2.1, .of_forall fun _ => (map_one D.hosts.hom).symm ▸ one (sub_nonneg.2 (le_mul_of_one_le_left (mod_cast pos t m) long.1.le))⟩,
    fun t m => ⟨(mem m).2.1, (mem m).2.2, key base ⟨t, t + a, 0, 1, c.toSetup.Θ a, Blur.ModuleRanks.Graded.one_mem _, by simpa using c.Θ_mem a0⟩ (le_add_of_nonneg_right a0)
      (by
        have : c.toSetup.Θ a = .mk late fun i => c.M.x (a • c.γ i) :=
          congrArg (UltraPower.mk late) (funext fun i => congrArg (fun y : Unit → ℚ => c.M.x (y () • c.γ i)) (Blur.True.approx_rat (fun _ => a) i))
        simp [this]) (by simpa) (by simpa)⟩⟩, fun p _ => ?_⟩
  obtain ⟨src, tgt, e, -⟩ := spec p p.2
  refine ⟨(mem src).2.1, (mem tgt).2.1, Eventually.mono ?_ fun _ => (isKey_move D (J := sharing)).1⟩
  obtain le | lt := le_or_gt p.1.src p.1.tgt
  · exact key base p le (near p) (rank p) ⟨mod_cast e.1.le, (Rat.cast_lt.2 e.2).trans small.2⟩
  have k := near p
  rw [Blur.ModuleRanks.Models.section_eq_zero p.1.mem.2 (by linarith only [e.2, (gap (_, _) (Finset.mk_mem_product src tgt) lt).2]), zero_sub, norm_neg] at k
  have sum := rank_frobenius (show c.R from .mk late (move sharing <| f p ·)) 1 p.1.den
  rw [mul_one, one_mul, OpField.norm_one] at sum
  refine ((UltraPower.tendsto_rank late (move sharing <| f p ·)).eventually_le_const (u := θ) (by linarith! only [k, sum, rank p])).mono fun i small => ?_
  obtain ⟨x, z, σ, m, -, -, big, -⟩ := one le_rfl
  exact ⟨x, z, σ, m, 0, zero_mem _, big, by rw [sub_zero]; exact (OpField.rank_mul_le_left ..).trans (by simpa using small)⟩

variable {D} {H : (convex P).Convex} [Variety.Consts (Middle.Legs c.toSetup) X.self.Fn] {far : Bool} {E : Middle.Scene c.toSetup X N far} {b : Numbers} {T a : ℚ} {𝓣 𝓢 : Finset ℚ}
  {ε θ x ξ δ δ' Λ : ℝ} {p : PolarisationData D H} {A : Covers.Setting E H b T k 𝓣 ε} {S : E.I × ℕ → ℝ}

theorem IsRun.isLinked (h : IsRun p A S) (close : A.IsClose h.window D.unit K δ' x ξ) (flat : ∀ j, Fine.IsPlateau E.T.𝒰 (A.cover h.window j) K Λ δ' δ' 0 a x) (a0 : 0 ≤ a)
    (ε0 : 0 ≤ ε) (mem : θ ∈ Ioc 0 b.T) (one : 1 ≤ A.stretch) (stretch : (A.stretch - 1 : ℝ) * K ≤ ξ) (small : N * (2 * δ' + b.defect d θ ε + ε + 11 * b.η) ≤ δ)
    (rows : ∀ t ∈ 𝓢, δ' + b.T ≤ t ∧ (t + a : ℝ) ≤ K - 1) {F G} (opens : Opens A.stretch a 𝓢 θ F G)
    (keeps : ∀ g ∈ G, A.Keeps θ g.1 g.2.1 fun i => D.hosts.hom (move sharing (g.2.2 i))) (γ) : (A.input γ).IsLinked a F 𝓢 δ := by
  have fix {f : c.M.X.F} (k : ∀ g : Laurent.Sym, g • f = f) : move sharing f = f := k _
  have eq (f) : X.self.embed (D.hosts.hom f) = E.f f := congr($(h.scene.2) f).symm
  refine close.isLinked flat le_rfl a0 (by linarith only [close.low, b.mem.1]) ε0 mem one stretch (f := fun i => D.hosts.hom (move sharing (c.M.x (a • c.γ i))))
    (fun i => by rw [fix (c.M.cone.scalar _).fixed, eq]) γ small (fun t m => ⟨h.x ▸ (rows t m).1, (rows t m).2, ?_, keeps _ (opens.rows t m).2⟩) fun p m => ?_
  · simpa only [Pi.one_apply, fix smul_one, map_one] using! keeps _ (opens.rows t m).1
  obtain ⟨f, near, m⟩ := opens.letters p m
  refine ⟨_, lt_of_eq_of_lt (.trans (congrArg _ ?_) (show ‖UltraPower.map late E.f _‖ = ‖_‖ from Variety.norm_hom (UltraPower.map late E.f).toRingHom _)) near, keeps _ m⟩
  simp only [eq]; rw [map_sub, map_mul, UltraPower.map_mk]

end FormsAsCovers.Summit.Robustness.Whole
