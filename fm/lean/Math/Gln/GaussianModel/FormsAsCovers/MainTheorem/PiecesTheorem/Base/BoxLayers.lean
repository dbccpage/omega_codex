import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.GraphPoints
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Rules GaussianFoundations.Laurent Lin.Sub Filter Topology MeasureTheory Legs Period.Pieces
open Grand.Volume (Exact)
open GaussianFoundations.TestsBoundedBy (exists_move_eq)
variable {L Ω : Lin} [World L] [Sheaves L] [Places L] {Z : GaussianFoundations.Flow} {c : GaussianFoundations.Curve L Z} {ι κ : Type} [Finite ι] [Finite κ] {φ χ : Z → ℝ} {S : Set Site}
  [RegularDivisors L] [MovingDivisors c] [Graphs c] [Tensor Ω] [Complete Ω]

theorem exists_perm_on (j : Site ↪ Site) (c : S.Countable) : ∃ g : Equiv.Perm Site, ∀ s ∈ S, g s = j s := Site.exists_extend c j.injective.injOn

theorem integrable_profile (p : IsProfile φ) {f : Z → ℝ} (c : Continuous f) : Integrable fun σ => φ σ * f σ :=
  (p.2.integrableOn.mul_continuousOn c.continuousOn p.3).integrable_of_forall_notMem_eq_zero fun σ n => by simp [image_eq_zero_of_notMem_tsupport n]

omit [Complete Ω] in
theorem on_move (j : Site ↪ Site) {X : Ω.Sub ι} (o : On S X) : On (j '' S) (TestsBoundedBy.move j X) := by
  obtain ⟨T, l, c, e⟩ := o
  obtain ⟨g, h⟩ := exists_perm_on j c
  have o : On T X := ⟨T, le_rfl, c, e⟩
  exact TestsBoundedBy.move_eq o h ▸ On.mono (on_image_perm.2 o) ((Set.image_congr h).trans_le (Set.image_mono l))

omit [Complete Ω] in
theorem map_move {A : Lin} [Tensor A] (σ : SitedFieldEmbedding A Ω) (j : Site ↪ Site) (X : A.Sub ι) : σ (TestsBoundedBy.move j X) = TestsBoundedBy.move j (σ X) := by
  obtain ⟨S, c, o⟩ := exists_on X
  obtain ⟨g, h⟩ := exists_perm_on j c
  simp [TestsBoundedBy.move_eq o h, TestsBoundedBy.move_eq (σ.on o) h]

variable (c) in
structure BandWithDisjointSites extends Band c where
  j : Site ↪ Site
  off : .range j ⊆ toFrame.sitesᶜ

namespace BandWithDisjointSites
variable (b : BandWithDisjointSites c) {Y : (funs c).lin.Sub ι}
local notation "𝔸" => funs c

theorem isOff (Y : (𝔸).lin.Sub ι) : Off b.toFrame ((𝔸).incl (TestsBoundedBy.move b.j Y)) :=
  let ⟨_, _, o⟩ := exists_on Y; ⟨(𝔸).incl_mem _, (𝔸).incl.on (On.mono (on_move b.j o) ((Set.image_subset_range ..).trans b.off))⟩

theorem exists_jet : ∃ e : Emb (𝔸).lin (𝔸).lin, ∀ {ι : Type} [Finite ι] (Y : (𝔸).lin.Sub ι), (𝔸).incl (e Y) = b.jets ((𝔸).incl (TestsBoundedBy.move b.j Y)) := by
  choose e h using fun (ι : Type) [Finite ι] (Y : (𝔸).lin.Sub ι) => (𝔸).exists_incl (alg_jets b.toBand (b.isOff Y))
  have m {ι : Type} [Finite ι] (Y : (𝔸).lin.Sub ι) := b.closure_good (b.isOff Y)
  refine ⟨⟨.mk' (e _) ?_ ?_ ?_, fun Y => ((𝔸).incl.rk_eq (e _ Y)).symm.trans (by simp [h, m])⟩, h _⟩ <;> intros <;> exact (𝔸).incl.eq_iff.1 (by simp [h, m])

def jet : Emb (𝔸).lin (𝔸).lin := b.exists_jet.choose

@[simp] theorem incl_jet (Y : (𝔸).lin.Sub ι) : (𝔸).incl (b.jet Y) = b.jets ((𝔸).incl (TestsBoundedBy.move b.j Y)) := b.exists_jet.choose_spec Y

variable [PurePlaces c] [GraphHeights c] [GraphBoxes c] (D : Doubled Ω c)

def ideal (φ : Z → ℝ) : (𝔸).lin.Sub Unit := (𝔸).toLin (b.K φ)

@[simp] theorem incl_ideal (φ) : (𝔸).incl (b.ideal φ) = b.K φ := (𝔸).incl_toLin (b.factor.alg_K φ)

theorem on_ideal (φ) : On b.sites (b.ideal φ) := (𝔸).incl.on_iff.1 (b.incl_ideal φ ▸ b.factor.on_K φ)

abbrev place : D.plane.Place where
  slow := (D.leg false).toEmb.comp b.jet
  fast := TestsBoundedBy.move b.j
  j := b.j
  on_fast := on_move b.j
  on_slow {_ _ X _} o := (D.leg false).on <| (𝔸).incl.on_iff.1 <| (b.incl_jet X).symm ▸ On.mono (on_jets _ (b.isOff _) ((𝔸).incl.on (on_move b.j o)))
    (Set.union_subset (Set.subset_compl_comm.1 ((Set.image_subset_range ..).trans b.off)) (Set.image_compl_subset b.j.injective))
  const {_ _ X} k := by
    have m : scalars c (TestsBoundedBy.move b.j X) := by obtain ⟨g, e⟩ := exists_move_eq b.j X; simpa [e] using k
    exact (map_move ..).symm.trans ((D.const m).2.symm.trans (congrArg (D.leg false ·) ((𝔸).incl.eq_iff.1 ((b.incl_jet X).trans (b.jets_const m (b.isOff X).2)).symm)))

variable (ι) in
def part (φ : Z → ℝ) : Ω.Sub ι := (D.leg false (b.ideal φ)).pow ι

theorem indep (X : Ω.Sub ι) (φ) : Indep (TestsBoundedBy.move b.j X) (D.leg false (b.ideal φ)) :=
  let ⟨_, _, o⟩ := exists_on X; (On.indep_compl ((D.leg false).on (b.on_ideal φ)) (On.mono (on_move b.j o) ((Set.image_subset_range ..).trans b.off))).symm

theorem rk_ideal (p : IsProfile φ) (l : φ ≤ b.ψ) : b.k * rk (D.leg false (b.ideal φ)) = b.k - mass φ := by rw [Emb.rk_eq, ← (𝔸).incl.rk_eq, incl_ideal, b.rk_K p l]

theorem ideal_anti (p : IsProfile φ) (q : IsProfile χ) (l : φ ≤ χ) : D.leg false (b.ideal χ) ≤ D.leg false (b.ideal φ) :=
  (D.leg false).mono ((𝔸).incl.le_iff.1 (by simpa only [incl_ideal] using b.K_anti p q l))

@[simp] theorem ideal_zero : b.ideal 0 = ⊤ := (𝔸).incl.eq_iff.1 (by rw [incl_ideal]; simp)
@[simp] theorem ideal_whole : b.ideal b.ψ = ⊥ := (𝔸).incl.eq_iff.1 (by rw [incl_ideal]; simp)

theorem rk_layer_le (Y : (𝔸).lin.Sub ι) {C J : Ω.Sub ι} (p : IsProfile φ) (q : IsProfile χ) (l : φ ≤ χ) (k : χ ≤ b.ψ) (slow : J ≤ D.leg false (b.jet Y))
    (fast : J ≤ TestsBoundedBy.move b.j C ⊔ b.part ι D χ) :
    b.k * rk (J ⊓ b.part ι D φ) + ∫ σ, φ σ * rk (D.leg false (translate c σ Y) ⊓ C) ≤ b.k * rk (J ⊓ b.part ι D χ) + ∫ σ, χ σ * rk (D.leg false (translate c σ Y) ⊓ C) := by
  let ρ (σ) := rk (D.leg false (translate c σ Y) ⊓ C)
  have co : Continuous ρ := by fun_prop
  have int {φ} (p : IsProfile φ) := integrable_profile p co
  refine le_of_steps p q (.range_mono _ k (b.continuous.bddAbove_range_of_hasCompactSupport b.profile.3)) l (fun φ => b.k * rk (J ⊓ b.part ι D φ) + ∫ σ, φ σ * ρ σ) fun γ g => ?_
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt g (b.k + 1)
  obtain ⟨δ, d, near⟩ := b.near_jets (b.isOff Y) ε e
  obtain ⟨η, z, close⟩ := Metric.mem_uniformity_dist.1 (b.profile.3.isCompact.uniformContinuousAt_of_continuousAt ρ (fun _ _ => co.continuousAt) (Metric.dist_mem_uniformity e))
  refine ⟨_, lt_min d (half_pos z), fun σ α β s => ?_⟩
  have le := b.ideal_anti D s.left s.right s.left_le
  have a : exc (D.leg false (b.jet Y) ⊓ b.part ι D α) (TestsBoundedBy.move b.j (D.leg false (translate c σ Y)) ⊔ b.part ι D β) ≤ ε * mass (β - α) := by
    simp only [part, ← map_move, ← Lax.map_pow, ← Hom.map_inf, ← Hom.map_sup, Emb.excess_hom_eq]
    rw [← (𝔸).incl.excess_hom_eq]
    simpa only [Hom.map_inf, Hom.map_sup, Lax.map_pow, incl_jet, incl_ideal, incl_translate] using near (Layer.mono { s.toLayer with le := s.le.trans k } (min_le_left ..))
  replace a : exc (J ⊓ b.part ι D α) ((b.part ι D β ⊔ TestsBoundedBy.move b.j (D.leg false (translate c σ Y) ⊓ C)) ⊓ b.part ι D α) ≤ ε * mass (β - α) := by
    rw [sup_comm, Hom.map_inf, part.eq_1 _ _ _ β, inf_sup_pow (b.indep D ..) (b.indep D ..)]
    grw [excess_inf_le₂, excess_eq_zero₂.2 inf_le_right, excess_inf_le₂,
      excess_eq_zero₂.2 (inf_le_left.trans (fast.trans (sup_le_sup_left (Lin.Sub.pow_mono (b.ideal_anti D s.right q s.le)) _))), add_zero, add_zero, slow]
    exact a
  have v := excess_triangle₄ (J ⊓ b.part ι D α) ((b.part ι D β ⊔ TestsBoundedBy.move b.j (D.leg false (translate c σ Y) ⊓ C)) ⊓ b.part ι D α) (b.part ι D β)
  grw [a] at v; unfold part at v ⊢
  rw [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_of_le_right (Lin.Sub.pow_mono (κ := ι) le), sup_inf_assoc_of_le _ (Lin.Sub.pow_mono le), excess_of_ge₂ le_sup_left,
    rk_layer_pow (b.indep D ..) (b.indep D ..) le, rk_pow, (TestsBoundedBy.move b.j).rk_eq] at v
  have w : mass (β - α) * (ρ σ - ε) ≤ (∫ z, β z * ρ z) - ∫ z, α z * ρ z := by
    rw [← integral_sub (int s.right) (int s.left), mass, ← integral_mul_const]; simp only [← sub_mul]
    refine integral_mono (s.thin.1.2.mul_const _) (int s.thin.1) fun u => ?_
    obtain e | n := eq_or_ne (β u - α u) 0
    · simp [e]
    exact mul_le_mul_of_nonneg_left (by linarith [((abs_lt (a := ρ σ - ρ u) (b := ε)).1 (close (a := σ) (b := u) (by grw [dist_comm, s.thin.3 n, min_le_right]; linarith)
      (subset_tsupport _ (((p.1 σ).trans_lt s.lt).trans_le (k σ)).ne'))).2]) (s.thin.1.1 u)
  have x := b.rk_ideal D s.left (s.le'.trans k); have y := b.rk_ideal D s.right (s.le.trans k); have z := mass_nonneg s.thin.1
  linear_combination (b.k : ℝ) * v + w + ρ σ * (x - y - mass_sub s.right s.left) + mass (β - α) * small.le

theorem integral_le (p : IsProfile φ) {f g h : Z → ℝ} {e : ℝ} (x : Continuous f) (y : Continuous g) (z : Continuous h) (l : ∀ σ, f σ + g σ ≤ h σ + e) :
    (∫ σ, φ σ * f σ) + ∫ σ, φ σ * g σ ≤ (∫ σ, φ σ * h σ) + mass φ * e := by
  have int := @integrable_profile _ _ p
  rw [mass, ← integral_mul_const, ← integral_add (int x) (int y), ← integral_add (int z) (int continuous_const)]
  simp only [← mul_add]
  exact integral_mono (int (x.add y)) (int (by fun_prop)) fun σ => mul_le_mul_of_nonneg_left (l σ) (p.1 σ)

theorem isNear : D.plane.IsNear (b.place D) := fun ι _ Y C θ _ h => by
  have a := b.rk_layer_le D Y (C := C) IsOpenProfile.zero.profile b.profile b.profile.1 le_rfl inf_le_right (le_sup_of_le_left inf_le_left)
  have i := integral_le b.profile (f := fun σ => rk (D.leg false (translate c σ Y) ⊓ C)) (e := rk C - θ) (by fun_prop) continuous_zero continuous_zero fun σ => by
    have := h σ; rw [excess_eq_rank_sub_rank_inf₂, inf_comm] at this; dsimp at this ⊢; linarith
  simp [part, b.mass_eq] at a i
  change θ ≤ exc (TestsBoundedBy.move b.j C) (D.leg false (b.jet Y))
  rw [excess_eq_rank_sub_rank_inf₂, Emb.rk_eq]; exact le_of_mul_le_mul_left (by linarith) b.pos

variable [Products Ω] [Exact D.k]

def val : Spec Ω Ω := ((b.isNear D).exists_extends D.packs).choose

theorem extends_val : (b.place D).Extends (b.val D) := ((b.isNear D).exists_extends D.packs).choose_spec

theorem le_layer (X : Ω.Sub ι) (f : Mat ι κ) (p : IsProfile φ) (q : IsProfile χ) (l : φ ≤ χ) (k : χ ≤ b.ψ) :
    ∫ σ, (χ - φ) σ * rk ((D.val σ X).map f) ≤ b.k * exc ((b.val D X ⊓ b.part ι D φ).map f) (b.part κ D χ) := le_of_forall_pos_le_add fun γ pos => by
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt pos (11 * b.k)
  obtain ⟨F, h⟩ := Plane.exists_spans (E := D.plane) D.packs X e
  obtain ⟨μ, _, Y, C, g, mem, eq, flat⟩ := (h _ (b.isNear D)).flat
  set J := D.leg false (b.jet Y) ⊓ TestsBoundedBy.move b.j C
  have co := D.continuous_val X
  have top := b.rk_layer_le D Y (J := J) IsOpenProfile.zero.profile p p.1 (l.trans k) inf_le_left (le_sup_of_le_left inf_le_right)
  have low := b.rk_layer_le D Y (J := J) q b.profile k le_rfl inf_le_left (le_sup_of_le_left inf_le_right)
  have mid := b.rk_layer_le D Y (C := C ⊓ Lin.Sub.comap (f.comp g) ⊥) (J := J ⊓ (b.part κ D χ).comap (f.comp g)) p q l k (inf_le_left.trans inf_le_left) <| by
    rw [part, part, Hom.map_inf, inf_sup_pow (b.indep D ..) (b.indep D ..), Hom.map_comap, ← comap_sup_pow (b.indep D ..)]
    exact inf_le_inf (le_sup_of_le_left inf_le_right) (Lin.Sub.comap_mono _ le_sup_right)
  rw [inf_right_comm, Reduction.rk_inf_comap, inf_assoc J, inf_of_le_right (show b.part μ D _ ≤ (b.part κ D χ).comap (f.comp g) from pow_le_comap ..)] at mid
  have near : exc ((J ⊓ b.part μ D φ).map (f.comp g)) ((b.val D X ⊓ b.part ι D φ).map f) ≤ 5 * ε := by
    grw [← Lin.Sub.map_map, excess_map_le₃, ← (b.extends_val D).dist_le (h _ (b.isNear D)), ← excess_le_dist₂, ← excess_inf_right_le (F _) _ (b.part ι D φ), eq]
    exact excess_mono₃ (le_inf (Lin.Sub.map_mono _ inf_le_left) (Lin.Sub.map_le_iff.2 (inf_le_right.trans (pow_le_comap ..)))) le_rfl
  have i := integral_le b.profile (f := fun σ => rk (D.leg false (translate c σ Y) ⊓ C)) (e := rk J + ε) (by fun_prop) continuous_zero continuous_zero fun σ => by
    simpa using! (flat (D.plane.res σ)).trans (add_le_add ((b.isNear D).isSpecial D.packs Y mem) le_rfl)
  have j := integral_le (q.sub p l) (f := fun σ => rk ((D.val σ X).map f)) (g := fun σ => rk (D.leg false (translate c σ Y) ⊓ (C ⊓ Lin.Sub.comap (f.comp g) ⊥)))
      (h := fun σ => rk (D.leg false (translate c σ Y) ⊓ C)) (e := 5 * ε) (by fun_prop) (by fun_prop) (by fun_prop) fun σ => by
    have := (excess_map_le₃ f ..).trans ((excess_le_dist₂ ..).trans ((dist_comm ..).trans_le ((D.extends_val σ).dist_le (h _ (D.plane.isNear_res σ)))))
    rw [eq, Lin.Sub.map_map, excess_swap₂] at this; change exc _ _ + _ - rk (Lin.Sub.map _ (D.leg false (translate c σ Y) ⊓ C)) ≤ _ at this
    grw [← exc_nonneg] at this; rw [← inf_assoc]; linarith [rk_exact (f.comp g) (D.leg false (translate c σ Y) ⊓ C)]
  rw [show b.part μ D 0 = ⊤ by simp [part], inf_top_eq] at top; rw [show b.part μ D b.ψ = ⊥ by simp [part], inf_bot_eq, rk_bot] at low
  simp only [Pi.zero_apply, mul_zero, zero_mul, integral_zero, b.mass_eq] at i top
  replace near := (excess_triangle₄ _ _ (b.part κ D χ)).trans (add_le_add near le_rfl)
  have sub (C) := have co : Continuous fun σ => rk (D.leg false (translate c σ Y) ⊓ C) := by fun_prop
    integral_sub (integrable_profile q co) (integrable_profile p co)
  simp only [← sub_mul, ← Pi.sub_apply χ φ] at sub
  rw [sub, sub, mass_sub q p] at j
  linear_combination top + low + mid + (b.k : ℝ) * near + i + j + small.le + 5 * ε * (mass_mono q b.profile k + mass_nonneg p + b.mass_eq)

theorem mul_integral_le_excess_layer (X : Ω.Sub ι) (f : Mat ι κ) {s t : ℝ} (p : 0 ≤ s) (l : s ≤ t) (k : t ≤ 1) :
    (t - s) * ∫ σ, b.ψ σ * rk ((D.val σ X).map f) ≤ b.k * exc ((b.val D X ⊓ b.part ι D (s • b.ψ)).map f) (b.part κ D (t • b.ψ)) := by
  simpa only [← sub_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul] using
    b.le_layer D X f (b.profile.smul p) (b.profile.smul (p.trans l)) (smul_le_smul_of_nonneg_right l b.profile.1) fun σ => mul_le_of_le_one_left (b.profile.1 σ) k

end BandWithDisjointSites
end FormsAsCovers.Summit.Prime
