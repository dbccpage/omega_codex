import Gln.GaussianModel.SteinbergRankThree.Lamination.Space
import Gln.GaussianModel.SteinbergRankThree.Lamination.Cells.Profiles
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Rees

noncomputable section

namespace SteinbergRankThree.Lam

open Maass Half Filter Topology Function Set
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {S S' : Set Gt} {B B' : ℝ≥0} {x y : Point} {ψ φ : Gt → ℝ} {u : Gt} {g g' : G} {z z' : Hs} {t : ℝ} {δ : Dˣ}

@[simp] theorem toGt_toG (γ : Γ) : G.toGt (Γ.toG γ) = toGt γ := rfl

theorem exists_toGt_mul (u : Gt) : ∃ δ g, toGt δ * G.toGt g = u := let ⟨δ, g, e⟩ := mem_Gt.1 u.2; ⟨δ, g, Subtype.ext e⟩

theorem exists_gamma (h : toGt δ = G.toGt g) : ∃ γ : Γ, γ.1 = δ ∧ Γ.toG γ = g :=
  have e : unitAddr δ = g := congrArg Subtype.val h
  ⟨⟨δ, unitAddr_mem_G.1 (e ▸ g.2)⟩, rfl, Subtype.ext e⟩

theorem place_eq_iff : place g z = place g' z' ↔ ∃ γ : Γ, γ • g = g' ∧ γ • z = z' := by
  refine ⟨fun h => ?_, by rintro ⟨γ, rfl, rfl⟩; rw [place_smul]⟩
  obtain ⟨δ, a, b⟩ := smul_point_eq_iff.1 h
  obtain ⟨γ, rfl, e⟩ := exists_gamma (δ := δ) (g := g' * g⁻¹) (by simp [a])
  exact ⟨γ, by simp [Γ.smul_G, e], by rwa [Γ.smul_eq_unitMat]⟩

theorem onLeaf_smul (e : u • x = point z) (g) : onLeaf u g • x = place g z := by rw [onLeaf, mul_smul, e, place]

theorem eventually_far (B) : ∀ᶠ v : Gt in 𝓝 1, ∀ b δ, b⁻¹ * toGt δ * b = v → δ ≠ 1 → ∀ z, B ≤ spread z (unitMat δ • z) := by
  obtain ⟨R, r⟩ := pow_unbounded_of_one_lt B one_lt_ell
  obtain ⟨C, c, h⟩ := exists_isCompact (R + 1)
  obtain ⟨V, n, k⟩ := Γ.exists_nhds_free c
  filter_upwards [G.isOpenEmbedding_toGt.image_mem_nhds.2 n]
  rintro _ ⟨v, m, rfl⟩ b δ e o z
  obtain ⟨β, g, rfl⟩ := exists_toGt_mul b
  obtain ⟨γ, a, f⟩ := exists_gamma (δ := β⁻¹ * δ * β) (g := g * v * g⁻¹) (by simp [← e, mul_assoc])
  obtain rfl : δ = β * γ * β⁻¹ := by simp [a, mul_assoc]
  obtain ⟨s, q⟩ := exists_smul_mem_chamber ((unitMat β)⁻¹ • z)
  have q := chamber_subset q
  contrapose! o
  suffices γ = 1 by simp [this]
  refine k γ g s⁻¹ (by simpa [f, mul_assoc]) (h _ _ (region_mono (by omega) q) (mem_region_iff_height.2 ?_))
  grw [height_le_spread (s • (unitMat β)⁻¹ • z), mem_region_iff_height.1 q, pow_add, ← r, ← o, ← spread_smul (unitMat β)⁻¹ z]
  simp only [mul_smul, inv_inv, inv_smul_smul, ← Γ.smul_Hs, Γ.smul_eq_unitMat]
  simp [Hs.sl_smul, mul_smul]

def Sparse (B : ℝ≥0) (S : Set Gt) : Prop :=
  ∀ a b : Gt, {δ | a * toGt δ * b ∈ S}.Pairwise fun δ ε => ∀ z, B ≤ spread (unitMat δ • z) (unitMat ε • z)

theorem eventually_sparse (B) : ∀ᶠ S in (𝓝 (1 : Gt)).smallSets, Sparse B S := by
  have := (Continuous.tendsto' (f := fun p : Gt × Gt => p.1⁻¹ * p.2) (by fun_prop) (1, 1) 1 (by simp)).eventually (eventually_far B)
  rw [nhds_prod_eq] at this
  obtain ⟨V, n, h⟩ := eventually_prod_self_iff'.1 this
  refine eventually_smallSets.2 ⟨V, n, fun S l a b δ p ε q o z => ?_⟩
  rw [← spread_smul (unitMat δ)⁻¹]
  simpa [mul_smul] using h _ (l p) _ (l q) b (δ⁻¹ * ε) (by simp [mul_assoc]) (by rwa [Ne, inv_mul_eq_one]) z

def cellPoints (x : Point) (S : Set Gt) (g : G) : Set Hs := {z | ∃ u ∈ S, u • x = place g z}

@[gcongr] theorem cellPoints_mono (l : S ⊆ S') : cellPoints x S g ⊆ cellPoints x S' g := fun _ ⟨u, m, e⟩ => ⟨u, l m, e⟩

theorem smul_smul_point_eq_place {v : Gt} :
    v • u • point z = place g z' ↔ ∃ δ, v = (G.toGt g)⁻¹ * toGt δ * u⁻¹ ∧ unitMat δ • z = z' := by
  simp only [place, smul_smul, smul_point_eq_iff, eq_mul_inv_iff_mul_eq]

theorem cellPoints_eq (u : Gt) (z S g) : cellPoints (u • point z) S g = (unitMat · • z) '' {δ | (G.toGt g)⁻¹ * toGt δ * u⁻¹ ∈ S} := by
  ext; simp only [cellPoints, smul_smul_point_eq_place]
  exact ⟨fun ⟨_, m, δ, a, b⟩ => ⟨δ, by rwa [a] at m, b⟩, fun ⟨δ, m, b⟩ => ⟨_, m, δ, rfl, b⟩⟩

theorem exists_smul_point_region : ∃ R, ∀ x : Point, ∃ u : Gt, ∃ z ∈ region Hs R, u • point z = x := by
  obtain ⟨R, h⟩ := IsLamination.cocompact (P := Hs) (Γ := Γ) (H := G) isOpen_univ univ_nonempty
  refine ⟨R, fun x => ?_⟩
  obtain ⟨g, z, rfl⟩ := exists_place x
  obtain ⟨γ, -, m⟩ := h g z
  exact ⟨_, _, m, place_smul γ g z⟩

theorem finite_units (c : IsCompact S) (R) : {δ : Dˣ | toGt δ ∈ S ∧ ∃ z ∈ region Hs R, unitMat δ • z ∈ region Hs R}.Finite := by
  refine c.induction_on (by simp) (fun _ _ l f => f.subset fun _ m => ⟨l m.1, m.2⟩)
    (fun _ _ a b => (a.union b).subset fun _ m => m.1.imp (⟨·, m.2⟩) (⟨·, m.2⟩)) fun u _ => ?_
  obtain ⟨β, g, rfl⟩ := exists_toGt_mul u
  obtain ⟨C, c, n⟩ := exists_compact_mem_nhds g
  obtain ⟨R', r⟩ := (Hs.isFn_smul (𝕜 := ⊥) isFn_id (unitMat β)⁻¹).exists_mapsTo R
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (((Homeomorph.mulLeft (toGt β)).isOpenEmbedding.comp G.isOpenEmbedding_toGt).image_mem_nhds.2 n),
    ((IsLamination.proper (P := Hs) (Γ := Γ) (R ⊔ R') (c.insert 1)).image (β * ·.1)).subset ?_⟩
  rintro δ ⟨⟨h, m, e : toGt β * _ = _⟩, z, a, b⟩
  obtain ⟨γ, d, rfl⟩ := exists_gamma (δ := β⁻¹ * δ) (g := h) (by simp [← e])
  exact ⟨γ, ⟨⟨1, .inl rfl, .inr (by simpa [Γ.smul_G])⟩, z, region_mono le_sup_left a,
    region_mono le_sup_right (by simpa [Γ.smul_eq_unitMat, d, mul_smul] using r b)⟩, by simp [d]⟩

theorem finite_reps (x : Point) (c : IsCompact S) {C : Set G} (k : IsCompact C) (R) :
    {p : Gt × Hs | p.1 • x = point p.2 ∧ p.2 ∈ region Hs R ∧ ∃ g ∈ C, onLeaf p.1 g ∈ S}.Finite := by
  obtain ⟨u, z, rfl⟩ := exists_smul_point x
  obtain ⟨R', r⟩ := exists_region z
  refine ((finite_units (((k.image G.isOpenEmbedding_toGt.continuous).mul c).mul (isCompact_singleton (x := u))) (R ⊔ R')).image
    fun δ => (toGt δ * u⁻¹, unitMat δ • z)).subset ?_
  rintro ⟨v, y⟩ ⟨e, m, g, a, b⟩
  obtain ⟨δ, rfl, rfl⟩ := (smul_smul_point_eq_place (v := v) (g := 1) (z' := y)).1 (by simpa [place] using e)
  exact ⟨δ, ⟨⟨_, ⟨_, ⟨g, a, rfl⟩, _, b, rfl⟩, u, rfl, by simp [onLeaf]⟩, z, region_mono le_sup_right r, region_mono le_sup_left m⟩, by simp⟩

theorem mem_cellPoints : z ∈ cellPoints x S g ↔ ∃ u : Gt, u • x = point z ∧ onLeaf u g ∈ S :=
  ⟨fun ⟨u, m, e⟩ => ⟨G.toGt g * u, by simp [mul_smul, e, place], by simpa [onLeaf]⟩, fun ⟨_, e, m⟩ => ⟨_, m, onLeaf_smul e g⟩⟩

theorem finite_cellPoints (x) (c : IsCompact S) {C : Set G} (k : IsCompact C) (R) : {z ∈ region Hs R | ∃ g ∈ C, z ∈ cellPoints x S g}.Finite :=
  ((finite_reps x c k R).image Prod.snd).subset fun z ⟨r, g, a, b⟩ => let ⟨u, e, m⟩ := mem_cellPoints.1 b; ⟨(u, z), ⟨e, r, g, a, m⟩, rfl⟩

theorem eventually_has_cellPoints (x) : ∀ᶠ 𝕜 : Coef in atTop, ∀ S g, ∀ z ∈ cellPoints x S g, 𝕜.Has z := by
  obtain ⟨u, z, rfl⟩ := exists_smul_point x
  filter_upwards [Coef.eventually_has z] with 𝕜 h S g
  rw [cellPoints_eq]; exact forall_mem_image.2 fun δ _ => (Hs.isFn_smul isFn_id _).has h

namespace Sparse

theorem mono (h : Sparse B S) (l : B' ≤ B) (s : S' ⊆ S) : Sparse B' S' := fun a b _ p _ q n z => l.trans (h a b (s p) (s q) n z)

theorem translate (h : Sparse B S) (a b : Gt) : Sparse B {u | a * u * b ∈ S} := fun c d => by simpa [mul_assoc] using h (a * c) (d * b)

theorem pairwise (h : Sparse B S) (x g) : (cellPoints x S g).Pairwise fun y z => B ≤ spread y z := by
  obtain ⟨u, z, rfl⟩ := exists_smul_point x
  rw [cellPoints_eq]; exact ((h _ _).mono' fun _ _ k => k z).image

theorem injOn (h : Sparse B S) (l : 1 < B) (x : Point) : S.InjOn (· • x) := by
  obtain ⟨u, z, rfl⟩ := exists_smul_point x
  intro a p b q e
  obtain ⟨δ, c, d⟩ := smul_point_eq_iff.1 (by simpa only [smul_smul] using e)
  obtain rfl := (h (b * u) u⁻¹).eq (a := δ) (b := 1) (by simpa [← c]) (by simpa) fun k => l.not_ge (by simpa [d] using k z)
  simpa using c

end Sparse

def thickness (x : Point) (ψ : Gt → ℝ) (y : Point) : ℝ := sSup (ψ '' {u | u • x = y})

theorem thickness_nonneg (h : ∀ u, 0 ≤ ψ u) : 0 ≤ thickness x ψ y := Real.sSup_nonneg (forall_mem_image.2 fun u _ => h u)

theorem IsSimple.le_thickness (h : IsSimple ψ) (e : u • x = y) : ψ u ≤ thickness x ψ y :=
  le_csSup (h.finite.subset (image_subset_range ..)).bddAbove ⟨u, e, rfl⟩

theorem IsSimple.exists_thickness (h : IsSimple ψ) (n : thickness x ψ y ≠ 0) : ∃ u, u • x = y ∧ ψ u = thickness x ψ y :=
  Nonempty.csSup_mem (s := ψ '' {u | u • x = y}) (nonempty_iff_ne_empty.2 fun e => n (by rw [thickness, e, Real.sSup_empty]))
    (h.finite.subset (image_subset_range ..))

theorem IsSimple.le_thickness_iff (h : IsSimple ψ) (p : 0 < t) : t ≤ thickness x ψ y ↔ ∃ u, t ≤ ψ u ∧ u • x = y :=
  ⟨fun l => let ⟨u, a, b⟩ := h.exists_thickness (p.trans_le l).ne'; ⟨u, l.trans b.ge, a⟩, fun ⟨_, l, e⟩ => l.trans (h.le_thickness e)⟩

theorem IsSimple.thickness_mem (h : IsSimple ψ) (x y) : thickness x ψ y ∈ insert 0 (range ψ) :=
  or_iff_not_imp_left.2 fun n => (h.exists_thickness n).imp fun _ e => e.2

def cellWeight (x : Point) (ψ : Gt → ℝ) (i : σ) (g : G) (z : Hs) : ℝ≥0 := ∏ᶠ y, gap y z ^ expo (thickness x ψ (place g y)) i

end SteinbergRankThree.Lam
