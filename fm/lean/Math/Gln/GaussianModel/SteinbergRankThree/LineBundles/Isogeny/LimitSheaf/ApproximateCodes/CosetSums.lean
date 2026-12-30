import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.ApproximateCodes.FolnerSets
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.ApproximateCodes.TranslateSum
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit.Average
open Function Finset
open LinearMap (funLeft ker)
open scoped UpperHalfPlane BigOperators
variable {R V ι α β Ω : Type} [Ring R] [AddCommGroup V] [Module R V] [Module ℂ V] {τ : Bool → ℍ} {ν : ℕ} {W : Presheaf R V τ ι}
  {Φ : Finset (Torus ι τ)} {P : Submodule ℚ ℂ} {r b : ℝ}

variable (W Φ) in
def vectors : Submodule R (Torus ι τ → V) where
  carrier := {v | (∀ z : Torus ι τ, v z ∈ W.fibre z.lift) ∧ ∀ z ∉ Φ, v z = 0}
  zero_mem' := by simp
  add_mem' h k := ⟨fun z => add_mem (h.1 z) (k.1 z), fun z n => by simp [h.2 z n, k.2 z n]⟩
  smul_mem' r _ h := ⟨fun z => Submodule.smul_mem _ r (h.1 z), fun z n => by simp [h.2 z n]⟩

theorem delta_mem_vectors {x v} (m : pt τ x ∈ Φ) (h : v ∈ W.fibre x) : delta τ x v ∈ vectors W Φ := by
  constructor <;> intro z <;> rw [delta_apply] <;> split_ifs with e
  exacts [W.fibre_eq (same_iff.2 ((pt_lift z).trans e)) ▸ h, zero_mem _, by simp [e, m], by simp]

theorem eq_zero_of_vectors : ∀ v ∈ vectors W Φ, funLeft R V ((↑) : Φ → _) v = 0 → v = 0 := fun _ h e =>
  funext fun z => if m : z ∈ Φ then congrFun e ⟨z, m⟩ else h.2 z m

variable [EmbedsInFiniteFree R V]

instance : EmbedsInFiniteFree R (vectors W Φ) := .of_injective ((funLeft R V fun z : Φ => z.1).domRestrict _) <|
  (injective_iff_map_eq_zero _).2 fun v e => Subtype.ext (eq_zero_of_vectors _ v.2 e)

variable [HasDim R]

instance : FinDim (vectors W Φ) := .of_map _ eq_zero_of_vectors

theorem realDim_vectors (h : ∀ z ∈ Φ, realDim (W.fibre z.lift) = r) : realDim (vectors W Φ) = #Φ * r := by
  have : (vectors W Φ).map (funLeft R V ((↑) : Φ → _)) = .pi .univ fun z : Φ => W.fibre z.1.lift :=
    le_antisymm (Submodule.map_le_iff_le_comap.2 fun _ h _ _ => h.1 _) fun v m =>
      ⟨fun z => if k : z ∈ Φ then v ⟨z, k⟩ else 0, ⟨fun z => by dsimp only; split; exacts [m ⟨z, ‹_›⟩ trivial, zero_mem _], by simp +contextual⟩, by ext; simp⟩
  rw [← realDim_map_eq eq_zero_of_vectors, this, realDim_pi]; simp [h]

omit [Module ℂ V] in
theorem excess_pi [Fintype α] (A B : α → Submodule R V) : excess (.pi .univ A) (.pi .univ B) = ∑ a, excess (A a) (B a) := by
  have : Submodule.pi .univ A ⊓ .pi .univ B = .pi .univ fun a => A a ⊓ B a := by ext; simp [forall_and]
  simp only [excess_eq, this, realDim_pi, sum_sub_distrib]

variable (W P r) in
def Even : Prop := ∀ x, Over P x → realDim (W.fibre x) = r

variable [Algebra ℂ R] [IsScalarTower ℂ R V] [Finite α] [AddCommGroup Ω] [Fintype Ω]

theorem Window.excess_le (w : Window ι τ ν P) (rank : Even W P r) {h : Ω → Bool → ι → ℂ} (cyc : Cycle τ ν h) {o : α → Bool → ι → ℂ}
    (holds : ∀ j, w.Holds (o j)) (pos : α → Ω → Bool → ι → ℂ) (eq : ∀ j ω, pos j ω = (ν : ℂ)⁻¹ • o j + h ω) (σ : α × Ω ≃ β)
    (μ : α → Ω → ℂ) (nz : ∀ j ω, μ j ω ≠ 0) {X Y : Submodule R (α → vectors W w.Φ)} (U U' : w.A → Submodule R (β → V))
    (read : ∀ x, ∀ v ∈ X, ∃ u ∈ U x, ∀ j ω, u (σ (j, ω)) = μ j ω • (v j).1 (pt τ (x.1.lift + pos j ω)))
    (fibre : ∀ x, ∀ u ∈ U' x, ∀ j ω, u (σ (j, ω)) ∈ W.fibre (x.1.lift + pos j ω))
    (write : ∀ x, ∀ u ∈ U' x, ∀ v : α → vectors W w.Φ, (∀ j, (v j).1 = ∑ ω, (μ j ω)⁻¹ • delta τ (x.1.lift + pos j ω) (u (σ (j, ω)))) → v ∈ Y)
    (bound : 𝔼 x, excess (U x) (U' x) ≤ r * Fintype.card Ω * b) : excess X Y ≤ (Nat.card α * w.gap + b) * realDim (vectors W w.Φ) := by
  classical
  have := Fintype.ofFinite α
  have := Finite.of_equiv _ σ
  let H : Ω →+ Torus ι τ := .mk' (fun a => pt τ (h a)) cyc.add
  have inj : Injective H := (injective_iff_map_eq_zero _).2 fun a e => cyc.eq_zero a (pt_eq_zero.1 e)
  let O j := pt τ ((ν : ℂ)⁻¹ • o j)
  have place (x : Torus ι τ) j ω : pt τ (x.lift + pos j ω) = x + H ω + O j := by rw [eq, map_add, map_add, pt_lift, ← add_assoc, add_right_comm]; rfl
  let f z := if m : z ∈ w.A then excess (U ⟨z, m⟩) (U' ⟨z, m⟩) else 0
  obtain ⟨B, sub, unique, cover, best⟩ := exists_reps inj f w.A fun x m ω => w.torsion m (cyc.torsion ω)
  let up (x : B) : w.A := ⟨x, sub x.2⟩
  let ρ : (α → vectors W w.Φ) →ₗ[R] B → β → V :=
    { toFun v x p := μ (σ.symm p).1 (σ.symm p).2 • (v (σ.symm p).1).1 (x + H (σ.symm p).2 + O (σ.symm p).1)
      map_add' _ _ := by ext; simp
      map_smul' r _ := by ext; simp [smul_comm r] }
  have val v x j ω : ρ v x (σ (j, ω)) = μ j ω • (v j).1 (x + H ω + O j) := by simp [ρ]
  have upper : X.map ρ ≤ .pi .univ fun x => U (up x) := Submodule.map_le_iff_le_comap.2 fun v m x _ => by
    obtain ⟨u, m, e⟩ := read (up x) v m
    rwa [show u = ρ v x from funext <| σ.surjective.forall.2 fun ⟨j, ω⟩ => by rw [e, val, place]] at m
  have lower : (Submodule.pi .univ fun x => U' (up x)) ≤ Y.map ρ := fun u m => univ_sum_single u ▸ sum_mem fun x _ => by
    refine ⟨fun j => ⟨_, sum_mem fun ω _ => Submodule.smul_of_tower_mem _ (μ j ω)⁻¹ (delta_mem_vectors ?_ (fibre (up x) _ (m x trivial) j ω))⟩,
      write (up x) _ (m x trivial) _ fun _ => rfl, funext fun z => funext <| σ.surjective.forall.2 fun ⟨j, a⟩ => ?_⟩
    · exact place .. ▸ holds j _ (w.torsion (sub x.2) (cyc.torsion ω))
    have k ω : z + H a = x + H ω ↔ z = x ∧ a = ω := by
      refine ⟨fun e => ?_, by simp +contextual⟩
      obtain rfl := sub_eq_zero.1 (unique z z.2 (a - ω) (by simp [← add_sub_assoc, e]))
      simpa using e
    simp only [val, Finset.sum_apply, Pi.smul_apply, delta_apply, place, add_left_inj, up, k]
    by_cases e : z = x <;> simp [e, nz]
  have rk {Φ} (s : Φ ⊆ w.Φ) : realDim (vectors W Φ) = #Φ * r := realDim_vectors fun z m => rank _ (w.lies (s m))
  have edge : realDim (ker ρ) ≤ Nat.card α * ((#w.Φ - #w.A) * r) := by
    have : (ker ρ).map ((vectors W w.Φ).subtype.compLeft α) ≤ .pi .univ fun j => vectors W (w.Φ \ w.A.image (· + O j)) := by
      refine Submodule.map_le_iff_le_comap.2 fun v e j _ => ⟨(v j).2.1, fun z n => if m : z ∈ w.Φ then ?_ else (v j).2.2 z m⟩
      obtain ⟨z, k, rfl⟩ := mem_image.1 (not_not.1 fun k => n (mem_sdiff.2 ⟨m, k⟩))
      obtain ⟨x, l, ω, rfl⟩ := cover z k
      simpa [val, nz] using congrFun₂ (LinearMap.mem_ker.1 e) ⟨x, l⟩ (σ (j, ω))
    have := realDim_mono this
    rw [realDim_map_of_injective Subtype.val_injective.comp_left, realDim_pi] at this
    simpa only [rk sdiff_subset, fun j => cast_card_sdiff (R := ℝ) (image_subset_iff.2 (holds j) : w.A.image (· + O j) ⊆ _), O,
      card_image_of_injective _ (add_left_injective _), sum_const, card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card] using this
  have tri := excess_triangle X ((Y.map ρ).comap ρ) Y
  rw [excess_comap, Submodule.comap_map_eq, excess_sup_left] at tri
  have pos : (0 : ℝ) < Fintype.card Ω := mod_cast Fintype.card_pos
  have inner : excess (X.map ρ) (Y.map ρ) ≤ #w.A * (r * b) := by
    rw [← sum_coe_sort B, ← sum_coe_sort w.A] at best
    simp only [f, coe_mem, sub (coe_mem _), dite_true] at best
    grw [excess_mono upper lower, excess_pi, ← mul_le_mul_iff_right₀ pos, best, ← Fintype.card_mul_expect, bound]
    rw [Fintype.card_coe]; linarith
  have : 0 ≤ r * b := by have := (expect_nonneg fun _ _ => excess_nonneg ..).trans bound; nlinarith
  grw [tri, inner, excess_le_realDim, edge, rk subset_rfl]
  have e : w.gap * #w.Φ = #w.Φ - #w.A := by simp [gap, sub_mul, (w.nonempty.mono w.subset).ne_empty]
  have l : (#w.A : ℝ) ≤ #w.Φ := mod_cast card_le_card w.subset
  rw [← e]; nlinarith
