import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.Defs

noncomputable section
namespace FormsAsCovers.Blur.Image
open GaussianFoundations.Laurent QuaternionForms Submodule
open scoped ENNReal NNReal

variable {R ι : Type} [OpField R] {𝒮 : ℝ × ℝ → AddSubgroup R}

variable (R) in
abbrev Gens := Set ((ℝ × ℝ) × R)

namespace Gens
variable {𝔞 𝔞' 𝔟 𝔟' : Gens R} {φ : R ≃+* R}

variable (𝒮) in
def all : Gens R := {p | p.2 ∈ 𝒮 p.1}

def map (φ : R ≃+* R) (𝔞 : Gens R) : Gens R := Prod.map id φ '' 𝔞

def mul (𝔞 𝔟 : Gens R) : Gens R := .image2 (fun p q => (p.1 + q.1, p.2 * q.2)) 𝔞 𝔟

@[gcongr] theorem map_mono (h : 𝔞 ⊆ 𝔞') : 𝔞.map φ ⊆ 𝔞'.map φ := Set.image_mono h
@[gcongr] theorem mul_mono (h : 𝔞 ⊆ 𝔞') (k : 𝔟 ⊆ 𝔟') : 𝔞.mul 𝔟 ⊆ 𝔞'.mul 𝔟' := Set.image2_subset h k
theorem map_union : map φ (𝔞 ∪ 𝔟) = 𝔞.map φ ∪ 𝔟.map φ := Set.image_union ..
@[simp] theorem map_empty : map φ ∅ = ∅ := Set.image_empty _
theorem map_mul : (𝔞.mul 𝔟).map φ = (𝔞.map φ).mul (𝔟.map φ) := Set.image_image2_distrib (by simp)
theorem map_map (φ ψ : RingAut R) : (𝔞.map ψ).map φ = 𝔞.map (φ * ψ) := Set.image_image ..
@[simp] theorem map_one : 𝔞.map (1 : RingAut R) = 𝔞 := Set.image_id' _
theorem subset_map (h : 𝔞.map φ⁻¹ ⊆ 𝔟) : 𝔞 ⊆ 𝔟.map φ := fun p m => ⟨_, h ⟨p, m, rfl⟩, Prod.ext rfl (φ.apply_symm_apply _)⟩

theorem mul_subset (mul_mem : ∀ {D D' s s'}, s ∈ 𝒮 D → s' ∈ 𝒮 D' → s * s' ∈ 𝒮 (D + D')) (h : 𝔞 ⊆ all 𝒮) (k : 𝔟 ⊆ all 𝒮) : 𝔞.mul 𝔟 ⊆ all 𝒮 :=
  Set.image2_subset_iff.2 fun _ a _ b => mul_mem (h a) (k b)

def singles [DecidableEq ι] (𝔞 : ι → Gens R) : Set ((ℝ × ℝ) × (ι → R)) := ⋃ i, Prod.map id (Pi.single i) '' 𝔞 i

variable (ι) in
def equal (𝔞 : Gens R) : Set ((ℝ × ℝ) × (ι → R)) := Prod.map id (fun s _ => s) '' 𝔞

theorem singles_mem [DecidableEq ι] {𝔞 : ι → Gens R} (h : ∀ i, 𝔞 i ⊆ all 𝒮) : ∀ p ∈ singles 𝔞, ∀ i, p.2 i ∈ 𝒮 p.1 := by
  rintro _ ⟨_, ⟨j, rfl⟩, p, m, rfl⟩ i
  obtain rfl | n := eq_or_ne i j
  exacts [by simpa [all] using h i m, by simp [n]]

theorem equal_mem (h : 𝔞 ⊆ all 𝒮) : ∀ p ∈ 𝔞.equal ι, ∀ i, p.2 i ∈ 𝒮 p.1 := Set.forall_mem_image.2 fun _ m _ => h m

end Gens

theorem spanOf_union {Λ V Ω : Type} [Ring Λ] [AddCommGroup V] [Module R V] [Module Λ V] [SMulCommClass R Λ V] (X : ℝ × ℝ → Submodule Λ V)
    (A A' : Set ((ℝ × ℝ) × (Ω → R))) (D) : spanOf X (A ∪ A') D = spanOf X A D ⊔ spanOf X A' D := iSup_union

namespace Space₂
open Gens (all)
variable (N : Space₂ 𝒮) {𝔞 𝔞' 𝔟 𝔟' 𝔠 𝔠' 𝔫 : Gens R} {X Z : ℝ × ℝ → Submodule N.Λ N.Amb} {D : ℝ × ℝ} {φ : R ≃+* R}

def ideal (X : ℝ × ℝ → Submodule N.Λ N.Amb) (𝔞 : Gens R) (D : ℝ × ℝ) : Submodule N.Λ N.Amb :=
  ⨆ p ∈ 𝔞, (X (D - p.1)).map (DistribSMul.toLinearMap N.Λ N.Amb p.2)

structure IsSub (Z : ℝ × ℝ → Submodule N.Λ N.Amb) : Prop where
  le (D : ℝ × ℝ) : Z D ≤ N.Γ D
  smul_mem {D D' : ℝ × ℝ} {s : R} {ξ : N.Amb} : s ∈ 𝒮 D → ξ ∈ Z D' → s • ξ ∈ Z (D + D')

theorem isSub_Γ : N.IsSub N.Γ := ⟨fun _ => le_rfl, N.smul_mem⟩
theorem isSub_bot : N.IsSub ⊥ := ⟨fun _ => bot_le, by simp +contextual⟩

@[gcongr] theorem ideal_mono (h : 𝔞 ⊆ 𝔞') : N.ideal X 𝔞 D ≤ N.ideal X 𝔞' D := biSup_mono h
theorem ideal_mono_left (h : X ≤ Z) : N.ideal X 𝔞 D ≤ N.ideal Z 𝔞 D := iSup₂_mono fun _ _ => map_mono (h _)
theorem ideal_union : N.ideal X (𝔞 ∪ 𝔟) D = N.ideal X 𝔞 D ⊔ N.ideal X 𝔟 D := iSup_union
@[simp] theorem ideal_empty : N.ideal X ∅ D = ⊥ := iSup_emptyset
@[simp] theorem ideal_bot : N.ideal ⊥ 𝔞 D = ⊥ := by simp [ideal]

theorem smul_mem_ideal {p ξ} (m : p ∈ 𝔞) (k : ξ ∈ X (D - p.1)) : p.2 • ξ ∈ N.ideal X 𝔞 D := mem_iSup_of_mem p (mem_iSup_of_mem m ⟨ξ, k, rfl⟩)
theorem ideal_le_iff {W} : N.ideal X 𝔞 D ≤ W ↔ ∀ p ∈ 𝔞, ∀ ξ ∈ X (D - p.1), p.2 • ξ ∈ W := by simp only [ideal, iSup_le_iff, map_le_iff_le_comap]; rfl

variable {N} in
theorem IsSub.ideal_le (z : N.IsSub Z) (h : 𝔞 ⊆ all 𝒮) : N.ideal Z 𝔞 D ≤ Z D := N.ideal_le_iff.2 fun _ m _ k => by simpa using z.smul_mem (h m) k

variable {N} in
theorem IsSub.ideal_mul_le (z : N.IsSub Z) (h : 𝔟 ⊆ all 𝒮) : N.ideal Z (𝔞.mul 𝔟) D ≤ N.ideal Z 𝔞 D := N.ideal_le_iff.2 <| by
  rintro _ ⟨p, a, q, b, rfl⟩ ξ k
  rw [mul_smul]; exact N.smul_mem_ideal a (by convert z.smul_mem (h b) k using 2; dsimp; abel)

theorem len_ne_top {A A'} (h : A ≤ N.Γ D) : N.G A A' ≠ ∞ := ne_top_of_le_ne_top (N.finite D) (N.G.mono h bot_le)

def image (Z : ℝ × ℝ → Submodule N.Λ N.Amb) (𝔞 𝔟 𝔠 : Gens R) (D : ℝ × ℝ) : ℝ≥0∞ := N.G (N.ideal N.Γ 𝔞 D) (N.ideal N.Γ 𝔟 D ⊔ N.ideal Z 𝔠 D)

def excess (𝔞 𝔟 : Gens R) (D : ℝ × ℝ) : ℝ≥0∞ := N.G (N.ideal N.Γ 𝔞 D) (N.ideal N.Γ 𝔟 D)

theorem image_bot : N.image ⊥ 𝔞 𝔟 𝔠 D = N.excess 𝔞 𝔟 D := by simp [image, excess]

structure Respects (Z : ℝ × ℝ → Submodule N.Λ N.Amb) (φ : R ≃+* R) : Prop where
  mem : (all 𝒮).map φ ⊆ all 𝒮
  len {𝔞 𝔠 : Gens R} (D : ℝ × ℝ) : 𝔞 ⊆ all 𝒮 → 𝔠 ⊆ all 𝒮 →
    N.G (N.ideal N.Γ (𝔞.map φ) D ⊔ N.ideal Z (𝔠.map φ) D) ⊥ = N.G (N.ideal N.Γ 𝔞 D ⊔ N.ideal Z 𝔠 D) ⊥

variable {N} in
theorem Respects.subset (h : N.Respects Z φ) (a : 𝔞 ⊆ all 𝒮) : 𝔞.map φ ⊆ all 𝒮 := (Gens.map_mono a).trans h.mem

variable {N} in
theorem Respects.image (h : N.Respects Z φ) (z : N.IsSub Z) (a : 𝔞 ⊆ all 𝒮) (b : 𝔟 ⊆ all 𝒮) (c : 𝔠 ⊆ all 𝒮) (D) :
    N.image Z (𝔞.map φ) (𝔟.map φ) (𝔠.map φ) D = N.image Z 𝔞 𝔟 𝔠 D := by
  have := h.len D (Set.union_subset b a) c
  simp only [Gens.map_union, ideal_union, sup_right_comm _ _ (N.ideal Z ..), N.G.sup_left (_ ⊔ _), sup_bot_eq, h.len D b c] at this
  exact (ENNReal.add_right_inj (N.len_ne_top (sup_le (N.isSub_Γ.ideal_le b) ((z.ideal_le c).trans (z.le D))))).1 this

variable {N} in
theorem Respects.excess (h : N.Respects ⊥ φ) (a : 𝔞 ⊆ all 𝒮) (b : 𝔟 ⊆ all 𝒮) (D) : N.excess (𝔞.map φ) (𝔟.map φ) D = N.excess 𝔞 𝔟 D := by
  simpa only [image_bot] using h.image N.isSub_bot a b b D

def twist (φ : R ≃+* R) (h : (all 𝒮).map φ ⊆ all 𝒮) : Space₂ 𝒮 :=
  { N with
    left := .compHom _ φ.toRingHom
    comm := letI := N.left; @SMulCommClass.mk R N.Λ N.Amb ⟨fun s ξ => φ s • ξ⟩ _ fun s => N.comm.smul_comm (φ s)
    smul_mem := fun {D _ s _} m => N.smul_mem (h ⟨(D, s), m, rfl⟩) }

theorem ideal_twist (h X 𝔞 D) : (N.twist φ h).ideal X 𝔞 D = N.ideal X (𝔞.map φ) D := (iSup_image (f := Prod.map id φ)
  (g := fun p : (ℝ × ℝ) × R => Submodule.map (DistribSMul.toLinearMap N.Λ N.Amb p.2) (X (D - p.1)))).symm

theorem image_twist (h Z 𝔞 𝔟 𝔠 D) : (N.twist φ h).image Z 𝔞 𝔟 𝔠 D = N.image Z (𝔞.map φ) (𝔟.map φ) (𝔠.map φ) D := by
  rw [image, ideal_twist, ideal_twist, ideal_twist]; rfl

def gap (𝔞 : Gens R) (𝔞' 𝔫' : ι → Gens R) (D : ℝ × ℝ) : ℝ≥0∞ :=
  N.G (.pi .univ fun i => N.ideal N.Γ (𝔞' i) D) ((N.ideal N.Γ 𝔞 D).map (.pi fun _ => .id) ⊔ .pi .univ fun i => N.ideal N.Γ (𝔫' i) D)

theorem spanOf_singles [Finite ι] [DecidableEq ι] (X) (𝔞 : ι → Gens R) (D) : spanOf X (Gens.singles 𝔞) D = .pi .univ fun i => N.ideal X (𝔞 i) D := by
  simp only [spanOf, Gens.singles, iSup_iUnion, iSup_image, ← iSup_map_single, ideal, Submodule.map_iSup, ← map_comp]
  congr! 7 with i p; ext ξ j; by_cases e : j = i <;> simp [e]

theorem spanOf_equal (X) (𝔞 : Gens R) (D) : spanOf X (𝔞.equal ι) D = (N.ideal X 𝔞 D).map (.pi fun _ => .id) := by
  simp only [spanOf, Gens.equal, iSup_image, ideal, Submodule.map_iSup, ← map_comp]; rfl

def Below (B : Space₂ 𝒮) (m : ℝ≥0) : Prop := ∀ ⦃Ω : Type⦄ [Finite Ω] ⦃Gen Rel : Set ((ℝ × ℝ) × (Ω → R))⦄ (D : ℝ × ℝ), (∀ p ∈ Gen, ∀ ω, p.2 ω ∈ 𝒮 p.1) →
  (∀ p ∈ Rel, ∀ ω, p.2 ω ∈ 𝒮 p.1) → N.G (spanOf N.Γ Gen D) (spanOf N.Γ Rel D) ≤ m * B.G (spanOf B.Γ Gen D) (spanOf B.Γ Rel D)

variable [Fintype ι] {A B' C : ι → Gens R}

variable {N} in
theorem Below.gap {B m} (h : N.Below B m) (a : 𝔞 ⊆ all 𝒮) (b : ∀ i, A i ⊆ all 𝒮) (c : ∀ i, C i ⊆ all 𝒮) (D) : N.gap 𝔞 A C D ≤ m * B.gap 𝔞 A C D := by
  classical
  simpa only [spanOf_union, spanOf_singles, spanOf_equal, Space₂.gap] using
    h (Rel := 𝔞.equal ι ∪ Gens.singles C) D (Gens.singles_mem b) fun p k => k.elim (Gens.equal_mem a p) (Gens.singles_mem c p)

variable {N} in
theorem Below.excess {B m} (h : N.Below B m) (a : 𝔞 ⊆ all 𝒮) (b : 𝔟 ⊆ all 𝒮) (D) : N.excess 𝔞 𝔟 D ≤ m * B.excess 𝔞 𝔟 D := by
  simpa [Space₂.gap, Space₂.excess] using h.gap (ι := Unit) (Set.empty_subset _) (fun _ => a) (fun _ => b) D

theorem gap_add (a : ∀ i, 𝔞 ⊆ A i) (C : ι → Gens R) (D) : N.gap 𝔞 A C D + N.G (N.ideal N.Γ 𝔞 D) (⨅ i, N.ideal N.Γ (C i) D) = ∑ i, N.excess (A i) (C i) D := by
  have : (N.ideal N.Γ 𝔞 D).map (.pi fun _ => .id) ≤ .pi .univ fun i => N.ideal N.Γ (A i) D := map_le_iff_le_comap.2 fun _ m i _ => N.ideal_mono (a i) m
  simp only [excess, ← N.G.pi]
  rw [← sup_eq_right.2 this, N.G.sup_left, N.G.map_left, add_comm, gap]
  congr; ext; simp

theorem sum_image_le (a : ∀ i, 𝔞 ⊆ A i) (b : ∀ i, 𝔟 ⊆ B' i) (c : ∀ i, C i ⊆ B' i) (Z D) :
    ∑ i, N.image Z (A i) (B' i) (A i) D ≤ N.gap 𝔞 A C D + N.image Z 𝔞 𝔟 𝔞 D := by
  simp only [image, ← N.G.pi]
  refine (N.G.triangle ..).trans (add_le_add le_rfl ((N.G.sup_le_add ..).trans ?_))
  rw [N.G.eq_zero (pi_mono fun i _ => le_sup_of_le_left (N.ideal_mono (c i))), add_zero, N.G.map_left]
  exact N.G.anti_right fun _ m i _ => sup_le_sup (N.ideal_mono (b i)) (N.ideal_mono (a i)) m

end Space₂
end FormsAsCovers.Blur.Image
