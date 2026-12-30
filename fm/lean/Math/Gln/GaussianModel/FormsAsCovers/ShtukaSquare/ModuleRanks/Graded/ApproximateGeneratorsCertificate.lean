import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.MatrixUpperBound

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Layer
open GaussianFoundations.Laurent QuaternionForms Submodule
open scoped ENNReal
variable {R Ω Ω' κ : Type} [Sections R] {𝔞 𝔟 : Set (ℚ × R)} {w w' T : ℚ} {f s c : R} {𝓦 𝓦' : Set ℚ} {𝓣 : Finset ℚ} {r r' ε ε' η : ℝ≥0∞}

def rspan (𝔞 : Set (ℚ × R)) (w : ℚ) : AddSubgroup R := .closure {f | ∃ p ∈ 𝔞, ∃ s ∈ sec R (w - p.1), p.2 * s = f}

theorem mul_mem_rspan {p} (m : p ∈ 𝔞) (k : s ∈ sec R (w - p.1)) : p.2 * s ∈ rspan 𝔞 w := AddSubgroup.subset_closure ⟨p, m, s, k, rfl⟩
theorem const_mem_rspan (m : (w, f) ∈ 𝔞) (k : c ∈ consts R) : f * c ∈ rspan 𝔞 w := mul_mem_rspan m (by simpa using const_mem k)
theorem mem_rspan (m : (w, f) ∈ 𝔞) : f ∈ rspan 𝔞 w := by simpa using const_mem_rspan m (one_mem _)

theorem rspan_induction {M : Type} [AddCommGroup M] (φ : R →+ M) (Z : AddSubgroup M) (h : ∀ p ∈ 𝔞, ∀ s ∈ sec R (w - p.1), φ (p.2 * s) ∈ Z) (m : f ∈ rspan 𝔞 w) : φ f ∈ Z :=
  (AddSubgroup.closure_le (Z.comap φ)).2 (by rintro _ ⟨p, m, s, k, rfl⟩; exact h p m s k) m

theorem rspan_mul (m : f ∈ rspan 𝔞 w) (k : s ∈ sec R (w' - w)) : f * s ∈ rspan 𝔞 w' :=
  rspan_induction (.mulRight s) _ (fun p m x h => by simpa [mul_assoc] using mul_mem_rspan m (by simpa using mul_mem_sec h k)) m

theorem rspan_left (h : ∀ p ∈ 𝔞, c * p.2 ∈ rspan 𝔟 p.1) (m : f ∈ rspan 𝔞 w) : c * f ∈ rspan 𝔟 w :=
  rspan_induction (.mulLeft c) _ (fun p m x k => by simpa [mul_assoc] using rspan_mul (h p m) k) m

theorem rspan_mono (h : 𝔞 ⊆ 𝔟) (m : f ∈ rspan 𝔞 w) : f ∈ rspan 𝔟 w := rspan_induction (.id _) _ (fun _ m _ => mul_mem_rspan (h m)) m

theorem rspan_le (h : ∀ p ∈ 𝔞, p.2 ∈ sec R p.1) (m : f ∈ rspan 𝔞 w) : f ∈ sec R w :=
  rspan_induction (.id _) _ (fun p m _ k => by simpa using mul_mem_sec (h p m) k) m

variable (Y : Space R)

def idealInDegree (𝔞 : Set (ℚ × R)) (T : ℚ) : Submodule Y.Λ Y.Amb := ⨆ p ∈ 𝔞, Y.im p.2 (T - p.1)

def directSumIdeal (A : Ω → Set (ℚ × R)) (T : ℚ) : Submodule Y.Λ (Ω → Y.Amb) := .pi .univ fun ω => idealInDegree Y (A ω) T

def cols (u : κ → Ω → R) (t : ℝ) : Submodule Y.Λ (Ω → Y.Amb) := ⨆ k, (Y.Γ t).map (column _ _ (u k))

def Cert (A B C : Ω → Set (ℚ × R)) (𝓦 : Set ℚ) (𝓣 : Finset ℚ) (r ε : ℝ≥0∞) : Prop := ∃ w ∈ 𝓦, ∃ (κ : Type) (_ : Fintype κ) (u : κ → Ω → R), Fintype.card κ ≤ r ∧
  (∀ k ω, u k ω ∈ rspan (C ω) w) ∧ ∀ T ∈ 𝓣, Y.G (directSumIdeal Y A T) (cols Y u (T - w) ⊔ directSumIdeal Y B T) ≤ ε

def mat [Fintype Ω] (α : Ω' → Ω → R) : (Ω → Y.Amb) →ₗ[Y.Λ] Ω' → Y.Amb := .pi fun i => ∑ j, Y.act (α i j) ∘ₗ .proj j

@[simp] theorem mat_apply [Fintype Ω] (α : Ω' → Ω → R) (ξ i) : mat Y α ξ i = ∑ j, α i j • ξ j := by simp [mat]

variable {Y} {ξ : Y.Amb} {A B C : Ω → Set (ℚ × R)} {A' B' C' : Ω' → Set (ℚ × R)}

theorem smul_mem_generatedSubmodule {p} (m : p ∈ 𝔞) (k : ξ ∈ Y.Γ (T - p.1)) : p.2 • ξ ∈ idealInDegree Y 𝔞 T := mem_iSup_of_mem p (mem_iSup_of_mem m ⟨ξ, k, rfl⟩)

theorem generatedSubmodule_le_iff {Z} : idealInDegree Y 𝔞 T ≤ Z ↔ ∀ p ∈ 𝔞, ∀ ξ ∈ Y.Γ (T - p.1), p.2 • ξ ∈ Z := by simp only [idealInDegree, iSup₂_le_iff, Y.times_le]

@[gcongr] theorem generatedSubmodule_mono (h : 𝔞 ⊆ 𝔟) : idealInDegree Y 𝔞 T ≤ idealInDegree Y 𝔟 T := biSup_mono h

theorem generatedSubmodule_union : idealInDegree Y (𝔞 ∪ 𝔟) T = idealInDegree Y 𝔞 T ⊔ idealInDegree Y 𝔟 T := iSup_union

theorem idealInDegree_le (h : ∀ p ∈ 𝔞, p.2 ∈ sec R p.1) : idealInDegree Y 𝔞 T ≤ Y.Γ T := generatedSubmodule_le_iff.2 fun p m _ k => by simpa using Y.smul_mem (h p m) k

theorem rspan_smul (m : f ∈ rspan 𝔞 w) (k : ξ ∈ Y.Γ (T - w)) : f • ξ ∈ idealInDegree Y 𝔞 T :=
  rspan_induction ((smulAddHom R Y.Amb).flip ξ) (idealInDegree Y 𝔞 T).toAddSubgroup (fun p m s h => by simpa [mul_smul] using smul_mem_generatedSubmodule m (by simpa using Y.smul_mem h k)) m

theorem left_smul_mem_generatedSubmodule (h : ∀ p ∈ 𝔞, c * p.2 ∈ rspan 𝔟 p.1) (m : ξ ∈ idealInDegree Y 𝔞 T) : c • ξ ∈ idealInDegree Y 𝔟 T :=
  generatedSubmodule_le_iff (Z := (idealInDegree Y 𝔟 T).comap (Y.act c)).2 (fun p m _ k => by simpa [mul_smul] using rspan_smul (h p m) k) m

theorem directSumIdeal_le [Finite Ω] [DecidableEq Ω] {Z} (h : ∀ ω, ∀ p ∈ A ω, ∀ ξ ∈ Y.Γ (T - p.1), Pi.single ω (p.2 • ξ) ∈ Z) : directSumIdeal Y A T ≤ Z := by
  rw [directSumIdeal, ← iSup_map_single]; exact iSup_le fun ω => map_le_iff_le_comap.2 (generatedSubmodule_le_iff.2 (h ω))

theorem mem_cols {u : κ → Ω → R} {t} (k) (m : ξ ∈ Y.Γ t) : (fun ω => u k ω • ξ) ∈ cols Y u t := mem_iSup_of_mem k ⟨ξ, m, rfl⟩

theorem cols_le {u : κ → Ω → R} {t Z} (h : ∀ k, ∀ ξ ∈ Y.Γ t, (fun ω => u k ω • ξ) ∈ Z) : cols Y u t ≤ Z := iSup_le fun k => map_le_iff_le_comap.2 (h k)

namespace Cert

theorem mono : Cert Y A B C 𝓦 𝓣 r ε → 𝓦 ⊆ 𝓦' → r ≤ r' → ε ≤ ε' → Cert Y A B C 𝓦' 𝓣 r' ε' :=
  fun ⟨w, m, κ, _, u, a, b, c⟩ x y z => ⟨w, x m, κ, ‹_›, u, a.trans y, b, fun T m => (c T m).trans z⟩

theorem map [Fintype Ω] (h : Cert Y A B C 𝓦 𝓣 r ε) (α : Ω' → Ω → R) (b : ∀ i j, ∀ p ∈ B j, α i j * p.2 ∈ rspan (B' i) p.1)
    (c : ∀ i j, ∀ p ∈ C j, α i j * p.2 ∈ rspan (C' i) p.1) (a : ∀ T ∈ 𝓣, Y.G (directSumIdeal Y A' T) ((directSumIdeal Y A T).map (mat Y α) ⊔ directSumIdeal Y B' T) ≤ η) :
    Cert Y A' B' C' 𝓦 𝓣 r (η + ε) := by
  obtain ⟨w, m, κ, _, u, card, mem, le⟩ := h
  refine ⟨w, m, κ, ‹_›, fun k i => ∑ j, α i j * u k j, card, fun k i => sum_mem fun j _ => rspan_left (c i j) (mem k j), fun T m => ?_⟩
  refine (Y.G.triangle ..).trans (add_le_add (a T m) ((Y.G.sup_le_add ..).trans ?_))
  rw [Y.G.eq_zero (X := directSumIdeal Y B' T) le_sup_right, add_zero]
  refine le_trans (Y.G.anti_right ?_) ((Y.G.map_le (mat Y α) ..).trans (le T m))
  rw [Submodule.map_sup]
  refine sup_le_sup (map_le_iff_le_comap.2 (cols_le fun k ξ m => ?_)) (map_le_iff_le_comap.2 fun ξ m i _ => ?_)
  · rw [mem_comap]; convert mem_cols k m using 1; ext; simp [Finset.sum_smul, mul_smul]
  · simpa using sum_mem fun j _ => left_smul_mem_generatedSubmodule (b i j) (m j trivial)

theorem comp [Fintype Ω] (h : Cert Y A B C 𝓦 𝓣 r ε) (φ : Ω' → Ω) (k : Ω' → R) (b : ∀ i, ∀ p ∈ B (φ i), k i * p.2 ∈ rspan (B' i) p.1)
    (c : ∀ i, ∀ p ∈ C (φ i), k i * p.2 ∈ rspan (C' i) p.1)
    (a : ∀ T ∈ 𝓣, Y.G (directSumIdeal Y A' T) ((directSumIdeal Y A T).map (.pi fun i => Y.act (k i) ∘ₗ .proj (φ i)) ⊔ directSumIdeal Y B' T) ≤ η) : Cert Y A' B' C' 𝓦 𝓣 r (η + ε) := by
  classical
  refine h.map (fun i j => if j = φ i then k i else 0) (fun i j p m => ?_) (fun i j p m => ?_) fun T m => ?_
  · split_ifs with e; exacts [b i p (e ▸ m), by simp]
  · split_ifs with e; exacts [c i p (e ▸ m), by simp]
  · convert a T m; refine LinearMap.ext fun ξ => funext fun i => ?_; simp

theorem equiv [Fintype Ω] (h : Cert Y A B C 𝓦 𝓣 r ε) (e : Ω' ≃ Ω) : Cert Y (A <| e ·) (B <| e ·) (C <| e ·) 𝓦 𝓣 r ε := by
  refine (h.comp e 1 (η := 0) (fun _ _ m => by simpa using mem_rspan m) (fun _ _ m => by simpa using mem_rspan m) fun T _ =>
    (Y.G.eq_zero (le_sup_of_le_left fun ξ m => ⟨(ξ <| e.symm ·), fun ω _ => ?_, ?_⟩)).le).mono le_rfl le_rfl (by simp)
  · simpa using m (e.symm ω) trivial
  · ext; simp

theorem pi {I : Type} [Fintype I] {A B C : I → Ω → Set (ℚ × R)} (h : ∀ i, Cert Y (A i) (B i) (C i) {w} 𝓣 r ε) :
    Cert Y (fun x : Ω × I => A x.2 x.1) (fun x => B x.2 x.1) (fun x => C x.2 x.1) {w} 𝓣 (Fintype.card I * r) (Fintype.card I * ε) := by
  classical
  simp only [Cert, Set.mem_singleton_iff, exists_eq_left] at h
  choose κ _ u card mem le using h
  let U (k : Σ i, κ i) (x : Ω × I) := if x.2 = k.1 then u k.1 k.2 x.1 else 0
  refine ⟨w, rfl, _, inferInstance, U, by simpa using Finset.sum_le_card_nsmul .univ _ _ fun i _ => card i, fun k x => ?_, fun T m => ?_⟩
  · simp only [U]; split_ifs with e <;> simp [mem, e]
  let j (i : I) : (Ω → Y.Amb) →ₗ[Y.Λ] Ω × I → Y.Amb := .pi fun x => if x.2 = i then .proj x.1 else 0
  have e (i ξ x) : j i ξ x = if x.2 = i then ξ x.1 else 0 := by simp only [j, LinearMap.pi_apply]; split_ifs <;> rfl
  refine (Y.G.mono_left (X' := ⨆ i, (directSumIdeal Y (A i) T).map (j i)) fun ξ m => ?_).trans <| (Y.G.iSup_le_sum ..).trans <|
    (Finset.sum_le_card_nsmul _ _ ε fun i _ => le_trans (Y.G.anti_right ?_) ((Y.G.map_le (j i) ..).trans (le i T m))).trans (by simp)
  · rw [show ξ = ∑ i, j i fun ω => ξ (ω, i) by ext; simp [e]]
    exact sum_mem fun i _ => mem_iSup_of_mem i ⟨_, fun ω _ => m (ω, i) trivial, rfl⟩
  rw [Submodule.map_sup]
  refine sup_le_sup (map_le_iff_le_comap.2 (cols_le fun k ξ m => ?_)) (map_le_iff_le_comap.2 fun ξ m x _ => ?_)
  · rw [mem_comap]; convert mem_cols (u := U) ⟨i, k⟩ m using 1; ext; simp [e, U]
  · rw [e]; split_ifs with e; exacts [by simpa only [e] using m x.1 trivial, zero_mem _]

theorem copies (I : Type) [Fintype I] (h : Cert Y A B C {w} 𝓣 r ε) :
    Cert Y (fun x : Ω × I => A x.1) (B ·.1) (C ·.1) {w} 𝓣 (Fintype.card I * r) (Fintype.card I * ε) := pi (A := fun _ => A) (B := fun _ => B) (C := fun _ => C) fun _ => h

end Cert

abbrev moved {α β 𝔻 : Type} (φ : α → β) (𝔞 : Set (𝔻 × α)) : Set (𝔻 × β) := Prod.map id φ '' 𝔞

theorem generatedSubmodule_moved (φ : R → R) : idealInDegree Y (moved φ 𝔞) T = ⨆ p : 𝔞, Y.im (φ p.1.2) (T - p.1.1) := by rw [idealInDegree, iSup_image, iSup_subtype']; rfl

end FormsAsCovers.Blur.ModuleRanks.Layer
