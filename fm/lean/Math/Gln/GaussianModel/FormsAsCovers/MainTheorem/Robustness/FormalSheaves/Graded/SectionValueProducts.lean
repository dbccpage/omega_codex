import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.RowCommutation

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Layer
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Submodule
open scoped ENNReal

variable {R R' 𝔻 Λ W κ ι : Type} [Sections R] [Ring R'] [AddCommGroup 𝔻] [Ring Λ] [AddCommGroup W] [Module Λ W] [Fintype κ] (G : Gauge Λ)
  (const : consts R →+* Module.End Λ W) {𝓢 : Graded 𝔻 R'} (φ : 𝔻 → 𝔻 → R' → consts R) {φ' : 𝔻 → 𝔻 → R' → consts R} {A B : Set (𝔻 × R')} {p : 𝔻 × R'} {D E : 𝔻}
  {Y Y' Y'' Z Z' : 𝔻 → Submodule Λ W}

def prods (A : Set (𝔻 × R')) (Z : 𝔻 → Submodule Λ W) (D : 𝔻) : Submodule Λ W := ⨆ p ∈ A, (Z (D - p.1)).map (const (φ (D - p.1) D p.2))

def cokernelLength₂ (A : Set (𝔻 × R')) (Z Y : 𝔻 → Submodule Λ W) (D : 𝔻) : ℝ≥0∞ := G (prods const φ A ⊤ D) (Z D ⊔ prods const φ A Y D)

def colon (p : 𝔻 × R') (Y : 𝔻 → Submodule Λ W) (D : 𝔻) : Submodule Λ W := (Y (D + p.1)).comap (const (φ D (D + p.1) p.2))

variable {const φ}

theorem prods_le {X} : prods const φ A Z D ≤ X ↔ ∀ p ∈ A, ∀ ξ ∈ Z (D - p.1), const (φ (D - p.1) D p.2) ξ ∈ X := SubquotientModule₂.ideal_le_iff (N := .free const φ)

theorem mem_prods {ξ} (m : p ∈ A) (e : D - p.1 = E) (x : ξ ∈ Z E) : const (φ E D p.2) ξ ∈ prods const φ A Z D := SubquotientModule₂.mem_ideal (N := .free const φ) m e x

theorem prods_mono (a : A ⊆ B) (l : Y ≤ Z) : prods const φ A Y ≤ prods const φ B Z := fun _ => SubquotientModule₂.ideal_mono (N := .free const φ) a l

theorem prods_singleton : prods const φ {p} Z D = (Z (D - p.1)).map (const (φ (D - p.1) D p.2)) := iSup_singleton

theorem prods_union : prods const φ (A ∪ B) Z D = prods const φ A Z D ⊔ prods const φ B Z D := iSup_union

theorem prods_sup : prods const φ A (Y ⊔ Z) D = prods const φ A Y D ⊔ prods const φ A Z D := by simp only [prods, Pi.sup_apply, Submodule.map_sup, iSup_sup_eq]

theorem cokernelLength_le_add_of_le_sup (l : Y ≤ Y' ⊔ Y'') : cokernelLength₂ G const φ A Z Y' D ≤ cokernelLength₂ G const φ A Z Y D + G (prods const φ A Y'' D) (Z D) :=
  (G.triangle ..).trans <| add_le_add le_rfl <| (G.mono_left ((sup_le_sup_left ((prods_mono subset_rfl l D).trans prods_sup.le) _).trans (sup_assoc ..).ge)).trans <|
    (G.sup_le_add ..).trans <| (add_le_of_nonpos_left (G.self _).le).trans (G.anti_right le_sup_left)

section
variable (h : IsRep 𝓢 φ)
include h

theorem act_mul {a b c : 𝔻} {s s'} (x : s ∈ 𝓢.sec (c - b)) (y : s' ∈ 𝓢.sec (b - a)) (ξ) : const (φ b c s) (const (φ a b s') ξ) = const (φ a c (s * s')) ξ := by
  rw [h.mul x y, map_mul]; rfl

theorem prods_prods (a : A ⊆ 𝓢.all) (b : B ⊆ 𝓢.all) : prods const φ A (prods const φ B Z) = prods const φ (.image2 (fun p q => (p.1 + q.1, p.2 * q.2)) A B) Z := by
  ext1 D
  simp only [prods, iSup_image2, Submodule.map_iSup, ← map_comp]
  refine biSup_congr fun p x => biSup_congr fun q y => ?_
  rw [← sub_sub, h.mul (Graded.mem_sub (a x) D) (Graded.mem_sub (b y) _), map_mul]; rfl

theorem prods_comm (a : A ⊆ 𝓢.all) (b : B ⊆ 𝓢.all) (c : ∀ p ∈ A, ∀ q ∈ B, Commute p.2 q.2) : prods const φ A (prods const φ B Z) = prods const φ B (prods const φ A Z) := by
  rw [prods_prods h a b, prods_prods h b a, Set.image2_swap]
  exact congrArg (prods const φ · Z) (Set.image2_congr fun q y p x => Prod.ext (add_comm ..) (c p x q y))

theorem prods_proj (a : A ⊆ 𝓢.all) : prods const φ A (fun D => (Z D).map (const (φ D D 1))) = prods const φ A Z := funext fun D => biSup_congr fun p m => by
  rw [← map_comp, ← Module.End.mul_eq_comp, ← map_mul, h.mul_one (Graded.mem_sub (a m) D)]

theorem prods_one (a : A ⊆ 𝓢.all) : prods const φ A (prods const φ {(0, 1)} Z) = prods const φ A Z := by rw [prods_prods h a (Set.singleton_subset_iff.2 𝓢.one_mem)]; simp

theorem prods_dvd {q : 𝔻 × R'} (m : p ∈ 𝓢.all) {s} (k : s ∈ 𝓢.sec (q.1 - p.1)) (e : p.2 * s = q.2) : prods const φ {q} ⊤ ≤ prods const φ {p} ⊤ := fun D => by
  rw [prods_singleton]; rintro _ ⟨ξ, -, rfl⟩
  rw [← e, ← act_mul h (Graded.mem_sub m D) (by simpa using k)]; exact mem_prods rfl rfl trivial

theorem prods_trade {C} (a : A ⊆ 𝓢.all) (b : B ⊆ 𝓢.all) (c : C ⊆ 𝓢.all) (m : p ∈ 𝓢.all)
    (e : ∀ x ∈ A, ∀ y ∈ B, ∃ s ∈ 𝓢.sec (x.1 + y.1 - p.1), (x.1 + y.1, p.2 * s - x.2 * y.2) ∈ C) :
    prods const φ A (prods const φ B ⊤) ≤ prods const φ {p} ⊤ ⊔ prods const φ C ⊤ := fun D => by
  rw [prods_prods h a b]
  refine prods_le.2 (Set.forall_mem_image2.2 fun x i y j ξ _ => ?_)
  obtain ⟨s, k, e⟩ := e x i y j
  have k' : s ∈ 𝓢.sec (D - p.1 - (D - (x.1 + y.1))) := by simpa using k
  dsimp only
  rw [← sub_sub_cancel (p.2 * s) (x.2 * y.2), h.map_sub (𝓢.mul_mem' (Graded.mem_sub m D) k') (Graded.mem_sub (c e) D), map_sub, LinearMap.sub_apply,
    ← act_mul h (Graded.mem_sub m D) k']
  exact sub_mem (mem_sup_left (mem_prods rfl rfl trivial)) (mem_sup_right (mem_prods e rfl trivial))

theorem cokernel_mul_le (a : A ⊆ 𝓢.all) (m : p ∈ 𝓢.all) (c : ∀ q ∈ A, Commute p.2 q.2) (l : prods const φ {p} Z' D ≤ Z D) :
    cokernelLength₂ G const φ A Z (prods const φ {p} Y) D ≤ cokernelLength₂ G const φ A Z (prods const φ {p} ⊤) D + cokernelLength₂ G const φ A Z' Y (D - p.1) := by
  have e (Y) := prods_comm (const := const) (Z := Y) h (Set.singleton_subset_iff.2 m) a (by simpa only [Set.mem_singleton_iff, forall_eq])
  refine (G.triangle ..).trans (add_le_add le_rfl ((G.sup_le_add ..).trans ((add_le_of_nonpos_left (G.eq_zero le_sup_left).le).trans ?_)))
  rw [← e, ← e]
  exact le_trans (G.mono prods_singleton.le ((Submodule.map_sup ..).trans_le (sup_le_sup (prods_singleton.ge.trans l) prods_singleton.ge))) (G.map_le ..)

end

variable (𝓢 φ φ') in
structure IsMirror (k : 𝔻 → (consts R)ˣ) : Prop where
  lies (a : 𝔻) : Lies unshared (k a).1.1
  conj {a b : 𝔻} {f : R'} : f ∈ 𝓢.sec (b - a) → (k b).1 * φ a b f = φ' a b f * (k a).1

variable (const) in
def IsUnitTranslate (k : 𝔻 → (consts R)ˣ) (Z Z' : 𝔻 → Submodule Λ W) : Prop := ∀ D, (Z D).map (const (k D).1) = Z' D

variable {k : 𝔻 → (consts R)ˣ}

theorem const_inv (θ : (consts R)ˣ) (ξ : W) : const θ.1 (const θ⁻¹.1 ξ) = ξ := by rw [← Module.End.mul_apply, ← map_mul]; simp

theorem lies_inv {θ : (consts R)ˣ} {S} (l : Lies S θ.1.1) : Lies S θ⁻¹.1.1 := l.of fun g e => by
  refine left_inv_eq_right_inv (a := θ.1.1) ?_ (congrArg Subtype.val θ.mul_inv)
  rw [← e, ← smul_mul', show θ⁻¹.1.1 * θ.1.1 = 1 from congrArg Subtype.val θ.inv_mul, smul_one]

namespace IsUnitTranslate

theorem top : IsUnitTranslate const k ⊤ ⊤ := fun D => eq_top_iff.2 fun ξ _ => ⟨_, trivial, const_inv (k D) ξ⟩

theorem sup (a : IsUnitTranslate const k Y Y') (b : IsUnitTranslate const k Z Z') : IsUnitTranslate const k (Y ⊔ Z) (Y' ⊔ Z') := fun D => (Submodule.map_sup ..).trans (congrArg₂ _ (a D) (b D))

theorem symm (a : IsUnitTranslate const k Z Z') : IsUnitTranslate const k⁻¹ Z' Z := fun D => by rw [← a D, ← map_comp, ← Module.End.mul_eq_comp, ← map_mul]; simp [Module.End.one_eq_id]

theorem len (a : IsUnitTranslate const k Y Y') (b : IsUnitTranslate const k Z Z') (D) : G (Y D) (Z D) = G (Y' D) (Z' D) :=
  le_antisymm (a.symm D ▸ b.symm D ▸ G.map_le ..) (a D ▸ b D ▸ G.map_le ..)

theorem mem (a : IsUnitTranslate const k Z Z') {ξ} : const (k D).1 ξ ∈ Z' D ↔ ξ ∈ Z D := ⟨fun m => (a.symm D).le ⟨_, m, const_inv (k D)⁻¹ ξ⟩, fun m => (a D).le ⟨_, m, rfl⟩⟩

end IsUnitTranslate

namespace IsMirror
variable (h : IsMirror 𝓢 φ φ' k)
include h

theorem prods (a : A ⊆ 𝓢.all) (b : IsUnitTranslate const k Z Z') : IsUnitTranslate const k (prods const φ A Z) (prods const φ' A Z') := fun D => by
  simp only [Layer.prods, Submodule.map_iSup, ← b _, ← map_comp, ← Module.End.mul_eq_comp, ← map_mul]
  exact biSup_congr fun p m => by rw [h.conj (Graded.mem_sub (a m) D)]

theorem cokernelLength_eq_of_isUnitTranslate (a : A ⊆ 𝓢.all) (z : IsUnitTranslate const k Z Z') (y : IsUnitTranslate const k Y Y') (D) : cokernelLength₂ G const φ A Z Y D = cokernelLength₂ G const φ' A Z' Y' D :=
  (h.prods a .top).len G (z.sup (h.prods a y)) D

theorem colon (m : p ∈ 𝓢.all) (b : IsUnitTranslate const k Z Z') : IsUnitTranslate const k (colon const φ p Z) (colon const φ' p Z') := fun D => by
  have e (ξ) : const (k D).1 ξ ∈ Layer.colon const φ' p Z' D ↔ ξ ∈ Layer.colon const φ p Z D := by
    rw [Layer.colon, mem_comap, ← Module.End.mul_apply, ← map_mul, ← h.conj (by rwa [add_sub_cancel_left]), map_mul]; exact b.mem
  exact le_antisymm (map_le_iff_le_comap.2 fun ξ => (e ξ).2) fun ξ x => ⟨_, (e _).1 (by rwa [const_inv]), const_inv _ ξ⟩

theorem rows {E : ι → 𝔻} {f : ι → κ → R'} {U : ι → Submodule Λ (κ → W)} (m : ∀ r i, f r i ∈ 𝓢.sec (E r)) (shut : ∀ r, IsConstantStable const (U r)) :
    IsUnitTranslate const k (fun D => ⨆ r, rowOf const φ (E r) (f r) (fun _ => U r) D) fun D => ⨆ r, rowOf const φ' (E r) (f r) (fun _ => U r) D := fun D => by
  refine (Submodule.map_iSup ..).trans (iSup_congr fun r => ?_)
  have e (w) : const (k D).1 (lin const (fun i => φ (D - E r) D (f r i)) w) = lin const (fun i => φ' (D - E r) D (f r i)) (const (k (D - E r)).1 <| w ·) := by
    rw [lin_left, ← lin_right]; congr 2; ext1 i; exact h.conj (by simpa using m r i)
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨w, x, rfl⟩, rfl⟩; exact ⟨_, shut r (h.lies _) w x, (e w).symm⟩
  · rintro _ ⟨w, x, rfl⟩; exact ⟨_, ⟨_, shut r (lies_inv (h.lies (D - E r))) w x, rfl⟩, (e _).trans (by simp only [const_inv])⟩

end IsMirror

theorem tail_le {J : Type} [Fintype J] [LinearOrder J] (A U : J → Submodule Λ W) (Z : Submodule Λ W) {s : Set J} (up : IsUpperSet s) :
    G (⨆ i ∈ s, A i) (Z ⊔ ⨆ i ∈ s, U i) ≤ ∑ j, G (A j) (U j ⊔ (Z ⊔ ⨆ i > j, A i)) := by
  lift s to Finset J using s.toFinite
  refine le_trans ?_ (Finset.sum_le_sum_of_subset s.subset_univ)
  simp only [Finset.mem_coe]
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert j s l i =>
    rw [Finset.sum_insert fun m => (l j m).false, add_comm, Finset.iSup_insert, Finset.iSup_insert, sup_comm (A j), G.sup_left]
    refine add_le_add ((G.anti_right (sup_le_sup_left le_sup_right _)).trans (i fun a b k m =>
      (Finset.mem_insert.1 (up k (Finset.mem_insert_of_mem m))).resolve_left ((l a m).trans_le k).ne')) (G.anti_right ?_)
    exact sup_le (le_sup_of_le_right (le_sup_of_le_right le_sup_left)) (sup_le (le_sup_of_le_right le_sup_left) (le_sup_of_le_left (biSup_mono fun b k =>
      (Finset.mem_insert.1 (up (le_of_lt k) (Finset.mem_insert_self ..))).resolve_left k.ne')))

theorem pi_le_tail {J : Type} {X Z : κ → Submodule Λ W} {A : J → κ → Submodule Λ W} {P : J → Prop} (h : ∀ k, X k ≤ Z k ⊔ ⨆ (j) (_ : P j), A j k) :
    Submodule.pi .univ X ≤ .pi .univ Z ⊔ ⨆ (j) (_ : P j), .pi .univ (A j) := by
  classical
  simp only [← Submodule.iSup_map_single (φ := fun _ : κ => W)]
  refine iSup_le fun k => (Submodule.map_mono (h k)).trans ?_
  simp only [Submodule.map_sup, Submodule.map_iSup]
  exact sup_le_sup (le_iSup_of_le k le_rfl) (iSup₂_mono fun _ _ => le_iSup_of_le k le_rfl)

end FormsAsCovers.Blur.ModuleRanks.Layer
