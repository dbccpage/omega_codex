import Gln.GaussianModel.QuaternionForms.Length.Gauge

noncomputable section
namespace QuaternionForms.Gauge
open Submodule Function
open scoped ENNReal

variable {Λ Λ' M N : Type} [Ring Λ] [Ring Λ'] [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N]

namespace Build
variable (ℓ : Λ → ℝ≥0∞) {x y : M} {X Y Y' : Submodule Λ M} {l m : List M}

def step (x : M) (Y : Submodule Λ M) : ℝ≥0∞ := ⨅ (a : Λ) (_ : a • x ∈ Y), ℓ a

structure Good : Prop where
  one : ℓ 1 = 0
  add (I : Ideal Λ) (b : Λ) : step ℓ 1 I = step ℓ 1 (Λ ∙ b ⊔ I) + step ℓ b I

def chain : List M → Submodule Λ M → ℝ≥0∞
  | [], _ => 0
  | x :: l, Y => step ℓ x Y + chain l (Λ ∙ x ⊔ Y)

variable (Λ) in
def sp (l : List M) : Submodule Λ M := span Λ {x | x ∈ l}

@[simp] theorem listSpan_nil₂ : sp Λ ([] : List M) = ⊥ := by simp [sp]
@[simp] theorem listSpan_cons₂ : sp Λ (x :: l) = Λ ∙ x ⊔ sp Λ l := by rw [sp, sp, ← span_insert]; congr 1; ext; simp
@[simp] theorem listSpan_append₂ : sp Λ (l ++ m) = sp Λ l ⊔ sp Λ m := by induction l <;> simp [*, sup_assoc]
theorem listSpan_le : sp Λ l ≤ X ↔ ∀ x ∈ l, x ∈ X := span_le

def size (X Y : Submodule Λ M) : ℝ≥0∞ := ⨆ (l) (_ : sp Λ l ≤ X), chain ℓ l Y

variable {ℓ}

theorem step_le {a : Λ} (h : a • x ∈ Y) : step ℓ x Y ≤ ℓ a := iInf₂_le a h
theorem step_anti (h : Y ≤ Y') : step ℓ x Y' ≤ step ℓ x Y := le_iInf₂ fun _ m => step_le (h m)
theorem step_map (f : M →ₗ[Λ] N) (Y) : step ℓ (f x) Y = step ℓ x (Y.comap f) := by simp [step]

theorem chain_anti (h : Y ≤ Y') : chain ℓ l Y' ≤ chain ℓ l Y := by
  induction l generalizing Y Y' with
  | nil => rfl
  | cons x l e => exact add_le_add (step_anti h) (e (sup_le_sup_left h _))

theorem chain_append : chain ℓ (l ++ m) Y = chain ℓ l Y + chain ℓ m (sp Λ l ⊔ Y) := by
  induction l generalizing Y <;> simp [chain, *, add_assoc, sup_assoc, sup_left_comm]

theorem chain_map (f : M →ₗ[Λ] N) (Y) : chain ℓ (l.map f) Y = chain ℓ l (Y.comap f) := by
  induction l generalizing Y with
  | nil => rfl
  | cons x l e =>
    simp only [List.map_cons, chain, e, step_map]; congr 2
    ext y; simp only [mem_comap, mem_sup, mem_span_singleton, exists_exists_eq_and, ← eq_sub_iff_add_eq']; simp

namespace Good
variable (g : Good ℓ)
include g

theorem step_smul (a : Λ) : ∃ r, step ℓ x Y = r + step ℓ (a • x) Y ∧ r ≤ ℓ a ∧ step ℓ x (Λ ∙ (a • x) ⊔ Y) ≤ r := by
  have e := g.add (Y.comap (LinearMap.toSpanSingleton Λ M x)) a
  simp only [← step_map, LinearMap.toSpanSingleton_apply, one_smul] at e
  refine ⟨_, e, step_le (mem_sup_left (by simp)), le_iInf₂ fun c m => step_le ?_⟩
  rw [smul_eq_mul, mul_one] at m
  exact sup_le (c := (Λ ∙ (a • x) ⊔ Y).comap (LinearMap.toSpanSingleton Λ M x))
    ((span_singleton_le_iff_mem ..).2 (mem_sup_left (mem_span_singleton_self _))) (comap_mono le_sup_right) m

theorem swap : step ℓ x Y + step ℓ y (Λ ∙ x ⊔ Y) ≤ step ℓ y Y + step ℓ x (Λ ∙ y ⊔ Y) := by
  conv_rhs => rw [step.eq_1 ℓ x]; simp only [ENNReal.add_iInf]
  refine le_iInf₂ fun a m => ?_
  obtain ⟨_, w, z, m, e⟩ := mem_sup.1 m
  obtain ⟨b, rfl⟩ := mem_span_singleton.1 w
  obtain ⟨r, h, l, -⟩ := g.step_smul (x := x) (Y := Y) a
  obtain ⟨r', h', -, l'⟩ := g.step_smul (x := y) (Y := Y) b
  have s : step ℓ (a • x) Y = step ℓ (b • y) Y := by simp only [step, ← e, smul_add, Y.add_mem_iff_left (Y.smul_mem _ m)]
  have t : step ℓ y (Λ ∙ x ⊔ Y) ≤ r' := le_trans (step_anti (sup_le ((span_singleton_le_iff_mem ..).2 <| by
    rw [eq_sub_of_add_eq e]; exact sub_mem_sup (smul_mem _ _ (mem_span_singleton_self _)) m) le_sup_right)) l'
  rw [h, h', s]; grw [l, t]; exact le_of_eq (by ring)

theorem perm (p : l.Perm m) : chain ℓ l Y = chain ℓ m Y := by
  induction p generalizing Y with
  | nil => rfl
  | cons _ _ e => simp [chain, e]
  | swap x y l => simp only [chain, ← add_assoc]; rw [sup_left_comm, le_antisymm g.swap g.swap]
  | trans _ _ a b => exact a.trans b

theorem chain_zero (h : sp Λ l ≤ Y) : chain ℓ l Y = 0 := by
  induction l generalizing Y with
  | nil => rfl
  | cons x l e =>
    rw [listSpan_cons₂, sup_le_iff] at h
    rw [chain, e (le_sup_of_le_right h.2), add_zero, ← le_zero_iff, ← g.one]; exact step_le (by simpa using h.1)

theorem chain_mono (h : sp Λ l ≤ sp Λ m) : chain ℓ l Y ≤ chain ℓ m Y := by
  have := g.perm (Y := Y) (List.perm_append_comm (l₁ := l) (l₂ := m))
  rw [chain_append, chain_append, g.chain_zero (le_sup_of_le_left h), add_zero] at this
  exact this ▸ le_self_add

theorem size_step : size ℓ (Λ ∙ y ⊔ X) Y ≤ size ℓ X Y + step ℓ y (X ⊔ Y) := by
  simp only [step, ENNReal.add_iInf]
  refine le_iInf₂ fun a m => iSup₂_le fun l h => ?_
  obtain ⟨x, mx, z, mz, e⟩ := mem_sup.1 m
  choose! p mp q mq k using fun w m => mem_sup.1 (listSpan_le.1 h w m)
  refine (g.chain_mono (m := (x :: l.map q) ++ [y]) (listSpan_le.2 fun w m => ?_)).trans ?_
  · rw [← k w m, add_comm, listSpan_append₂]; exact add_mem_sup (subset_span (by simpa using .inr ⟨w, m, rfl⟩)) (by simpa using mp w m)
  rw [chain_append]; gcongr
  · exact le_iSup₂_of_le _ (listSpan_le.2 (by simpa [mx] using mq)) le_rfl
  · rw [chain, chain, add_zero]; exact step_le (e ▸ add_mem_sup (subset_span (by simp)) mz)

theorem size_list : size ℓ (sp Λ l ⊔ X) Y ≤ size ℓ X Y + chain ℓ l (X ⊔ Y) := by
  induction l generalizing X with
  | nil => simp
  | cons x l e => rw [listSpan_cons₂, sup_comm _ (sp Λ l), sup_assoc, chain, ← add_assoc, ← sup_assoc _ X]; grw [e, g.size_step]

theorem size_sup (X X' Y : Submodule Λ M) : size ℓ (X ⊔ X') Y = size ℓ X Y + size ℓ X' (X ⊔ Y) := by
  refine le_antisymm (iSup₂_le fun l h => ?_) (ENNReal.biSup_add_biSup_le' ⟨[], by simp⟩ ⟨[], by simp⟩ fun l h m k => ?_)
  · choose! p mp q mq k using fun w m => mem_sup.1 (listSpan_le.1 h w m)
    refine le_trans (le_iSup₂_of_le (f := fun l _ => chain ℓ l Y) l (listSpan_le.2 fun w m => ?_) le_rfl) ((g.size_list (l := l.map q) (X := X)).trans ?_)
    · rw [← k w m, add_comm]; exact add_mem_sup (subset_span (by simpa using ⟨w, m, rfl⟩)) (mp w m)
    · gcongr; exact le_iSup₂_of_le _ (listSpan_le.2 (by simpa using mq)) le_rfl
  · refine le_iSup₂_of_le (l ++ m) (listSpan_append₂.trans_le (sup_le_sup h k)) ?_
    rw [chain_append]; gcongr; exact chain_anti (sup_le_sup_right h _)

def gauge : Gauge Λ where
  of := size ℓ
  map_left f X Y := by
    refine le_antisymm (iSup₂_le fun l h => ?_) (iSup₂_le fun l h => le_iSup₂_of_le (l.map f) ?_ (chain_map ..).ge)
    · choose! p mp e using fun w m => mem_map.1 (listSpan_le.1 h w m)
      refine le_iSup₂_of_le (l.map p) (listSpan_le.2 (by simpa using mp)) ?_
      rw [← chain_map, List.map_map, List.map_congr_left (f := f ∘ p) (g := id) e, List.map_id]
    · exact listSpan_le.2 (List.forall_mem_map.2 fun x m => mem_map_of_mem (listSpan_le.1 h x m))
  sup_left := g.size_sup
  eq_zero h := le_zero_iff.1 (iSup₂_le fun _ k => (g.chain_zero (k.trans h)).le)
  le_of_fg h := iSup₂_le fun l k => le_trans (b := size ℓ (sp Λ l) _) (le_iSup₂_of_le l (le_refl (sp Λ l)) le_rfl) (h _ k (fg_span l.finite_toSet))

theorem gauge_span : g.gauge (Λ ∙ x) Y = ⨅ (a : Λ) (_ : a • x ∈ Y), ℓ a :=
  le_antisymm (iSup₂_le fun l h => (g.chain_mono (m := [x]) (by simpa using h)).trans (add_zero _).le)
    (le_iSup₂_of_le [x] (by simp) (add_zero _).ge)

end Good
end Build

theorem ext_cyclic {G H : Gauge Λ} (h : ∀ I : Ideal Λ, G ⊤ I = H ⊤ I) : G = H := by
  have e {M : Type} [AddCommGroup M] [Module Λ M] (X : Submodule Λ M) (g : X.FG) (Y) : G X Y = H X Y := by
    induction X, g using fg_induction generalizing Y with
    | singleton x => simp only [LinearMap.span_singleton_eq_range, range_left, h]
    | sup _ _ _ _ a b => simp only [sup_left, a, b]
  have : @of Λ _ G = @of Λ _ H := by
    ext M _ _ X Y
    exact le_antisymm (G.le_of_fg fun Z l g => (e Z g Y).trans_le (H.mono_left l)) (H.le_of_fg fun Z l g => (e Z g Y).ge.trans (G.mono_left l))
  cases G; cases H; congr

instance : SMul ℝ≥0∞ (Gauge Λ) where
  smul c G := ⟨fun X Y => c * G X Y, by simp [G.map_left], by simp [G.sup_left, mul_add], fun h => by simp [G.eq_zero h], fun {_ _ _ X Y r} h => by
    grw [G.le_of_fg (X := X) (Y := Y) (r := ⨆ (Z) (_ : Z ≤ X ∧ Z.FG), G Z Y) fun Z l g => le_iSup₂_of_le Z ⟨l, g⟩ le_rfl]
    simpa [ENNReal.mul_iSup] using h⟩

@[simp] theorem smul_apply (c : ℝ≥0∞) (G : Gauge Λ) (X Y : Submodule Λ M) : (c • G) X Y = c * G X Y := rfl

namespace Build
variable (φ : Λ →+* Λ') {P Q : Type} [AddCommGroup P] [Module Λ' P] [AddCommGroup Q] [Module Λ' Q]

def Down (φ : Λ →+* Λ') (P : Type) : Type := P
instance : AddCommGroup (Down φ P) := inferInstanceAs (AddCommGroup P)
instance : Module Λ (Down φ P) := .compHom P φ
def up : Down φ P →ₛₗ[φ] P := ⟨AddHom.id P, fun _ _ => rfl⟩

theorem comap_sup (X Y : Submodule Λ' P) : (X ⊔ Y).comap (up φ) = X.comap (up φ) ⊔ Y.comap (up φ) := by
  ext; simp only [mem_comap, mem_sup]; rfl

end Build

open Build in
def comap (G : Gauge Λ) (φ : Λ →+* Λ') : Gauge Λ' where
  of X Y := G (X.comap (up φ)) (Y.comap (up φ))
  map_left {P Q} _ _ _ _ f X Y := G.map_left (⟨f.toAddHom, fun c => f.map_smul (φ c)⟩ : Down φ P →ₗ[Λ] Down φ Q) (X.comap (up φ)) _
  sup_left X X' Y := by simp only [comap_sup, G.sup_left]
  eq_zero h := G.eq_zero (comap_mono h)
  le_of_fg {P} _ _ X Y r h := G.le_of_fg fun Z l ⟨s, e⟩ => by
    subst e
    refine le_trans (G.mono_left (span_le.2 fun x m => ?_)) (h (span Λ' (up φ '' s)) (span_le.2 ?_) (fg_span (s.finite_toSet.image _)))
    · exact mem_comap.2 (subset_span (Set.mem_image_of_mem _ m))
    · exact Set.image_subset_iff.2 fun x m => l (subset_span m)

open Build in
theorem comap_apply (G : Gauge Λ) {φ : Λ →+* Λ'} {P : Type} [AddCommGroup P] [Module Λ' P] (f : M →ₛₗ[φ] P) {X : Submodule Λ M}
    {X' Y' : Submodule Λ' P} (into : ∀ x ∈ X, f x ∈ X' ⊔ Y') (onto : ∀ y ∈ X', ∃ x ∈ X, y - f x ∈ Y') : G.comap φ X' Y' = G X (Y'.comap f) := by
  let g : M →ₗ[Λ] Down φ P := ⟨f.toAddHom, f.map_smulₛₗ⟩
  refine Eq.trans ?_ (G.map_left g X (Y'.comap (up φ)))
  change G _ _ = _
  rw [← G.sup_self, ← G.sup_self (map g X)]; congr 1
  refine le_antisymm (sup_le (fun y m => ?_) le_sup_right) (sup_le (by rw [← comap_sup]; exact map_le_iff_le_comap.2 into) le_sup_right)
  obtain ⟨x, mx, e⟩ := onto _ m
  exact mem_sup.2 ⟨g x, mem_map_of_mem mx, y - g x, e, by simp⟩

theorem comap_apply_restrict (G : Gauge Λ) {φ : Λ →+* Λ'} [Module Λ' M] [SMul Λ Λ'] [IsScalarTower Λ Λ' M] (h : ∀ (c : Λ) (x : M), c • x = φ c • x)
    (X Y : Submodule Λ' M) : G.comap φ X Y = G (X.restrictScalars Λ) (Y.restrictScalars Λ) :=
  G.comap_apply (X := X.restrictScalars Λ) ⟨AddHom.id M, h⟩ (fun _ m => mem_sup_left (S := X) m) fun y m => ⟨y, m, by simp⟩

variable (G : Gauge Λ) {X X' Y Y' Z : Submodule Λ M}

def real (X Y : Submodule Λ M) : ℝ := (G X Y).toReal

class IsFinite (M : Type) [AddCommGroup M] [Module Λ M] : Prop where
  out : G (⊤ : Submodule Λ M) ⊥ ≠ ∞

theorem ne_top_of_le (fin : G X' Y' ≠ ∞) (h : X ≤ X') (k : Y' ≤ Y) : G X Y ≠ ∞ := ne_top_of_le_ne_top fin (G.mono h k)

@[simp, aesop (rule_sets := [finiteness]) safe apply]
theorem ne_top [h : G.IsFinite M] (X Y : Submodule Λ M) : G X Y ≠ ∞ := G.ne_top_of_le h.out le_top bot_le

@[simp] theorem real_nonneg (X Y : Submodule Λ M) : 0 ≤ G.real X Y := ENNReal.toReal_nonneg
theorem ofReal_real (fin : G X Y ≠ ∞ := by finiteness) : .ofReal (G.real X Y) = G X Y := ENNReal.ofReal_toReal fin
theorem real_eq_zero (h : X ≤ Y) : G.real X Y = 0 := by simp [real, G.eq_zero h]
theorem real_eq_zero_iff (fin : G X Y ≠ ∞ := by finiteness) : G.real X Y = 0 ↔ G X Y = 0 := by simp [real, ENNReal.toReal_eq_zero_iff, fin]
@[simp] theorem real_self (X : Submodule Λ M) : G.real X X = 0 := by simp [real]
@[simp] theorem real_bot_left (X : Submodule Λ M) : G.real ⊥ X = 0 := by simp [real]
@[simp] theorem real_top_right (X : Submodule Λ M) : G.real X ⊤ = 0 := by simp [real]
@[simp] theorem real_sup_self (X Y : Submodule Λ M) : G.real (X ⊔ Y) Y = G.real X Y := by simp [real]
@[simp] theorem real_self_sup (X Y : Submodule Λ M) : G.real (Y ⊔ X) Y = G.real X Y := by simp [real]
@[simp] theorem real_self_inf (X Y : Submodule Λ M) : G.real X (X ⊓ Y) = G.real X Y := by simp [real]
@[simp] theorem real_inf_self (X Y : Submodule Λ M) : G.real X (Y ⊓ X) = G.real X Y := by simp [real]
theorem real_map_left (f : M →ₗ[Λ] N) (X : Submodule Λ M) (Y) : G.real (X.map f) Y = G.real X (Y.comap f) := by simp [real, G.map_left]

theorem real_mono (h : X ≤ X') (k : Y' ≤ Y) (fin : G X' Y' ≠ ∞ := by finiteness) : G.real X Y ≤ G.real X' Y' := ENNReal.toReal_mono fin (G.mono h k)
@[gcongr] theorem real_mono' [G.IsFinite M] (h : X ≤ X') (k : Y' ≤ Y) : G.real X Y ≤ G.real X' Y' := G.real_mono h k

theorem toReal_of_add {a b c : ℝ≥0∞} (h : a + b = c) (fin : c ≠ ∞ := by finiteness) : a.toReal + b.toReal = c.toReal := by
  rw [← h, ENNReal.add_ne_top] at fin; rw [← h, ENNReal.toReal_add fin.1 fin.2]

theorem real_add_of_le (h : Y ≤ X) (k : Z ≤ Y) (fin : G X Z ≠ ∞ := by finiteness) : G.real X Y + G.real Y Z = G.real X Z :=
  toReal_of_add (G.add_of_le h k)

theorem real_sup_left (X X' Y : Submodule Λ M) (fin : G (X ⊔ X') Y ≠ ∞ := by finiteness) : G.real (X ⊔ X') Y = G.real X Y + G.real X' (X ⊔ Y) :=
  (toReal_of_add (G.sup_left ..).symm).symm

theorem real_inf_right (X Y Y' : Submodule Λ M) (fin : G X (Y ⊓ Y') ≠ ∞ := by finiteness) : G.real X (Y ⊓ Y') = G.real X Y + G.real (X ⊓ Y) Y' :=
  (toReal_of_add (G.inf_right ..).symm).symm

theorem real_triangle (X Y Z : Submodule Λ M) (h : G X Y ≠ ∞ := by finiteness) (k : G Y Z ≠ ∞ := by finiteness) :
    G.real X Z ≤ G.real X Y + G.real Y Z := ENNReal.toReal_le_add (G.triangle ..) h k

theorem real_sup_sup (X X' Y Y' : Submodule Λ M) (h : G X Y ≠ ∞ := by finiteness) (k : G X' Y' ≠ ∞ := by finiteness) :
    G.real (X ⊔ X') (Y ⊔ Y') ≤ G.real X Y + G.real X' Y' := ENNReal.toReal_le_add (G.sup_sup ..) h k

theorem real_inf_inf (X X' Y Y' : Submodule Λ M) (h : G X Y ≠ ∞ := by finiteness) (k : G X' Y' ≠ ∞ := by finiteness) :
    G.real (X ⊓ X') (Y ⊓ Y') ≤ G.real X Y + G.real X' Y' := ENNReal.toReal_le_add (G.inf_inf ..) h k

theorem real_map_add_ker (f : M →ₗ[Λ] N) (X : Submodule Λ M) (fin : G X ⊥ ≠ ∞ := by finiteness) :
    G.real (X.map f) ⊥ + G.real (X ⊓ f.ker) ⊥ = G.real X ⊥ := toReal_of_add (G.map_add_ker ..)

end QuaternionForms.Gauge
