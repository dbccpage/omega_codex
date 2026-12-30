import Gln.GaussianModel.Ramanujan.FormalSchemes.RankRings.Main
import Mathlib.Topology.Neighborhoods
import Mathlib.Tactic.Module

namespace RamanujanBound.Formal.Count
open Submodule Topology ENNReal
variable {R A B Z : Type*} [Ring R] [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]

section
variable [RankRing R] {P P' Q Q' : Submodule R A}

noncomputable def rel (P Q : Submodule R A) : ℝ≥0∞ := dim R (P.map Q.mkQ)

theorem dim_map_le_map {C : Type*} [AddCommGroup C] [Module R C] {f : A →ₗ[R] B} {g : A →ₗ[R] C} (h : ∀ a ∈ P, g a = 0 → f a = 0) :
    dim R (P.map f) ≤ dim R (P.map g) := by
  rw [← LinearMap.range_domRestrict, ← LinearMap.range_domRestrict, ← dim_congr (LinearMap.quotKerEquivRange _),
    ← dim_congr (LinearMap.quotKerEquivRange _)]
  exact dim_le_of_surjective _ (factor_surjective (p := (g.domRestrict P).ker) (p' := (f.domRestrict P).ker) fun a => h a a.2)

theorem rel_ker (f : A →ₗ[R] B) : rel P f.ker = dim R (P.map f) := le_antisymm (dim_map_le_map (by simp)) (dim_map_le_map (by simp))

theorem rel_map (f : A →ₗ[R] B) (Q : Submodule R B) : rel (P.map f) Q = rel P (Q.comap f) := by
  rw [rel, ← map_comp, ← rel_ker, LinearMap.ker_comp, ker_mkQ]

theorem rel_mono (h : P ≤ Q ⊔ P') : rel P Q ≤ rel P' Q := dim_mono (by rwa [map_le_iff_le_comap, comap_map_mkQ])

theorem rel_anti (h : ∀ a ∈ P, a ∈ Q' → a ∈ Q) : rel P Q ≤ rel P Q' := dim_map_le_map (by simpa)

theorem rel_eq_zero (h : P ≤ Q) : rel P Q = 0 := by
  rw [rel, LinearMap.le_ker_iff_map.1 (by rwa [ker_mkQ])]; simp

theorem rel_add (h : Q ≤ Q') : rel P Q = rel P Q' + rel (P ⊓ Q') Q := by
  rw [rel, ← dim_map_add (factor h), ← map_comp, factor_comp_mk, map_inf_eq_map_inf_comap, ← LinearMap.ker_comp, factor_comp_mk, ker_mkQ]
  rfl

theorem rel_le_rel (Γ : Submodule R (A × B)) {P' Q' : Submodule R B} (h : ∀ a ∈ P, ∃ b ∈ P', (a, b) ∈ Γ)
    (i : ∀ a b, (a, b) ∈ Γ → b ∈ Q' → a ∈ Q) : rel P Q ≤ rel P' Q' :=
  let Δ := Γ ⊓ P'.comap (.snd R A B)
  calc rel P Q ≤ rel (Δ.map (.fst R A B)) Q := rel_mono fun a m => let ⟨b, n, g⟩ := h a m; mem_sup_right ⟨(a, b), ⟨g, n⟩, rfl⟩
    _ ≤ rel (Δ.map (.snd R A B)) Q' := by rw [rel_map, rel_map]; exact rel_anti fun a m => i _ _ m.1
    _ ≤ _ := rel_mono (le_sup_of_le_right (map_le_iff_le_comap.2 inf_le_right))

theorem rel_le_of_comap (f : A →ₗ[R] B) {P' Q' : Submodule R B} (h : ∀ a ∈ P, f a ∈ P') (i : ∀ a ∈ P, f a ∈ Q' → a ∈ Q) : rel P Q ≤ rel P' Q' :=
  (rel_anti (Q' := Q'.comap f) i).trans ((rel_map f Q').ge.trans (rel_mono (le_sup_of_le_right (map_le_iff_le_comap.2 h))))

theorem rel_inf_le : rel P (Q ⊓ Q') ≤ rel P Q + rel P Q' := by
  rw [rel_add inf_le_left]; gcongr
  exact rel_le_of_comap .id (fun _ h => h.1) fun _ h m => ⟨h.2, m⟩

theorem rel_iInf_le {ι : Type*} [Fintype ι] (Q : ι → Submodule R A) : rel P (⨅ i, Q i) ≤ ∑ i, rel P (Q i) := by
  rw [← Finset.inf_univ_eq_iInf]
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => simp [rel_eq_zero]
  | cons i s _ h => rw [Finset.inf_cons, Finset.sum_cons]; exact rel_inf_le.trans (by gcongr)

theorem rel_le_card {s : Finset A} (h : P ≤ Q ⊔ span R s) : rel P Q ≤ s.card * dim R R :=
  (rel_mono h).trans ((dim_map_le ..).trans (dim_span_le s))

end

variable [TopologicalSpace Z] (G : Z → Submodule R A) (K : Submodule R A)

def cousin : Submodule R (Z → A) where
  carrier := {F | ∀ x, ∀ᶠ y in 𝓝 x, F x - F y ∈ G y}
  zero_mem' := by simp
  add_mem' f g x := by filter_upwards [f x, g x] with y a b; simpa [add_sub_add_comm] using add_mem a b
  smul_mem' c _ f x := (f x).mono fun y a => by simpa [smul_sub] using smul_mem _ c a

def solved : Submodule R (Z → A) where
  carrier := {F | ∃ E ∈ K, ∀ x, F x - E ∈ G x}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨_, e, f⟩ ⟨_, e', g⟩ => ⟨_, add_mem e e', fun x => by simpa [add_sub_add_comm] using add_mem (f x) (g x)⟩
  smul_mem' c _ := fun ⟨_, e, f⟩ => ⟨_, smul_mem _ c e, fun x => by simpa [smul_sub] using smul_mem _ c (f x)⟩

variable [RankRing R]

noncomputable def h1 : ℝ≥0∞ := rel (cousin G) (solved G K)

theorem rel_le_h1 : rel ⊤ (K ⊔ ⨅ x, G x) ≤ h1 G K :=
  rel_le_of_comap (.pi fun _ => .id) (fun a _ x => by simp) fun a _ ⟨E, e, h⟩ => mem_sup.2 ⟨E, e, a - E, (mem_iInf _).2 h, by simp⟩

variable {G K}

theorem h1_eq_zero (h : ∀ x, G x = ⊤) : h1 G K = 0 := rel_eq_zero fun _ _ => ⟨0, by simp [h]⟩

theorem h1_le_top (h : K ⊔ ⨅ x, G x = ⊤) : h1 G K ≤ h1 G ⊤ := rel_anti fun F _ ⟨E, e, f⟩ => by
  obtain ⟨a, m, b, n, rfl⟩ := mem_sup.1 (h ▸ e)
  exact ⟨a, m, fun x => by convert add_mem (f x) ((mem_iInf _).1 n x) using 1; abel⟩

variable (G) in
def IsSheaf : Prop := ∀ x, ∀ a ∈ G x, ∀ᶠ y in 𝓝 x, a ∈ G y

omit [RankRing R] in
theorem IsSheaf.exists_cousin (o : IsSheaf G) {t : A →ₗ[R] A} {F : Z → A} (f : F ∈ cousin G) {E : A} (h : ∀ x, F x - E ∈ G x ⊔ t.range) :
    ∃ H ∈ cousin fun x => (G x).comap t, ∀ x, F x - t (H x) - E ∈ G x := by
  have (x : Z) : ∃ a, F x - t a - E ∈ G x := by
    obtain ⟨b, m, _, ⟨a, rfl⟩, e⟩ := mem_sup.1 (h x)
    exact ⟨a, by rwa [sub_right_comm, ← e, add_sub_cancel_right]⟩
  choose H h using this
  refine ⟨H, fun x => ?_, h⟩
  filter_upwards [f x, o x _ (h x)] with y a b
  rw [Submodule.mem_comap, map_sub]
  convert add_mem (sub_mem a b) (h y) using 1; abel

theorem IsSheaf.h1_le (o : IsSheaf G) (t : A →ₗ[R] A) : h1 G K ≤ h1 (fun x => G x ⊔ t.range) K + h1 (fun x => (G x).comap t) (K.comap t) := by
  rw [h1, rel_add (Q := solved G K) (Q' := solved (fun x => G x ⊔ t.range) K) fun F ⟨E, e, h⟩ => ⟨E, e, fun x => mem_sup_left (h x)⟩]
  refine add_le_add (rel_mono fun F f => mem_sup_right fun x => (f x).mono fun _ h => mem_sup_left h)
    ((rel_mono (P' := (cousin fun x => (G x).comap t).map (t.compLeft Z)) ?_).trans ?_)
  · rintro F ⟨f, E, e, h⟩
    obtain ⟨H, m, h⟩ := o.exists_cousin f h
    exact mem_sup.2 ⟨F - t.compLeft Z H, ⟨E, e, h⟩, _, mem_map_of_mem m, sub_add_cancel ..⟩
  · rw [rel_map]
    exact rel_anti fun H _ ⟨E, e, h⟩ => ⟨t E, e, fun x => by simpa using h x⟩

omit [RankRing R] in
theorem IsSheaf.exists_lift (o : IsSheaf G) {t : A →ₗ[R] A} (v : cousin (fun x => (G x).comap t) ≤ solved (fun x => (G x).comap t) ⊤) {a : A}
    (h : ∀ x, a ∈ G x ⊔ t.range) : ∃ b, ∀ x, a - t b ∈ G x := by
  obtain ⟨H, m, h⟩ := o.exists_cousin (F := fun _ => a) (E := 0) (t := t) (fun x => by simp) (by simpa)
  obtain ⟨b, -, e⟩ := v m
  exact ⟨b, fun x => by simpa using add_mem (h x) (Submodule.mem_comap.1 (e x))⟩

end RamanujanBound.Formal.Count
