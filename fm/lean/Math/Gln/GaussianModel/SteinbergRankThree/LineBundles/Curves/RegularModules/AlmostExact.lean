import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.LengthRules

noncomputable section
namespace SteinbergRankThree.Bundles.Curves.RegularModule
open Submodule LinearMap Function
universe u
variable {R V V' V'' : Type u} [Ring R] [Length R] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V'] [AddCommGroup V''] [Module R V'']
  {A B C D : Submodule R V} {A' B' : Submodule R V'} {f : V →ₗ[R] V'}

def Almost (A B : Submodule R V) : Prop := lenMod A B = 0

@[inherit_doc] scoped infix:50 " ⊑ " => Almost

theorem almost_ker : A ⊑ ker f ↔ len (A.map f) = 0 := by
  rw [Almost, lenMod, ← len_map (f := (ker f).liftQ f le_rfl) (ker_eq_bot.1 (ker_liftQ_eq_bot' _ _ rfl)), ← map_comp, liftQ_mkQ]

theorem almost_bot : A ⊑ ⊥ ↔ len A = 0 := by simpa using almost_ker (f := .id) (A := A)

theorem almost_comap : A ⊑ A'.comap f ↔ A.map f ⊑ A' := by rw [← A'.ker_mkQ, ← ker_comp, almost_ker, almost_ker, map_comp]

theorem almost_of_le (h : A ≤ B) : A ⊑ B := lenMod_of_le h

namespace Almost

@[refl] protected theorem refl (A : Submodule R V) : A ⊑ A := almost_of_le le_rfl

theorem right (h : A ⊑ B) (l : B ≤ C) : A ⊑ C := by
  have := (len_map_le (factor l) _).trans h.le
  rwa [← map_comp, factor_comp_mk, nonpos_iff_eq_zero] at this

theorem left (h : B ⊑ C) (l : A ≤ B) : A ⊑ C := nonpos_iff_eq_zero.1 ((len_mono (map_mono l)).trans h.le)

protected theorem map (h : A ⊑ B) (f : V →ₗ[R] V') : A.map f ⊑ B.map f := almost_comap.1 (h.right (le_comap_map f B))

protected theorem comap (h : A' ⊑ B') (f : V →ₗ[R] V') : A'.comap f ⊑ B'.comap f := almost_comap.2 (h.left (map_comap_le f A'))

theorem len_le (h : A ⊑ B) : len A ≤ len B := (len_mono le_sup_left).trans (by rw [← len_add_lenMod A B, h, add_zero])

protected theorem trans (h : A ⊑ B) (k : B ⊑ C) : A ⊑ C := nonpos_iff_eq_zero.1 ((h.map C.mkQ).len_le.trans k.le)

instance : @Trans (Submodule R V) _ _ Almost Almost Almost := ⟨Almost.trans⟩

protected theorem sup (h : A ⊑ C) (k : B ⊑ C) : A ⊔ B ⊑ C := by
  have := len_sup_add_inf (A.map C.mkQ) (B.map C.mkQ)
  simp_all [Almost, lenMod, Submodule.map_sup]

theorem inf_left (h : A ⊑ B) (C) : C ⊓ A ⊑ C ⊓ B := by simpa using (h.comap C.subtype).map C.subtype

protected theorem inf (h : A ⊑ B) (k : A ⊑ C) : A ⊑ B ⊓ C :=
  ((h.inf_left A).left (by simp)).trans ((k.inf_left B).left (inf_comm ..).le)

protected theorem iSup {ι : Type*} [Fintype ι] {A : ι → Submodule R V} (h : ∀ i, A i ⊑ B) : (⨆ i, A i) ⊑ B := by
  rw [← Finset.sup_univ_eq_iSup]
  exact Finset.sup_induction (p := (· ⊑ B)) (almost_of_le bot_le) (fun _ a _ b => a.sup b) fun i _ => h i

protected theorem pi {ι : Type} [Fintype ι] {V : ι → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] {A B : ∀ i, Submodule R (V i)}
    (h : ∀ i, A i ⊑ B i) : Submodule.pi .univ A ⊑ .pi .univ B := by
  classical
  rw [← iSup_map_single, ← iSup_map_single]
  exact .iSup fun i => ((h i).map _).right (le_iSup (fun i => (B i).map (single R V i)) i)

end Almost

def Acyclic (d : Module.End R V) (A : Submodule R V) : Prop := A.comap d ⊑ range d ⊔ A

variable {d : Module.End R V} {d' : Module.End R V'}

theorem acyclic_bot : Acyclic d ⊥ ↔ ker d ⊑ range d := by simp [Acyclic]

theorem Acyclic.congr (h : Acyclic d A) (k : A ⊑ B) (l : B ⊑ A) : Acyclic d B :=
  ((l.comap d).trans h).trans ((almost_of_le le_sup_left).sup (k.right le_sup_right))

section
variable (c : f ∘ₗ d = d' ∘ₗ f)
include c

omit [Length R] in
theorem comap_swap (A') : comap d (comap f A') = comap f (comap d' A') := by rw [← comap_comp, c, comap_comp]

omit [Length R] in
theorem map_swap : (range d).map f = (range f).map d' := by rw [← range_comp, c, range_comp]

theorem acyclic_comap (s : ⊤ ⊑ range f) : Acyclic d (A'.comap f) ↔ Acyclic d' A' := by
  have e : range d ⊔ A'.comap f = ((range f).map d' ⊔ A').comap f := by
    rw [← map_swap c]; ext x; simp only [mem_sup, mem_comap, mem_map]
    exact ⟨fun ⟨a, m, b, k, e⟩ => ⟨_, ⟨a, m, rfl⟩, _, k, by simp [← e]⟩, fun ⟨_, ⟨a, m, h⟩, b, k, e⟩ => ⟨a, m, x - a, by simpa [← e, h], by simp⟩⟩
  rw [Acyclic, e, comap_swap c, almost_comap, map_comap_eq]
  refine ⟨fun h => (((s.left le_top).inf (.refl _)).trans h).right (sup_le_sup_right map_le_range _), fun h => (h.left inf_le_right).trans ?_⟩
  exact (((s.map d').left (by simp)).right le_sup_left).sup (almost_of_le le_sup_right)

theorem acyclic_ker : Acyclic d (ker f) ↔ range f ⊓ ker d' ⊑ (range f).map d' := by
  rw [Acyclic, ← comap_map_eq, ← comap_bot, comap_swap c, almost_comap, map_comap_eq, map_swap c]; rfl

end

variable (z : range d ≤ ker d)
include z

theorem exact_right (h : A ⊓ ker d ⊑ A.map d) (k : ker d ⊑ range d) : Acyclic d A := by
  refine (almost_comap.2 (h.left (by rw [map_comap_eq, inf_comm]; exact inf_le_inf_left _ z)) : A.comap d ⊑ comap d _).trans ?_
  rw [comap_map_eq]; exact (almost_of_le le_sup_right).sup (k.right le_sup_left)

theorem exact_left (h : ker d ⊑ range d) (k : Acyclic d A) : A ⊓ ker d ⊑ A.map d :=
  (h.inf_left A).trans (by simpa [map_comap_eq, inf_comm, Submodule.map_sup, le_ker_iff_map.1 z] using Almost.map k d)

theorem exact_middle (h : A ⊓ ker d ⊑ A.map d) (k : Acyclic d A) : ker d ⊑ range d := by
  refine ((Almost.left k (ker_le_comap d)).inf (.refl _)).trans ?_
  rw [sup_inf_assoc_of_le _ z]; exact (Almost.refl _).sup (h.right map_le_range)

end SteinbergRankThree.Bundles.Curves.RegularModule
