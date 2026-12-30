import Mathlib

open Module Submodule CategoryTheory HomologicalComplex ModuleCat

namespace Weil

variable {K X Y : Type} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

section
variable {N : Submodule K X} {Z : Submodule K Y} {f : X →ₗ[K] Y} {x : Y}

theorem mem_sup_map_iff : x ∈ Z ⊔ N.map f ↔ ∃ c ∈ N, x - f c ∈ Z := by
  simp [sup_comm Z, mem_sup, ← eq_sub_iff_add_eq']

theorem lift_iff {c c' : X} (hc : c ∈ N ∧ x - f c ∈ Z) :
    c' ∈ N ∧ x - f c' ∈ Z ↔ c - c' ∈ N ⊓ Z.comap f := by
  simp [sub_mem_iff_right _ hc.1, ← add_mem_cancel_left (y := f c - f c') hc.2]

end

theorem exists_amalgam {V : Type} [AddCommGroup V] [Module K V] {e : V →ₗ[K] X} {g : V →ₗ[K] Y}
    {N Z} (same : comap e N = comap g Z) :
    ∃ (i : X →ₗ[K] X × Y) (j : Y →ₗ[K] X × Y), i ∘ₗ e = j ∘ₗ g ∧ N = i.ker ∧ Z = j.ker := by
  obtain ⟨_, compl⟩ := (N.prod Z ⊔ map (e.prod g) ⊤).exists_isCompl
  let q := projection _ _ compl.symm
  have kills (x y) : q (x, y) = 0 ↔ ∃ v, x - e v ∈ N ∧ y - g v ∈ Z := by
    simp [q, mem_sup_map_iff, -Submodule.map_top]
  refine ⟨q ∘ₗ .inl .., -q ∘ₗ .inr .., LinearMap.ext fun v ↦ ?_, ?_, ?_⟩
  ·
    simpa [eq_neg_iff_add_eq_zero, ← map_add, kills] using ⟨v, by simp⟩
  ·
    trans N ⊔ map e (comap g Z)
    · simp [← same, map_comap_le]
    simp [Submodule.ext_iff, kills, mem_sup_map_iff, and_comm]
  ·
    trans Z ⊔ map g (comap e N)
    · simp [same, map_comap_le]
    simp [Submodule.ext_iff, kills, mem_sup_map_iff]

noncomputable abbrev quotientRank (N B : Submodule K X) : Cardinal :=
  Module.rank K (_ ⧸ B.comap N.subtype)

variable {N B : Submodule K X}

theorem quotientRank_eq {N' B' : Submodule K Y} (φ : X →ₗ[K] Y) (map : N.map φ ≤ N')
    (ker : N ⊓ B'.comap φ = N ⊓ B) (onto : N' ≤ B' ⊔ N.map φ) :
    quotientRank N B = quotientRank N' B' := by
  refine (quotEquivOfEq _ _ ?_ ≪≫ₗ
    (mkQ _ ∘ₗ φ.restrict (map_le_iff_le_comap.1 map)).quotKerEquivOfSurjective ?_).rank_eq
  ·
    simpa [SetLike.ext_iff] using ker.symm
  ·
    simpa [Function.Surjective, Submodule.Quotient.forall, eq_comm, Submodule.Quotient.eq,
      SetLike.le_def, mem_sup_map_iff] using onto

theorem quotientRank_le_zero_iff : quotientRank N B ≤ 0 ↔ N ≤ B := by
  simp [rank_zero_iff]

variable {d : End K X} {N : ℤ → Submodule K X} {d' : End K Y} {N' : ℤ → Submodule K Y}
  (h : ∀ i j, i + 1 = j → ∀ x ∈ N i, d x ∈ N j ∧ d (d x) = 0)

variable (d N) in
@[reducible] noncomputable def subcomplex : CochainComplex (ModuleCat K) ℤ where
  X j := .of K (N j)
  d i j := if e : i + 1 = j then ofHom (d.restrict (h i j e · · |>.1)) else 0
  d_comp_d' := by
    rintro i _ _ rfl rfl
    ext x
    simp [h i _ rfl]

@[simps] noncomputable def subcomplexMap {h h'} (f : X →ₗ[K] Y)
    (map : ∀ j, ∀ x ∈ N j, f x ∈ N' j ∧ d' (f x) = f (d x)) :
    subcomplex d N h ⟶ subcomplex d' N' h' where
  f j := ofHom (f.restrict (map j · · |>.1))
  comm' := by
    rintro j _ rfl
    ext x
    simp [map j]

theorem rank_homology_subcomplex (j : ℤ) : Module.rank K ((subcomplex d N h).homology j) =
    quotientRank (N j ⊓ d.ker) ((N (j - 1)).map d) := by
  let C := subcomplex d N h
  calc _ = quotientRank (C.d j _).hom.ker (C.d _ j).hom.range :=
      (C.sc j).moduleCatHomologyIso.toLinearEquiv.rank_eq.trans
        (congrArg (Module.rank K <| _ ⧸ ·) (LinearMap.range_codRestrict ..))
    _ = _ := quotientRank_eq (N j).subtype ?_ ?_ (le_sup_of_le_right ?_)
  all_goals simp +contextual [C, SetLike.le_def, Subtype.ext_iff]

variable {T : ℤ → Y →ₗ[K] X} {O Z : ℤ → Submodule K Y}

variable (d N d' T O Z) in
structure Identifies : Prop where
  map (n) : (O n).map (T n) = N n
  ker (n) : O n ⊓ (T n).ker = Z n
  comm {n y} : y ∈ O n → d' y ∈ O (n + 1) ∧ T (n + 1) (d' y) = d (T n y)

namespace Identifies
variable (e : Identifies d N d' T O Z) (j : ℤ)
include e

theorem cocycles : O j ⊓ (Z (j + 1)).comap d' = O j ⊓ d.ker.comap (T j) := by
  ext y
  simp +contextual [← e.ker, e.comm]

theorem coboundaries : Z j ⊔ (O (j - 1)).map d' = O j ⊓ ((N (j - 1)).map d).comap (T j) := by
  ext y
  have lift (c) (hc : c ∈ O (j - 1)) : y - d' c ∈ Z j ↔ y ∈ O j ∧ d (T (j - 1) c) = T j y := by
    rw [← e.ker]
    grind [mem_inf, LinearMap.mem_ker, sub_mem_iff_left, e.comm hc]
  simp +contextual [mem_sup_map_iff, ← e.map, and_congr_right (lift _), and_left_comm, eq_comm]

theorem rank_eq : quotientRank (O j ⊓ (Z (j + 1)).comap d') (Z j ⊔ (O (j - 1)).map d') =
    quotientRank (N j ⊓ d.ker) ((N (j - 1)).map d) := by
  rw [e.cocycles, e.coboundaries, ← e.map j]
  exact quotientRank_eq (T j) map_inf_eq_map_inf_comap.ge (by simp +contextual [Submodule.ext_iff])
    (map_inf_eq_map_inf_comap.trans_le le_sup_right)

end Identifies

theorem acyclic_subcomplex :
    (subcomplex d N h).Acyclic ↔ ∀ j, N j ⊓ d.ker ≤ (N (j - 1)).map d := by
  simp [Acyclic, ExactAt, ShortComplex.moduleCat_exact_iff, Subtype.ext_iff, sc,
    shortComplexFunctor, shortComplexFunctor', SetLike.le_def]

end Weil
