import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.Defs

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Near.Second

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Filter
open Products (GradedSubmodules)

variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R] [BigLength R] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {M N M' N' : GrMod 𝒜 (ModuleCat.{0} R)} {C : Set G} (ρ : Hall.Angles.RankFn (𝔸.Mod R))

open Classical in
noncomputable def rankOf (u : M ⟶ N) : ℝ :=
  if h : isFin _ ((𝔸.of R).obj M) ∧ isFin _ ((𝔸.of R).obj N) then ρ.r (A := ⟨_, h.1⟩) (B := ⟨_, h.2⟩) (ObjectProperty.homMk ((𝔸.of R).map u)) else 0

theorem rankOf_eq (u : M ⟶ N) (p q) : rankOf ρ u = ρ.r (A := ⟨_, p⟩) (B := ⟨_, q⟩) (ObjectProperty.homMk ((𝔸.of R).map u)) := dite_eq_left (And.intro p q)

variable (large : ∀ a, ∃ n : ℕ, n • 𝔸.h + a ∈ C)

include large

theorem negligible_of_large (h : ∀ a ∈ C, IsZero (M.obj a)) : 𝔸.negligible R M := negligible_of_imageLength fun _ a => (large a).imp fun _ m =>
  le_zero_iff.1 ((imageLength_le_tgt _).trans (elength_zero (h _ m)).le)

theorem isIso_of_large (f : M ⟶ N) (h : ∀ a ∈ C, IsIso (f.app a)) : IsIso ((𝔸.of R).map f) := (isIso_of_iff f).2
  ⟨negligible_of_large large fun a m => have := h a m; (isZero_kernel_of_mono (f.app a)).of_iso (PreservesKernel.iso (GrMod.eval _ _ a) f),
    negligible_of_large large fun a m => have := h a m; (isZero_cokernel_of_epi (f.app a)).of_iso (PreservesCokernel.iso (GrMod.eval _ _ a) f)⟩

theorem rankOf_congr {u : M ⟶ N} {v : M' ⟶ N'} (i : M ⟶ M') (j : N ⟶ N') (a : ∀ a ∈ C, IsIso (i.app a)) (b : ∀ a ∈ C, IsIso (j.app a)) (e : u ≫ j = i ≫ v) (p q) :
    rankOf ρ v = ρ.r (A := ⟨_, p⟩) (B := ⟨_, q⟩) (ObjectProperty.homMk ((𝔸.of R).map u)) := by
  let x := @asIso _ _ _ _ _ (isIso_of_large large i a)
  let y := @asIso _ _ _ _ _ (isIso_of_large large j b)
  rw [rankOf_eq ρ v (isFin.of_iso p x) (isFin.of_iso q y), ← ρ.iso_comp (ObjectProperty.isoMk _ (X := ⟨_, p⟩) (Y := ⟨_, isFin.of_iso p x⟩) x).hom]
  exact .trans (congrArg ρ.r (ObjectProperty.hom_ext _ (((𝔸.of R).map_comp ..).symm.trans (((𝔸.of R).congr_map e.symm).trans ((𝔸.of R).map_comp ..)))))
    (ρ.comp_iso _ (ObjectProperty.isoMk _ (X := ⟨_, q⟩) (Y := ⟨_, isFin.of_iso q y⟩) y).hom)

theorem rankOf_half (ray : ∀ n : ℕ, n • 𝔸.h ∈ C) (good : ∀ a ∈ C, 𝔸.Good M a) (fin) (bounded : ∀ E : 𝔸.Mod R, ∀ᶠ j : ℤ in cofinite, ρ.dim (E⟦j⟧) = 0)
    (zero : ∀ j ≠ (0 : ℤ), ρ.dim ((⟨(𝔸.of R).obj M, fin⟩ : 𝔸.Mod R)⟦j⟧) = 0) {d : M ⟶ M} (sq : ∀ a v, d.app a (d.app a v) = 0) (ex : ∀ a ∈ C, Function.Exact (d.app a) (d.app a)) :
    2 * rankOf ρ d = rankOf ρ (𝟙 M) := by
  let K : GradedSubmodules M := ⟨fun a => (d.app a).hom.ker, fun a b x v z => congr($(d.comm a b x) v).trans ((congrArg (M.act a b x) z).trans (map_zero _))⟩
  let p : M ⟶ GradedSubmodules.mod K := ⟨fun a => ModuleCat.ofHom ((d.app a).hom.codRestrict _ (sq a)), fun a b x =>
    ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext congr($(d.comm a b x) v))⟩
  let W : ShortComplex _ := .mk (GradedSubmodules.incl K) p (GrMod.hom_ext fun _ => ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext v.2))
  have h (a) (m : a ∈ C) : (W.map (GrMod.eval _ _ a)).ShortExact := .mk' ((ShortComplex.moduleCat_exact_iff _).2 fun v z => ⟨⟨v, congrArg Subtype.val z⟩, rfl⟩)
    ((ModuleCat.mono_iff_injective _).2 Subtype.val_injective) ((ModuleCat.epi_iff_surjective _).2 fun v => ((ex a m v.1).1 v.2).imp fun _ => Subtype.ext)
  have t : IsTri ((𝔸.of R).map (GradedSubmodules.incl K)) ((𝔸.of R).map p) := 𝔸.isTri_of_short (S := W)
    ⟨negligible_of_large large fun a m => (@isZero_kernel_of_mono _ _ _ _ _ _ (h a m).mono_f _).of_iso (PreservesKernel.iso (GrMod.eval _ _ a) W.f),
      negligible_of_large large fun a m => ((ShortComplex.exact_iff_isZero_homology _).1 (h a m).exact).of_iso (W.mapHomologyIso (GrMod.eval _ _ a)).symm,
      negligible_of_large large fun a m => (@isZero_cokernel_of_epi _ _ _ _ _ _ (h a m).epi_g _).of_iso (PreservesCokernel.iso (GrMod.eval _ _ a) W.g)⟩
  have out (n : ℕ) (j) (z : j ≠ 0) : ((𝔸.of R).obj (GradedSubmodules.mod K)).hl (n • 𝔸.h) j = 0 := by
    obtain l | l := z.lt_or_gt; exact cohomologyLength_of_obj_eq_zero _ _ (.inl l)
    induction k : (r + 1 - j).toNat generalizing j with
    | zero => exact cohomologyLength_of_obj_eq_zero _ _ (by omega)
    | succ _ ih => grw [← le_zero_iff, cohomologyLength_le_add t.isExt.rot, cohomologyLength_shift₂, cohomologyLength_of_good₂ (good _ (ray n)), ih (j + 1) (by omega) (by omega) (by omega), ite_eq_right z, add_zero]
  have small : isFin _ ((𝔸.of R).obj (GradedSubmodules.mod K)) := (esize_eq 0 fun j l n _ => out n j (abs_pos.1 l)).trans_lt <| ENNReal.sum_lt_top.2 fun n _ => by
    grw [tsum_eq_single 0 (out n), cohomologyLength_le_add t.isExt.inv, cohomologyLength_shift₂, out n _ (by simp), zero_add, ENNReal.le_tsum (f := Large.hl _ _) 0, (𝔸.exists_tsum_cohomologyLength_le _).choose_spec]
    exact ENNReal.mul_lt_top (by simp) fin
  let X : 𝔸.Mod R := ⟨_, fin⟩
  let Y : 𝔸.Mod R := ⟨_, small⟩
  obtain ⟨i, q, t, e⟩ : ∃ (i : Y ⟶ X) (q : X ⟶ Y), IsTri i q ∧ rankOf ρ d = ρ.r (q ≫ i) := ⟨ObjectProperty.homMk _, ObjectProperty.homMk _, FinPart.isTri_iff.2 t,
    (rankOf_eq ρ d fin fin).trans (congrArg ρ.r (ObjectProperty.hom_ext _ ((𝔸.of R).map_comp p (GradedSubmodules.incl K))))⟩
  have vanish {s : ℤ} (z : s ≠ 0) (l : ∀ j, ρ.dim (Y⟦j⟧) ≤ ρ.dim (X⟦j⟧) + ρ.dim (Y⟦s⟧⟦(j : ℤ)⟧)) : ρ.dim (Y⟦s⟧) = 0 := by
    have mono : Monotone fun n : ℕ => ρ.dim (Y⟦(n + 1) * s⟧) := monotone_nat_of_le_succ fun n => (l _).trans <| by
      rw [zero _ (mul_ne_zero (by omega) z), zero_add]; exact (ρ.dim_iso ((shiftFunctorAdd' _ s _ _ (by push_cast; ring)).app Y)).ge
    obtain ⟨n, k⟩ := ((Function.Injective.tendsto_cofinite (f := fun n : ℕ => (n + 1) * s) fun _ _ => by simp [z]).eventually (bounded Y)).exists
    exact le_antisymm (by simpa [k] using mono n.zero_le) (ρ.dim_nonneg _)
  have a := ρ.inj' t (vanish (by simp) fun j => (ρ.dim_le (t.isExt.inv.shift j)).trans (add_comm ..).le)
  have b := ρ.onto' t (vanish (by simp) fun j => ρ.dim_le (t.isExt.rot.shift j))
  rw [e, ρ.comp_inj q a, two_mul, rankOf_eq ρ _ fin fin, (𝔸.of R).map_id]
  exact (congrArg (· + _) (b.trans a.symm)).trans (ρ.exact t)

end FormsAsCovers.Summit.Near.Second
