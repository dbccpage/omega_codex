import Gln.GaussianModel.Ramanujan.Sheaf.HilbertPolynomial
import Gln.GaussianModel.Ramanujan.Sheaf.RankBounds
import Gln.GaussianModel.Ramanujan.Sheaf.CompactPresentation

namespace RamanujanBound.GrMod
open CategoryTheory Limits Variety Filter

variable {k : Type} [CommRing k] {X : Variety k} {C D : Type} [SmallCategory C] [Abelian C] {E F H : X.Sheaf C} {a b g : X.G}

theorem shortExact_app {u : E ⟶ F} {v : F ⟶ H} (S : X.ShortExact u.el.hom v.el.hom) (x : E.el.Good a) (y : F.el.Good a) (z : H.el.Good a) :
    ∃ w, (ShortComplex.mk (u.app a) (v.app a) w).ShortExact := by
  have w m : (FreydMitchellEmbedding C).map (v.app a) ((FreydMitchellEmbedding C).map (u.app a) m) = 0 := by
    simpa using z.eq_zero (v.el.map_mem (u.el.map_mem (E.of_mem _ m))) (S.comp _)
  refine ⟨hom_ext_elements (FreydMitchellEmbedding C) (by simpa), .mk' ((exact_iff_elements (FreydMitchellEmbedding C) _).2 fun n => ⟨fun e => ?_, fun ⟨m, e⟩ => e ▸ w m⟩)
    ((mono_iff_elements (FreydMitchellEmbedding C) _).2 ((injective_iff_map_eq_zero _).2 fun m e => ?_)) ((epi_iff_elements (FreydMitchellEmbedding C) _).2 fun p => ?_)⟩
  · simpa [mem_deg] using Mod.Good.exact S x y (F.of_mem _ n) (by simpa using e)
  · simpa using x.eq_zero (E.of_mem _ m) (S.inj _ (by simpa using e))
  · simpa [mem_deg] using Mod.Good.surjOn S (x.higher 0) y z (H.of_mem _ p)

variable [X.Projective]

section
variable (E) {V V' V'' : X.Mod} [Module.Finite X.A V] [Module.Finite X.A V'] [Module.Finite X.A V''] [HasSat .univ (E.tensor V')]
  {u : V →ₗ[X.A] V'} {v : V' →ₗ[X.A] V''}

theorem secLin_comp_sectionOfElement (u : V →ₗ[X.A] V') : E.sectionOfElement V' ∘ₗ u.rTensor _ = E.secLin u ∘ₗ E.sectionOfElement V := LinearMap.ext (by simp)

theorem surjOn_secLin (h : X.SurjOn .univ u) : X.SurjOn .univ (E.secLin u) :=
  .of_comp (E.secLin_comp_sectionOfElement u ▸ (E.isoOn_sectionOfElement V').surj.comp (h.rTensor _))

theorem isoOn_secLin (h : X.IsoOn .univ u) : X.IsoOn .univ (E.secLin u) :=
  .of_comp_right (E.secLin_comp_sectionOfElement u ▸ (E.isoOn_sectionOfElement V').comp (h.rTensor _)) (E.isoOn_sectionOfElement V).surj

theorem exactOn_secLin [HasSat .univ (E.tensor V'')] (e : X.ExactOn .univ u v) (h : X.SurjOn .univ v) : X.ExactOn .univ (E.secLin u) (E.secLin v) := by
  rw [← (E.isoOn_sectionOfElement V).surj.exactOn_comp, ← secLin_comp_sectionOfElement, (E.isoOn_sectionOfElement V').exactOn_comp, ← secLin_comp_sectionOfElement,
    (E.isoOn_sectionOfElement V'').inj.exactOn_comp]
  exact e.rTensor _ h

theorem isIso_secHom [HasSat .univ (E.tensor V)] (hu : u ∈ V.homDeg V' (b - a)) (h : X.IsoOn .univ u) : IsIso (E.secHom u a b) := by
  have k (M N : X.Mod) (f : M →ₗ[X.A] N) (d : f ∈ M.homDeg N (b - a)) (s : X.SaturatedOn .univ M) (t : X.SaturatedOn .univ N) (i : X.IsoOn .univ f) :
      Function.Injective f ∧ ∀ n ∈ N.deg b, ∃ m ∈ M.deg a, f m = n :=
    have j := s.bijective (N := N.twist (b - a)) (f := ⟨f, d _ _⟩) t i
    ⟨j.1, fun n h => Mod.exists_preimage (N := N.twist (b - a)) ⟨f, d _ _⟩ (N.mem_of_eq h (add_sub_cancel a b).symm) (j.2 n)⟩
  have i := k _ _ _ (E.secLin_mem hu) (saturated _ _) (saturated _ _) (E.isoOn_secLin h)
  refine (isIso_iff_elements (FreydMitchellEmbedding C) _).2 ⟨fun m n e => of_injective _ _ a (i.1 (by simp only [← E.of_secHom hu, e])), fun n => ?_⟩
  obtain ⟨_, d, e⟩ := i.2 _ (of_mem _ _ n)
  obtain ⟨m, rfl⟩ := (mem_deg _ _).1 d
  exact ⟨m, of_injective _ _ b ((E.of_secHom hu m).trans e)⟩
end

namespace Colouring
variable [SemiLength C] {Γ Ω : Type} [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω] {π : X.Covering Γ} {𝒞 : Colours Ω} [𝒞.Invariant Γ]
  (c : E.Colouring π 𝒞) {U W : π.Compact} (V : π.Compact) (B : 𝒞) {σ : Type} [Fintype σ] [LinearOrder σ] {γ : Γ}

theorem isHilbert : X.IsHilbert (fun a => rank ((c.e V B).app a)) (c.euler V B) := have := c.regular; isHilbert_rank ((c.rules V).idem B)

theorem iterate_euler (S : X.System σ) : (fwdDiff S.deg)^[Fintype.card σ] (c.euler V B) = 0 :=
  have := c.regular; iterate_hilbert_rank ((c.rules V).idem B) S

theorem euler_sup {A B : 𝒞} (d : Disjoint A B) : c.euler V (A ⊔ B) = c.euler V A + c.euler V B :=
  (((c.isHilbert V A).add (c.isHilbert V B)).congr (.of_forall fun a => ((c.space V a).rules.rank_sup d).symm)).hilbert_eq

theorem euler_top : c.euler V ⊤ = (E.sec V.V).euler := hilbert_congr (.of_forall fun a => (c.space V a).rules.rank_top)

theorem euler_map [SmallCategory D] [Abelian D] [SemiLength D] (T : C ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    {w : ℝ} [Scales T w] : (c.map T).euler V B = w • c.euler V B :=
  have := c.regular
  (((c.isHilbert V B).smul w).congr (.of_forall fun a => (rank_map T _).symm.trans
    (rank_congr (asIso ((E.secIso V.V T).hom.app a)) (asIso ((E.secIso V.V T).hom.app a)) (congr_app (c.map_e T V B) a).symm).symm)).hilbert_eq

variable {V}

theorem euler_of_good (h : (E.sec V.V).el.Good a) : c.euler V B a = rank ((c.e V B).app a) :=
  have := c.regular; hilbert_rank_of_good ((c.rules V).idem B) h

theorem euler_of_good_tensor (h : (E.tensor V.V).el.Good a) : c.euler V B a = rank ((c.e V B).app a) :=
  have := c.regular; c.euler_of_good B (good_sat.2 h.higher)

theorem density_le_of_euler {d : ℝ} (h : (E.sec V.V).el.Good a) (l : ∀ B, c.euler V B a ≤ d * 𝒞.mass B) : (c.space V a).density ≤ d :=
  Coloured.density_le fun B => (c.euler_of_good B h).ge.trans (l B)

theorem abs_euler_le (S : X.System σ) {d : ℝ} (p : 0 ≤ d)
    (h : ∀ j < Fintype.card σ, (E.sec V.V).el.Good (a + (j + 1) • S.deg) ∧ (c.space V (a + (j + 1) • S.deg)).density ≤ d) :
    |c.euler V B a| ≤ 2 ^ Fintype.card σ * d * 𝒞.mass B := by
  rw [mul_assoc]
  refine Hilbert.abs_le_of_iterate (congrFun (c.iterate_euler V B S) a) (mul_nonneg p (by simp)) fun j l => ?_
  rw [c.euler_of_good B (h j l).1, abs_of_nonneg (rank_nonneg _)]
  exact Coloured.density_le_iff.1 (h j l).2 B

theorem exists_abs_euler_le (V : π.Compact) (a : X.G) : ∃ d, ∀ B, |c.euler V B a| ≤ d * 𝒞.mass B := by
  have := c.regular
  obtain ⟨n, S, _, good⟩ := exists_system_large (E.sec V.V).isRegular a
  exact ⟨_, fun B => c.abs_euler_le B S (Finset.sum_nonneg (by simp)) fun j l => ⟨good _ j.succ_ne_zero,
    Finset.single_le_sum (f := fun j : ℕ => (c.space V (a + (j + 1) • S.deg)).density) (by simp) (Finset.mem_range.2 l)⟩⟩

theorem euler_congr {u : V.V →ₗ[X.A] W.V} (hu : u ∈ V.V.homDeg W.V g) (m : V.IsMap γ W u) (i : X.IsoOn .univ u) (a : X.G) :
    c.euler V B a = c.euler W (γ • B) (a + g) := by
  have := c.regular
  refine congrFun (((c.isHilbert W (γ • B)).shift g).congr (.of_forall fun a => ?_)).hilbert_eq a
  replace hu : u ∈ V.V.homDeg W.V (a + g - a) := by simpa
  have := E.isIso_secHom hu i
  exact (rank_congr (asIso (E.secHom u a (a + g))) (asIso (E.secHom u a (a + g))) (c.isMap m hu B).symm).symm

theorem euler_null (h : X.Null V.V) : c.euler V B = 0 := by
  have := c.regular
  have z (m : (E.sec V.V).el) : m = 0 := (saturated _ _).eq_zero fun x _ => (Mod.notMem_supp _).1
    (fun m => h.supp_eq.le (supp_tensor_subset ((E.isoOn_sectionOfElement V.V).supp_eq.ge m)).1) m
  exact (IsHilbert.zero.congr (.of_forall fun a => by simp [show c.e V B = 0 from hom_ext_el fun _ => (z _).trans (z _).symm])).hilbert_eq

theorem euler_add' {u : U.V ⟶ V.V} {v : V.V ⟶ W.V} (m : U.IsMap 1 V u.hom) (m' : V.IsMap 1 W v.hom) (i : X.InjOn .univ (E.secMap u).el.hom)
    (e : X.ExactOn .univ u.hom v.hom) (s : X.SurjOn .univ v.hom) : c.euler V B = c.euler U B + c.euler W B := by
  have := c.regular
  refine (((c.isHilbert U B).add (c.isHilbert W B)).congr ?_).hilbert_eq
  filter_upwards [(E.sec U.V).isRegular, (E.sec V.V).isRegular, (E.sec W.V).isRegular] with a x y z
  obtain ⟨w, h⟩ := shortExact_app (v := E.secMap v) (.of_on i (by simpa using E.exactOn_secLin e s) (by simpa using E.surjOn_secLin s)) x y z
  let S : ShortComplex (Coloured 𝒞 C) := .mk (X₁ := c.space U a) (X₂ := c.space V a) (X₃ := c.space W a)
    ⟨(E.secMap u).app a, fun B => by simpa using congr_app (c.e_secMap m B) a⟩
    ⟨(E.secMap v).app a, fun B => by simpa using congr_app (c.e_secMap m' B) a⟩ (Coloured.hom_ext w)
  exact (Coloured.isAdditive_rank B S (ShortExact.reflects_shortExact_of_faithful (Coloured.forget 𝒞 C) h)).symm

theorem euler_add (flat : X.FlatOn π.Z E.el) {u : U.V ⟶ V.V} {v : V.V ⟶ W.V} (m : U.IsMap 1 V u.hom) (m' : V.IsMap 1 W v.hom)
    (i : X.InjOn π.Z u.hom) (e : X.ExactOn .univ u.hom v.hom) (s : X.SurjOn .univ v.hom) : c.euler V B = c.euler U B + c.euler W B :=
  have := c.regular; c.euler_add' B m m' (E.injOn_secMap flat U.supp_subset i) e s

end Colouring
end RamanujanBound.GrMod
