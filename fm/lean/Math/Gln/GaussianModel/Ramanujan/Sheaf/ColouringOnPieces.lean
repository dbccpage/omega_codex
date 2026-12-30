import Gln.GaussianModel.Ramanujan.Sheaf.RankBounds
import Gln.GaussianModel.Ramanujan.Sheaf.RayOfDegrees
import Gln.GaussianModel.Ramanujan.Variety.Points.Support

namespace RamanujanBound
open CategoryTheory Limits Variety Filter TensorProduct
noncomputable section

variable {k : Type} [CommRing k] {X : Variety k} {J J' : Ideal X.A} {U V V' : X.Mod} {o : U} {g : X.G}

namespace Variety

structure Mod.Cyclic (U : X.Mod) (o : U) (J : Ideal X.A) : Prop where
  mem : o ∈ U.deg 0
  gen (u : U) : ∃ x : X.A, x • o = u
  ker {x : X.A} : x • o = 0 ↔ x ∈ J

theorem cyclic_quot (J : Ideal X.A) [X.Homog J] : (X.O.quot J).Cyclic (Submodule.Quotient.mk 1) J :=
  have e (x : X.A) : x • (Submodule.Quotient.mk 1 : X.O.quot J) = Submodule.Quotient.mk x := congrArg Submodule.Quotient.mk (mul_one x)
  ⟨⟨_, X.one_mem, rfl⟩, fun u => (Submodule.Quotient.mk_surjective _ u).imp fun x => (e x).trans, by simp only [e, Submodule.Quotient.mk_eq_zero, implies_true]⟩

abbrev shrink [X.Homog J] [X.Homog J'] (l : J ≤ J') : X.O.quot J ⟶ X.O.quot J' := Mod.quotMap (𝟙 X.O) J J' l

namespace Mod.Cyclic
variable (c : U.Cyclic o J) {P : Type} [AddCommGroup P] [Module X.A P]
include c

theorem ext {v w : U →ₗ[X.A] P} (e : v o = w o) : v = w := LinearMap.ext fun u => by obtain ⟨x, rfl⟩ := c.gen u; simp [e]

theorem exists_lin (p : P) (z : ∀ x ∈ J, x • p = 0) : ∃ w : U →ₗ[X.A] P, w o = p := by
  let e := (LinearMap.toSpanSingleton X.A U o).quotKerEquivOfSurjective c.gen
  refine ⟨Submodule.liftQ _ (.toSpanSingleton X.A P p) (fun x h => z x (c.ker.1 h)) ∘ₗ e.symm.toLinearMap, ?_⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, (e.symm_apply_eq (y := Submodule.Quotient.mk 1)).2 (one_smul X.A o).symm]
  exact one_smul X.A p

theorem mem_homDeg {w : U →ₗ[X.A] V} (h : w o ∈ V.deg g) : w ∈ U.homDeg V g := fun a u hu => by
  obtain ⟨x, rfl⟩ := c.gen u
  rw [← U.proj_of_mem hu, U.proj_smul_right c.mem, map_smul]
  exact V.smul_mem' (X.O.proj_mem ..) h

theorem exists_hom {o' : V} (c' : V.Cyclic o' J') (l : J ≤ J') : ∃ w : U ⟶ V, w o = o' :=
  let ⟨w, e⟩ := c.exists_lin o' fun _ m => c'.ker.2 (l m)
  ⟨⟨w, fun h => V.mem_of_eq (c.mem_homDeg (w := w) (g := 0) (e ▸ c'.mem) _ _ h) (add_zero _)⟩, e⟩
end Mod.Cyclic
end Variety

variable [X.Projective] {C : Type} [SmallCategory C] [Abelian C] {E : X.Sheaf C}

namespace Variety.Mod.Cyclic
open GrMod
variable [Module.Finite X.A U] [Module.Finite X.A V] [Module.Finite X.A V'] (c : U.Cyclic o J) (z : J ≤ Module.annihilator X.A V) [HasSat .univ (E.tensor V)]
include c z

omit [X.Projective] [Module.Finite X.A U] [Module.Finite X.A V] in
theorem exists_mul (v : V) : ∃ w : U →ₗ[X.A] V, w o = v := c.exists_lin v fun _ m => Module.mem_annihilator.1 (z m) v

theorem sec_ext [HasSat .univ (E.tensor V')] {f f' : (E.sec V).el →ₗ[X.A] (E.sec V').el}
    (e : ∀ (w : U →ₗ[X.A] V) q, f (E.secLin w q) = f' (E.secLin w q)) (m) : f m = f' m :=
  LinearMap.congr_fun (GrMod.sec_ext fun v m => by obtain ⟨w, rfl⟩ := c.exists_mul z v; simpa using e w (E.sectionOfElement U (o ⊗ₜ m))) m

theorem exists_end (e : E.sec U ⟶ E.sec U) : ∃ f : E.sec V ⟶ E.sec V, ∀ (w : U →ₗ[X.A] V) q, f.el (E.secLin w q) = E.secLin w (e.el q) := by
  choose μ hμ using c.exists_mul z
  obtain ⟨p, hp⟩ : ∃ p : V ⊗[X.A] (E.sec U).el →ₗ[X.A] (E.sec V).el, ∀ v q, p (v ⊗ₜ q) = E.secLin (μ v) q :=
    ⟨TensorProduct.lift ⟨⟨fun v => E.secLin (μ v), fun v w => (congrArg _ (c.ext (by simp [hμ]))).trans (E.secLin_add ..)⟩,
      fun x v => (congrArg E.secLin (c.ext (by simp [hμ]))).trans (E.secLin_smul x (μ v))⟩, fun _ _ => rfl⟩
  let P : V.tensor (E.sec U).el ⟶ (E.sec V).el := ofHom _ _ p fun g =>
    (Submodule.span_le (p := ((E.sec V).el.deg g).comap (p.restrictScalars k))).2 <| by
      rintro _ ⟨a, b, v, hv, q, hq, rfl, rfl⟩
      simpa [hp, add_comm] using E.secLin_mem (c.mem_homDeg (w := μ v) (g := a) (by rwa [hμ])) _ _ hq
  let j := E.sectionOfElement U ∘ₗ TensorProduct.mk X.A U E.el o
  have s : X.SurjOn .univ j := (E.isoOn_sectionOfElement U).surj.comp <| .of_surjective fun t => by
    induction t with
    | tmul u m => obtain ⟨x, rfl⟩ := c.gen u; exact ⟨x • m, (smul_tmul ..).symm⟩
    | add _ _ a b => exact (TensorProduct.mk X.A U E.el o).range.add_mem a b
  have i : X.IsoOn .univ p :=
    .of_comp_right ((ext' (by simp [j, hp, hμ]) : E.sectionOfElement V = p ∘ₗ j.lTensor V) ▸ E.isoOn_sectionOfElement V) (s.lTensor V)
  refine (exists_hom_of_isoOn (q := P) i (saturated _ _) (Mod.tensorMap (𝟙 V) e.el ≫ P) fun r t => ?_).imp fun f h w q => ?_
  · have k t : p (((E.sec U).op _ r).hom.lTensor V t) = (E.sec V).op _ r (p t) := by induction t <;> simp [secLin_op, *]
    refine ⟨_, k t, .trans (congrArg p ?_) (k _)⟩
    change e.el.hom.lTensor V _ = LinearMap.lTensor V _ (e.el.hom.lTensor V t)
    simp only [← LinearMap.lTensor_comp_apply, ← hom_comp, op_comp_modMap]
  · rw [← c.ext (hμ (w o)), ← hp, ← hp]; exact h _

theorem exists_rank_le [SemiLength C] (good : (E.tensor V).el.Good g) : ∃ (n : ℕ) (d : Fin n → X.G), ∀ (e : E.sec U ⟶ E.sec U) (f : E.sec V ⟶ E.sec V),
    (∀ (w : U →ₗ[X.A] V) q, f.el (E.secLin w q) = E.secLin w (e.el q)) → rank (f.app g) ≤ ∑ i, rank (e.app (d i)) := by
  obtain ⟨n, d, v, hv, top⟩ := V.exists_generators (S := ⊤) Module.Finite.fg_top
  choose μ hμ using fun i => c.exists_mul z (v i)
  have m i : μ i ∈ U.homDeg V (g - (g - d i)) := c.mem_homDeg (by simpa [hμ] using hv i)
  refine ⟨n, (g - d ·), fun e f h => rank_le_sum_of_epi (fun i => E.secHom (μ i) _ g) (fun p z => ?_) fun i => obj_ext fun q => ?_⟩
  · have := isIso_toSat_app good
    refine zero_of_epi_comp ((E.tensor V).toSat.app g) (GrMod.tensor_ext fun a w _ => ?_)
    obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun X.A).1 (top.ge (Submodule.mem_top (x := w)))
    rw [map_sum, Preadditive.sum_comp, comp_zero]
    exact Finset.sum_eq_zero fun i _ => by rw [← hμ, ← map_smul, ← E.tmul_tensorHom'_assoc (m i), ← toSat_secHom_assoc, z]; simp
  · simp only [Functor.map_comp, ModuleCat.comp_apply, E.of_secHom (m i), ← modMap_of, h]
end Variety.Mod.Cyclic

variable [SemiLength C] {Γ Ω : Type} [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω] {π : X.Covering Γ} {𝒞 : Colours Ω} [𝒞.Invariant Γ] [E.RegularNear π.Z]

abbrev Variety.Covering.Piece.cyclic (T : π.Piece) (J : Ideal X.A) [X.Homog J] (h : X.zeros J ⊆ T.base) : π.Compact :=
  ⟨T, X.O.quot J, supp_quot_ring.trans_subset h⟩

namespace GrMod

theorem exists_colouring_of_cyclic {ι : Type*} (U : ι → π.Compact) (o : ∀ i, (U i).V) (J : ι → Ideal X.A) (c : ∀ i, (U i).V.Cyclic (o i) (J i))
    (all : ∀ (T : π.Piece) (I : Ideal X.A) [X.Homog I], X.zeros I ⊆ T.base → ∃ i, (U i).piece = T ∧ J i = I)
    (e : ∀ i, 𝒞 → (E.sec (U i).V ⟶ E.sec (U i).V)) (rules : ∀ i, SetRules (e i)) (bounded : ∀ i a, ∃ c, ∀ B, rank ((e i B).app a) ≤ c * 𝒞.mass B)
    (natural : ∀ (γ : Γ) i j (w : (U i).V ⟶ (U j).V), w (o i) = o j → (U j).piece ≤ γ • (U i).piece →
      ∀ B, e i B ≫ E.secMap w = E.secMap w ≫ e j (γ • B)) : ∃ c : E.Colouring π 𝒞, ∀ i, c.e (U i) = e i := by
  replace natural (γ : Γ) i j (w : (U i).V ⟶ (U j).V) (h : w (o i) = o j) (l : (U j).piece ≤ γ • (U i).piece) B q :
      E.secLin w.hom ((e i B).el q) = (e j (γ • B)).el (E.secLin w.hom q) := by
    simpa using congr(modMap (FreydMitchellEmbedding C) $(natural γ i j w h l B) q)
  choose n pn jn using fun V : π.Compact => all V.piece (Module.annihilator X.A V.V) (supp_eq_zeros.symm.trans_subset V.supp_le)
  choose f hf using fun V B => (c (n V)).exists_end (jn V).le (e (n V) B)
  have key V j (w : (U j).V →ₗ[X.A] V.V) (p : (U j).piece ≤ V.piece) (l : J (n V) ≤ J j) B q : (f V B).el (E.secLin w q) = E.secLin w ((e j B).el q) := by
    obtain ⟨r, h⟩ := (c _).exists_hom (c j) l
    refine LinearMap.congr_fun (sec_ext (f := (f V B).el.hom ∘ₗ E.secLin w) (f' := E.secLin w ∘ₗ (e j B).el.hom) fun u m => ?_) q
    obtain ⟨x, rfl⟩ := (c j).gen u
    simpa [secLin_comp, natural 1 _ _ r h (by simpa [pn]), h] using hf V B (w ∘ₗ r.hom) (E.sectionOfElement _ ((x • o _) ⊗ₜ m))
  have ext (V : π.Compact) {u v : E.sec V.V ⟶ E.sec V.V} (h : ∀ (w : (U (n V)).V →ₗ[X.A] V.V) q, u.el (E.secLin w q) = v.el (E.secLin w q)) : u = v :=
    hom_ext_el ((c (n V)).sec_ext (jn V).le h)
  refine ⟨⟨f, fun V => ⟨ext V ?_, fun A B => ext V ?_, fun d => ext V ?_⟩, fun V => ?_, fun {γ V V' u g} B m hu map => ?_⟩, fun i => funext fun B =>
    hom_ext_el fun q => by simpa using key (U i) i .id le_rfl (fun x h => (c i).ker.1 (Module.mem_annihilator.1 ((jn _).le h) _)) B q⟩
  · simp [hf, (rules _).top]
  · simp [hf, (rules _).inf]
  · simp [hf, (rules _).sup d]
  · obtain ⟨h, hh⟩ := Projective.exists_polarises (X := X)
    refine bounded_of_ray (g := 0) (saturated _ _) hh.ample
      ((eventually_large.1 (E.tensor V.V).isRegular h hh 0).mono fun _ good => ?_).frequently
    obtain ⟨_, d, le⟩ := (c (n V)).exists_rank_le (jn V).le good
    choose b hb using bounded (n V)
    exact ⟨∑ i, b (d i), fun B => (le _ _ (hf V B)).trans (by rw [Finset.sum_mul]; exact Finset.sum_le_sum fun _ _ => hb ..)⟩
  have : X.Homog (Module.annihilator X.A u.range) :=
    (fun N : X.Mod => (inferInstance : X.Homog (Module.annihilator X.A N))) (Mod.image (N := V'.V.twist g) ⟨u, hu _ _⟩)
  obtain ⟨j, p, ann⟩ := all _ (Module.annihilator X.A u.range) (supp_eq_zeros.symm.trans_subset map)
  obtain ⟨r, h⟩ := (c (n V)).exists_hom (c j) (by rw [jn, ann]; exact u.rangeRestrict.annihilator_le_of_surjective u.surjective_rangeRestrict)
  refine (c (n V)).sec_ext (jn V).le (f := E.secLin u ∘ₗ (f V B).el.hom) (f' := (f V' _).el.hom ∘ₗ E.secLin u) (fun w q => ?_) m
  obtain ⟨w', h'⟩ := (c j).exists_lin (u (w (o _))) fun x m => congrArg Subtype.val (Module.mem_annihilator.1 (ann.le m) ⟨_, _, rfl⟩)
  have s q : E.secLin u (E.secLin w q) = E.secLin w' (E.secLin r.hom q) := by
    simpa [secLin_comp] using congr(E.secLin $((c _).ext (v := u ∘ₗ w) (w := w' ∘ₗ r.hom) (by simp [h, h'])) q)
  simp [hf, s, natural γ _ _ r h (by simp [p, pn]),
    key V' j w' (by simp [p]) (by rw [jn, ann]; exact u.range.subtype.annihilator_le_of_injective Subtype.val_injective)]

theorem exists_colouring (e : ∀ (T : π.Piece) (J : Ideal X.A) [X.Homog J], X.zeros J ⊆ T.base → 𝒞 → (E.sec (X.O.quot J) ⟶ E.sec (X.O.quot J)))
    (rules : ∀ T J [X.Homog J] h, SetRules (e T J h)) (bounded : ∀ T J [X.Homog J] h a, ∃ c, ∀ B, rank ((e T J h B).app a) ≤ c * 𝒞.mass B)
    (natural : ∀ (γ : Γ) T T' J J' [X.Homog J] [X.Homog J'] h h' (l : J ≤ J'), T' ≤ γ • T →
      ∀ B, e T J h B ≫ E.secMap (shrink l) = E.secMap (shrink l) ≫ e T' J' h' (γ • B)) :
    ∃ c : E.Colouring π 𝒞, ∀ T J [X.Homog J] h, c.e (T.cyclic J h) = e T J h := by
  let ι := {p : π.Piece × Ideal X.A // X.Homog p.2 ∧ X.zeros p.2 ⊆ p.1.base}
  have (i : ι) := i.2.1
  refine (exists_colouring_of_cyclic (fun i : ι => i.1.1.cyclic i.1.2 i.2.2) _ _ (fun i => cyclic_quot i.1.2) (fun T I a b => ⟨⟨(T, I), a, b⟩, rfl, rfl⟩)
    (fun i => e _ _ i.2.2) (fun _ => rules _ _ _) (fun _ => bounded _ _ _) fun γ i j w h => ?_).imp fun c H T J a b => H ⟨(T, J), a, b⟩
  have l : i.1.2 ≤ j.1.2 := fun x m => (cyclic_quot _).ker.1 (by rw [← h, ← w.hom.map_smul]; exact (congrArg _ ((cyclic_quot _).ker.2 m)).trans w.hom.map_zero)
  obtain rfl : w = shrink l := Mod.hom_injective ((cyclic_quot _).ext h)
  exact natural γ _ _ _ _ _ _ l

end GrMod
end
end RamanujanBound
