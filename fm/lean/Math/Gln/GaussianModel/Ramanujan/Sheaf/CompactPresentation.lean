import Gln.GaussianModel.Ramanujan.Sheaf.Colouring
import Gln.GaussianModel.Ramanujan.Variety.Points.LocalTriviality
import Gln.GaussianModel.Ramanujan.Variety.Points.TensorExactness
import Gln.GaussianModel.Ramanujan.Variety.Lefschetz.Basic

namespace RamanujanBound
open CategoryTheory Limits Function Variety TensorProduct
noncomputable section

variable {k : Type} [CommRing k] {X : Variety k} [X.Projective] {C : Type} [SmallCategory C] [Abelian C] {Γ : Type} [Group Γ] {π : X.Covering Γ}

namespace Variety.Covering

theorem exists_primary (V : X.Mod) [Module.Finite X.A V] (l : X.supp V ⊆ π.Z) (S : Submodule X.A V) [h : V.Homog S] :
    ∃ t : Finset (Submodule X.A V), t.inf id ≤ S ∧ ∀ P ∈ t, V.Homog P ∧ ∃ T : π.Piece, X.supp (V ⧸ P) ⊆ T.base := by
  classical
  induction S using IsNoetherian.induction generalizing h with | hgt S ih =>
  by_cases n : ∃ T : π.Piece, X.supp (V ⧸ S) ⊆ T.base
  · exact ⟨{S}, by simp, by simpa [h]⟩
  let R := (Module.annihilator X.A (V.quot S)).radical
  have : X.Homog (Module.annihilator X.A (V.quot S)) := (fun M : X.Mod => (inferInstance : X.Homog (Module.annihilator X.A M))) (V.quot S)
  have e : X.supp (V ⧸ S) = X.zeros R := supp_eq_zeros.trans zeros_radical.symm
  have mem {a} : a ∈ R ↔ ∃ n : ℕ, ∀ v : V, a ^ n • v ∈ S := exists_congr fun n =>
    Module.mem_annihilator.trans ((Submodule.Quotient.mk_surjective S).forall.trans (forall_congr' fun _ => Submodule.Quotient.mk_eq_zero S))
  have rel : ¬ X.irr ≤ R := fun h => n ⟨⊥, e.le.trans fun x z => (x.relevant (h.trans z)).elim⟩
  obtain ⟨s, t, st, ns, nt⟩ : ∃ s t : X.Form, s.val * t.val ∈ R ∧ s.val ∉ R ∧ t.val ∉ R := by
    contrapose! n
    have := isPrime_of_forms (I := R) (fun h => rel (h ▸ le_top)) fun s t h => or_iff_not_imp_left.2 (n s t h)
    exact ⟨π.closure ⟨R, rel⟩ (l (supp_quot S (e.ge (show (⟨R, rel⟩ : X.Point) ∈ X.zeros R from le_refl R)))) 1, 
      by rw [base_closure]; exact e.le⟩
  obtain ⟨i, hi⟩ := mem.1 st
  obtain ⟨j, hj⟩ := monotone_stabilizes_iff_noetherian.2 inferInstance ⟨fun n => S.comap (LinearMap.lsmul X.A V (s.val ^ n)),
    monotone_nat_of_le_succ fun n v h => by simpa [pow_succ', mul_smul] using S.smul_mem s.val h⟩
  obtain ⟨A, a, a'⟩ := ih (S.comap (LinearMap.lsmul X.A V (s.val ^ i)))
    ⟨fun _ => S.smul_mem _, fun l => nt (mem.2 ⟨i, fun v => l (show s.val ^ i • t.val ^ i • v ∈ S by simpa [mul_pow, mul_smul] using hi v)⟩)⟩
    (h := V.homog_of_proj fun g v h => by simpa [V.proj_add_smul (X.pow_mem s.mem i)] using V.proj_mem_of_mem (S := S) h (i • s.deg + g))
  obtain ⟨B, b, b'⟩ := ih (S ⊔ Ideal.span {(s ^ j).val} • ⊤)
    (left_lt_sup.2 fun l => ns (mem.2 ⟨j, fun v => l (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial)⟩))
  refine ⟨A ∪ B, (Finset.inf_union.trans_le (inf_le_inf a b)).trans fun v ⟨p, q⟩ => ?_, Finset.forall_mem_union.2 ⟨a', b'⟩⟩
  rw [Submodule.ideal_span_singleton_smul] at q
  obtain ⟨u, hu, _, ⟨w, -, rfl⟩, rfl⟩ := Submodule.mem_sup.1 q
  refine add_mem hu ((hj (i + j) (by omega)).ge (show s.val ^ (i + j) • w ∈ S from ?_))
  rw [pow_add, mul_smul, ← S.add_mem_iff_right (S.smul_mem (s.val ^ i) hu), ← smul_add]; exact p

theorem exists_embedding (V : X.Mod) [Module.Finite X.A V] (l : X.supp V ⊆ π.Z) :
    ∃ (ι : Type) (_ : Fintype ι) (W : ι → π.Compact) (f : ∀ i, V ⟶ (W i).V), ∀ v, (∀ i, f i v = 0) → v = 0 := by
  obtain ⟨t, z, h⟩ := exists_primary V l ⊥
  choose h T l using fun P : t => h P P.2
  exact ⟨t, inferInstance, fun P => ⟨T P, V.quot P, l P⟩, fun P => V.toQuot P, fun v e =>
    z (Submodule.mem_finsetInf.2 fun P m => (Submodule.Quotient.mk_eq_zero P).1 (e ⟨P, m⟩))⟩

theorem Compact.isMap_of_supp {γ : Γ} {V V' : π.Compact} (u : V.V →ₗ[X.A] V'.V) (h : X.supp V.V ⊆ (γ • V.piece ⊓ V'.piece).base) : V.IsMap γ V' u :=
  (supp_subset_of_surjective _ u.surjective_rangeRestrict).trans h

end Variety.Covering

theorem Variety.Mod.exists_apart {V V' : X.Mod} [Module.Finite X.A V'] (u : V ⟶ V') {ι : Type} [Fintype ι] [Nonempty ι] {Z : ι → Set X.Point}
    (c : ∀ i, IsClosed (Z i)) (d : Pairwise fun i j => Disjoint (Z i) (Z j)) (l : X.supp u.hom.range ⊆ ⋃ i, Z i) :
    ∃ (W : ι → X.Mod) (S : X.Mod) (_ : ∀ i, Module.Finite X.A (W i)) (_ : Module.Finite X.A S) (e : pi W ⟶ S) (f : V ⟶ S) (g : S ⟶ V'),
      (∀ i, X.supp (W i) ⊆ Z i) ∧ X.IsoOn .univ e.hom ∧ f ≫ g = u := by
  classical
  obtain ⟨W, _, mem⟩ : ∃ W : ι → Submodule X.A V', (∀ i, V'.Homog (W i)) ∧ ∀ {i w}, w ∈ W i ↔ ∀ x ∉ Z i, ∃ s : X.Form, s.val ∉ x.ideal ∧ s.val • w = 0 :=
    ⟨fun i => ⨅ x ∉ Z i, x.near ⊥, fun i => V'.homog_of_proj fun g w => by
      simp only [Submodule.mem_iInf, Point.mem_near, Submodule.mem_bot]
      exact fun h x n => (h x n).imp fun s c => ⟨c.1, by rw [← V'.proj_add_smul s.mem, c.2, map_zero]⟩, by simp [Point.mem_near]⟩
  obtain ⟨e, he⟩ : ∃ e : pi (fun i => V'.sub (W i)) ⟶ V', ∀ w, e w = ∑ i, (w i).1 :=
    ⟨piDesc fun i => V'.incl (W i), fun w =>
      (LinearMap.congr_fun (hom_sum .univ fun i => piProj (fun i => V'.sub (W i)) i ≫ V'.incl (W i)) w).trans (LinearMap.sum_apply ..)⟩
  have kill {i x} (w : W i) (n : x ∉ Z i) : w ∈ x.killed (W i) := let ⟨_, a, b⟩ := mem.1 w.2 x n; ⟨_, a, Subtype.ext b⟩
  have : V'.Homog e.hom.range := (fun (P : X.Mod) (e : P ⟶ V') => (inferInstance : V'.Homog e.hom.range)) _ e
  refine ⟨_, V'.sub (e.hom.range ⊔ u.hom.range), fun _ => inferInstance, inferInstance, lift e _ fun w => Submodule.mem_sup_left ⟨w, rfl⟩,
    lift u _ fun w => Submodule.mem_sup_right ⟨w, rfl⟩, V'.incl _, fun i x => not_imp_not.1 fun n => notMem_supp_iff_killed.2 (kill · n),
    .mk (Variety.injOn_iff.2 fun x _ w z => ?_) (Variety.surjOn_iff.2 fun x _ ⟨v, m⟩ => ?_), rfl⟩
  · refine Point.mem_killed.1 (Finset.univ_sum_single w ▸ sum_mem fun i _ => Point.map_killed (.single X.A (fun i => W i) i) ?_)
    refine (em' (x ∈ Z i)).elim (kill _) fun m => ?_
    have : (w i).1 ∈ x.killed V' := (Submodule.add_mem_iff_left _ (sum_mem (t := Finset.univ.erase i) fun j n =>
      Point.map_killed (W j).subtype (kill (w j) ((d (Finset.ne_of_mem_erase n)).notMem_of_mem_right m)))).1 <| by
        convert zero_mem (x.killed V')
        exact (Finset.add_sum_erase _ (fun i => (w i).1) (Finset.mem_univ i)).trans ((he w).symm.trans (congrArg Subtype.val z))
    exact (Point.mem_killed.1 this).imp fun _ h => ⟨h.1, Subtype.ext h.2⟩
  obtain ⟨i, n⟩ : ∃ i, x ∉ ⋃ j ≠ i, Z j := by
    by_cases! h : ∃ i, x ∈ Z i
    exacts [h.imp fun i m => by simpa using fun j n => (d n).notMem_of_mem_right m, by simp [h]]
  obtain ⟨s, irr, ns, le⟩ := exists_chart (isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ : j ≠ i => c j).isOpen_compl n
  obtain ⟨r, h⟩ := (image u).exists_pow_le_annihilator (I := .span {s.val} * X.vanishing (Z i)) (IsNoetherian.noetherian _) <| l.trans <|
    Set.iUnion_subset fun j y m => zeros_mul.ge <| or_iff_not_imp_left.2 fun n => by
      obtain rfl : j = i := by_contra fun e => le (by simpa using n) (Set.mem_biUnion e m)
      rwa [zeros_vanishing (c j)]
  obtain ⟨_, ⟨w, rfl⟩, y, hy, rfl⟩ := Submodule.mem_sup.1 m
  have : (s.val * s.val) ^ r • y ∈ W i := mem.2 fun z n => by
    obtain ⟨t, a, b⟩ := exists_form (I := X.vanishing (Z i)) (J := z.ideal) fun l => n ((zeros_vanishing (c i)).le (mem_zeros X |>.2 l))
    refine ⟨t ^ r, mt (z.isPrime.mem_of_pow_mem r) b, .trans ?_ (congrArg Subtype.val (Module.mem_annihilator.1
      (h (Ideal.pow_mem_pow (Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) a) irr) r)) ⟨y, hy⟩))⟩
    change t.val ^ r • _ = (s.val * t.val * s.val) ^ r • y; module
  refine ⟨_, mt (x.isPrime.mem_of_pow_mem r) (x.isPrime.mul_notMem ns ns), (s.val * s.val) ^ r • w + Pi.single i ⟨_, this⟩, Subtype.ext ?_⟩
  change e _ = (s.val * s.val) ^ r • (e w + y)
  rw [map_add, map_smul, smul_add, he (Pi.single i ⟨_, this⟩), Finset.sum_eq_single i] <;> simp +contextual

namespace GrMod
variable (E : X.Sheaf C) {Z : Set X.Point} {V V' V'' : X.Mod} [Module.Finite X.A V] [Module.Finite X.A V'] [Module.Finite X.A V'']

section
variable [HasSat .univ (E.tensor V')] (flat : X.FlatOn Z E.el) {f : V ⟶ V'} {g : V' ⟶ V''}
include flat

theorem injOn_secMap (l : X.supp V ⊆ Z) (h : X.InjOn Z f.hom) : X.InjOn .univ (E.secMap f).el.hom := by
  refine .of_comp_right ?_ (E.isoOn_sectionOfElement V).surj
  rw [show (E.secMap f).el.hom ∘ₗ E.sectionOfElement V = E.sectionOfElement V' ∘ₗ f.hom.rTensor _ from LinearMap.ext (by simp)]
  exact (E.isoOn_sectionOfElement V').inj.comp fun x _ => (em (x ∈ Z)).elim (h.rTensor flat x) fun n =>
    Point.injective_iff.2 fun m _ => Variety.notMem_supp.1 (fun m => n (l (supp_tensor_subset m).1)) m

variable [HasSat .univ (E.tensor V)]

theorem mono_secMap (l : X.supp V ⊆ Z) (h : X.InjOn Z f.hom) : Mono (E.secMap f) :=
  (mono_iff_mod (FreydMitchellEmbedding C) _).2 ((saturated _ _).injective (E.injOn_secMap flat l h))

theorem exists_secLin_eq [HasSat .univ (E.tensor V'')] (l : X.supp V ⊆ Z) (l' : X.supp V' ⊆ Z) (h : X.InjOn Z f.hom) (e : X.ExactOn Z f.hom g.hom) {p}
    (z : E.secLin g.hom p = 0) : ∃ m, E.secLin f.hom m = p := by
  have a : X.ExactOn .univ (f.hom.rTensor E.el) (g.hom.rTensor _) := fun x _ => (em (x ∈ Z)).elim (e.rTensor_flat flat x) fun n =>
    have k := notMem_supp_iff_killed.1 fun m : x ∈ X.supp (V' ⊗[X.A] E.el) => n (l' (supp_tensor_subset m).1)
    Point.exact_iff.2 ⟨fun _ => Point.map_killed _ (k _), fun m _ => (Point.mem_killed.1 (k m)).imp fun _ c => ⟨c.1, 0, by simp [c.2]⟩⟩
  rw [← (E.isoOn_sectionOfElement V'').inj.exactOn_comp, show E.sectionOfElement V'' ∘ₗ g.hom.rTensor _ = E.secLin g.hom ∘ₗ E.sectionOfElement V' from LinearMap.ext (by simp),
    ← (E.isoOn_sectionOfElement V').exactOn_comp] at a
  rw [← modMap_secMap_eq_secLin] at a z ⊢
  refine (saturated _ _).exists_eq (saturated _ _) (E.injOn_secMap flat l h) fun x _ =>
    (E.sec V').el.exists_form_of_deg (S := (E.secMap f).el.hom.range) (T := (E.secMap g).el.hom.ker) (fun _ m _ z => ?_) z
  obtain ⟨c, n, t, e⟩ := (Point.exact_iff.1 (a x trivial)).2 m z
  exact ⟨c, n, E.sectionOfElement V t, by simpa using e⟩
end

variable {E} [SemiLength C] {Ω : Type} [MeasurableSpace Ω] [MulAction Γ Ω] {𝒞 : Colours Ω} [𝒞.Invariant Γ] (c : E.Colouring π 𝒞) {V V' : π.Compact}

@[reassoc] theorem Colouring.e_secMap {γ : Γ} {u : V.V ⟶ V'.V} (h : V.IsMap γ V' u.hom) (B : 𝒞) : c.e V B ≫ E.secMap u = E.secMap u ≫ c.e V' (γ • B) :=
  have := c.regular; hom_ext_el fun m => by simpa using c.natural B m (hom_mem u 0) h

theorem Colouring.exists_sum (u : V.V ⟶ V'.V) {Δ : Finset Γ} (one : 1 ∈ Δ) (h : ∀ γ, V'.piece ⊓ γ • V.piece ≠ ⊥ → γ ∈ Δ) :
    ∃ g : Γ → (E.sec V.V ⟶ E.sec V'.V), (∀ γ B, c.e V B ≫ g γ = g γ ≫ c.e V' (γ • B)) ∧ E.secMap u = ∑ γ ∈ Δ, g γ := by
  classical
  have R := c.regular
  have : Nonempty Δ := ⟨_, one⟩
  obtain ⟨W, S, _, _, e, f, g, l, iso, rfl⟩ := Mod.exists_apart u (Z := fun γ : Δ => (V'.piece ⊓ γ.1 • V.piece).base) (fun _ => Covering.Piece.isClosed_base _)
    (fun _ _ n => Covering.Piece.disjoint_base_inf _ _ (Subtype.val_injective.ne n)) fun x m => by
      obtain ⟨γ, m⟩ := Set.mem_iUnion.1 ((V'.piece.iUnion_base_inf V.piece).ge
        ⟨V'.supp_le (supp_sub _ m), V.supp_le (supp_subset_of_surjective _ u.hom.surjective_rangeRestrict m)⟩)
      exact Set.mem_iUnion.2 ⟨⟨γ, h γ fun e => by simp [e] at m⟩, m⟩
  have lW γ : X.supp (W γ) ⊆ V.piece.base := (l γ).trans ((Covering.Piece.base_mono inf_le_right).trans (by simp))
  have lP : X.supp (Mod.pi W) ⊆ V.piece.base := supp_pi.le.trans (Set.iUnion_subset lW)
  have lS := iso.supp_eq.ge.trans lP
  have _ γ := R.out _ ((lW γ).trans V.piece.base_subset)
  have _ := R.out _ (lP.trans V.piece.base_subset)
  have _ := R.out _ (lS.trans V.piece.base_subset)
  have : IsIso (E.secMap e) := by
    refine isIso_of_isoOn (.of_comp_right ?_ (E.isoOn_sectionOfElement _).surj) (saturated _ _) (saturated _ _)
    rw [show (E.secMap e).el.hom ∘ₗ E.sectionOfElement _ = E.sectionOfElement S ∘ₗ e.hom.rTensor _ from by rw [modMap_secMap_eq_secLin]; exact LinearMap.ext (E.secLin_sectionOfElement _)]
    exact (E.isoOn_sectionOfElement S).comp (iso.rTensor _)
  have nat {A A' : X.Mod} [Module.Finite X.A A] [Module.Finite X.A A'] a a' (u : A ⟶ A') B :
      c.e ⟨V.piece, A, a⟩ B ≫ E.secMap u = E.secMap u ≫ c.e ⟨V.piece, A', a'⟩ B := by
    simpa using c.e_secMap (γ := 1) (V := ⟨V.piece, A, a⟩) (V' := ⟨V.piece, A', a'⟩) (u := u) (Covering.Compact.isMap_of_supp _ (by simpa)) B
  have inv B : c.e ⟨V.piece, S, lS⟩ B ≫ inv (E.secMap e) = inv (E.secMap e) ≫ c.e ⟨V.piece, .pi W, lP⟩ B := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, ← nat lP lS]; simp
  refine ⟨fun γ => if m : γ ∈ Δ then E.secMap f ≫ CategoryTheory.inv (E.secMap e) ≫ E.secMap (Mod.piProj W ⟨γ, m⟩) ≫
    E.secMap (Mod.piIncl W ⟨γ, m⟩ ≫ e ≫ g) else 0, fun γ B => ?_, ?_⟩
  · beta_reduce; split_ifs with m
    · rw [reassoc_of% nat V.supp_le lS f B, reassoc_of% inv, reassoc_of% nat lP (lW _),
        c.e_secMap (γ := γ) (V := ⟨V.piece, _, lW ⟨γ, m⟩⟩) (Covering.Compact.isMap_of_supp _ (inf_comm V'.piece _ ▸ l ⟨γ, m⟩))]
      simp only [Category.assoc]
    · simp
  have total : ∑ γ, Mod.piProj W γ ≫ Mod.piIncl W γ = 𝟙 _ := Mod.hom_ext fun w =>
    (LinearMap.congr_fun (Mod.hom_sum ..) w).trans ((LinearMap.sum_apply ..).trans (Finset.univ_sum_single w))
  have := (map_sum (AddMonoidHom.mk' (E.secMap (V := .pi W) (V' := .pi W)) E.secMap_add) ..).symm.trans (congrArg E.secMap total)
  simp only [AddMonoidHom.mk'_apply, secMap_comp, secMap_id] at this
  rw [Finset.sum_dite_of_true fun _ => id, ← Preadditive.comp_sum, ← Preadditive.comp_sum]
  simp only [secMap_comp, ← Category.assoc (E.secMap (Mod.piProj W _)), ← Preadditive.sum_comp, this, Category.id_comp, IsIso.inv_hom_id_assoc]

end GrMod
end
end RamanujanBound
