import Gln.GaussianModel.Ramanujan.Cycles.Tor.Acyclic

noncomputable section
namespace RamanujanBound.Variety.Gysin
open Function CategoryTheory Tor
variable {k : Type} [Field k] {X Y X' Y' : Variety k}

theorem exists_free_chain (V : X.Mod) : ∃ (K : X.Chain) (e : K.obj 0 ⟶ V), (∀ n, Module.Free X.A (K.obj n)) ∧ Surjective e.hom ∧
    Exact (K.d 0).hom e.hom ∧ ∀ n, Exact (K.d (n + 1)).hom (K.d n).hom := by
  have fr (V : X.Mod) : Module.Free X.A (TensorProduct k X.A V) := inferInstance
  let R (n : ℕ) : X.Mod := n.rec V fun _ => syz
  have a (V : X.Mod) : Exact (toBase (syz V) ≫ toCover V).hom (toBase V).hom := (short_cover _).surj.comp_exact_iff_exact.2 (short_cover V).exact
  have b (V : X.Mod) := (short_cover V).inj.comp_exact_iff_exact.2 (a (syz V))
  exact ⟨⟨fun n => cover (R n), fun n => toBase (syz (R n)) ≫ toCover (R n), fun n => (b (R n)).apply_apply_eq_zero⟩, toBase V,
    fun n => fr (R n), (short_cover V).surj, a V, fun n => b (R n)⟩

theorem acyclic_of_exactOn {T : X.RightExact Y} {U : Set Y.Point} {S : Set X.Point} {R F V : X.Mod} (u : R ⟶ F) (v : F ⟶ V) (i : X.InjOn S u.hom)
    (e : X.ExactOn S u.hom v.hom) (s : Surjective v.hom) (m : Set.MapsTo T.pt U S) (hR : T.Acyclic U R) (hF : T.Acyclic U F)
    (j : Y.InjOn U (T.map u).hom) : T.Acyclic U V := by
  have a : T.Acyclic U (Mod.coker u) := by
    refine (hR.of_like (.of_isoOn (Mod.toImage u) (.mk (.of_comp (g := u.hom.range.subtype) i) (.of_surjective (Mod.toImage_surjective u)))) m).cokernel
      (u := F.incl _) (v := F.toQuot _) hF ⟨Subtype.val_injective, LinearMap.exact_subtype_mkQ _, Submodule.mkQ_surjective _⟩
      (.of_comp_right ?_ (.of_surjective (T.surj (Mod.toImage_surjective u))))
    rwa [← Mod.hom_comp, ← T.map_comp]
  refine (a.of_like (.of_isoOn (Mod.quotMap v _ (u.hom.range.map v.hom) (Submodule.le_comap_map ..)) (.mk (injOn_iff.2 ?_) ?_)) m).of_like
    (.symm (.of_isoOn (V.toQuot _) (isoOn_mkQ.2 (Set.disjoint_left.2 fun x z => notMem_supp.2 ?_)))) m
  · rintro x z ⟨p⟩ h
    obtain ⟨_, ⟨r, rfl⟩, h⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
    obtain ⟨t, n, r', h⟩ := (Point.exact_iff.1 (e x z)).2 (p - u r) (by rw [map_sub, h, sub_self])
    exact ⟨t, n, (Submodule.Quotient.mk_eq_zero _ (x := t • p)).2 ⟨r' + t • r, by simp [h, smul_sub]⟩⟩
  · exact .of_surjective (.of_comp (g := u.hom.range.mkQ) ((Submodule.mkQ_surjective _).comp s))
  · rintro ⟨_, _, ⟨r, rfl⟩, rfl⟩
    exact ((Point.exact_iff.1 (e x z)).1 r).imp fun _ => .imp_right fun e => Subtype.ext e

structure IsExact (Φ : X'.Mod ⥤ X.Mod) : Prop where
  surj {V W : X'.Mod} {v : V ⟶ W} : Surjective v.hom → Surjective (Φ.map v).hom
  exact {U V W : X'.Mod} (u : U ⟶ V) (v : V ⟶ W) : Exact u.hom v.hom → Exact (Φ.map u).hom (Φ.map v).hom

variable {Φ : X'.Mod ⥤ X.Mod} {Ψ : Y'.Mod ⥤ Y.Mod} {T : X.RightExact Y} {U : Set Y.Point}

theorem IsExact.zero (h : IsExact Φ) : Φ.PreservesZeroMorphisms := ⟨fun U V => Mod.hom_ext fun m => by
  simpa using (h.exact (0 : U ⟶ V) (𝟙 V) fun m => by simp [eq_comm]).apply_apply_eq_zero m⟩

theorem IsExact.resolves (h : IsExact Φ) [Φ.PreservesZeroMorphisms] {K : X'.Chain} {V : X'.Mod} {e : K.obj 0 ⟶ V} (s : Surjective e.hom)
    (a : Exact (K.d 0).hom e.hom) (b : ∀ n, Exact (K.d (n + 1)).hom (K.d n).hom) : (K.map Φ).Resolves (Φ.map e) .univ :=
  ⟨(h.exact _ _ a).apply_apply_eq_zero, .of_surjective (h.surj s), .of_exact (h.exact _ _ a), fun n => .of_exact (h.exact _ _ (b n))⟩

theorem IsExact.acyclic (h : IsExact Φ) (fl : ∀ F : X'.Mod, Module.Free X'.A F → Module.Flat X.A (Φ.obj F)) {Ψ : X'.Mod ⥤ Y.Mod} (h' : IsExact Ψ)
    (θ : Φ ⋙ T.1 ⟶ Ψ) (i : ∀ V, Bijective (θ.app V).hom) (V : X'.Mod) : T.Acyclic U (Φ.obj V) := by
  have := h.zero
  obtain ⟨K, e, fr, s, a, b⟩ := exists_free_chain V
  refine ((h.resolves s a b).acyclic_iff (Set.mapsTo_univ ..) fun n => RightExact.acyclic_of_flat (fl _ (fr n))).2 fun n => .of_exact ?_
  exact (LinearMap.exact_iff_of_surjective_of_bijective_of_injective _ _ _ _ _ _ _ congr($((θ.naturality (K.d (n + 1))).symm).hom)
    congr($((θ.naturality (K.d n)).symm).hom) (i _).2 (i _) (i _).1).2 (h'.exact _ _ (b n))

theorem IsExact.like_tor (h : IsExact Φ) (h' : IsExact Ψ) {T' : X'.RightExact Y'} (θ : Φ ⋙ T.1 ⟶ T'.1 ⋙ Ψ) (o : ∀ V, Y.IsoOn U (θ.app V).hom)
    (ac : ∀ F : X'.Mod, Module.Free X'.A F → T.Acyclic U (Φ.obj F)) (V : X'.Mod) (i : ℕ) :
    ∃ N, Mod.Like .univ (T'.tor V i) N ∧ Mod.Like U (T.tor (Φ.obj V) i) (Ψ.obj N) := by
  have := h.zero
  have := h'.zero
  obtain ⟨K, e, fr, s, a, b⟩ := exists_free_chain V
  have r : K.Resolves e .univ := ⟨a.apply_apply_eq_zero, .of_surjective s, .of_exact a, fun n => .of_exact (b n)⟩
  let u : ((K.map Φ).map T.1).Hom ((K.map T'.1).map Ψ) := ⟨fun _ => θ.app _, fun n m => congr($((θ.naturality (K.d n)).symm).hom m)⟩
  exact ⟨_, r.like_tor (Set.mapsTo_univ ..) (fun n => RightExact.acyclic_of_flat inferInstance) i,
    ((h.resolves s a b).like_tor (Set.mapsTo_univ ..) (fun n => ac _ (fr n)) i).trans <| (u.like (fun _ => o _) i).trans <|
      .of_iso ((K.map T'.1).nonempty_iso_map Ψ h'.exact i).some⟩

end RamanujanBound.Variety.Gysin
