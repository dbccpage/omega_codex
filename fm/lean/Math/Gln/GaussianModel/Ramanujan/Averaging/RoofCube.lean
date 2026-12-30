import Gln.GaussianModel.Ramanujan.Averaging.FaceClosure
import Gln.GaussianModel.Ramanujan.Averaging.Means
import Gln.GaussianModel.Ramanujan.Averaging.LinkedCubes.Main
import Gln.GaussianModel.Ramanujan.Averaging.Edge.Main

namespace RamanujanBound

open CategoryTheory Limits Variety Descent GrMod Polynomial Average Average.Link

noncomputable section

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k K A : Type} [Field k] [Field K] [Fintype A] {P X : Variety k} {C D : LenCat K} {s : ℕ} {L : Fin s → X.System (Fin 2)} {I : Ideal X.A}

namespace Mean

variable (M : Mean A C D) {E : A → X.Sheaf C} {l : X.System (Fin 2)} {t : A → K}

theorem isIso_map {U V : A → C} {f : ∀ a, U a ⟶ V a} (h : ∀ a, IsIso (f a)) : IsIso (M.map f) := ⟨M.map fun a => inv (f a), by simp [← map_comp]⟩

theorem isJets (h : ∀ a, IsJets L I (E a)) : IsJets L I (M.sheaf E) :=
  ⟨fun a b x m => .trans (congrArg M.map (funext fun i => (h i).kills a b x m)) (Avg.ofMean M).map_zero, fun m u => M.isIso_map fun a => (h a).isIso m u⟩

theorem isCoord (h : ∀ a, OnRoots l (.X - .C (t a)) (E a)) (b) : IsCoord l (M.sheaf E) (b := b) (M.map fun a => t a • 𝟙 _) :=
  (M.map_comp ..).symm.trans (congrArg M.map (funext fun a => (onRoots_sub.1 (h a) b).2))

theorem onRoots (h : ∀ a, OnRoots l (.X - .C (t a)) (E a)) {q : K[X]} (z : ∀ a, M.w a ≠ 0 → q.eval (t a) = 0) : OnRoots l q (M.sheaf E) := fun b => by
  let ψ (t : A → K) := M.map fun a => t a • 𝟙 ((E a).obj b)
  let φ : (A → K) →ₐ[K] End ((M.sheaf E).obj b) := .ofLinearMap
    ⟨⟨ψ, fun _ _ => .trans (by simp [ψ, add_smul]) (M.map_add ..)⟩, fun _ _ => .trans (by simp [ψ, mul_smul]) ((Avg.ofMean M).map_smul ..)⟩
    (show ψ 1 = 𝟙 _ by simp [ψ]) fun x y => show ψ (x * y) = ψ y ≫ ψ x by simp [ψ, ← map_comp, mul_smul]
  exact ⟨M.isIso_map fun a => (h a b).1, φ t, M.isCoord h b, (aeval_algHom_apply ..).trans <|
    ((Avg.ofMean M).map_congr (f := fun a => aeval t q a • 𝟙 ((E a).obj b)) (g := fun _ => 0) fun a n => by simp [z a n]).trans (Avg.ofMean M).map_zero⟩

end Mean

namespace Average

section

variable {C D : Type} [SmallCategory C] [Abelian C] [SmallCategory D] [Abelian D] {J : X.Sheaf C} {b : X.G} {f : Frac L I b}

theorem IsJets.of_map (G : C ⥤ D) [G.Additive] [G.Faithful] [G.ReflectsIsomorphisms] (h : IsJets L I (J.map G)) : IsJets L I J :=
  ⟨fun a b x m => G.map_eq_zero_iff.1 (h.kills a b x m), fun m u => (isIso_iff_of_reflects_iso _ G).1 (h.isIso m u)⟩

theorem IsJets.frac_eq (h : IsJets L I J) {u} : h.frac f = u ↔ J.act b f.deg f.num = u ≫ J.act 0 f.deg f.den :=
  @IsIso.comp_inv_eq _ _ _ _ _ _ (_) ..

theorem IsJets.isIso_frac (h : IsJets L I J) (u : UnitOn L I f.num) : IsIso (h.frac f) := by
  have := h.isIso f.num_mem u
  unfold frac; infer_instance

end

section

variable {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D] {ι κ : Type} {W U U' V : C} {p : W ⟶ U} {p' : W ⟶ U'} {f : ι → (U ⟶ V)}
  {f' : ι → (U' ⟶ V)} (h : IsRelation p p' f f')
include h

theorem IsRelation.comp {σ : κ → ι} (onto : σ.Surjective) : IsRelation p p' (f ∘ σ) (f' ∘ σ) :=
  ⟨fun _ => h.eq _, h.ext, fun e e' z => h.lift e e' (onto.forall.2 z)⟩

theorem IsRelation.map [Finite ι] (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] :
    IsRelation (G.map p) (G.map p') (fun n => G.map (f n)) fun n => G.map (f' n) := by
  choose l a b using fun s : PullbackCone (Pi.lift f) (Pi.lift f') => h.lift s.fst s.snd fun n => by simpa using s.condition =≫ Pi.π _ n
  have := (IsPullback.of_isLimit (PullbackCone.IsLimit.mk (fst := p) (snd := p') (by ext; simp [h.eq]) l a b fun s m u v =>
    sub_eq_zero.1 (h.ext _ (by simp [a, u]) (by simp [b, v])))).map G
  refine ⟨fun n => by simpa using G.congr_map (h.eq n), fun g a b => this.hom_ext (a.trans zero_comp.symm) (b.trans zero_comp.symm), fun e e' z => ?_⟩
  exact this.exists_lift e e' ((isLimitOfHasProductOfPreservesLimit G _).hom_ext fun ⟨n⟩ => by simpa [← G.map_comp] using z n)

end

variable [Algebra k K] [X.Projective] {Γ Ω : Type} [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω] {π : P.Covering Γ} {𝒞 : Colours Ω} [𝒞.Invariant Γ]
  {f : Variety.Map X P} {n : ℕ}

variable (L) in
structure Edges (R : Fin s → ℕ) (t : Fin s → Fin n → K) {Q : π.Patch} {J : (Fin s → Fin n) → π.ColChart 𝒞 f C} (h : ∀ a, (J a).P = Q) (D : LenCat K) where
  A : Fin s → Bool → Finset (Fin n)
  disjoint (i) : Disjoint (A i true) (A i false)
  card_le (i σ) : (A i σ).card ≤ R i
  mean : Corner s → Mean (Fin s → Fin n) C D
  mem (c a) : (mean c).w a ≠ 0 → ∀ i, a i ∈ A i (c i)
  W : Arrow s → π.ColChart 𝒞 f D
  src (e) : (W e).M ⟶ ((mean e.src).chart Q J h).M
  tgt (e) : (W e).M ⟶ ((mean e.tgt).chart Q J h).M
  isMap_src (e) : (W e).IsMap _ (src e)
  isMap_tgt (e) : (W e).IsMap _ (tgt e)
  onRoots (e i) : i ≠ e.dir → OnRoots (L i) (∏ x ∈ A i (e.src i), (.X - .C (t i x))) (W e).M

theorem eval_prod_eq_zero {ι : Type} {T : Finset ι} (t : ι → K) {x} (h : x ∈ T) : (∏ y ∈ T, (.X - .C (t y)) : K[X]).eval (t x) = 0 := by
  rw [eval_prod]; exact Finset.prod_eq_zero h (by simp)

abbrev Edges.frame {R t Q} {J : (Fin s → Fin n) → π.ColChart 𝒞 f C} {h : ∀ a, (J a).P = Q} (E : Edges L R t h D) {M : _ → X.Sheaf C}
    (j : ∀ a, M a ⟶ (J a).M) : Frame s (X.Sheaf D) :=
  ⟨fun c => (E.mean c).sheaf M, fun c => ((E.mean c).chart Q J h).M, fun e => (E.W e).M, fun c => (E.mean c).hom j, E.src, E.tgt⟩

theorem exists_edges {p : ℕ} (F : Fld p) [IsHard F.L] (𝒞 : Colours Ω) [𝒞.Invariant Γ] [𝒞.FiniteEntropy Γ] [f.Linear] [X.Homog I] (fin : FiniteOver L I)
    {Q : π.Patch} (le : Q.J.map f.ring ≤ I) (S : Finset X.G) (Δ : Finset Γ) (c : ℝ) (η : Fin s → (Fin s → ℕ) → ℝ) (pos : ∀ i R, 0 < η i R)
    (dep : ∀ i R R', (∀ l < i, R l = R' l) → η i R = η i R') :
    ∃ R n, ∀ {K : Type} [Field K] [Algebra k K] {C : LenCat K}, C.Over F → ∀ (t : Fin s → Fin n → K) {M : (Fin s → Fin n) → X.Sheaf C}
      {J : _ → π.ColChart 𝒞 f C} (h : ∀ a, (J a).P = Q) (j : ∀ a, M a ⟶ (J a).M), (∀ a, IsJets L I (J a).M) →
      (∀ i a, OnRoots (L i) (.X - .C (t i (a i))) (J a).M) → (∀ a, ((J a).S.obj 0).density ≤ c) → (∀ b ∈ S, ∀ a, Mono ((j a).app b)) →
      (∀ b ∈ S, ∀ (a) {ι : Type} (g : ι → ((J a).S.obj b ⟶ (J a).S.obj 0)), Defined Δ c _ fun x => (j a).app b ≫ (g x).f) →
      ∃ (D : LenCat K) (E : Edges L R t h D), D.Over F ∧
        ∀ N, (E.frame j).Faces N → ∀ i u v (g : u ⟶ v), Cube.Step i u v → ∀ b ∈ S, isoError ((N.map g).app b) ≤ η i R := by
  choose m fr unit edge using fun i => exists_edge L I fin i S
  obtain ⟨R, n, H⟩ := exists_linked F 𝒞 S (∀ i, Fin (m i + 1)) Δ c η pos dep
  refine ⟨R, n, fun {K _ _ C} hC t M J h j jets roots dens mono defined => ?_⟩
  have jets' (a) : IsJets L I (J a).S := .of_map _ (jets a)
  let g (b a i) (x : ∀ i, Fin (m i + 1)) := (jets' a).frac (fr i b (x i))
  obtain ⟨D, Λ, hD, acc⟩ := H hC (fun a => (J a).S.obj 0) (fun b a => (M a).obj b) (fun b a i x => (j a).app b ≫ (g b a i x).f) dens
    (fun b a => defined b b.2 a fun x : _ × _ => g b a x.1 x.2) fun b a i T u z => by
      have := mono b b.2 a
      have := (jets' a).isIso_frac (unit i b)
      exact zero_of_comp_mono ((j a).app b ≫ ((jets' a).frac (fr i b 0)).f) (z 0)
  let T (c) := (Λ.mean c).chart Q J h
  have big (c) : IsJets L I (T c).S := .of_map (Coloured.forget 𝒞 D) ((Λ.mean c).isJets jets)
  have scalar (c) : Scalar K (T c).S := fun b x => Coloured.hom_ext (.trans (by rw [Map.Linear.commutes]; rfl) ((T c).scalar b x))
  have on (c i) : OnRoots (L i) (∏ x ∈ Λ.A i (c i), (.X - .C (t i x))) (T c).S := (onRoots_map (Coloured.forget 𝒞 D)).1
    ((Λ.mean c).onRoots (roots i) fun a z => eval_prod_eq_zero _ (Λ.mem c a z i))
  have coord (c i) {u : (T c).S.obj 0 ⟶ _} (e : IsCoord (L i) (T c).S u) : u.f = (Λ.mean c).map fun a => t i (a i) • 𝟙 _ := by
    have := (on c i 0).1
    exact (cancel_mono ((T c).S.act 0 (0 + (L i).deg) ((L i).val 0)).f).1 (congr($(e).f).trans ((Λ.mean c).isCoord (roots i) 0).symm)
  choose W u v sat sc kills lies rel using fun e : Arrow s => edge e.dir (big e.src) (big e.tgt) (scalar _) (scalar _) ⟨Λ.φ _ _, Λ.coloured _ _⟩
    fun i n _ _ a b => Coloured.hom_ext <| by
      rw [Coloured.comp_f, Coloured.comp_f, coord _ _ a, coord _ _ b]
      exact Λ.linear (fun a => t i (a i)) e.isEdge (by simp [n])
  refine ⟨D, ⟨Λ.A, Λ.disjoint, Λ.card_le, Λ.mean, Λ.mem, fun e => ⟨Q, W e, saturated_mod (sat e) _ _,
      fun a b x i => congr($(kills e a b _ (le (Ideal.mem_map_of_mem _ i))).f), fun b x => by rw [Map.Linear.commutes]; exact congr($(sc e b x).f)⟩,
    fun e => (mapCoefficientsFunctor _ (Coloured.forget 𝒞 D)).map (u e), fun e => (mapCoefficientsFunctor _ (Coloured.forget 𝒞 D)).map (v e),
    fun e => ⟨1, (one_smul ..).ge, le_rfl, fun b => Coloured.Hom.isMap ((u e).app b)⟩, fun e => ⟨1, (one_smul ..).ge, le_rfl, fun b => Coloured.Hom.isMap ((v e).app b)⟩,
    fun e i n => (onRoots_map _).2 (lies e i n _ (on _ i) (e.isEdge.eq i n ▸ on e.tgt i))⟩, hD, fun N faces i x y w step b hb => ?_⟩
  have frac (c) (r : Frac L I b) : ((big c).frac r).f = (Λ.mean c).map fun a => ((jets' a).frac r).f := by
    have := (big c).isIso (a := 0) (b := r.deg) (by simpa using r.den_mem) r.unit
    refine (cancel_mono ((T c).S.act 0 r.deg r.den).f).1 (congr($((big c).frac_eq (f := r).1 rfl).f).symm.trans ?_)
    exact (congrArg (Λ.mean c).map (funext fun a => congr($((jets' a).frac_eq (f := r).1 rfl).f))).trans
      ((Λ.mean c).map_comp (fun a => ((jets' a).frac r).f) fun a => ((J a).S.act 0 r.deg r.den).f)
  refine (faces.map (eval X.deg D b)).isoError_le (g := fun c i (x : ∀ i, Fin (m i + 1)) => ((big c).frac (fr i b (x i))).f) (φ := Λ.φ)
    (fun e => ((rel e b hb).map (Coloured.forget 𝒞 D)).comp (Function.surjective_eval (β := fun i => Fin (m i + 1)) e.dir)) ?_ w step
  simpa only [frac, Mean.map_comp] using! acc ⟨b, hb⟩ i

end Average

end

end RamanujanBound
