import Gln.GaussianModel.Ramanujan.Averaging.Corner.JetElements
import Gln.GaussianModel.Ramanujan.Averaging.Means
import Gln.GaussianModel.Ramanujan.Laminations.Theta.Ranks
import Gln.GaussianModel.Ramanujan.Laminations.Theta.LocalExactness

noncomputable section

namespace RamanujanBound.Average.Corner

open CategoryTheory Limits Variety GrMod Function Filter Theta

attribute [local instance] Abelian.hasFiniteBiproducts comp_preservesFiniteLimits comp_preservesFiniteColimits

variable {k K A R : Type} [Field k] [Field K] [Fintype A] [Ring R] {X Y : Variety k}

theorem exists_lin {C C' : Type} [SmallCategory C] [Abelian C] [SmallCategory C'] [Abelian C'] (E : Y.Sheaf C) (F : Y.Sheaf C') (U : C ⥤ ModuleCat.{0} R)
    [U.Additive] (U' : C' ⥤ ModuleCat.{0} R) [U'.Additive] {d : Y.G} (φ : E.map U ⟶ (F.map U').twist d) :
    ∃ u ∈ (E.mod U).homDeg (F.mod U') d, ∀ b m, u (E.of U b m) = F.of U' (b + d) (φ.app b m) := by
  refine ⟨E.descLin U (fun b => (F.of U' (b + d)).comp (φ.app b).hom.toAddMonoidHom) fun a b x h m =>
    (congrArg (F.of U' _) congr($(φ.comm a b x) m)).trans (F.of_act U' (by simpa) _), fun b m h => ?_, fun _ _ => descLin_of ..⟩
  obtain ⟨m, rfl⟩ := (mem_deg ..).1 h
  exact (mem_deg ..).2 ⟨φ.app b m, .symm (by apply descLin_of)⟩

variable {D D' D'' : LenCat K} (M : Mean A D D') {Θ : Y.Sheaf D' ⥤ Y.Sheaf D''} {T : D' ⥤ D''} [T.Additive] (U : D'' ⥤ ModuleCat.{0} R) [U.Additive]

theorem exists_factors {d s} (h : Theta.Similar Θ (mapCoefficientsFunctor _ T) d s) (hs : s ∈ Y.deg (d + d)) :
    ∃ (o : ∀ (S : A → Y.Sheaf D) a, (Θ.obj (M.sheaf S)).mod U →ₗ[Y.A] (S a).mod ((M.T a).toFunctor ⋙ T ⋙ U))
      (t : ∀ (S : A → Y.Sheaf D) a, (S a).mod ((M.T a).toFunctor ⋙ T ⋙ U) →ₗ[Y.A] (Θ.obj (M.sheaf S)).mod U),
      (∀ S a, o S a ∈ Mod.homDeg _ _ d) ∧ (∀ S a, t S a ∈ Mod.homDeg _ _ d) ∧ (∀ S m, ∑ a, t S a (o S a m) = s • m) ∧
      ∀ {S S' : A → Y.Sheaf D} (u : ∀ a, S a ⟶ S' a) a, (modMap _ (u a)).hom ∘ₗ o S a = o S' a ∘ₗ (modMap U (Θ.map (M.hom u))).hom ∧
        (modMap U (Θ.map (M.hom u))).hom ∘ₗ t S a = t S' a ∘ₗ (modMap _ (u a)).hom := by
  choose o ho eo using fun (S : A → Y.Sheaf D) a => exists_lin (Θ.obj (M.sheaf S)) (S a) U ((M.T a).toFunctor ⋙ T ⋙ U) (d := d)
    ((mapCoefficientsFunctor _ U).map (h.out _ ≫ (twistF _ _ d).map ((mapCoefficientsFunctor _ T).map ((M.bicone S).π a))))
  choose t ht et using fun (S : A → Y.Sheaf D) a => exists_lin (S a) (Θ.obj (M.sheaf S)) ((M.T a).toFunctor ⋙ T ⋙ U) U (d := d)
    ((mapCoefficientsFunctor _ U).map ((mapCoefficientsFunctor _ T).map ((M.bicone S).ι a) ≫ h.into _))
  have sq {P Q Q' W : D''} {a : P ⟶ Q} {b : Q ⟶ W} {c : P ⟶ Q'} {e : Q' ⟶ W} (h : a ≫ b = c ≫ e) (m) : U.map b (U.map a m) = U.map e (U.map c m) := by
    simpa using congr(U.map $h m)
  refine ⟨o, t, ho, ht, fun S => mod_induction (fun b m => ?_) fun _ _ a b => by simp only [map_add, Finset.sum_add_distrib, a, b, smul_add],
    fun {S S'} u a => ⟨linear_ext fun b m => ?_, linear_ext fun b m => ?_⟩⟩
  pick_goal 3
  · have : ∑ a, ((h.out (M.sheaf S)).app b ≫ T.map (biproduct.π _ a)) ≫ T.map (biproduct.ι (fun a => (M.T a).obj ((S a).obj (b + d))) a) ≫
        (h.into (M.sheaf S)).app (b + d) = (Θ.obj (M.sheaf S)).act b _ s := by
      simp only [Category.assoc, ← T.map_comp_assoc, ← Preadditive.comp_sum, ← Preadditive.sum_comp, ← T.map_sum, biproduct.total, T.map_id, ← h.out_into]
      exact congrArg _ (Category.id_comp _)
    rw [smul_of _ _ hs (b := b + d + d) (by abel), ← this, U.map_sum]
    simp only [ModuleCat.hom_sum, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [eo, U.map_comp]; exact et ..
  · simp only [LinearMap.comp_apply]
    rw [eo, modMap_of U, eo]
    refine (modMap_of ..).trans (congrArg _ (sq ?_ m))
    change ((h.out (M.sheaf S)).app b ≫ T.map (biproduct.π _ a)) ≫ _ = _ ≫ (h.out (M.sheaf S')).app b ≫ T.map (biproduct.π _ a)
    rw [reassoc_of% h.map_out, Category.assoc]
    exact _ ≫= (T.map_comp ..).symm.trans ((T.congr_map (biproduct.map_π (fun a => (M.T a).map ((u a).app _)) a).symm).trans (T.map_comp ..))
  · simp only [LinearMap.comp_apply]
    rw [et, modMap_of _ (u a), et]
    refine (modMap_of ..).trans (congrArg _ (sq ?_ m))
    change (T.map (biproduct.ι (fun a => (M.T a).obj ((S a).obj b)) a) ≫ (h.into (M.sheaf S)).app b) ≫ _ =
      _ ≫ T.map (biproduct.ι (fun a => (M.T a).obj ((S' a).obj b)) a) ≫ (h.into (M.sheaf S')).app b
    rw [Category.assoc, ← h.map_into]
    exact (T.map_comp_assoc ..).symm.trans ((T.congr_map (biproduct.ι_map (fun a => (M.T a).map ((u a).app b)) a) =≫ _).trans (T.map_comp_assoc ..))

theorem reduces_mean {f : Variety.Map Y X} (inj : Injective f.deg) {d : X.G} {s : X.Form} (h : Theta.Similar Θ (mapCoefficientsFunctor _ T) (f.deg d) (f.ring s.val))
    (hs : s.deg = d + d) {x : X.Point} (n : s.val ∉ x.ideal) {J : Ideal X.A} {S S' : A → Y.Sheaf D} (u : ∀ a, S a ⟶ S' a)
    (r : ∀ a, Reduces x J (modMap ((M.T a).toFunctor ⋙ T ⋙ U) ((restrictF _ f.deg f.ring fun _ _ => f.map_mem).map (u a)))) :
    Reduces x J (modMap U ((restrictF _ f.deg f.ring fun _ _ => f.map_mem).map (Θ.map (M.hom u)))) := by
  obtain ⟨o, t, ho, ht, sum, nat⟩ := exists_factors M U h (by rw [← map_add, ← hs]; exact f.map_mem s.mem)
  choose o' eo using fun S a => exists_res (ho S a) inj
  choose t' et using fun S a => exists_res (ht S a) inj
  have (S : A → Y.Sheaf D) (m : _) : ∑ a, t' S a (o' S a m) = s.val • m := injective_incl U f _ inj (by simp only [map_sum, et, eo, sum, map_smulₛₗ])
  refine .of_sum r n (o' S) (t' S) (o' S') (t' S') (this S) (this S') (fun a m => injective_incl _ f _ inj ?_) fun a m => injective_incl _ f _ inj ?_
  · rw [incl_map, eo, eo, incl_map]; exact LinearMap.congr_fun (nat u a).1 _
  · rw [incl_map, et, et, incl_map]; exact LinearMap.congr_fun (nat u a).2 _

theorem smul_H {d s} (h : Theta.Similar Θ (mapCoefficientsFunctor _ T) d s) (hs : s ∈ Y.deg (d + d)) {S : A → Y.Sheaf D} {i b}
    (z : ∀ a, (((S a).mod ((M.T a).toFunctor ⋙ T ⋙ U)).H i).deg (b + d) = ⊥) {c} (hc : c ∈ (((Θ.obj (M.sheaf S)).mod U).H i).deg b) : s • c = 0 := by
  obtain ⟨o, t, ho, -, sum, -⟩ := exists_factors M U h hs
  have z (a) : Y.mapH i (o S a) c = 0 := (z a).le (Mod.mapH_mem (ho S a) hc)
  rw [← mapH_lsmul, show LinearMap.lsmul Y.A _ s = ∑ a, t S a ∘ₗ o S a from LinearMap.ext fun m => by simp [sum]]
  simp [mapH_comp, z]

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem kerRank_le {P Q : D} (r : ι → κ → (P ⟶ Q)) (u : P ⟶ P) : kerRank r u ≤ Fintype.card ι * rank u := by
  convert rank_comp_le_right (kernel.ι (biproduct.matrix r)) (biproduct.map fun _ => u) using 1
  · rw [kerRank]; congr 1; ext; simp
  · simp

theorem kerRank_mean {P Q : A → D} (r : ∀ a, ι → κ → (P a ⟶ Q a)) (u : ∀ a, P a ⟶ P a) (v : ∀ a, Q a ⟶ Q a) (c : ∀ a i j, r a i j ≫ v a = u a ≫ r a i j) :
    kerRank (fun i j => M.map (r · i j)) (M.map u) = ∑ a, M.w a * kerRank (r a) (u a) := by
  let w (a) := kernel.map (biproduct.matrix (r a)) (biproduct.matrix (r a)) (biproduct.map fun _ => u a) (biproduct.map fun _ => v a) (by ext; simp [c])
  let π (i : ι) (a) := kernel.ι (biproduct.matrix (r a)) ≫ biproduct.π _ i
  have comm (i a) : w a ≫ π i a = π i a ≫ u a := by simp [w, π]
  have e {X Y : A → D} (u : ∀ a, X a ⟶ Y a) (w a) :
      sumEquiv (FreydMitchellEmbedding D') _ ((FreydMitchellEmbedding D').map (M.map u) w) a = (FreydMitchellEmbedding D').map ((M.T a).map (u a)) (sumEquiv (FreydMitchellEmbedding D') _ w a) := by
    have := congr((FreydMitchellEmbedding D').map $(biproduct.map_π (fun a => (M.T a).map (u a)) a) w)
    rwa [Functor.map_comp, Functor.map_comp] at this
  have ext {X : A → D} {m n : (FreydMitchellEmbedding D').obj (M.obj X)} : m = n ↔ ∀ a, sumEquiv (FreydMitchellEmbedding D') _ m a = sumEquiv (FreydMitchellEmbedding D') _ n a :=
    (sumEquiv ..).injective.eq_iff.symm.trans funext_iff
  have h (a) : KerOn ((M.T a).toFunctor ⋙ FreydMitchellEmbedding D') (π · a) (r a) := kerOn_kernel ..
  have : KerOn (FreydMitchellEmbedding D') (fun i => M.map (π i)) fun i j => M.map (r · i j) := by
    constructor <;> simp only [ext, map_sum, Finset.sum_apply, e, map_zero]
    · exact fun w z a => (h a).zero _ (z · a)
    · exact fun w j a => (h a).sum _ j
    · intro q z
      choose w e using fun a => (h a).lift _ (z · a)
      exact ⟨(sumEquiv (FreydMitchellEmbedding D') _).symm w, fun i a => by rw [LinearEquiv.apply_symm_apply]; exact e a i⟩
  rw [← this.rank_eq (w := M.map w) (by simp only [← M.map_comp, comm, implies_true]), Mean.map, rank_biproduct_map]
  exact Finset.sum_congr rfl fun a _ => by rw [RamanujanBound.rank_map (M.T a).toFunctor, (kerOn_kernel (FreydMitchellEmbedding D) (r a)).rank_eq (comm · a)]

end RamanujanBound.Average.Corner
