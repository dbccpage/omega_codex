import Gln.GaussianModel.Ramanujan.Cycles.Pushforward.DerivedComparison
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.ExternalProduct
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.VarietyConstructions
import Gln.GaussianModel.Ramanujan.Variety.Points.TensorExactness

noncomputable section
namespace RamanujanBound.Variety.Gysin
open Function CategoryTheory TensorProduct Variety.Mod
variable {k : Type} [Field k] {X Y X' Y' : Variety k} (f : Map Y X) (f' : Map Y' X') [f.Linear] [f'.Linear] (V : X.Mod) (V' : X'.Mod)
  {U : X.Mod} {U' : X'.Mod} {N : Y.Mod} {N' : Y'.Mod}

def boxLeft : X.Mod ⥤ (X.prod X').Mod := (X.fst X').pullFunctor ⋙ ((X.snd X').pull V').rightExact.1

def boxRight : X'.Mod ⥤ (X.prod X').Mod := (X.snd X').pullFunctor ⋙
  { obj := ((X.fst X').pull V).tensor
    map := tensorMap (𝟙 _)
    map_id _ := hom_injective TensorProduct.map_id
    map_comp u v := hom_injective (LinearMap.lTensor_comp _ v.hom u.hom) }

theorem isExact_boxLeft : IsExact (boxLeft (X := X) V') := by
  refine ⟨fun s => LinearMap.rTensor_surjective _ ((X.fst X').pullLin_surjective s), fun u v e => ?_⟩
  have := boxMap_exact_left V' e
  rwa [boxMap, boxMap, show (X.snd X').pullMap (𝟙 V') = _ from (X.snd X').pullFunctor.map_id _] at this

theorem isExact_boxRight : IsExact (boxRight (X' := X') V) := by
  refine ⟨fun s => LinearMap.lTensor_surjective _ ((X.snd X').pullLin_surjective s), fun u v e => ?_⟩
  have := boxMap_exact_right V e
  rwa [boxMap, boxMap, show (X.fst X').pullMap (𝟙 V) = _ from (X.fst X').pullFunctor.map_id _] at this

variable {V V'}

theorem on_box {S : Set X.Point} {S' : Set X'.Point} (o : V.IsCoherentSupportedIn S) (o' : V'.IsCoherentSupportedIn S') : (V.box V').IsCoherentSupportedIn ((X.fst X').pt ⁻¹' S ∩ (X.snd X').pt ⁻¹' S') :=
  have h {X Y : Variety k} (f : Map Y X) {V : X.Mod} {S} (o : V.IsCoherentSupportedIn S) : (f.pull V).IsCoherentSupportedIn (f.pt ⁻¹' S) :=
    ⟨o.1.pull f, fun _ m => o.2 (f.supp_pull_subset V m)⟩
  (h (X.fst X') o).tensor (h (X.snd X') o')

private theorem exists_hom (p : X.O ⟶ V) (p' : X'.O ⟶ V') : ∃ u : (X.prod X').O ⟶ V.box V',
    ∀ a : X.A ⊗[k] X'.A, u a = V.toBox V' (map (p.hom.restrictScalars k) (p'.hom.restrictScalars k) a) := by
  let u : (X.prod X').O ⟶ V.box V' := ⟨.toSpanSingleton _ _ (V.toBox V' (p 1 ⊗ₜ p' 1)), fun m =>
    (V.box V').smul_mem' m (V.toBox_mem V' (p.map_mem X.one_mem) (p'.map_mem X'.one_mem)) (add_zero _)⟩
  refine ⟨u, fun a => ?_⟩
  induction a using TensorProduct.inductionOn with
  | tmul a b =>
    have e {X : Variety k} {V : X.Mod} (p : X.O ⟶ V) (a : X.A) : p.hom.restrictScalars k a = a • p 1 := by simp [← map_smul]
    rw [map_tmul, e, e, toBox_smul_left, toBox_smul_right, smul_smul]
    exact congrArg u.hom (show a ⊗ₜ[k] b = a ⊗ₜ 1 * 1 ⊗ₜ b by simp)
  | add a b ha hb => rw [map_add (TensorProduct.map ..), map_add (toBox ..), ← ha, ← hb]; exact u.hom.map_add ..

private theorem exists_quot (p : X.O ⟶ V) (p' : X'.O ⟶ V') (s : Surjective p.hom) (s' : Surjective p'.hom) (I : Ideal (X.prod X').A)
    [(X.prod X').Homog I] (e : ∀ a : X.A ⊗[k] X'.A, map (p.hom.restrictScalars k) (p'.hom.restrictScalars k) a = 0 ↔ a ∈ I) :
    ∃ u : (X.prod X').O.quot I ⟶ V.box V', Bijective u.hom := by
  have key {X : Variety k} {Q : X.Mod} (u : X.O ⟶ Q) (I) [X.Homog I] (e : u.hom.ker = I) (s : Surjective u.hom) : ∃ u : X.O.quot I ⟶ Q, Bijective u.hom :=
    ⟨desc u I e.ge, LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ e.le), .of_comp (g := I.mkQ) s⟩
  obtain ⟨u, hu⟩ := exists_hom p p'
  refine key u I (Ideal.ext fun a => ?_) fun v => ?_
  · exact (hu a).congr_left.trans ((map_eq_zero_iff _ (V.toBox_bijective V').1).trans (e a))
  · obtain ⟨v, rfl⟩ := (V.toBox_bijective V').2 v
    obtain ⟨a, rfl⟩ := TensorProduct.map_surjective (g := p.hom.restrictScalars k) (g' := p'.hom.restrictScalars k) s s' v
    exact ⟨a, hu a⟩

theorem exists_box_quot (I : Ideal X.A) (J : Ideal X'.A) (K : Ideal (X.prod X').A) [X.Homog I] [X'.Homog J] [(X.prod X').Homog K]
    (e : I.map (X.fst X').ring ⊔ J.map (X.snd X').ring = K) : ∃ u : (X.prod X').O.quot K ⟶ (X.O.quot I).box (X'.O.quot J), Bijective u.hom :=
  exists_quot (X.O.toQuot I) (X'.O.toQuot J) I.mkQ_surjective J.mkQ_surjective K <| SetLike.ext_iff.1 <|
    (Algebra.TensorProduct.map_ker _ _ (Ideal.Quotient.mkₐ_surjective k I) (Ideal.Quotient.mkₐ_surjective k J)).trans <| by
      rwa [show RingHom.ker (Ideal.Quotient.mkₐ k I) = _ from Ideal.mk_ker, show RingHom.ker (Ideal.Quotient.mkₐ k J) = _ from Ideal.mk_ker]

private def square {P Q : Variety k} (p : Map P X) (h : Map Q P) (f : Map Y X) (q : Map Q Y) (e : p.comp h = f.comp q) (V : X.Mod) :
    h.pull (p.pull V) ≅ q.pull (f.pull V) := (p.pullComp V h e).symm ≪≫ f.pullComp V q

private theorem square_apply {P Q : Variety k} (p : Map P X) (h : Map Q P) (f : Map Y X) (q : Map Q Y) (e) (v : V) :
    (square p h f q e V).hom (h.toPull _ (p.toPull V v)) = q.toPull _ (f.toPull V v) :=
  (congrArg (square p h f q e V).hom.hom (p.pullComp_toPull V h e v).symm).trans <|
    (congrArg (f.pullComp V q).hom.hom (inv_hom_apply ..)).trans (f.pullComp_toPull ..)

variable (V V') in
private def pullBox : (f.prodMap f').pull (V.box V') ≅ (f.pull V).box (f'.pull V') :=
  Map.pullTensor .. ≪≫ tensorCongr (square _ _ _ _ (Map.fst_pair ..) V) (square _ _ _ _ (Map.snd_pair ..) V')

def boxOver (u : f.pull V ⟶ N) (u' : f'.pull V' ⟶ N') : (f.prodMap f').pull (V.box V') ⟶ N.box N' := (pullBox f f' V V').hom ≫ boxMap u u'

theorem boxOver_apply (u : f.pull V ⟶ N) (u' : f'.pull V' ⟶ N') (v : V) (v' : V') :
    boxOver f f' u u' ((f.prodMap f').toPull _ (V.toBox V' (v ⊗ₜ v'))) = N.toBox N' (u (f.toPull V v) ⊗ₜ u' (f'.toPull V' v')) := by
  suffices e : (pullBox f f' V V').hom ((f.prodMap f').toPull _ (V.toBox V' (v ⊗ₜ v'))) = (f.pull V).toBox (f'.pull V') (f.toPull V v ⊗ₜ f'.toPull V' v') by
    rw [boxOver, Mod.hom_comp, LinearMap.comp_apply, e]; rfl
  refine (congrArg (tensorCongr (square _ _ _ _ (Map.fst_pair ..) V) (square _ _ _ _ (Map.snd_pair ..) V')).hom.hom (Map.pullTensor_toPull ..)).trans ?_
  exact congrArg₂ (tmul (Y.prod Y').A) (square_apply ..) (square_apply ..)

theorem boxOver_bijective (e : f.pull V ≅ N) (e' : f'.pull V' ≅ N') : Bijective (boxOver f f' e.hom e'.hom).hom :=
  (equiv (pullBox f f' V V' ≪≫ tensorCongr ((Y.fst Y').pullCongr e) ((Y.snd Y').pullCongr e'))).bijective

attribute [irreducible] boxOver

theorem boxOver_natural {P : Y.Mod} {P' : Y'.Mod} {a : f.pull U ⟶ P} {a' : f'.pull U' ⟶ P'} {b : f.pull V ⟶ N} {b' : f'.pull V' ⟶ N'}
    (u : U ⟶ V) (u' : U' ⟶ V') (w : P ⟶ N) (w' : P' ⟶ N') (e : ∀ v, b (f.toPull V (u v)) = w (a (f.toPull U v)))
    (e' : ∀ v, b' (f'.toPull V' (u' v)) = w' (a' (f'.toPull U' v))) {p : U.box U' ⟶ V.box V'} {q : P.box P' ⟶ N.box N'}
    (hp : ∀ v v', p (U.toBox U' (v ⊗ₜ v')) = V.toBox V' (u v ⊗ₜ u' v')) (hq : ∀ v v', q (P.toBox P' (v ⊗ₜ v')) = N.toBox N' (w v ⊗ₜ w' v')) :
    (f.prodMap f').pullMap p ≫ boxOver f f' b b' = boxOver f f' a a' ≫ q := by
  refine Map.pull_ext _ ((toBox_bijective U U').2.forall.2 fun x => ?_)
  induction x using TensorProduct.inductionOn with
  | tmul v v' =>
    show boxOver f f' b b' ((f.prodMap f').toPull _ (p _)) = q (boxOver f f' a a' _)
    rw [hp, boxOver_apply, boxOver_apply, hq, e, e']
  | add _ _ a b => simp only [map_add, a, b]

variable (V V')

private theorem id_natural (u : U ⟶ V) (v : U) :
    (Map.pullId V).hom ((Map.id X).toPull V (u v)) = u ((Map.pullId U).hom ((Map.id X).toPull U v)) := by
  rw [Map.pullId_toPull, Map.pullId_toPull]

theorem like_tor_left (i : ℕ) : Like .univ ((f.prodMap (.id X')).tor (V.box V') i) ((f.tor V i).box V') := by
  let T := (f.prodMap (.id X')).rightExact
  let θ (V : X.Mod) (V' : X'.Mod) := boxOver f (.id X') (𝟙 (f.pull V)) (Map.pullId V').hom
  have b (V V') : Bijective (θ V V').hom := boxOver_bijective f _ (.refl _) _
  obtain ⟨N, ⟨P, u, v, hu, hv⟩, l⟩ := (isExact_boxLeft V').like_tor (T := T) (T' := f.rightExact) (U := .univ) (isExact_boxLeft V')
    ⟨(θ · V'), fun _ _ u => by apply boxOver_natural f (.id X') u (𝟙 V') (f.pullMap u) (𝟙 V') <;> intros <;> rfl⟩ (fun _ => .of_bijective (b ..))
    (fun F _ => (isExact_boxRight F).acyclic (T := T) (fun F' _ => inferInstanceAs (Module.Flat _ (Map.Pull _ F ⊗[_] Map.Pull _ F')))
      (isExact_boxRight (f.pull F)) ⟨θ F, fun _ _ u => by
        refine boxOver_natural f (.id X') (𝟙 F) u (𝟙 (f.pull F)) u ?_ (id_natural _ u) ?_ ?_ <;> intros <;> rfl⟩ (b F) V') V i
  exact l.trans ⟨_, (boxLeft V').map v, (boxLeft V').map u, (hv.pull _).rTensor _, (hu.pull _).rTensor _⟩

theorem like_tor_right (i : ℕ) : Like .univ (((Map.id X).prodMap f').tor (V.box V') i) (V.box (f'.tor V' i)) := by
  let T := ((Map.id X).prodMap f').rightExact
  let θ (V : X.Mod) (V' : X'.Mod) := boxOver (.id X) f' (Map.pullId V).hom (𝟙 (f'.pull V'))
  have b (V V') : Bijective (θ V V').hom := boxOver_bijective _ f' _ (.refl _)
  obtain ⟨N, ⟨P, u, v, hu, hv⟩, l⟩ := (isExact_boxRight V).like_tor (T := T) (T' := f'.rightExact) (U := .univ) (isExact_boxRight V)
    ⟨θ V, fun _ _ u => by apply boxOver_natural (.id X) f' (𝟙 V) u (𝟙 V) (f'.pullMap u) <;> intros <;> rfl⟩ (fun _ => .of_bijective (b ..))
    (fun F _ => (isExact_boxLeft F).acyclic (T := T) (fun F' _ => inferInstanceAs (Module.Flat _ (Map.Pull _ F' ⊗[_] Map.Pull _ F)))
      (isExact_boxLeft (f'.pull F)) ⟨(θ · F), fun _ _ u => by
        refine boxOver_natural (.id X) f' u (𝟙 F) u (𝟙 (f'.pull F)) (id_natural _ u) ?_ ?_ ?_ <;> intros <;> rfl⟩ (b · F) V) V' i
  exact l.trans ⟨_, (boxRight V).map v, (boxRight V).map u, (hv.pull _).lTensor _, (hu.pull _).lTensor _⟩

end RamanujanBound.Variety.Gysin
