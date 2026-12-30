import Gln.GaussianModel.Ramanujan.Averaging.LiftJets
import Gln.GaussianModel.Ramanujan.Averaging.SheavesOverRoots
import Gln.GaussianModel.Ramanujan.Averaging.GenericFibre.Main
import Gln.GaussianModel.Ramanujan.Averaging.Poles.Main
import Gln.GaussianModel.Ramanujan.Laminations.Theta.Saturated

namespace RamanujanBound

open CategoryTheory Limits Variety GrMod Average

noncomputable section

variable {k K A : Type} [Field k] [Field K] [Fintype A] {P X : Variety k} {C D : LenCat K}

namespace GrMod

variable (E : X.Sheaf C) {a b c : X.G}

@[reassoc] theorem one_act (e : a = b) (x) : E.act a b 1 ≫ E.act b c x = E.act a c x := by subst e; simp
@[reassoc] theorem act_one' (e : b = c) (x) : E.act a b x ≫ E.act b c 1 = E.act a c x := by subst e; simp

end GrMod

variable [P.Projective] {B : P.Params} {β : B.generic.CMBound}

namespace Mean

variable (M : Mean A C D) {E : A → P.Sheaf C}

theorem onGeneric (h : ∀ a, (E a).OnGeneric B β) : (M.sheaf E).OnGeneric B β := by
  choose N cm e using h
  obtain rfl := funext e
  replace cm (a) := (cm a).map (M.T a).toFunctor
  have (a : A) := (cm a).isRegular
  exact ⟨M.sheaf N, ⟨isRegular_sum _ (M.total N), regular_sum _ (M.total N) fun a => (cm a).regular, deep_sum _ (M.total N) fun a => (cm a).deep⟩, rfl⟩

def retract (T : Set P.Point) [∀ a, HasSat T (E a)] [HasSat T (M.sheaf E)] : Retract (M.sheaf fun a => (E a).satOn T) ((M.sheaf E).satOn T) := by
  have key (S : Bicone fun a => ((E a).satOn T).map (M.T a).toFunctor) (U : Bicone fun a => (E a).map (M.T a).toFunctor) [HasSat T U.pt] :
      (∑ a, S.π a ≫ ((E a).satIso T _).inv ≫ satMap T (U.ι a)) ≫ ∑ a, satMap T (U.π a) ≫ ((E a).satIso T _).hom ≫ S.ι a = ∑ a, S.π a ≫ S.ι a := by
    rw [Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Preadditive.comp_sum, Fintype.sum_eq_single a fun b n => ?_] <;> rw [Category.assoc, Category.assoc, ← Category.assoc (satMap ..), ← satMap_comp]
    · rw [bicone_ι_π_self, satMap_id, Category.id_comp, Iso.inv_hom_id_assoc]
    · rw [bicone_ι_π_ne _ n.symm, satMap_zero, zero_comp, comp_zero, comp_zero]
  exact ⟨_, _, (key (M.bicone _) (M.bicone E)).trans (M.total _)⟩

end Mean

namespace Average

variable {R : Roots B} {n : ℕ} {I : Ideal P.A} {G : Graph (horizontal B I) n} {M N : (R.stage n).Sheaf C} {d : P.G}

@[simps!] def resHom (u : N ⟶ M.twist ((R.toBase n).deg d)) : R.res N ⟶ (R.res M).twist d :=
  homMk (fun _ => u.app _ ≫ M.act _ _ 1) fun a b x h => by
    change N.act _ _ _ ≫ _ = _ ≫ (R.res M).act _ _ x
    rw [u.comm_assoc, Category.assoc, restrict_act _ _ _ _ (by simpa), one_act _ (map_add ..).symm, DirectSum.decompose_of_mem_same _ h]
    exact _ ≫= M.act_one' (map_add ..).symm _

theorem summand_of_retract [P.Homog I] [B.Good I] {E : P.Sheaf C} (h : E.OnGeneric B β) (r : Retract (R.res M) (E.satOn (horizontal B I))) {x : P.A}
    (m : x ∈ P.deg (d + d)) (u : N ⟶ M.twist ((R.toBase n).deg d)) (v : M ⟶ N.twist ((R.toBase n).deg d))
    (e : ∀ b, u.app b ≫ v.app _ = N.act b _ ((R.toBase n).ring x)) : Summand B.genericMap (zeros _ (I.map B.genericMap.ring)) β d ⟨_, x, m⟩ (R.res N) := by
  obtain ⟨_, _, f, cm, sat, ⟨i⟩⟩ := h.exists_iso I
  replace r := r.trans (.ofIso i)
  refine ⟨_, _, f, cm, sat, resHom u ≫ (twistF _ _ d).map r.i, (twistF _ _ d).map (r.r ≫ resHom v) ≫
    ⟨fun _ => (R.res N).act _ _ 1, fun _ _ _ => ((R.res N).act_one' (add_assoc ..) _).trans ((R.res N).one_act (add_assoc ..) _).symm⟩, fun b => ?_⟩
  rw [Category.assoc, ← Functor.map_comp_assoc, r.retract_assoc]
  change (u.app _ ≫ M.act _ _ 1) ≫ (v.app _ ≫ N.act _ _ 1) ≫ (R.res N).act (b + d + d) (b + (d + d)) 1 = (R.res N).act b (b + (d + d)) x
  rw [restrict_act _ _ _ _ (by simpa [add_assoc] using P.one_mem), restrict_act _ _ _ _ (by simpa), RingHom.map_one, Category.assoc, Category.assoc, v.comm_assoc,
    reassoc_of% e]
  exact (N.act_one'_assoc (by simp only [map_add]) ..).trans ((N.act_one'_assoc (by simp only [map_add]) ..).trans (N.act_one' (by rw [add_assoc]) _))

theorem Roots.Lies.mean (M : Mean A C D) {E : A → (R.stage n).Sheaf C} (h : ∀ a, R.Lies G (E a).el) : R.Lies G (M.sheaf E).el :=
  (Lies.pi fun a => (h a).map (M.T a).toFunctor).of_equiv (.ofBijective _ (bijective_sum _ (M.total E)))

variable {p : ℕ} [Fact p.Prime] {J : Ideal P.A} (F : P.Frames p J) {C' : ℕ → LenCat K} (T : ∀ n, LenFunctor K C (C' n) (((p : ℝ) ^ n) ^ P.dim)⁻¹)

theorem Rooted.theta [X.Projective] {M : X.Sheaf C} {l} {q : Polynomial K} (h : Rooted l q M) (f) : Rooted l q ((F.theta f T).obj M) :=
  ⟨F.saturated_theta f T h.saturated, fun _ _ => F.theta_act f T _ _ _ fun _ => h.kills ..⟩

theorem Roots.Lies.theta (h : R.Lies G M.el) (f) : R.Lies G ((F.theta f T).obj M).el :=
  ⟨fun x m => Covering.smul_element_eq_zero fun a b => by
    simpa only [Finset.sum_singleton, one_smul] using F.theta_act f T (M := M) {()} (fun _ => 1) (fun _ => (R.toProd n).ring x) (a := a) (b := b)
      fun _ => by simp only [Stage.act_eq_zero (Module.mem_annihilator.2 (h.kills x m)), smul_zero, Finset.sum_const_zero],
    F.saturated_theta f T h.saturated⟩

theorem summand_corner [P.Integral] [Algebra k K] {Γ Ω : Type} [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω] {π : P.Covering Γ} {𝒞 : Colours Ω}
    [𝒞.Invariant Γ] [B.Good π.I] {G : Graph (horizontal B π.I) n} {M : Mean A D C} {l : A → Lifted D R π 𝒞} (h : ∀ a, (l a).E.OnGeneric B β)
    {N} (e : N ≅ (F.theta (R.toBase n) T).obj (corner M l G)) (i : F.ι) (m : F.s i ∈ P.deg (F.a + F.a)) :
    Summand B.genericMap (zeros _ (π.I.map B.genericMap.ring)) β F.a ⟨_, _, m⟩ (R.res N) := by
  obtain ⟨U, ⟨s⟩⟩ : ∃ U : LenFunctor K C _ 1, Nonempty (Theta.Similar (F.theta (R.toBase n) T) (mapCoefficientsFunctor _ U.toFunctor) _ _) :=
    ⟨Frames.fibre T, F.similar (R.toBase n) T i⟩
  have g := M.onGeneric h
  have := g.hasSat π.I
  let r (a) := (l a).onFibre.resIso G
  have one : Retract (R.res (corner M l G)) (M.sheaf fun a => (l a).E.satOn (horizontal B π.I)) :=
    ⟨M.hom fun a => (r a).hom, M.hom fun a => (r a).inv,
      hom_ext fun b => (M.map_comp ..).symm.trans (.trans (congrArg M.map (funext fun a => hom_inv_app (r a) b)) M.map_id)⟩
  refine summand_of_retract (M := (corner M l G).map U.toFunctor) (g.map U.toFunctor)
    (((one.trans (M.retract _)).map (mapCoefficientsFunctor _ U.toFunctor)).trans (.ofIso (satIso _ _ U.toFunctor).symm)) m (e.hom ≫ s.out _) (s.into _ ≫ (twistF ..).map e.inv) fun b => ?_
  rw [comp_app, comp_app, Category.assoc, reassoc_of% s.out_into]
  exact (_ ≫= e.inv.comm ..).trans (hom_inv_app_assoc ..)

end Average

end

end RamanujanBound
