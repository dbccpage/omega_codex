import Gln.GaussianModel.Ramanujan.Pairing.FlatModules.LocalVanishing
import Gln.GaussianModel.Ramanujan.Pairing.FlatModules.ClassOfFlatModule
import Gln.GaussianModel.Ramanujan.Pairing.TorsionFunctor.Defs
import Gln.GaussianModel.Ramanujan.Module.Large.OrdinaryCohomology
import Gln.GaussianModel.Ramanujan.Sheaf.Regular

noncomputable section
namespace RamanujanBound
open CategoryTheory Function TensorProduct Variety Axes Pairing Filter

variable {k : Type} [Field k] {X Y : Variety k} {f : Map Y X}

namespace Pairing.Corner

scoped instance overBase (𝒜 : X.Alg) : Algebra X.A (𝒜.Comap f) := .compHom _ f.ring

theorem smul_mem_of_map {T : Type} [AddCommGroup T] [Module X.A T] {𝒜 : X.Alg} [Module (𝒜.Comap f) T] [IsScalarTower X.A (𝒜.Comap f) T] {J : Ideal X.A}
    {y : Y.A} (h : y ∈ J.map f.ring) (t : T) : algebraMap Y.A (𝒜.Comap f) y • t ∈ (J • ⊤ : Submodule X.A T) := by
  induction h using Submodule.span_induction generalizing t with
  | mem _ h => obtain ⟨a, m, rfl⟩ := h; exact Set.mem_of_eq_of_mem (algebraMap_smul (𝒜.Comap f) a t) (Submodule.smul_mem_smul (N := ⊤) m trivial)
  | zero => simp
  | add _ _ _ _ a b => rw [map_add, add_smul]; exact add_mem (a t) (b t)
  | smul a y _ h => rw [smul_eq_mul, mul_comm, map_mul, mul_smul]; exact h _

abbrev base (𝒜 : X.Alg) (inj : Injective f.deg) (c : Coords Y) : (c.axes (𝒜.comap f)).Base X where
  deg := f.deg
  injective := inj
  mem h := (𝒜.comap f).algebraMap_mem (f.map_mem h)
  irr i := (Ideal.radical_le_radical_iff.2 f.irr_le (c.polarises.mem_radical (c.S.mem i))).imp fun _ h => by
    simpa using smul_mem_of_map (𝒜 := 𝒜) h (1 : 𝒜.Comap f)

theorem keeps (𝒜 : X.Alg) (flat : f.FlatOn .univ) (c : Coords Y) {U V : X.Mod} (u : U ⟶ V) (h : X.InjOn .univ (u.hom.lTensor 𝒜.B)) :
    (c.axes (𝒜.comap f)).Keeps (𝒜.Comap f) u.hom := fun z hz i => by
  obtain ⟨e, he⟩ : ∃ e : ∀ U : X.Mod, 𝒜.Comap f ⊗[X.A] U ≃+ f.Pull (𝒜.B ⊗[X.A] U),
      ∀ U (y : Y.A) b m, e U ((y • 𝒜.toComap f b) ⊗ₜ m) = y • f.toPull _ (b ⊗ₜ m) :=
    letI := f.ring.toAlgebra; ⟨fun U => (TensorProduct.assoc X.A Y.A 𝒜.B U).toAddEquiv, fun _ _ _ _ => rfl⟩
  have ind {P : 𝒜.Comap f ⊗[X.A] U → Prop} (add : ∀ s t, P s → P t → P (s + t)) (gen : ∀ (y : Y.A) b m, P ((y • 𝒜.toComap f b) ⊗ₜ m)) z : P z := by
    induction z with
    | add _ _ a b => exact add _ _ a b
    | tmul b m =>
      have add (a b : 𝒜.Comap f) (p : P (a ⊗ₜ m)) (q : P (b ⊗ₜ m)) : P ((a + b) ⊗ₜ m) := add_tmul (R := X.A) a b m ▸ add _ _ p q
      exact (𝒜.comap f).mod.induction (P := fun b => P (b ⊗ₜ m)) (fun _ _ h => Alg.comapDeg_induction h (fun _ _ _ _ _ _ _ => gen ..) add) add b
  have nat : ∀ z, f.pullLin (u.hom.lTensor 𝒜.B) (e U z) = e V (u.hom.lTensor _ z) :=
    ind (fun _ _ a b => by simp only [map_add, a, b]) (by simp [he])
  have smul (y : Y.A) : ∀ z, e U (algebraMap Y.A (𝒜.Comap f) y • z) = y • e U z :=
    ind (fun _ _ a b => by simp only [map_add, smul_add, a, b]) fun _ _ _ => by rw [smul_tmul', algebraMap_smul, smul_smul, he, he, mul_smul]
  let v := Variety.Mod.tensorMap (𝟙 𝒜.mod) u
  have null := (Variety.Mod.injOn_univ (f.pullMap v)).1 (flat.injOn (u := v) (Set.mapsTo_univ ..) h) ⟨e U z, (nat z).trans (by rw [hz, map_zero])⟩
  refine (mem_torsion_iff_radical.1 null |> Ideal.radical_le_radical_iff.2 <| c.polarises.mem_radical (c.S.mem i)).imp fun n w => ?_
  rw [← (e U).map_eq_zero_iff, ← map_pow, smul]
  exact congrArg Subtype.val w

end Pairing.Corner

open scoped Pairing.Corner

namespace Variety.Alg.Action

variable {𝒜 : X.Alg} {D : Type} [SmallCategory D] [Abelian D] {N N' : X.Sheaf D} (α : 𝒜.Action (.id X) N) (α' : 𝒜.Action (.id X) N') {R : Type} [Ring R]
  (U : D ⥤ ModuleCat.{0} R) [U.Additive]

def toTot : N.mod U ≃+ Tot (α.module.map U) :=
  let g : Tot (α.module.map U) →+ N.mod U := DirectSum.toAddMonoid (N.of U)
  have h a m : g (Tot.of _ a m) = N.of U a m := DirectSum.toAddMonoid_of (N.of U) a m
  (N.desc U fun a => (Tot.of (α.module.map U) a).toAddMonoidHom).toAddEquiv g
    (AddMonoidHom.ext (GrMod.mod_induction (by simp [h]) fun _ _ a b => by rw [map_add, a, b]; rfl))
    (AddMonoidHom.ext (Tot.induction (by simp [h]) fun _ _ a b => by rw [map_add, a, b]; rfl))

theorem toTot_of (a m) : α.toTot U (N.of U a m) = Tot.of (α.module.map U) a m :=
  N.desc_of U (fun a => (Tot.of (α.module.map U) a).toAddMonoidHom) m

theorem toTot_smul (x : X.A) (t) : α.toTot U (x • t) = algebraMap X.A 𝒜.B x • α.toTot U t := by
  induction t using GrMod.mod_induction with
  | add _ _ u v => simp only [map_add, smul_add, u, v]
  | of a m =>
    induction x using X.O.induction with
    | add _ _ u v => simp only [map_add, add_smul, u, v]
    | mem g x h => rw [N.smul_of U h rfl, toTot_of, toTot_of, Tot.smul_of _ (𝒜.algebraMap_mem h) rfl, GrMod.map_act, α.act_algebraMap]; rfl

theorem toTot_map (u : N ⟶ N') (h t) : α'.toTot U (GrMod.modMap U u t) = Tot.map ((GrMod.mapCoefficientsFunctor _ U).map (α.hom α' u h)) (α.toTot U t) := by
  induction t using GrMod.mod_induction with
  | add _ _ u v => simp only [map_add, u, v]
  | of a m => rw [GrMod.modMap_of, toTot_of, toTot_of, Tot.map_of]; rfl

theorem good_module [X.Projective] [Limits.PreservesFiniteLimits U] [Limits.PreservesFiniteColimits U] [r : N.IsRegular] (c : Pairing.Coords X)
    (sat : X.SaturatedOn .univ N.el) {g} (h : N.el.Good g) : (c.axes 𝒜).Good (α.module.map U) g := by
  let E : (c.affine 𝒜).Elements (fun g => g) (α.module.map U) (N.mod U) :=
    ⟨fun _ _ => rfl, N.of U, N.of_injective U, N.mem_deg U, fun h m => .trans congr(N.of U _ (U.map $(α.act_algebraMap _) m)) (N.of_act U h m)⟩
  refine Axes.good_iff.2 ⟨E.isIso_of_saturated g (GrMod.saturated_mod sat (𝟭 D) U), fun j l => ?_⟩
  obtain ⟨i, rfl⟩ := Int.eq_succ_of_zero_lt l
  exact (E.isZero_iff g (i + 1)).2 (GrMod.H_eq_bot_mod (𝟭 D) U (h.higher i))

end Variety.Alg.Action

namespace Variety.Covering.Operators

variable [X.Projective] {Γ Ω : Type} [Group Γ] {C : X.Covering Γ} [MeasurableSpace Ω] {𝒞 : Colours Ω} [MulAction Γ Ω] [𝒞.Invariant Γ] (O : C.Operators 𝒞)

section
variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}

def colouredBase [Algebra X.A B] (β : 𝔸.Base X) (flat : 𝔸.FlatAlong C.Z) (ψ : O.B →ₗ[X.A] B) (mem : ∀ g, ∀ z ∈ O.deg g, ψ z ∈ 𝒜 (β.deg g)) :
    𝔸.ColouredBase₂ C 𝒞 where
  toBase := β
  flat := @flat
  Rep x c s a := ∃ h z, O.Rep (C.closure x h 1) x.ideal c s z ∧ ψ z = a
  rep_mem := fun ⟨_, _, h, e⟩ => e ▸ mem _ _ h.mem
  exists_rep c y x := let ⟨s, z, n, h⟩ := O.exists_Rep (base_closure (h := x) (γ := 1)).ge c y; ⟨s, _, n, x, z, h, rfl⟩
  agree := by
    rintro x y c s t _ _ hx l ⟨_, z, h, rfl⟩ ⟨hy, w, h', rfl⟩
    refine ((rep_smul (C.move x y)).1 (h.mono ?_ l)).vanishes (f := .id X) β ψ (Ideal.map_id _).le base_closure.ge h'
    rintro ⟨w, γ⟩ ⟨a, e⟩
    exact ⟨l.trans a, by simpa [inv_mul_eq_iff_eq_mul, C.move_mul hx l a] using e⟩

end

def colouredBaseOfFlat (flat : f.FlatOn .univ) (inj : Injective f.deg) (c : Pairing.Coords Y) : (c.axes (O.toAlg.comap f)).ColouredBase₂ C 𝒞 :=
  O.colouredBase (Corner.base _ inj c)
    (flatAlong_of_keeps fun _ _ _ u v i e s w => Corner.keeps _ flat c u fun x _ => (em (x ∈ C.Z)).elim (O.flat.injOn_lTensor (.of_injective i) x)
      (w.injOn_lTensor_of_coker (g := v.hom) (.of_injective i) (.of_exact e) (.of_surjective s) x))
    { O.toComap f with map_smul' := (O.toComap f).map_smulₛₗ } fun g z h => Submodule.subset_span ⟨0, g, 1, Y.one_mem, z, h, zero_add _, one_smul ..⟩

theorem cls_of_off [C.Smooth] (flat : f.FlatOn .univ) (inj : Injective f.deg) (c : Pairing.Coords Y) {R : Type} [Ring R] [BigLength R]
    {Q : (c.axes (O.toAlg.comap f)).Large R} (h : ∀ w : Y.Point, f.pt w ∈ C.Z → ∃ (σ : Y.Form) (x : Subring.center _), algebraMap _ _ σ.val = x.1 ∧
      (σ.val ∉ w.ideal ∧ Descent.Off x Q ∨ σ.val ∈ w.ideal ∧ IsIso (((c.axes _).toTwist R x σ.deg).app Q))) :
    (O.colouredBaseOfFlat flat inj c).Near Q ∧ (O.colouredBaseOfFlat flat inj c).cls Q = 0 := ColouredBase₂.cls_of_off _ (c.base _) f (fun _ => rfl) h

variable {K : Type} [Field K] {D : LenCat K} {N N' : Y.Sheaf D}

def HasClass (α : O.toAlg.Action f N) (l : X.Point → X.Mod → 𝒞 → ℝ) : Prop := ∀ flat inj (c : Pairing.Coords Y) (e : Enlargement D),
  (O.colouredBaseOfFlat flat inj c).Near (((c.axes _).of e.R).obj (α.comap.module.map e.F)) ∧
    (O.colouredBaseOfFlat flat inj c).cls (((c.axes _).of e.R).obj (α.comap.module.map e.F)) = l

structure Shows (α : O.toAlg.Action f N) (α' : O.toAlg.Action f N') (u : N ⟶ N') (ε : 𝒞 → (N' ⟶ N')) {x : X.Point} (z : x ∈ C.Z) : Prop where
  comm (b m) : u.el (α.ρ b m) = α'.ρ b (u.el m)
  kills (a b) : ∀ s ∈ x.ideal, N'.act a b (f.ring s) = 0
  iso (e : Enlargement D) : Y.IsoOn .univ (Mod.modIdealMap (GrMod.modMap e.F u) (x.ideal.map f.ring)).hom
  saturated : Y.SaturatedOn .univ N'.el
  regular : N'.IsRegular
  rules : SetRules ε
  acts {c} {s : X.A} {b} : s • O.colour c - C.toGerms b ∈ C.vanish _ (C.closure x z 1) x.ideal → ∀ m, α'.ρ b m = f.ring s • (ε c).el m

theorem hasClass [Y.Projective] [C.Smooth] {α : O.toAlg.Action f N} {l} (hl : C.IsClass l) (junk : ∀ x (V : X.Mod), ¬ (x ∈ C.Z ∧ V.Over x) → l x V = 0)
    (flat : ∀ e : Enlargement D, ∀ x ∈ C.Z, (∀ b, X.FlatOn {x} (GrMod.mod ((N.twist b).restrict f.deg f.ring fun _ _ => f.map_mem) e.F)) ∨
      ∃ s : X.Form, s.val ∈ x.ideal ∧ Inverts (f.deg s.deg) (f.ring s.val) N) {a : X.G} (ample : X.Ample a)
    (value : ∀ x (z : x ∈ C.Z), ∃ (N' : _) (α' : _) (u : N ⟶ N') (ε : _), O.Shows α α' u ε z ∧
      ∀ g, ∀ᶠ n : ℕ in atTop, N'.el.Good (f.deg (g + n • a)) ∧ ∀ c, rank ((ε c).app (f.deg (g + n • a))) = l x (x.sheaf.twist (g + n • a)) c) :
    O.HasClass α l := fun hf inj c e => by
  have act {N : Y.Sheaf D} (α : O.toAlg.Action f N) a b (s : X.A) :
      (α.comap.module.map e.F).act a b (algebraMap X.A (O.toAlg.Comap f) s) = e.F.map (N.act a b (f.ring s)) := e.F.congr_map (α.comap.act_algebraMap _)
  refine ((O.colouredBaseOfFlat hf inj c).cls_of ((Corner.base _ inj c).acyclic_of_points fun x z => (flat e x z).imp (fun h => ?_) fun h => ?_) hl ample
    fun x z => ?_).imp_right fun h => funext₂ fun x V => (em _).elim (fun m => h x (And.left m) V m.2) fun m => (ColouredBase₂.cls_eq_zero_of_not_over _ _ m).trans (junk x V m).symm
  · let W b : X.Sheaf D := (N.twist b).restrict f.deg f.ring fun _ _ => f.map_mem
    have act' b {g g' s} (h : s ∈ X.deg (g' - g)) := (act α _ _ s).trans (e.F.congr_map ((N.twist b).restrict_act f.deg f.ring (fun _ _ => f.map_mem) h).symm)
    exact (Corner.base _ inj c).flatOn_of_cosets h (fun b => (W b).of e.F) (fun b _ g _ h m => .trans congr((W b).of e.F g ($(act' b h) m)) ((W b).of_act e.F h m))
      fun b => ⟨(W b).descLin e.F (fun g => (Tot.of (α.comap.module.map e.F) (f.deg g + b)).toAddMonoidHom) fun g g' _ h m =>
        ((Tot.smul_of (α.comap.module.map e.F) (b := f.deg g' + b) ((Corner.base _ inj c).mem h) (by simp [← add_assoc]) m).trans
          congr(Tot.of (α.comap.module.map e.F) _ ($(act' b h) m))).symm, fun _ => (W b).descLin_of e.F _ _⟩
  · obtain ⟨s, m, i⟩ := h
    refine ⟨_, m, (inverts_iff ((Corner.base _ inj c).mem s.mem)).1 fun a b h => ?_⟩
    have := i a b h
    rw [act]; infer_instance
  obtain ⟨N', α', u, ε, h, large⟩ := value x z
  have := h.regular
  have comm := α.comap_comm α' u.el.hom h.comm
  have kills : Kills x.ideal (α'.comap.module.map e.F) := fun s m t => by
    induction t using Tot.induction with
    | add _ _ u v => rw [smul_add, u, v, add_zero]
    | of b w =>
      refine le_of_forms (J := Ideal.torsionOf X.A _ _) (fun s m => (Tot.smul_of _ ((Corner.base _ inj c).mem s.mem) rfl w).trans ?_) m
      rw [act, h.kills _ _ _ m]; simp
  have ideal {N : Y.Sheaf D} (α : O.toAlg.Action f N) {t : N.mod e.F} (m : t ∈ (x.ideal.map f.ring • ⊤ : Submodule Y.A _)) :
      α.comap.toTot e.F t ∈ (x.ideal • ⊤ : Submodule X.A _) :=
    Submodule.smul_induction_on m (fun y m t _ => α.comap.toTot_smul e.F y t ▸ Corner.smul_mem_of_map m _) fun _ _ a b => by rw [map_add]; exact add_mem a b
  have null {T : Type} [AddCommGroup T] [Module Y.A T] (n : Y.Null T) i (t : T) : ∃ n : ℕ, c.S.val i ^ n • t = 0 :=
    Ideal.radical_le_radical_iff.2 (mem_torsion_iff_radical.1 (n t)) (c.polarises.mem_radical (c.S.mem i))
  obtain ⟨ker, coker⟩ := (Mod.isoOn_univ _).1 (h.iso e)
  refine ⟨_, (GrMod.mapCoefficientsFunctor _ e.F).map (α.comap.hom α'.comap u comm), fun b B => e.F.map ((ε B).app b), ⟨kills, fun i t w => ?_, fun i t => ?_⟩,
    isFin_of_good ((eventually_large.1 N'.isRegular _ c.polarises 0).mono fun n g => α'.comap.good_module e.F c h.saturated (by simpa using g))
      fun _ => by simp [e.elen_obj], fun b => h.rules.map (GrMod.eval _ _ b ⋙ e.F), ?_, fun g => (large g).mono fun n ⟨good, rk⟩ =>
      ⟨α'.comap.good_module e.F c h.saturated good, fun B => .trans (by simp [e.erank_map]; rfl) (rk B)⟩⟩
  · obtain ⟨t, rfl⟩ := (α.comap.toTot e.F).surjective t
    replace w := (α'.comap.toTot e.F).map_eq_zero_iff.1 ((α.comap.toTot_map α'.comap e.F u comm t).trans w)
    refine (null ker i ⟨Submodule.Quotient.mk t, congrArg Submodule.Quotient.mk w⟩).imp fun n w => ?_
    rw [← map_pow, ← α.comap.toTot_smul]
    exact ideal α ((Submodule.Quotient.mk_eq_zero _).1 congr($w.1))
  · obtain ⟨t, rfl⟩ := (α'.comap.toTot e.F).surjective t
    refine (null coker i (Submodule.Quotient.mk (Submodule.Quotient.mk t))).imp fun n w => ?_
    obtain ⟨⟨m⟩, w⟩ := (Submodule.Quotient.mk_eq_zero _).1 w
    refine ⟨α.comap.toTot e.F m, .trans ?_ (α.comap.toTot_map α'.comap e.F u comm m)⟩
    rw [← map_pow, ← α'.comap.toTot_smul, eq_comm, ← sub_eq_zero, ← map_sub]
    exact Submodule.smul_le (P := ⊥) |>.2 (fun a m t _ => kills a m t) (ideal α' ((Submodule.Quotient.eq _).1 w))
  · rintro B s _ ⟨_, w, rep, rfl⟩ b m
    have mem := (O.colouredBaseOfFlat hf inj c).rep_mem ⟨z, w, rep, rfl⟩
    have : α'.comap.act b (f.deg s.deg + b) (O.toComap f w) = (ε B).app b ≫ N'.act _ _ (f.ring s.val) := (FreydMitchellEmbedding D).map_injective <| by
      ext m
      refine N'.of_injective (FreydMitchellEmbedding D) _ ?_
      refine (α'.comap.of_act (g := f.deg s.deg) (x := O.toComap f w) mem rfl m).trans ?_
      rw [α'.comap_toComap, h.acts rep.vanish]; simp [N'.smul_of _ (f.map_mem s.mem) rfl]
    refine (Tot.smul_of _ (g := f.deg s.deg) mem rfl m).trans (.trans ?_ (Tot.smul_of _ ((Corner.base _ inj c).mem s.mem) rfl _).symm)
    rw [act]
    exact congrArg _ congr($((e.F.congr_map this).trans (e.F.map_comp ..)) m)

end Variety.Covering.Operators
end RamanujanBound
