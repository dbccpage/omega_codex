import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.SignOperators
import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.Family.Degrees

noncomputable section
namespace GaussianFoundations.Points.Construction.GaussianMixingBounds
open Finset Lin.Sub Recording Maass Filter Fam
variable {L : Lin} [World L] {P ι κ : Type} [Fintype P] [DecidableEq P] [Finite ι] [Finite κ] (Q : Partition L P) (t : P → ZMod 2)

theorem sign_comm (T : (ι → L.M) →+ κ → L.M) (h : ∀ a, ∀ x ∈ (Q a).pow ι, T x ∈ (Q a).pow κ) (x) : sign Q t (T x) = T (sign Q t x) := by
  rw [← sum_proj Q x]; simp only [map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sign_apply Q t (proj_mem Q a x), sign_apply Q t (h a _ (proj_mem Q a x))]; split <;> simp

def signHom : L.M →+ L.M := .mk' (fun x => sign Q t (fun _ : Unit => x) ()) fun x y => congrFun (map_add (sign Q t) (fun _ : Unit => x) fun _ => y) ()

theorem sign_eq (x : ι → L.M) : sign Q t x = fun i => signHom Q t (x i) := funext fun i =>
  (congrFun (sign_comm Q t (.mk' (fun x (_ : Unit) => x i) fun _ _ => rfl) (fun _ _ m => mem_pow.2 fun _ => mem_pow.1 m i) x) ()).symm

theorem sign_mat (f : Mat ι κ) (x) : sign Q t (f.app x) = f.app (sign Q t x) := by ext; simp only [sign_eq, Mat.app_natural]

def signEmb : Emb L L where
  toHom := .mk' (signs _ Q t ·) (fun _ _ => by ext; simp [mem_signs])
    (fun f X => by ext; simp [signs_apply, sign_mat]) fun _ _ => by ext; simp [mem_signs, sign_mat]
  rk_eq := rk_sign Q t

variable {k : Type} [Field k] [Module k L.M] [Scalars k L]

instance : (signEmb Q t).KeepsScalars k := Hom.keepsScalars _ fun a => by
  have e x : a • signHom Q t x = signHom Q t (a • x) :=
    (congrFun (sign_comm Q t (DistribSMul.toAddMonoidHom _ a) (fun _ _ m => smul_mem _ a m) fun _ : Unit => x) ()).symm
  have i : Function.Involutive (signHom Q t) := fun x => congrFun (sign_sign Q t fun _ : Unit => x) ()
  ext x
  change x ∈ signs _ Q t _ ↔ _
  simp [mem_signs, sign_eq, e, i.injective.eq_iff]

variable [Ground k] [Uncountable k] [CharZero k] (X : Type) [Variety k X] {J : Type} [Finite J]

theorem fibre_signEmb (Y : (Fam X L).Sub ι) : ∀ᶠ p in general X, (((signEmb Q t).toPartialRankEmbedding ⊤).fam X Y).fibre p = signs ι Q t (Y.fibre p) :=
  fibre_fam ((signEmb Q t).toPartialRankEmbedding ⊤) (Eventually.of_forall fun _ => trivial)

variable (ι) in
def famSigns : Recording.Action ((Fam X L).Sub ι) (P → ZMod 2) :=
  let φ t : Emb (Fam X L) (Fam X L) := (((signEmb Q t).toPartialRankEmbedding ⊤).fam X).compEmb (.id _) fun _ _ _ => Eventually.of_forall fun _ => trivial
  { map t := .ofEmb (φ t)
    zero Y := Fam.eq_iff.2 ((fibre_signEmb Q 0 X Y).mono fun _ e => e.trans (Recording.Action.zero ..))
    add t u Y := Fam.eq_iff.2 <| by
      filter_upwards [fibre_signEmb Q (t + u) X Y, fibre_signEmb Q u X Y, fibre_signEmb Q t X (φ u Y)] with p a b e
      exact a.trans ((Recording.Action.add ..).trans (e.trans (congrArg _ b)).symm)
    rk_eq t := (φ t).rk_eq }

theorem fibre_famSigns (Y : (Fam X L).Sub ι) : ∀ᶠ p in general X, (famSigns ι Q X t Y).fibre p = signs ι Q t (Y.fibre p) := fibre_signEmb Q t X Y

variable [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {V : Vars c} {Q} (q : Q.In V.Coef)
include q

theorem fin_signs {x} {Y : L.Sub ι} (h : V.Fin x Y) : V.Fin x (signs ι Q t Y) ∧ V.deg x (signs ι Q t Y) = V.deg x Y := by
  have m t : V.Coef.HasMap (sign (ι := ι) Q t) := .sum fun a _ => .comp (by dsimp only; split; exacts [.one, .neg .one]) (hasMap_proj Q q a)
  have f t {Y : L.Sub ι} (h : V.Fin x Y) : V.Fin x (signs ι Q t Y) := Class.HasMap.image (Vars.fin_of_coef (m t)) h
  have l t {Y : L.Sub ι} (h : V.Fin x Y) : V.deg x Y ≤ V.deg x (signs ι Q t Y) := by
    have e : (sign (ι := ι) Q t).preimage ⊥ = ⊥ := (Lin.Map.injective_iff _).1 (Function.Involutive.injective (sign_sign Q t))
    simpa [e, signs_apply] using Vars.deg_fibre (m t) h (Class.bot _)
  exact ⟨f t h, le_antisymm (by simpa [← Recording.Action.add] using l (-t) (f t h)) (l t h)⟩

variable [c.C.toClass.HasScalars k] {U : Type} [AddCommGroup U] [Module ℝ U] [ShiftRightModule c.spectrum U] {π : ShiftEquivariantMap U (Axis c → c.spectrum.N)}
  {Y : (Fam (J → M k) L).Sub ι} (h : V.AllFin π Y)
include h

theorem allFin_famSigns (l : famSigns ι Q _ t Y ≤ const _ (V.amb.pow ι)) : V.AllFin π (famSigns ι Q _ t Y) where
  probe x := Vars.famFin_iff.2 ⟨(fibre_famSigns Q t _ Y).mp ((h.1 x).mono fun _ f e => e ▸ (fin_signs t q f.1).1), l⟩
  vector v := (fin_fam ((signEmb Q t).toPartialRankEmbedding ⊤) (Eventually.of_forall fun _ => trivial)).2 (h.2 v)

theorem bothForms_famSigns : V.bothForms π (famSigns ι Q _ t Y) = V.bothForms π Y := by
  have a x : V.famDeg (π x) (famSigns ι Q _ t Y) = V.famDeg (π x) Y := common_eq <| by
    filter_upwards [fibre_famSigns Q t _ Y, h.1 x, Vars.deg_general (h.1 x).fin] with _ e f d
    rw [e, (fin_signs t q f.1).2, d]
  have b v : Fam.deg v (famSigns ι Q _ t Y) = Fam.deg v Y := deg_fam ((signEmb Q t).toPartialRankEmbedding ⊤) (Eventually.of_forall fun _ => trivial)
  classical exact dite_congr (by simp only [a, b]) (fun _ => by simp only [a, b]) fun _ => rfl

end GaussianFoundations.Points.Construction.GaussianMixingBounds
