import Gln.GaussianModel.RationalPoints.Scalars.Maps
import Gln.GaussianModel.Foundations.Ultralimits.Quotient
import Gln.GaussianModel.Foundations.Ultralimits.SubquotientRank

noncomputable section
namespace GaussianFoundations
open Lin.Sub Lin.Map Points
variable {k : Type} [Field k] {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {L L' : Lin}

namespace Lin.Map

def toEnd : L.Map Unit Unit →+* AddMonoid.End L.M where
  toFun f := AddMonoidHom.mk' (fun x => f (fun _ => x) ()) fun x y => congrFun (map_add f (fun _ => x) fun _ => y) ()
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem toEnd_apply (f : L.Map Unit Unit) (x) : toEnd f x = f (fun _ => x) () := rfl
theorem isGraph (f : L.Map Unit Unit) : IsGraph f.graph (toEnd f) := fun _ => mem_graph.trans ⟨fun h => (congrFun h ()).symm, fun h => funext fun _ => h.symm⟩

end Lin.Map

abbrev Points.moduleOf (ρ : k →+* L.Map Unit Unit) : Module k L.M := .compHom _ (toEnd.comp ρ)

instance {M : Type} [AddCommGroup M] [Module k M] : Linear k (.ofModule k M) where
  graph a := ⟨ofModule (LinearMap.eqLocus (.proj (.inr ())) (a • .proj (R := k) (φ := fun _ => M) (.inl ()))), fun _ => .rfl⟩
  smul_mem a X := X.isSub a _

variable [Module k L.M] [Linear k L]

variable (k L) in
def Points.scalarHom : k →+* L.Map Unit Unit where
  toFun := ofScalar
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_smul]
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [add_smul]

@[simp] theorem Points.scalarHom_apply (a : k) : scalarHom k L a = ofScalar a := rfl

namespace PHom
variable (k) {P : Class L} [P.HasScalars k] (φ : PHom P L')

def scalarHom : k →+* L'.Map Unit Unit where
  toFun a := φ.onMap (Points.scalarHom k L a)
  map_one' := by rw [_root_.map_one, onMap_one]
  map_mul' _ _ := by rw [map_mul]; exact φ.onMap_comp (by simp) (by simp)
  map_zero' := by rw [map_zero, onMap_zero]
  map_add' _ _ := by rw [map_add]; exact φ.onMap_add (by simp) (by simp)

abbrev module : Module k L'.M := moduleOf (φ.scalarHom k)

variable {k}

theorem isGraph_module (a : k) : letI := φ.module k; IsGraph (φ (scalar L a)) (a • ·) := by
  rw [← graph_ofScalar, ← φ.graph_onMap (by simp)]; exact (φ.onMap (ofScalar a)).isGraph

end PHom

theorem Points.IsGraph.preserves_iff {L : Lin} {G : L.Sub (Unit ⊕ Unit)} {f} (h : IsGraph G f) (X : L.Sub ι) :
    (∀ x ∈ X, (fun i => f (x i)) ∈ X) ↔ G.right ι ⊓ X.comap (.pull (·, .inl ())) ≤ X.comap (.pull (·, .inr ())) := by
  refine ⟨fun l x m => ?_, fun l x m => ?_⟩
  · simp only [mem_inf, mem_right, h _, mem_comap, Mat.pull_app] at m ⊢
    simpa only [m.1] using l _ m.2
  · simpa using @l (fun p => Sum.elim (fun _ => x p.1) (fun _ => f (x p.1)) p.2) (by simpa [h _] using m)

namespace Hom
variable (k) (φ : Hom L L')

abbrev module : Module k L'.M := (φ.toPHom ⊤).module k

variable {k} in
theorem isGraph_module (a : k) : letI := φ.module k; IsGraph (φ (scalar L a)) (a • ·) := (φ.toPHom ⊤).isGraph_module a

theorem keepsScalars_module : letI := φ.module k; ∀ [Linear k L'], φ.KeepsScalars k :=
  letI := φ.module k; φ.keepsScalars fun a => isGraph_smul_iff.1 (φ.isGraph_module a)

theorem linear (s : φ.Surjective) : letI := φ.module k; Linear k L' := by
  let _ := φ.module k
  refine ⟨fun a => ⟨_, φ.isGraph_module a⟩, fun a X => ((φ.isGraph_module a).preserves_iff X).2 ?_ _⟩
  obtain ⟨X, rfl⟩ := s X
  simpa using φ.mono (((isGraph_scalar a).preserves_iff X).1 fun _ => X.smul_mem a)

theorem exists_linear (s : φ.Surjective) : ∃ (_ : Module k L'.M) (_ : Linear k L'), φ.KeepsScalars k :=
  let _ := φ.module k; have := φ.linear k s; ⟨_, _, φ.keepsScalars_module k⟩

end Hom

instance instModuleMQuot (N : Null L) : Module k N.Quot.M := N.proj.module k
instance (N : Null L) : Linear k N.Quot := N.proj.linear k N.proj_surjective
instance (N : Null L) : N.proj.KeepsScalars k := N.proj.keepsScalars_module k
instance instModuleMQuot_gaussianModel (r : Prerank L) : Module k r.Quot.M := r.proj.module k
instance (r : Prerank L) : Linear k r.Quot := r.proj.linear k r.proj_surjective
instance (r : Prerank L) : r.proj.KeepsScalars k := r.proj.keepsScalars_module k

namespace Class
variable (P : Class L)

instance instModuleMLin : Module k P.lin.M := ‹Module k L.M›

variable [P.HasScalars k]

instance : Linear k P.lin := ⟨fun a => ⟨P.toLin _ (P.scalar a), isGraph_scalar (L := L) a⟩, fun a X _ => (P.incl X).smul_mem a⟩
instance : P.incl.KeepsScalars k := ⟨id⟩
instance [Ranked L] : P.emb.KeepsScalars k := ⟨id⟩
instance : P.retract.KeepsScalars k := ⟨fun a => ⟨P.scalar a, P.incl_eq_iff.1 (by simp [P.scalar a])⟩⟩
instance [Ranked L] : P.retractEmb.KeepsScalars k := inferInstanceAs (P.retract.KeepsScalars k)
instance [Ranked L] [Ranked L'] [Module k L'.M] [Linear k L'] (φ : PartialRankEmbedding P L') [φ.KeepsScalars k] : φ.toEmb.KeepsScalars k :=
  Hom.keepsScalars _ fun a => by rw [PartialRankEmbedding.toEmb_apply]; simp

end Class

namespace Subquot
variable (S : Subquot L α)

instance instModuleSubtypeForallMMemSubTop : Module k S.top := inferInstanceAs (Module k (S.top.toSubmodule k))
instance instModuleMLin : Module k S.lin.M := inferInstanceAs (Module k (S.top.toSubmodule k ⧸ (S.bot.toSubmodule k).comap (S.top.toSubmodule k).subtype))

omit [Finite ι] in
theorem cls_smul (a : k) (t : ι → S.top) : S.cls (a • t) = a • S.cls t := rfl
omit [Finite ι] in
theorem flat_smul (a : k) (t : ι → S.top) : S.flat (a • t) = a • S.flat t := rfl

omit [Finite κ] in
theorem cls_act (f : Matrix κ ι k) (t) : S.cls (act f t) = act f (S.cls t) :=
  funext fun a => (act_natural f t (V' := S.lin.M) ⟨⟨fun x => S.cls (fun _ => x) (), fun _ _ => rfl⟩, fun _ _ => rfl⟩ a).symm

omit [Finite κ] in
theorem flat_act (f : Matrix κ ι k) (t) : S.flat (act f t) = act (kroneckerOneRight α f) (S.flat t) := by
  rw [act_kroneckerOneRight]; exact funext fun p => (act_natural f t (V' := L.M) ⟨⟨fun x => x.1 p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩ p.1).symm

instance : Linear k S.lin where
  graph a := ⟨S.lax (scalar L a), fun x => by
    refine S.mem_induce.trans ⟨?_, fun e => ?_⟩
    · rintro ⟨t, m, rfl⟩
      have : t (.inr ()) = a • t (.inl ()) := Subtype.ext (funext fun b => mem_scalar.1 (mem_left.1 m b))
      exact congrArg (fun x => S.cls (fun _ => x) ()) this
    · obtain ⟨t, rfl⟩ := S.cls_surjective x
      exact ⟨Sum.elim (fun _ => t (.inl ())) fun _ => a • t (.inl ()), mem_left.2 fun b => mem_scalar.2 rfl,
        funext (Sum.forall.2 ⟨fun _ => rfl, fun _ => e.symm⟩)⟩⟩
  smul_mem a Y x m := by
    obtain ⟨t, rfl⟩ := S.cls_surjective x
    rw [← cls_smul, ← flat_mem_lift, flat_smul]; exact smul_mem _ a (by simpa)

variable (f : Matrix κ ι k)

theorem lift_kcomap (Y : S.lin.Sub κ) : S.lift (Y.scalarComap f) = (S.lift Y).scalarComap (kroneckerOneRight α f) ⊓ S.top.right ι := by
  ext x
  by_cases m : x ∈ S.top.right ι
  · obtain ⟨t, rfl⟩ := S.mem_top_right.1 m
    simp only [mem_inf, m, mem_scalarComap, ← flat_act, flat_mem_lift, cls_act, and_true]
  · exact ⟨fun h => (m (S.lift_le _ h)).elim, fun h => (m h.2).elim⟩

theorem induce_scalarMap {X : L.Sub (ι × α)} (h : X ≤ S.top.right ι) : S.induce (X.scalarMap₂ (kroneckerOneRight α f)) = (S.induce X).scalarMap₂ f :=
  eq_of_forall_ge_iff fun Y => by
    rw [scalarMap_le_iff_le_scalarComap, induce_le_iff, induce_le_iff, inf_eq_left.2 (scalarMap_le_iff_le_scalarComap.2 (h.trans (right_le_scalarComap ..))), inf_eq_left.2 h, lift_kcomap]
    simp [scalarMap_le_iff_le_scalarComap, h]

theorem lift_scalarMap (Y : S.lin.Sub ι) : S.lift (Y.scalarMap₂ f) = (S.lift Y).scalarMap₂ (kroneckerOneRight α f) ⊔ S.bot.right κ := by
  have := S.lift_induce ((S.lift Y).scalarMap₂ (kroneckerOneRight α f))
  rwa [S.induce_scalarMap f (by simp), induce_lift, inf_eq_left.2 (scalarMap_le_iff_le_scalarComap.2 ((S.lift_le Y).trans (right_le_scalarComap ..)))] at this

theorem induce_kcomap {X : L.Sub (κ × α)} (h : S.bot.right κ ≤ X) : S.induce (X.scalarComap (kroneckerOneRight α f)) = (S.induce X).scalarComap f := by
  ext x
  obtain ⟨t, rfl⟩ := S.cls_surjective x
  rw [mem_scalarComap, ← cls_act, cls_mem_induce, cls_mem_induce, sup_eq_left.2 h, sup_eq_left.2 ((right_le_scalarComap ..).trans (scalarComap_mono _ h)),
    flat_act, mem_scalarComap]

theorem induce_le_scalarComap {f : Matrix κ ι k} {X : L.Sub (ι × α)} {X'} (h : X ≤ scalarComap (kroneckerOneRight α f) X') : S.induce X ≤ (S.induce X').scalarComap f := by
  rintro _ ⟨t, m, rfl⟩
  exact S.mem_induce.2 ⟨act f t, S.flat_act f t ▸ h m, S.cls_act f t⟩

instance : S.lax.KeepsScalars k := ⟨fun h => S.induce_le_scalarComap (by rw [scalarComap_kroneckerOneRight]; gcongr)⟩

variable (S : Subquot L Unit)

private theorem left_unit_inj {X Y : L.Sub ι} (h : X.left Unit = Y.left Unit) : X = Y := Lin.Sub.ext fun x => by
  simpa using SetLike.ext_iff.1 h fun p => x p.1

theorem raise_scalarMap (Y : S.lin.Sub ι) : S.raise (Y.scalarMap₂ f) = (S.raise Y).scalarMap₂ f ⊔ S.bot.pow κ :=
  left_unit_inj (by rw [left_raise, lift_scalarMap, left_sup, ← scalarMap_left_kroneckerOneRight, ← raise_bot, left_raise, left_raise, lift_bot])
theorem raise_kcomap (Y : S.lin.Sub κ) : S.raise (Y.scalarComap f) = (S.raise Y).scalarComap f ⊓ S.top.pow ι :=
  left_unit_inj (by rw [left_raise, lift_kcomap, left_inf, ← scalarComap_kroneckerOneRight, ← raise_top, left_raise, left_raise, lift_top])
theorem lax_scalarMap {X : L.Sub ι} (h : X ≤ S.top.pow ι) : S.lax (X.scalarMap₂ f) = (S.lax X).scalarMap₂ f := by
  rw [lax_apply, lax_apply, ← scalarMap_left_kroneckerOneRight, induce_scalarMap]; rw [← lift_top, ← left_raise, raise_top]; gcongr
theorem lax_kcomap {X : L.Sub κ} (h : S.bot.pow κ ≤ X) : S.lax (X.scalarComap f) = (S.lax X).scalarComap f := by
  rw [lax_apply, lax_apply, ← scalarComap_kroneckerOneRight, induce_kcomap]; rw [← lift_bot, ← left_raise, raise_bot]; gcongr

end Subquot
end GaussianFoundations
