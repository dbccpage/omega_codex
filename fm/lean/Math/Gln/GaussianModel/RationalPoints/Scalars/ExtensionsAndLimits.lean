import Gln.GaussianModel.RationalPoints.Scalars.InheritedScalars
import Gln.GaussianModel.Foundations.Limit.Main
import Gln.GaussianModel.Foundations.LargeExtensions.Defs

noncomputable section
namespace GaussianFoundations
open Lin.Sub Lin.Map Points Filter Topology
variable {k : Type} [Field k] {I ι κ : Type} [Finite ι] [Finite κ] {𝒰 : Ultrafilter I} {c : I → ℝ}

theorem Points.Scalars.of {L : Lin} [World L] [Module k L.M] [Linear k L] (n : ∀ a : k, Neutral (scalar L a)) (o : ∀ a : k, On ∅ (scalar L a)) :
    Scalars k L := ⟨fun a => ⟨_, isGraph_scalar a, n a, o a⟩⟩

section
variable {L L' L'' : Lin} [Module k L.M]

variable (k) in
theorem WeakExt.exists_scalars [World L] [World L'] [Scalars k L] (φ : WeakExt L L') : ∃ (_ : Module k L'.M) (_ : Scalars k L'), φ.KeepsScalars k := by
  let _ := φ.module k
  have : Scalars k L' := ⟨fun a => ⟨_, φ.isGraph_module a, neutral_iff_le.2 ((Neutral.scalar (L := L) a).2 ▸ φ.ht_le (Bdl.scalar a)),
    ∅, le_rfl, by simp, fun g _ => by rw [← φ.map_perm]; simp⟩⟩
  exact ⟨_, this, φ.keepsScalars_module k⟩

variable (k) in
theorem Ext.exists_scalars [World L] [World L'] [Scalars k L] (φ : Ext L L') : ∃ (_ : Module k L'.M) (_ : Scalars k L'), φ.KeepsScalars k :=
  φ.weak.exists_scalars k

variable [Linear k L] [Module k L'.M] [Linear k L'] [Module k L''.M] [Linear k L'']

instance [World L] [World L'] (φ : Ext L L') [h : φ.KeepsScalars k] : φ.weak.KeepsScalars k := h

variable [Sited L] [Degrees L] [Sited L'] [Degrees L'] [Sited L''] [Degrees L'']

instance : (Ext.id L).KeepsScalars k := ⟨id⟩
instance (ψ : Ext L' L'') (φ : Ext L L') [ψ.KeepsScalars k] [φ.KeepsScalars k] : (ψ.comp φ).KeepsScalars k := ⟨fun h => ψ.le_scalarComap (φ.le_scalarComap h)⟩

instance [Siteless k L] {S : Set Site} {E' E : L.Sub Unit} (F : Factor S E' E) : F.down.KeepsScalars k := by
  refine F.down.keepsScalars_of_scalarMap_le fun {ι κ} _ _ f X => ?_
  have e {ι : Type} [Finite ι] (X : L.Sub ι) : F.down (X ⊓ E.pow ι ⊔ E'.pow ι) = F.down X := F.down_induced X
  have l : (X ⊓ E.pow ι ⊔ E'.pow ι).scalarMap₂ f ≤ X.scalarMap₂ f ⊓ E.pow κ ⊔ E'.pow κ := (scalarMap_sup ..).trans_le
    (sup_le_sup (le_inf (scalarMap₂_mono f inf_le_left) (scalarMap_le_iff_le_scalarComap.2 (inf_le_right.trans (pow_le_scalarComap ..)))) (scalarMap_le_iff_le_scalarComap.2 (pow_le_scalarComap ..)))
  rw [← e X, ← e (X.scalarMap₂ f)]
  refine le_trans ?_ (F.down.mono l)
  rw [scalarMap_eq_map_entries, scalarMap_eq_map_entries]
  refine le_trans (le_of_eq ?_) (F.down.map_le ..)
  rw [inf_comm, inf_comm (entries L f), F.down_inf, F.down_comap _ le_sup_right, F.down_off (Class.entries _ fun _ _ => Class.scalar ..)]
  exact le_trans (fun x m => by simp_all) (comap_mono _ le_sup_right)

end

variable {L : I → Lin} [∀ n, Module k (L n).M] [∀ n, Linear k (L n)] {L' : Lin}

instance instModuleMProduct : Module k (Lin.product L).M := inferInstanceAs (Module k (∀ n, (L n).M))

private theorem isGraph_family (a : k) : IsGraph (family fun n => scalar (L n) a) (a • ·) := fun _ =>
  (forall_congr' fun _ => mem_scalar).trans funext_iff.symm

instance : Linear k (.product L) where
  graph a := ⟨_, isGraph_family a⟩
  smul_mem a X := by obtain ⟨X, rfl⟩ := family_surjective X; exact fun h n => (X n).smul_mem a (h n)

@[simp] theorem family_scalar (a : k) : (family fun n => scalar (L n) a) = scalar _ a := isGraph_smul_iff.1 (isGraph_family a)
instance (n : I) : (term (L := L) n).KeepsScalars k := Hom.keepsScalars _ fun a => by rw [← family_scalar, term_family]

theorem Lin.Sub.scalarMap_family (f : Matrix κ ι k) (X : ∀ n, (L n).Sub ι) : (family X).scalarMap₂ f = family fun n => (X n).scalarMap₂ f := by
  rw [← family_term (scalarMap₂ ..)]; simp only [Hom.map_scalarMap, term_family]
theorem Lin.Sub.scalarComap_family (f : Matrix κ ι k) (X : ∀ n, (L n).Sub κ) : (family X).scalarComap f = family fun n => (X n).scalarComap f := by
  rw [← family_term (scalarComap ..)]; simp only [Hom.map_kcomap, term_family]

namespace Families
variable (P : Families L)

theorem hasScalars (h : ∀ a : k, P fun n => scalar (L n) a) : P.toClass.HasScalars k := ⟨by simpa⟩
instance : (⊤ : Families L).toClass.HasScalars k := ⟨fun _ => trivial⟩

variable [P.toClass.HasScalars k] {f : Matrix κ ι k}

protected theorem scalar (a : k) : P fun n => scalar (L n) a := by simpa using P.toClass.scalar a
protected theorem sequence_closed_scalarMap {X : ∀ n, (L n).Sub ι} (h : P X) : P fun n => (X n).scalarMap₂ f := by simpa using P.toClass.kmap (f := f) (X := family X) (by simpa)
protected theorem sequence_closed_scalarComap {X : ∀ n, (L n).Sub κ} (h : P X) : P fun n => (X n).scalarComap f := by
  simpa using P.toClass.kcomap (f := f) (Y := family X) (by simpa)

end Families

variable [∀ n, Ranked (L n)] [Ranked L']

namespace UltraOn
variable {P : Families L} (Λ : UltraOn 𝒰 P L')

def partialLim : PHom P.toClass L' := ⟨fun X => Λ.lim fun n => term n X, by simp +contextual, by simp +contextual, by simp +contextual⟩

@[simp] theorem partialLim_apply (X : (Lin.product L).Sub ι) : Λ.partialLim X = Λ.lim fun n => term n X := rfl

variable (k) in
theorem exists_linear [P.toClass.HasScalars k] : ∃ (_ : Module k L'.M) (_ : Linear k L'), Λ.partialLim.KeepsScalars k := by
  let φ := (Λ.partialLim.comp (P.toClass.incl.toPHom ⊤) fun _ _ X _ => P.toClass.incl_mem X).toHom
  have p {ι : Type} [Finite ι] (X : P.toClass.lin.Sub ι) : φ X = Λ.partialLim (P.toClass.incl X) := rfl
  obtain ⟨_, _, _⟩ := φ.exists_linear k fun Y => let ⟨X, h, e⟩ := Λ.surjective Y; ⟨P.toClass.toLin (family X) (by simpa), by simpa [p]⟩
  exact ⟨_, _, ⟨fun a => ⟨Class.scalar _ a, by rw [← φ.map_scalar a, p, Lax.map_scalar]⟩⟩⟩

variable [Module k L'.M] [Linear k L'] [Λ.partialLim.KeepsScalars k] (f : Matrix κ ι k)

@[simp] theorem lim_scalar (a : k) : Λ.lim (fun n => scalar (L n) a) = scalar L' a := by
  simpa only [partialLim_apply, Lax.map_scalar] using Λ.partialLim.map_scalar a
@[simp] theorem lim_scalarMap {X : ∀ n, (L n).Sub ι} (h : P X) : Λ.lim (fun n => (X n).scalarMap₂ f) = (Λ.lim X).scalarMap₂ f := by
  simpa only [partialLim_apply, Hom.map_scalarMap, term_family] using Λ.partialLim.map_scalarMap_of_class f (X := family X) (by simpa)
@[simp] theorem lim_scalarComap {X : ∀ n, (L n).Sub κ} (h : P X) : Λ.lim (fun n => (X n).scalarComap f) = (Λ.lim X).scalarComap f := by
  simpa only [partialLim_apply, Hom.map_kcomap, term_family] using Λ.partialLim.map_kcomap f (Y := family X) (by simpa)

instance {J : Lin} [Ranked J] [Module k J.M] [Linear k J] (Λ : Ultra 𝒰 (fun _ => J) L') [Λ.partialLim.KeepsScalars k] : Λ.diag.KeepsScalars k :=
  Hom.keepsScalars _ Λ.lim_scalar

end UltraOn

namespace Limit
variable [∀ n, Degrees (L n)] [Degrees L'] (Λ : Limit 𝒰 L c L')

variable (k) in
class KeepsScalars [Module k L'.M] [Linear k L'] : Prop where
  out (a : k) : Λ.To (fun n => scalar (L n) a) (scalar L' a)

def converging : Families L :=
  ⟨fun X => ∃ Y, Λ.To X Y, ⟨_, Λ.to_top⟩, fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.inf h'⟩, fun ⟨_, h⟩ => ⟨_, h.map _⟩, fun ⟨_, h⟩ => ⟨_, h.comap _⟩⟩

def toUltraOn : UltraOn 𝒰 Λ.converging L' := ⟨Λ.lim, fun Y => (Λ.exists_to Y).imp fun _ h => ⟨⟨_, h⟩, h.lim_eq⟩,
  fun ⟨_, h⟩ ⟨_, h'⟩ => by rw [h.lim_eq, h'.lim_eq, (h.inf h').lim_eq], fun f _ ⟨_, h⟩ => by rw [h.lim_eq, (h.map f).lim_eq],
  fun f _ ⟨_, h⟩ => by rw [h.lim_eq, (h.comap f).lim_eq], fun ⟨_, h⟩ => h.lim_eq ▸ h.tendsto_rk⟩

variable (k) in
theorem exists_linear (h : ∀ a : k, ∃ G, Λ.To (fun n => scalar (L n) a) G) : ∃ (_ : Module k L'.M) (_ : Linear k L'), Λ.KeepsScalars k := by
  have := Λ.converging.hasScalars h
  obtain ⟨_, _, _⟩ := Λ.toUltraOn.exists_linear k
  exact ⟨_, _, ⟨fun a => let ⟨_, t⟩ := h a; t.lim_eq.symm.trans (Λ.toUltraOn.lim_scalar a) ▸ t⟩⟩

variable [Module k L'.M] [Linear k L'] [Λ.KeepsScalars k]

theorem to_scalar (a : k) : Λ.To (fun n => scalar (L n) a) (scalar L' a) := KeepsScalars.out a
theorem to_entries (f : Matrix κ ι k) : Λ.To (fun n => entries (L n) f) (entries L' f) := .inter fun _ => (Λ.to_scalar _).comap _

instance (P : ∀ n, Class (L n)) [∀ n, (P n).HasScalars k] : (Λ.cls P).HasScalars k := ⟨fun a => ⟨_, Λ.to_scalar a, fun n => (P n).scalar a⟩⟩

variable {Λ} {X : ∀ n, (L n).Sub ι} {Y : L'.Sub ι}

protected theorem To.limit_scalarMap (h : Λ.To X Y) (f : Matrix κ ι k) : Λ.To (fun n => (X n).scalarMap₂ f) (Y.scalarMap₂ f) := by
  simpa only [scalarMap_eq_map_entries] using ((Λ.to_entries f).inf (h.comap _)).map _
protected theorem To.limit_scalarComap (h : Λ.To X Y) (f : Matrix ι κ k) : Λ.To (fun n => (X n).scalarComap f) (Y.scalarComap f) := by
  simpa only [scalarComap_eq_entries] using ((Λ.to_entries f).inf (h.comap _)).map _

end Limit
end GaussianFoundations

namespace GaussianFoundations
open Points Filter
variable (k : Type) [Field k] {I : Type} {𝒰 : Ultrafilter I} {c : I → ℝ} {L' : Lin} [World L']

theorem EquivariantLimit.exists_scalars {L : I → Lin} [∀ n, World (L n)] [∀ n, Module k (L n).M] [∀ n, Scalars k (L n)] (Λ : EquivariantLimit 𝒰 L c L') :
    ∃ (_ : Module k L'.M) (_ : Scalars k L'), Λ.KeepsScalars k := by
  have b (a : k) : ∀ᶠ n in 𝒰, Bdl (scalar (L n) a) ∧ ht (scalar (L n) a) / c n ≤ 0 :=
    .of_forall fun n => ⟨Bdl.scalar a, by simp [(Neutral.scalar (L := L n) a).2]⟩
  obtain ⟨_, _, h⟩ := Λ.exists_linear k fun a => Λ.exists_lim_of_on Set.countable_empty (fun _ => Class.scalar ..) (.of_ht_le (b a))
  exact ⟨_, .of (fun a => neutral_iff_le.2 ((Λ.to_scalar a).ht_le (b a))) fun a =>
    ⟨∅, le_rfl, by simp, fun g _ => (Λ.to_perm g (Λ.to_scalar a)).unique (by simpa using Λ.to_scalar a)⟩, h⟩

instance {L : Lin} [Tensor L] [Degrees L] [Module k L.M] [Linear k L] [Module k L'.M] [Linear k L'] (Λ : Limit.Power L L') [Λ.KeepsScalars k] :
    Λ.emb.KeepsScalars k := Hom.keepsScalars _ fun a => (Λ.to_emb _).unique (Λ.to_scalar a)

theorem Limit.Power.keepsScalars {L : Lin} [Tensor L] [Degrees L] [Module k L.M] [Linear k L] [Module k L'.M] [Linear k L'] (Λ : Limit.Power L L')
    [Λ.emb.KeepsScalars k] : Λ.KeepsScalars k := ⟨fun a => by simpa using Λ.to_emb (scalar L a)⟩

end GaussianFoundations
