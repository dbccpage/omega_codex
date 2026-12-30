import Gln.GaussianModel.Varieties.BlockProducts
import Gln.GaussianModel.Varieties.Jets.FreeComplex
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.DirectImage
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.ExternalProduct
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.GoodDegrees

set_option backward.isDefEq.respectTransparency false
noncomputable section
open RamanujanBound RamanujanBound.Variety TensorProduct

@[simps axis] def RamanujanBound.Variety.System.scale {k σ : Type} [CommRing k] {X : Variety k} (x : X.System σ) : GaussianVarieties.Jets.Scale X.A σ where
  deg a := (X.deg (a • x.deg)).toAddSubgroup
  one_mem := by simpa using X.one_mem
  mul_mem a b := X.mul_mem a b (add_smul ..).symm
  axis := x.val
  axis_mem j := by simpa using x.mem j
  central _ _ := .all _ _

namespace GaussianVarieties
variable {k σ I : Type} [CommRing k] {X Y : Variety k} {S : Blocks}

def Embedded.GoodFrom (e : Embedded X S) (E : X.Mod) (g : X.G) : Prop := ∀ v, E.Good (g + e.unit v)

namespace Embedded
variable (e : Embedded X S)

def minor (i : S.ι) (p q : (S.factor i).Var) : (X.prod X).A :=
  (X.fst X).ring ((e.system i).val p) * (X.snd X).ring ((e.system i).val q) - (X.fst X).ring ((e.system i).val q) * (X.snd X).ring ((e.system i).val p)

theorem minor_mem (i p q) : e.minor i p q ∈ (X.prod X).deg ((e.system i).deg, (e.system i).deg) :=
  have h (p q) := (X.prod X).mul_mem ((X.fst X).map_mem ((e.system i).mem p)) ((X.snd X).map_mem ((e.system i).mem q))
    (Prod.fst_add_snd ((e.system i).deg, (e.system i).deg))
  sub_mem (h p q) (h q p)

def diag (i : S.ι) : Ideal (X.prod X).A := .span (.range fun p : _ × _ => e.minor i p.1 p.2)

instance (i) : (X.prod X).Homog (e.diag i) := homog_span _ (Set.forall_mem_range.2 fun p => ⟨_, e.minor_mem i p.1 p.2⟩)

def thick (t : S.ι → ℕ) : Ideal (X.prod X).A := ⨆ i, e.diag i ^ t i

instance (t) : (X.prod X).Homog (e.thick t) := by unfold thick; infer_instance

def power (s : S.ι → ℕ) : Ideal (X.prod X).A := ∏ i, e.diag i ^ s i

instance (s) : (X.prod X).Homog (e.power s) :=
  Finset.prod_induction _ (X.prod X).Homog (fun _ _ _ _ => inferInstance) (by rw [Ideal.one_eq_top]; infer_instance) fun _ _ => inferInstance

abbrev layer (s : S.ι → ℕ) : X.Mod := ((Map.id X).pair (.id X)).pull ((X.prod X).O.sub (e.power s))

end Embedded

namespace Jets

def Jacobian (F : Factor) (k : Type) [CommRing k] : Prop :=
  ∀ (K : Type) [Field K] [Algebra k K] (x : F.Var → K), x ≠ 0 → (∀ f ∈ F.eqs, f.aeval x = 0) →
    ∃ f : Fin F.c → MvPolynomial F.Var ℤ, (∀ i, f i ∈ F.eqs) ∧ LinearIndependent K (fun i j => ((f i).pderiv j).aeval x) ∧
      ∀ g ∈ F.eqs, ∃ u : MvPolynomial F.Var ℤ, u.aeval x ≠ 0 ∧ u * g ∈ Ideal.span (.range f)

class Base (X : Variety k) [Embedded X S] : Prop where
  principal : IsPrincipalIdealRing k
  domain : IsDomain k
  charZero : CharZero k
  flat : Module.Flat k X.A
  jacobian (i) : Jacobian (S.factor i) k

def IsBundle (x : X.System σ) (c : ℕ) (N : ℝ) (B : X.Mod) : Prop :=
  ∀ j, ∃ (ι : Idx) (v : ι → B) (φ : ι → B →ₗ[X.A] X.A), Fintype.card ι ≤ N ∧ (∀ i, v i ∈ B.deg (c • x.deg)) ∧
    (∀ i, φ i ∈ B.homDeg X.O (c • x.deg)) ∧ ∀ b, ∑ i, φ i b • v i = x.val j ^ (2 * c) • b

def Bundles (x : I → X.System σ) (N : I → ℝ) (B : I → X.Mod) : Prop := ∃ c C, ∀ i, IsBundle (x i) c (C * N i) (B i)

theorem Bundles.comp {x : I → X.System σ} {N B} (h : Bundles x N B) {J : Type} (f : J → I) :
    Bundles (fun i => x (f i)) (fun i => N (f i)) fun i => B (f i) := h.imp fun _ h => h.imp fun _ h _ => h _

namespace Cx
variable {x : X.System σ} {tw : ℕ → ℤ} (L : Cx x.scale tw)

def Exact (n : ℕ) : Prop := ∀ p < n, X.ExactOn .univ (L.d (p + 1)).vecMulLinear (L.d p).vecMulLinear

structure Presents (E : X.Mod) (v : L.V 0 → E) : Prop where
  mem (i) : v i ∈ E.deg (-tw 0 • x.deg)
  zero (r) : ∑ i, L.d 0 r i • v i = 0
  onto : X.SurjOn .univ (Fintype.linearCombination X.A v)
  exact : X.ExactOn .univ (L.d 0).vecMulLinear (Fintype.linearCombination X.A v)

def Resolves (E : X.Mod) : Prop := (∃ v, L.Presents E v) ∧ ∀ n, L.Exact n

def Frames (B : X.Mod) : Prop := (∃ v, L.tail.Presents B v) ∧ ∀ n, L.Exact n

end Cx

theorem maps_iff {x : X.System σ} {ι κ : Type} {a b : ℤ} {f : Matrix ι κ X.A} : x.scale.Maps a b f ↔ ∀ i j, f i j ∈ X.deg ((b - a) • x.deg) := .rfl

abbrev col (K : (X.prod Y).Mod) (b : Y.G) : X.Mod := (X.fst Y).push (K.twist (0, b))

abbrev row (K : (X.prod Y).Mod) (g : X.G) : Y.Mod := (X.snd Y).push (K.twist (g, 0))

def evalSnd (φ : Y.A →ₗ[k] k) : (X.prod Y).A →ₗ[k] X.A := (TensorProduct.rid k X.A).toLinearMap ∘ₗ φ.lTensor X.A

def evalFst (φ : X.A →ₗ[k] k) : (X.prod Y).A →ₗ[k] Y.A := (TensorProduct.lid k Y.A).toLinearMap ∘ₗ φ.rTensor Y.A

section
variable (J : Ideal (X.prod X).A) [(X.prod X).Homog J] (a : X.G)

abbrev jets (E : X.Mod) : X.Mod := (X.fst X).push ((((X.snd X).pull E).modIdeal J).twist (a, a))

variable (X Y) in
abbrev outer : Map (X.prod (X.prod Y)) (X.prod Y) := (X.fst _).pair ((X.snd Y).comp (X.snd _))

variable (X Y) in
abbrev inner : Map (X.prod (X.prod Y)) (X.prod X) := (X.fst _).pair ((X.fst Y).comp (X.snd _))

abbrev jetsFst (K : (X.prod Y).Mod) : (X.prod Y).Mod :=
  (outer X Y).push ((((X.snd (X.prod Y)).pull K).modIdeal (J.map (inner X Y).ring)).twist (a, a, 0))

variable (J : ℕ → Ideal (X.prod X).A) [∀ l, (X.prod X).Homog (J l)]

def smoothing : ℕ → (X.prod X).Mod
  | 0 => ((X.prod X).O.quot (J 0)).twist (a, a)
  | l + 1 => jetsFst (J (l + 1)) a (smoothing l)

variable {β : Type} [Fintype β] {a} (b : β → X.deg (a + a))

def IsChain : ∀ l : ℕ, ((Fin l → β) → (X.prod X).A) → Prop
  | 0, f => ∀ w, f w ∈ J 0
  | l + 1, f => ∀ φ : X.A →ₗ[k] k, (∀ w, ∑ p, (X.fst X).ring (evalSnd φ (f (Fin.cons p w))) * (X.snd X).ring (b p) ∈ J (l + 1)) ∧
      IsChain l fun w => ∑ p, (X.fst X).ring (b p) * (X.snd X).ring (evalFst φ (f (Fin.cons p w)))

def chain (l : ℕ) : Submodule (X.prod X).A (Mod.pi fun _ : Fin l → β => (X.prod X).O) :=
  .span _ {f | IsChain J b l f ∧ ∃ g, ∀ w, f w ∈ (X.prod X).deg g}

instance (l) : (Mod.pi fun _ : Fin l → β => (X.prod X).O).Homog (chain J b l) :=
  Mod.homog_span _ fun _ h => h.2.imp fun _ h => Mod.mem_pi.2 h

abbrev syzygy (l : ℕ) : (X.prod X).Mod := ((Mod.pi fun _ : Fin l → β => (X.prod X).O).sub (chain J b l)).twist (a, a)

end

structure Size (S : Blocks) where
  (u t : S.ι → ℕ)
  t_pos (i) : 0 < t i
  le : t ≤ u

namespace Size
variable (z : Size S)

theorem pos (i) : 0 < z.u i := (z.t_pos i).trans_le (z.le i)

def vol : ℝ := S.vol fun i => z.u i

def rank : ℕ := ∏ i, (z.t i - 1 + (S.factor i).d).choose (S.factor i).d

variable (X) [e : Embedded X S]

abbrev axes := e.axes z.u

abbrev axes₂ := (Embedded.prod (e := e) (e' := e)).axes (Sum.elim z.u z.u)

abbrev J (a : ℕ) : X.Mod → X.Mod := jets (e.thick z.t) (a • e.unit z.u)

structure Middle (a : ℕ) where
  β : Idx
  basis : Module.Basis β k (X.deg (a • e.unit z.u + a • e.unit z.u))

end Size

structure Sizes (S : Blocks) where
  u : S.ι → ℕ
  t : ℕ → S.ι → ℕ
  t_pos (l i) : 0 < t l i
  le (l) : t l ≤ u

abbrev Size.const (z : Size S) : Sizes S := ⟨z.u, fun _ => z.t, fun _ => z.t_pos, fun _ => z.le⟩

namespace Sizes
variable (z : Sizes S)

abbrev nth (l : ℕ) : Size S := ⟨z.u, z.t l, z.t_pos l, z.le l⟩

variable (X) [e : Embedded X S]

abbrev SmoothingModule (a l : ℕ) : (X.prod X).Mod := smoothing (a • e.unit z.u) (fun i => e.thick (z.t i)) l

variable {X} in
abbrev Ω {a : ℕ} (m : (z.nth 0).Middle X a) (l : ℕ) : (X.prod X).Mod := syzygy (fun i => e.thick (z.t i)) m.basis l

end Sizes
end Jets
end GaussianVarieties
