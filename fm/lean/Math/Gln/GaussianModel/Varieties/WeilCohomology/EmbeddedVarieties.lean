import Gln.GaussianModel.Varieties.WeilCohomology.Quaternion
import Gln.GaussianModel.Varieties.CycleClasses.Ring

noncomputable section
namespace GaussianVarieties.Weil
open CategoryTheory Limits MonoidalCategory RamanujanBound Variety GaussianFoundations.Laurent GaussianCohomology Filter

structure Obj where
  var : Variety Qbar
  {S : Blocks}
  [e : Embedded var S]

attribute [instance] Obj.e

@[ext] structure Hom (X Y : Obj) where
  map : Map X.var Y.var
  [linear : map.Linear]
  [moderate : map.Moderate]

attribute [instance] Hom.linear Hom.moderate

instance : Category Obj where
  Hom := Hom
  id _ := ⟨.id _⟩
  comp f g := ⟨g.map.comp f.map⟩

instance : Embedded (point Qbar) ⟨Empty.elim, Empty.elim⟩ where
  degree := .ofUnique
  reduce := (MvPolynomial.isEmptyAlgEquiv Qbar _).toAlgHom
  reduce_eq_zero := (map_eq_zero_iff _ (MvPolynomial.isEmptyAlgEquiv Qbar _).injective).trans (by simp [Blocks.ideal])
  deg_eq _ := (top_unique fun x _ => ⟨.C x, fun _ _ => Subsingleton.elim .., (MvPolynomial.isEmptyAlgEquiv Qbar _).commutes x⟩).symm
  irr_eq := by simp; rfl

instance : CartesianMonoidalCategory Obj := .ofChosenFiniteProducts
  ⟨asEmptyCone ⟨point Qbar⟩, IsTerminal.ofUniqueHom (fun X => { map := X.var.toPoint, moderate := Map.moderate_of_fixed _ nofun }) fun _ f => Hom.ext (Map.eq_toPoint (h := f.linear))⟩
  fun X Y => ⟨BinaryFan.mk (P := ⟨X.var.prod Y.var⟩) ⟨X.var.fst Y.var⟩ ⟨X.var.snd Y.var⟩, BinaryFan.IsLimit.mk _ (fun f g => (⟨f.map.pair g.map⟩ : Hom _ ⟨X.var.prod Y.var⟩))
    (fun _ _ => Hom.ext (Map.fst_pair ..)) (fun _ _ => Hom.ext (Map.snd_pair ..)) fun _ _ (m : Hom _ ⟨X.var.prod Y.var⟩) a b => by
      subst a b; exact Hom.ext (@Maps.pair_eta _ _ _ _ _ m.map m.linear).symm⟩

def Obj.dim (X : Obj) : ℕ := ∑ i, if X.S.moving i then (X.S.factor i).d else 0

theorem Obj.dim_tensor (X Y : Obj) : (X ⊗ Y).dim = X.dim + Y.dim := Fintype.sum_sum_type _

theorem Obj.vol (X : Obj) (t : ℝ) : X.S.vol (X.S.units t) = t ^ X.dim := by simp [dim, Blocks.vol, Blocks.units, ← Finset.prod_pow_eq_pow_sum]

variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R]

section
open ClassSpace CorrespondenceSpace
variable {X Y : Variety Qbar} [X.Projective] [X.IsSmooth] [Y.Projective] [Y.IsSmooth]

theorem int_Δ (f : Map X Y) [f.Linear] (φ : CorrespondenceSpace X Y R) :
    push (X.fst Y) (pull ((f.comp (X.fst Y)).pair (X.snd Y)) (Δ Y) * φ) = pull ((Map.id X).pair f) φ := by
  have : graph f = pull ((f.comp (X.fst Y)).pair (X.snd Y)) (Δ Y : CorrespondenceSpace Y Y R) := by simpa [Map.prodMap] using comp_graph (Δ Y : CorrespondenceSpace Y Y R) f
  simp [← this, graph, push_mul]

variable (R) in
def ordinary : Theory ℝ Obj where
  A X := ClassSpace X.var R
  pull f := .ofLinearMap (pull f.map).toLinearMap (pull_one _) (pull_mul _)
  int {X Y} := (push (X.var.fst Y.var)).toLinearMap
  chi := chi.toLinearMap
  Δ X := Δ X.var
  pull_id := pull_id
  pull_pull f g := pull_pull g.map f.map
  int_mul {X Y} x φ := (mul_push φ x (X.var.fst Y.var)).symm
  pull_int f := pull_push_fst f.map
  int_snd := push_fst_pull_snd
  chi_int {X Y} := chi_push (X.var.fst Y.var)
  int_Δ f := int_Δ f.map
  Δ_tensor X Y := (Δ_tensor_Δ (X := X.var) (Y := Y.var)).symm.trans (tensor_def ..)

theorem chi_iso {X Y : Obj} (e : X ≅ Y) (y : ClassSpace Y.var R) : chi (pull e.hom.map y) = chi y := by
  rw [← push_eq_pull (f := e.inv.map) congr(Hom.map $e.hom_inv_id) congr(Hom.map $e.inv_hom_id), chi_push]

variable (R) in
theorem normal_ordinary : (ordinary R).Normal Obj.dim := ⟨rfl, Obj.dim_tensor, chi_one_point, fun e y _ => chi_iso e y⟩

end

variable [IsHard (lin R)] [AlgClosed R] (γ : Germs F R)

variable {γ} in
theorem lim_int {X Y : Variety Qbar} {S T : Blocks} [Embedded X S] [Embedded Y T] {s} {x : Λ (X.prod Y) γ} (h : γ.LimCl s x) :
    γ.LimCl (fun i => (T.volAt (γ.n i))⁻¹ • ClassSpace.push (X.fst Y) (s i)) (Λ.push (X.fst Y) x) := (h.push _).congr (by simp [div_mul_cancel_left₀])

def scaled : Theory ℝ Obj where
  A X := Λ X.var γ
  pull f := Λ.pull f.map
  int {X Y} := (Λ.push (X.var.fst Y.var)).toLinearMap
  chi := Λ.chi.toLinearMap
  Δ X := Λ.Δ X.var γ
  pull_id x := (x.lim.pull _).unique x.lim fun _ => ClassSpace.pull_id _
  pull_pull f g x := ((x.lim.pull _).pull _).unique (x.lim.pull _) fun _ => (ordinary R).pull_pull f g _
  int_mul {X Y} x (φ : Λ (X.var.prod Y.var) γ) := (lim_int ((x.lim.pull (X.var.fst Y.var)).mul φ.lim)).unique (x.lim.mul (lim_int φ.lim)) (by simp [ClassSpace.mul_push])
  pull_int {X Y Z} f (φ : Λ (Y.var.prod Z.var) γ) := ((lim_int φ.lim).pull _).unique (lim_int (φ.lim.pull (f.map.prodMap (.id Z.var)))) (by simp [ClassSpace.pull_push_fst])
  int_snd {X Y} y := (lim_int (y.lim.pull (X.var.snd Y.var))).unique (.smul .one y.lim.chi) (by simp [ClassSpace.push_fst_pull_snd, div_eq_inv_mul, mul_smul])
  chi_int {X Y} (φ : Λ (X.var.prod Y.var) γ) := tendsto_nhds_unique (lim_int φ.lim).chi (φ.lim.chi.congr fun _ => by simp; ring)
  int_Δ {X Y} f (φ : Λ (X.var.prod Y.var) γ) := (lim_int (.mul (.pull ((f.map.comp (X.var.fst Y.var)).pair (X.var.snd Y.var)) .Δ) φ.lim)).unique
    (φ.lim.pull ((Map.id _).pair f.map)) (by simp [int_Δ])
  Δ_tensor X Y := (Germs.LimCl.Δ (X := X.var.prod Y.var)).unique
    (.mul (.pull ((X.var.fst Y.var).prodMap (X.var.fst Y.var)) .Δ) (.pull ((X.var.snd Y.var).prodMap (X.var.snd Y.var)) .Δ))
    fun _ => by rw [map_smul, map_smul, smul_mul_smul_comm, ← CorrespondenceSpace.tensor_def, CorrespondenceSpace.Δ_tensor_Δ, Blocks.volAt_prod]

def toScaled : (ordinary R).Limit (scaled γ) where
  filter := γ.filter
  scale X i := (X.S.volAt (γ.n i))⁻¹
  scale_pos _ _ := inv_pos.2 (γ.volAt_pos ..)
  To := γ.LimCl
  tends := ⟨fun h => h.unique .zero fun _ => rfl, fun x => ⟨_, Λ.lim x⟩, .add, fun c h => h.smul c⟩
  one {X} := by exact Germs.LimCl.one (X := X.var) (γ := γ)
  mul := .mul
  pull f := .pull f.map
  int := lim_int
  chi h := h.chi.congr fun _ => div_eq_inv_mul ..

theorem normal_scaled : (scaled γ).Normal Obj.dim :=
  ⟨rfl, Obj.dim_tensor, tendsto_nhds_unique Germs.LimCl.one.chi (tendsto_const_nhds.congr fun _ => ((div_one _).trans (normal_ordinary R).chi_unit).symm),
    fun e y d => tendsto_nhds_unique ((Λ.lim y).pull _).chi ((Λ.lim y).chi.congr (by simp [chi_iso, Blocks.volAt, Obj.vol, d]))⟩

end GaussianVarieties.Weil
