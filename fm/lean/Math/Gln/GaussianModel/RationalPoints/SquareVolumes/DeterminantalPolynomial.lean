import Gln.GaussianModel.RationalPoints.SquareVolumes.Germs
import Gln.GaussianModel.RationalPoints.Elliptic.Sites.Product
import Gln.GaussianModel.RationalPoints.Elliptic.LineBundles.Defs
import Gln.GaussianModel.RationalPoints.Scalars.Tensor

noncomputable section
namespace GaussianFoundations.Points.Square
open Lin.Sub Filter Herm
variable {k : Type} [Field k] {I ι κ σ τ ρ : Type} [Finite ι] [Finite κ] {l : Filter I} {L L' : Lin} [World L] [Module k L.M] [Scalars k L]
  [World L'] [Module k L'.M] [Scalars k L']

theorem eventually_eval {J : Type*} {l : Filter J} {D : J → Class L} {φ : ∀ i, PHom (D i) L'} {A : σ → J → L.Sub (Fin 4)}
    (s : ∀ a : k, ∀ᶠ i in l, (φ i).Keeps a) (d : ∀ᶠ i in l, ∀ j, D i (A j i)) (Φ : Formula k ι σ) :
    ∀ᶠ i in l, D i (Φ.eval ⊤ (A · i)) ∧ φ i (Φ.eval ⊤ (A · i)) = Φ.eval ⊤ fun j => φ i (A j i) := by
  have := Φ.finite₁
  have := Φ.finite₂
  filter_upwards [d, eventually_all.2 fun a => eventually_all.2 fun b => s (Φ.f a b),
    eventually_all.2 fun a => eventually_all.2 fun b => s (Φ.g a b)] with i d f g
  have p := (D i).pi fun b => d (Φ.j b)
  have q := Class.kcomap_of_entries _ (fun a b => (g a b).1) p
  have t := (D i).pow (κ := Φ.α) (D i).top
  refine ⟨Class.scalarMap_of_entries _ (fun a b => (f a b).1) ((D i).inf t q), ?_⟩
  rw [Formula.eval, PHom.map_scalarMap_of_entries _ f ((D i).inf t q), PHom.map_inf _ t q, PHom.map_kcomap_of_entries _ g p]
  simp [d, Formula.eval]

def rankGerm (X : (Germs l L).Sub ι) : Germ l ℝ := ↑fun i => rk ((germ_surjective X).choose i)

@[simp] theorem germRank_germ (X : I → L.Sub ι) : rankGerm (germ l X) = ↑fun i => rk (X i) :=
  Germ.coe_eq.2 ((germ_eq.1 (germ_surjective (germ l X)).choose_spec).mono fun _ h => congrArg rk h)

theorem germRank_eq_ker_add_scalarMap (f : Matrix κ ι k) (X : (Germs l L).Sub ι) : rankGerm X = rankGerm (X ⊓ scalarKer f) + rankGerm (X.scalarMap₂ f) := by
  obtain ⟨X, rfl⟩ := germ_surjective X
  rw [scalarKer, ← germ_bot, ← germ_kcomap, ← germ_inf, ← germ_scalarMap]
  simp only [germRank_germ, ← Germ.coe_add, Pi.add_def, rk_kexact]

variable [Ground k] [Fintype σ] [Fintype τ] [Fintype ρ]

def value (A : σ → L.Sub (Fin 4)) (E : (σ → M k) → Submodule k (ι → k)) : L.Sub ι := (formula E).eval ⊤ A

theorem value_mem (K : Class L) [K.HasScalars k] {A : σ → L.Sub (Fin 4)} (h : ∀ j, K (A j)) (E : (σ → M k) → Submodule k (ι → k)) : K (value A E) :=
  (formula E).mem K.top h

theorem indep_value {A : σ → L.Sub (Fin 4)} {B : τ → L.Sub (Fin 4)} (h : ∀ j m, Indep (A j) (B m)) (E : (σ → M k) → Submodule k (ι → k))
    (F : (τ → M k) → Submodule k (κ → k)) : Indep (value A E) (value B F) :=
  value_mem (Apart _) (fun j => Indep.symm (value_mem (Apart _) (fun m => (h j m).symm) F)) E

@[fun_prop] theorem morphism_elim : Morphism fun p : (σ → M k) × (τ → M k) => Sum.elim p.1 p.2 := .pi (by rintro (j | j) <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop)

theorem exists_ranks (R : LPoint (σ → M k) (Germs l L)) : ∃ χ : Herm σ → Germ l ℝ, Determinantal χ ∧
    ∀ {ι : Type} [Finite ι] {E : (σ → M k) → Submodule k (ι → k)} {N}, Subbundle E → Vect.of E = .L k (-N) → χ N = rankGerm (R E) := by
  obtain ⟨χ, a, -, e⟩ := Vect.exists_adds (fun E => rankGerm (R E)) fun f K E F b h h' e q => by rw [R.ker_eq f h b q, R.image f h h' e, ← germRank_eq_ker_add_scalarMap]
  exact ⟨_, a.determinantal.comp_neg, fun b h => h ▸ e b⟩

variable (k l) (A : σ → I → L.Sub (Fin 4)) (B : τ → I → L.Sub (Fin 4))

def point : LPoint (σ → M k) (Germs l L) := .ofLines _ ⊤ fun j => germ l (A j)

instance : (point k l A).Full := by unfold point; infer_instance

def Lined : Prop := ∀ j, point k l A (fun p => line (p j)) = germ l (A j)

def poly : Herm σ → Germ l ℝ := (exists_ranks (point k l A)).choose

theorem determinantal_poly : Determinantal (poly k l A) := (exists_ranks (point k l A)).choose_spec.1

def Far : Prop := ∀ j m i, Indep (A j i) (B m i)

variable {k l A B} {E : (σ → M k) → Submodule k (ι → k)} {N : Herm σ}

omit [Fintype σ] [Fintype τ] in
theorem Far.symm (h : Far A B) : Far B A := fun _ _ _ => (h ..).symm

theorem poly_eq (b : Subbundle E) (e : Vect.of E = .L k (-N)) : poly k l A N = rankGerm (point k l A E) := (exists_ranks (point k l A)).choose_spec.2 b e

theorem lined_of (R : LPoint (σ → M k) (Germs l L)) (b : R.base = ⊤) (e : ∀ j, R (fun p => line (p j)) = germ l (A j)) :
    Lined k l A ∧ point k l A = R :=
  have q : point k l A = R := LPoint.ofLines_eq b e
  ⟨fun j => q ▸ e j, q⟩

theorem of_comp (b : Subbundle E) (h : Vect.of E = .L k (-N)) (e : σ → τ) : Vect.of (fun p : τ → M k => E fun j => p (e j)) = .L k (-push e N) := by
  rw [← map_neg, Vect.L_push, ← h, Vect.pull_of _ b]

namespace Lined
variable (h : Lined k l A)
include h

theorem apply (E : (σ → M k) → Submodule k (ι → k)) : point k l A E = germ l fun i => value (A · i) E := by
  rw [LPoint.eq_eval, show (point k l A).lines = _ from funext h]
  simp only [value, Formula.eval, germ_scalarMap, germ_inf, germ_kcomap, germ_pi, germ_pow, germ_top, LPoint.base_eq_top]

theorem comp' (e : τ → σ) : Lined k l (A ∘ e) ∧ point k l (A ∘ e) = (point k l A).map fun p j => p (e j) :=
  lined_of _ (by simp) fun j => (LPoint.map_apply _ _ (Subbundle.line.comp _)).trans (h (e j))

theorem comp (e : τ → σ) : Lined k l (A ∘ e) := (h.comp' e).1

theorem point_comp (e : τ → σ) {E : (τ → M k) → Submodule k (ι → k)} (b : Subbundle E) :
    point k l A (fun p => E fun j => p (e j)) = point k l (A ∘ e) E := by rw [(h.comp' e).2, LPoint.map_apply _ _ b]

theorem poly_comp (e : τ → σ) : poly k l (A ∘ e) = fun N => poly k l A (push e N) :=
  (determinantal_poly k l _).ext ((determinantal_poly k l _).comp_push e) fun N n => by
    obtain ⟨ι, _, E, b, q⟩ := Vect.exists_sub k n
    rw [poly_eq b q, poly_eq (b.comp _) (of_comp b q e), h.point_comp e b]

theorem sum (h' : Lined k l B) (i : Far A B) : Lined k l (Sum.elim A B) := by
  have key {σ τ ι : Type} [Fintype σ] [Fintype τ] [Finite ι] {A : σ → I → L.Sub (Fin 4)} {B : τ → I → L.Sub (Fin 4)} (h : Lined k l A) (h' : Lined k l B)
      (i : Far A B) (G : (τ → M k) → Submodule k (ι → k)) : (point k l A).Flat (point k l B G) := fun _ _ _ _ f E F b b' e => by
    rw [LPoint.image _ f b b' e, h.apply, h'.apply]
    simp only [← germ_scalarMap, ← germ_tens, scalarMap_tensor (indep_value (i · · _) _ _), le_rfl]
  have c : (point k l A).Commute (point k l B) := ⟨fun _ => key h h' i _, fun _ => key h' h i.symm _⟩
  refine (lined_of (((point k l A).prod (point k l B)).map (fun p => Sum.elim p.1 p.2) morphism_elim)
    (by simp) fun j => (LPoint.map_apply _ _ (Subbundle.line.comp _)).trans ?_).1
  obtain j | j := j
  · simp only [Sum.elim_inl]; rw [c.prod_fst (Subbundle.line.comp fun p : σ → M k => p j)]; simpa using h j
  · simp only [Sum.elim_inr]; rw [c.prod_snd (Subbundle.line.comp fun p : τ → M k => p j)]; simpa using h' j

theorem poly_add {e : τ → σ} {e' : ρ → σ} (i : Far (A ∘ e) (A ∘ e')) (N N') :
    poly k l A (push e N + push e' N') = poly k l (A ∘ e) N * poly k l (A ∘ e') N' := by
  have d := determinantal_poly k l A
  refine congrFun (((d.comp_add _).comp_push e).ext ((determinantal_poly k l _).map (.mulRight _)) fun N n => ?_) N
  rw [add_comm]
  refine congrFun (((d.comp_add _).comp_push e').ext ((determinantal_poly k l _).map (.mulLeft _)) fun N' n' => ?_) N'
  obtain ⟨ι, _, E, b, q⟩ := Vect.exists_sub k n
  obtain ⟨κ, _, F, b', q'⟩ := Vect.exists_sub k n'
  have c := b.comp fun (p : σ → M k) j => p (e j)
  have c' := b'.comp fun (p : σ → M k) j => p (e' j)
  rw [poly_eq (c.tensor c') (by rw [Vect.of_tensor c c', of_comp b q, of_comp b' q', ← Vect.L_add, neg_add_rev]), LPoint.tensor_eq _ c c',
    h.point_comp e b, h.point_comp e' b', poly_eq b q, poly_eq b' q', (h.comp e).apply, (h.comp e').apply]
  simp only [← germ_tens, germRank_germ, rk_tens (indep_value (i · · _) _ _)]; rfl

theorem copy {D : I → Class L} (φ : ∀ i, PartialRankEmbedding (D i) L') (s : ∀ a : k, ∀ᶠ i in l, (φ i).Keeps a) (d : ∀ᶠ i in l, ∀ j, D i (A j i)) :
    Lined k l (fun j i => φ i (A j i)) ∧ poly k l (fun j i => φ i (A j i)) = poly k l A := by
  have v {ι : Type} [Finite ι] (E : (σ → M k) → Submodule k (ι → k)) :
      ∀ᶠ i in l, D i (value (A · i) E) ∧ φ i (value (A · i) E) = value (fun j => φ i (A j i)) E := eventually_eval s d (formula E)
  have t {ι κ : Type} [Finite ι] [Finite κ] (f : Matrix κ ι k) := eventually_all.2 fun a => eventually_all.2 fun b => s (f a b)
  have p : Lined k l fun j i => φ i (A j i) := by
    refine (lined_of (.mk' ⊤ (fun E => germ l fun i => φ i (value (A · i) E)) (fun ι _ => ?_) (fun f E G F a b c e => ?_) fun f E F a b e => ?_)
      rfl fun j => (LPoint.mk'_apply (Subbundle.line.comp _)).trans ?_).1
    · have q := (point k l A).top (ι := ι)
      rw [h.apply, LPoint.base_eq_top, ← germ_top, ← germ_pow, germ_eq] at q
      rw [← germ_top, ← germ_pow]
      exact germ_eq.2 (q.mono fun i q => by rw [q]; simp)
    · have q := (point k l A).inter f a b c e
      simp only [h.apply, ← germ_kcomap, ← germ_inf, germ_eq] at q ⊢
      filter_upwards [q, v E, v F, t f] with i q x y t
      rw [q, PHom.map_inf _ x.1 (Class.kcomap_of_entries _ (fun a b => (t a b).1) y.1), PHom.map_kcomap_of_entries _ t y.1]
    · have q := (point k l A).image f a b e
      simp only [h.apply, ← germ_scalarMap, germ_eq] at q ⊢
      filter_upwards [q, v E, t f] with i q x t
      rw [q, PHom.map_scalarMap_of_entries _ t x.1]
    · exact germ_eq.2 ((germ_eq.1 ((h.apply _).symm.trans (h j))).mono fun i q => congrArg (fun X => φ i X) q)
  refine ⟨p, (determinantal_poly k l _).ext (determinantal_poly k l _) fun N n => ?_⟩
  obtain ⟨ι, _, E, b, q⟩ := Vect.exists_sub k n
  rw [poly_eq b q, poly_eq b q, h.apply, p.apply, germRank_germ, germRank_germ]
  exact Germ.coe_eq.2 ((v E).mono fun i v => (congrArg rk v.2).symm.trans ((φ i).rk_eq v.1))

end Lined
end GaussianFoundations.Points.Square
