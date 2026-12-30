import Gln.GaussianModel.RankTwo.MainComponent.Grid.ExplicitRing
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Length
import Gln.GaussianModel.RankTwo.Points.Grid.LocalRing
import Mathlib.LinearAlgebra.FreeModule.PID

noncomputable section
namespace RankTwoForms.Points.Grid
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Component Filter Topology
open GaussianFoundations.Laurent (Op)
open Module (finrank End)

section
variable {R V T α : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup T] [Module R T]

theorem exists_factor {V' : Type} [AddCommGroup V'] [Module R V'] [Module.Free R V] {a : V →ₗ[R] T} {b : V' →ₗ[R] T} (h : a.range ≤ b.range) :
    ∃ c : V →ₗ[R] V', ∀ v, b (c v) = a v := by
  obtain ⟨c, e⟩ := Module.projective_lifting_property b.rangeRestrict (a.codRestrict _ fun v => h ⟨v, rfl⟩) b.surjective_rangeRestrict
  exact ⟨c, fun v => congrArg Subtype.val (LinearMap.congr_fun e v)⟩

variable (V) in
def onto (U : Submodule R T) : V →ₗ[R] T := Classical.epsilon (·.range = U)

def Dominated (s : Finset α) (c : R) (U : Submodule R V) (Z : α → Submodule R V) (U' : Submodule R V) (Z' : α → Submodule R V) : Prop :=
  ∃ G : α → End R V, (∀ k ∈ s, (Z' k).map (G k) ≤ Z k) ∧ ∀ v ∈ U, ∃ v' ∈ U', ∀ k ∈ s, G k v' - v ∈ (c • 1 : End R V).range ⊔ Z k

variable [Module.Free R V]

theorem Dominated.of_maps {T T' : α → Type} [∀ k, AddCommGroup (T k)] [∀ k, Module R (T k)] [∀ k, AddCommGroup (T' k)] [∀ k, Module R (T' k)]
    {e : ∀ k, V →ₗ[R] T k} {e' : ∀ k, V →ₗ[R] T' k} (o : ∀ k, Function.Surjective (e k)) (g : ∀ k, T' k →ₗ[R] T k) {s c} {U U' : Submodule R V}
    (h : ∀ v ∈ U, ∃ v' ∈ U', ∀ k ∈ s, ∃ w, g k (e' k v') - e k v = c • w) : Dominated s c U (e · |>.ker) U' (e' · |>.ker) := by
  choose G hG using fun k => exists_factor (a := g k ∘ₗ e' k) (b := e k) fun w _ => o k w
  refine ⟨G, fun k _ => by rintro _ ⟨v, m, rfl⟩; simp_all, fun v m => (h v m).imp fun v' => And.imp_right fun h k m => ?_⟩
  obtain ⟨w, h⟩ := h k m; obtain ⟨w, rfl⟩ := o k w
  exact Submodule.mem_sup.2 ⟨_, ⟨w, rfl⟩, _, by simp [hG, h], add_sub_cancel ..⟩

variable [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R V]

theorem range_onto_of_le {U : Submodule R T} (e : V →ₗ[R] T) (h : U ≤ e.range) : (onto V U).range = U := by
  refine Classical.epsilon_spec (p := fun f : V →ₗ[R] T => f.range = U) ?_
  obtain ⟨n, b, c, f, -⟩ := (U.comap e).smithNormalForm (Module.finBasis R V)
  have : (b.constr R (Function.extend f c 0)).range = ⊤ := top_unique <| c.span_eq ▸ Submodule.span_le.2 <|
    Set.range_subset_iff.2 fun k => ⟨b (f k), by rw [b.constr_basis, f.injective.extend_apply]⟩
  exact ⟨(e ∘ₗ (U.comap e).subtype) ∘ₗ _, by
    rw [LinearMap.range_comp_of_range_eq_top _ this, LinearMap.range_comp, Submodule.range_subtype, Submodule.map_comap_eq_self h]⟩

@[simp] theorem range_onto (U : Submodule R V) : (onto V U).range = U := range_onto_of_le .id (by simp)

end

variable {K : Lin} [Tensor K] [ValuedField K] {Y D : K.Mod Unit} {f : Op K} {w Θ : ℝ}

def app : Op K →+* End ℤ (Unit → (Data.lin K).M) where
  toFun f := (AddMonoidHom.compLeft (Op.mapHom sub f) Unit).toIntLinearMap
  map_one' := by rw [_root_.map_one]; rfl
  map_mul' _ _ := by rw [map_mul]; rfl
  map_zero' := by rw [map_zero]; rfl
  map_add' _ _ := by rw [map_add]; rfl

theorem rel_sub_graph {x y} : (sub f.graph).Rel x y ↔ app f x = y := by rw [← Op.graph_map, Op.rel_graph, Laurent.unit_fun_eq]; rfl

theorem mem_opImage {y} : y ∈ opImage f Y ↔ ∃ x ∈ Y, app f x = y := by simp [opImage, rel_sub_graph]

theorem opImage_le_iff : opImage f Y ≤ D ↔ ∀ x ∈ Y, app f x ∈ D :=
  ⟨fun h x m => h (mem_opImage.2 ⟨x, m, rfl⟩), fun h _ m => let ⟨x, m, e⟩ := mem_opImage.1 m; e ▸ h x m⟩

theorem opImage_mul (f g : Op K) : opImage (f * g) Y = opImage f (opImage g Y) := by ext; simp [mem_opImage]

@[gcongr] theorem opImage_mono (h : Y ≤ D) : opImage f Y ≤ opImage f D := opImage_le_iff.2 fun x m => mem_opImage.2 ⟨x, h m, rfl⟩

theorem opImage_sup : opImage f (Y ⊔ D) = opImage f Y ⊔ opImage f D := by
  refine le_antisymm (opImage_le_iff.2 fun x m => ?_) (sup_le (opImage_mono le_sup_left) (opImage_mono le_sup_right))
  obtain ⟨a, h, b, k, rfl⟩ := mem_sup.1 m
  exact mem_sup.2 ⟨_, mem_opImage.2 ⟨a, h, rfl⟩, _, mem_opImage.2 ⟨b, k, rfl⟩, (map_add ..).symm⟩

theorem opImage_sub_span : opImage f (sub (span Y)) = sub (span (opImage f Y)) := by simp [opImage]

theorem opImage_eq_mul (h : Apart Y (sub f.graph)) : opImage f Y = opImage f (ball 0) * Y := by
  have : f.graph.relImage (span Y) ≤ span Y := fun y m => by
    obtain ⟨x, m, e⟩ := mem_relImage.1 m
    convert Op.apply_mem (x := f) (by sites) m; exact (Op.rel_graph.1 e).symm
  rw [mul_comm, mul_eq_smul, opImage, opImage, smul_relImage]
  simpa using! (opImage_mono (le_sub_span Y)).trans (by simpa [opImage] using sub_le_sub_iff_le.2 this : opImage f _ ≤ sub (span Y))

theorem len_opImage (w : opImage f Y ≲ D) : len (opImage f Y) D = len Y ((sub f.graph).relPreimage D) := by
  let G := Y.comap .fst ⊓ sub f.graph
  have a : G.map .snd = opImage f Y := by rfl
  have b : G.map .fst = Y := by ext x; rw [mem_map_fst]; have := @rel_sub_graph _ _ _ f; simp_all [G, Lin.Sub.Rel]
  have c : G ⊓ D.comap .snd = G ⊓ ((sub f.graph).relPreimage D).comap .fst := by
    ext x; obtain ⟨x, y, rfl⟩ : ∃ a b, x = Sum.elim a b := ⟨_, _, (Sum.elim_comp_inl_inr x).symm⟩
    have := @rel_sub_graph _ _ _ f; simp_all [G, Lin.Sub.Rel]
  have v : G ≲ ((sub f.graph).relPreimage D).comap .fst := by
    have : G ≲ G ⊓ D.comap .snd := by have := map_within_iff.1 (a ▸ w); within
    rw [c] at this; within
  rw [← a, len_map _ _ _ (a ▸ w), len_congr_right c, ← len_map _ _ _ (map_within_iff.2 v), b]

structure Base where
  J : Type
  𝒱 : Ultrafilter J
  p : J → RayPrime
  N : J → ℕ
  tendsto_N : Tendsto N 𝒱 atTop

namespace Base
variable (B : Base)

abbrev Ratio (k : B.J → ℕ) (w : ℝ) : Prop := Tendsto (fun j => (k j / B.N j : ℝ)) B.𝒱 (𝓝 w)

def nat (w : ℝ) (j : B.J) : ℕ := ⌊w * B.N j⌋₊

theorem ratio_nat (h : 0 ≤ w := by positivity) : B.Ratio (B.nat w) w :=
  (tendsto_nat_floor_mul_div_atTop h).comp (tendsto_natCast_atTop_atTop.comp B.tendsto_N)

variable {B} {k k' : B.J → ℕ} {w' : ℝ}

theorem ratio_add (h : B.Ratio k w) (h' : B.Ratio k' w') : B.Ratio (fun j => k j + k' j) (w + w') := by simpa [Ratio, add_div] using h.add h'

theorem eventually_lt {k k' : B.J → ℝ} (h : Tendsto (fun j => k j / B.N j) B.𝒱 (𝓝 w)) (h' : Tendsto (fun j => k' j / B.N j) B.𝒱 (𝓝 w')) (l : w < w') :
    ∀ᶠ j in B.𝒱, k j < k' j := (h.eventually_lt h' l).mono fun _ h => lt_of_not_ge fun l => h.not_ge (by gcongr)

end Base

variable {B : Base} {V V' : B.J → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module (LocalRingAtPrime (B.p j)) (V j)] [∀ j, AddCommGroup (V' j)] [∀ j, Module (LocalRingAtPrime (B.p j)) (V' j)]
  {S S' : Set Site}

variable (K B V S) in
structure Rep where
  hom : (∀ j, End (LocalRingAtPrime (B.p j)) (V j)) →+* Op K
  congr {a b} : (∀ᶠ j in B.𝒱, a j = b j) → hom a = hom b
  on (a) : On S (hom a).graph
  integral (a) : opImage (hom a) (ball 0) ≤ ball 0
  scalar {k w} : B.Ratio k w → opImage (hom fun j => ((B.p j : ℕ) : LocalRingAtPrime (B.p j)) ^ k j • 1) (ball 0) = ball w
  rank {a} : a * a = a → Tendsto (fun j => (finrank (LocalRingAtPrime (B.p j)) (a j).range / finrank (LocalRingAtPrime (B.p j)) (V j) : ℝ)) B.𝒱 (𝓝 ‖hom a‖)

namespace Rep
variable (ψ : Rep K B V S) {U U' : ∀ j, Submodule (LocalRingAtPrime (B.p j)) (V j)} {a b : ∀ j, End (LocalRingAtPrime (B.p j)) (V j)}

def copy (g : Equiv.Perm Site) : Rep K B V (g '' S) :=
  have e (f : Op K) : opImage (f.map (perm g).toHom) (ball 0) = move g (opImage f (ball 0)) := by simp [opImage]
  { hom := (Op.mapHom (perm g).toHom).comp ψ.hom
    congr h := congrArg (Op.map _) (ψ.congr h)
    on a := by simpa using On.image (ψ.on a) g
    integral a := by simpa [e] using ψ.integral a
    scalar h := by simp [e, ψ.scalar h]
    rank h := by simpa [← Op.rk_range] using ψ.rank h }

open TensorProduct in
def IsProd {S''} (χ : Rep K B (fun j => V j ⊗[LocalRingAtPrime (B.p j)] V' j) S'') (ψ : Rep K B V S) (ψ' : Rep K B V' S') : Prop :=
  ∀ a b, (χ.hom fun j => TensorProduct.map (a j) (b j)) = ψ.hom a * ψ'.hom b

def HasSquare : Prop := ∀ g : Equiv.Perm Site, Disjoint S (g '' S) → ∃ χ, IsProd (S'' := S ∪ g '' S) χ ψ (ψ.copy g)

variable (U) in
def mod : K.Mod Unit := opImage (ψ.hom fun j => onto _ (U j)) (ball 0)

variable (U) in
def space : K.Sub Unit := span (ψ.mod U)

variable (U) in
theorem lies_mod : Lies S (ψ.mod U) := by have := ψ.on fun j => onto _ (U j); unfold mod opImage; sites

variable (U) in
theorem on_space : On S (ψ.space U) := Lies.span (ψ.lies_mod U)

@[simp] theorem mod_le_ball : ψ.mod U ≤ ball 0 := ψ.integral _

@[simp] theorem mod_copy (g) : (ψ.copy g).mod U = move g (ψ.mod U) := by simp [mod, copy, opImage]

@[simp] theorem space_copy (g) : (ψ.copy g).space U = perm g (ψ.space U) := by simp [space]

theorem stable (a) (h : Lies Sᶜ Y) : opImage (ψ.hom a) Y ≤ Y := by
  have := ψ.on a
  rw [opImage_eq_mul (by sites)]; exact smul_le_self (ψ.integral a) (by unfold opImage; sites)

variable [∀ j, Module.Free (LocalRingAtPrime (B.p j)) (V j)]

theorem image_le (h : ∀ᶠ j in B.𝒱, (a j).range ≤ (b j).range) : opImage (ψ.hom a) (ball 0) ≤ opImage (ψ.hom b) (ball 0) := by
  obtain ⟨c, e⟩ := skolem.1 (h.mono fun _ => exists_factor)
  rw [← ψ.congr (a := b * c) (e.mono fun _ h => by exact LinearMap.ext h), map_mul, opImage_mul]; exact opImage_mono (ψ.integral c)

variable [∀ j, Module.Finite (LocalRingAtPrime (B.p j)) (V j)]

theorem mod_mono (h : ∀ᶠ j in B.𝒱, U j ≤ U' j) : ψ.mod U ≤ ψ.mod U' := ψ.image_le (by simpa)

theorem space_mono (h : ∀ᶠ j in B.𝒱, U j ≤ U' j) : ψ.space U ≤ ψ.space U' := by unfold space; gcongr; exact ψ.mod_mono h

variable (a) in
theorem mod_range : ψ.mod (fun j => (a j).range) = opImage (ψ.hom a) (ball 0) := le_antisymm (ψ.image_le (by simp)) (ψ.image_le (by simp))

variable (a U) in
theorem mod_map : ψ.mod (fun j => (U j).map (a j)) = opImage (ψ.hom a) (ψ.mod U) := by
  rw [mod.eq_1 _ U, ← opImage_mul, ← map_mul, ← mod_range]; simp [Module.End.mul_eq_comp, LinearMap.range_comp]

@[simp] theorem mod_top : ψ.mod (fun _ => ⊤) = ball 0 := by
  have := ψ.mod_range 1
  simpa [Module.End.one_eq_id, SetLike.ext_iff, mem_opImage] using this

theorem mod_scalar {k} (h : B.Ratio k w) : ψ.mod (fun j => (((B.p j : ℕ) : LocalRingAtPrime (B.p j)) ^ k j • 1 : End _ (V j)).range) = ball w :=
  (ψ.mod_range _).trans (ψ.scalar h)

variable (U U') in
theorem mod_sup : ψ.mod (fun j => U j ⊔ U' j) = ψ.mod U ⊔ ψ.mod U' := by
  refine le_antisymm ?_ (sup_le (ψ.mod_mono (by simp)) (ψ.mod_mono (by simp)))
  choose c e using fun j => exists_factor (a := onto (V j) (U j ⊔ U' j)) (b := (onto (V j) (U j)).coprod (onto (V j) (U' j))) (by simp [LinearMap.range_coprod])
  have : (fun j => onto (V j) (U j ⊔ U' j)) = (fun j => onto _ (U j)) * (fun j => .fst .. ∘ₗ c j) + (fun j => onto _ (U' j)) * fun j => .snd .. ∘ₗ c j := by
    ext j v; exact (e j v).symm
  rw [mod, this, opImage_le_iff]; simp only [map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply]
  exact fun x m => mem_sup.2 ⟨_, mem_opImage.2 ⟨_, opImage_le_iff.1 (ψ.integral _) x m, rfl⟩, _, mem_opImage.2 ⟨_, opImage_le_iff.1 (ψ.integral _) x m, rfl⟩, rfl⟩

variable (U U') in
theorem space_sup : ψ.space (fun j => U j ⊔ U' j) = ψ.space U ⊔ ψ.space U' := by simp [space, mod_sup]

theorem image_space (h : ∀ᶠ j in B.𝒱, (U j).map (a j) ≤ U' j) : opImage (ψ.hom a) (sub (ψ.space U)) ≤ sub (ψ.space U') := by
  rw [space, opImage_sub_span, ← mod_map]; exact sub_le_sub_iff_le.2 (ψ.space_mono h)

theorem mod_range_mul (a : ∀ j, End (LocalRingAtPrime (B.p j)) (V j)) (h : Lies Sᶜ Y) : ψ.mod (fun j => (a j).range) * Y = opImage (ψ.hom a) Y := by
  rw [mod_range, ← opImage_eq_mul (by sites [ψ.on a])]

end Rep
end RankTwoForms.Points.Grid
