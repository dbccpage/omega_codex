import Gln.GaussianModel.Ramanujan.Cycles.Tor.Pullback
import Gln.GaussianModel.Ramanujan.Cycles.Tor.Symmetry

noncomputable section
namespace RamanujanBound.Variety
open Function CategoryTheory Test Covering RightExact
variable {k : Type} [Field k] {X : Variety k} {Γ M M' N : Type} [Group Γ] [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
  [AddCommGroup N] [Module ℂ N] {C : X.Covering Γ} {ρ : Representation ℂ Γ M} {ρ' : Representation ℂ Γ M'} {τ : Representation ℂ Γ N}
  {c : X.Point → M} {c' : X.Point → M'} {V W : X.Mod} {K : X.Chain}

variable (ρ ρ' τ) in
structure Internal where
  map : M →ₗ[ℂ] M' →ₗ[ℂ] N
  equivariant (γ m m') : τ γ (map m m') = map (ρ γ m) (ρ' γ m')

namespace Internal
variable (β : Internal ρ ρ' τ)

@[simps] def flip : Internal ρ' ρ τ := ⟨β.map.flip, fun γ _ _ => β.equivariant γ _ _⟩

def mul : C.Test ρ →ₗ[ℂ] C.Test ρ' →ₗ[ℂ] C.Test τ :=
  Test.extend fun c V => Test.extend fun c' W => altSum (C.of τ fun x => β.map (c x) (c' x)) (V.tor W)

theorem inter_dom : C.dom ρ c ∩ C.dom ρ' c' ⊆ C.dom τ fun x => β.map (c x) (c' x) := fun _ ⟨h, h'⟩ =>
  ⟨h.1, fun y l => by rw [β.equivariant, ← h.2 y l, ← h'.2 y l]⟩

variable [X.Projective] [C.Smooth] (t : C.Test ρ) (t' : C.Test ρ')

theorem finOn_tor (h : V.IsCoherentSupportedIn (C.dom ρ c)) (h' : W.IsCoherentSupportedIn (C.dom ρ' c')) : FinOn (C.dom τ fun x => β.map (c x) (c' x)) (V.tor W) :=
  ⟨fun i => ⟨Mod.coherent_tor h.coherent h'.coherent i, (V.supp_tor W i).trans ((Set.inter_subset_inter h.supp h'.supp).trans β.inter_dom)⟩,
    (Filter.eventually_gt_atTop X.dim).mono fun _ => null_tor (fun _ m => (h.supp m).1) (Smooth.projDimLE V)⟩

theorem altSum_comm (h : V.IsCoherentSupportedIn (C.dom ρ c)) (h' : W.IsCoherentSupportedIn (C.dom ρ' c')) :
    altSum (C.of τ fun x => β.map (c x) (c' x)) (V.tor W) = altSum (C.of τ fun x => β.flip.map (c' x) (c x)) (W.tor V) :=
  (β.finOn_tor h h').altSum_like (isAdditive_of ..) (V.tor_comm W)

theorem isRule_left (h' : W.IsCoherentSupportedIn (C.dom ρ' c')) : C.IsRule ρ fun c V => altSum (C.of τ fun x => β.map (c x) (c' x)) (V.tor W) :=
  isRule_altSum W.rightExact _ (fun _ _ h => β.finOn_tor h h') fun c d e a b y (h : e y = a • c y + b • d y) => by simp [h]

theorem isRule_right (h : V.IsCoherentSupportedIn (C.dom ρ c)) : C.IsRule ρ' fun c' W => altSum (C.of τ fun x => β.map (c x) (c' x)) (V.tor W) where
  additive c' := ((β.flip.isRule_left h).additive c').congr fun _ => β.altSum_comm h
  linear a b o o' e := altSum_linear a b (β.finOn_tor h o) (β.finOn_tor h o') fun n x m => by simp [e x (V.supp_tor _ n m).2]

theorem mul_of (h : V.IsCoherentSupportedIn (C.dom ρ c)) (h' : W.IsCoherentSupportedIn (C.dom ρ' c')) :
    β.mul (C.of ρ c V) (C.of ρ' c' W) = altSum (C.of τ fun x => β.map (c x) (c' x)) (V.tor W) := by
  have e {c c'} {V W : X.Mod} (h : V.IsCoherentSupportedIn (C.dom ρ c)) (h' : W.IsCoherentSupportedIn (C.dom ρ' c')) := (β.isRule_right h).extend_of h'
  rw [mul, IsRule.extend_of _ h, e h h']
  refine ⟨fun c => ⟨fun n => ?_, fun u v o i x s => ?_⟩, fun a b o o' l => ?_⟩ <;> refine Test.hom_ext fun c' W _ h' => ?_
  · exact (e (.of_null n) h').trans (((β.isRule_left h').additive c).null n)
  · rw [LinearMap.add_apply, e o h', e (o.of_injective u i) h', e (o.of_surjective v s) h']
    exact ((β.isRule_left h').additive c).exact u v o i x s
  · rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, e o h', e o' h', e (o.dom_linear a b o' l) h']
    exact (β.isRule_left h').linear a b o o' l

theorem mul_of_eq_sum (h : V.IsCoherentSupportedIn (C.dom ρ c)) (h' : W.IsCoherentSupportedIn (C.dom ρ' c')) :
    β.mul (C.of ρ c V) (C.of ρ' c' W) = ∑ i ∈ .range (X.dim + 1), (-1 : ℤ) ^ i • C.of τ (fun x => β.map (c x) (c' x)) (V.tor W i) :=
  (β.mul_of h h').trans (altSum_eq_sum fun _ l => of_null (null_tor (fun _ m => (h.supp m).1) (Smooth.projDimLE V) l))

theorem mul_of_acyclic (h : V.IsCoherentSupportedIn (C.dom ρ c)) (h' : W.IsCoherentSupportedIn (C.dom ρ' c')) (a : W.rightExact.Acyclic C.Z V) :
    β.mul (C.of ρ c V) (C.of ρ' c' W) = C.of τ (fun x => β.map (c x) (c' x)) (V.tensor W) :=
  (β.mul_of h h').trans (altSum_eq_first fun n => of_null (((β.finOn_tor h h').each _).null_of_disjoint (a n)))

theorem mul_of_eq_zero (h : V.IsCoherentSupportedIn (C.dom ρ c)) (h' : W.IsCoherentSupportedIn (C.dom ρ' c')) (d : Disjoint (X.supp V) (X.supp W)) :
    β.mul (C.of ρ c V) (C.of ρ' c' W) = 0 :=
  (β.mul_of h h').trans (altSum_eq_zero fun i => of_null ((Mod.null_iff _).2 (Set.subset_eq_empty (V.supp_tor W i) d.inter_eq)))

omit [X.Projective] [C.Smooth] in
theorem _root_.RamanujanBound.Variety.Mod.IsCoherentSupportedIn.acyclic (h' : W.IsCoherentSupportedIn (C.dom ρ' c')) (a : X.FlatOn C.Z V) : W.rightExact.Acyclic .univ V := fun i =>
  Set.disjoint_right.2 fun _ m _ =>
    Set.disjoint_right.1 (acyclic_of_flatOn (T := W.rightExact) (U := C.Z) a (fun _ => id) i) m (h'.supp (V.supp_tor W _ m).2).1

theorem finOn_tensor (h : FinOn (C.dom ρ c) K.H) (h' : W.IsCoherentSupportedIn (C.dom ρ' c')) (a : ∀ n, X.FlatOn C.Z (K.obj n)) :
    FinOn (C.dom τ fun x => β.map (c x) (c' x)) (K.tensor W).H :=
  finOn_map (fun n => h'.acyclic (a n)) (fun n => β.finOn_tor (h.each n) h') h.null

theorem mul_altSum (h : FinOn (C.dom ρ c) K.H) (h' : W.IsCoherentSupportedIn (C.dom ρ' c')) (a : ∀ n, X.FlatOn C.Z (K.obj n)) :
    β.mul (altSum (C.of ρ c) K.H) (C.of ρ' c' W) = altSum (C.of τ fun x => β.map (c x) (c' x)) (K.tensor W).H := by
  rw [← β.mul.flip_apply, map_altSum _ (h.zero (isAdditive_of ..))]
  refine .trans ?_ (altSum_map (fun n => h'.acyclic (a n)) (fun n => β.finOn_tor (h.each n) h') h.null (isAdditive_of ..)).symm
  exact altSum_congr fun n => β.mul_of (h.each n) h'

theorem mul_comm : β.flip.mul t' t = β.mul t t' :=
  LinearMap.congr_fun₂ (f := β.flip.mul.flip) (Test.hom_ext fun _ _ _ h => Test.hom_ext fun _ _ _ h' =>
    (β.flip.mul_of h' h).trans ((β.mul_of h h').trans (β.altSum_comm h h')).symm) t t'

theorem twist_mul (g : X.G) : β.mul (twist g t) t' = twist g (β.mul t t') := by
  refine LinearMap.congr_fun₂ (f := β.mul ∘ₗ twist g) (g := β.mul.compr₂ (twist g)) (Test.hom_ext fun c V _ h => Test.hom_ext fun c' W _ h' => ?_) t t'
  rw [LinearMap.comp_apply, LinearMap.compr₂_apply, twist_of h, β.mul_of h h', β.mul_of (h.twist g) h',
    map_altSum _ ((β.finOn_tor h h').zero (isAdditive_of ..))]
  exact altSum_congr fun n => ((V.twist_tor W g n).apply_eq (isAdditive_of ..) ((β.finOn_tor (h.twist g) h').each n)).trans
    (twist_of ((β.finOn_tor h h').each n) _).symm

theorem mul_twist (g : X.G) : β.mul t (twist g t') = twist g (β.mul t t') := by rw [← β.mul_comm, twist_mul, β.mul_comm]
theorem mul_chern (g : X.G) : β.mul t (chern g t') = chern g (β.mul t t') := map_chern _ (β.mul_twist t · g) t'
theorem chern_mul (g : X.G) : β.mul (chern g t) t' = chern g (β.mul t t') := by rw [← β.mul_comm, mul_chern, β.mul_comm]

end Internal
end RamanujanBound.Variety
