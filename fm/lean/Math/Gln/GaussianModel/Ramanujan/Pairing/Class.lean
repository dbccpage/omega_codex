import Gln.GaussianModel.Ramanujan.Cycles.Basic
import Gln.GaussianModel.Ramanujan.Pairing.Integral

noncomputable section
namespace RamanujanBound
open Function CategoryTheory Filter Topology

variable {Ω : Type} [MeasurableSpace Ω] {𝒞 : Colours Ω}

namespace Variety.Covering

variable {k : Type} [CommRing k] {X : Variety k} {Γ : Type} [Group Γ] (C : X.Covering Γ) [MulAction Γ Ω] [𝒞.Invariant Γ]

structure IsClass (l : X.Point → X.Mod → 𝒞 → ℝ) : Prop where
  null {x} {V : X.Mod} : x ∈ C.Z → V.Over x → X.Null V → l x V = 0
  exact {x} {U V W : X.Mod} (f : U ⟶ V) (g : V ⟶ W) : x ∈ C.Z → V.Over x → Injective f → Exact f g → Surjective g → l x V = l x U + l x W
  spec {x y} {V : X.Mod} (c : 𝒞) : x ∈ C.Z → x ≤ y → V.Over y → l x V (C.move x y • c) = l y V c
  sup {x} {V : X.Mod} {c d : 𝒞} : x ∈ C.Z → V.Over x → Disjoint c d → l x V (c ⊔ d) = l x V c + l x V d

structure IsClasses (l : ℕ → X.Point → X.Mod → 𝒞 → ℝ) : Prop where
  isClass (n) : C.IsClass (l n)
  bounded {x} {V : X.Mod} : x ∈ C.Z → V.Over x → ∃ b, ∀ n c, |l n x V c| ≤ b

def eval (l : ℕ → X.Point → X.Mod → 𝒞 → ℝ) : C.Test (𝒞.rep Γ) →ₗ[ℂ] ℂ := Test.lift fun x V f => Colours.integ (l · x V) f

variable {C} {l l' : X.Point → X.Mod → 𝒞 → ℝ} {L L' : ℕ → X.Point → X.Mod → 𝒞 → ℝ}

theorem IsClass.add (h : C.IsClass l) (h' : C.IsClass l') : C.IsClass (l + l') where
  null z o n := by simp [h.null z o n, h'.null z o n]
  exact f g z o i e s := by simp only [Pi.add_apply, h.exact f g z o i e s, h'.exact f g z o i e s]; abel
  spec c z a o := by simp [h.spec c z a o, h'.spec c z a o]
  sup z o d := by simp only [Pi.add_apply, h.sup z o d, h'.sup z o d]; abel

theorem IsClass.smul (h : C.IsClass l) (a : ℝ) : C.IsClass (a • l) where
  null z o n := by simp [h.null z o n]
  exact f g z o i e s := by simp [h.exact f g z o i e s]
  spec c z a o := by simp [h.spec c z a o]
  sup z o d := by simp only [Pi.smul_apply, h.sup z o d, smul_add]

theorem IsClass.twist (h : C.IsClass l) (g : X.G) : C.IsClass fun x V => l x (V.twist g) where
  null z o n := h.null z (o.twist g) n
  exact {_ U V W} u v z o i e s :=
    h.exact (U := U.twist g) (V := V.twist g) (W := W.twist g) ⟨u.hom, fun m => u.map_mem m⟩ ⟨v.hom, fun m => v.map_mem m⟩ z (o.twist g) i e s
  spec c z a o := h.spec c z a (o.twist g)
  sup z o d := h.sup z (o.twist g) d

theorem IsClasses.isCharges (h : C.IsClasses L) {x} {V : X.Mod} (z : x ∈ C.Z) (o : V.Over x) : Colours.IsBoundedChargeSeq (L · x V) :=
  ⟨fun n => (h.isClass n).sup z o, h.bounded z o⟩

theorem IsClasses.add (h : C.IsClasses L) (h' : C.IsClasses L') : C.IsClasses (L + L') :=
  ⟨fun n => (h.isClass n).add (h'.isClass n), fun z o => ((h.isCharges z o).add (h'.isCharges z o)).bounded⟩

theorem IsClasses.smul (h : C.IsClasses L) (a : ℝ) : C.IsClasses (a • L) :=
  ⟨fun n => (h.isClass n).smul a, fun z o => ((h.isCharges z o).smul a).bounded⟩

theorem IsClasses.twist (h : C.IsClasses L) (g : X.G) : C.IsClasses fun n x V => L n x (V.twist g) :=
  ⟨fun n => (h.isClass n).twist g, fun z o => h.bounded z (o.twist g)⟩

theorem eval_congr (h : ∀ n, ∀ x ∈ C.Z, ∀ V : X.Mod, V.Over x → L n x V = L' n x V) : C.eval L = C.eval L' := by
  unfold eval Test.lift
  exact congrArg _ (funext fun _ => propext (forall₄_congr fun x z V o => by simp only [h _ x z V o]))

theorem IsClasses.eval_symbol [X.Projective] (h : C.IsClasses L) {x} {V : X.Mod} (z : x ∈ C.Z) (o : V.Over x) (f) :
    C.eval L (C.symbol _ x V f) = Colours.integ (L · x V) f := by
  refine Test.lift_symbol (l := fun x V => Colours.integ (L · x V))
    (fun c => ⟨fun {x V} m o n => ?_, fun {x U V W} u v m o i e s => ?_, fun {x y V} m a o => ?_⟩) z o f
  · rw [show (L · x V) = 0 from funext fun i => (h.isClass i).null m.1 o n, Colours.integ_zero]
    rfl
  · rw [show (L · x V) = (L · x U) + (L · x W) from funext fun n => (h.isClass n).exact u v m.1 o i e s,
      (h.isCharges m.1 (o.of_injective u i)).integ_add (h.isCharges m.1 (o.of_surjective v s))]
    rfl
  · rw [m.2 y a]
    exact (h.isCharges m.1 (o.mono a)).integ_rep (h.isCharges (mem_Z_of_le m.1 a) o) (fun n c => (h.isClass n).spec c m.1 a o) _

theorem IsClasses.eval_add [X.Projective] (h : C.IsClasses L) (h' : C.IsClasses L') : C.eval (L + L') = C.eval L + C.eval L' :=
  LinearMap.ext <| Test.symbol_induction (by simp) (fun _ _ a b => by rw [map_add, map_add, a, b]) fun x z V o f => by
    rw [LinearMap.add_apply, (h.add h').eval_symbol z o, h.eval_symbol z o, h'.eval_symbol z o]
    exact LinearMap.congr_fun ((h.isCharges z o).integ_add (h'.isCharges z o)) f

theorem IsClasses.eval_smul [X.Projective] (h : C.IsClasses L) (a : ℝ) : C.eval (a • L) = (a : ℂ) • C.eval L :=
  LinearMap.ext <| Test.symbol_induction (by simp) (fun _ _ a b => by rw [map_add, map_add, a, b]) fun x z V o f => by
    rw [LinearMap.smul_apply, (h.smul a).eval_symbol z o, h.eval_symbol z o]
    exact LinearMap.congr_fun ((h.isCharges z o).integ_smul a) f

theorem IsClasses.eval_twist [X.Projective] (h : C.IsClasses L) (g : X.G) (ζ) :
    C.eval L (Test.twist g ζ) = C.eval (fun n x V => L n x (V.twist g)) ζ := by
  have r : C.IsRule (𝒞.rep Γ) fun c V => C.of (𝒞.rep Γ) c (V.twist g) :=
    ⟨fun c => (C.isAdditive_of _ c).twist g, fun a b o o' e => isRule_of.linear a b (o.twist g) (o'.twist g) e⟩
  induction ζ using Test.induction with
  | zero => simp
  | add _ _ a b => simp only [map_add, a, b]
  | of c x V m o d =>
    rw [Test.twist, r.extend_of d, of_eq_symbol m o, of_eq_symbol m (o.twist g), h.eval_symbol m.1 (o.twist g), (h.twist g).eval_symbol m.1 o]

theorem exists_eval_le [X.Projective] (b : X.Point → X.Mod → ℝ) (ζ : C.Test (𝒞.rep Γ)) : ∃ K, ∀ L, (∀ n, C.IsClass (L n)) → ∀ δ ≥ 0,
    (∀ n, ∀ x ∈ C.Z, ∀ V : X.Mod, V.Over x → ∀ c, |L n x V c| ≤ b x V * δ) → ‖C.eval L ζ‖ ≤ K * δ := by
  induction ζ using Test.symbol_induction with
  | zero => exact ⟨0, by simp⟩
  | add _ _ a a' =>
    obtain ⟨K, a⟩ := a
    obtain ⟨K', a'⟩ := a'
    exact ⟨K + K', fun L h δ p l => by rw [map_add, add_mul]; exact norm_add_le_of_le (a L h δ p l) (a' L h δ p l)⟩
  | symbol x z V o f =>
    obtain ⟨K, a⟩ := Colours.exists_integ_le f
    refine ⟨K * b x V, fun L h δ _ l => ?_⟩
    have h : C.IsClasses L := ⟨h, fun z o => ⟨_, fun n => l n _ z _ o⟩⟩
    rw [h.eval_symbol z o, mul_assoc]
    exact a _ _ (h.isCharges z o).isCharge fun n => l n x z V o

theorem IsClass.exists_additive [IsNoetherianRing X.A] (h : C.IsClass l) {x} (z : x ∈ C.Z) (c : 𝒞) :
    ∃ F, IsAdditive (.Ici x) F ∧ ∀ y ∈ Set.Ici x, ∀ V : X.Mod, V.Over y → F V = l x V c :=
  IsFamily.exists_additive (l := fun _ V => l x V c) ⟨fun m o n => congrFun (h.null z (o.mono m) n) c,
    fun f g m o i e s => congrFun (h.exact f g z (o.mono m) i e s) c, fun _ _ _ => rfl⟩

theorem IsClass.ext [X.Projective] (h : C.IsClass l) (h' : C.IsClass l') {a : X.G} (ample : X.Ample a)
    (e : ∀ x ∈ C.Z, ∀ g, ∀ᶠ n : ℕ in atTop, l x (x.sheaf.twist (g + n • a)) = l' x (x.sheaf.twist (g + n • a))) :
    ∀ x ∈ C.Z, ∀ V : X.Mod, V.Over x → l x V = l' x V := by
  intro x
  induction x using WellFoundedGT.induction with | _ x ih => ?_
  refine fun z V o => funext fun c => ?_
  obtain ⟨F, A, E⟩ := (h.add (h'.smul (-1))).exists_additive z c
  replace E {V : X.Mod} (o : V.Over x) : F V = 0 ↔ l x V c = l' x V c := by simp [E x Set.self_mem_Ici V o, add_neg_eq_zero]
  have small {W : X.Mod} (o : W.IsCoherentSupportedIn (.Ici x)) (n : x ∉ X.supp W) : F W = 0 := A.eq .zero o fun y m g => by
    have a : x ≤ y := o.2 m
    have o := y.over.twist g
    rw [E (o.mono a), ← smul_inv_smul (C.move x y) c, h.spec _ z a o, h'.spec _ z a o, ih y (a.lt_of_ne (n <| · ▸ m)) (mem_Z_of_le z a) _ o]
  refine (E o).1 (A.eq .zero o.on fun y m g => ?_)
  have O := y.over.on.twist g
  obtain rfl | lt := (show x ≤ y from o.on.2 m).eq_or_lt; swap
  · exact small (O.mono (Set.Ici_subset_Ici.2 lt.le)) fun m => lt.not_ge (O.2 m)
  obtain ⟨n, e, s, d, u⟩ := ((e x z g).and (ample x 0)).exists
  have := A.ker_sub_coker O (O.twist _) ((x.sheaf.twist g).mul ⟨_, s, d⟩)
  rw [small (O.sub _) (notMem_supp.2 fun v => ⟨s, u, Subtype.ext v.2⟩), small (W := .coker (Mod.mul _ ⟨_, s, d⟩)) ((O.twist _).quot _)
    (notMem_supp.2 <| (Submodule.mkQ_surjective _).forall.2 fun v => ⟨s, u, (Submodule.Quotient.mk_eq_zero _).2 ⟨v, rfl⟩⟩),
    A.twist_twist x.over.on] at this
  simpa [add_comm _ g, (E (x.over.twist _)).2 (congrFun e c)] using this.symm

end Variety.Covering
end RamanujanBound
