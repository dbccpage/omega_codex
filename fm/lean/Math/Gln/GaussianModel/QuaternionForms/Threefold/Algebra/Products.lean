import Gln.GaussianModel.QuaternionForms.Walls.Main

noncomputable section
namespace QuaternionForms.Walls.Circles
open Set Function Filter Topology Variety

section
variable {X X' X'' : Type}

@[simp] theorem comap_comp (p : X' → X) (q : X'' → X') : Form.comap q ∘ Form.comap p = Form.comap (p ∘ q) := by ext (_ | _) <;> rfl

theorem map_comap (p : X' → X) (q : X'' → X') (c : Multiset (Form X)) : (c.map (.comap p)).map (Form.comap q) = c.map (.comap (p ∘ q)) := by
  rw [Multiset.map_map, comap_comp]

variable [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] {H : Set (X → ENNReal)} {φ f g : X → ℝ} {c : Multiset (Form X)}

theorem tmul (a : SmoothOn H f (tsupport φ)) (b : SmoothOn H g (tsupport φ)) (t : Tests H φ c) : Tests H φ (.mul f g ::ₘ c) :=
  tests_cons_iff.2 ⟨fun x m => ⟨a x m, b x m⟩, t⟩

theorem tests_hessian_cons (a : SmoothOn H f (tsupport φ)) (t : Tests H φ c) : Tests H φ (.hess f ::ₘ c) := tests_cons_iff.2 ⟨a, t⟩

end

variable {B B' : Type} [NRing B] [NRing B'] {y : Pt B} {y' : Pt B'}

structure Var (y : Pt B) : Type 1 where
  {R ι : Type}
  [ring : NRing R]
  [fintype : Fintype ι]
  Z : Variety B R ι

attribute [instance] Var.ring Var.fintype

namespace Var
variable (V : Var y)

abbrev X : Type := V.Z.space y
abbrev H : Set (V.X → ENNReal) := V.Z.coords y
abbrev I : (V.X → ℝ) → Multiset (Form V.X) → ℝ := V.Z.inter y
def dim : ℕ := Fintype.card V.ι
theorem rules [y.IsAnchored] : Rules V.H V.I := V.Z.rules y
theorem card [y.IsAnchored] {φ c} (n : c.card ≠ V.dim) : V.I φ c = 0 := (V.Z.isInter y).card n

end Var

structure MapOver (β : B →ᵣ B') (V : Var y) (P : Var y') where
  hom : V.Z.Hom P.Z
  base : hom.base = β
  point : y'.comap hom.base = y

abbrev Map (V P : Var y) := MapOver (.id B) V P

namespace MapOver
variable {β : B →ᵣ B'} {V : Var y} {P : Var y'} (p : MapOver β V P) {φ f : V.X → ℝ} {ψ : P.X → ℝ}

@[coe] def fn : P.X → V.X := p.hom.map p.point
instance : CoeFun (MapOver β V P) fun _ => P.X → V.X := ⟨fn⟩

theorem pulls : Pulls p P.H V.H := p.hom.pulls p.point

theorem mem {x} (m : x ∈ tsupport (φ ∘ p)) : p x ∈ tsupport φ := tsupport_comp_subset_preimage φ p.pulls.continuous m
theorem mem_left {x} (m : x ∈ tsupport (φ ∘ p * ψ)) : p x ∈ tsupport φ := p.mem (tsupport_mul_subset_left m)
theorem mem_right {x} (m : x ∈ tsupport (ψ * φ ∘ p)) : p x ∈ tsupport φ := p.mem (tsupport_mul_subset_right m)

theorem left (a : SmoothOn V.H f (tsupport φ)) : SmoothOn P.H (f ∘ p) (tsupport (φ ∘ p * ψ)) := fun _ m => p.pulls.smoothAt (a _ (p.mem_left m))
theorem right (a : SmoothOn V.H f (tsupport φ)) : SmoothOn P.H (f ∘ p) (tsupport (ψ * φ ∘ p)) := fun _ m => p.pulls.smoothAt (a _ (p.mem_right m))

theorem surjective (d : P.dim = V.dim) : Surjective p.hom.line := ((Fintype.bijective_iff_injective_and_card _).2 ⟨p.hom.line.2, d.symm⟩).2

theorem tests_comp_of_dim_eq (d : P.dim = V.dim) {c} (t : Tests V.H φ c) : Tests P.H (φ ∘ p) (c.map (.comap p)) :=
  t.comap p.pulls (p.hom.isProperMap _ (p.surjective d))

theorem inter [y.IsAnchored] [y'.IsAnchored] (d : P.dim = V.dim) {c} (t : Tests V.H φ c) : P.I (φ ∘ p) (c.map (.comap p)) = V.I φ c :=
  p.hom.inter_map _ (p.surjective d) t

def trans {P Q : Var y} (p : Map V P) (q : Map P Q) : Map V Q :=
  have b : (q.hom.comp p.hom).base = .id B := by rw [Hom.comp_base, p.base, q.base]; rfl
  ⟨q.hom.comp p.hom, b, Hom.comap_eq b y⟩

theorem coe_trans {P Q : Var y} (p : Map V P) (q : Map P Q) : ⇑(p.trans q) = p ∘ q := p.hom.map_comp _ _ _ _

end MapOver

theorem exists_prod [HasConst B] {J : Type} [Fintype J] (V : J → Var y) : ∃ (Q : Var y) (r : ∀ j, Map (V j) Q), IsProduct (fun j => (r j).hom) ∧
    Q.dim = ∑ j, (V j).dim ∧ ∀ {B' : Type} [NRing B'] {y' : Pt B'} {β} {P : Var y'} (p : ∀ j, MapOver β (V j) P), y'.comap β = y →
      (Pairwise fun i j => (p i).hom.Indep (p j).hom) → ∃ τ : MapOver β Q P, ∀ j, ⇑(p j) = r j ∘ τ := by
  obtain ⟨R, _, Q, π, h, b, -, u⟩ := exists_product (fun j => (V j).Z) (.refl _)
  refine ⟨⟨Q⟩, fun j => ⟨π j, b j, Hom.comap_eq (b j) y⟩, h, Fintype.card_sigma, fun {B' _ y' β P} p e i => ?_⟩
  obtain ⟨τ, k, l⟩ := u β (fun j => (p j).hom) (fun j => (p j).base) i
  refine ⟨⟨τ, k, k ▸ e⟩, fun j => .trans ?_ ((π j).map_comp _ τ _ (l j ▸ (p j).point))⟩
  exact funext fun x => Subtype.ext (congrArg (fun h : (V j).Z.Hom P.Z => x.1.comap h.ring) (l j).symm)

variable {V W U P P' : Var y}

structure IsPair (p : Map V P) (q : Map W P) : Prop where
  indep : p.hom.Indep q.hom
  dim : P.dim = V.dim + W.dim

theorem exists_pair (V W : Var y) : ∃ (Q : Var y) (r : Map V Q) (s : Map W Q), IsPair r s ∧ ∀ {B' : Type} [NRing B'] {y' : Pt B'} {β} {P : Var y'}
    (p : MapOver β V P) (q : MapOver β W P), p.hom.Indep q.hom → ∃ τ : MapOver β Q P, ⇑p = r ∘ τ ∧ ⇑q = s ∘ τ := by
  have := V.Z.hasConst_base
  obtain ⟨Q, r, h, d, u⟩ := exists_prod fun | true => V | false => W
  refine ⟨Q, r true, r false, ⟨h.indep (i := true) (j := false) (by simp), by simpa using d⟩, fun p q i => ?_⟩
  obtain ⟨τ, e⟩ := u (fun | true => p | false => q) (p.base ▸ p.point) (by rintro (_ | _) (_ | _) n; exacts [(n rfl).elim, i.symm, i, (n rfl).elim])
  exact ⟨τ, e true, e false⟩

def Var.prod (V W : Var y) : Var y := (exists_pair V W).choose
def fst (V W : Var y) : Map V (V.prod W) := (exists_pair V W).choose_spec.choose
def snd (V W : Var y) : Map W (V.prod W) := (exists_pair V W).choose_spec.choose_spec.choose
theorem isPair (V W : Var y) : IsPair (fst V W) (snd V W) := (exists_pair V W).choose_spec.choose_spec.choose_spec.1
@[simp] theorem dim_prod : (V.prod W).dim = V.dim + W.dim := (isPair V W).dim

theorem lift {β} {P : Var y'} (p : MapOver β V P) (q : MapOver β W P) (i : p.hom.Indep q.hom) :
    ∃ τ : MapOver β (V.prod W) P, ⇑p = fst V W ∘ τ ∧ ⇑q = snd V W ∘ τ := (exists_pair V W).choose_spec.choose_spec.choose_spec.2 p q i

attribute [irreducible] fst snd Var.prod

theorem cover_iff {p : Map V P} {q : Map W P} (i : p.hom.Indep q.hom) : (∀ l, l ∈ range p.hom.line ∨ l ∈ range q.hom.line) ↔ P.dim = V.dim + W.dim := by
  have j := p.hom.line.injective.sumElim q.hom.line.injective i.line
  have := Fintype.bijective_iff_injective_and_card (Sum.elim p.hom.line q.hom.line)
  rw [eq_comm]
  simpa [Bijective, j, Surjective, Var.dim] using this

theorem IsPair.of_cover {p : Map V P} {q : Map W P} (i : p.hom.Indep q.hom) (s : ∀ l, l ∈ range p.hom.line ∨ l ∈ range q.hom.line) : IsPair p q :=
  ⟨i, (cover_iff i).1 s⟩

namespace IsPair
variable {p : Map V P} {q : Map W P} (h : IsPair p q) {φ : V.X → ℝ} {ψ : W.X → ℝ}
include h

theorem symm : IsPair q p := ⟨h.indep.symm, h.dim.trans (add_comm _ _)⟩

theorem isProperMap : IsProperMap fun x => (p x, q x) := p.hom.isProperMap_pair _ _ _ ((cover_iff h.indep).2 h.dim)

theorem isTest (a : IsTest φ) (b : IsTest ψ) : IsTest (φ ∘ p * ψ ∘ q) := by
  obtain ⟨C, k⟩ := a.bounded
  obtain ⟨D, l⟩ := b.bounded
  exact ⟨(a.measurable.comp p.pulls.continuous.measurable).mul (b.measurable.comp q.pulls.continuous.measurable),
    ⟨C * D, fun x => (abs_mul _ _).trans_le (mul_le_mul (k _) (l _) (abs_nonneg _) ((abs_nonneg _).trans (k (p x))))⟩,
    (h.isProperMap.isCompact_preimage (IsCompact.prod a.compact b.compact)).of_isClosed_subset (isClosed_tsupport _)
      fun x m => ⟨p.mem_left m, q.mem_right m⟩⟩

theorem tests_mul_comp {c d} (a : Tests V.H φ c) (b : Tests W.H ψ d) : Tests P.H (φ ∘ p * ψ ∘ q) (c.map (.comap p) + d.map (.comap q)) :=
  tests_add_iff.2 ⟨⟨h.isTest a.1 b.1, Multiset.forall_mem_map_iff.2 fun k n _ m => (a.smooth k n _ (p.mem_left m)).comap p.pulls⟩,
    ⟨h.isTest a.1 b.1, Multiset.forall_mem_map_iff.2 fun k n _ m => (b.smooth k n _ (q.mem_right m)).comap q.pulls⟩⟩

theorem inter [y.IsAnchored] {c d} (a : Tests V.H φ c) (b : Tests W.H ψ d) :
    P.I (φ ∘ p * ψ ∘ q) (c.map (.comap p) + d.map (.comap q)) = V.I φ c * W.I ψ d := h.indep.inter_prod ((cover_iff h.indep).2 h.dim) _ _ a b

end IsPair

theorem exists_triple [y.IsAnchored] (V W U : Var y) : ∃ (Q : Var y) (p : Map V Q) (q : Map W Q) (r : Map U Q) (σ : Map Q ((V.prod W).prod U))
    (τ : Map Q (V.prod (W.prod U))), Q.dim = V.dim + W.dim + U.dim ∧ (∀ φ ψ χ, IsTest φ → IsTest ψ → IsTest χ → IsTest (φ ∘ p * (ψ ∘ q * χ ∘ r))) ∧
      (p ∘ σ = fst V W ∘ fst _ U ∧ q ∘ σ = snd V W ∘ fst _ U ∧ r ∘ σ = snd _ U) ∧
      p ∘ τ = fst V _ ∧ q ∘ τ = fst W U ∘ snd V _ ∧ r ∘ τ = snd W U ∘ snd V _ := by
  have := V.Z.hasConst_base
  obtain ⟨Q, r, h, d, u⟩ := exists_prod fun | none => V | some true => W | some false => U
  have e := (fst V W).base ▸ (fst V W).point
  obtain ⟨σ, a⟩ := u (P := (V.prod W).prod U)
      (fun | none => (fst V W).trans (fst _ U) | some true => (snd V W).trans (fst _ U) | some false => snd _ U) e <| by
    have i := (isPair V W).indep.enlarge (fst _ U).hom
    have j := (isPair _ U).indep.restrict (fst V W).hom
    have k := (isPair _ U).indep.restrict (snd V W).hom
    rintro (_ | _ | _) (_ | _ | _) n
    exacts [(n rfl).elim, j, i, j.symm, (n rfl).elim, k.symm, i.symm, k, (n rfl).elim]
  obtain ⟨τ, b⟩ := u (P := V.prod (W.prod U))
      (fun | none => fst V _ | some true => (fst W U).trans (snd V _) | some false => (snd W U).trans (snd V _)) e <| by
    have i := (isPair W U).indep.enlarge (snd V _).hom
    have j := (isPair V _).indep.symm.restrict (fst W U).hom
    have k := (isPair V _).indep.symm.restrict (snd W U).hom
    rintro (_ | _ | _) (_ | _ | _) n
    exacts [(n rfl).elim, k.symm, j.symm, k, (n rfl).elim, i.symm, j, i, (n rfl).elim]
  refine ⟨Q, r none, r (some true), r (some false), σ, τ, by simpa [add_assoc] using d, fun φ ψ χ i j k => ?_,
    ⟨(a none).symm.trans (MapOver.coe_trans _ _), (a (some true)).symm.trans (MapOver.coe_trans _ _), (a (some false)).symm⟩,
    (b none).symm, (b (some true)).symm.trans (MapOver.coe_trans _ _), (b (some false)).symm.trans (MapOver.coe_trans _ _)⟩
  have := (h.isTest (fun j => (r j).point) (φ := fun | none => φ | some true => ψ | some false => χ) (by rintro (_ | _ | _) <;> assumption)).1
  rwa [Fintype.prod_option, Fintype.prod_bool] at this

theorem MapOver.legs [y.IsAnchored] (p : Map V P) {φ Φ q} {c} (l : Multiset ((V.X → ℝ) × (P.X → ℝ))) (r) (t : Tests P.H Φ q) (t' : Tests V.H φ c)
    (s : ∀ {x}, x ∈ tsupport Φ → p x ∈ tsupport φ) (a : ∀ k ∈ l, SmoothOn V.H k.1 (tsupport φ))
    (e : q = l.map (fun k => .mul (k.1 ∘ p) k.2) + c.map (.comap p) + r) (n : 2 * V.dim < 2 * c.card + l.card) : P.I Φ q = 0 :=
  p.hom.inter_legs p.point c l t (by rw [e, add_comm]; exact Multiset.le_add_right _ _)
    (fun _ m => ⟨fun k n => t'.smooth k n _ (s m), fun k n => a k n _ (s m)⟩) n

end QuaternionForms.Walls.Circles
