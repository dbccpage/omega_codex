import Gln.GaussianModel.RationalPoints.Construction.Fourier.Stalk

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Variety
variable {k : Type} [Field k] {ι κ X Y Z : Type} {β : Type*} [Variety k X] [Variety k Y] [Variety k Z] {p : X} {f g : X → k}

def localUnits (p : X) : Subgroup (X → kˣ) where
  carrier := {c | (fun q => (c q : k)) ∈ stalk p}
  one_mem' := (stalk p).one_mem
  mul_mem' := (stalk p).mul_mem
  inv_mem' h := stalk_congr (inv_mem_stalk h (by simp)) (by simp)

variable (X) in
abbrev Stalks := ∀ p : X, (X → kˣ) ⧸ localUnits p

namespace Stalks
variable {ξ η : Stalks X}

def IsStalkSection (ξ : Stalks X) (p : X) (f : X → k) : Prop := ∃ c : X → kˣ, ξ p = c ∧ (fun q => f q / c q) ∈ stalk p

theorem IsStalkSection.mem (h : ξ.IsStalkSection p f) {c : X → kˣ} (e : ξ p = c) : (fun q => f q / c q) ∈ stalk p := by
  obtain ⟨b, e', h⟩ := h
  exact stalk_congr (mul_mem h (QuotientGroup.eq.1 (e.symm.trans e') : (fun q => ((c⁻¹ * b) q : k)) ∈ stalk p)) (.of_forall fun q => by simp; field_simp)

theorem IsStalkSection.mul (h : ξ.IsStalkSection p f) (h' : η.IsStalkSection p g) : (ξ * η).IsStalkSection p fun q => f q * g q :=
  let ⟨b, e, h⟩ := h; let ⟨c, e', h'⟩ := h'; ⟨b * c, by simp [e, e'], stalk_congr (mul_mem h h') (.of_forall fun q => by simp; ring)⟩

def Generated (ξ : Stalks X) : Prop := ∃ (ι : Type) (_ : Finite ι) (u : ι → X → k), ∀ p, (∀ i, ξ.IsStalkSection p (u i)) ∧ ∃ i, u i p ≠ 0

theorem Generated.mul (h : ξ.Generated) (h' : η.Generated) : (ξ * η).Generated := by
  obtain ⟨ι, _, u, h⟩ := h; obtain ⟨κ, _, v, h'⟩ := h'
  exact ⟨ι × κ, inferInstance, fun i q => u i.1 q * v i.2 q, fun p => ⟨fun _ => ((h p).1 _).mul ((h' p).1 _), by simpa using ⟨(h p).2, (h' p).2⟩⟩⟩

theorem Generated.one : (1 : Stalks X).Generated := ⟨Unit, inferInstance, 1, fun p => ⟨fun _ => ⟨1, rfl, stalk_congr (one_mem _) (by simp)⟩, by simp⟩⟩

variable (X) in
def coherent : Subgroup (Stalks X) where
  carrier := {ξ | ∃ η : Stalks X, η.Generated ∧ (ξ * η).Generated}
  one_mem' := ⟨1, .one, .mul .one .one⟩
  mul_mem' {x y} := fun ⟨a, h, s⟩ ⟨b, h', s'⟩ => ⟨a * b, h.mul h', by
    rw [show x * y * (a * b) = x * a * (y * b) from funext fun p => mul_mul_mul_comm (x p) (y p) (a p) (b p)]; exact s.mul s'⟩
  inv_mem' := fun ⟨_, h, s⟩ => ⟨_, s, by simpa⟩

end Stalks

variable (X) in
def LineBundle : Type := Stalks.coherent X

namespace LineBundle
variable {ξ η : LineBundle X}

instance : CommGroup (LineBundle X) := inferInstanceAs (CommGroup (Stalks.coherent X))

def IsSectionNear (ξ : LineBundle X) (p : X) (f : X → k) : Prop := ξ.1.IsStalkSection p f

theorem at_one : IsSectionNear 1 p f ↔ f ∈ stalk p := ⟨fun h => by simpa using Stalks.IsStalkSection.mem h (c := 1) rfl, fun h => ⟨1, rfl, by simpa⟩⟩

namespace IsSectionNear

theorem congr (h : ξ.IsSectionNear p f) (e : ∀ᶠ q in zariski p, f q = g q) : ξ.IsSectionNear p g :=
  let ⟨c, s, h⟩ := h; ⟨c, s, stalk_congr h (e.mono fun _ e => by rw [e])⟩
theorem cast (h : ξ.IsSectionNear p f) (e : ξ = η) : η.IsSectionNear p f := e ▸ h
theorem mul (h : ξ.IsSectionNear p f) (h' : η.IsSectionNear p g) : (ξ * η).IsSectionNear p fun q => f q * g q := Stalks.IsStalkSection.mul h h'
theorem add (h : ξ.IsSectionNear p f) (h' : ξ.IsSectionNear p g) : ξ.IsSectionNear p fun q => f q + g q :=
  let ⟨c, s, h⟩ := h; ⟨c, s, stalk_congr (add_mem h (Stalks.IsStalkSection.mem h' s)) (by simp [add_div])⟩
theorem smul (h : ξ.IsSectionNear p f) (s : g ∈ stalk p) : ξ.IsSectionNear p fun q => g q * f q := ((at_one.2 s).mul h).cast (one_mul _)
theorem near (h : ξ.IsSectionNear p f) (n : f p ≠ 0) : ∀ᶠ q in zariski p, f q ≠ 0 := let ⟨_, _, h⟩ := h; by simpa using near_of_mem_stalk h (by simpa)
theorem inv (h : ξ.IsSectionNear p f) (n : f p ≠ 0) : ξ⁻¹.IsSectionNear p fun q => (f q)⁻¹ :=
  let ⟨c, s, h⟩ := h; ⟨c⁻¹, congrArg Inv.inv s, stalk_congr (inv_mem_stalk h (by simpa)) (.of_forall fun q => by simp; ring)⟩
theorem div (h : ξ.IsSectionNear p f) (h' : η.IsSectionNear p g) (n : g p ≠ 0) : (ξ / η).IsSectionNear p fun q => f q / g q := by simpa only [div_eq_mul_inv] using h.mul (h'.inv n)
theorem div_mem (h : ξ.IsSectionNear p f) (h' : ξ.IsSectionNear p g) (n : g p ≠ 0) : (fun q => f q / g q) ∈ stalk p := at_one.1 ((h.div h' n).cast (by simp))
theorem of_mul (h : (ξ * η).IsSectionNear p fun q => f q * g q) (h' : η.IsSectionNear p g) (n : g p ≠ 0) : ξ.IsSectionNear p f :=
  ((h.div h' n).cast (by simp)).congr ((h'.near n).mono fun q z => by simp [z])

end IsSectionNear

theorem exists_at (ξ : LineBundle X) (p) : ∃ c : X → k, ξ.IsSectionNear p c ∧ ∀ q, c q ≠ 0 :=
  let ⟨c, e⟩ := QuotientGroup.mk_surjective (ξ.1 p); ⟨fun q => c q, ⟨c, e.symm, stalk_congr (one_mem _) (by simp)⟩, by simp⟩

theorem ext_at (h : ∀ p, ∃ f : X → k, f p ≠ 0 ∧ ξ.IsSectionNear p f ∧ η.IsSectionNear p f) : ξ = η := by
  refine div_eq_one.1 (Subtype.ext (funext fun p => ?_))
  obtain ⟨f, n, a, b⟩ := h p
  obtain ⟨c, e, s⟩ := a.div b n
  exact e.trans ((QuotientGroup.eq_one_iff _).2 (stalk_congr (inv_mem_stalk s (by simpa)) ((a.near n).mono fun q z => by simp [z])))

def sec (ξ : LineBundle X) : Submodule k (X → k) where
  carrier := {f | ∀ p, ξ.IsSectionNear p f}
  zero_mem' p := let ⟨_, h, _⟩ := ξ.exists_at p; (h.smul (zero_mem _)).congr (by simp)
  add_mem' h h' p := (h p).add (h' p)
  smul_mem' c _ h p := (h p).smul (algebraMap_mem _ c)

theorem mul_mem (h : f ∈ ξ.sec) (h' : g ∈ η.sec) : (fun p => f p * g p) ∈ (ξ * η).sec := fun p => (h p).mul (h' p)
theorem const_mem (c : k) : (fun _ : X => c) ∈ sec 1 := fun _ => at_one.2 (algebraMap_mem _ c)
theorem mem_cast (h : f ∈ ξ.sec) (e : ξ = η) (e' : ∀ p, f p = g p := by intro; rfl) : g ∈ η.sec := funext e' ▸ e ▸ h
theorem sec_mul_le : ξ.sec * η.sec ≤ (ξ * η).sec := Submodule.mul_le.2 fun _ h _ => mul_mem h

theorem prod_mem {s : Finset β} {ξ : β → LineBundle X} {f : β → X → k} (h : ∀ b ∈ s, f b ∈ (ξ b).sec) : (fun p => ∏ b ∈ s, f b p) ∈ (∏ b ∈ s, ξ b).sec := by
  induction s using Finset.cons_induction with
  | empty => exact const_mem 1
  | cons a s n i => simpa using mul_mem (h a (by simp)) (i fun b m => h b (by simp [m]))

theorem pow_mem (h : f ∈ ξ.sec) (n : ℕ) : (fun p => f p ^ n) ∈ (ξ ^ n).sec := by simpa using prod_mem (s := .range n) fun _ _ => h

def Generated (ξ : LineBundle X) : Prop := ∀ p, ∃ f ∈ ξ.sec, f p ≠ 0

theorem Generated.one : (1 : LineBundle X).Generated := fun _ => ⟨_, const_mem 1, one_ne_zero⟩
theorem Generated.mul (h : ξ.Generated) (h' : η.Generated) : (ξ * η).Generated := fun p =>
  let ⟨_, a, n⟩ := h p; let ⟨_, b, m⟩ := h' p; ⟨_, mul_mem a b, mul_ne_zero n m⟩
theorem Generated.pow (h : ξ.Generated) (n : ℕ) : (ξ ^ n).Generated := fun p => let ⟨_, a, z⟩ := h p; ⟨_, pow_mem a n, pow_ne_zero _ z⟩
theorem Generated.eq_of_le (h : ξ.Generated) (l : ξ.sec ≤ η.sec) : ξ = η := ext_at fun p => let ⟨f, a, n⟩ := h p; ⟨f, n, a p, l a p⟩

theorem Generated.mem_of_mul (h : η.Generated) (m : ∀ g ∈ η.sec, (fun p => f p * g p) ∈ (ξ * η).sec) : f ∈ ξ.sec := fun p =>
  let ⟨g, a, n⟩ := h p; (m g a p).of_mul (a p) n

variable [Ground k] [Finite ι] [Finite κ] {u : X → ι → k} {φ : Y → X}

theorem isFrame (h : ∀ i, (u · i) ∈ ξ.sec) (n : ∀ p, u p ≠ 0) : IsFrame u := .of_stalk n fun p =>
  let ⟨c, a, z⟩ := ξ⁻¹.exists_at p; ⟨c, z p, fun i => at_one.1 ((a.mul (h i p)).cast (by simp))⟩

theorem _root_.GaussianFoundations.Points.Construction.IsFrame.exists_lineBundle (h : IsFrame u) : ∃ ξ : LineBundle X, ∀ i, (u · i) ∈ ξ.sec := by
  classical
  choose j n using h.exists_ne
  let c (p q : X) : kˣ := if z : u q (j p) = 0 then 1 else .mk0 _ z
  have s (p i) : Stalks.IsStalkSection (fun p => c p) p (u · i) := ⟨c p, rfl, stalk_congr (h.div_mem (n p) i) <|
    (near_of_mem_stalk (h.div_mem (n p) (j p)) (by simp [n p])).mono fun q z => by simp [c, (div_ne_zero_iff.1 z).1]⟩
  exact ⟨⟨fun p => c p, 1, .one, .mul ⟨ι, ‹_›, fun i q => u q i, fun p => ⟨s p, _, n p⟩⟩ .one⟩, fun i p => s p i⟩

open Classical in
def of (u : X → ι → k) : LineBundle X := if h : IsFrame u then h.exists_lineBundle.choose else 1

theorem _root_.GaussianFoundations.Points.Construction.IsFrame.mem (h : IsFrame u) (i) : (u · i) ∈ (of u).sec := by
  simpa only [of, dite_eq_left h] using h.exists_lineBundle.choose_spec i

theorem _root_.GaussianFoundations.Points.Construction.IsFrame.generated (h : IsFrame u) : (of u).Generated := fun p => let ⟨i, n⟩ := h.exists_ne p; ⟨_, h.mem i, n⟩

theorem of_eq (h : ∀ i, (u · i) ∈ ξ.sec) (n : ∀ p, u p ≠ 0) : of u = ξ := ext_at fun p =>
  let ⟨i, z⟩ := (isFrame h n).exists_ne p; ⟨_, z, (isFrame h n).mem i p, h i p⟩

theorem exists_frames (ξ : LineBundle X) :
    ∃ (ι κ : Type) (_ : Finite ι) (_ : Finite κ) (u : X → ι → k) (v : X → κ → k), IsFrame u ∧ IsFrame v ∧ ξ * of v = of u := by
  obtain ⟨η, g, ι, _, u, h⟩ := ξ.2
  let ζ : LineBundle X := ⟨η, 1, .one, g.mul .one⟩
  obtain ⟨κ, _, v, h'⟩ := id g
  have a (i) : u i ∈ (ξ * ζ).sec := fun p => (h p).1 i
  have b (i) : v i ∈ ζ.sec := fun p => (h' p).1 i
  have n (p) : (u · p) ≠ 0 := Function.ne_iff.2 (h p).2
  have m (p) : (v · p) ≠ 0 := Function.ne_iff.2 (h' p).2
  exact ⟨ι, κ, ‹_›, ‹_›, fun p i => u i p, fun p i => v i p, isFrame a n, isFrame b m, by rw [of_eq a n, of_eq b m]⟩

private def pullStalks (m : Morphism φ) : Stalks X →* Stalks Y := MonoidHom.pi fun p =>
  (QuotientGroup.map (localUnits (φ p)) (localUnits p) (.mk' (fun c q => c (φ q)) fun _ _ => rfl) fun _ h => comp_mem_stalk m h).comp (Pi.evalMonoidHom _ (φ p))

private theorem at_pullStalks (m : Morphism φ) {ξ : Stalks X} {p} (h : ξ.IsStalkSection (φ p) f) : (pullStalks m ξ).IsStalkSection p fun q => f (φ q) :=
  let ⟨c, e, s⟩ := h; ⟨fun q => c (φ q), by simp [pullStalks, e]; rfl, comp_mem_stalk m s⟩

private theorem generated_pullStalks (m : Morphism φ) {ξ : Stalks X} (h : ξ.Generated) : (pullStalks m ξ).Generated :=
  let ⟨ι, i, u, h⟩ := h; ⟨ι, i, fun i q => u i (φ q), fun _ => ⟨fun i => at_pullStalks m ((h _).1 i), (h _).2⟩⟩

@[irreducible] def pull (φ : Y → X) (m : Morphism φ := by fun_prop) : LineBundle X →* LineBundle Y :=
  .mk' (fun ξ => ⟨pullStalks m ξ.1, let ⟨_, a, b⟩ := ξ.2; ⟨_, generated_pullStalks m a, by simpa using generated_pullStalks m b⟩⟩)
    fun ξ η => Subtype.ext (map_mul (pullStalks m) ξ.1 η.1)

theorem IsSectionNear.pull (m : Morphism φ) {p} (h : ξ.IsSectionNear (φ p) f) : (pull φ m ξ).IsSectionNear p fun q => f (φ q) := by unfold LineBundle.pull; exact at_pullStalks m h

theorem comp_mem (h : f ∈ ξ.sec) (φ : Y → X) (m : Morphism φ := by fun_prop) : (fun q => f (φ q)) ∈ (pull φ m ξ).sec := fun _ => (h _).pull m

@[simp] theorem pull_id : pull (fun p : X => p) .id ξ = ξ := ext_at fun p => let ⟨c, a, n⟩ := ξ.exists_at p; ⟨c, n p, a.pull (φ := fun p => p) _, a⟩

@[simp] theorem pull_pull {ψ : Z → Y} (m : Morphism φ) (m' : Morphism ψ) : pull ψ m' (pull φ m ξ) = pull (fun p => φ (ψ p)) (m.comp m') ξ := ext_at fun p =>
  let ⟨_, a, n⟩ := ξ.exists_at (φ (ψ p)); ⟨_, n (φ (ψ p)), (a.pull m).pull m', a.pull (m.comp m')⟩

theorem pull_congr {ψ : Y → X} (m : Morphism φ) (m' : Morphism ψ) (e : ∀ p, φ p = ψ p) : pull φ m ξ = pull ψ m' ξ := by simp only [funext e]

theorem pull_of (h : IsFrame u) (m : Morphism φ) : pull φ m (of u) = of fun p => u (φ p) := (of_eq (fun i => comp_mem (h.mem i) φ) fun _ => h.ne _).symm

theorem Generated.pull (h : ξ.Generated) (φ : Y → X) (m : Morphism φ := by fun_prop) : (pull φ m ξ).Generated := fun p =>
  let ⟨_, a, n⟩ := h (φ p); ⟨_, comp_mem a φ, n⟩

theorem Generated.exists_ne_zero [Finite β] (h : ξ.Generated) (p : β → X) : ∃ f ∈ ξ.sec, ∀ b, f (p b) ≠ 0 := by
  obtain ⟨f, n⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists (fun b => LinearMap.proj (R := k) (p b) ∘ₗ ξ.sec.subtype) fun b =>
    let ⟨f, a, n⟩ := h (p b); ⟨⟨f, a⟩, n⟩
  exact ⟨f, f.2, n⟩

end LineBundle
end GaussianFoundations.Points.Construction
