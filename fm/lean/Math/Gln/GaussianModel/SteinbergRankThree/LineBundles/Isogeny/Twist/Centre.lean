import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.SegreRankOne
namespace SteinbergRankThree.Isogeny
variable {E : Type} {R V G S : Type*} [Ring E] [AddCommGroup V] [Module E V] [AddCommMonoid G] [SetLike S V] {C : Subring E}

def Centre (C : Subring E) : Type := Subring.center C deriving CommRing

namespace Centre

def val : Centre C →+* E := C.subtype.comp (Subring.center C).subtype

def mk (a : E) (m : a ∈ C) (c : ∀ b ∈ C, Commute b a) : Centre C := ⟨⟨a, m⟩, Subring.mem_center_iff.2 fun b => Subtype.ext (c b b.2)⟩

@[simp] theorem val_mk (a : E) (m : a ∈ C) (c) : val (mk a m c) = a := rfl

theorem val_injective : Function.Injective (val (C := C)) := Subtype.val_injective.comp Subtype.val_injective

theorem val_mem (a : Centre C) : val a ∈ C := (Subtype.val a).2

theorem commute (a : Centre C) {b} (m : b ∈ C) : Commute b (val a) := congrArg Subtype.val (Subring.mem_center_iff.1 (Subtype.property a) ⟨b, m⟩)

instance instModule : Module (Centre C) V := .compHom V val

theorem smul_def (a : Centre C) (s : V) : a • s = val a • s := rfl

instance : SMulCommClass (Centre C) C V := ⟨fun a b s => by simp only [smul_def, Subring.smul_def, ← mul_smul, (a.commute b.2).eq]⟩

instance instSMulCommClass [SMul R V] [SMulCommClass E R V] : SMulCommClass (Centre C) R V := ⟨fun a => smul_comm (val a)⟩

def point (Q : Pt E) (m : ∀ a ∈ Q.coords, a ∈ C) (c : ∀ b ∈ C, ∀ a ∈ Q.coords, Commute b a) : Pt (Centre C) :=
  let f (a o) := mk a (m a o) fun b n => c b n a o
  ⟨f _ (.inl rfl), f _ (.inr (.inl rfl)), f _ (.inr (.inr rfl))⟩

variable {Q : Pt (Centre C)} {t : Centre C} {T : G → S} {d : G}

theorem lies (h : (Q.map val).Lies (val t)) : Q.Lies t := val_injective (by simpa [Pt.Lies, map_ofNat] using h)

theorem isPencil {x y : Centre C} (h : IsPencil T (val x) (val y) d d) : IsPencil T x y d d := ⟨h.1, h.2, h.3, h.4, h.5⟩

theorem isPoint (h : IsPoint T (val t) (Q.map val) d) : IsPoint T t Q d := ⟨lies h.1, isPencil h.2, h.3⟩

end Centre
end SteinbergRankThree.Isogeny
