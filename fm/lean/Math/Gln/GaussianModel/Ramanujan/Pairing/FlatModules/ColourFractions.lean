import Gln.GaussianModel.Ramanujan.Pairing.TorAcyclic
import Gln.GaussianModel.Ramanujan.Laminations.Operators.Defs
import Gln.GaussianModel.Ramanujan.Laminations.Germs.Restriction

noncomputable section
namespace RamanujanBound
open Variety Covering

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {k : Type} [Field k] {X Y : Variety k}

theorem Axes.Base.vanishes [Algebra X.A B] (β : 𝔸.Base X) {J : Ideal X.A} {b : B}
    (h : Submodule.Quotient.mk b ∈ X.torsion (B ⧸ (J • ⊤ : Submodule X.A B))) : 𝔸.Vanishes J b := fun i =>
  let I : Ideal B := { (J • ⊤ : Submodule X.A B) with smul_mem' c _ m := Submodule.smul_top_le_comap_smul_top J (LinearMap.mulLeft X.A c) m }
  (β.irrelevant (t := Submodule.Quotient.mk (p := I) b) (fun a m => (h a m).imp fun n z =>
    (Submodule.Quotient.mk_eq_zero I (x := a ^ n • b)).2 ((Submodule.Quotient.mk_eq_zero (J • ⊤ : Submodule X.A B)).1 z)) i).imp
    fun _ => (Submodule.Quotient.mk_eq_zero I).1

namespace Variety.Covering.Operators

variable {Γ Ω : Type} [Group Γ] {C : X.Covering Γ} [MeasurableSpace Ω] {𝒞 : Colours Ω} [MulAction Γ Ω] [𝒞.Invariant Γ] (O : C.Operators 𝒞)
  {T T' : C.Piece} {J J' : Ideal X.A} {c : 𝒞} {s t : X.Form}

structure Rep (T : C.Piece) (J : Ideal X.A) (c : 𝒞) (s : X.Form) (z : O.B) : Prop where
  mem : z ∈ O.deg s.deg
  vanish : s.val • O.colour c - C.toGerms z ∈ C.vanish _ T J

variable {O} in
theorem Rep.mono {z} (h : O.Rep T J c s z) (l : T' ≤ T) (l' : J ≤ J') : O.Rep T' J' c s z := ⟨h.mem, vanish_mono l l' h.vanish⟩

variable {O} in
theorem rep_smul {z} (γ : Γ) : O.Rep (γ • T) J (γ • c) s z ↔ O.Rep T J c s z := by
  have e := shift_mem_vanish (δ := γ) (φ := s.val • O.colour (γ • c) - C.toGerms z) (T := T) (J := J)
  rw [map_sub, map_smul, O.colour_shift, shift_toGerms] at e
  exact ⟨fun h => ⟨h.mem, e.2 h.vanish⟩, fun h => ⟨h.mem, e.1 h.vanish⟩⟩

variable [IsNoetherianRing X.A] [X.Homog J]

theorem exists_Rep (base : X.zeros J ⊆ T.base) (c) (y : X.Point) : ∃ s z, s.val ∉ y.ideal ∧ O.Rep T J c s z :=
  let ⟨s, n, z, m, v⟩ := exists_numerator_at (M := O.mod) O.flat base (O.colour_mem c) y
  ⟨s, z, n, zero_add s.deg ▸ m, v⟩

variable {O} in
theorem Rep.agree (base : X.zeros J ⊆ T.base) {z w} (h : O.Rep T J c s z) (h' : O.Rep T J c t w) :
    Submodule.Quotient.mk (t.val • z - s.val • w) ∈ X.torsion (O.B ⧸ (J • ⊤ : Submodule X.A O.B)) := by
  refine (toGerms_mem_vanish_iff base).1 ?_
  convert sub_mem (Submodule.smul_mem _ s.val h'.vanish) (Submodule.smul_mem _ t.val h.vanish) using 1
  rw [map_sub, map_smul, map_smul]; module

variable {O} in
theorem Rep.vanishes [Algebra Y.A B] (β : 𝔸.Base Y) {f : Map Y X} (ψ : O.B →ₛₗ[f.ring] B) {I : Ideal Y.A} (le : J.map f.ring ≤ I)
    (base : X.zeros J ⊆ T.base) {z w} (h : O.Rep T J c s z) (h' : O.Rep T J c t w) : 𝔸.Vanishes I (f.ring t.val • ψ z - f.ring s.val • ψ w) := by
  rw [← ψ.map_smulₛₗ, ← ψ.map_smulₛₗ, ← map_sub]
  let φ := (J • ⊤ : Submodule X.A O.B).mapQ (I • ⊤) ψ <| Submodule.smul_le.2 fun a m b _ => by
    rw [Submodule.mem_comap, ψ.map_smulₛₗ]; exact Submodule.smul_mem_smul (le (Ideal.mem_map_of_mem _ m)) trivial
  refine β.vanishes (mem_torsion_iff_radical.2 (f.irr_le.trans (Ideal.radical_le_radical_iff.2 (Ideal.map_le_iff_le_comap.2 fun a m => ?_))))
  obtain ⟨n, e⟩ := h.agree base h' a m
  exact ⟨n, map_pow f.ring a n ▸ (φ.map_smulₛₗ ..).symm.trans ((congrArg φ e).trans φ.map_zero)⟩

def pieceColourSections [Algebra Y.A B] (β : 𝔸.Base Y) {f : Map Y X} (ψ : O.B →ₛₗ[f.ring] B) (mem : ∀ g, ∀ z ∈ O.deg g, ψ z ∈ 𝒜 (β.deg (f.deg g))) {I : Ideal Y.A}
    (le : J.map f.ring ≤ I) (base : X.zeros J ⊆ T.base) : β.ColourSections I 𝒞 where
  Rep c t a := ∃ s z, O.Rep T J c s z ∧ f.form s = t ∧ ψ z = a
  mem := by rintro c _ _ ⟨s, z, h, rfl, rfl⟩; exact mem _ _ h.mem
  exists_rep c y := let ⟨s, z, n, h⟩ := O.exists_Rep base c (f.pt y); ⟨f.form s, _, mt (f.mem_pt s.mem).2 n, s, z, h, rfl, rfl⟩
  agree := by rintro c _ _ _ _ ⟨s, z, h, rfl, rfl⟩ ⟨t, w, h', rfl, rfl⟩; exact h.vanishes β ψ le base h'

end Variety.Covering.Operators
end RamanujanBound
