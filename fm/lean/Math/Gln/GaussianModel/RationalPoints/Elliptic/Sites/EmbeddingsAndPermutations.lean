import Gln.GaussianModel.RationalPoints.Elliptic.Sites.Independence

noncomputable section
namespace GaussianFoundations.Points
open Lin.Sub Variety
variable {k : Type} [Field k] [Ground k] {ι σ X : Type} [Finite ι] [Variety k X] {L L' L'' : Lin} [Module k L.M] [Linear k L]
  [Module k L'.M] [Linear k L'] {E : M k → Submodule k (ι → k)} {K : Class L}

namespace Point

def push (P : Point k L) (φ : PHom K L') : Point k L' := ofLine k (φ (P line))
def hom (P : Point k L) (φ : Hom L L') : Point k L' := P.push (φ.toPHom ⊤)

section
variable (φ : PHom K L') [s : φ.KeepsScalars k] {P Q : Point k L}

theorem toL_push (h : K (P line)) : (P.push φ).toL = P.toL.push φ (toL_in h) := by
  rw [push, ofLine, LPoint.toL_toPoint]; exact LPoint.ofLines_eq (by simp) fun _ => rfl

theorem push_apply (h : K (P line)) : P.push φ E = φ (P E) := congrArg (· E) (toL_push φ h)

theorem _root_.GaussianFoundations.Points.LPoint.push_point (R : LPoint X L) [R.Full] (h : R.In K) {ψ : X → M k} (m : Morphism ψ := by fun_prop) :
    (R.point ψ).push φ = (R.push φ h).point ψ := by
  have := s.hasScalars
  exact ext (by rw [push_apply φ (h.point ..), LPoint.point_line _, LPoint.point_line _]; rfl)

theorem push_smul (h : K (P line)) (a : GaussianInt) : (a • P).push φ = a • P.push φ := by
  rw [smul_def, smul_def, toL_push φ h, LPoint.push_point φ _ (toL_in h)]

theorem push_nsmul (h : K (P line)) (a : ℕ) : (a • P).push φ = a • P.push φ := by simp only [← natCast_smul, push_smul φ h]
theorem push_neg (h : K (P line)) : (-P).push φ = -P.push φ := by simp only [← Point.neg_one_smul, push_smul φ h]

@[simp] theorem push_zero : (0 : Point k L).push φ = 0 := by
  have := s.hasScalars
  simpa using push_smul φ (P := (0 : Point k L)) zero_mem 0

section
variable [Finite σ] {P : σ → Point k L} (h : Joint P) (m : ∀ j, K (P j line))

theorem Joint.push_eq : (fun j => (P j).push φ) = fun j => ((pi P).push φ (h.pi_in m)).point (· j) :=
  funext fun j => by rw [← LPoint.push_point φ _ _, h j]

include h m in
protected theorem Joint.push : Joint fun j => (P j).push φ := h.push_eq φ m ▸ LPoint.joint_point _ (by fun_prop)

theorem Joint.pi_push : pi (fun j => (P j).push φ) = (pi P).push φ (h.pi_in m) := by
  rw [h.push_eq φ m, LPoint.pi_point _ (by fun_prop)]; exact LPoint.map_id _

end

theorem Joint.push_comb [Fintype σ] {P : σ → Point k L} (h : Joint P) (m : ∀ j, K (P j line)) (a) :
    (comb a P).push φ = comb a fun j => (P j).push φ := by rw [comb, comb, h.pi_push φ m, LPoint.push_point φ _ (h.pi_in m)]

theorem Joint.push_pair (h : Joint ![P, Q]) (p : K (P line)) (q : K (Q line)) : Joint ![P.push φ, Q.push φ] := by
  convert h.push φ (by simp [Fin.forall_fin_two, p, q]) using 1
  funext j; fin_cases j <;> rfl

theorem Joint.push_add (h : Joint ![P, Q]) (p : K (P line)) (q : K (Q line)) : (P + Q).push φ = P.push φ + Q.push φ := by
  have e := (h.push_pair φ p q).comb_pair 1 1
  have e' := h.push_comb φ (by simp [Fin.forall_fin_two, p, q]) ![1, 1]
  simp only [h.comb_pair, one_smul] at e e'
  rw [e', ← e]; congr; funext j; fin_cases j <;> rfl

end

section
variable (φ : Hom L L') [φ.KeepsScalars k] {P Q : Point k L}

@[simp] theorem toL_hom : (P.hom φ).toL = P.toL.hom φ := toL_push (φ.toPHom ⊤) trivial
@[simp] theorem hom_apply : P.hom φ E = φ (P E) := push_apply (φ.toPHom ⊤) trivial

theorem _root_.GaussianFoundations.Points.LPoint.hom_point (R : LPoint X L) [R.Full] {ψ : X → M k} (m : Morphism ψ := by fun_prop) :
    (R.point ψ).hom φ = (R.hom φ).point ψ := R.push_point _ _

theorem hom_smul (a : GaussianInt) : (a • P).hom φ = a • P.hom φ := push_smul (φ.toPHom ⊤) trivial a
theorem hom_nsmul (a : ℕ) : (a • P).hom φ = a • P.hom φ := push_nsmul (φ.toPHom ⊤) trivial a
theorem hom_neg : (-P).hom φ = -P.hom φ := push_neg (φ.toPHom ⊤) trivial
@[simp] theorem hom_zero : (0 : Point k L).hom φ = 0 := push_zero _
protected theorem Joint.hom [Finite σ] {P : σ → Point k L} (h : Joint P) : Joint fun j => (P j).hom φ := h.push (φ.toPHom ⊤) fun _ => trivial
theorem Joint.pi_hom [Finite σ] {P : σ → Point k L} (h : Joint P) : pi (fun j => (P j).hom φ) = (pi P).hom φ := h.pi_push (φ.toPHom ⊤) fun _ => trivial
theorem Joint.hom_comb [Fintype σ] {P : σ → Point k L} (h : Joint P) (a) : (comb a P).hom φ = comb a fun j => (P j).hom φ :=
  h.push_comb (φ.toPHom ⊤) (fun _ => trivial) a
theorem Joint.hom_pair (h : Joint ![P, Q]) : Joint ![P.hom φ, Q.hom φ] := h.push_pair (φ.toPHom ⊤) trivial trivial
theorem Joint.hom_add (h : Joint ![P, Q]) : (P + Q).hom φ = P.hom φ + Q.hom φ := h.push_add (φ.toPHom ⊤) trivial trivial

end

variable [Sited L] (P : Point k L) (g g' : Equiv.Perm Site)

abbrev copy : Point k L := P.hom (perm g).toHom

variable [Siteless k L]

@[simp] theorem copy_one : P.copy 1 = P := ext (by simp)
theorem copy_mul : P.copy (g * g') = (P.copy g').copy g := ext (by simp [perm_mul])

theorem exists_on_distinct_sites [Countable σ] (P : σ → Point k L) {A : Set Site} (c : A.Countable) :
    ∃ g : σ → Equiv.Perm Site, OnDistinctSites (fun j => (P j).copy (g j)) ∧ ∀ j, On Aᶜ ((P j).copy (g j) line) := by
  obtain ⟨T, t, o⟩ := exists_on_family fun j => P j line
  obtain ⟨g, h, d⟩ := exists_copies σ Set.countable_empty t c (by simp)
  exact ⟨g, fun j l n => by simpa using On.indep (On.image (o j) _) (On.image (o l) _) (h.pairwise n),
    fun j => by simpa using On.compl (On.image (o j) _) (d j)⟩

variable {P} in
protected theorem OnDistinctSites.copy {P : σ → Point k L} (h : OnDistinctSites P) : OnDistinctSites fun j => (P j).copy g := fun _ _ n => by simpa using (h n).perm g

end Point
end GaussianFoundations.Points
