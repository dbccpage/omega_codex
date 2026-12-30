import Gln.GaussianModel.RationalPoints.Elliptic.Sites.Sums

noncomputable section
namespace GaussianFoundations.Points
open Lin.Sub Variety
variable {k : Type} [Field k] [Ground k] {ι σ τ X : Type} [Finite ι] [Finite σ] [Variety k X]
  {L : Lin} [Module k L.M] [Linear k L] {E : M k → Submodule k (ι → k)} {K : Class L} [K.HasScalars k]

theorem Subbundle.nonempty_presentation (h : Subbundle E) : Nonempty (Presentation E) :=
  let ⟨e⟩ := (h.comp fun p : M k × M k => p.1 + p.2).nonempty_pres
  ⟨⟨e.ι, e.κ, e.E₁, e.E₂, e.f, isBundle_iff.2 h, isBundle_iff.2 e.bundle₁, isBundle_iff.2 e.bundle₂, e.mem⟩⟩

instance : Nonempty (Presentation (line (k := k))) := Subbundle.line.nonempty_presentation

abbrev Presentation.toPres (e : Presentation E) : Pres fun p : M k × M k => E (p.1 + p.2) :=
  ⟨e.ι, e.κ, e.E₁, e.E₂, e.f, isBundle_iff.1 e.bundle₁, isBundle_iff.1 e.bundle₂, e.mem⟩

theorem LPoint.joint_pair (R : LPoint X L) [R.Full] {φ ψ : X → M k} (m : Morphism φ := by fun_prop) (n : Morphism ψ := by fun_prop) :
    Point.Joint ![R.point φ, R.point ψ] := by
  convert R.joint_point (φ := ![φ, ψ]) (by simp [Fin.forall_fin_two, m, n]) using 1
  funext j; fin_cases j <;> rfl

macro "to_point" : tactic => `(tactic| simp (disch := (show Morphism _; fun_prop)) only
  [LPoint.add_point, LPoint.sub_point, LPoint.neg_point, LPoint.smul_point, LPoint.nsmul_point, LPoint.zsmul_point])

namespace Point

namespace Joint
variable {P Q S : Point k L} (h : Joint ![P, Q])
include h

theorem exists_pair : ∃ (R : LPoint (M k × M k) L) (_ : R.Full), P = R.point (·.1) ∧ Q = R.point (·.2) :=
  ⟨(pi ![P, Q]).map fun p => (p 0, p 1), inferInstance, by rw [LPoint.point_map _ _]; exact (h 0).symm, by rw [LPoint.point_map _ _]; exact (h 1).symm⟩

theorem symm : Joint ![Q, P] := by obtain ⟨R, _, rfl, rfl⟩ := h.exists_pair; exact R.joint_pair

theorem smul (a b : GaussianInt) : Joint ![a • P, b • Q] := by
  obtain ⟨R, _, rfl, rfl⟩ := h.exists_pair; rw [R.smul_point a, R.smul_point b]; exact R.joint_pair

theorem neg : Joint ![P, -Q] := by simpa [Point.neg_one_smul] using h.smul 1 (-1)

protected theorem add_comm : P + Q = Q + P := by obtain ⟨R, _, rfl, rfl⟩ := h.exists_pair; to_point; simp only [add_comm]

protected theorem smul_add (a : GaussianInt) : a • (P + Q) = a • P + a • Q := by
  obtain ⟨R, _, rfl, rfl⟩ := h.exists_pair; to_point; simp only [smul_add]

protected theorem nsmul_add (a : ℕ) : a • (P + Q) = a • P + a • Q := by simp only [← natCast_smul, h.smul_add]

theorem comb_pair (a b : GaussianInt) : comb ![a, b] ![P, Q] = a • P + b • Q := by
  rw [show ![a, b] = Pi.single 0 a + Pi.single 1 b by funext j; fin_cases j <;> simp, comb_add, h.comb_single, h.comb_single]; rfl

theorem add_apply (e : Presentation E) : (P + Q) E = ((P e.E₁).left e.κ ⊔ (Q e.E₂).right e.ι).scalarComap e.f := by
  obtain ⟨R, _, rfl, rfl⟩ := h.exists_pair
  have b := isBundle_iff.1 e.bundle
  rw [R.add_point, R.point_apply b, R.point_apply e.toPres.bundle₁, R.point_apply e.toPres.bundle₂]
  exact R.pres_eq (.fst .id) (.snd .id) (b.comp _) e.toPres

theorem add_mem (p : K (P line)) (q : K (Q line)) : K ((P + Q) E) :=
  mem (h.add_apply (E := line) (Classical.arbitrary _) ▸ K.kcomap (K.sup (K.left (mem p _)) (K.right (mem q _)))) E

end Joint

theorem Joint.pair {P : σ → Point k L} (h : Joint P) (j l) : Joint ![P j, P l] := by obtain ⟨R, _, rfl⟩ := h.exists; exact R.joint_pair

protected theorem Joint.add_assoc {P : σ → Point k L} (h : Joint P) (j l m) : P j + P l + P m = P j + (P l + P m) := by
  obtain ⟨R, _, rfl⟩ := h.exists; to_point; simp only [add_assoc]

theorem Joint.smul_each {P : σ → Point k L} (h : Joint P) (a : σ → GaussianInt) : Joint fun j => a j • P j := by
  obtain ⟨R, _, rfl⟩ := h.exists; to_point; exact R.joint_point fun _ => by fun_prop

theorem Joint.pi_smul {P : σ → Point k L} (h : Joint P) (a : σ → GaussianInt) : pi (fun j => a j • P j) = (pi P).map fun p j => a j • p j := by
  rw [← (pi P).pi_point (φ := fun j p => a j • p j) (by fun_prop)]; congr; funext j; rw [← h j, LPoint.smul_point _ _]

theorem Joint.pi_nsmul {P : σ → Point k L} (h : Joint P) (a : ℕ) : pi (fun j => a • P j) = (pi P).map fun p j => a • p j := by
  simpa only [natCast_smul, Nat.cast_smul_eq_nsmul] using h.pi_smul fun _ => a

section
variable {σ : Type} [Fintype σ] {P : σ → Point k L} (h : Joint P)
include h

theorem Joint.comb_smul (a b : σ → GaussianInt) : comb a (fun j => b j • P j) = comb (a * b) P := by
  rw [comb, h.pi_smul, LPoint.point_map _ _, comb]; congr; funext p; simp [M.row, mul_smul]

theorem Joint.comb_nsmul (a : σ → GaussianInt) (n : ℕ) : comb a (fun j => n • P j) = n • comb a P := by
  simp only [← natCast_smul, h.comb_smul, ← Point.comb_smul]; congr 1; funext; simp [mul_comm]

theorem Joint.comb_mem (m : ∀ j, K (P j line)) (a) : K (comb a P E) := (h.pi_in m).point _ E

end

@[simp] protected theorem add_zero (P : Point k L) : P + 0 = P := by simpa using P.toL.add_point .id (.const 0)
@[simp] protected theorem zero_add (P : Point k L) : 0 + P = P := by simpa using P.toL.add_point (.const 0) .id
theorem zero_mem : K ((0 : Point k L) E) := (LPoint.const_in 0).mem E

theorem isTurn_iff {P Q : Point k L} : P.IsTurn Q ↔ Q = (⟨0, 1⟩ : GaussianInt) • P := by
  let D : Matrix (Fin 4) (Fin 4) k := .diagonal ![1, -1, 1, Ground.i]
  have d {V : Type} [AddCommGroup V] [Module k V] (v : Fin 4 → V) : act D v = ![v 0, -v 1, v 2, (Ground.i : k) • v 3] := by
    ext i; fin_cases i <;> simp [D]
  have t : P.IsTurn ((⟨0, 1⟩ : GaussianInt) • P) := fun v => by
    have := P.toL.comap_eq D (Subbundle.line.comp fun p : M k => M.turn p) .line fun p v => d v ▸ M.mem_line_turn
    simpa [smul_apply, M.i_smul, d] using SetLike.ext_iff.1 this v
  refine ⟨fun h => ext (Lin.Sub.ext fun v => ?_), fun e => e ▸ t⟩
  have e : act D ![v 0, -v 1, v 2, -(Ground.i : k) • v 3] = v := by ext i; fin_cases i <;> simp [d, smul_smul, ← sq, Ground.i_sq]
  rw [← e, d]; exact (h _).symm.trans (t _)

theorem isTurn_smul (P : Point k L) : P.IsTurn ((⟨0, 1⟩ : GaussianInt) • P) := isTurn_iff.2 rfl

def OnDistinctSites [Sited L] {σ : Type} (P : σ → Point k L) : Prop := Pairwise fun j l => Indep (P j line) (P l line)

variable [Tensor L] [Siteless k L] {P Q R : Point k L}

omit [Ground k] [Linear k L] [Siteless k L] in
@[simp] theorem on_distinct_sites_pair : OnDistinctSites ![P, Q] ↔ Indep (P line) (Q line) := by simpa [OnDistinctSites, Pairwise, Fin.forall_fin_two] using Indep.symm

theorem indep {κ : Type} [Finite κ] (h : Indep (P line) (Q line)) (E : M k → Submodule k (ι → k)) (F : M k → Submodule k (κ → k)) : Indep (P E) (Q F) :=
  LPoint.Separate.of_lines (P := P.toL) (Q := Q.toL) (fun _ _ => h) E F

theorem OnDistinctSites.joint {P : σ → Point k L} (h : OnDistinctSites P) : Joint P := by
  classical
  have := Fintype.ofFinite σ
  have a (s : Finset σ) : ∃ (R : LPoint (σ → M k) L) (_ : R.Full), ∀ j, R.point (· j) = if j ∈ s then P j else 0 := by
    induction s using Finset.induction with
    | empty => exact ⟨(0 : Point k L).toL.map fun _ => 0, inferInstance, fun j => by rw [LPoint.point_map _ _]; simp⟩
    | insert l s n ih =>
      obtain ⟨R, _, e⟩ := ih
      have c : R.Commute (P l).toL := LPoint.Separate.commute <| .of_lines fun (j : σ) _ => by
        change Indep (R fun p => line (p j)) (P l line)
        rw [← R.point_line, e]; split_ifs with m
        exacts [h (ne_of_mem_of_not_mem m n), zero_mem (K := Apart _)]
      have m : Morphism fun (p : (σ → M k) × M k) j => if j = l then p.2 else p.1 j := .pi fun j => by split <;> fun_prop
      refine ⟨(R.prod (P l).toL).map _ m, inferInstance, fun j => ext ?_⟩
      rw [LPoint.point_map _ _]
      by_cases q : j = l <;> simp only [q, Finset.mem_insert, true_or, false_or, ite_true, ite_false, ← e] <;> rw [LPoint.point_line _]
      · simp [c.prod_snd .line]
      · rw [c.prod_fst (Subbundle.line.comp (· j)), R.point_line]; simp
  obtain ⟨R, _, e⟩ := a .univ
  simpa [e] using R.joint_point (φ := fun j p => p j) fun _ => by fun_prop

theorem joint_of_indep (h : Indep (P line) (Q line)) : Joint ![P, Q] := (on_distinct_sites_pair.2 h).joint

theorem isSum_add (h : Indep (P line) (Q line)) : P.IsSum Q (P + Q) := ⟨h, fun e x => by rw [(joint_of_indep h).add_apply e, mem_mixed_iff_sup]; rfl⟩

theorem isSum_iff : P.IsSum Q R ↔ Indep (P line) (Q line) ∧ R = P + Q :=
  ⟨fun h => ⟨h.indep, ext (Lin.Sub.ext fun x => (h.mem (Classical.arbitrary _) x).trans ((isSum_add h.indep).mem _ x).symm)⟩, fun h => h.2 ▸ isSum_add h.1⟩

theorem separate_pi [Finite τ] {P : σ → Point k L} {Q : τ → Point k L} (p : Joint P) (q : Joint Q) (h : ∀ j l, Indep (P j line) (Q l line)) :
    (pi P).Separate (pi Q) := .of_lines (by rwa [p.lines, q.lines])

end Point
end GaussianFoundations.Points
