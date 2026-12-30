import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Koszul.LongExactSequence
import Gln.GaussianModel.Foundations.Ultralimits.SubquotientRank

namespace SteinbergRankThree.Picard.Slices
open GaussianFoundations Lin.Sub

variable {L : Lin} [Ranked L] {α : Type}

theorem exists_quotient_lin [Finite α] {B : L.Sub α} (h : B < ⊤) : ∃ (K : Lin) (_ : Ranked K) (q : (α → L.M) →+ K.M),
    Function.Surjective q ∧ (∀ x, q x = 0 ↔ x ∈ B) ∧ ∃ u > 0, ∀ (ι : Type) [Finite ι] (X : L.Sub (ι × α)), ∃ Y : K.Sub ι,
      (∀ y, y ∈ Y ↔ ∃ x ∈ X, (fun i => q fun a => x (i, a)) = y) ∧ rk Y = u * exc X (B.right ι) := by
  let Q : Subquot L α := ⟨B, ⊤, h⟩
  refine ⟨Q.lin, inferInstance, .mk' (fun x => Q.cls (fun _ => ⟨x, trivial⟩) ()) fun _ _ => rfl, fun y => ?_, fun x => ?_,
    Q.size⁻¹, inv_pos.2 Q.size_pos, fun ι _ X => ⟨Q.induce X, fun y => Q.mem_induce.trans ?_, ?_⟩⟩
  · obtain ⟨t, e⟩ := Q.cls_surjective fun _ : Unit => y
    exact ⟨(t ()).1, congrFun e ()⟩
  · have := Q.cls_eq_zero (t := fun _ : Unit => ⟨x, trivial⟩)
    rwa [funext_iff, mem_right, Unique.forall_iff, Unique.forall_iff] at this
  · exact ⟨fun ⟨t, m, e⟩ => ⟨_, m, e⟩, fun ⟨x, m, e⟩ => ⟨fun i => ⟨fun a => x (i, a), trivial⟩, m, e⟩⟩
  · rw [eq_inv_mul_iff_mul_eq₀ Q.size_pos.ne', Q.rk_induce, excess_eq_rank_sub_rank_inf₂, (inf_eq_left (b := Q.top.right ι)).2 fun _ _ => mem_right.2 fun _ => mem_top]

variable (L α) in
structure Summands where
  K : Lin
  [ranked : Ranked K]
  unit : ℝ
  pos : 0 < unit
  cls : α → L.M →+ K.M
  exists_sub {ι : Type} [Finite ι] (g : ι → α) (X : L.Sub ι) : ∃ Y : K.Sub ι, (∀ y, y ∈ Y ↔ ∃ x ∈ X, (fun i => cls (g i) (x i)) = y) ∧
    ∀ Z : L.Sub ι, (∀ x, x ∈ Z ↔ ∀ i, cls (g i) (x i) = 0) → rk Y = unit * exc X Z
  exists_map {a b} (f : L.Map Unit Unit) : (∀ x, cls a (x ()) = 0 → cls b (f x ()) = 0) →
    ∃ g : K.Map Unit Unit, ∀ x, (g fun i => cls a (x i)) = fun i => cls b (f x i)

attribute [instance] Summands.ranked

theorem exists_summands_of_finite [Finite α] (B : α → L.Sub Unit) {o} (h : B o = ⊥) :
    ∃ Q : Summands L α, ∀ a x, Q.cls a (x ()) = 0 ↔ x ∈ B a := by
  classical
  obtain ⟨K, _, q, s, z, u, p, k⟩ := exists_quotient_lin (B := inter fun a => (B a).comap (.pull fun _ => a)) <| lt_top_iff_ne_top.2 fun e => by
    have : B o = ⊤ := top_unique fun x _ => by simpa using mem_inter.1 (e.ge (mem_top (x := fun _ => x ()))) o
    simpa [h, rk_bot] using congrArg rk this
  simp only [mem_inter, mem_comap, Mat.pull_app] at z
  have t (a) (x : Unit → L.M) : q (Pi.single a (x ())) = 0 ↔ x ∈ B a :=
    (z _).trans ⟨fun m => by simpa using m a, fun m b => by by_cases e : b = a <;> simp [e, m]⟩
  refine ⟨⟨K, u, p, fun a => q.comp (.single (fun _ => L.M) a), fun {ι} _ g X => ?_, fun {a b} f l => ?_⟩, t⟩
  · let m : Mat ι (ι × α) := .of fun x p => if p.2 = g p.1 then x p.1 else 0
    have e (x : ι → L.M) (i a) : m.app x (i, a) = (Pi.single (g i) (x i) : α → L.M) a := by simp [m, Pi.single_apply]
    obtain ⟨Y, v, r⟩ := k ι (X.map m)
    refine ⟨Y, fun y => by simp [v, e], fun Z w => ?_⟩
    have := Graded.rk_inf_preimage (.ofMat m) X ((inter fun a => (B a).comap (.pull fun _ => a)).right ι)
    rw [show Lin.Map.preimage _ _ = Z by ext; simp [w, z, e], Lin.Map.image_ofMat] at this
    rw [r, excess_eq_rank_sub_rank_inf₂ X, this, sub_sub_cancel]
  · let F : L.Map α α := (Lin.Map.ofMat (.of fun x c => if c = b then x () else 0)).comp (f.comp (.ofMat (.pull fun _ => a)))
    have e (x) : F x = Pi.single b (f (fun _ => x a) ()) := by ext; simp [F, Pi.single_apply]
    have c {x y} (h : q x = q y) : q (F x) = q (F y) := by
      rw [← sub_eq_zero, ← map_sub] at h ⊢
      rw [← map_sub, e]
      exact l _ ((t a _).2 ((z _).1 h a))
    obtain ⟨Y, v, -⟩ := k (Unit ⊕ Unit) (Lin.Map.tuple (Sum.elim (fun _ => 1) fun _ => F)).range
    choose r s using s
    refine ⟨⟨fun y _ => q (F (r (y ()))), Y, fun x y => ?_⟩, fun x => funext fun _ => (c (s _)).trans (by simp [e])⟩
    trans ∃ w, q w = x () ∧ q (F w) = y ()
    · simp only [Lin.Sub.Rel, v, Lin.Map.mem_image, mem_top, true_and, exists_exists_eq_and]
      simp [funext_iff, Unique.forall_iff]
    · exact ⟨fun ⟨w, i, j⟩ => funext fun _ => (c ((s _).trans i.symm)).trans j, fun j => ⟨_, s _, congrFun j ()⟩⟩

theorem exists_summands (B : α → L.Sub Unit) {s : Set α} (h : s.Finite) : ∃ Q : Summands L α, ∀ a ∈ s, ∀ x, Q.cls a (x ()) = 0 ↔ x ∈ B a := by
  classical
  have := h.to_subtype
  obtain ⟨Q, e⟩ := exists_summands_of_finite (fun a : Option s => a.elim ⊥ (B ·)) (o := none) rfl
  exact ⟨⟨Q.K, Q.unit, Q.pos, fun a => Q.cls (if m : a ∈ s then some ⟨a, m⟩ else none), fun _ => Q.exists_sub _, Q.exists_map⟩,
    fun a m x => by simp [e, m]⟩

namespace Summands

variable (Q : Summands L α) (a : α) (X : L.Sub Unit)

def down : (Unit → L.M) →+ Unit → Q.K.M := (Q.cls a).compLeft Unit

noncomputable def image : Q.K.Sub Unit := (Q.exists_sub (fun _ => a) X).choose

variable {a X}

theorem mem_image {y} : y ∈ Q.image a X ↔ ∃ x ∈ X, Q.down a x = y := (Q.exists_sub (fun _ => a) X).choose_spec.1 y

theorem image_mono {Y} (l : X ≤ Y) : Q.image a X ≤ Q.image a Y := fun _ m => let ⟨x, m, e⟩ := Q.mem_image.1 m; Q.mem_image.2 ⟨x, l m, e⟩

theorem rk_image {Z : L.Sub Unit} (h : ∀ x, Q.cls a (x ()) = 0 ↔ x ∈ Z) : rk (Q.image a X) = Q.unit * exc X Z :=
  (Q.exists_sub (fun _ => a) X).choose_spec.2 Z fun x => by rw [← h, Unique.forall_iff]

end Summands

end SteinbergRankThree.Picard.Slices
