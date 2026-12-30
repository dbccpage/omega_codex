import Gln.Reciprocity.FontaineMazur.Local.Lattice.BarycentreLaws
import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.SubgroupNoise

noncomputable section

open Real CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Local.Lattice

def whitehead {A : Type} [AddCommGroup A] (θ θ' : A → A) : Equiv.Perm (A × A) :=
  .prodComm A A * shearBy θ * .prodComm A A * shearBy (fun a => -θ' a) * .prodComm A A * shearBy θ

variable {I J : Type} {S : Scale I} {S' : Scale J} {P : Points} {A V : I → Type} [∀ i, AddCommGroup (A i)] {θ θ' : ∀ i, A i → A i}

theorem exists_short_bound {f : (Σ i, V i) → ℝ} (h : (S.comap Sigma.fst).Short f) : ∃ e, S.Short e ∧ (∀ i, 0 ≤ e i) ∧ ∀ i k, f ⟨i, k⟩ ≤ e i :=
  let ⟨_, small, le⟩ := h; ⟨_, small.short_sqrt, fun _ => sqrt_nonneg _, fun i k => le_sqrt_of_sq_le (le ⟨i, k⟩)⟩

variable (S θ θ') in
structure Inverse : Prop where
  fst : S.IsAlmostHom θ
  snd : S.IsAlmostHom θ'
  left : S.Close (fun i a => θ' i (θ i a)) fun _ a => a
  right : S.Close (fun i a => θ i (θ' i a)) fun _ a => a

theorem Inverse.comap (h : Inverse S θ θ') (p : J → I) : Inverse (S.comap p) (fun j => θ (p j)) fun j => θ' (p j) :=
  ⟨h.fst.comap p, h.snd.comap p, h.left.comap p, h.right.comap p⟩

theorem Inverse.close (h : Inverse S θ θ') : S.Close (fun i a => whitehead (θ i) (θ' i) a) fun i a => (θ i a.1, -θ' i a.2) := by
  have one : S.Close (fun i (a : A i × A i) => a.1 + -θ' i (a.2 + θ i a.1)) fun i a => -θ' i a.2 :=
    ((h.snd.map_add (fun i (a : A i × A i) => a.2) fun i a => θ i a.1).add (h.left.comp fun _ a => a.1)).neg.of_sub fun _ _ => by abel
  have two : S.Close (fun i (a : A i × A i) => a.2 + θ i a.1 + θ i (a.1 + -θ' i (a.2 + θ i a.1))) fun i a => θ i a.1 :=
    (((h.fst.close one).trans (h.fst.map_neg _)).trans (h.right.comp fun i (a : A i × A i) => a.2).neg).of_sub fun _ _ => by abel
  exact two.prod one

theorem Inverse.isAlmostHom (h : Inverse S θ θ') : S.IsAlmostHom fun i => whitehead (θ i) (θ' i) :=
  (h.fst.prodMap h.snd.neg).congr h.close.symm

theorem Inverse.close_symm (h : Inverse S θ θ') : S.Close (fun i a => (whitehead (θ i) (θ' i)).symm a) fun i a => (θ' i a.1, -θ i a.2) := by
  have := (h.close.comp fun i (a : A i × A i) => (θ' i a.1, -θ i a.2)).trans ((h.right.comp fun i (a : A i × A i) => a.1).prod
    ((h.snd.map_neg _).trans (h.left.comp fun i (a : A i × A i) => a.2).neg).neg)
  simpa using (h.isAlmostHom.symm.close this).symm

variable [∀ i, Finite (A i)] {x x' y y' : ∀ i, P.Point (A i)} {K K' : ∀ i, Set (A i)}

variable (S P θ θ') in
structure Carries (x x' : ∀ i, P.Point (A i)) : Prop where
  short : S.Short fun i => dist (P.relabel (whitehead (θ i) (θ' i)) (P.sum (x i) 0)) (P.sum (x' i) 0)

theorem Inverse.short_sum (h : Inverse S θ θ') (r : S.Represents (P := fun _ => P) x K) (r' : S.Represents (P := fun _ => P) x' K')
    (m : S.Maps θ K K') (m' : S.Maps θ' K' K) {L} (k : S.Represents (P := fun _ => P) y L) (all : ∀ φ : ∀ i, A i → A i, S.Maps φ L L) :
    S.Short fun i => dist (P.relabel (whitehead (θ i) (θ' i)) (P.sum (x i) (y i))) (P.sum (x' i) (y i)) := by
  refine ((r.sum k).relabel h.isAlmostHom (maps_of_within fun _ f w => ?_) (maps_of_within fun _ f w => ?_)).short (r'.sum k)
  · exact (h.close.comp f).within (within_prod.2 ⟨m.within h.fst (within_prod.1 w).1, (all fun i a => -θ' i a).within h.snd.neg (within_prod.1 w).2⟩)
  · exact (h.close_symm.comp f).within (within_prod.2 ⟨m'.within h.snd (within_prod.1 w).1, (all fun i a => -θ i a).within h.fst.neg (within_prod.1 w).2⟩)

theorem Inverse.carries (h : Inverse S θ θ') (r : S.Represents (P := fun _ => P) x K) (r' : S.Represents (P := fun _ => P) x' K')
    (m : S.Maps θ K K') (m' : S.Maps θ' K' K) : Carries S P θ θ' x x' :=
  ⟨h.short_sum r r' m m' represents_zero fun _ => isApprox_zero.maps_zero⟩

theorem Inverse.carries_whole (h : Inverse S θ θ') : Carries S P θ θ' (fun _ => P.whole _) fun _ => P.whole _ := by
  refine ⟨(h.short_sum (P := P) represents_zero represents_zero isApprox_zero.maps_zero isApprox_zero.maps_zero represents_neg
    fun _ => maps_univ).of_dist_le fun i => ?_⟩
  have : P.sum (P.whole (A i)) 0 = P.sum 0 (P.neg (A i)) ∔ P.whole _ := by
    rw [← P.sum_whole, P.sum_coneAdd_sum, P.neg_coneAdd_whole]; simp
  rw [this, P.relabel_coneAdd, P.relabel_whole, P.dist_coneAdd_whole]

theorem carries_zero : Carries S P θ θ' (fun _ => 0) fun _ => 0 := ⟨short_of_eq fun _ => by rw [P.sum_zero, P.relabel_zero]⟩

namespace Carries

variable (h : Carries S P θ θ' x x')
include h

theorem coneAdd (k : Carries S P θ θ' y y') : Carries S P θ θ' (fun i => x i ∔ y i) fun i => x' i ∔ y' i := by
  refine ⟨(h.short.add k.short).of_dist_le fun i => ?_⟩
  have e (a b : P.Point (A i)) : P.sum (a ∔ b) (0 : P.Point (A i)) = P.sum a 0 ∔ P.sum b 0 := by rw [P.sum_coneAdd_sum]; simp
  rw [e, e, P.relabel_coneAdd]; exact dist_coneAdd_coneAdd_le ..

theorem smul (c : ℝ≥0) : Carries S P θ θ' (fun i => c • x i) fun i => c • x' i := by
  refine ⟨(h.short.const_mul c).of_dist_le fun i => ?_⟩
  have e (a : P.Point (A i)) : P.sum (c • a) (0 : P.Point (A i)) = c • P.sum a 0 := by rw [P.smul_sum]; simp
  rw [e, e, P.relabel_smul, EuclideanCone.dist_smul_smul]

theorem datum (k : Inverse S θ θ') (s : ℕ) : ∀ kind, Carries S P θ θ' (fun i => datum P s kind (x i)) fun i => datum P s kind (x' i)
  | true => h.smul _
  | false => ((h.coneAdd k.carries_whole).smul _).coneAdd (k.carries represents_neg represents_neg maps_univ maps_univ)

theorem near (a : S.Short fun i => dist (y i) (x i)) (b : S.Short fun i => dist (y' i) (x' i)) : Carries S P θ θ' y y' :=
  ⟨Short.dist_trans (by simpa only [P.dist_relabel, P.dist_sum_left] using a)
    (h.short.dist_trans (by simpa only [P.dist_sum_left] using b.dist_symm))⟩

theorem short_dist (k : Carries S P θ θ' y y') (s : S.Short fun i => dist (x' i) (y' i)) : S.Short fun i => dist (x i) (y i) := by
  simpa only [P.dist_relabel, P.dist_sum_left] using
    h.short.dist_trans (Short.dist_trans (by simpa only [P.dist_sum_left] using s) k.short.dist_symm)

theorem small_pair (k : Carries S P θ θ' y y') (β : I → P.Pairing) (hx : S.Bounded fun i => ‖x' i‖ ^ 2) (hy : S.Bounded fun i => ‖y i‖ ^ 2) :
    S.Small fun i => |(β i).pair (x i) (y i) - (β i).pair (x' i) (y' i)| := by
  refine ((h.short.mul hy).add (k.short.mul hx)).mono fun i => ?_
  have a := (β i).abs_pair_sub_le_left (P.relabel (whitehead (θ i) (θ' i)) (P.sum (x i) 0)) (P.sum (x' i) 0) (P.relabel (whitehead (θ i) (θ' i)) (P.sum (y i) 0))
  have b := (β i).abs_pair_sub_le_right (P.sum (x' i) 0) (P.relabel (whitehead (θ i) (θ' i)) (P.sum (y i) 0)) (P.sum (y' i) 0)
  simp only [(β i).pair_relabel, (β i).pair_sum, (β i).pair_zero, add_zero, P.norm_relabel, P.norm_sum_zero] at a b
  rw [abs_le] at *
  constructor <;> linarith

end Carries

theorem Carries.bary {Λ : DepthSpace} {G : Ground Λ} [Registers G] [∀ i, Fintype (V i)] {z z' : ∀ i, V i → G.points.Point (A i)}
    (h : Carries (S.comap Sigma.fst) G.points (fun j : Σ i, V i => θ j.1) (fun j => θ' j.1) (fun j => z j.1 j.2) fun j => z' j.1 j.2)
    {d : ∀ i, V i → Λ} (apart : ∀ i, Depth.Apart Finset.univ (d i)) :
    Carries S G.points θ θ' (fun i => bary (apart i) (z i)) fun i => bary (apart i) (z' i) := by
  obtain ⟨e, short, pos, le⟩ := exists_short_bound h.short
  refine ⟨short.of_dist_le fun i => ?_⟩
  rw [← bary_zero (apart i), sum_bary, sum_bary, relabel_bary]
  exact dist_bary_le _ (pos i) (le i)

end FontaineMazurTheory.Local.Lattice
