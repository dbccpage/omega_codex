import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.LineBundleExactness.HomologyAnnihilation
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.Algebra.Main

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Filter Topology Finset Flat

noncomputable section

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]
  {𝓕 : Family v.variety} {𝓛 : LeafFamily v} {Q R : ℕ → Set Site} {h J : ℕ} {φ : ℕ → Profile G} {κ : ℕ → ℝ} {Y Y' L L' : ℕ → Sys Ω}
  {X : Graded v.variety h} {Z : Sheaf v.variety} (t : IsThin S φ)

include t

variable (𝓕 𝓛) in
theorem LeafSequence.exists_leafSequence_hasSmallGraphs (c : ∀ n, (Q n).Countable) {η : ℝ} (p : 0 < η) : ∃ C : LeafSequence 𝓕 𝓛, (∀ n, Disjoint (C.sites n) (Q n)) ∧ 𝓕.IsProductOfWidth η (C.copy φ 0).sys := by
  obtain ⟨C, e, -, d, -⟩ := exists_leafSequence_disjoint_sites 𝓕 𝓛 c (a := η / 2) (fun n => le_max_left 1 (η / 2 * 𝓕.unit n)) <| tendsto_const_nhds.congr' <|
    ((𝓕.large.const_mul_atTop (half_pos p)).eventually_ge_atTop 1).mono fun n l => eq_div_of_mul_eq (𝓕.unit_pos n).ne' (max_eq_right l).symm
  have w := e ▸ C.width
  have := le_hull_pads (fun _ : Unit => w) (fun _ => t) (sq_nonneg (η / 2))
  simp only [Fintype.sum_unique, Fintype.prod_unique, min_self] at this
  exact ⟨C, d, w.width t (half_lt_self p), _, by positivity, this⟩

theorem LeafSequence.IsBlock.equivalent {C : LeafSequence 𝓕 𝓛} (b : C.IsBlock) (u : Undoes 𝓕 φ L L') : ∀ a ≤ 1, 𝓕.Equivalent (C.copy φ a).sys ((L * L') ^ a)
  | 0, _ => ((b.start ▸ C.width).null t).equivalent
  | 1, _ => (pow_one (L * L')).symm ▸ (u.equivalent (fun n => (C.leaf n).mem 1) b.width).symm

variable (u : Undoes 𝓕 φ L L') (y : 𝓕.Mild Y)
include u y

theorem Stays.pad (s : Stays 𝓕 𝓛 φ κ X Y) (x : X.Tempered 𝓕 κ) : Stays 𝓕 𝓛 φ κ X (Y * (L * L')) := fun J B f k => by
  obtain ⟨C, b, d⟩ := exists_block 𝓕 𝓛 fun n => (X.countable n).union (Set.countable_iUnion fun j => ((B j).leaf n).countable)
  simp only [Set.disjoint_union_right, Set.disjoint_iUnion_right, forall_and] at d
  have := s (f.cons d.1 d.2) (Fin.cons 1 k)
  rwa [Fresh.sys_cons ⟨fun n j => (d.2 n j).symm, f.pairwise⟩ t, mul_rotate, x.acyclic_congr ((b.equivalent t u 1 le_rfl).mul_left ((f.mild k t).mul y)),
    pow_one, mul_assoc] at this

theorem HasExactLeafNets.pad (s : HasExactLeafNets 𝓕 𝓛 φ κ Z Y) (x : 𝓕.Tempered κ Z.source Z.kernel) : HasExactLeafNets 𝓕 𝓛 φ κ Z (Y * (L * L')) :=
  fun C d a => (s C d a).pad t u y (C.tempered t x d a)

variable [IsAddTorsionFree Ω.M] (e : 𝓕.𝒰 = hyperfilter ℕ)
include e

theorem Stays.acyclic_step (s : Stays 𝓕 𝓛 φ κ X Y) (x : X.Tempered 𝓕 κ) (l : ∀ a ≤ h, HasExactLeafNets 𝓕 𝓛 φ κ (X.term a) Y) :
    X.spot.Acyclic 𝓕 κ (Y * L * (L * L') ^ depth) := by
  obtain ⟨J, k, one, sum, main⟩ := exists_exact h 𝓛.h
  obtain ⟨B, f, b⟩ := exists_blocks 𝓕 𝓛 X.countable J
  choose C d slim using fun m : ℕ => LeafSequence.exists_leafSequence_hasSmallGraphs 𝓕 𝓛 t (fun n => (X.countable n).union (Set.countable_iUnion fun j => ((B j).leaf n).countable))
    (Nat.one_div_pos_of_nat (n := m))
  simp only [Set.disjoint_union_right, Set.disjoint_iUnion_right, forall_and] at d
  have mild (m) := ((C m).mild 0 t).mul (y.mul (u.left.mul u.right))
  choose T w q using fun m => f.exists_serves t x (mild m)
  obtain ⟨W, r, i⟩ := f.exists_serves t x (y.mul u.left)
  have ready (m) : Ready φ κ (((C m).copy φ 0).sys * (Y * (L * L'))) B X := by
    have o := (C m).off 0 t (d.1 m)
    have g : Fresh B (X.mul _ o).sites := ⟨fun n j => (f.off n j).union_right (d.2 m n j).symm, f.pairwise⟩
    have z := g.ready ((s.pad t u y x).mul_leafSequence t o) fun a k => ((l a k).pad t u y (x a k)).mul_leafSequence_copy t (X.sites_eq a ▸ o)
    refine ⟨fun k => ?_, fun {a} c d b k l => ?_⟩ <;> rw [mul_left_comm]
    · exact (X.acyclic_mul o).1 (z.own k)
    · rw [← (B c).acyclic_mul (X.sites_eq a ▸ o) (g.off_term a c), mul_right_comm]; exact z.leaf c _ b k l
  have z := main (fun m => f.standard t (w m) e x (mild m) (q m) (ready m)) <| f.follows t r e b x u w fun η p => by
    obtain ⟨m, l⟩ := exists_nat_one_div_lt p
    refine ⟨m, _, ⟨(slim m).width.mono fun n w => v.variety.width_mono w (by have := 𝓕.unit_pos n; gcongr), (slim m).full⟩, (q m).trans ?_⟩
    convert i.symm.mul_right (u.right.mul ((C m).mild 0 t)) using 1; ac_rfl
  rw [Almost, ← e] at z
  refine (x.acyclic_congr ?_).1 ((f.graded_pieces_condition_iff t r k).2 z)
  rw [mul_comm, ← sum, ← prod_pow_eq_pow_sum]
  refine i.mul ?_ (i.symm.mild (y.mul u.left)) (f.mild_partialTwigProduct t _ k)
  rw [partialTwigProduct, ← leafSequenceProduct, f.sys_leafProduct]
  exact .prod (fun j _ => (b j).equivalent t u _ (one j)) fun j _ => (B j).mild _ t

theorem Stays.step (s : Stays 𝓕 𝓛 φ κ X Y) (x : X.Tempered 𝓕 κ) (l : ∀ a ≤ h, HasExactLeafNets 𝓕 𝓛 φ κ (X.term a) Y) :
    Stays 𝓕 𝓛 φ κ X (Y * L * (L * L') ^ depth) := by
  intro J B f k
  induction J generalizing X κ with
  | zero => simpa [f.sys_leafProduct] using s.acyclic_step t u y e x l
  | succ J i =>
    have o := (B 0).off (k 0) t (f.off · 0)
    have g : Fresh (Fin.tail B) (X.mul _ o).sites :=
      ⟨fun n j => (f.off n _).union_right (f.pairwise n j.succ_ne_zero), fun n => (f.pairwise n).comp_of_injective (Fin.succ_injective _)⟩
    have := i (s.mul_leafSequence t o) (fun a l => (x a l).mul (X.sites_eq a ▸ o) ((B 0).mild _ t)) (fun a k => (l a k).mul_leafSequence_copy t (X.sites_eq a ▸ o)) g (Fin.tail k)
    rw [X.acyclic_mul, g.sys_leafProduct] at this
    rwa [f.sys_leafProduct, Fin.prod_univ_succ, mul_assoc]

theorem HasExactLeafNets.step (s : HasExactLeafNets 𝓕 𝓛 φ κ Z Y) (x : 𝓕.Tempered κ Z.source Z.kernel) : HasExactLeafNets 𝓕 𝓛 φ κ Z (Y * L * (L * L') ^ depth) :=
  fun C d a => (s C d a).step t u y e (C.tempered t x d a) fun b _ => C.rank_copy_eq t (a + b) ▸ s.mul_leafSequence_copy t (C.off _ t d)

omit t e in
theorem Undoes.induction {C : (ℕ → Sys Ω) → Prop} (s : C Y) (pad : ∀ Y, 𝓕.Mild Y → C Y → C (Y * (L * L')))
    (step : ∀ Y L L', Undoes 𝓕 φ L L' → 𝓕.Mild Y → C Y → C (Y * L * (L * L') ^ depth)) {a b k} (l : depth * (a + b) ≤ k) :
    C (Y * (L ^ a * L' ^ b * (L * L') ^ k)) := by
  let M : Submonoid (ℕ → Sys Ω) := ⟨⟨{X | 𝓕.Mild X ∧ ∀ Y, 𝓕.Mild Y → C Y → C (Y * X)},
    fun a b => ⟨a.1.mul b.1, fun Y y c => mul_assoc Y _ _ ▸ b.2 _ (y.mul a.1) (a.2 Y y c)⟩⟩, .one, by simp⟩
  have m {L L'} (u : Undoes 𝓕 φ L L') : L * (L * L') ^ depth ∈ M := ⟨u.left.mul ((u.left.mul u.right).pow _), fun Y => mul_assoc Y _ _ ▸ step Y L L' u⟩
  obtain ⟨k, rfl⟩ := exists_add_of_le l
  convert (mul_mem (mul_mem (pow_mem (m u) a) (pow_mem (m u.symm) b)) (M.pow_mem ⟨u.left.mul u.right, pad⟩ k)).2 Y y s using 2
  rw [mul_comm L' L, mul_pow L (_ ^ _), mul_pow L' (_ ^ _), mul_mul_mul_comm (L ^ a) _ (L' ^ b), pow_add, pow_mul, pow_add, ← mul_assoc]

variable {a b k : ℕ} (l : depth * (a + b) ≤ k)
include l

theorem HasExactLeafNets.cone (s : HasExactLeafNets 𝓕 𝓛 φ κ Z Y) (x : 𝓕.Tempered κ Z.source Z.kernel) : HasExactLeafNets 𝓕 𝓛 φ κ Z (Y * (L ^ a * L' ^ b * (L * L') ^ k)) :=
  u.induction y s (fun _ y s => s.pad t u y x) (fun _ _ _ u y s => s.step t u y e x) l

theorem Stays.cone (s : Stays 𝓕 𝓛 φ κ X Y) (x : X.Tempered 𝓕 κ) (z : ∀ a ≤ h, HasExactLeafNets 𝓕 𝓛 φ κ (X.term a) Y) :
    Stays 𝓕 𝓛 φ κ X (Y * (L ^ a * L' ^ b * (L * L') ^ k)) :=
  (u.induction (C := fun Y => Stays 𝓕 𝓛 φ κ X Y ∧ ∀ a ≤ h, HasExactLeafNets 𝓕 𝓛 φ κ (X.term a) Y) y ⟨s, z⟩
    (fun _ y s => ⟨s.1.pad t u y x, fun a l => (s.2 a l).pad t u y (x a l)⟩)
    (fun _ _ _ u y s => ⟨s.1.step t u y e x s.2, fun a l => (s.2 a l).step t u y e (x a l)⟩) l).1

end

end SteinbergRankThree.Picard.Modules
