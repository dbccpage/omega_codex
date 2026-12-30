import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.GeneralSections

noncomputable section
namespace SteinbergForms.Filling.Stage
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop
variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {a b c p U G : Bop K} {θ ε δ η : ℝ} {R S Z : Set Site} {X α : Type} [Fintype α]

theorem len_le_of_kernel {s t : ℝ} (h : ∀ u, Deep 0 u → Deep s (a * u) → Deep t (b * u)) : b.len t ≤ a.len s := by
  obtain ⟨u, e⟩ := exists_lattice (ball 0 ⊓ (val a).submodulePreimage (ball s))
  have := deep_iff.1 (h u (deep_iff.2 (e ▸ inf_le_left)) (deep_iff.2 (by rw [lattice_mul, e]; exact act_le_iff.2 inf_le_right)))
  rw [lattice_mul, act_le_iff, e] at this
  have x := len_preact a 1 s; have y := len_preact b 1 t
  rw [mul_one, lattice_one] at x y
  have w : ball 0 ≲ (val a).submodulePreimage (ball s) := (a.lattice_within_ball s).imp fun t l => act_le_iff.1 (by rwa [act_twist])
  rw [← x, ← y, ← len_inf _ ((val a).submodulePreimage _)]; exact len_mono_right _ this

theorem len_le_of_rank {s : ℝ} (r : (a - b).rank ≤ η) (x : Deep s a) (y : Deep s b) (l : s ≤ θ := by linarith) : a.len θ ≤ b.len θ + (θ - s) * η := by
  linarith [len_le_add θ a b, (small_of_rank (θ := θ) r).len_le (x.sub y) l]

def mix (π z : α → Bop K) : Bop K := ∑ j, π j * z j

structure Blocks (S : Set Site) (π : α → Bop K) : Prop extends Orth π where
  «on» (j) : (π j).On S

variable {π x z : α → Bop K}

theorem mix_sub (π x z : α → Bop K) : mix π x - mix π z = mix π fun j => x j - z j := by simp [mix, mul_sub]
theorem mix_mul (π z : α → Bop K) (c) : mix π z * c = mix π (z · * c) := by simp [mix, Finset.sum_mul, mul_assoc]
theorem mix_const (π : α → Bop K) (c) : (mix π fun _ => c) = (∑ j, π j) * c := (Finset.sum_mul ..).symm

namespace Blocks
variable (o : Blocks S π)
include o

theorem deep (h : ∀ j, Deep θ (z j)) : Deep θ (mix π z) := .sum fun j _ => (o.proj j).deep.mul (h j)
theorem on_sum : (∑ j, π j).On S := .sum fun j _ => o.on j

theorem mul_mix (h : c.On Sᶜ) (z) : c * mix π z = mix π (c * z ·) := by
  simp [mix, Finset.mul_sum, ← mul_assoc, fun j => ((o.on j).commute h disjoint_compl_right).eq]

theorem mix_mul_mix (h : ∀ j, (x j).On Sᶜ) (z) : mix π x * mix π z = mix π fun j => x j * z j := by
  have e j := ((o.on j).commute (h j) disjoint_compl_right).eq
  simpa only [mix, ← mul_assoc, e] using o.sum_mul_sum x z

theorem const_mul (h : c.On Sᶜ) (e : (∑ j, π j) * p = p) : (mix π fun _ => c) * p = c * p := by
  rw [mix_const, (o.on_sum.commute h disjoint_compl_right).eq, mul_assoc, e]

theorem rank_sum : (∑ j, π j).rank = ∑ j, (π j).rank := by
  simpa [o.proj_sum.len, fun j => (o.proj j).len zero_le_one] using o.len_sum (fun j => (o.proj j).idem) (fun j => (o.proj j).idem) 1

theorem rank_le (h : ∀ j, (z j).On Sᶜ) (r : ∀ j, (z j).rank ≤ η) : (mix π z).rank ≤ (∑ j, π j).rank * η := by
  rw [o.rank_sum, Finset.sum_mul]
  exact (rank_sum_le ..).trans (Finset.sum_le_sum fun j _ => (o.on j).rank_mul (h j) disjoint_compl_right ▸ mul_le_mul_of_nonneg_left (r j) (rank_nonneg _))

theorem small (s : S.Countable) (h : ∀ j, (z j).On Sᶜ) {η : α → ℝ} (r : ∀ j, Small θ (η j) (z j)) : Small θ (∑ j, η j * (π j).rank) (mix π z) :=
  .sum fun j _ => ((r j).tensor (θ := θ) (o.proj j).deep s (h j) (o.on j)).of_eq ((o.on j).commute (h j) disjoint_compl_right).eq.symm

theorem len_le (h : ∀ j, (z j).On Sᶜ) (d : Deep 0 p) (θ) : (mix π z * p).len θ ≤ ∑ j, (π j).rank * (z j).len θ :=
  o.len_mix o.on h θ ▸ d.len_mul_right _

end Blocks

theorem exists_near_inverse {e : Bop K} (i : IsProj e) (h : e * p = p) (c : Z.Countable) (o : p.On Zᶜ) (k : e.On Zᶜ) (δ) :
    ∃ b : Bop K, b.On Zᶜ ∧ Deep (-δ) b ∧ Deep 0 (p * b) ∧ (e - p * b).rank ≤ e.rank - p.count δ := by
  obtain ⟨b, d, q, r⟩ := exists_solution_near i.idem h i.idem δ
  obtain ⟨g, f, m⟩ := exists_perm_off c ![p, e] (by simp [Fin.forall_fin_two, *]) fun _ : Unit => b * e
  have x : g • p = p := f 0
  have y : g • e = e := f 1
  refine ⟨_, m (), (d.mul i.deep).perm g, ((q.deep.mul i.deep).perm g).of_eq (by simp [x, mul_assoc]), ?_⟩
  rw [← rank_perm g] at r; simpa [smul_sub, x, y, mul_assoc] using r

theorem Blocks.le_len (o : Blocks S π) (h : ∀ j, (z j).On Sᶜ) (d : ∀ j, Deep 0 (z j)) (u : ∀ j, z j * U = z j) (c : Z.Countable) (s : Disjoint S Z)
    (k : U.On Z) (m : p.On Zᶜ) (e : (∑ j, π j) * p = p) (l : 0 ≤ θ) (δ) :
    ∑ j, (π j).rank * (z j).len θ ≤ (mix π z * p).len (θ + δ) + θ * (U.rank * ((∑ j, π j).rank - p.count δ)) := by
  have n := o.on_sum.mono s.subset_compl_right
  obtain ⟨b, q, x, y, r⟩ := exists_near_inverse o.proj_sum e c m n δ
  have a : mix π z * ∑ j, π j = mix π z := by simpa [mix_const] using o.mix_mul_mix h fun _ => 1
  have : (mix π z - mix π z * (p * b)).rank ≤ U.rank * ((∑ j, π j).rank - p.count δ) := by
    grw [← r, ← k.rank_mul (n.sub (m.mul q)) disjoint_compl_right, ← rank_mul_le_right (mix π z) (U * _)]
    · rw [← mul_assoc _ U, mix_mul _ _ U]; simp only [u, mul_sub, a, le_rfl]
    · exact U.rank_nonneg
  have := len_le_of_rank this (o.deep d) ((o.deep d).mul y) l
  rw [o.len_mix o.on h θ |> (show (mix π z).len θ = _ from ·), ← mul_assoc, sub_zero] at this
  linarith [x.len_mul_right (θ := θ) (t := θ + δ) (mix π z * p)]

structure Trivial (Z : Set Site) (J t : X → Bop K) (U : Bop K) (δ η : ℝ) where
  gen : Bop K
  inv : X → Bop K
  on_jets : ∀ x, (J x).On Z
  on_frame : ∀ x, (t x).On Z
  on_unit : U.On Z
  on_gen : gen.On Z
  on_inv : ∀ x, (inv x).On Z
  proj : IsProj U
  nonneg : 0 ≤ δ
  deep_frame : ∀ x, Deep 0 (t x)
  deep_gen : Deep 0 gen
  deep_inv : ∀ x, Deep (-δ) (inv x)
  mul_frame : ∀ x, J x * t x = t x
  gen_mul : gen * U = gen
  mul_inv : ∀ x, U * inv x = inv x
  left : ∀ x, (U - inv x * (t x * gen)).rank ≤ η
  right : ∀ x, (J x - t x * gen * inv x).rank ≤ η

namespace Trivial
variable {J t : X → Bop K} (τ : Trivial Z J t U δ η)

@[simps] def comap {Y : Type} (f : Y → X) : Trivial Z (fun y => J (f y)) (fun y => t (f y)) U δ η :=
  ⟨τ.gen, fun y => τ.inv (f y), fun _ => τ.on_jets _, fun _ => τ.on_frame _, τ.on_unit, τ.on_gen, fun _ => τ.on_inv _, τ.proj, τ.nonneg,
    fun _ => τ.deep_frame _, τ.deep_gen, fun _ => τ.deep_inv _, fun _ => τ.mul_frame _, τ.gen_mul, fun _ => τ.mul_inv _, fun _ => τ.left _, fun _ => τ.right _⟩

theorem rank_sub {x} (h : J x * a = a) : (a - t x * τ.gen * (τ.inv x * a)).rank ≤ η := by
  simpa only [sub_mul, h, mul_assoc] using (rank_mul_le_left _ a).trans (τ.right x)

theorem near {x y} {m : Bop K} {B : ℝ} (h : Small θ ε (t y - m * t x)) (k : Small θ ε (b - m * a)) (j : J x * a = a) (d : Deep (-B) a) (l : 0 ≤ B) :
    Small (θ - 2 * δ - B) (2 * (ε + η)) (τ.inv y * b - τ.inv x * a) := by
  have n := τ.nonneg
  have A := k.mul_left (θ := θ - 2 * δ - B) (τ.deep_inv y)
  have C := ((h.mul_right (θ := θ) τ.deep_gen).mul_left (θ := θ - δ) (τ.deep_inv y)).mul_right (θ := θ - 2 * δ - B) ((τ.deep_inv x).mul d le_rfl)
  refine (((A.sub C).add (small_of_rank ((rank_mul_le_right (τ.inv y * m) _).trans (τ.rank_sub j)))).sub
    (small_of_rank ((rank_mul_le_left _ (τ.inv x * a)).trans (τ.left y)))).mono.of_eq ?_
  rw [sub_mul U, ← mul_assoc U, τ.mul_inv]; noncomm_ring

end Trivial

namespace Trivial
variable {J t : α → Bop K} (τ : Trivial Z J t U δ η) (o : Blocks S π) (d : Disjoint S Z)
include τ o d

theorem le_len (h : p.On Zᶜ) (i : Deep 0 p) (e : (∑ j, π j) * p = p) (l : 0 ≤ θ) :
    U.rank * p.len θ ≤ (mix π t * p).len (θ + δ) + (θ + δ) * ((∑ j, π j).rank * η) := by
  have s := d.subset_compl_left; have n := τ.nonneg
  have r := (rank_mul_le_left _ p).trans (o.rank_le (fun j => (τ.on_unit.sub ((τ.on_inv j).mul ((τ.on_frame j).mul τ.on_gen))).mono s) τ.left)
  rw [← mix_sub, sub_mul, o.const_mul (τ.on_unit.mono s) e, ← o.mix_mul_mix fun j => (τ.on_inv j).mono s, ← mix_mul, mul_assoc, mul_assoc,
    (τ.on_gen.commute h disjoint_compl_right).eq, ← mul_assoc _ p] at r
  have := len_le_of_rank (θ := θ) (s := -δ) r (τ.proj.deep.mul i) ((o.deep τ.deep_inv).mul (((o.deep τ.deep_frame).mul i le_rfl).mul τ.deep_gen le_rfl))
  rw [τ.proj.len_mul τ.on_unit h disjoint_compl_right, sub_neg_eq_add] at this
  linarith [(o.deep τ.deep_inv).len_mul_left (θ := θ) (t := θ + δ) (mix π t * p * τ.gen), τ.deep_gen.len_mul_right (θ := θ + δ) (t := θ + δ) (mix π t * p)]

theorem exists_quotient {q : Bop K} (c : Z.Countable) (h : p.On Zᶜ) (e : (∑ j, π j) * p = p) (k : ∀ j, (z j).On Sᶜ) (j : ∀ j, J j * z j = z j) (s : ℝ) :
    ∃ b : Bop K, b.On Zᶜ ∧ Deep (-s) b ∧ (mix π z * q - mix π t * p * (τ.gen * b * (mix π (fun j => τ.inv j * z j) * q))).rank ≤
      (∑ j, π j).rank * η + U.rank * ((∑ j, π j).rank - p.count s) := by
  have l := d.subset_compl_left; have n := o.on_sum.mono d.subset_compl_right
  obtain ⟨b, m, x, -, r⟩ := exists_near_inverse o.proj_sum e c h n s
  have g j := ((τ.on_frame j).mul τ.on_gen).mono l
  have A := o.rank_le (fun j => (k j).sub ((g j).mul (((τ.on_inv j).mono l).mul (k j)))) fun i => τ.rank_sub (j i)
  have B := (τ.on_unit.rank_mul (n.sub (h.mul m)) disjoint_compl_right).trans_le (mul_le_mul_of_nonneg_left r U.rank_nonneg)
  rw [← mix_sub, ← o.mix_mul_mix g, ← mix_mul π t] at A
  have f : (∑ j, π j) * (mix π fun j => τ.inv j * z j) = mix π fun j => τ.inv j * z j := by
    simpa [mix_const] using o.mix_mul_mix (x := fun _ => 1) (by simp) fun j => τ.inv j * z j
  generalize (mix π fun j => τ.inv j * z j) = v at A f ⊢
  replace B := ((rank_mul_le_left _ v).trans ((rank_mul_le_right (mix π t) _).trans (rank_mul_le_right τ.gen _))).trans B
  refine ⟨b, m, x, le_trans (le_of_eq (congrArg _ ?_)) ((rank_mul_le_left _ q).trans ((rank_add_le ..).trans (add_le_add A B)))⟩
  rw [← mul_assoc τ.gen U, τ.gen_mul]
  simp only [mul_sub, sub_mul, add_mul, mul_assoc, f, (τ.on_gen.commute h disjoint_compl_right).left_comm]; abel

theorem len_le_span {k r : ℕ} {C : Copies k U 1} {D : Copies r U G} (x : C.On Z) (y : D.On R) (h : p.On (Z ∪ R)ᶜ) (f : Disjoint S R) (i : Deep 0 p)
    (m : ∀ j, (z j).On Sᶜ) (n : ∀ j, Deep 0 (z j)) (j : ∀ j, J j * z j = z j) {M : K.Mod Unit} (w : M ≲ ball 0)
    (l : ∀ l, (mix π (fun j => C.blow (τ.inv j * z j * D.v l)) * p).lattice ≤ M) (pos : 0 ≤ θ) :
    k * (mix π z * p * G).len θ ≤ len M (ball θ) + k * ((θ + δ) * ((∑ j, π j).rank * η)) := by
  have s := d.subset_compl_left; have := τ.nonneg
  have g j := ((τ.on_frame j).mul τ.on_gen).mono s
  have A := o.rank_le (fun j => (m j).sub ((g j).mul (((τ.on_inv j).mono s).mul (m j)))) fun i => τ.rank_sub (j i)
  replace A := (rank_mul_le_left _ (p * G)).trans A
  rw [← mix_sub, ← o.mix_mul_mix g, sub_mul, mul_assoc (mix π _) (mix π _), ← mul_assoc (mix π z)] at A
  have dG : Deep 0 G := D.sum ▸ .sum fun l _ => (D.deep_v l).mul (D.deep_w l)
  have dt := o.deep fun j => (τ.deep_frame j).mul (θ := 0) τ.deep_gen
  replace A := len_le_of_rank (θ := θ) (s := -δ) A (((o.deep n).mul i le_rfl).mul dG)
    (dt.mul ((o.deep fun j => (τ.deep_inv j).mul (n j) le_rfl).mul (i.mul dG le_rfl) le_rfl))
  have B := C.mul_len_le (a := (mix π fun j => τ.inv j * z j) * (p * G)) (M := M) (fun a => ?_) w θ
  · rw [← mul_assoc U, o.mul_mix (τ.on_unit.mono s)] at B
    simp only [← mul_assoc U, τ.mul_inv] at B
    grw [A, dt.len_mul_left (θ := θ) (t := θ), mul_add, B, sub_neg_eq_add]
  have e (l) : C.v a * ((mix π fun j => τ.inv j * z j) * (p * (D.v l * D.w l))) =
      mix π (fun j => C.blow (τ.inv j * z j * D.v l)) * p * (C.v a * D.w l) := by
    rw [mul_assoc _ p, (h.commute (x a).1 (by grind)).left_comm, (h.commute (y l).1 (by grind)).left_comm, ← mul_assoc, ← mul_assoc,
      ← mul_assoc (mix π _), o.mul_mix ((x a).1.mono s), mix_mul _ _ (C.v a), mix_mul _ _ (D.v l)]
    simp only [C.blow_mul_v, mul_assoc, D.v_mul]
  rw [show p * G = ∑ l, p * (D.v l * D.w l) by rw [← Finset.mul_sum, D.sum], Finset.mul_sum, Finset.mul_sum]
  exact (lattice_sum_le ..).trans (Finset.sup_le fun b _ => e b ▸ (lattice_mul_le _ (deep_zero_iff.1 ((C.deep_v a).mul (D.deep_w b)))).trans (l b))

end Trivial
end SteinbergForms.Filling.Stage
