import Gln.GaussianModel.SteinbergForms.Variety.FunctionField.ThickKernels
import Gln.GaussianModel.SteinbergForms.Variety.Generic
import Gln.GaussianModel.SteinbergForms.Variety.Stars.ThinCellJets

noncomputable section
namespace SteinbergForms.Wronskian
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Cell SteinbergForms.Stars
variable {Ω : Lin} [Tensor Ω] {P ι κ : Type} [Finite ι] [Finite κ] {l : Filter P} {y : P} {E : P → Ω.Sub ι}

def Special (l : Filter P) (y : P) (E : P → Ω.Sub ι) : Prop := ∀ X, ∀ ε > 0, ∀ᶠ x in l, rk (E x ⊓ X) ≤ rk (E y ⊓ X) + ε

namespace Special
variable (h : Special l y E)
include h

theorem sup (C) (a : ∀ x, rk (E x) = rk (E y)) (b : ∀ x, rk (C ⊔ E x) = rk (C ⊔ E y)) : Special l y (C ⊔ E ·) := fun X ε p => (h (C ⊔ X) ε p).mono fun x k => by
  have this (x) : rk (C ⊔ E x ⊔ X) + rk (E x ⊓ (C ⊔ X)) = rk (E x) + rk (C ⊔ X) := by rw [sup_assoc, sup_left_comm, rk_sup_add_inf]
  linarith [this x, this y, rk_sup_add_inf (C ⊔ E x) X, rk_sup_add_inf (C ⊔ E y) X, a x, b x]

theorem inf (C) : Special l y (C ⊓ E ·) := fun X => by simpa only [inf_assoc, inf_left_comm] using h (C ⊓ X)

theorem comap (f : Mat κ ι) : Special l y fun x => (E x).comap f := fun X ε p => (h (X.map f) ε p).mono fun x k => by
  have this (x) : rk ((E x).comap f ⊓ X) = rk (E x ⊓ X.map f) + rk (X ⊓ Lin.Sub.ker f) := by
    have := rk_exact f (X ⊓ (E x).comap f)
    rw [Lin.Sub.map_inf_comap, inf_assoc, inf_eq_right.2 (show Lin.Sub.ker _ ≤ (E x).comap f from Lin.Sub.comap_mono _ bot_le)] at this
    rw [inf_comm, inf_comm (E x)]; linarith
  linarith [this x, this y]

end Special

theorem rk_inf_perm_pow_eq_mul {R Z g} {W : Ω.Sub Unit} {X : Ω.Sub ι} (k : Copies R Z g) (w : On Z W) (o : On R X) (n) :
    rk (X ⊓ ((range n).inf fun b => perm (g b) W).pow ι) = rk X * rk W ^ n := by
  rw [rk_inf_pow (On.indep_compl o (Class.finsetInf _ fun b _ => On.compl (On.image w (g b)) (k.shared b)))]; congr 1
  induction n with
  | zero => simp
  | succ n h => rw [range_add_one, inf_insert, (On.indep_compl (On.image w _) (Class.finsetInf _ fun b m =>
      On.compl (On.image w (g b)) (k.pairwise (mem_range.1 m).ne'))).rk_inf, h, (perm _).rk_eq, pow_succ']

variable [Complete Ω] {G : DimGroup} [MulAction G P] {S : Variety Ω G P} {T W : Frame Ω G P} {ψ : Cell G}

theorem exists_near {R g} {ε : ℝ} (m : T ∈ S.frames) (f : S.Fits W ψ) (k : Copies R W.sites g) (s : T.sites ⊆ R) (e : 0 < ε) :
    ∃ C r, (∀ x, rk (C ⊔ T.space ⊓ W.K x ψ) = r) ∧ ∀ᶠ n in atTop, ∀ x,
      dist (T.K x ψ ⊓ (range n).inf fun b => perm (g b) W.space) ((range n).inf fun b => perm (g b) (C ⊔ T.space ⊓ W.K x ψ)) ≤ 3 * ε * rk W.space ^ n := by
  have d := k.disjoint.mono_left s
  obtain ⟨δ, p, low⟩ := (T.eventually_K_lower ψ e).exists_gt
  obtain ⟨φ, out, -, -, area⟩ := ψ.exists_outside univ_mem (div_pos e T.unit_pos)
  obtain ⟨α, a, b, ⟨a', b', margin'⟩, z, margin⟩ := ((S.thin_fits m).and ((S.thin_fits f.mem).and ((tendsto_star_thin.eventually ((S.thin_fits m).and
    ((S.thin_fits f.mem).and out.margin_left))).and (thin_ne_zero.and (ψ.inside_lower p).margin_left)))).exists
  obtain ⟨η, q, large⟩ := α.exists_lower_area (half_pos (area_pos.2 z))
  have le (x) : T.D W α ⊔ T.space ⊓ W.K x ψ ≤ T.space ⊓ W.space := sup_le (T.D_le ..) (inf_le_inf_left _ (W.K_le ..))
  refine ⟨T.D W α, rk (T.space ⊓ W.space) - W.unit * ψ.area * (T.unit * α.star.area), fun x => ?_, ?_⟩
  · rw [← S.excess_diagonal_jets b' a' d.symm f x, Frame.D_star, inf_comm W.space, inf_comm (W.K ..), excess_eq_rank_sub_rank_inf₂, inf_eq_right.2 (le x), sub_sub_cancel]
  obtain ⟨y⟩ := S.nonempty
  have lt : W.unit * (G.vol W.width - (α.lower η).area) < rk W.space := W.rk_space ▸ mul_lt_mul_of_pos_left (by linarith [area_pos.2 z]) W.unit_pos
  have o : 0 ≤ W.unit * (G.vol W.width - (α.lower η).area) := S.rk_K (b.lower η) y ▸ rk_nonneg _
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg o W.rk_pos.le) ((div_lt_one W.rk_pos).2 lt)).eventually_le_const e] with n small x
  have N := pow_pos W.rk_pos n
  rw [div_pow, div_le_iff₀ N] at small
  specialize le x
  set Z := T.D W α ⊔ T.space ⊓ W.K x ψ
  have h₁ := Generation.excess_finsetInf_perm_le_pow (Z := Z) k (On.mono (Class.sup _ (T.on_D W α) (Class.inf _ (On.inl T.on_space) (On.inr (W.on_K ..))))
    (Set.union_subset_union_left _ s)) (On.mono (T.on_K ..) s) (Generation.shareLe_diagonal a b d (α.inside_lower q) margin x) o (range n)
  have h₂ : T.K x φ ⊓ W.space ≤ Z := by simpa [Z, W.K_zero, inf_comm] using S.le_D_sup (A := 0) b' a' d.symm f x (by rwa [Cell.sub_zero])
  have h₃ : exc (T.K x ψ) (T.K x φ) ≤ ε := (T.exc_le x out.le).trans ((le_div_iff₀' T.unit_pos).1 (by linarith))
  have r (ψ) := rk_inf_perm_pow_eq_mul k W.on_space (On.mono (T.on_K x ψ) s) n
  simp only [Generation.pow_unit, card_range] at r h₁
  replace h₂ : (T.K x φ ⊓ (range n).inf fun b => perm (g b) W.space) ≤ (range n).inf fun b => perm (g b) Z := Finset.le_inf fun b m => by
    grw [← (perm (g b)).mono h₂, Hom.map_inf, On.fixed (On.mono (T.on_K ..) s) (k.fix b), Finset.inf_le m]
  have h₄ := inf_mono_fun (s := range n) fun b _ => (perm (g b)).mono (le.trans inf_le_right)
  generalize (range n).inf (fun b => perm (g b) W.space) = Q at *
  generalize (range n).inf (fun b => perm (g b) Z) = I at *
  have X {A B} (l : exc (T.K x A) (T.K x B) ≤ ε) : exc (T.K x A ⊓ Q) (T.K x B ⊓ Q) ≤ ε * rk W.space ^ n := by
    rw [excess_eq_rank_sub_rank_inf₂, ← T.K_sup] at l; grw [excess_eq_rank_sub_rank_inf₂, ← inf_inf_distrib_right, ← T.K_sup, r, r, ← sub_mul, l]
  have h₅ : exc I (T.K x (ψ.lower δ) ⊓ Q) = exc I (T.K x (ψ.lower δ)) := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm _ Q, ← inf_assoc, inf_eq_left.2 h₄]
  rw [dist_eq_excess_add_excess]
  linarith [excess_triangle₄ (T.K x ψ ⊓ Q) (T.K x φ ⊓ Q) I, excess_triangle₄ I (T.K x (ψ.lower δ) ⊓ Q) (T.K x ψ ⊓ Q), X ((excess_le_dist₂ ..).trans (low x).le), X h₃,
    excess_eq_zero₂.2 h₂]

variable [Fintype ι] {U : ι → Frame Ω G P} {A : ι → Cell G}

theorem special_block (m : ∀ a, U a ∈ S.frames) (s : ∀ a, (A a).supp ⊆ S.nhd) (y) : Special S.generic y (Frame.block U A) := fun X ε p => by
  obtain ⟨R, c, o⟩ := exists_on X
  replace c := c.union (Set.countable_iUnion fun a => (U a).countable)
  have sub (a) : (U a).sites ⊆ R ∪ ⋃ a, (U a).sites := fun _ h => .inr (Set.mem_iUnion.2 ⟨a, h⟩)
  obtain ⟨W, f, -, d⟩ := S.exists_fits_off (ψ := univ.sup A) c (sup_induction (p := fun ψ : Cell G => ψ.supp ⊆ S.nhd) (by simp)
    (by simp +contextual [supp_sup_eq]) fun a _ => s a) 0
  replace f (a) := f.mono (le_sup (mem_univ a))
  obtain ⟨g, k, -⟩ := exists_copies ℕ c W.countable Set.countable_empty d.symm
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt p (6 * Fintype.card ι + 1)
  choose C r rank near using fun a => exists_near (m a) (f a) k (sub a) q
  obtain ⟨n, near⟩ := (eventually_all.2 near).exists
  have N := pow_pos W.rk_pos n
  have h : Special S.generic y (Frame.block (fun p : ι × Fin n => W.move (g p.2)) (A ·.1)) := fun X ε p =>
    ((S.isMeet_block (fun p => ((f _).move _).toWide) X).eventually_le p).mono fun _ h => h y
  have e (x) : (Lin.Sub.pi fun p : ι × Fin n => perm (g p.2) (U p.1).space) ⊓ Frame.block (fun p : ι × Fin n => W.move (g p.2)) (A ·.1) x =
      .pi fun p => perm (g p.2) ((U p.1).space ⊓ W.K x (A p.1)) := by simp [Frame.block, pi_inf]
  replace h := ((h.inf (.pi fun p => perm (g p.2) (U p.1).space)).sup (.pi fun p => perm (g p.2) (C p.1))
    (fun x => by simp only [e, rk_pi, (perm _).rk_eq, fun a x => (On.indep (U a).on_space (W.on_K x (A a)) (k.disjoint.mono_left (sub a))).rk_inf, S.rk_K (f _)])
    fun x => by simp only [e, ← Lin.Sub.pi_sup, ← Hom.map_sup, rk_pi, (perm _).rk_eq, rank]).comap (.pull fun p => (p.1.1, ()))
  refine (h X _ (mul_pos q N)).mono fun x h => ?_
  have b (x) : |rk (Frame.block U A x ⊓ X) * rk W.space ^ n - rk ((Lin.Sub.pi fun a => (range n).inf fun b => perm (g b) (C a ⊔ (U a).space ⊓ W.K x (A a))) ⊓ X)| ≤
      Fintype.card ι * (3 * δ * rk W.space ^ n) := by
    rw [← rk_inf_perm_pow_eq_mul (X := Frame.block U A x ⊓ X) k W.on_space (Class.inf _ (Class.pi _ fun a => On.mono ((U a).on_K x (A a)) (sub a)) (On.inl o)), inf_right_comm]
    refine (abs_rk_sub_le ..).trans ((dist_inf_inf ..).trans ?_)
    rw [dist_self, add_zero, show ∀ Q : Ω.Sub Unit, Q.pow (ι × Unit) = .pi fun _ => Q from fun _ => by
      ext; simp [Unique.forall_iff], Frame.block, ← pi_inf, dist_pi, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun a _ => near a x
  have i (B : ι → ℕ → Ω.Sub Unit) : (Lin.Sub.pi fun a => (range n).inf (B a)) = (Lin.Sub.pi fun p : ι × Fin n => B p.1 p.2).comap (.pull fun p => (p.1.1, ())) := by
    ext; simp [Fin.forall_iff]
  simp only [e, ← Lin.Sub.pi_sup, ← Hom.map_sup] at h
  simp only [i, abs_le] at b
  exact le_of_mul_le_mul_right (by linarith [b x, b y, mul_lt_mul_of_pos_right small N]) N

theorem eventually_excess_kernels_le (m : ∀ a, U a ∈ S.frames) (d : Pairwise fun a b => Disjoint (U a).sites (U b).sites) (s : ∀ a, (A a).supp ⊆ S.nhd) (X y) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ x in S.generic, (∀ a, exc (U a).space ((U a).K x (A a)) = exc (U a).space ((U a).K y (A a))) → exc X (kernels U A y) ≤ exc X (kernels U A x) + ε :=
  (special_block m s y (X.comap (.sumFst ι)) ε p).mono fun x h c => by
    replace c (a) : rk ((U a).K x (A a)) = rk ((U a).K y (A a)) := by simpa [excess_eq_rank_sub_rank_inf₂] using c a
    have e y : rk (Frame.block U A y ⊓ X.comap (.sumFst ι)) = rk (Frame.block U A y) - rk (kernels U A y) + rk (X ⊓ kernels U A y) := by
      have := rk_exact (.sumFst ι) (Frame.block U A y ⊓ X.comap (.sumFst ι))
      rw [Lin.Sub.map_inf_comap, inf_assoc, inf_eq_right.2 (show Lin.Sub.ker _ ≤ X.comap (.sumFst ι) from Lin.Sub.comap_mono _ bot_le)] at this
      rw [kernels, ← map_sumFst_pi, ← Frame.block, inf_comm X]; linarith [rk_exact (.sumFst ι) (Frame.block U A y)]
    have r : rk (kernels U A x) = rk (kernels U A y) := by
      unfold kernels
      induction (univ : Finset ι) using Finset.cons_induction with
      | empty => rfl
      | cons i s n h => simp only [sup_cons, fun y => (On.indep_compl ((U i).on_K y (A i)) (on_sup (fun j m => d fun e : i = j => n (e ▸ m)) A y)).rk_sup, h, c]
    rw [e, e] at h
    simp only [Frame.block, rk_pi, c] at h
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith

end SteinbergForms.Wronskian
