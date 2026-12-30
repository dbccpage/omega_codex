import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.FractionConstruction
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.MatrixImages
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.MatrixAsOperator
import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.MeasurableExtension

noncomputable section
namespace SteinbergForms.Filling.Discs
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Stage
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop
open Matrix (diagonal)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)
variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {α ι κ ν : Type} [Fintype α] [Fintype ι] [Fintype κ] [Fintype ν] {a e n y U : Bop K} {π z : α → Bop K}
  {S T Z : Set Site} {r s t θ δ ε μ : ℝ}

omit [SteinbergRankThree.Datum] in
theorem len_sub_mem {ι : Type} [Finite ι] {M : K.Mod ι} (w : M ≲ ball 0) (l : s ≤ t) : len M (ball t) - len M (ball s) ∈ Set.Icc ((t - s) * rk (lead s M)) ((t - s) * rk (lead t M)) := by
  rw [len_ball_add M l, add_sub_cancel_left, ← len_inf_ball_eq_integral M l]; exact ⟨mul_rk_lead_le M l, le_mul_rk_lead M l⟩

omit [SteinbergRankThree.Datum] in
theorem le_lead {M : K.Mod ι} (h : ∀ s > t, ε ≤ r * rk (lead s M)) : ε ≤ r * rk (lead t M) := ge_of_tendsto ((tendsto_rk_lead M t).const_mul r) (eventually_nhdsWithin_of_forall h)

omit [SteinbergRankThree.Datum] in
theorem lead_eq_of_len {M : K.Mod ι} {N : K.Mod κ} (v : M ≲ ball 0) (w : N ≲ ball 0) (p : 0 ≤ r) (h : ∀ t, len M (ball t) = r * len N (ball t)) (t) :
    rk (lead t M) = r * rk (lead t N) := by
  refine le_antisymm (le_lead fun s l => ?_) ((le_lead (r := 1) fun s l => ?_).trans_eq (one_mul _)) <;> refine le_of_mul_le_mul_left ?_ (sub_pos.2 l) <;>
    obtain ⟨⟨_, _⟩, a, b⟩ := And.intro (len_sub_mem v l.le) (len_sub_mem w l.le) <;> linarith [h s, h t, mul_le_mul_of_nonneg_left a p, mul_le_mul_of_nonneg_left b p]

theorem sum_count_le (o : Orth π) (h : ∀ j, π j * z j = z j) {s : α → ℝ} (l : ∀ j, twist (t - s j) (z j).lattice ≤ y.lattice) : ∑ j, (z j).count (s j) ≤ y.count t := by
  choose b d p _ r _ using fun j => exists_right_inverse (z j) (s j)
  refine (le_lead (r := 1) fun u k => le_of_mul_le_mul_left ?_ (sub_pos.2 k)).trans_eq (one_mul _)
  have := (o.sum_len_le (z := fun j => z j * b j) (fun j => by rw [← mul_assoc, h]) (u - t) (F := .univ) (M := twist (-t) y.lattice ⊓ ball 0)
    (fun j _ => le_inf (((d j).lattice_mul_le _).trans (by simpa [sub_eq_add_neg] using (twist (-t)).mono (l j))) (deep_iff.1 (p j).deep)) (by within)).trans
      (le_mul_rk_lead _ (sub_pos.2 k).le)
  simpa [fun j => (p j).len (sub_pos.2 k).le, r, Finset.mul_sum] using this

theorem exists_factor (l : n.lattice ≤ y.lattice) (i : Deep 0 y) (p : 0 ≤ δ) (o : 0 ≤ t) : ∃ c, Deep (-δ) c ∧ (y - n * c).count t ≤ y.count (t + δ) - n.count δ := by
  obtain ⟨b, d, e, -, r, -⟩ := exists_right_inverse n δ
  have k {c} (d : Deep (-δ) c) : (n * c).lattice ≤ twist (-δ) y.lattice := (d.lattice_mul_le n).trans ((twist _).mono l)
  have := sum_count_le (π := (cond · (n * b) (1 - n * b))) (z := (cond · (n * b) ((1 - n * b) * y))) (s := (cond · t t)) (t := t + δ) (y := y)
    ⟨Bool.rec e.compl e, by simp [Pairwise, mul_sub, sub_mul, e.idem]⟩ (Bool.rec (by simp [← mul_assoc, e.compl.idem]) e.idem) (by
      simp only [Bool.cond_self, add_sub_cancel_left, twist_le_iff]
      refine Bool.rec ?_ (k d)
      rw [Bool.cond_false, one_sub_mul, mul_assoc, sub_eq_add_neg, ← mul_neg]
      exact (lattice_add_le ..).trans (sup_le (by simpa using twist_le_twist (neg_nonpos.2 p) (le_refl y.lattice)) (k (d.mul i).neg)))
  simp [e.count o, r, one_sub_mul, mul_assoc] at this
  exact ⟨b * y, d.mul i, by linarith⟩

theorem rank_sub_idem (h : e * e = e) (k : a * a = a) (l : e * a = a) (r : a * e = a) : (e - a).rank ≤ e.rank - a.rank := by
  simpa [l] using (rank_sub_mul h k (l.trans r.symm)).le

theorem exists_left_inverse (p : IsProj e) (h : a * e = a) (t) : ∃ b, Deep (-t) b ∧ (e - b * a).rank ≤ e.rank - a.count t := by
  obtain ⟨b, d, i, k, r, -⟩ := exists_right_inverse a t
  have x : e * (e * b * a) = e * b * a := by simp only [← mul_assoc, p.idem]
  have f : e * b * a * (e * b * a) = e * b * a := by rw [mul_assoc _ a, mul_assoc e b a, ← mul_assoc a e, h, ← mul_assoc a, mul_assoc e, ← mul_assoc b, k]
  have := rank_sub_idem p.idem f x (by rw [mul_assoc _ a, h])
  have l : (a * (e * b * a) * b).rank ≤ _ := (rank_mul_le_left ..).trans (rank_mul_le_right ..)
  rw [← mul_assoc a, ← mul_assoc a, h, mul_assoc (a * b), i.idem] at l
  exact ⟨e * b, p.deep.mul d, by linarith⟩

theorem exists_left_off (c : S.Countable) (o : a.On Sᶜ) (l : μ < a.count t) : ∃ b : Bop K, b.On Sᶜ ∧ Deep (-t) b ∧ Deep 0 (b * a) ∧ μ ≤ (b * a).count 0 := by
  obtain ⟨θ, big, h⟩ := exists_small_of_count (a := a) (t := t) (ε := a.count t + (a.count t - μ)) (by linarith)
  obtain ⟨e, p, r, d⟩ := h.exists_right
  obtain ⟨b, db, rb⟩ := exists_left_inverse (a := a * e) p (by rw [mul_assoc, p.idem]) t
  obtain ⟨f, q, rf, z⟩ := exists_left_proj (e - b * (a * e))
  have x := (d.small le_rfl).count_le big
  have y := Bop.count_le_add t a (a * e); rw [← mul_one_sub] at y
  have w : Deep (θ - t) ((1 - f) * b * a - (1 - f) * e) := ((q.compl.deep.mul db le_rfl).mul d).of_eq (by linear_combination (norm := noncomm_ring) -z)
  have u := ((w.small le_rfl).sub (small_of_rank (rank_mul_le_left f e))).neg.count_le (sub_pos.2 big)
  have v := Bop.count_le_add 0 e ((1 - f) * b * a)
  rw [show -((1 - f) * b * a - (1 - f) * e - f * e) = e - (1 - f) * b * a by noncomm_ring] at u; rw [p.count le_rfl] at v
  obtain ⟨g, fix, m⟩ := exists_perm_off c (fun _ : Unit => a) (fun _ => o) fun _ : Unit => (1 - f) * b
  refine ⟨_, m (), (q.compl.deep.mul db).perm g, ?_⟩
  rw [← show g • a = a from fix (), ← smul_mul', count_perm]
  exact ⟨(((w.mono (s := 0)).add (q.compl.deep.mul p.deep)).of_eq (sub_add_cancel ..)).perm g, by linarith⟩

theorem count_mul_len_le (h : a.On T) (k : y.On Tᶜ) (θ) : a.count 0 * y.len θ ≤ (a * y).len θ := by
  obtain ⟨S, l, c, k⟩ := k.exists_countable
  replace h := h.mono (Set.subset_compl_comm.1 l)
  obtain ⟨b, d, p, -, r, -⟩ := exists_right_inverse a 0
  obtain ⟨g, fix, m⟩ := exists_perm_off c (fun _ : Unit => a) (fun _ => h) fun _ : Unit => b
  replace p := p.perm g; rw [← rank_perm g] at r; rw [smul_mul', show g • a = a from fix ()] at p r
  rw [← r, ← p.len_mul (h.mul (m ())) k disjoint_compl_left, ((m ()).commute k disjoint_compl_left).right_comm]
  exact (d.perm g).len_mul_right _

theorem len_kernel (d : Deep 0 e) (y : Bop K) (θ) : y.len θ = (e * y).len θ + len ((val y).act (ball 0 ⊓ (val (e * y)).submodulePreimage (ball θ))) (ball θ) := by
  have l : (val y).submodulePreimage (ball θ) ≤ (val (e * y)).submodulePreimage (ball θ) := by
    rw [← act_le_iff, show val (e * y) = (val e).comp (val y) from rfl, act_comp]
    exact (act_mono _ (act_le_iff.2 le_rfl)).trans (by simpa using (twist θ).mono (deep_iff.1 d) |>.trans' (act_twist (val e) θ (ball 0)).le)
  have w : ball 0 ≲ (val y).submodulePreimage (ball θ) := (y.lattice_within_ball θ).imp fun _ => by simp only [← act_le_iff, act_twist]; exact id
  rw [Bop.len, Bop.len, Bop.lattice, Bop.lattice, FilledFibreForms.len_act_eq _ _ _ (y.lattice_within_ball θ), FilledFibreForms.len_act_eq _ _ _ ((e * y).lattice_within_ball θ),
    FilledFibreForms.len_act_eq _ _ _ ((Within.of_le (act_mono _ inf_le_left)).trans (y.lattice_within_ball θ))]
  exact len_eq_of_le_right _ l w

theorem mul_len_le_mix (o : Blocks Z π) (c : T.Countable) (d : Disjoint T Z) (h : ∀ j, Deep 0 (z j) ∧ (z j).On T ∧ μ ≤ (z j).count 0) (p : 0 ≤ μ) (F : Finset α) :
    ∀ y : Bop K, y.On Tᶜ → (∑ j ∈ F, π j) * y = y → μ * y.len θ ≤ (mix π z * y).len θ := by
  classical
  induction F using Finset.induction with
  | empty => rintro y - e; obtain rfl : 0 = y := (by simpa using e); simp [Deep.zero.len]
  | insert j F n H =>
    intro y oy e
    obtain ⟨pz, oz, l⟩ := h j
    have oπ := (o.on j).mono d.subset_compl_left; have ov := oπ.mul oy
    obtain ⟨k, ok, eq⟩ := exists_lattice_off c (M := ball 0 ⊓ (val (π j * y)).submodulePreimage (ball θ)) (Class.inf _ (by sites) (Lies.lies_submodulePreimage (by sites) ov))
    have dk : Deep 0 k := deep_iff.2 (eq ▸ inf_le_left)
    have dp : Deep θ (π j * y * k) := deep_iff.2 (by rw [lattice_mul, eq, act_le_iff]; exact inf_le_right)
    have cm : π j * mix π z = z j * π j := (o.mul_sum j z).trans ((o.on j).commute oz d.symm)
    have cm' : mix π z * π j = z j * π j := by simpa only [mix, fun i => ((o.on i).commute (h i).2.1 d.symm).eq] using o.sum_mul j z
    have A := len_kernel (o.proj j).deep y θ; have B := len_kernel (o.proj j).deep (mix π z * y) θ
    rw [← eq, ← lattice_mul] at A; rw [← mul_assoc, cm, mul_assoc] at B
    have E := count_mul_len_le oz ov θ
    have C : (mix π z * y * k).len θ ≤ len ((val (mix π z * y)).act (ball 0 ⊓ (val (z j * (π j * y))).submodulePreimage (ball θ))) (ball θ) :=
      len_mono_left ((lattice_mul ..).trans_le (act_mono _ (le_inf (deep_iff.1 dk) (by rw [← act_le_iff, ← lattice_mul, mul_assoc]; exact deep_iff.1 (pz.mul dp))))) _
        ((Within.of_le (act_mono _ inf_le_left)).trans (lattice_within_ball _ θ))
    replace H := H ((1 - π j) * y * k) (((On.one.sub oπ).mul oy).mul ok) (by
      rw [Finset.sum_insert n, add_mul] at e
      rw [← mul_assoc, ← mul_assoc, mul_one_sub, Finset.sum_mul F π (π j), Finset.sum_eq_zero fun i m => o.mul (ne_of_mem_of_not_mem m n), sub_zero, one_sub_mul,
        eq_sub_of_add_eq' e])
    grw [show mix π z * ((1 - π j) * y * k) = (1 - π j) * (mix π z * y * k) by simp only [← mul_assoc, mul_one_sub, one_sub_mul (π j) (mix π z), cm, cm'],
      (o.proj j).compl.deep.len_mul_left (θ := θ) (t := θ) (mix π z * y * k)] at H
    have D := len_le_add θ (y * k) ((1 - π j) * y * k)
    rw [show y * k - (1 - π j) * y * k = π j * y * k by noncomm_ring, dp.len] at D
    rw [A, ← Bop.len]; linarith [mul_le_mul_of_nonneg_left D p, mul_le_mul_of_nonneg_right l ((π j * y).len_nonneg θ)]

theorem mul_count_le_mix (o : Blocks Z π) (c : T.Countable) (d : Disjoint T Z) (h : ∀ j, (z j).On T ∧ μ ≤ (z j).count δ) (oy : y.On Tᶜ) (e : (∑ j, π j) * y = y) (t) :
    μ * y.count t ≤ (mix π z * y).count (t + δ) := by
  wlog big : ∀ j, μ < (z j).count δ generalizing μ
  · exact le_of_tendsto (x := 𝓝[<] μ) ((continuous_mul_const _).continuousWithinAt) (eventually_nhdsWithin_of_forall fun ν l =>
      this (fun j => (h j).imp_right (le_of_lt l).trans) fun j => lt_of_lt_of_le l (h j).2)
  obtain p | p := le_total μ 0; · exact (mul_nonpos_of_nonpos_of_nonneg p (count_nonneg ..)).trans (count_nonneg ..)
  obtain ⟨b, ob, db, i, r⟩ := exists_near_inverse o.proj_sum e c oy (o.on_sum.mono d.subset_compl_left) t
  obtain ⟨R, sR, cR, oR⟩ := (oy.mul ob).exists_countable
  choose B sB cB oB using fun j => (o.on j).exists_countable
  have cW := cR.union (Set.countable_iUnion cB)
  have sW : T ⊆ (R ∪ ⋃ j, B j)ᶜ := Set.subset_compl_comm.1 (Set.union_subset sR (Set.iUnion_subset fun j => (sB j).trans d.subset_compl_left))
  choose u ou du pu ru using fun j => exists_left_off cW ((h j).1.mono sW) (big j)
  choose A sA cA oA using fun j => ((ou j).mul ((h j).1.mono sW)).exists_countable
  have o' : Blocks (R ∪ ⋃ j, B j) π := ⟨o.toOrth, fun j => (oB j).mono (Set.subset_union_of_subset_right (Set.subset_iUnion B j) _)⟩
  have dj := Set.subset_compl_iff_disjoint_right.1 (Set.iUnion_subset sA)
  have k : y.count t ≤ (y * b).count 0 := by
    have := count_le_add 0 (∑ j, π j) (y * b); rw [o.proj_sum.count le_rfl] at this; linarith [count_le_rank 0 (∑ j, π j - y * b)]
  refine (le_lead (r := 1) fun s l => le_of_mul_le_mul_left ?_ (sub_pos.2 l)).trans_eq (one_mul _)
  have q := (sub_pos.2 l).le
  have := mul_len_le_mix (θ := s - (t + δ)) o' (Set.countable_iUnion cA) dj (fun j => ⟨pu j, (oA j).mono (Set.subset_iUnion A j), ru j⟩) p .univ (y * b)
    (oR.mono (Set.subset_union_left.trans dj.subset_compl_left)) (by rw [← mul_assoc, e])
  grw [((o.deep pu).mul (θ := 0) i).len_le q, ← (y * b).mul_count_le q, ← k, ← o'.mix_mul_mix ou, mul_assoc, ← mul_assoc (mix π z), sub_zero,
    (o.deep du).count_mul_left (t := s - t), db.count_mul_right (t := s)] at this
  rw [← Bop.count]; linarith

def count (t : ℝ) (f : Matrix ι κ (Bop K)) : ℝ := rk (lead t ((toMap f).act (ball 0)))

variable {f g : Matrix ι κ (Bop K)}

theorem len_mul_le {v : Matrix ν ι (Bop K)} {w : Matrix κ α (Bop K)} (a : ∀ i j, Deep 0 (v i j)) (b : ∀ i j, Deep 0 (w i j)) (f : Matrix ι κ (Bop K)) (t) :
    len ((toMap (v * f * w)).act (ball 0)) (ball t) ≤ len ((toMap f).act (ball 0)) (ball t) := by
  have x := act_toMap_within (a := v * f); have y := act_toMap_within (a := f)
  rw [toMap_mul (a := v * f), act_comp]
  refine (len_mono_left (act_mono _ (act_toMap_le b)) _).trans ?_
  rw [toMap_mul, act_comp] at x ⊢; rw [FilledFibreForms.len_act_eq _ _ _ (by within)]
  exact len_mono_right ((toMap f).act (ball 0)) (show ball t ≤ _ from act_le_iff.1 (by simpa using (twist t).mono (act_toMap_le a) |>.trans' (act_twist _ t (ball 0)).le))

open Classical in
variable (K ι) in
structure Slots (S : Set Site) (U : Bop K) where
  (v w : ι → Bop K)
  deep (i) : Deep 0 (v i) ∧ Deep 0 (w i)
  off (i) : (v i).On Sᶜ ∧ (w i).On Sᶜ
  mul_w (i) : U * w i = w i
  w_mul_v (i j) : w i * v j = if i = j then U else 0

def Slots.pack (A : Slots K ι S U) (B : Slots K κ S U) : Matrix ι κ (Bop K) →+ Bop K :=
  .mk' (fun f => ∑ i, ∑ j, A.v i * f i j * B.w j) (by simp [mul_add, add_mul, Finset.sum_add_distrib])

theorem Slots.pack_apply (A : Slots K ι S U) (B : Slots K κ S U) (f) : A.pack B f = ∑ i, ∑ j, A.v i * f i j * B.w j := rfl

theorem Slots.pack_mul (A : Slots K ι S U) (B : Slots K κ S U) (C : Slots K ν S U) (f) {g : Matrix κ ν (Bop K)} (o : ∀ i j, (g i j).On S) :
    A.pack C (f * g) = A.pack B f * B.pack C g := by
  classical
  have k (j) : B.w j * B.pack C g = ∑ l, g j l * C.w l := by
    simp only [pack_apply, Finset.mul_sum, ← fun i l => ((o i l).commute (B.off i).1 disjoint_compl_right).eq, mul_assoc,
      ← fun i l => ((o i l).commute (B.off j).2 disjoint_compl_right).left_comm, ← mul_assoc (B.w j) (B.v _), B.w_mul_v]
    simp [C.mul_w]
  rw [A.pack_apply B]; simp only [Finset.sum_mul, mul_assoc, k]
  simp only [pack_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem Slots.pack_smul (A : Slots K ι S U) (B : Slots K κ S U) (o : a.On S) (f) : A.pack B (a • f) = a * A.pack B f := by
  simp only [pack_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, ← mul_assoc, fun i => (o.commute (A.off i).1 disjoint_compl_right).eq]

theorem Slots.count_pack (A : Slots K ι S U) (B : Slots K κ S U) (p : IsProj U) (u : U.On Sᶜ) (o : ∀ i j, (f i j).On S) (t) : (A.pack B f).count t = U.rank * count t f := by
  classical
  refine lead_eq_of_len (lattice_within _) (act_toMap_within _) U.rank_nonneg (fun t => ?_) t
  have x := len_mul_le (v := .of fun (_ : Unit) => A.v) (w := .of fun j (_ : Unit) => B.w j) (fun _ i => (A.deep i).1) (fun j _ => (B.deep j).2) (U • f) t
  let P : Matrix ι Unit (Bop K) := .of fun i _ => A.w i; let Q : Matrix Unit Unit (Bop K) := .of fun _ _ => A.pack B f; let R : Matrix Unit κ (Bop K) := .of fun _ => B.v
  have y := len_mul_le (v := P) (w := R) (fun i _ => (A.deep i).2) (fun _ j => (B.deep j).1) Q t
  rw [show P * Q * R = U • f from Matrix.ext fun i j => by
    simp only [P, Q, R, Matrix.mul_apply, Matrix.of_apply, pack_apply, Finset.mul_sum, Finset.sum_mul, ← mul_assoc, A.w_mul_v]
    simp [mul_assoc, B.w_mul_v, ((o i j).commute u disjoint_compl_right).eq, ← mul_assoc U U, p.idem], toMap_unit] at y
  rw [show toMap (U • f) = (diag ι (val U)).comp (toMap f) by
      rw [Matrix.smul_eq_diagonal_mul, toMap_mul]; congr 1; ext; simp [toMap_apply, diag_apply, Matrix.diagonal_apply, apply_ite, DFunLike.ite_apply, ite_apply],
    act_comp, FilledFibreForms.len_diag_proj u (deep_zero_iff.1 p.deep) p.idem (Lies.act (by sites) (show (On S).HasMap (toMap f) from .comp (.ofMat _) (.comp (.matrix o) (.ofMat _)))) (act_toMap_within _)] at x y
  refine le_antisymm (le_of_eq_of_le ?_ x) y
  simp only [toMap_unit, Matrix.mul_apply, Matrix.of_apply, pack_apply, Finset.sum_mul, Matrix.smul_apply, smul_eq_mul, mul_assoc, B.mul_w,
    ← fun i j => ((o i j).commute u disjoint_compl_right).eq]
  rw [Finset.sum_comm]; rfl

variable (K ι κ ν) in
theorem exists_slots (c : S.Countable) : ∃ U : Bop K, IsProj U ∧ U.On Sᶜ ∧ 0 < U.rank ∧ Nonempty (Slots K ι S U × Slots K κ S U × Slots K ν S U) := by
  classical
  obtain ⟨U, o, p, r⟩ := exists_proj_rank (K := K) c (by positivity) (Nat.cast_inv_le_one (Fintype.card (Option (ι ⊕ κ ⊕ ν))))
  obtain ⟨C, k⟩ := Copies.exists_off (k := Fintype.card (Option (ι ⊕ κ ⊕ ν))) p .one (by rw [r, mul_inv_cancel₀ (by positivity)]; simp) c o .one
  have h {α : Type} (e : α → ι ⊕ κ ⊕ ν) (i : e.Injective) : Slots K α S U := ⟨fun j => C.v (Fintype.equivFin _ (e j)), fun j => C.w (Fintype.equivFin _ (e j)),
    fun _ => ⟨C.deep_v _, C.deep_w _⟩, fun _ => k _, fun _ => C.mul_w _, fun _ _ => by simp [C.w_mul_v, i.eq_iff]⟩
  exact ⟨U, p, o, by rw [r]; positivity, h _ Sum.inl_injective, h _ (Sum.inr_injective.comp Sum.inl_injective), h _ (Sum.inr_injective.comp Sum.inr_injective)⟩

def many : Filter (Set Site) := ⨅ S : {S : Set Site // S.Countable}, 𝓟 {T | S.1 ⊆ T}

omit [SteinbergRankThree.Datum] in
theorem exists_many {p : Set Site → Prop} (h : ∀ᶠ S in many, p S) : ∃ S : Set Site, S.Countable ∧ p S := by
  obtain ⟨I, f, k⟩ := (hasBasis_iInf_principal_finite _).mem_iff.1 h
  exact ⟨⋃ S ∈ I, S.1, f.countable.biUnion fun S _ => S.2, k (Set.mem_iInter₂.2 fun S i => Set.subset_biUnion_of_mem (u := (·.1)) i)⟩

omit [SteinbergRankThree.Datum] in
theorem many_subset (c : S.Countable) : ∀ᶠ T in many, S ⊆ T := mem_iInf_of_mem ⟨S, c⟩ (mem_principal_self _)

theorem many_on (a : Bop K) : ∀ᶠ S in many, a.On S := let ⟨_, c, o⟩ := a.exists_on; (many_subset c).mono fun _ => o.mono
theorem many_entries (f : Matrix ι κ (Bop K)) : ∀ᶠ S in many, ∀ i j, (f i j).On S := by simp only [eventually_all, many_on, implies_true]

theorem count_nonneg (t) (f : Matrix ι κ (Bop K)) : 0 ≤ count t f := rk_nonneg _
theorem count_mono (f : Matrix ι κ (Bop K)) (l : s ≤ t := by linarith) : count s f ≤ count t f := monotone_rk_lead _ l

theorem count_left {v : Matrix ν ι (Bop K)} (h : ∀ i j, Deep s (v i j)) (f : Matrix ι κ (Bop K)) (l : θ ≤ t + s := by linarith) : count θ (v * f) ≤ count t f := by
  obtain ⟨S, c, x, y⟩ := exists_many ((many_entries f).and (many_entries (v * f)))
  obtain ⟨U, p, o, r, A, B, C⟩ := exists_slots K ν ι κ c
  rw [← mul_le_mul_iff_right₀ r, ← B.count_pack C p o x, ← A.count_pack C p o y, A.pack_mul B C v x]
  exact Deep.count_mul_left (s := s) (.sum fun i _ => .sum fun j _ => ((A.deep i).1.mul (h i j) le_rfl).mul (B.deep j).2) _

theorem count_right {w : Matrix κ ν (Bop K)} (h : ∀ i j, Deep s (w i j)) (f : Matrix ι κ (Bop K)) (l : θ ≤ t + s := by linarith) : count θ (f * w) ≤ count t f := by
  refine (rk_mono (lead_mono l (show _ ≤ twist s ((toMap f).act (ball 0)) from ?_))).trans (by simp [count])
  rw [toMap_mul, act_comp, ← act_twist, twist_ball, add_zero]; exact act_mono _ (act_toMap_le h)

theorem count_le_add (t) (f g : Matrix ι κ (Bop K)) : count t f ≤ count t g + count t (f - g) ∧ count t g ≤ count t f + count t (f - g) := by
  obtain ⟨S, c, x, y, z⟩ := exists_many ((many_entries f).and ((many_entries g).and (many_entries (f - g))))
  obtain ⟨U, p, o, r, A, B, -⟩ := exists_slots K ι κ κ c
  simp only [← mul_le_mul_iff_right₀ r (b := count t _), mul_add, ← A.count_pack B p o x, ← A.count_pack B p o y, ← A.count_pack B p o z, _root_.map_sub]
  exact ⟨Bop.count_le_add .., by rw [← count_neg _ (_ - _), neg_sub]; exact Bop.count_le_add ..⟩

theorem count_le_sum (t) (f : Matrix ι κ (Bop K)) : count t f ≤ ∑ i, ∑ j, (f i j).count t := by
  obtain ⟨S, c, x⟩ := exists_many (many_entries f)
  obtain ⟨U, p, o, r, A, B, -⟩ := exists_slots K ι κ κ c
  have k {α : Type} (F : Finset α) (z : α → Bop K) := Finset.le_sum_of_subadditive (Bop.count t) ((count_le_rank t 0).trans (by simp)) (count_add_le t) F z
  simp only [← mul_le_mul_iff_right₀ r (b := count t _), ← A.count_pack B p o x, Finset.mul_sum]
  refine (k ..).trans (Finset.sum_le_sum fun i _ => (k ..).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [← p.count_mul o (x i j) disjoint_compl_left, ← B.mul_w, ← mul_assoc, mul_assoc (A.v i), ((x i j).commute o disjoint_compl_right).eq]
  exact ((B.deep j).2.count_mul_right (t := t) _).trans ((A.deep i).1.count_mul_left _)

theorem count_smul (i : IsProj e) (h : e.On T) (k : ∀ i j, (f i j).On Tᶜ) (t) : count t (e • f) = e.rank * count t f := by
  obtain ⟨S, c, x, y, z⟩ := exists_many ((many_entries f).and ((many_entries (e • f)).and (many_on e)))
  obtain ⟨U, p, o, r, A, B, -⟩ := exists_slots K ι κ κ c
  rw [← mul_right_inj' r.ne', mul_left_comm, ← A.count_pack B p o x, ← A.count_pack B p o y, A.pack_smul B z]
  exact i.count_mul (h.inter z) (.sum fun i _ => .sum fun j _ => (((A.off i).1.mono (by simp)).mul ((k i j).mono (by simp))).mul ((B.off j).2.mono (by simp)))
    disjoint_compl_right t

theorem count_mix (b : Blocks Z π) (cT : T.Countable) (d : Disjoint T Z) (h : ∀ j, (z j).On T ∧ μ ≤ (z j).count δ) (k : ∀ i j, (f i j).On Tᶜ) (e : (∑ j, π j) • f = f) (t) :
    μ * count t f ≤ count (t + δ) (mix π z • f) := by
  obtain ⟨S, c, x, y, u, v, l⟩ := exists_many ((many_entries f).and ((many_entries (mix π z • f)).and ((many_on (mix π z)).and ((many_on (∑ j, π j)).and (many_subset cT)))))
  obtain ⟨U, p, o, r, A, B, -⟩ := exists_slots K ι κ κ c
  rw [← mul_le_mul_iff_right₀ r, mul_left_comm, ← A.count_pack B p o x, ← A.count_pack B p o y, A.pack_smul B u]
  exact mul_count_le_mix (y := A.pack B f) b cT d h (.sum fun i _ => .sum fun j _ => (((A.off i).1.mono (by simpa)).mul (k i j)).mul ((B.off j).2.mono (by simpa))) (by rw [← A.pack_smul B v, e]) t

theorem sum_count (b : Orth π) {g : α → Matrix ι ν (Bop K)} (h : ∀ j, π j • g j = g j) (k : ∀ j, ∃ w : Matrix κ ν (Bop K), (∀ i j, Deep 0 (w i j)) ∧ g j = f * w) (t) :
    ∑ j, count t (g j) ≤ count t f := by
  choose w d e using k
  obtain ⟨S, c, x, y⟩ := exists_many ((many_entries f).and (eventually_all.2 fun j => (many_entries (g j)).and ((many_entries (w j)).and (many_on (π j)))))
  obtain ⟨U, p, o, r, A, B, C⟩ := exists_slots K ι κ ν c
  simp only [← mul_le_mul_iff_right₀ r (c := count t _), ← A.count_pack B p o x, Finset.mul_sum, ← fun j => A.count_pack C p o (y j).1]
  refine sum_count_le b (fun j => by rw [← A.pack_smul C (y j).2.2, h]) fun j => ?_
  rw [sub_self, twist_zero, e, A.pack_mul B C f (y j).2.1]
  exact lattice_mul_le _ (deep_zero_iff.1 (.sum fun i _ => .sum fun l _ => ((B.deep i).1.mul (d j i l) le_rfl).mul (C.deep l).2))

end SteinbergForms.Filling.Discs
