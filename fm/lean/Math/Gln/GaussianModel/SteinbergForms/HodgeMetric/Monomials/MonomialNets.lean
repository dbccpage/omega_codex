import Gln.GaussianModel.SteinbergForms.HodgeMetric.Monomials.DivisorSections

namespace SteinbergForms.Cover.Monomials
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling Levels Matrix
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Filling.Divisor (poles deg)
open Flags (ht)
open scoped MatrixGroups Pointwise

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {Γ : Type} [Group Γ] (T : Y.Toric Γ) {s r : ℝ} {Θ Ψ : Width}
  {𝓜 𝓛 : Finset (Filling.Divisor n)} (w : SL(n, ℤ))

theorem norm_mat (k i j) : ‖Wall.mat k (ofInt w) i j‖ ≤ (ℓ : ℝ) ^ (-0 : ℤ) := by
  simp only [Wall.mat, MonoidHom.coe_mk, OneHom.coe_mk, ← _root_.map_inv, neg_zero, zpow_zero]
  split <;> exact Padic.norm_int_le_one _

theorem le_int (w' : SL(n, ℤ)) : Flags.ToricMetricLe T (ofInt w) 0 (ofInt w') 0 :=
  Flags.le_of_entries T (ofInt (w'⁻¹ * w)) (by rw [← _root_.map_mul, mul_inv_cancel_left]) fun _ _ _ _ => ⟨0, norm_mat .., by simp⟩

include T in
theorem ht_int (k) (i : Fin n) : ht Y.gauss (ofInt w • .coord k i) = 0 := by
  obtain ⟨y, c, e, f, g⟩ := (((Y.ord_coord.and (Y.gauss.vanishes_one (D := .single (ofInt w • .coord k i) 1) (by simp)).le).filter_mono (T.vertex (ofInt w) 0).ae_le).and
    ((Flags.ae_ord _ (ofInt w • .coord k i)).and ((eventually_all.2 fun j => Flags.ae_ord _ (.coord k j)).and (.of_forall fun _ => le_int T 1 w k)))).exists
  obtain ⟨j, z⟩ := (c.1 k).1
  have l := c.2
  rw [Pi.one_apply, norm_one, ← Real.rpow_zero ℓ, Real.rpow_le_rpow_left_iff Bop.one_lt] at l
  refine le_antisymm ?_ (by simpa only [_root_.map_one, T.vertex_zero, Pi.zero_apply] using le_int T w 1 k i)
  simp only [Flags.ht_basis, _root_.map_one, one_smul, Pi.zero_apply, Wall.side_smul, Wall.coord_side, Fibre.gauss_weight, Filling.Forms.weight,
    Finsupp.linearCombination_single, Real.rpow_zero] at e f g l z
  rw [Flags.ht]; linarith [f j, g j]

variable (Y) in
noncomputable def inside (A D : Filling.Divisor n) := (Y.act D A 1).act (level Y.gauss D 0)

variable (Y) in
structure IsNet (s : ℝ) (Θ : Width) (𝓜 : Finset (Filling.Divisor n)) : Prop where
  nonempty : 𝓜.Nonempty
  nonneg : ∀ m ∈ 𝓜, 0 ≤ m
  deg_eq : ∀ m ∈ 𝓜, deg m = Θ
  height : ∀ m ∈ 𝓜, Y.gauss.height m = 0
  le {D A} : D ≤ A → both s + Θ ≤ deg D → inside Y A D ≤ 𝓜.sup fun m => inside Y A (D - m)

open Classical in
theorem IsNet.add (h : IsNet Y s Θ 𝓜) (k : IsNet Y s Ψ 𝓛) : IsNet Y s (Θ + Ψ) (𝓜 + 𝓛) where
  nonempty := h.nonempty.add k.nonempty
  nonneg := Finset.forall_mem_image₂.2 fun _ a _ b => add_nonneg (h.nonneg _ a) (k.nonneg _ b)
  deg_eq := Finset.forall_mem_image₂.2 fun _ a _ b => by rw [_root_.map_add, h.deg_eq _ a, k.deg_eq _ b]
  height := Finset.forall_mem_image₂.2 fun _ a _ b => by rw [_root_.map_add, h.height _ a, k.height _ b, add_zero]
  le l d := by
    obtain ⟨x, mx⟩ := k.nonempty
    have p := k.deg_eq x mx ▸ Divisor.deg_nonneg (k.nonneg x mx)
    refine (h.le l (le_trans (by simpa) d)).trans (Finset.sup_le fun m a => (k.le ((sub_le_self _ (h.nonneg m a)).trans l) ?_).trans
      (Finset.sup_le fun m' b => Finset.le_sup_of_le (Finset.add_mem_add a b) (by rw [sub_sub])))
    rwa [_root_.map_sub, h.deg_eq m a, le_sub_iff_add_le', add_left_comm]

variable [n.AtLeastTwo]
include T

open Classical in
theorem isNet_single (k) (p : 0 ≤ r) (l : n * r ≤ s) : IsNet Y s (Pi.single k r) (Finset.univ.image fun i => .single (ofInt w • .coord k i) r) where
  nonempty := by simp
  nonneg := by simp [p]
  deg_eq := by simp
  height := by simp [Flags.height_single _ _ r, ht_int T]
  le {D A} le d := by
    have e : (T.vertex (ofInt w) 0).lattice D = Y.gauss.lattice D := by
      simpa only [_root_.map_one, T.vertex_zero] using ((le_int T w 1).lattice D).antisymm ((le_int T 1 w).lattice D)
    have g := (T.graded (ofInt w) 0).lattice_eq (k := k) (e := fun _ => r) (D := D) (fun _ => rfl) (fun _ => p) (le_trans (by simp; linarith) (d k))
    rw [e] at g
    rw [inside, act_le_iff, level, twist_le_iff]
    refine g.trans_le (Finset.sup_le fun i _ => ?_)
    have nn := Finsupp.single_nonneg (i := ofInt w • Wall.coord k i).2 p
    rw [Y.gauss.lattice_inf_part nn (sub_add_cancel ..), ← twist_le_iff, ← act_le_iff]
    refine Finset.le_sup_of_le (Finset.mem_image_of_mem _ (Finset.mem_univ i)) (le_of_eq ?_)
    have := (Frames.Acts.one (Y := Y.toFrames) le).act_mul (.one (sub_le_self D nn))
    rw [mul_one] at this
    simp only [inside, this, act_comp, act_twist, twist_twist, _root_.map_sub]; ring_nf

theorem exists_net (w : Fin 2 → SL(n, ℤ)) (C : AddSubmonoid (Filling.Divisor n)) (c : ∀ k i, ∀ r ≥ 0, .single (ofInt (w k) • .coord k i) r ∈ C) (p : 0 < s) (nn : 0 ≤ Θ) :
    ∃ 𝓜, IsNet Y s Θ 𝓜 ∧ ∀ m ∈ 𝓜, m ∈ C := by
  classical
  have one (k : Fin 2) {r} (p : 0 ≤ r) (l : n * r ≤ s) : ∃ 𝓜, IsNet Y s (Pi.single k r) 𝓜 ∧ ∀ m ∈ 𝓜, m ∈ C :=
    ⟨_, isNet_single T (w k) k p l, Finset.forall_mem_image.2 fun i _ => c k i r p⟩
  let N : AddSubmonoid Width := ⟨⟨{Θ | ∃ 𝓜, IsNet Y s Θ 𝓜 ∧ ∀ m ∈ 𝓜, m ∈ C}, fun ⟨_, h, a⟩ ⟨_, k, b⟩ =>
    ⟨_, h.add k, Finset.forall_mem_image₂.2 fun _ x _ y => add_mem (a _ x) (b _ y)⟩⟩, by simpa using one 0 le_rfl (by simp [p.le])⟩
  change Θ ∈ N
  rw [← Finset.univ_sum_single Θ]
  refine sum_mem fun k _ => ?_
  obtain ⟨j, l, pos⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (n * Θ k)).eventually_le_const p).and (eventually_ne_atTop 0)).exists
  convert N.nsmul_mem (one k (r := Θ k / j) (div_nonneg (nn k) j.cast_nonneg) (by rwa [← mul_div_assoc])) j
  rw [← Pi.single_smul, nsmul_eq_mul, mul_div_cancel₀ _ (by simpa)]

theorem exists_nets (p : 0 < s) (nn : 0 ≤ Θ) : ∃ N, ∀ δ > 0, ∃ 𝓜, IsNet Y (δ * s) (δ • Θ) 𝓜 ∧ 𝓜.card ≤ N := by
  classical
  have one (k : Fin 2) {r} (p : 0 ≤ r) (l : n * r ≤ s) : ∃ N, ∀ δ > 0, ∃ 𝓜, IsNet Y (δ * s) (δ • Pi.single k r) 𝓜 ∧ 𝓜.card ≤ N :=
    ⟨_, fun δ q => ⟨_, Pi.single_smul' k δ r ▸ isNet_single T 1 k (mul_nonneg q.le p) (by grw [mul_left_comm, l]), Finset.card_image_le⟩⟩
  let N : AddSubmonoid Width := ⟨⟨{Θ | ∃ N, ∀ δ > 0, ∃ 𝓜, IsNet Y (δ * s) (δ • Θ) 𝓜 ∧ 𝓜.card ≤ N}, fun ⟨M, h⟩ ⟨N, k⟩ => ⟨M * N, fun δ q =>
    have ⟨_, h, a⟩ := h δ q; have ⟨_, k, b⟩ := k δ q; ⟨_, (smul_add δ (_ : Width) _).symm ▸ h.add k, Finset.card_add_le.trans (mul_le_mul' a b)⟩⟩⟩,
      by simpa using one 0 le_rfl (by simp [p.le])⟩
  change Θ ∈ N
  rw [← Finset.univ_sum_single Θ]
  refine sum_mem fun k _ => ?_
  obtain ⟨j, l, pos⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (n * Θ k)).eventually_le_const p).and (eventually_ne_atTop 0)).exists
  convert N.nsmul_mem (one k (r := Θ k / j) (div_nonneg (nn k) j.cast_nonneg) (by rwa [← mul_div_assoc])) j
  rw [← Pi.single_smul, nsmul_eq_mul, mul_div_cancel₀ _ (by simpa)]

noncomputable abbrev atFlag : Y.Vertex := T.vertex (ofInt w * torus n 1) 0

theorem ht_atFlag (k i) : ht (atFlag T w) (ofInt w • .coord k i) = -(root k i * T.size k) := by
  have := ht_torus T (atFlag T w) (ofInt w) 1 k i
  rw [Flags.ht_basis] at this
  simp only [Pi.zero_apply, Int.cast_one, one_mul] at this; linarith

theorem ht_nonneg {k i} (ne : i ≠ pole n k) : 0 ≤ ht (atFlag T w) (ofInt w • .coord k i) := by
  simp only [ht_atFlag, root, ne, ite_false]; split <;> simp [(T.size_pos k).le]

noncomputable def order : Filling.Divisor n →ₗ[ℝ] ℝ := (atFlag T w).height - Y.gauss.height + ∑ k, T.size k • (.proj k ∘ₗ deg)

theorem order_single (w' : SL(n, ℤ)) (k i r) : order T w (.single (ofInt w' • .coord k i) r) = r * (ht (atFlag T w) (ofInt w' • .coord k i) + T.size k) := by
  simp [order, Flags.height_single _ _ r, ht_int T, -Fin.sum_univ_two, Pi.single_apply]; ring

theorem exists_first (p : 0 < s) (nn : 0 ≤ Θ) :
    ∃ 𝓜, IsNet Y s Θ 𝓜 ∧ ∀ m ∈ 𝓜, 0 ≤ order T w m ∧ ∀ k, T.size k * (deg m k - m (ofInt w • .pole n k)) ≤ order T w m := by
  refine exists_net T (fun _ => w) ⟨⟨{m | 0 ≤ order T w m ∧ ∀ k, T.size k * (deg m k - m (ofInt w • .pole n k)) ≤ order T w m},
    fun a b => ⟨by simpa using add_nonneg a.1 b.1, fun k => ?_⟩⟩, by simp⟩ (fun k i r nn => ?_) p nn
  · simp only [_root_.map_add, Pi.add_apply, Finsupp.add_apply]; linarith [a.2 k, b.2 k]
  have z (j) := mul_nonneg (T.size_pos j).le (Finsupp.single_nonneg (i := ofInt w • Wall.coord k i).2 nn (ofInt w • .pole n j))
  have h : 0 ≤ order T w (.single (ofInt w • .coord k i) r) ∧
      T.size k * (r - Finsupp.single (ofInt w • Wall.coord k i) r (ofInt w • .pole n k)) ≤ order T w (.single (ofInt w • .coord k i) r) := by
    rw [order_single]
    obtain rfl | ne := eq_or_ne i (pole n k)
    · simp [ht_atFlag]
    · constructor <;> nlinarith [ht_nonneg T w ne, T.size_pos k, z k]
  refine ⟨h.1, fun j => ?_⟩
  obtain rfl | ne := eq_or_ne j k
  exacts [by simpa using h.2, le_trans (by simpa [ne] using z j) h.1]

theorem exists_second (p : 0 < s) (nn : 0 ≤ Θ) : ∃ 𝓜, IsNet Y s Θ 𝓜 ∧ ∀ m ∈ 𝓜, order T w m = 0 := by
  choose u e using fun k => exists_mat k (updateRow 1 (pole n k) (∑ j, (1 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) j)) (by rw [det_updateRow_sum]; simp)
  refine exists_net T (w * u ·) (LinearMap.ker (order T w)).toAddSubmonoid (fun k i r _ => (order_single ..).trans (mul_eq_zero_of_right _ ?_)) p nn
  have z : ht (atFlag T w) (ofInt w • .pole n k) = -T.size k := by simp [ht_atFlag]
  have f : (ofInt (u k) • Wall.coord k i).form = Function.update (Pi.single i 1) (pole n k) 1 := funext fun j => by
    rw [e, updateRow_apply, Function.update_apply, Finset.sum_apply]; split <;> simp [Matrix.one_apply, Pi.single_apply]
  obtain rfl | ne := eq_or_ne i (pole n k)
  · rw [_root_.map_mul, mul_smul, show ofInt (u k) • Wall.pole n k = .pole n k from Wall.ext rfl (f.trans (Function.update_idem ..)), z, neg_add_cancel]
  have eq : Wall.mat k (ofInt (w * u k)) *ᵥ Pi.single i 1 = Wall.mat k (ofInt w) *ᵥ Pi.single (pole n k) 1 + Wall.mat k (ofInt w) *ᵥ Pi.single i 1 := by
    rw [_root_.map_mul, _root_.map_mul, ← mulVec_mulVec, ← mulVec_add]
    exact congrArg _ (f.trans (funext fun j => by rw [Function.update_apply]; split <;> simp_all))
  have a {t} (l : t ≤ 0) := (Flags.above_iff (k := k) (s := t) (atFlag T w) (ofInt w) i).2 (l.trans (ht_nonneg T w ne))
  have lo := ((Flags.above_iff _ _ _).2 z.ge).add T (a (neg_nonpos.2 (T.size_pos k).le))
  have hi := ((Flags.above_iff (k := k) (atFlag T w) (ofInt (w * u k)) i).2 (min_le_left _ 0)).add T
    ((a (min_le_right (ht (atFlag T w) (ofInt (w * u k) • .coord k i)) 0)).smul T (c := -1) 0 (by simp) (by simp only [Int.cast_zero, zero_mul, add_zero, le_rfl]))
  rw [← eq, Flags.above_iff] at lo
  rw [eq, neg_one_smul, add_neg_cancel_right, Flags.above_iff, z] at hi
  obtain l | l := min_le_iff.1 hi <;> linarith [T.size_pos k]

end SteinbergForms.Cover.Monomials
