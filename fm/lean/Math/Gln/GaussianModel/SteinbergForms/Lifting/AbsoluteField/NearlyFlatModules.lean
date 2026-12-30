import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.SummandModules
import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.Smith

noncomputable section

namespace SteinbergForms.Lifting.Field
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset IntegralOperators CategoryTheory RamanujanBound Amalgam
open RankTwoForms (ValuedField)
open RankTwoForms.ValuedField hiding len

variable {K : Lin} [Tensor K] [ValuedField K] {R I C : Type} [Ring R] {t : ℝ} {l : Filter I} [SmallCategory C] [Abelian C] [SemiLength C]

def IntegralOperators.copy (g : Equiv.Perm Site) : IntegralOperators K →+* IntegralOperators K :=
  (MulSemiringAction.toRingHom _ (SteinbergRankThree.Bop K) g).restrict (Absolute.integers ⊤) (Absolute.integers ⊤) fun _ h => ⟨h.1.perm g, trivial⟩

theorem IntegralOperators.val_copy (g) (a : IntegralOperators K) : val (copy g a) = (perm g).onMap (val a) := rfl
theorem IntegralOperators.graph_copy (g) (a : IntegralOperators K) : (val (copy g a)).graph = perm g (val a).graph := ((perm g).map_graph (f := val a)).symm

theorem excess_of_le₂ {α : Type*} [Lattice α] [OrderBot α] [RankLattice α] {x y : α} (l : y ≤ x) : exc x y = rk x - rk y := by rw [exc, sup_eq_left.2 l]

theorem Coef.isRank (E : Coef R C) : IsRank E.rk := by
  constructor <;> simp only [Coef.rk, ← E.hom_comp, map_add, map_zero, rank_zero, rank_comp_le_left, rank_comp_le_right, rank_add_le, implies_true]
  exact fun _ _ _ => by rw [add_comm, Category.assoc]; apply rank_frobenius

theorem big_integers_of_ringHom_rat (q : ℚ →+* IntegralOperators K) : Big (IntegralOperators K) := ⟨⟨q⟩, fun ι _ _ _ α _ a => by
  have r := isRank_rk (K := K)
  have one : rk (val (1 : IntegralOperators K)).range = 1 := SteinbergRankThree.Bop.rank_one
  obtain ⟨X, -, -, -, size⟩ := (IsRich.out (k := K)).exists_between (N' := (⊥ : K.Sub Unit)) (N := ⊤) (t := (Fintype.card ι)⁻¹) trivial trivial bot_le (by simp)
    (by simpa using Nat.cast_inv_le_one _)
  obtain ⟨e, i, rfl⟩ := exists_proj X
  have key (s : Finset ι) : ∃ (x y : ι → IntegralOperators K) (f : _), f * f = f ∧ ∑ i ∈ s, x i * y i + f = 1 ∧ rk (val f).range = 1 - #s * (Fintype.card ι : ℝ)⁻¹ ∧
      ∀ i ∈ s, x i * e = x i ∧ f * x i = 0 ∧ y i * f = 0 ∧ ∀ j ∈ s, y i * x j = if i = j then e else 0 := by
    induction s using Finset.induction with
    | empty => exact ⟨0, 0, 1, by simp, by simp, one.trans (by simp), by simp⟩
    | insert k s n h =>
      obtain ⟨x, y, f, j, sum, z, h⟩ := h
      obtain ⟨u, v, w⟩ := exists_factor i j (by
        rw [z, size, le_sub_iff_add_le, ← one_add_mul, mul_inv_le_iff₀ (by positivity), one_mul, add_comm]; exact_mod_cast card_lt_univ_of_notMem n)
      obtain ⟨u, v, w, a, b, c, d⟩ : ∃ u v, u * v = e ∧ v * e = v ∧ e * u = u ∧ f * v = v ∧ u * f = u :=
        ⟨e * u * f, f * v * e, by grind, by grind, by grind, by grind, by grind⟩
      have p : v * u * (v * u) = v * u := by grind
      have rank : rk (val (v * u)).range = rk (val e).range := le_antisymm ((r.left ..).trans (a ▸ r.right ..))
        ((show u * (v * u) * v = e by grind) ▸ (r.left ..).trans (r.right ..))
      have split := r.split (a := f) p ⟨v * u, by grind⟩
      rw [sub_mul, one_mul, mul_assoc, d] at split
      have ne {i} (m : i ∈ s) : i ≠ k := ne_of_mem_of_not_mem m n
      refine ⟨Function.update x k v, Function.update y k u, f - v * u, by rw [sub_mul, mul_sub, mul_sub, p, j, ← mul_assoc, c, mul_assoc, d, sub_self, sub_zero], ?_, by rw [card_insert_of_notMem n]; push_cast; linarith, ?_⟩
      · rw [sum_insert n, sum_congr rfl fun i m => by rw [Function.update_of_ne (ne m), Function.update_of_ne (ne m)], ← sum]; simp; abel
      have ux {i} (m : i ∈ s) : u * x i = 0 := by rw [← d, mul_assoc, (h i m).2.1, mul_zero]
      have yv {i} (m : i ∈ s) : y i * v = 0 := by rw [← c, ← mul_assoc, (h i m).2.2.1, zero_mul]
      simp +contextual [ne, (ne _).symm, h, ux, yv, sub_mul, mul_sub, mul_assoc v, ← mul_assoc u, ← mul_assoc (y _), w, a, b, c, d]
  obtain ⟨x, y, f, -, sum, z, h⟩ := key univ
  obtain rfl : f = 0 := Subtype.ext (SteinbergRankThree.Bop.rank_eq_zero.1 (z.trans (by simp)))
  have u : IsUnits fun i j => x i * y j := ⟨fun a b c d => by
    rw [mul_assoc, ← mul_assoc (y b), (h b (by simp)).2.2.2 c (by simp)]; split_ifs <;> simp [← mul_assoc, h], by simpa using sum⟩
  obtain ⟨S, c, o, p⟩ := Site.exists_large ((eventually_all.2 fun i => eventually_on (val (a i)).graph).and
    (eventually_all.2 fun i => eventually_all.2 fun j => eventually_on (val (x i * y j)).graph))
  obtain ⟨g, d⟩ := Site.exists_disjoint c c
  exact ⟨_, u.map (copy g), fun k i j => IntegralOperators.commute (o k) (graph_copy g (x i * y j) ▸ On.compl (On.image (p i j) g) d)⟩⟩

namespace IsRank

theorem const_mul {r : R → ℝ} (h : IsRank r) (p : 0 ≤ t) : IsRank fun x => t * r x := by
  simpa using add_mul (r := 0) (by constructor <;> simp) h p

theorem limit [l.NeBot] {r : I → R → ℝ} {r' : R → ℝ} (h : ∀ i, IsRank (r i)) (t : ∀ x, Tendsto (r · x) l (𝓝 (r' x))) : IsRank r' :=
  ⟨tendsto_nhds_unique (t 0) (by simp [(h _).zero]), fun _ _ => le_of_tendsto_of_tendsto' (t _) (t _) fun i => (h i).left ..,
    fun _ _ => le_of_tendsto_of_tendsto' (t _) (t _) fun i => (h i).right .., fun _ _ => le_of_tendsto_of_tendsto' (t _) ((t _).add (t _)) fun i => (h i).add ..,
    fun _ _ _ => le_of_tendsto_of_tendsto' ((t _).add (t _)) ((t _).add (t _)) fun i => (h i).frobenius ..⟩

theorem antitone {r : R → ℝ} (h : IsRank r) (x) : Antitone fun i : ℕ => r (x ^ i) - r (x ^ (i + 1)) := antitone_nat_of_succ_le fun i => by
  have := h.frobenius x (x ^ i) x
  simp only [← pow_succ, ← pow_succ'] at this; linarith

variable {r r' : IntegralOperators K → ℝ} (h : IsRank r)
include h

theorem congr {a b : IntegralOperators K} (e : a.lattice = b.lattice) : r a = r b := (h.mono (dvd_iff.2 e.le)).antisymm (h.mono (dvd_iff.2 e.ge))

theorem power_pow (p : 0 ≤ t) (n : ℕ) : r (power K t ^ n) = r (power K (n * t)) := h.congr (by rw [lattice_power_pow p, lattice_power (by positivity)])

theorem le_of_flat (k : IsRank r') (p : 0 ≤ t) (f : ∀ i ≤ (2 : ℕ), r (power K t ^ i) = 1 - i / 2) (g : ∀ i ≤ (2 : ℕ), r' (power K t ^ i) = 1 - i / 2) (a) : r a ≤ r' a := by
  refine ge_of_tendsto (f := fun n : ℕ => r' a + 2⁻¹ / n * rk (val a).range)
    (by simpa using ((tendsto_const_div_atTop_nhds_zero_nat (2⁻¹ : ℝ)).mul_const (rk (val a).range)).const_add (r' a)) ((eventually_gt_atTop 0).mono fun n q => ?_)
  have lin {r} (h : IsRank r) (f : ∀ i ≤ (2 : ℕ), r (power K t ^ i) = 1 - i / 2) (i) (l : i ≤ n + n) : r (power K (i * (t / n))) = 1 - i * (2⁻¹ / n) := by
    have m := h.antitone (power K (t / n))
    have v i (l : i ≤ 2) : r (power K (t / n) ^ (i * n)) = 1 - i / 2 := by
      rw [← f i l, h.power_pow p, h.power_pow (by positivity)]; congr 2; push_cast; field_simp
    rw [← h.power_pow (by positivity)]
    have s := sum_range_sub' fun i => r (power K (t / n) ^ i)
    generalize power K (t / n) = x at *
    generalize (fun i : ℕ => r (x ^ i) - r (x ^ (i + 1))) = d at *
    have a := v 0; have b := v 1; have c := v 2
    simp [two_mul] at a b c
    simp only [pow_zero, a] at s
    have e := (sum_eq_sum_iff_of_le (s := range n) fun i _ => m (Nat.le_add_left i n)).1 (by linarith [sum_range_add d n n, s n, s (n + n)])
    have one i (l : i ≤ n) : d i = d 0 := (m i.zero_le).antisymm ((e 0 (by simpa)).ge.trans (m l))
    have sum i (l : i ≤ n + n) : 1 - r (x ^ i) = i * d 0 := by
      rw [← s, sum_eq_card_nsmul (b := d 0) fun j k => ?_]; simp
      obtain u | ⟨j, rfl⟩ := (le_total j n).imp_right Nat.exists_eq_add_of_le
      exacts [one j u, (e j (by grind)).trans (one j (by grind))]
    rw [show 2⁻¹ / (n : ℝ) = d 0 from (div_eq_iff (by positivity)).2 (by linarith [sum n (by simp)]), ← sum i l, sub_sub_cancel]
  refine h.le_of_power (k.add_mul isRank_rk (by positivity)) (t := t / n) (by positivity) (n := n + n) ?_ (fun i l => ?_) a
  · rw [lin h f _ le_rfl]; push_cast; field_simp; ring
  rw [lin h f i l.le, lin k g _ l, show (val (power K _)).range = ⊤ from top_unique fun y _ => mem_range.2 ((scalarMap_bijective _).2 y)]
  simp; linarith

theorem le_generic (a) : r a ≤ rk (val a).range * r 1 := by
  obtain ⟨e, i, k⟩ := exists_proj (val a).range
  have z x : r (power K 0 * x) = r x := h.congr (by simp [lattice_power_mul])
  rw [← k, ← z 1, mul_one, ← h.power_mul _ i, z]; exact h.mono ⟨a, ((mul_eq_right i).2 k.ge).symm⟩

theorem generic_le (p : 0 ≤ t) (a : IntegralOperators K) : rk (lead t a.lattice) * r (power K t) ≤ r a := by
  obtain ⟨X, s⟩ := exists_isStage t a.lattice
  obtain ⟨e, i, rfl⟩ := exists_proj X
  rw [← s.red_eq, red.rk_eq, ← h.power_mul _ i]
  exact h.mono (dvd_iff.2 (by rw [lattice_power_mul p, lattice_proj i]; exact s.low))

end IsRank

theorem tendsto_generic {r : I → IntegralOperators K → ℝ} (h : ∀ i, IsRank (r i)) (one : ∀ᶠ i in l, r i 1 = 1) (k : ∀ t ≥ 0, Tendsto (r · (power K t)) l (𝓝 1)) (a) :
    Tendsto (r · a) l (𝓝 (rk (val a).range)) := by
  refine tendsto_order.2 ⟨fun x lt => ?_, fun x lt => one.mono fun i e => ((h i).le_generic a).trans_lt (by rwa [e, mul_one])⟩
  obtain ⟨t, lt, p⟩ := (((ValuedField.tendsto_lead_atTop a.lattice).eventually_const_lt (u := x) (by simpa [lattice] using lt)).and (eventually_ge_atTop 0)).exists
  exact (((k t p).const_mul (rk (lead t a.lattice))).eventually_const_lt (u := x) (by rwa [mul_one])).mono fun i lt => lt.trans_le ((h i).generic_le p a)

theorem tendsto_flat {r : I → IntegralOperators K → ℝ} {r'} (h : ∀ i, IsRank (r i)) (k : IsRank r') (p : 0 ≤ t) (one : ∀ i, r i 1 ≤ 1)
    (f : ∀ j ≤ (2 : ℕ), Tendsto (r · (power K t ^ j)) l (𝓝 (1 - j / 2))) (g : ∀ j ≤ (2 : ℕ), r' (power K t ^ j) = 1 - j / 2) (a) : Tendsto (r · a) l (𝓝 (r' a)) :=
  (tendsto_iff_ultrafilter ..).2 fun 𝒰 le => by
    have ex a : ∃ x, Tendsto (r · a) 𝒰 (𝓝 x) := ((isCompact_Icc (a := 0) (b := 1)).ultrafilter_le_nhds (𝒰.map (r · a))
      (tendsto_principal.2 (.of_forall fun i => ⟨(h i).nonneg a, ((h i).mono (one_dvd a)).trans (one i)⟩))).imp fun _ => And.right
    choose s lim using ex
    have e j (m : j ≤ 2) := tendsto_nhds_unique (lim _) ((f j m).mono_left le)
    exact ((IsRank.limit h lim).le_of_flat k p e g a).antisymm (k.le_of_flat (.limit h lim) p g e a) ▸ lim a

open SteinbergRankThree.Picard.Slices.Subquot in
variable (K) in
def generic : Coef (IntegralOperators K) (Obj K) :=
  let W : Obj K := ⟨.unit, ⊥, ⊤, bot_le⟩
  have r (x : IntegralOperators K) (y) := Maps.rel (E := W) (F := W) (φ := val x) ⟨fun _ _ => trivial, fun y (h : y = 0) => show _ = 0 by rw [h, map_zero]⟩ (x := y) trivial
  .of W (fun x => ofMap W W (val x)) (Arrow.ext fun y h => ⟨_, r 1 y, Arrow.id_rel h⟩) (fun a b => Arrow.ext fun y _ => ⟨_, r _ y, add_rel (r a y) (r b y)⟩)
    fun a b => Arrow.ext fun y _ => ⟨_, r _ y, comp_rel (r b y) (r a _)⟩

open SteinbergRankThree.Picard.Slices.Subquot in
theorem rk_generic (a) : (generic K).rk a = rk (val a).range := (rank_eq (ofMap ..)).trans <| by
  rw [Maps.range_eq (E := (generic K).obj) (F := (generic K).obj) (φ := val a) ⟨fun _ _ => trivial, fun y (h : y = 0) => (congrArg (val a) h).trans (map_zero _)⟩]
  exact (congr(rk $(sup_bot_eq (val a).range) - $(rk_bot (α := K.Sub Unit)))).trans (sub_zero _)

end SteinbergForms.Lifting.Field
