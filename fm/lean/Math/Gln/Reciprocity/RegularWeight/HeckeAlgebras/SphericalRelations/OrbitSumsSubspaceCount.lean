import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.Degrees
import Gln.Reciprocity.RegularWeight.ModuliSpaces.AutomorphyFactor.ChartData
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace UnitaryVanishing
namespace GrassmannianOrbitCount
section spread

variable {G A ι : Type} [Group G] [AddCommGroup A]

def cosetFiberCount (K : Subgroup G) (s : Finset ι) (g : ι → G) (z : G ⧸ K) : ℕ :=
  (s.filter fun i => ((g i : G ⧸ K)) = z).card

theorem out_eq (K : Subgroup G) (f : G → A) (hf : IsRightInvariantUnder K f) (x y : G) :
    f (x * (y : G ⧸ K).out) = f (x * y) := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K y
  rw [hk, ← mul_assoc]; exact hf _ _ k.2

theorem sum_fib (K : Subgroup G) (s : Finset ι) (g : ι → G) (O : Finset (G ⧸ K))
    (h1 : ∀ i ∈ s, ((g i : G ⧸ K)) ∈ O) (f : G → A) (hf : IsRightInvariantUnder K f) (x : G) :
    ∑ i ∈ s, f (x * g i) = ∑ z ∈ O, cosetFiberCount K s g z • f (x * z.out) := by
  rw [← Finset.sum_fiberwise_of_maps_to h1]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [cosetFiberCount, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2.symm, out_eq K f hf]

theorem cnt_smul (K : Subgroup G) (s : Finset ι) (g : ι → G)
    (h3 : ∀ k ∈ K, ∀ h : G → ℤ, IsRightInvariantUnder K h → ∑ i ∈ s, h (k * g i) = ∑ i ∈ s, h (g i))
    {k : G} (hk : k ∈ K) (z : G ⧸ K) : cosetFiberCount K s g (k • z) = cosetFiberCount K s g z := by
  let h : G → ℤ := fun y => if ((y : G ⧸ K)) = z then 1 else 0
  have hh : IsRightInvariantUnder K h := fun y k' hk' => by
    simp only [h, QuotientGroup.mk_mul_of_mem y hk']
  have e := h3 k⁻¹ (inv_mem hk) h hh
  simp only [h, Finset.sum_boole] at e
  have e2 : ∀ i, (((k⁻¹ * g i : G) : G ⧸ K) = z) ↔ (((g i : G) : G ⧸ K) = k • z) := fun i => by
    rw [show (((k⁻¹ * g i : G) : G ⧸ K)) = k⁻¹ • ((g i : G) : G ⧸ K) from rfl, inv_smul_eq_iff]
  simp only [e2] at e
  exact_mod_cast e

theorem fib_gen (K : Subgroup G) (s : Finset ι) (g : ι → G) (O : Set (G ⧸ K)) (hO : O.Finite)
    (h1 : ∀ i ∈ s, ((g i : G ⧸ K)) ∈ O) (h2 : ∀ z ∈ O, ∀ z' ∈ O, ∃ k ∈ K, z' = k • z)
    (h3 : ∀ k ∈ K, ∀ h : G → ℤ, IsRightInvariantUnder K h → ∑ i ∈ s, h (k * g i) = ∑ i ∈ s, h (g i))
    (n : ℕ) (hn : n * O.ncard = s.card) (f : G → A) (hf : IsRightInvariantUnder K f) (x : G) :
    ∑ i ∈ s, f (x * g i) = n • ∑ᶠ z ∈ O, f (x * z.out) := by
  have h1' : ∀ i ∈ s, ((g i : G ⧸ K)) ∈ hO.toFinset := fun i hi => hO.mem_toFinset.2 (h1 i hi)
  rw [finsum_mem_eq_finite_toFinset_sum _ hO, sum_fib K s g hO.toFinset h1' f hf, Finset.smul_sum]
  rcases O.eq_empty_or_nonempty with h0 | ⟨z₀, hz₀⟩
  · have : hO.toFinset = ∅ := by simp [h0]
    rw [this]; simp
  have hc : ∀ z ∈ O, cosetFiberCount K s g z = cosetFiberCount K s g z₀ := fun z hz => by
    obtain ⟨k, hk, rfl⟩ := h2 z₀ hz₀ z hz
    exact cnt_smul K s g h3 hk z₀
  have hcard : s.card = O.ncard * cosetFiberCount K s g z₀ := by
    rw [Finset.card_eq_sum_card_fiberwise h1', Set.ncard_eq_toFinset_card O hO, ← smul_eq_mul,
      ← Finset.sum_const]
    exact Finset.sum_congr rfl fun z hz => hc z (hO.mem_toFinset.1 hz)
  have hpos : 0 < O.ncard := (Set.ncard_pos hO).2 ⟨z₀, hz₀⟩
  have hn' : cosetFiberCount K s g z₀ = n := by
    rw [hcard, mul_comm] at hn
    exact (Nat.eq_of_mul_eq_mul_left hpos hn).symm
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [hc z (hO.mem_toFinset.1 hz), hn']

end spread
section QuotientCount
open UnitarySimilitudeShimura.CC

def qn (q n : ℕ) : ℕ := ∑ i ∈ Finset.range n, q ^ i

theorem flagCount_succ (q m : ℕ) : fullFlagCount q (m + 1) = fullFlagCount q m * qn q (m + 1) := Finset.prod_range_succ _ _

theorem flg_zero_eq_one (q : ℕ) : fullFlagCount q 0 = 1 := rfl

theorem qn_add_eq_add_pow_mul (q a b : ℕ) : qn q (a + b) = qn q a + q ^ a * qn q b := by
  simp only [qn, Finset.sum_range_add, pow_add, Finset.mul_sum]

variable {k : Type} [Field k] [Fintype k]

theorem card_subspaces_dim_zero (m : ℕ) : (subs k m 0).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨⊥, ?_⟩
  ext S
  simp [mem_subspacesOfDim_iff, Submodule.finrank_eq_zero]

theorem card_subspaces_eq_zero_of_lt {m d : ℕ} (h : m < d) : (subs k m d).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro S hS
  have h1 := Submodule.finrank_le S
  rw [Module.finrank_fin_fun, mem_subspacesOfDim_iff.1 hS] at h1
  omega

theorem card_rec (m d : ℕ) :
    (subs k (m + 1) (d + 1)).card = (subs k m d).card + Fintype.card k ^ (d + 1) * (subs k m (d + 1)).card := by
  have e := sum_map_tailProjection (k := k) (m := m) (fun _ => (1 : ℕ)) (d + 1)
  have e1 : subspacesOfDimPred k m (d + 1) = subs k m d := by
    ext S; simp [mem_subspacesOfDim_iff, mem_subspacesOfDimPred]
  simp only [Finset.sum_const, smul_eq_mul, mul_one, e1] at e
  exact e

theorem card_subspaces_mul_flg (m : ℕ) : ∀ d ≤ m,
    (subs k m d).card * fullFlagCount (Fintype.card k) d * fullFlagCount (Fintype.card k) (m - d) = fullFlagCount (Fintype.card k) m := by
  induction m with
  | zero =>
    intro d hd
    obtain rfl : d = 0 := by omega
    simp [card_subspaces_dim_zero, flg_zero_eq_one]
  | succ m ih =>
    intro d hd
    rcases d with _ | d
    · simp [card_subspaces_dim_zero, flg_zero_eq_one]
    set q := Fintype.card k
    have t1 : (subs k m d).card * fullFlagCount q (d + 1) * fullFlagCount q (m - d) = fullFlagCount q m * qn q (d + 1) := by
      rw [flagCount_succ, ← ih d (by omega)]; ring
    have t2 : (subs k m (d + 1)).card * fullFlagCount q (d + 1) * fullFlagCount q (m - d) = fullFlagCount q m * qn q (m - d) := by
      rcases Nat.lt_or_ge d m with h | h
      · obtain ⟨e, he⟩ : ∃ e, m - d = e + 1 := ⟨m - d - 1, by omega⟩
        have := ih (d + 1) h
        rw [show m - (d + 1) = e by omega] at this
        rw [he, flagCount_succ q e, ← this]; ring
      · rw [card_subspaces_eq_zero_of_lt (by omega), show m - d = 0 by omega]; simp [qn]
    have hq : qn q (m + 1) = qn q (d + 1) + q ^ (d + 1) * qn q (m - d) := by
      rw [← qn_add_eq_add_pow_mul]; congr 1; omega
    rw [card_rec, show m + 1 - (d + 1) = m - d by omega, flagCount_succ q m, hq]
    calc ((subs k m d).card + q ^ (d + 1) * (subs k m (d + 1)).card) * fullFlagCount q (d + 1) * fullFlagCount q (m - d)
        = (subs k m d).card * fullFlagCount q (d + 1) * fullFlagCount q (m - d) +
          q ^ (d + 1) * ((subs k m (d + 1)).card * fullFlagCount q (d + 1) * fullFlagCount q (m - d)) := by ring
      _ = fullFlagCount q m * (qn q (d + 1) + q ^ (d + 1) * qn q (m - d)) := by rw [t1, t2]; ring

end QuotientCount
section orbit
open IwahoriModel (Rank LocalGL₃ KLf DegOne)
open UnitarySimilitudeShimura.CC
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

theorem lam_T (hd : DegOne u l) (j : ℕ) : lam u l hl j ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ u (2 * Rank.r) j := by
  refine ⟨1, mem_integralGL_iff.1 (one_mem _), 1, mem_integralGL_iff.1 (one_mem _), (l : DefiniteUnitaryGroup.Ew E u), hd.2, ?_⟩
  show Matrix.diagonal _ = _
  rw [Units.val_one, Matrix.one_mul, Matrix.mul_one]
  congr 1; funext i
  by_cases h : (i : ℕ) < j
  · simp [h]
  · simp [h]

theorem orb_eq (hd : DegOne u l) (j : ℕ) :
    MulAction.orbit (KLf u) ((lam u l hl j : LocalGL₃ u) : LocalGL₃ u ⧸ KLf u) =
      {δ : LocalGL₃ u ⧸ KLf u | δ.out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ u (2 * Rank.r) j} := by
  ext δ
  simp only [Set.mem_ofPred_eq, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨k', hk'⟩ := QuotientGroup.mk_out_eq_mul (KLf u) ((k : LocalGL₃ u) * lam u l hl j)
    have e : (k • ((lam u l hl j : LocalGL₃ u) : LocalGL₃ u ⧸ KLf u)) =
        (((k : LocalGL₃ u) * lam u l hl j : LocalGL₃ u) : LocalGL₃ u ⧸ KLf u) := rfl
    rw [e, hk']
    exact UnitarySimilitudeShimura.LocalHeckeLift.mul_mem_Tset_right k'.2 (UnitarySimilitudeShimura.LocalHeckeLift.mul_mem_Tset_left k.2 (lam_T hd j))
  · intro h
    obtain ⟨a, ha, b, hb, e⟩ := UnitarySimilitudeShimura.LocalHeckeLift.exists_eq_mul_mul_of_mem_Tset h (lam_T (hl := hl) hd j)
    refine ⟨⟨a, ha⟩, ?_⟩
    conv_rhs => rw [← QuotientGroup.out_eq' δ]
    rw [e]
    exact (QuotientGroup.mk_mul_of_mem (a * lam u l hl j) hb).symm

theorem orb_ncard (hd : DegOne u l) {j : ℕ} (hj : j ≤ 2 * Rank.r) :
    (MulAction.orbit (KLf u) ((lam u l hl j : LocalGL₃ u) : LocalGL₃ u ⧸ KLf u)).ncard =
      (subs (kw u) (2 * Rank.r) (2 * Rank.r - j)).card := by
  have e := finsum_Tset_eq_sum_subspaces (w := u) (N := 2 * Rank.r) hj (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at e
  rw [← e, orb_eq hd j, ← finsum_one]
  refine finsum_congr fun δ => ?_
  by_cases h : δ.out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ u (2 * Rank.r) j <;> simp [h]

theorem grass (hd : DegOne u l) {j : ℕ} (hj : j ≤ 2 * Rank.r) :
    (MulAction.orbit (KLf u) ((lam u l hl j : LocalGL₃ u) : LocalGL₃ u ⧸ KLf u)).ncard * fullFlagCount l j * fullFlagCount l (2 * Rank.r - j) =
      fullFlagCount l (2 * Rank.r) := by
  have := card_subspaces_mul_flg (k := kw u) (2 * Rank.r) (2 * Rank.r - j) (by omega)
  rw [card_residueField_eq, hd.1, show 2 * Rank.r - (2 * Rank.r - j) = j by omega] at this
  rw [orb_ncard hd hj, mul_right_comm]; exact this

end orbit
end GrassmannianOrbitCount
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace UnitaryVanishing
namespace IwahoriCosetFibreCard
open IwahoriModel (Rank LocalGL₃ KLf DegOne)
open IwahoriElementaryMatrices IwahoriRowReduction
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

theorem maximal_eq_integral : MxH u l hl = KLf u := by
  ext k; simp [ParahoricSubgroup]

theorem iwahori_le_maximal_of_degOne (hc : LevelDoubleCosetDecomposition) (hd : DegOne u l) : IwH u l hl ≤ MxH u l hl := fun k hk => by
  rw [maximal_eq_integral]; exact ((memIw hc hd k).1 hk).1

theorem one_int (x y : Ixh) : Valued.v ((1 : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) x y) ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem cut_int (j : ℕ) (M : PairAcrossCut j → DefiniteUnitaryGroup.Ew E u) (hM : ∀ p, Valued.v (M p) ≤ 1) (x y : Ixh) :
    Valued.v (cutMatrix j M x y) ≤ 1 := by
  simp only [cutMatrix, Matrix.of_apply]; split_ifs <;> simp [hM]

theorem upperUnipotent_mem_integral (j : ℕ) (M : PairAcrossCut j → DefiniteUnitaryGroup.Ew E u) (hM : ∀ p, Valued.v (M p) ≤ 1) : upU j M ∈ KLf u := by
  refine UnitarySimilitudeShimura.CC.mem_integralGL_iff.2 ⟨fun x y => ?_, fun x y => ?_⟩
  · show Valued.v (((1 : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) + cutMatrix j M) x y) ≤ 1
    rw [Matrix.add_apply]; exact int_add (one_int x y) (cut_int j M hM x y)
  · show Valued.v (((1 : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) - cutMatrix j M) x y) ≤ 1
    rw [Matrix.sub_apply]; exact int_sub (one_int x y) (cut_int j M hM x y)

theorem isLevelVertex_all_of_le {j : ℕ} (hj : j ≤ 2 * Rank.r) : IsLevelVertex sAll j := by
  rcases Nat.eq_zero_or_pos j with h | h
  · exact Or.inl h
  rcases Nat.lt_or_ge j (2 * Rank.r) with h' | h'
  · exact Or.inr (Or.inr ⟨⟨h, h'⟩, h'⟩)
  · exact Or.inr (Or.inl (by omega))

variable (u l hl) in
def iwahoriCosetIndexSet (hc : LevelDoubleCosetDecomposition) (hd : DegOne u l) (j : ℕ) : Finset ((LocalGL₃ u ⧸ IwH u l hl) × (PairAcrossCut j → Fin l)) :=
  ((hc E u l hl hd ∅).2.1 sAll 1).toFinset ×ˢ Finset.univ

variable (u l hl) in
def gS (j : ℕ) (p : (LocalGL₃ u ⧸ IwH u l hl) × (PairAcrossCut j → Fin l)) : LocalGL₃ u := p.1.out * upR u l hl j p.2

theorem rep (hc : LevelDoubleCosetDecomposition) (hd : DegOne u l) {A : Type} [AddCommGroup A] (f : LocalGL₃ u → A)
    (hf : IsRightInvariantUnder (MxH u l hl) f) {j : ℕ} (hj : j ≤ 2 * Rank.r) (x : LocalGL₃ u) :
    opP u l hl (opU u l hl j f) x = ∑ p ∈ iwahoriCosetIndexSet u l hl hc hd j, f (x * gS u l hl j p) := by
  have hfI : IsRightInvariantUnder (IwH u l hl) f := fun y k hk => hf y k (iwahori_le_maximal_of_degOne hc hd hk)
  show (∑ᶠ c ∈ MulAction.orbit (MxH u l hl) ((1 : LocalGL₃ u) : LocalGL₃ u ⧸ IwH u l hl), opU u l hl j f (x * c.out)) = _
  rw [finsum_mem_eq_finite_toFinset_sum _ ((hc E u l hl hd ∅).2.1 sAll 1), iwahoriCosetIndexSet, Finset.sum_product]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Eq.trans ((hc E u l hl hd sAll).2.2 A f j (isLevelVertex_all_of_le hj) hfI (x * c.out)).1 ?_
  refine Finset.sum_congr rfl fun N _ => ?_
  simp only [gS, mul_assoc]

theorem mem_O (hc : LevelDoubleCosetDecomposition) (hd : DegOne u l) {j : ℕ} (p : (LocalGL₃ u ⧸ IwH u l hl) × (PairAcrossCut j → Fin l))
    (hp : p ∈ iwahoriCosetIndexSet u l hl hc hd j) :
    ((gS u l hl j p : LocalGL₃ u) : LocalGL₃ u ⧸ MxH u l hl) ∈
      MulAction.orbit (MxH u l hl) ((lam u l hl j : LocalGL₃ u) : LocalGL₃ u ⧸ MxH u l hl) := by
  obtain ⟨hp1, -⟩ := Finset.mem_product.1 hp
  obtain ⟨k, hk⟩ := (Set.Finite.mem_toFinset _).1 hp1
  have e : p.1 = ((k : LocalGL₃ u) : LocalGL₃ u ⧸ IwH u l hl) := by
    rw [← hk]; show ((((k : LocalGL₃ u) * 1 : LocalGL₃ u)) : LocalGL₃ u ⧸ IwH u l hl) = _; rw [mul_one]
  have hout : p.1.out ∈ MxH u l hl := by
    obtain ⟨ι, hι⟩ := QuotientGroup.mk_out_eq_mul (IwH u l hl) (k : LocalGL₃ u)
    rw [e, hι]; exact mul_mem k.2 (iwahori_le_maximal_of_degOne hc hd ι.2)
  refine ⟨⟨p.1.out * upU j (fun x => (((p.2 x).val : ℕ) : DefiniteUnitaryGroup.Ew E u)),
    mul_mem hout (by rw [maximal_eq_integral]; exact upperUnipotent_mem_integral _ _ (fun _ => int_nat _))⟩, ?_⟩
  show (((p.1.out * upU j (fun x => (((p.2 x).val : ℕ) : DefiniteUnitaryGroup.Ew E u)) * lam u l hl j : LocalGL₃ u)) : LocalGL₃ u ⧸ MxH u l hl) = _
  simp only [gS, upR, mul_assoc]

theorem trans_O {j : ℕ} (z : LocalGL₃ u ⧸ MxH u l hl)
    (hz : z ∈ MulAction.orbit (MxH u l hl) ((lam u l hl j : LocalGL₃ u) : LocalGL₃ u ⧸ MxH u l hl))
    (z' : LocalGL₃ u ⧸ MxH u l hl)
    (hz' : z' ∈ MulAction.orbit (MxH u l hl) ((lam u l hl j : LocalGL₃ u) : LocalGL₃ u ⧸ MxH u l hl)) :
    ∃ k ∈ MxH u l hl, z' = k • z := by
  obtain ⟨a, rfl⟩ := hz
  obtain ⟨b, rfl⟩ := hz'
  refine ⟨(b : LocalGL₃ u) * (a : LocalGL₃ u)⁻¹, mul_mem b.2 (inv_mem a.2), ?_⟩
  show (b : LocalGL₃ u) • ((lam u l hl j : LocalGL₃ u) : LocalGL₃ u ⧸ MxH u l hl) =
    ((b : LocalGL₃ u) * (a : LocalGL₃ u)⁻¹) • ((a : LocalGL₃ u) • ((lam u l hl j : LocalGL₃ u) : LocalGL₃ u ⧸ MxH u l hl))
  rw [smul_smul, inv_mul_cancel_right]

theorem inv_S (hc : LevelDoubleCosetDecomposition) (hd : DegOne u l) {j : ℕ} (hj : j ≤ 2 * Rank.r) {k : LocalGL₃ u} (hk : k ∈ MxH u l hl)
    (h : LocalGL₃ u → ℤ) (hh : IsRightInvariantUnder (MxH u l hl) h) :
    ∑ p ∈ iwahoriCosetIndexSet u l hl hc hd j, h (k * gS u l hl j p) = ∑ p ∈ iwahoriCosetIndexSet u l hl hc hd j, h (gS u l hl j p) := by
  have e1 := rep hc hd h hh hj k
  have e2 := rep hc hd h hh hj 1
  simp only [one_mul] at e2
  rw [← e1, ← e2]
  have hI : IsRightInvariantUnder (IwH u l hl) (opU u l hl j h) :=
    rInv_doubleCosetOperator _ _ _ _ (fun y k' hk' => hh y k' (iwahori_le_maximal_of_degOne hc hd hk'))
  have := rInv_doubleCosetOperator (MxH u l hl) (IwH u l hl) 1 (opU u l hl j h) hI 1 k hk
  rw [one_mul] at this; exact this

theorem card_cut {j : ℕ} (hj : j ≤ 2 * Rank.r) : Fintype.card (PairAcrossCut j) = j * (2 * Rank.r - j) := by
  rw [Fintype.card_subtype]
  have e : (Finset.univ.filter fun x : Ixh × Ixh => x.1.val < j ∧ j ≤ x.2.val) =
      (Finset.univ.filter fun a : Ixh => a.val < j) ×ˢ (Finset.univ.filter fun b : Ixh => j ≤ b.val) := by
    ext x; simp
  have h1 : (Finset.univ.filter fun a : Ixh => a.val < j).card = j := by
    rw [Fin.card_filter_val_lt]; omega
  have h2 : (Finset.univ.filter fun b : Ixh => j ≤ b.val).card = 2 * Rank.r - j := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Ixh)) (fun a : Ixh => a.val < j)
    simp only [not_lt, Finset.card_univ, Fintype.card_fin] at this
    omega
  rw [e, Finset.card_product, h1, h2]

theorem card_S (hc : LevelDoubleCosetDecomposition) (hd : DegOne u l)
    (hidx : ∀ {A : Type} [AddCommGroup A] (f : LocalGL₃ u → A), IsRightInvariantUnder (MxH u l hl) f → opP u l hl f = fullFlagCount l (2 * Rank.r) • f)
    {j : ℕ} (hj : j ≤ 2 * Rank.r) : (iwahoriCosetIndexSet u l hl hc hd j).card = fullFlagCount l (2 * Rank.r) * l ^ (j * (2 * Rank.r - j)) := by
  rw [iwahoriCosetIndexSet, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, card_cut hj]
  congr 1
  have e := congrFun (hidx (A := ℤ) (fun _ => (1 : ℤ)) (fun _ _ _ => rfl)) 1
  change (∑ᶠ c ∈ MulAction.orbit (MxH u l hl) ((1 : LocalGL₃ u) : LocalGL₃ u ⧸ IwH u l hl), (1 : ℤ)) = fullFlagCount l (2 * Rank.r) • (1 : ℤ) at e
  rw [finsum_mem_eq_finite_toFinset_sum _ ((hc E u l hl hd ∅).2.1 sAll 1), Finset.sum_const, nsmul_one, nsmul_one] at e
  exact_mod_cast e


theorem fib_of (hc : LevelDoubleCosetDecomposition) (hd : DegOne u l)
    (hidx : ∀ {A : Type} [AddCommGroup A] (f : LocalGL₃ u → A), IsRightInvariantUnder (MxH u l hl) f → opP u l hl f = fullFlagCount l (2 * Rank.r) • f)
    {A : Type} [AddCommGroup A] (f : LocalGL₃ u → A) (hf : IsRightInvariantUnder (MxH u l hl) f) (j : ℕ) (hj : j ≤ 2 * Rank.r) :
    opP u l hl (opU u l hl j f) =
      (l ^ (j * (2 * Rank.r - j)) * fullFlagCount l j * fullFlagCount l (2 * Rank.r - j)) • opT u l hl j f := by
  funext x
  rw [rep hc hd f hf hj x]
  have hO := (hc E u l hl hd ∅).2.1 ∅ (lam u l hl j)
  have hn : (l ^ (j * (2 * Rank.r - j)) * fullFlagCount l j * fullFlagCount l (2 * Rank.r - j)) *
      (MulAction.orbit (MxH u l hl) ((lam u l hl j : LocalGL₃ u) : LocalGL₃ u ⧸ MxH u l hl)).ncard =
      (iwahoriCosetIndexSet u l hl hc hd j).card := by
    have g := GrassmannianOrbitCount.grass (hl := hl) hd hj
    rw [← maximal_eq_integral (hl := hl)] at g
    rw [card_S hc hd hidx hj, ← g]; ring
  rw [GrassmannianOrbitCount.fib_gen (MxH u l hl) _ (gS u l hl j) _ hO (fun p hp => mem_O hc hd p hp) trans_O
    (fun k hk h hh => inv_S hc hd hj hk h hh) _ hn f hf x]
  rfl

end IwahoriCosetFibreCard
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
variable [Rank]
namespace HeckeCosetCount
open IwahoriElementaryMatrices IwahoriRowReduction
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

instance isEmpty_pairAcrossCut_zero : IsEmpty (PairAcrossCut 0) := ⟨fun p => Nat.not_lt_zero _ p.2.1⟩

theorem lam_zero : lam u l hl 0 = 1 := by
  ext1
  refine Matrix.ext fun x y => ?_
  show (Matrix.diagonal fun i : Ixh => (l : DefiniteUnitaryGroup.Ew E u) ^ (if i.val < 0 then (1 : ℤ) else 0)) x y = (1 : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) x y
  simp [Matrix.diagonal, Matrix.one_apply]

theorem upperUnipotent_zero (M : PairAcrossCut 0 → DefiniteUnitaryGroup.Ew E u) : upU 0 M = 1 := by
  ext1
  refine Matrix.ext fun x y => ?_
  show (1 + cutMatrix 0 M) x y = (1 : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) x y
  simp [cutMatrix]

theorem uOperator_zero_of_iwahori_invariant (hc : LevelDoubleCosetDecomposition) (hd : DegOne u l) {A : Type} [AddCommGroup A] (f : LocalGL₃ u → A)
    (hf : IsRightInvariantUnder (IwH u l hl) f) : opU u l hl 0 f = f := by
  funext x
  refine Eq.trans ((hc E u l hl hd sAll).2.2 A f 0 (Or.inl rfl) hf x).1 ?_
  rw [Fintype.sum_unique]
  show f (x * (upU 0 _ * lam u l hl 0)) = f x
  rw [upperUnipotent_zero, lam_zero, mul_one, mul_one]

theorem gen_of (hc : LevelDoubleCosetDecomposition) (hd : DegOne u l) {A : Type} [AddCommGroup A] (f : LocalGL₃ u → A)
    (hf : ∀ i, 1 ≤ i → i < 2 * Rank.r → IsRightInvariantUnder (ParahoricSubgroup u l hl (indicesExcept i)) f) : IsRightInvariantUnder (MxH u l hl) f := by
  exact IwahoriGenerationIndex.gen_of hc hd f hf

theorem idx_of (hc : LevelDoubleCosetDecomposition) (hd : DegOne u l) {A : Type} [AddCommGroup A] (f : LocalGL₃ u → A)
    (hf : IsRightInvariantUnder (MxH u l hl) f) : opP u l hl f = fullFlagCount l (2 * Rank.r) • f := by
  exact IwahoriGenerationIndex.idx_of hc hd f hf

theorem fib_of (hc : LevelDoubleCosetDecomposition) (hd : DegOne u l) {A : Type} [AddCommGroup A] (f : LocalGL₃ u → A)
    (hf : IsRightInvariantUnder (MxH u l hl) f) (j : ℕ) (hj : j ≤ 2 * Rank.r) :
    opP u l hl (opU u l hl j f) = (l ^ (j * (2 * Rank.r - j)) * fullFlagCount l j * fullFlagCount l (2 * Rank.r - j)) • opT u l hl j f := by
  exact IwahoriCosetFibreCard.fib_of hc hd (fun f hf => IwahoriGenerationIndex.idx_of hc hd f hf) f hf j hj

theorem cntH_of (hc : LevelDoubleCosetDecomposition) : IwahoriHeckeGenerationCounts := by
  intro E _ _ u l hl hd A _ f
  refine ⟨gen_of hc hd f, fun hf => ⟨rInv_doubleCosetOperator _ _ _ _ hf, uOperator_zero_of_iwahori_invariant hc hd f hf⟩,
    fun hf => ⟨idx_of hc hd f hf, fun j hj => ⟨rInv_doubleCosetOperator _ _ _ _ hf, fib_of hc hd f hf j hj⟩⟩⟩

end HeckeCosetCount

theorem cntH (h : LevelDoubleCosetDecomposition) : IwahoriHeckeGenerationCounts := HeckeCosetCount.cntH_of h

end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]

theorem uOperator_one_factorisation (h : LevelDoubleCosetDecomposition) (hr : IwahoriHeckeRelations) : UOneEqReflectionsMulRotation := FirstHeckeCosetBijection.uOperator_one_factorisation_of_relations h hr

end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace UnitaryVanishing
namespace DoubleCosetOperatorAction
section
variable {Γ : Type} [Group Γ] {A : Type} [AddCommGroup A]

def rightTranslateSum (f : Γ → A) (x : Γ) : (Γ →₀ ℤ) →+ A := Finsupp.liftAddHom fun c => zmultiplesHom A (f (x * c))

def act (m : Γ →₀ ℤ) (f : Γ → A) (x : Γ) : A := rightTranslateSum f x m

theorem act_eq (m : Γ →₀ ℤ) (f : Γ → A) (x : Γ) : act m f x = m.sum fun c n => n • f (x * c) := by
  rw [act, rightTranslateSum, Finsupp.liftAddHom_apply]
  rfl

theorem act_single (c : Γ) (n : ℤ) (f : Γ → A) (x : Γ) : act (Finsupp.single c n) f x = n • f (x * c) := by
  rw [act_eq]; exact Finsupp.sum_single_index (zero_smul ℤ _)

theorem act_add (m m' : Γ →₀ ℤ) (f : Γ → A) : act (m + m') f = act m f + act m' f := by
  funext x
  exact map_add (rightTranslateSum f x) m m'

theorem act_sum {β : Type} (s : Finset β) (m : β → Γ →₀ ℤ) (f : Γ → A) (x : Γ) :
    act (∑ b ∈ s, m b) f x = ∑ b ∈ s, act (m b) f x := map_sum (rightTranslateSum f x) m s

theorem act_add_fun (m : Γ →₀ ℤ) (f g : Γ → A) : act m (f + g) = act m f + act m g := by
  funext x
  simp only [act_eq, Pi.add_apply, smul_add, Finsupp.sum_add]

theorem act_zero (m : Γ →₀ ℤ) : act m (0 : Γ → A) = 0 := by
  funext x
  simp [act_eq]

def cmp (m₁ m₂ : Γ →₀ ℤ) : Γ →₀ ℤ := m₁.sum fun c a => m₂.sum fun d b => Finsupp.single (c * d) (a * b)

theorem act_cmp (m₁ m₂ : Γ →₀ ℤ) (f : Γ → A) : act (cmp m₁ m₂) f = act m₁ (act m₂ f) := by
  funext x
  rw [cmp, act, map_finsuppSum, act_eq m₁]
  refine Finsupp.sum_congr fun c _ => ?_
  rw [map_finsuppSum, act_eq, Finsupp.smul_sum]
  refine Finsupp.sum_congr fun d _ => ?_
  rw [← act, act_single, mul_smul, mul_assoc]

def Pres (K : Subgroup Γ) (m : Γ →₀ ℤ) : Prop :=
  ∀ (B : Type) [AddCommGroup B] (f : Γ → B), IsRightInvariantUnder K f → IsRightInvariantUnder K (act m f)

theorem pres_cmp {K : Subgroup Γ} {m₁ m₂ : Γ →₀ ℤ} (h₁ : Pres K m₁) (h₂ : Pres K m₂) : Pres K (cmp m₁ m₂) :=
  fun B _ f hf => by rw [act_cmp]; exact h₁ B _ (h₂ B f hf)

theorem pres_add {K : Subgroup Γ} {m₁ m₂ : Γ →₀ ℤ} (h₁ : Pres K m₁) (h₂ : Pres K m₂) : Pres K (m₁ + m₂) :=
  fun B _ f hf x k hk => by rw [act_add, Pi.add_apply, Pi.add_apply, h₁ B f hf x k hk, h₂ B f hf x k hk]

theorem pres_const (K : Subgroup Γ) (a : ℤ) : Pres K (Finsupp.single 1 a) :=
  fun B _ f hf x k hk => by rw [act_single, act_single, mul_one, mul_one, hf x k hk]

end
section
variable {Γ : Type} [Group Γ] {A : Type} [AddCommGroup A] {K : Subgroup Γ}

def ind (K : Subgroup Γ) (y x : Γ) : ℤ := if (x : Γ ⧸ K) = (y : Γ ⧸ K) then 1 else 0

theorem ind_inv (y : Γ) : IsRightInvariantUnder K (ind K y) := fun x k hk => by
  simp only [ind, QuotientGroup.mk_mul_of_mem x hk]

theorem ind_left (a y x : Γ) : ind K (a * y) x = ind K y (a⁻¹ * x) := by
  simp only [ind, QuotientGroup.eq]
  rw [show (a⁻¹ * x)⁻¹ * y = x⁻¹ * (a * y) by group]

def hf (K : Subgroup Γ) (m : Γ →₀ ℤ) (y : Γ) : ℤ := act m (ind K y) 1

theorem hf_HFn {m : Γ →₀ ℤ} (hm : Pres K m) : UnitarySimilitudeShimura.HFn K (hf K m) := by
  refine ⟨fun a ha g => ⟨?_, ?_⟩, ?_⟩
  · have e : ind K (a * g) = fun x => ind K g (a⁻¹ * x) := funext (ind_left a g)
    have h1 := hm ℤ (ind K g) (ind_inv g) 1 a⁻¹ (inv_mem ha)
    rw [hf, hf, e, ← h1, act_eq, act_eq, one_mul]
    simp only [one_mul]
  · have : ind K (g * a) = ind K g := funext fun x => by
      simp only [ind, QuotientGroup.mk_mul_of_mem g ha]
    rw [hf, hf, this]
  · refine (Set.Finite.image (QuotientGroup.mk (s := K)) m.support.finite_toSet).subset fun δ h => ?_
    simp only [Set.mem_ofPred_eq, hf, act_eq, Finsupp.sum] at h
    obtain ⟨c, hc, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    refine ⟨c, hc, ?_⟩
    by_contra h'
    apply hne
    simp only [ind, one_mul, QuotientGroup.out_eq', h', if_false, smul_zero]

def ev (K : Subgroup Γ) (f : Γ → A) (x : Γ) : (Γ ⧸ K →₀ ℤ) →+ A :=
  Finsupp.liftAddHom fun δ => zmultiplesHom A (f (x * δ.out))

theorem ev_single (f : Γ → A) (x : Γ) (δ : Γ ⧸ K) (n : ℤ) : ev K f x (Finsupp.single δ n) = n • f (x * δ.out) := by
  rw [ev, Finsupp.liftAddHom_apply_single]
  rfl

theorem lam_single (c : Γ) (δ : Γ ⧸ K) (n : ℤ) :
    UnitarySimilitudeShimura.CC.lam (K := K) c (Finsupp.single δ n) = Finsupp.single (c • δ) n := by
  simp [UnitarySimilitudeShimura.CC.lam, Finsupp.mapDomain_single]

theorem ev_lam {f : Γ → A} (hf : IsRightInvariantUnder K f) (x c : Γ) (Y : Γ ⧸ K →₀ ℤ) :
    ev K f x (UnitarySimilitudeShimura.CC.lam c Y) = ev K f (x * c) Y := by
  induction Y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | single δ n =>
    rw [lam_single, ev_single, ev_single]
    obtain ⟨k, hk, e⟩ := UnitarySimilitudeShimura.CC.out_smul (K := K) c δ
    rw [e, show x * (c * δ.out * k) = x * c * δ.out * k by group, hf _ k hk, mul_assoc]

def TranslateSum (m : Γ →₀ ℤ) (Y : Γ ⧸ K →₀ ℤ) : Γ ⧸ K →₀ ℤ := m.sum fun c n => n • UnitarySimilitudeShimura.CC.lam c Y

abbrev e1 (K : Subgroup Γ) : Γ ⧸ K →₀ ℤ := Finsupp.single ((1 : Γ) : Γ ⧸ K) 1

theorem ev_Lm (f : Γ → A) (x : Γ) (m : Γ →₀ ℤ) (Y : Γ ⧸ K →₀ ℤ) :
    ev K f x (TranslateSum m Y) = m.sum fun c n => n • ev K f x (UnitarySimilitudeShimura.CC.lam c Y) := by
  rw [TranslateSum, map_finsuppSum]
  simp only [map_zsmul]

theorem act_ev {f : Γ → A} (hf : IsRightInvariantUnder K f) (m : Γ →₀ ℤ) (x : Γ) : act m f x = ev K f x (TranslateSum m (e1 K)) := by
  rw [ev_Lm, act_eq]
  refine Finsupp.sum_congr fun c _ => ?_
  rw [ev_lam hf, ev_single]
  obtain ⟨k, hk, e⟩ := UnitarySimilitudeShimura.CC.out_mk (K := K) (1 : Γ)
  rw [e, one_mul, one_smul, hf _ k hk]

theorem act_act_ev {f : Γ → A} (hf : IsRightInvariantUnder K f) (m m' : Γ →₀ ℤ) (x : Γ) :
    act m (act m' f) x = ev K f x (TranslateSum m (TranslateSum m' (e1 K))) := by
  rw [ev_Lm, act_eq]
  refine Finsupp.sum_congr fun c _ => ?_
  rw [act_ev hf, ev_lam hf]

theorem Lm_e1 {m : Γ →₀ ℤ} (hm : Pres K m) : TranslateSum m (e1 K) = UnitarySimilitudeShimura.CC.CosetHeckeOperator K (hf K m) (e1 K) := by
  ext z
  rw [UnitarySimilitudeShimura.CC.Hk_single_one_apply (hf_HFn hm)]
  obtain ⟨k, hk, e⟩ := UnitarySimilitudeShimura.CC.out_mk (K := K) (1 : Γ)
  rw [e, one_mul, ((hf_HFn hm).1 _ (inv_mem hk) _).1, hf, act_eq, TranslateSum, Finsupp.sum_apply]
  refine Finsupp.sum_congr fun c _ => ?_
  rw [lam_single, Finsupp.smul_apply, Finsupp.single_apply, ind, one_mul, QuotientGroup.out_eq',
    MulAction.Quotient.smul_mk]
  simp only [smul_eq_mul, mul_one]

theorem left_mul_hecke_comm {m : Γ →₀ ℤ} {ψ : Γ → ℤ} (hψ : UnitarySimilitudeShimura.HFn K ψ) (Y : Γ ⧸ K →₀ ℤ) :
    TranslateSum m (UnitarySimilitudeShimura.CC.CosetHeckeOperator K ψ Y) = UnitarySimilitudeShimura.CC.CosetHeckeOperator K ψ (TranslateSum m Y) := by
  rw [TranslateSum, TranslateSum, map_finsuppSum]
  refine Finsupp.sum_congr fun c _ => ?_
  rw [map_zsmul, ← LinearMap.comp_apply (UnitarySimilitudeShimura.CC.CosetHeckeOperator K ψ), UnitarySimilitudeShimura.CC.Hk_comp_lam hψ, LinearMap.comp_apply]

section theta
variable (θ : Γ → Γ) (hm : ∀ a b, θ (a * b) = θ b * θ a) (hi : ∀ a, θ (θ a) = a)
  (hK : ∀ k ∈ K, θ k ∈ K) (hC : ∀ g, ∃ a ∈ K, ∃ b ∈ K, θ g = a * g * b)
include hm hi hK hC

theorem act_comm {m m' : Γ →₀ ℤ} (h₁ : Pres K m) (h₂ : Pres K m') {f : Γ → A} (hf : IsRightInvariantUnder K f) :
    act m (act m' f) = act m' (act m f) := by
  funext x
  rw [act_act_ev hf, act_act_ev hf, Lm_e1 h₂, Lm_e1 h₁, left_mul_hecke_comm (hf_HFn h₂), left_mul_hecke_comm (hf_HFn h₁), Lm_e1 h₁, Lm_e1 h₂]
  congr 1
  have := UnitarySimilitudeShimura.CC.Hk_comm_of_conv_comm (hf_HFn h₂) (hf_HFn h₁)
    (UnitarySimilitudeShimura.CC.gelfand θ hm hi hK hC (hf_HFn h₁) (hf_HFn h₂))
  exact LinearMap.congr_fun this (e1 K)
end theta
end
section
variable {Γ : Type} [Group Γ] {A : Type} [AddCommGroup A]

theorem mem_fix {K : Subgroup Γ} {f : Γ → A} : f ∈ RightInvariantFunctions₄ K A ↔ IsRightInvariantUnder K f := Iff.rfl

def Emk (K : Subgroup Γ) (m : Γ →₀ ℤ) (hm : Pres K m) : Module.End ℤ (RightInvariantFunctions₄ K A) :=
  AddMonoidHom.toIntLinearMap
  { toFun := fun f => ⟨act m f.1, hm A f.1 f.2⟩
    map_zero' := Subtype.ext (act_zero m)
    map_add' := fun f g => Subtype.ext (act_add_fun m f.1 g.1) }

theorem Emk_val (K : Subgroup Γ) (m : Γ →₀ ℤ) (hm : Pres K m) (f : RightInvariantFunctions₄ K A) :
    (Emk (A := A) K m hm f).1 = act m f.1 := rfl

def Rep (K : Subgroup Γ) (Φ : Module.End ℤ (RightInvariantFunctions₄ K A)) : Prop :=
  ∃ m, Pres K m ∧ ∀ f : RightInvariantFunctions₄ K A, (Φ f).1 = act m f.1

theorem rep_poly {K : Subgroup Γ} {σ : Type} (ρ : MvPolynomial σ ℤ →+* Module.End ℤ (RightInvariantFunctions₄ K A))
    (h : ∀ i, Rep K (ρ (.X i))) (p : MvPolynomial σ ℤ) : Rep K (ρ p) := by
  refine MvPolynomial.induction_on (motive := fun p => Rep K (ρ p)) p (fun a => ?_) (fun p q hp hq => ?_) (fun p i hp => ?_)
  · refine ⟨Finsupp.single 1 a, pres_const K a, fun f => ?_⟩
    funext x
    rw [act_single, mul_one, show (MvPolynomial.C a : MvPolynomial σ ℤ) = (a : MvPolynomial σ ℤ) from
      eq_intCast _ a, map_intCast, Module.End.intCast_apply]
    rfl
  · obtain ⟨m, hm, e⟩ := hp
    obtain ⟨m', hm', e'⟩ := hq
    refine ⟨m + m', pres_add hm hm', fun f => ?_⟩
    rw [map_add, LinearMap.add_apply, Submodule.coe_add, e, e', act_add]
  · obtain ⟨m, hm, e⟩ := hp
    obtain ⟨m', hm', e'⟩ := h i
    refine ⟨cmp m m', pres_cmp hm hm', fun f => ?_⟩
    rw [map_mul, Module.End.mul_apply, e, e', act_cmp]

def doubleCosetElement {H₁ H₂ : Subgroup Γ} {g : Γ} (hfin : (MulAction.orbit H₁ (g : Γ ⧸ H₂)).Finite) : Γ →₀ ℤ :=
  ∑ c ∈ hfin.toFinset, Finsupp.single c.out 1

theorem dcOp_eq_act_mdc {H₁ H₂ : Subgroup Γ} {g : Γ} (hfin : (MulAction.orbit H₁ (g : Γ ⧸ H₂)).Finite) (f : Γ → A) :
    doubleCosetOperator₄ H₁ H₂ g f = act (doubleCosetElement hfin) f := by
  funext x
  rw [doubleCosetOperator₄, finsum_mem_eq_finite_toFinset_sum _ hfin, doubleCosetElement, act_sum]
  simp only [act_single, one_smul]

theorem doubleCosetOperator_translate (H₁ H₂ : Subgroup Γ) (g : Γ) (F : Γ → A) (y : Γ) :
    doubleCosetOperator₄ H₁ H₂ g (fun z => F (y * z)) 1 = doubleCosetOperator₄ H₁ H₂ g F y := by
  simp only [doubleCosetOperator₄, one_mul]

theorem orbit_smul {K J : Subgroup Γ} {y c : Γ ⧸ J} (hc : c ∈ MulAction.orbit K y) {k : Γ} (hk : k ∈ K) :
    k • c ∈ MulAction.orbit K y := by
  obtain ⟨k', e⟩ := hc
  refine ⟨⟨k, hk⟩ * k', ?_⟩
  simp only at e ⊢
  rw [← e, mul_smul]
  rfl

theorem doubleCosetOperator_rightInvariant₂ {K J : Subgroup Γ} (g : Γ) {f : Γ → A} (hf : IsRightInvariantUnder J f) : IsRightInvariantUnder K (doubleCosetOperator₄ K J g f) := by
  intro x k hk
  rw [doubleCosetOperator₄, doubleCosetOperator₄]
  refine finsum_mem_eq_of_bijOn (fun c => k • c) ⟨fun c hc => orbit_smul hc hk,
    fun a _ b _ h => MulAction.injective k h, fun c hc => ⟨k⁻¹ • c, orbit_smul hc (inv_mem hk),
      smul_inv_smul k c⟩⟩ fun c _ => ?_
  obtain ⟨j, hj, e⟩ := UnitarySimilitudeShimura.CC.out_smul (K := J) k c
  rw [e, show x * (k * c.out * j) = x * k * c.out * j by group, hf _ j hj]

end
end DoubleCosetOperatorAction
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace UnitaryVanishing
namespace ProductLevelLocalOperators
open IwahoriModel (Rank LocalGL₃ KLf DegOne)
open DoubleCosetOperatorAction
section
variable [Rank] {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι]
  (v : ι → AutomorphyLiftingStatement.Pl E) (l : ℕ) (hl : l ≠ 0) {A : Type} [AddCommGroup A]

theorem mem_parahoricProduct {S : Set ℕ} {k : GG v} : k ∈ prL v l hl S ↔ ∀ a, k a ∈ ParahoricSubgroup (v a) l hl S := by
  simp [prL, Subgroup.mem_pi]

theorem update_one_mem_parahoricProduct {S : Set ℕ} {k : GG v} (hk : k ∈ prL v l hl S) (a : ι) :
    Function.update k a 1 ∈ prL v l hl S := by
  rw [mem_parahoricProduct] at hk ⊢
  intro b
  by_cases h : b = a
  · subst h
    simp only [Function.update_self]
    exact one_mem _
  · rw [Function.update_of_ne h]
    exact hk b

theorem single_mem {S : Set ℕ} (a : ι) {y : LocalGL₃ (v a)} (hy : y ∈ ParahoricSubgroup (v a) l hl S) :
    (Pi.mulSingle a y : GG v) ∈ prL v l hl S := by
  rw [mem_parahoricProduct]
  intro b
  by_cases h : b = a
  · subst h
    simpa using hy
  · rw [Pi.mulSingle_eq_of_ne h]
    exact one_mem _

theorem mul_single_eq (x k : GG v) (a : ι) (y : LocalGL₃ (v a)) :
    x * k * Pi.mulSingle a y = x * Pi.mulSingle a (k a * y) * Function.update k a 1 := by
  funext b
  by_cases h : b = a
  · subst h
    simp [mul_assoc]
  · simp [Pi.mulSingle_eq_of_ne h, Function.update_of_ne h]

variable {v}
def localDoubleCosetElement (a : ι) {H₁ H₂ : Subgroup (LocalGL₃ (v a))} {g : LocalGL₃ (v a)}
    (hfin : (MulAction.orbit H₁ (g : LocalGL₃ (v a) ⧸ H₂)).Finite) : GG v →₀ ℤ :=
  ∑ c ∈ hfin.toFinset, Finsupp.single (Pi.mulSingle a c.out : GG v) 1

theorem doubleCosetOperator_atPlace_eq_act (a : ι) {H₁ H₂ : Subgroup (LocalGL₃ (v a))} {g : LocalGL₃ (v a)}
    (hfin : (MulAction.orbit H₁ (g : LocalGL₃ (v a) ⧸ H₂)).Finite) (f : GG v → A) :
    atP v a (doubleCosetOperator₄ H₁ H₂ g) f = act (localDoubleCosetElement a hfin) f := by
  funext x
  rw [atP, doubleCosetOperator₄, finsum_mem_eq_finite_toFinset_sum _ hfin, localDoubleCosetElement, act_sum]
  simp only [act_single, one_smul, one_mul]

variable (v)
theorem loc_inv {S : Set ℕ} {f : GG v → A} (hf : IsRightInvariantUnder (prL v l hl S) f) (a : ι) (x : GG v) :
    IsRightInvariantUnder (ParahoricSubgroup (v a) l hl S) (fun z => f (x * Pi.mulSingle a z)) := fun y h hh => by
  simp only
  rw [Pi.mulSingle_mul, ← mul_assoc, hf _ _ (single_mem v l hl a hh)]

variable {v}
theorem pres_loc {S : Set ℕ} (a : ι) {g : LocalGL₃ (v a)}
    (hfin : (MulAction.orbit (ParahoricSubgroup (v a) l hl S) (g : LocalGL₃ (v a) ⧸ ParahoricSubgroup (v a) l hl S)).Finite)
    (hD : ∀ (B : Type) [AddCommGroup B] (F : LocalGL₃ (v a) → B), IsRightInvariantUnder (ParahoricSubgroup (v a) l hl S) F →
      IsRightInvariantUnder (ParahoricSubgroup (v a) l hl S) (doubleCosetOperator₄ (ParahoricSubgroup (v a) l hl S) (ParahoricSubgroup (v a) l hl S) g F)) :
    Pres (prL v l hl S) (localDoubleCosetElement a hfin) := by
  intro B _ f hf x k hk
  rw [← doubleCosetOperator_atPlace_eq_act, atP, atP]
  have e : (fun y => f (x * k * Pi.mulSingle a y)) = fun y => f (x * Pi.mulSingle a (k a * y)) :=
    funext fun y => by rw [mul_single_eq, hf _ _ (update_one_mem_parahoricProduct v l hl hk a)]
  rw [e]
  refine (doubleCosetOperator_translate _ _ g (fun z => f (x * Pi.mulSingle a z)) (k a)).trans ?_
  have := hD B _ (loc_inv v l hl hf a x) 1 (k a) ((mem_parahoricProduct v l hl).1 hk a)
  rwa [one_mul] at this

theorem act_same (a : ι) {H : Subgroup (LocalGL₃ (v a))} {g₁ g₂ : LocalGL₃ (v a)}
    (h₁ : (MulAction.orbit H (g₁ : LocalGL₃ (v a) ⧸ H)).Finite) (h₂ : (MulAction.orbit H (g₂ : LocalGL₃ (v a) ⧸ H)).Finite)
    (f : GG v → A) (x : GG v) :
    act (localDoubleCosetElement a h₁) (act (localDoubleCosetElement a h₂) f) x = doubleCosetOperator₄ H H g₁ (doubleCosetOperator₄ H H g₂ (fun y => f (x * Pi.mulSingle a y))) 1 := by
  rw [← doubleCosetOperator_atPlace_eq_act, atP]
  congr 1
  funext y
  rw [← doubleCosetOperator_atPlace_eq_act, atP]
  refine Eq.trans ?_ (doubleCosetOperator_translate H H g₂ (fun y' => f (x * Pi.mulSingle a y')) y)
  congr 1
  funext z
  simp only [mul_assoc, Pi.mulSingle_mul]

theorem act_diff {a b : ι} (hab : a ≠ b) {H₁ H₂ : Subgroup (LocalGL₃ (v a))} {g : LocalGL₃ (v a)}
    {H₁' H₂' : Subgroup (LocalGL₃ (v b))} {g' : LocalGL₃ (v b)}
    (h₁ : (MulAction.orbit H₁ (g : LocalGL₃ (v a) ⧸ H₂)).Finite) (h₂ : (MulAction.orbit H₁' (g' : LocalGL₃ (v b) ⧸ H₂')).Finite)
    (f : GG v → A) : act (localDoubleCosetElement a h₁) (act (localDoubleCosetElement b h₂) f) = act (localDoubleCosetElement b h₂) (act (localDoubleCosetElement a h₁) f) := by
  funext x
  simp only [localDoubleCosetElement, act_sum, act_single, one_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [mul_assoc, mul_assoc]
  congr 2
  exact (Pi.mulSingle_commute hab _ _).eq

end
section
variable [Rank] {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι]
  (v : ι → AutomorphyLiftingStatement.Pl E) (l : ℕ) (hl : l ≠ 0) {A : Type} [AddCommGroup A]

theorem parahoricSubgroup_empty (u : AutomorphyLiftingStatement.Pl E) : ParahoricSubgroup u l hl ∅ = KLf u := by simp [ParahoricSubgroup]

theorem parahoricSubgroup_le₂ (u : AutomorphyLiftingStatement.Pl E) (S : Set ℕ) : ParahoricSubgroup u l hl S ≤ ParahoricSubgroup u l hl ∅ := by
  rw [parahoricSubgroup_empty]
  exact inf_le_left

theorem parahoricProduct_le_empty (S : Set ℕ) : prL v l hl S ≤ prL v l hl ∅ := fun _ hk =>
  (mem_parahoricProduct v l hl).2 fun a => parahoricSubgroup_le₂ l hl (v a) S ((mem_parahoricProduct v l hl).1 hk a)

def tp (g : GG v) : GG v := fun a => UnitarySimilitudeShimura.LocalHeckeLift.tr (g a)

theorem transpose_product_mul (x y : GG v) : tp v (x * y) = tp v y * tp v x := funext fun a => UnitarySimilitudeShimura.LocalHeckeLift.tr_mul (x a) (y a)

theorem tp_tp_eq_self (x : GG v) : tp v (tp v x) = x := funext fun a => UnitarySimilitudeShimura.LocalHeckeLift.tr_tr (x a)

theorem transpose_mem_parahoricProduct {k : GG v} (hk : k ∈ prL v l hl ∅) : tp v k ∈ prL v l hl ∅ := by
  rw [mem_parahoricProduct] at hk ⊢
  intro a
  have := hk a
  rw [parahoricSubgroup_empty] at this ⊢
  exact UnitarySimilitudeShimura.LocalHeckeLift.tr_mem this

theorem tp_mem_doubleCoset (g : GG v) : ∃ a ∈ prL v l hl ∅, ∃ b ∈ prL v l hl ∅, tp v g = a * g * b := by
  have h := fun i => UnitarySimilitudeShimura.LocalHeckeLift.transpose_mem_doubleCoset₂ (g i)
  choose a ha b hb e using h
  refine ⟨a, (mem_parahoricProduct v l hl).2 fun i => ?_, b, (mem_parahoricProduct v l hl).2 fun i => ?_, funext fun i => e i⟩
  · rw [parahoricSubgroup_empty]; exact ha i
  · rw [parahoricSubgroup_empty]; exact hb i

theorem comm_K {m m' : GG v →₀ ℤ} (h₁ : Pres (prL v l hl ∅) m) (h₂ : Pres (prL v l hl ∅) m')
    {f : GG v → A} (hf : IsRightInvariantUnder (prL v l hl ∅) f) : act m (act m' f) = act m' (act m f) :=
  act_comm (tp v) (transpose_product_mul v) (tp_tp_eq_self v) (fun _ hk => transpose_mem_parahoricProduct v l hl hk) (tp_mem_doubleCoset v l hl) h₁ h₂ hf

theorem fin_prod {S S' : Set ℕ} (hloc : ∀ a, (MulAction.orbit (ParahoricSubgroup (v a) l hl S)
    ((1 : LocalGL₃ (v a)) : LocalGL₃ (v a) ⧸ ParahoricSubgroup (v a) l hl S')).Finite) :
    (MulAction.orbit (prL v l hl S) ((1 : GG v) : GG v ⧸ prL v l hl S')).Finite := by
  let Φ : GG v ⧸ prL v l hl S' → ∀ a, LocalGL₃ (v a) ⧸ ParahoricSubgroup (v a) l hl S' :=
    fun c a => ((c.out a : LocalGL₃ (v a)) : LocalGL₃ (v a) ⧸ ParahoricSubgroup (v a) l hl S')
  refine Set.Finite.of_finite_image (f := Φ) ((Set.Finite.pi hloc).subset ?_) ?_
  · rintro _ ⟨c, ⟨k, rfl⟩, rfl⟩ a -
    have e1 : k • ((1 : GG v) : GG v ⧸ prL v l hl S') = (((k : GG v)) : GG v ⧸ prL v l hl S') := by
      show (((k : GG v) * 1 : GG v) : GG v ⧸ prL v l hl S') = _
      rw [mul_one]
    obtain ⟨j, hj, e⟩ := UnitarySimilitudeShimura.CC.out_mk (K := prL v l hl S') (k : GG v)
    refine ⟨⟨(k : GG v) a, (mem_parahoricProduct v l hl).1 k.2 a⟩, ?_⟩
    simp only [Φ]
    rw [e1, e, Pi.mul_apply, QuotientGroup.mk_mul_of_mem _ ((mem_parahoricProduct v l hl).1 hj a)]
    show ((((k : GG v) a) * 1 : LocalGL₃ (v a)) : LocalGL₃ (v a) ⧸ ParahoricSubgroup (v a) l hl S') = _
    rw [mul_one]
  · intro c _ d _ h
    have h2 : ((c.out : GG v) : GG v ⧸ prL v l hl S') = (d.out : GG v) :=
      QuotientGroup.eq.2 ((mem_parahoricProduct v l hl).2 fun a => by
        have := QuotientGroup.eq.1 (congrFun h a)
        simpa using this)
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at h2

variable {v l hl}
def puL {J K : Subgroup (GG v)} (hfin : (MulAction.orbit K ((1 : GG v) : GG v ⧸ J)).Finite) :
    RightInvariantFunctions₄ J A →ₗ[ℤ] RightInvariantFunctions₄ K A :=
  AddMonoidHom.toIntLinearMap
  { toFun := fun f => ⟨act (doubleCosetElement hfin) f.1, by rw [← dcOp_eq_act_mdc]; exact doubleCosetOperator_rightInvariant₂ 1 f.2⟩
    map_zero' := Subtype.ext (act_zero _)
    map_add' := fun f g => Subtype.ext (act_add_fun _ f.1 g.1) }

theorem pres_tr {Γ : Type} [Group Γ] {J K : Subgroup Γ} (hJK : J ≤ K)
    (hfin : (MulAction.orbit K ((1 : Γ) : Γ ⧸ J)).Finite) {m : Γ →₀ ℤ} (hm : Pres J m) :
    Pres K (cmp (doubleCosetElement hfin) m) := fun B _ f hf => by
  rw [act_cmp, ← dcOp_eq_act_mdc]
  exact doubleCosetOperator_rightInvariant₂ 1 (hm B f fun x k hk => hf x k (hJK hk))

end
end ProductLevelLocalOperators
end UnitaryVanishing
end
end
