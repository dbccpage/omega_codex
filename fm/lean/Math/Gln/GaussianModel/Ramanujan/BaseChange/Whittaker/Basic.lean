import Gln.GaussianModel.Ramanujan.BaseChange.Whittaker.JacquetLatticeSums

noncomputable section
namespace RamanujanBound.Change.Whittaker
open RamanujanBound.Lat Finset IsLocalRing Constant
open scoped Classical Matrix
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] {ψ : AddChar K ℂ}
  {n b : ℕ} {A : Lat O K n} {w : Lat O K n → ℂ}

variable (O ψ n) in
def base (A : Lat O K n) : ℂ := if gr A = 0 then ψ (simple (iwasawa A).choose) else 0

theorem gr_of_base (ne : base O ψ n A ≠ 0) : gr A = 0 := (ite_ne_right_iff.1 ne).1

theorem level_of_base (ne : base O ψ n A ≠ 0) : A.level = 0 := by simpa [gr_of_base ne] using sum_gr A

theorem tame_base : Tame (base O ψ n) := (Filter.eventually_ge_atTop 0).mono fun N l A ne i => by simpa [gr_of_base ne]

theorem Dual.base_upper (d : Dual O ψ) (y : Above n → K) (μ) : base O ψ n (upper y • Lat.diag O K μ) = if μ = 0 then ψ (simple y) else 0 := by
  refine ite_congr (by simp) ?_ fun _ => rfl
  rintro rfl
  have e := (iwasawa (upper y • Lat.diag O K (0 : Fin n → ℤ))).choose_spec
  generalize (iwasawa (upper y • Lat.diag O K (0 : Fin n → ℤ))).choose = z at e
  rw [gr_upper, gr_diag, ← inv_smul_eq_iff, ← mul_smul, ← upper_unipotentInv, ← upper_unipotentMul, upper_fix] at e
  rw [← mul_one (ψ (simple y)), ← (d 0).2 le_rfl (simple (umul (uinv y) z)) (sum_mem fun p _ => e p), ← ψ.map_add_eq_mul, simple_unipotentMul, simple_unipotentInv, add_neg_cancel_left]

theorem Dual.isWhittakerEquivariant_base (d : Dual O ψ) : IsWhittakerEquivariant₂ ψ (base O ψ n) := fun y A => by
  obtain ⟨μ, z, rfl⟩ := exists_iwasawa A
  simp [← mul_smul, ← upper_unipotentMul, d.base_upper, simple_unipotentMul, ψ.map_add_eq_mul]

theorem IsWhittakerEquivariant₂.eq_base (e : IsWhittakerEquivariant₂ ψ w) (d : Dual O ψ) (one : w (std O K n) = 1) (z : ∀ A, w A ≠ 0 → gr A = 0) : w = base O ψ n := funext fun A => by
  obtain ⟨μ, y, rfl⟩ := exists_iwasawa A
  rw [d.base_upper]
  split_ifs with h
  · simp [h, e y, one]
  · exact by_contra fun ne => h (by simpa using z _ ne)

theorem rank_one (A : Lat O K 1) : A = Lat.diag O K fun _ => -A.level := by
  obtain ⟨μ, y, rfl⟩ := exists_iwasawa A
  rw [upper_fix.2 fun p => (p.2.ne (Subsingleton.elim ..)).elim]
  exact congrArg _ (funext (by simp))

theorem Dual.base_one (d : Dual O ψ) (A) : base O ψ 1 A = if A.level = 0 then 1 else 0 := by
  simpa [← rank_one, funext_iff] using d.base_upper (n := 1) 0 fun _ => -A.level

variable [Finite (ResidueField O)]

variable (O) in
def moebius (j : ℕ) : ℂ := (-1) ^ j * root O ^ (j * (j - 1) : ℤ)

theorem sum_moebius (B C : Lat O K n) : ∑ j ∈ range (n + 1), moebius O j * #{D ∈ down j B | C ≤ D} = if C = B then 1 else 0 := by
  by_cases l : C ≤ B; swap
  · rw [ite_eq_right (mt le_of_eq l)]
    exact sum_eq_zero fun j _ => by rw [filter_false_of_mem fun D m p => l (p.trans (mem_between.1 m).2.1)]; simp
  have le : C ⊔ B.scale 1 ≤ B := sup_le l (by simpa using scale_anti (A := B) zero_le_one)
  obtain ⟨d, e⟩ : ∃ d : ℕ, B.level = (C ⊔ B.scale 1).level + d := ⟨_, level_eq_add le⟩
  have card (j) : #{D ∈ down j B | C ≤ D} = #(down j (std O K d)) := by
    rw [show {D ∈ down j B | C ≤ D} = between (C ⊔ B.scale 1) B (B.level - j) by ext; simp [down, mem_between]; tauto]
    obtain p | p := lt_or_ge d j
    · rw [down_of_lt p, eq_empty_of_forall_notMem (s := between ..) fun D m => by rw [mem_between] at m; have := level_mono m.1; omega]; rfl
    · rw [card_between (j := d - j) le le_sup_right e (by omega), down_eq_up (Nat.add_sub_of_le p), card_up]
  have term (S : Finset (Fin d)) : moebius O #S * residues O ^ #(inversions S) = ∏ i ∈ S, -root O ^ (2 * i.rev.1) := by
    rw [prod_neg, prod_pow_eq_pow_sum, moebius, mul_assoc, ← root_sq, ← pow_mul, ← zpow_natCast (root O), ← zpow_natCast (root O), ← zpow_add₀ root_ne]
    congr 2
    have (i : Fin d) : ((2 * i.rev.1 : ℕ) : ℤ) = (d - 1) + (d - 1 - 2 * i) := by rw [Fin.val_rev]; omega
    simp only [Nat.cast_sum, this, sum_add_distrib]
    simp [card_inversions, height, ind, card_finset_fin_le S]; ring
  have small := level_mono (le_sup_right (a := C) (b := B.scale 1))
  rw [level_scale] at small
  trans ∏ i : Fin d, (1 + -root O ^ (2 * i.rev.1))
  · rw [prod_one_add, ← sum_fiberwise_of_maps_to (s := powerset _) (g := Finset.card) fun S _ => mem_range_succ_iff.2 ((card_finset_fin_le S).trans (show d ≤ n by omega))]
    simp only [card, card_down, mul_sum, ← powersetCard_eq_filter, ← term]
    exact sum_congr rfl fun j _ => sum_congr rfl (by simp +contextual)
  cases d with
  | zero => simp [l.antisymm (le_of_le_sup_scale (eq_of_level_le le (by omega)).ge)]
  | succ d =>
    rw [prod_eq_zero (mem_univ (.last d)) (by simp), ite_eq_right]
    rintro rfl
    have := level_mono (le_sup_left (a := C) (b := C.scale 1)); omega

variable (ψ) in
theorem exists_below (C : Lat O K b) : ∃ s : Finset (Lat O K (1 + b)), ∀ L, L ∈ s ↔ quot L ≤ C ∧ base O ψ (1 + b) (weyl 1 b K • L) ≠ 0 := by
  refine Set.Finite.exists_finset (s := {L : Lat O K (1 + b) | quot L ≤ C ∧ base O ψ (1 + b) (weyl 1 b K • L) ≠ 0})
    ((((finite_sum (join (a := 1) 0 (low C)) 0).biUnion fun ν _ => finite_grades O K 0 ν).preimage (MulAction.injective (weyl 1 b K)).injOn).subset fun L ⟨l, ne⟩ =>
      Set.mem_biUnion (x := low (weyl 1 b K • L)) ⟨?_, by rw [sum_low, level_of_base ne, neg_zero]⟩ ⟨gr_of_base ne, rfl⟩)
  rw [Pi.le_def, (turn 1 b).surjective.forall, Fin.forall_fin_add]
  simp only [join_turn, Fin.append_left, Fin.append_right, ← low_part, ← low_quot]
  refine ⟨fun i => ?_, fun _ => gr_anti (Lat.smul_le_smul.2 l) _⟩
  have := le_gr_part (L := L) i
  rw [rank_one (part L)] at this ⊢
  simpa [gr_of_base ne] using this

omit [Finite (ResidueField O)] in
theorem Dual.godement (d : Dual O ψ) : (fun C => ∑ᶠ L ∈ {L : Lat O K (1 + b) | quot L ≤ C}, base O ψ (1 + b) (weyl 1 b K • L)) = base O ψ b := by
  set G := fun C => ∑ᶠ L ∈ {L : Lat O K (1 + b) | quot L ≤ C}, base O ψ (1 + b) (weyl 1 b K • L)
  have move {g y C D} (e : weyl 1 b K * g = upper y * weyl 1 b K) (h : ∀ L : Lat O K (1 + b), gr (weyl 1 b K • L) = 0 → (quot (g • L) ≤ D ↔ quot L ≤ C)) :
      G D = ψ (simple y) * G C := by
    rw [mul_finsum_mem]
    refine (finsum_comp_equiv (MulAction.toPerm g)).symm.trans (finsum_congr fun L => ?_)
    rw [MulAction.toPerm_apply, ← mul_smul, e, mul_smul, d.isWhittakerEquivariant_base]
    by_cases z : gr (weyl 1 b K • L) = 0 <;> simp [base, z, h]
  have e : IsWhittakerEquivariant₂ ψ G := fun y C => by
    obtain ⟨u, p, q⟩ := weyl_levi (a := 1) 0 y
    simpa [q] using move (C := C) (D := upper y • C) p (by simp)
  have int {L : Lat O K (1 + b)} (z : gr (weyl 1 b K • L) = 0) {x} (m : x ∈ L.sub) (i) : x (.castAdd b i) ∈ ball O K 0 := by
    simpa [z] using (mem_gr (A := weyl 1 b K • L) (k := turn 1 b (.castAdd b i))).2
      ⟨x ∘ (turn 1 b).symm, by simpa [mem_weyl, Function.comp_def], fun j l => by rw [Fin.lt_def, turn_castAdd] at l; omega, rfl⟩
  have le (g : GL (Fin (1 + b)) K) (L : Lat O K (1 + b)) (C) : quot (g • L) ≤ C ↔ ∀ x ∈ L.sub, (g.1 *ᵥ x) ∘ .natAdd 1 ∈ C.sub :=
    ⟨fun l x m => l (mem_quot.2 ⟨(g.1 *ᵥ x) ∘ .castAdd b, by simpa only [Function.comp_def, Fin.append_castAdd_natAdd, ← gl_smul, Lat.mem_smul, inv_smul_smul]⟩),
      fun h v m => (mem_quot.1 m).elim fun u m => by simpa only [Function.comp_def, ← gl_smul, smul_inv_smul, Fin.append_right] using h _ (Lat.mem_smul.1 m)⟩
  have le' := le 1
  simp only [one_smul, Units.val_one, Matrix.one_mulVec] at le'
  refine e.eq_base d ((finsum_eq_single _ (std O K _) fun L ne => ?_).trans ?_) fun C ne => funext fun i => le_antisymm ?_ ?_
  · refine finsum_eq_if.trans <| ite_eq_right_iff.2 fun l => by_contra fun h : base O ψ _ (weyl 1 b K • L) ≠ 0 => ne (eq_of_level_le (fun x m => ?_) (by simpa using (level_of_base h).ge))
    exact mem_std'.2 (Fin.addCases (int (gr_of_base h) m) (mem_std'.1 ((le' ..).1 l x m)))
  · have : quot (std O K (1 + b)) = std O K b := by simpa using quot_glued (O := O) (K := K) (a := 1) (b := b) (x := 0) (m := 1)
    simpa [this] using d.base_upper (n := 1 + b) 0 0
  · obtain ⟨L, l, ne⟩ := exists_ne_zero_of_finsum_mem_ne_zero ne
    exact (gr_anti l i).trans ((gr_quot_le i).trans (congrFun (gr_of_base ne) _).le)
  obtain ⟨k, last⟩ : ∃ k : Fin b, k.1 + 1 = b := ⟨⟨b - 1, Nat.sub_one_lt_of_lt i.2⟩, Nat.sub_add_cancel i.pos⟩
  refine ((d (gr C k)).1 fun t m => ?_).trans (e.antitone d ne (by omega))
  obtain ⟨c, mc, -, rfl⟩ := mem_gr.1 m
  obtain ⟨y, p⟩ := weyl_upper (a := 1) 0 0 (.of fun i _ => c i)
  have s : simple y = c k := by
    have q (i j) : upper y (turn 1 b i) (turn 1 b j) = _ := congr($((conj_weyl _).symm.trans p) i j)
    have r (i : Fin b) : i.1 + 1 = b ↔ i = k := by omega
    rw [simple_eq_sum, ← Equiv.sum_comp (turn 1 b), sum_comm, ← Equiv.sum_comp (turn 1 b)]
    simp [q, Fin.sum_univ_add, r, Matrix.one_apply, ← ite_and, and_comm (a := _ + 1 = _), show ∀ i j : Fin b, ¬(i = j ∧ i.1 + 1 = j) by omega]
  rw [← s, ← right_eq_mul₀ ne]
  refine move (g := (weyl 1 b K)⁻¹ * upper y * weyl 1 b K) (by group) fun L z => ?_
  rw [le, le', p]
  refine forall₂_congr fun x m => .trans (iff_of_eq (congrArg _ ?_)) (C.sub.add_mem_iff_right (smul_mem_sub (int z m 0) mc))
  ext; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Matrix.one_apply, mul_comm]

theorem Dual.push_one (d : Dual O ψ) : push (base O ψ (1 + b)) =
    ∑ j ∈ range (b + 1), (-(residues O : ℂ)⁻¹) ^ j • tensor (fun A : Lat O K 1 => base O ψ 1 (A.scale (-j))) (act O (gen b j) (base O ψ b)) := funext₂ fun A B => by
  obtain ⟨s, h⟩ := exists_below ψ B
  have key : ∑ L ∈ s with quot L = B, base O ψ _ (weyl 1 b K • L) = ∑ j ∈ range (b + 1), moebius O j * ∑ C ∈ down j B, base O ψ b C := by
    have (j : ℕ) : ∀ C ∈ down j B, base O ψ b C = ∑ L ∈ s, if quot L ≤ C then base O ψ _ (weyl 1 b K • L) else 0 := fun C m => by
      rw [← d.godement (b := b), ← sum_filter]
      exact finsum_cond_eq_sum_of_cond_iff _ fun ne => by simpa [h, ne] using (le_trans · (mem_between.1 m).2.1)
    simp only [sum_congr rfl (this _), sum_comm (t := s), mul_sum s]
    rw [sum_filter]
    refine sum_congr rfl fun L _ => ?_
    simp only [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc, ← sum_mul, sum_moebius, boole_mul]
  have : ∑ᶠ L ∈ {L | part L = A ∧ quot L = B}, base O ψ _ (weyl 1 b K • L) =
      ∑ L ∈ {L ∈ s | quot L = B} with A.level = -B.level, base O ψ _ (weyl 1 b K • L) := finsum_cond_eq_sum_of_cond_iff _ fun {L} ne => by
    have p := level_of_base ne
    rw [level_weyl, level_split] at p
    have : part L = A ↔ (part L).level = A.level := ⟨congrArg _, fun e => by rw [rank_one A, ← e, ← rank_one]⟩
    rw [mem_filter]
    obtain rfl | q := eq_or_ne (quot L) B
    · simp [h, ne, this]; omega
    · simp [q]
  rw [push, this, sum_filter, sum_ite_irrel, sum_const_zero, ← boole_mul, key]
  simp only [Finset.sum_apply, Pi.smul_apply, tensor, act_gen, step_eq, smul_eq_mul, mul_sum, d.base_one, level_scale]
  refine sum_congr rfl fun j _ => sum_congr rfl fun C m => ?_
  by_cases z : base O ψ b C = 0
  · simp [z]
  rw [show B.level = j by have := level_of_base z; have := (mem_between.1 m).2.2; omega]
  by_cases e : A.level = -j
  · have : root O ^ (-(b * j) - j : ℤ) * moebius O j = (-(residues O : ℂ)⁻¹) ^ j * (root O ^ (j * (b - j)))⁻¹ := by
      rw [neg_pow, moebius, mul_left_comm, mul_assoc]
      simp only [← root_sq, ← zpow_natCast, ← zpow_neg, ← zpow_mul, ← zpow_add₀ root_ne]
      congr 2; push_cast [le_of_mem_up (mem_down.1 m)]; ring
    simp [e, ← mul_assoc, this]
  · simp [e, add_eq_zero_iff_eq_neg]

end RamanujanBound.Change.Whittaker
