import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.Grid.Surface
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.BallClassLimit

noncomputable section
namespace RankTwoForms.Hybrid.Grid
open GaussianFoundations GaussianFoundations.Galois Maass Multi Filter Topology SubsystemClass Nagata
variable {I : Type} {𝒱 : Ultrafilter I} {A L : Multi} {n q : ℕ} {u : ℕ → ℕ} {B : Ball}

def power (𝒱 : Ultrafilter I) : ∀ n : ℕ, Ultrafilter (Fin n → I)
  | 0 => pure Fin.elim0
  | n + 1 => (power 𝒱 n).bind fun z => 𝒱.map (Fin.snoc (α := fun _ => I) z)

theorem tendsto_power (j : Fin n) : Tendsto (· j) (power 𝒱 n).toFilter 𝒱 := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    intro S m
    change ∀ᶠ z in power 𝒱 n, ∀ᶠ x in 𝒱, Fin.snoc (α := fun _ => I) z x j ∈ S
    induction j using Fin.lastCases with
    | last => simpa using m
    | cast j => simpa using (ih j).eventually_mem m

theorem tendsto_grid {f : Fin n → I → ℕ} (h : ∀ j, Tendsto (f j) 𝒱 𝒩) : Tendsto (fun x j => f j (x j)) (power 𝒱 n).toFilter (Fun.tuples n) := by
  induction n with
  | zero => exact tendsto_pure.2 (.of_forall fun _ => Subsingleton.elim ..)
  | succ n ih =>
    intro S (m : ∀ᶠ z in Fun.tuples n, ∀ᶠ x in 𝒩, Fin.snoc (α := fun _ => ℕ) z x ∈ S)
    change ∀ᶠ z in power 𝒱 n, ∀ᶠ x in 𝒱, (fun j => f j (Fin.snoc (α := fun _ => I) z x j)) ∈ S
    refine ((ih (h ·.castSucc)).eventually m).mono fun z m => ((h (.last n)).eventually m).mono fun x m => ?_
    convert m with j
    induction j using Fin.lastCases <;> simp

variable (A q) in
def row (j : Fin n) : ((A.ground j).upow (tower q)).Hom ((A.upow (power (tower q) n)).ground j) :=
  ⟨FieldUltraproduct.reindex (fun _ => A.k) (tendsto_power j), ((A.diag _).change j).cancel ((A.diag _).change j) (SitedFieldEmbedding.ext fun _ _ _ => FieldUltraproduct.reindex_ultrapowerDiagonal ..)⟩

variable (A) in
def node (g : Fin n → Fin q) : (A.gen n).Hom (A.upow (power (tower q) n)) :=
  ⟨FieldUltraproduct.reindex (fun _ => A.k) (tendsto_grid fun j => tendsto_tower (g j)),
    fun j => ((A.diag _).change j).cancel ((A.diag _).change j) (SitedFieldEmbedding.ext fun _ _ _ => FieldUltraproduct.reindex_ultrapowerDiagonal ..)⟩

theorem node_diag (g : Fin n → Fin q) : (node A g).comp (A.diag _) = A.diag _ := 
  Multi.Hom.ext (SitedFieldEmbedding.ext fun _ _ => FieldUltraproduct.reindex_ultrapowerDiagonal (tendsto_grid fun j => tendsto_tower (g j)))

theorem row_diag (j : Fin n) : (row A q j).comp ((A.ground j).diag _) = (A.diag _).ground j := Ground.Hom.ext (SitedFieldEmbedding.ext fun _ _ => FieldUltraproduct.reindex_ultrapowerDiagonal (tendsto_power j))

theorem point_node (g : Fin n → Fin q) (j : Fin n) : (A.point j).push ((node A g).ground j) = ((A.ground j).centres q (g j)).push (row A q j) :=
  Centre.ext_value fun _ _ X => by
    obtain ⟨x, -, rfl⟩ := exists_ultralimit_eq X
    exact ((congrArg ((node A g).emb ·) (Fun.value_ultralimit j x)).trans (FieldUltraproduct.reindex_ultralimit _ (tendsto_grid fun j => tendsto_tower (g j)) _)).trans
      ((congrArg ((row A q j).emb ·) ((A.ground j).centres_ultralimit (g j) x)).trans (FieldUltraproduct.reindex_ultralimit _ (tendsto_power j) _)).symm

abbrev parts (f : A.Hom L) (X : ℕ → SubsystemClass (MultiSurfaceFunctions n A.k)) (i : ℕ) : SubsystemClass (MultiSurfaceFunctions n L.k) := (MultiSurfaceFunctions.map n f.emb).subsystemMap (X i)

def cube (O : Origins A) (u : ℕ → ℕ) (s : Finset (Fin n)) (B : Ball) : ℕ → SubsystemClass (MultiSurfaceFunctions n (A.gen n).k) := ∑ j ∈ s, fun i => O.ham {j} B (u i)

variable [NeZero n] {O : Origins A} {s : Finset (Fin n)}

theorem carries (f : A.Hom L) : Carries (A.scaled u n) (L.scaled u n) (MultiSurfaceFunctions.map n f.emb) f.ns := by
  refine ⟨rfl, fun _ C (c : (A.var n).const C) => (?_ : (L.var n).const _), (f.arrow u n).rational, f.numericalMap_cls⟩
  rw [var_const] at c ⊢
  obtain ⟨C, -, rfl⟩ := c
  exact ⟨_, trivial, (MultiSurfaceFunctions.map_const ..).symm⟩

theorem tendsto_lift {j : Fin n} {φ : NS (fam (A.ground j) u) →ₗ[ℝ] _} (e : ∀ ξ, φ (NS.mk ξ) = A.lift u j ξ) {x : ℕ → NS _} {ξ} (nef : ∀ m, (x m).Nef)
    (t : Tendsto x atTop (𝓝 ξ)) : Tendsto (fun m => φ (x m)) atTop (𝓝 (φ ξ)) := by
  have c := (Cyc.Tends.of (.of_forall nef) t).sub (.const ξ.cyc)
  have two : Cyc.deg _ ((NS.H (fam (A.ground j) u)).cyc * (NS.H (fam (A.ground j) u)).cyc) = 2 := (deg_mk_mul_mk ..).trans Varieties.dot_rulings_self
  have key {ε : ℝ} (p : 0 < ε) (r : ℝ) : ∀ᶠ m in atTop, -(ε • NS.H _) ≤ r • φ (x m - ξ) := by
    have y := (Cyc.Tends.const (ε • (NS.H _).cyc)).add (c.smul (tendsto_const_nhds (x := r)))
    filter_upwards [((Cyc.Tends.const (NS.H _).cyc).mul y).deg.eventually_const_le (u := 0) (by simpa [two]),
      (y.mul y).deg.eventually_const_le (u := 0) (by simp [two, p])] with m a b
    obtain ⟨η, h⟩ := NS.mk_surjective (ε • NS.H _ + r • (x m - ξ))
    simp only [← NS.coe_sub, ← NS.coe_smul, ← NS.coe_add, ← h, deg_mk_mul_mk] at a b
    have := lift_nonneg (A := A) (j := j) a b
    rw [← e, h, map_add, map_smul, map_smul, ← neg_le_iff_add_nonneg', e] at this
    refine (neg_le_neg (smul_le_smul_of_nonneg_left ?_ p.le)).trans this
    rw [← sum_lift_rulings]
    exact Finset.single_le_sum (f := fun j : Fin n => A.lift u j (Varieties.rulings _)) (fun _ _ => by simpa using Multi.lift_mono (Varieties.nef_rulings _).nonneg) (Finset.mem_univ j)
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ((key p 1).and (key p (-1))).mono fun m h => ?_
  simpa only [one_smul, neg_smul, neg_le_neg_iff, map_sub, mem_closedBall_iff_norm, NS.norm_le_iff] using h

theorem Fits.value {j : Fin n} {K ξ} (f : Fits (fam (A.ground j) u) K (NS.mk ξ)) (k : IsIdeal (fam (A.ground j) u) K) :
    Fits (A.scaled u n) (fun i => (Fun.value A.k j).subsystemMap (K i)) (A.lift u j ξ) := by
  obtain ⟨⟨φ, h, e⟩, Z, z, a, b, c⟩ := And.intro (exists_carries A u j) f
  have a' := tendsto_lift e (fun _ => NS.nef_cls _) a
  refine ⟨_, fun m => h.isIdeal (z m), by simpa only [h.cls (z _).whole, SitedFieldEmbedding.whole_subsystemMap, e ξ] using a', ?_, ?_⟩
  · simpa only [h.divisor (z _).1, h.divisor k.1, map_sub, sub_sub_cancel] using a'.sub (tendsto_lift e (fun m => by simp [(z m).divisor_eq]) (a.sub b))
  have := ((tendsto_lift e (fun m => ?_) ((a.add c).add_const (NS.cls _ fun i => (K i).sub))).sub_const (φ (NS.cls _ fun i => (K i).sub))).sub a'
  · simpa only [h.localShare k.1 (z _).1, map_add, add_sub_cancel_right, add_sub_cancel_left, map_zero] using this
  convert NS.nef_cls (𝓕 := fam (A.ground j) u) fun i => ((K + Z m) i).sub using 1
  simp only [localShare, k.divisor_eq, (k.add (z m).1).divisor_eq, Pi.add_apply, whole_add, NS.cls_fun_mul k.whole (z m).whole]; abel

theorem exists_nodes (h : O.Small B) (ne : s.Nonempty) (pos : ∀ i, 0 < u i) (top : Tendsto u 𝒩 atTop) : ∃ C : ℕ, ∀ q > 0,
    ∃ (L : _) (f : A.Hom L) (γ : Type) (_ : Fintype γ) (z : γ → (A.gen n).Hom L), Fintype.card γ = q ^ (2 * s.card) ∧ (∀ g, (z g).comp (A.diag _) = f) ∧
      ((C * q : ℝ) • f.ns (O.whole u s B) - ∑ g, (z g).ns (divisor ((A.gen n).scaled u n) (cube O u s B))).Nef ∧ ∀ X, IsIdeal (A.scaled u n) X →
        ∑ g, (z g).ns (divisor ((A.gen n).scaled u n) (cube O u s B + parts (A.diag _) X)) ≤ f.ns (NS.cls _ fun i => (X i).whole) := by
  let V (j : Fin n) := (A.S j).cls ((O.of j).prod B.members)
  have deg (j : Fin n) : 0 ≤ (O.of j).degree B * ((V j).1 0 + (V j).1 1) :=
    mul_nonneg ((O.of j).degree_nonneg B) (add_nonneg ((Surf.nef_cls _).fst_nonneg 0) ((Surf.nef_cls _).fst_nonneg 1))
  have sq (j : Fin n) : 0 < Surf.dot (V j) (V j) := by
    have n := (h j).proper.nef_rest (A.point j)
    linarith [(n.dot_nonneg n).trans_eq ((h j).dot_sub_sq (A.point j) (V j)), (h j).weight_pos]
  obtain ⟨C, one, big⟩ := ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually ((eventually_ge_atTop 1).and (eventually_all.2 fun j : Fin n =>
    (tendsto_id.atTop_mul_const (sq j)).eventually_gt_atTop (2 * (O.of j).weight B + 4 * (O.of j).degree B * ((V j).1 0 + (V j).1 1))))).exists
  refine ⟨C, fun q q0 => ?_⟩
  have : NeZero (q ^ 2) := ⟨by positivity⟩
  let L := A.upow (power (tower (q ^ 2)) n)
  let z (j : Fin n) a := ((A.ground j).centres _ a).push (row A (q ^ 2) j)
  have ideal (j : Fin n) (a) : IsIdeal (fam (L.ground j) u) fun i => (O.of j).ham (z j a) B (u i) := by simpa using isIdeal_hamming_of_small (h j) (z j a) top one_pos
  let K (j : Fin n) a i := (Fun.value L.k j).subsystemMap ((O.of j).ham (z j a) B (u i))
  have k (j a) : IsIdeal (L.scaled u n) (K j a) := isIdeal_value (ideal j a)
  have k' (j) : IsIdeal (L.scaled u n) (∏ a, K j a) := .prod fun a _ => k j a
  obtain ⟨γ, _, g, card, grid⟩ := exists_grid k (fun j a b n => by
    simpa [Pi.add_def] using divisor_value_eq_zero (A := L) (j := j) ((ideal j a).1.add (ideal j b).1)
      (by simpa using divisor_ham_add_ham_eq_zero_of_orthogonal (h j) (h j) (z := z j a) (z' := z j b) rfl top one_pos one_pos (dot_centres (h j) _ n))) s
  have part : IsPart ((A.gen n).scaled u n) (cube O u s B) := isPart_sum (fun j => by simpa using h.isIdeal_hamming₂ (Finset.singleton_nonempty j) pos top one_pos) s
  have sum {X} (x : IsPart (A.scaled u n) X) : ∑ a, (node A (g a)).ns (divisor ((A.gen n).scaled u n) (cube O u s B + parts (A.diag _) X)) =
      divisor (L.scaled u n) (∑ j ∈ s, ∏ a, K j a + parts (A.diag _) X) := by
    rw [grid _ ((carries _).isPart x)]
    refine Finset.sum_congr rfl fun a _ => ((carries _).divisor (part.add ((carries _).isPart x))).symm.trans (congrArg _ (funext fun i => ?_))
    simp only [Pi.add_apply, SitedFieldEmbedding.subsystemMap_add, cube, Finset.sum_apply, map_sum', K, z, ← point_node, O.hamming_singleton]
    refine congrArg₂ _ (Finset.sum_congr rfl fun j _ => ?_) ?_
    · obtain ⟨C, N, D, e⟩ := ((O.of j).ham (A.point j) B (u i)).exists_rep
      simp only [Origin.hamming_push, ← e, SitedFieldEmbedding.subsystemMap_subsys, MultiSurfaceFunctions.map_value]; rfl
    · obtain ⟨C, N, D, e⟩ := (X i).exists_rep
      simp only [← e, SitedFieldEmbedding.subsystemMap_subsys, MultiSurfaceFunctions.map_map, ← Multi.Hom.comp_emb, node_diag]
  refine ⟨L, A.diag _, γ, ‹_›, fun a => node A (g a), by simp [card, pow_mul], fun _ => node_diag _, ?_, fun X x => ?_⟩
  swap
  · have y := (carries (A.diag (power (tower (q ^ 2)) n))).isIdeal x
    rw [sum x.1, add_comm, Hom.numericalMap_cls _ x.whole]
    refine (divisor_add_le y (isPart_sum k' s)).trans ?_
    simpa only [y.divisor_eq, SitedFieldEmbedding.whole_subsystemMap] using sub_le_self _ (NS.cls_nonneg _)
  have zero {L} (f : A.Hom L) : parts (n := n) f 0 = 0 := funext fun _ => by simp [parts, SubsystemClass.zero_def]
  replace sum := sum isPart_zero
  simp only [zero, add_zero] at sum
  rw [sum, Origins.whole, map_sum, Finset.smul_sum]
  refine (Fits.sum (fun j => ?_) k' ne).nef
  have x := (O.of j).fixed_prod B.members
  convert (fits_balls pos top (h j) (x.pow (C * q)) (row A (q ^ 2) j) ?_).value (A := L) (.prod fun a _ => ideal j a) using 1
  · ext; simp only [Finset.prod_apply, map_prod, K, z]
  · rw [row_diag, ← map_smul, ← map_smul, ← Nat.cast_mul, ← Surf.cls_pow x, pullback_eq (isLine_cls pos (x.pow _)), Hom.numericalMap_lift _ (rational_pow top (x.pow _))]; rfl
  have q1 : (1 : ℝ) ≤ q := mod_cast q0
  have w := (h j).weight_pos
  have b : _ < (C : ℝ) * _ := big j
  have d := deg j
  rw [Surf.cls_pow x]
  change _ + _ * ((((C * q : ℕ) : ℝ) • V j).1 0 + (((C * q : ℕ) : ℝ) • V j).1 1) < Surf.dot (((C * q : ℕ) : ℝ) • V j) (((C * q : ℕ) : ℝ) • V j)
  simp only [Surf.dot_smul_left, Surf.dot_smul_right, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
  push_cast
  linear_combination C * (q : ℝ) ^ 2 * b + 2 * (O.of j).weight B * q ^ 2 * one + 4 * C * q * mul_le_mul_of_nonneg_left q1 d

end RankTwoForms.Hybrid.Grid
