import Gln.Motives.AbelianVarieties.Shtukas.Theta.ProofSteps
import Gln.Motives.AbelianVarieties.Shtukas.Chart.Product
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Size
import Gln.Motives.AbelianVarieties.Flags
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Theta.LowerProof
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Topology Finset
open scoped BigOperators

section Amenable
variable {L ι : Type*} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] [Fintype ι] [DecidableEq ι] {g : (ι → ℤ) → GaussianFoundations.Flag L → GaussianFoundations.Flag L} (iso : ∀ a, Isometry (g a))
  (zero : ∀ x, g 0 x = x) (add : ∀ a b x, g (a + b) x = g a (g b x)) {B : GaussianFoundations.Flag L} {δ : ℝ}

theorem exists_upper {α : Type*} (f : α → GaussianFoundations.Flag L) (x : GaussianFoundations.Flag L) (s : Finset α) :
    ∃ z, dist z x ≤ ∑ a ∈ s, dist (f a) x ∧ ∀ a ∈ s, f a ≤ z := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨x, by simp⟩
  | insert a s h ih =>
    obtain ⟨z, d, le⟩ := ih
    refine ⟨f a ⊔ z, ?_, by simpa using fun b hb => le_sup_of_le_right (le b hb)⟩
    have k := dist_sq_sort (f a) z x x
    rw [sup_idem] at k
    have : dist (f a ⊔ z) x ≤ dist (f a) x + dist z x := le_of_sq_le_sq (by
      nlinarith [sq_nonneg (dist (f a ⊓ z) (x ⊓ x)), mul_nonneg (dist_nonneg (x := f a) (y := x)) (dist_nonneg (x := z) (y := x))])
      (by positivity)
    rw [sum_insert h]; linarith

include iso zero add

theorem exists_nearly_fixed (m : ℕ) (hδ : 0 ≤ δ) (h : ∀ k, ∀ j ≤ m + 1, dist (g (Pi.single k (j : ℤ)) B) B ≤ δ) (s : Finset ι) :
    ∃ x, dist x B ≤ s.card * δ ∧ ∀ k ∈ s, dist (g (Pi.single k 1) x) x ≤ (2 * Fintype.card ι + 1) * δ / (m + 1) := by
  induction s using Finset.induction with
  | empty => exact ⟨B, by simp⟩
  | insert k s hk ih =>
    obtain ⟨x, d, fix⟩ := ih
    let f (j : Fin (m + 1)) := g (Pi.single k (j.val : ℤ)) x
    have near (j) (hj : j ≤ m + 1) : dist (g (Pi.single k (j : ℤ)) x) B ≤ s.card * δ + δ :=
      (dist_triangle _ (g _ B) _).trans (add_le_add (((iso _).dist_eq _ _).trans_le d) (h k j hj))
    refine ⟨bar f, ?_, fun l hl => ?_⟩
    · have := bar_dist f fun _ => B
      rw [bar_const] at this
      refine this.trans (expect_le univ_nonempty fun j _ => (near j j.2.le).trans_eq ?_)
      rw [card_insert_of_notMem hk]; push_cast; ring
    rw [(iso _).map_bar]
    rcases mem_insert.1 hl with rfl | hl
    · have e : bar f = bar fun j => f (finRotate _ j) :=
        bar_eq_of_test fun φ => (Fintype.expect_equiv (finRotate _) _ _ fun _ => rfl).symm
      rw [e]
      refine (bar_dist _ _).trans ?_
      rw [Fintype.expect_eq_sum_div_card, Fintype.sum_eq_single (Fin.last m), Fintype.card_fin]
      · push_cast
        gcongr
        simp only [f, finRotate_last, ← add, ← Pi.single_add, Fin.val_last, Fin.val_zero, Nat.cast_zero, Pi.single_zero, zero]
        have a := near (m + 1) le_rfl
        have b : (s.card : ℝ) * δ ≤ Fintype.card ι * δ := by gcongr; exact card_le_univ s
        push_cast at a
        rw [add_comm (1 : ℤ)]
        linarith [dist_triangle_right (g (Pi.single l (m + 1 : ℤ)) x) x B]
      · intro j hj
        simp only [f, coe_finRotate_of_ne_last hj, ← add, ← Pi.single_add]
        simp [add_comm]
    · refine (bar_dist _ _).trans (expect_le univ_nonempty fun j _ => ?_)
      simp only [f]
      rw [← add, add_comm, add, (iso _).dist_eq]
      exact fix l hl

theorem dist_le_sum (x : GaussianFoundations.Flag L) (a : ι → ℤ) : dist (g a x) x ≤ ∑ k, |(a k : ℝ)| * dist (g (Pi.single k 1) x) x := by
  let ν : AddGroupSeminorm (ι → ℤ) :=
    { toFun a := dist (g a x) x
      map_zero' := by simp [zero]
      add_le' a b := by
        rw [add, add_comm, ← (iso a).dist_eq (g b x) x]; exact dist_triangle ..
      neg' a := by rw [← (iso a).dist_eq, ← add, add_neg_cancel, zero, dist_comm] }
  have nat (n : ℕ) (b) : ν (n • b) ≤ n * ν b := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul]; push_cast; linarith [map_add_le_add ν (n • b) b]
  have int (n : ℤ) (b) : ν (n • b) ≤ |(n : ℝ)| * ν b := by
    obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [natCast_zsmul]; exact (nat n b).trans (by simp)
    · rw [neg_smul, map_neg_eq_map, natCast_zsmul]; exact (nat n b).trans (by simp)
  have e : a = ∑ k, a k • Pi.single k (1 : ℤ) := by ext; simp [Pi.single_apply]
  calc ν a = ν (∑ k, a k • Pi.single k (1 : ℤ)) := congrArg ν e
    _ ≤ _ := (le_sum_of_subadditive ν (map_zero ν).le (map_add_le_add ν) _ _).trans (sum_le_sum fun k _ => int _ _)

theorem amenable (r : ℕ) (hδ : 0 ≤ δ) (h : ∀ k, ∀ j ≤ (2 * r + 1) ^ Fintype.card ι * (Fintype.card ι * r) *
      (2 * Fintype.card ι + 1) + 1, dist (g (Pi.single k (j : ℤ)) B) B ≤ δ) :
    ∃ x z, dist x B ≤ (Fintype.card ι + 1) * δ ∧ dist z B ≤ (Fintype.card ι + 1) * δ ∧
      ∀ a : ι → ℤ, (∀ k, |a k| ≤ r) → g a x ≤ z := by
  obtain ⟨x, d, fix⟩ := exists_nearly_fixed iso zero add _ hδ h univ
  obtain ⟨z, e, le⟩ := exists_upper (g · x) x (Fintype.piFinset fun _ : ι => Icc (-r : ℤ) r)
  rw [card_univ] at d
  refine ⟨x, z, by linarith, ?_, fun a ha => le a (Fintype.mem_piFinset.2 fun k => mem_Icc.2 (abs_le.1 (ha k)))⟩
  suffices dist z x ≤ δ by linarith [dist_triangle z x B]
  refine e.trans ((sum_le_sum fun a ha => (dist_le_sum iso zero add x a).trans (sum_le_sum fun k hk =>
    mul_le_mul (b := (r : ℝ)) ?_ (fix k hk) dist_nonneg r.cast_nonneg)).trans ?_)
  · exact_mod_cast abs_le.2 (mem_Icc.1 (Fintype.mem_piFinset.1 ha k))
  have c : (Icc (-r : ℤ) r).card = 2 * r + 1 := by rw [Int.card_Icc]; omega
  simp only [sum_const, Fintype.card_piFinset, c, prod_const, card_univ, nsmul_eq_mul, ← mul_div_assoc]
  rw [div_le_iff₀ (by positivity)]
  push_cast; linarith

end Amenable

section Disp
variable (S : System) {V X X' : Type} [AddCommGroup V] [Finite V] [AddCommGroup X] [Finite X] [AddCommGroup X'] [Finite X']
  (ex : S.Exact) (y : S.Flag V)

def shearDisplacement₂ (z : S.Flag X) (f : V →+ X) : ℝ := dist (S.move (shear f) (S.oplus y z)) (S.oplus y z)

theorem shearDisplacement_move (z : S.Flag X) (e : X ≃ X') (he : ∀ a b, e (a + b) = e a + e b) (f : V →+ X) {f' : V →+ X'}
    (h : ∀ x, f' x = e (f x)) : shearDisplacement₂ S y (S.move e z) f' = shearDisplacement₂ S y z f := by
  have k := S.move_oplus y z (.refl V) e
  rw [S.move_refl] at k
  rw [shearDisplacement₂, shearDisplacement₂, ← k, ← S.dist_move ((Equiv.refl V).prodCongr e) _ (S.oplus y z), S.move_move, S.move_move]
  congr 2; ext <;> simp [h, he]

include ex

theorem disp_oplus_prod_zero_le (z : S.Flag X) (z' : S.Flag X') (f : V →+ X) : shearDisplacement₂ S y (S.oplus z z') (f.prod 0) ≤ shearDisplacement₂ S y z f := by
  have k := S.dist_oplus_le (S.move (shear f) (S.oplus y z)) (S.oplus y z) (S.move (.refl _) z') z'
  rw [← S.move_oplus, S.move_refl, dist_self, add_zero, ← S.dist_move (.prodAssoc V X X'), S.move_move] at k
  rw [shearDisplacement₂, ← S.oplus_assoc _ _ ex, S.move_move]
  refine le_of_eq_of_le ?_ k
  congr 2; ext <;> simp

theorem disp_oplus_prod_le_add (z : S.Flag X) (z' : S.Flag X') (f : V →+ X) (f' : V →+ X') :
    shearDisplacement₂ S y (S.oplus z z') (f.prod f') ≤ shearDisplacement₂ S y z f + shearDisplacement₂ S y z' f' := by
  have a := disp_oplus_prod_zero_le S ex y z z' f
  have b := disp_oplus_prod_zero_le S ex y z' z f'
  rw [← shearDisplacement_move S y _ (.prodComm X' X) (fun _ _ => rfl) _ (f' := AddMonoidHom.prod 0 f') fun _ => rfl, S.oplus_comm] at b
  refine (dist_triangle _ (S.move (shear ((0 : V →+ X).prod f')) (S.oplus y (S.oplus z z'))) _).trans (add_le_add (le_of_eq_of_le ?_ a) b)
  rw [shearDisplacement₂, ← S.dist_move (shear ((0 : V →+ X).prod f')) _ (S.oplus y _), S.move_move]
  congr 2; ext <;> simp

theorem disp_powFin_le_mul {δ : ℝ} (n : ℕ) (f : Fin n → V →+ V) (h : ∀ k, shearDisplacement₂ S y y (f k) ≤ δ) :
    shearDisplacement₂ S y (powFin S.toSpaces y n) (AddMonoidHom.pi f) ≤ n * δ := by
  induction n with
  | zero =>
    have : shear (AddMonoidHom.pi f) = .refl _ := Equiv.ext fun _ => Prod.ext rfl (Subsingleton.elim _ _)
    simp [shearDisplacement₂, this]
  | succ n ih =>
    rw [powFin, shearDisplacement_move S y _ _ _ ((f 0).prod (AddMonoidHom.pi fun k : Fin n => f k.succ))]
    · push_cast; linarith [disp_oplus_prod_le_add S ex y y (powFin S.toSpaces y n) (f 0) (AddMonoidHom.pi fun k : Fin n => f k.succ),
        h 0, ih _ fun k => h k.succ]
    · intro x; ext k; cases k using Fin.cases <;> simp
    · intro a b; ext k; cases k using Fin.cases <;> simp

theorem disp_power_le_card_mul {ι : Type} [Fintype ι] {δ : ℝ} (f : ι → V →+ V) (h : ∀ k, shearDisplacement₂ S y y (f k) ≤ δ) :
    shearDisplacement₂ S y (power S.toSpaces ι y) (AddMonoidHom.pi f) ≤ Fintype.card ι * δ := by
  rw [power, shearDisplacement_move S y _ _ (fun _ _ => rfl) (AddMonoidHom.pi fun k => f ((Fintype.equivFin ι).symm k))]
  · exact disp_powFin_le_mul S ex y _ _ fun _ => h _
  · intro x; ext; simp

end Disp

variable {W : HeightedPlaceSystem} {I : Index} {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (Y : Coeff W I ℓ)

theorem same_iff {Ω : I → Type} {y z : ∀ i, W.Flag (Ω i)} :
    (W.generic I).Same y z ↔ ∀ ε > 0, ∀ᶠ i in I.𝒰, dist (y i) (z i) ≤ ε * √(I.U i) := by
  have (c i) (y : W.Flag (Ω i)) : ((W.generic I).red c i).flag y = y := FiniteCoverTheory.Flags.push_id y
  simp only [Fibre.Same, this]
  exact forall₂_congr fun _ _ => ⟨fun h => h.exists.choose_spec, fun h => .of_forall fun _ => h⟩

theorem smul_congr {i} {a b : ℤ_[ℓ]} (h : PadicInt.toZModPow (Y.n i) a = PadicInt.toZModPow (Y.n i) b) (x : Y.V i) :
    a • x = b • x := by
  obtain ⟨r, k⟩ := Y.coords
  obtain ⟨e, -⟩ := k i
  have z : (ℓ ^ Y.n i) • x = 0 := e.injective (by
    rw [map_nsmul, map_zero]; ext; rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]; rfl)
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton'] at h
  obtain ⟨c, h⟩ := h
  rw [← sub_eq_zero, ← sub_smul, ← h, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, z, smul_zero]

theorem γ_zero {i} : γ (Y.V i) (0 : Tors ℓ ι (Y.n i)) = .refl _ := by ext <;> simp [γ]

theorem γ_add {i} (a b : Tors ℓ ι (Y.n i)) : γ (Y.V i) (a + b) = (γ _ b).trans (γ _ a) := by
  ext x k
  · rfl
  change x.2 k + (a k + b k).val • x.1 = x.2 k + (b k).val • x.1 + (a k).val • x.1
  rw [add_assoc, ← add_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[ℓ], ← Nat.cast_smul_eq_nsmul ℤ_[ℓ]]
  congr 1
  refine smul_congr Y ?_ _
  rw [map_natCast, map_natCast]; simp [add_comm]

def pt (B : GL ι ℤ_[ℓ]) (n : ℕ) (c : ι → ℤ) : Tors ℓ ι n := (padicMatrixToZModPow n B.val).mulVec fun k => (c k : ZMod (ℓ ^ n))

theorem pt_zero (B : GL ι ℤ_[ℓ]) (n : ℕ) : pt B n 0 = 0 := by ext; simp [pt, Matrix.mulVec]

theorem pt_add (B : GL ι ℤ_[ℓ]) (n : ℕ) (c c') : pt B n (c + c') = pt B n c + pt B n c' := by
  rw [pt, pt, pt, ← Matrix.mulVec_add]; congr; ext; simp

theorem exists_pt {B : GL ι ℤ_[ℓ]} {n r : ℕ} {a a' : Tors ℓ ι n} (h : torsDist B a a' ≤ r) :
    ∃ c : ι → ℤ, (∀ k, |c k| ≤ r) ∧ a' = a + pt B n c := by
  refine ⟨fun k => -((padicMatrixToZModPow n (B⁻¹).val).mulVec (a - a') k).valMinAbs, fun k => ?_, ?_⟩
  · have := (norm_le_pi_norm _ k).trans h
    rw [Real.norm_eq_abs] at this
    rw [abs_neg]; exact_mod_cast this
  have e : padicMatrixToZModPow n B.val * padicMatrixToZModPow n (B⁻¹).val = 1 := by rw [padicMatrixToZModPow, padicMatrixToZModPow, ← Matrix.map_mul, B.mul_inv]; simp
  simp only [pt, Int.cast_neg, ZMod.coe_valMinAbs]
  rw [← Pi.neg_def, Matrix.mulVec_neg, Matrix.mulVec_mulVec, e]; simp

theorem dist_γ {i} (B : GL ι ℤ_[ℓ]) (c : ι → ℤ) {δ : ℝ} (h : ∀ k, shearDisplacement₂ W.toSystem (Y.y i) (Y.y i) (c k • .id _) ≤ δ) :
    dist (W.move (γ _ (pt B (Y.n i) c)) (W.oplus (Y.y i) (bettiFlag W.toSpaces B (Y.y i))))
      (W.oplus (Y.y i) (bettiFlag W.toSpaces B (Y.y i))) ≤ Fintype.card ι * δ := by
  refine (shearDisplacement_move W.toSystem _ _ _ (map_add (actEquiv _ B)) _ fun x => ?_).trans_le (disp_power_le_card_mul W.toSystem W.exact _ _ h)
  ext k
  change (pt B (Y.n i) c k).val • x = ∑ j, B.val k j • c j • x
  simp only [← Int.cast_smul_eq_zsmul ℤ_[ℓ] (c _), ← mul_smul, ← sum_smul]
  rw [← Nat.cast_smul_eq_nsmul ℤ_[ℓ]]
  refine smul_congr Y ?_ _
  rw [map_natCast, ZMod.natCast_zmod_val]
  simp [pt, Matrix.mulVec, dotProduct, padicMatrixToZModPow]

theorem exists_pair (B : I → GL ι ℤ_[ℓ]) {r : I → ℕ} (hr : I.Negligible fun i => r i) :
    ∃ x z : ∀ i, W.Flag (Y.Big ι i), (W.generic I).Same (Y.plus fun i => bettiFlag W.toSpaces (B i) (Y.y i)) x ∧
      (W.generic I).Same (Y.plus fun i => bettiFlag W.toSpaces (B i) (Y.y i)) z ∧
      ∀ i (a a' : Tors ℓ ι (Y.n i)), torsDist (B i) a a' ≤ r i → W.move (γ _ a') (x i) ≤ W.move (γ _ a) (z i) := by
  let M i := (2 * r i + 1) ^ Fintype.card ι * (Fintype.card ι * r i) * (2 * Fintype.card ι + 1) + 1
  have hM : I.Negligible fun i => M i := by
    simp only [M]; push_cast
    exact (((Index.Negligible.pow ((hr.const_mul 2).add (.const 1)) _).mul (hr.const_mul _)).mul (.const _)).add (.const 1)
  let d i (j : ℕ) := shearDisplacement₂ W.toSystem (Y.y i) (Y.y i) ((j : ℤ) • .id _)
  choose m hm le using fun i => exists_max_image (Iic (M i)) (d i) nonempty_Iic
  have small := same_iff.1 (Y.smul (fun i => m i) (hM.of_le (.of_forall fun i => by simpa using mem_Iic.1 (hm i))))
  have pos i : 0 ≤ d i (m i) := dist_nonneg
  have key i := amenable (g := fun c => W.move (γ (Y.V i) (pt (B i) (Y.n i) c)))
    (B := Y.plus (fun i => bettiFlag W.toSpaces (B i) (Y.y i)) i) (δ := Fintype.card ι * d i (m i))
    (fun _ => .of_dist_eq fun _ _ => W.dist_move ..) (fun _ => by rw [pt_zero, γ_zero, W.move_refl])
    (fun _ _ _ => by rw [pt_add, γ_add, W.move_move]) (r i) (mul_nonneg (Nat.cast_nonneg _) (pos i))
    fun k j hj => dist_γ Y _ _ fun l => by
      rw [Pi.single_apply]; split_ifs
      exacts [le i j (mem_Iic.2 hj), le i 0 (by simp)]
  choose x z hx hz h using key
  have same {x : ∀ i, W.Flag (Y.Big ι i)} (hx : ∀ i, dist (x i) (Y.plus (fun i => bettiFlag W.toSpaces (B i) (Y.y i)) i) ≤
      (Fintype.card ι + 1) * (Fintype.card ι * d i (m i))) :
      (W.generic I).Same (Y.plus fun i => bettiFlag W.toSpaces (B i) (Y.y i)) x := same_iff.2 fun ε hε => by
    filter_upwards [small (ε / (Fintype.card ι + 1) ^ 2) (by positivity)] with i (hi : d i (m i) ≤ _)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hi
    rw [dist_comm]
    nlinarith [hx i, pos i, mul_nonneg (Fintype.card ι).cast_nonneg (pos i)]
  refine ⟨x, z, same hx, same hz, fun i a a' le => ?_⟩
  obtain ⟨c, hc, rfl⟩ := exists_pt le
  rw [γ_add, ← W.move_move]
  exact W.move_mono _ (h i c hc)

end ShtukaTheory.Theta.LowerProof
