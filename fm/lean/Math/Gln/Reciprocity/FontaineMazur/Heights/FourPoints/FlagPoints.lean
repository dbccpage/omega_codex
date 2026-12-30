import Gln.Reciprocity.FontaineMazur.Heights.FourPoints.AbsorbingMeans
import Gln.Reciprocity.FontaineMazur.Heights.DigitPointsBoxes
import Gln.Reciprocity.FontaineMazur.Heights.DigitPointLaws

open Finset Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open scoped NNReal RealInnerProductSpace Matrix
noncomputable section
namespace FontaineMazurTheory.Heights

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ Γ Δ : Type} [Fintype ι]
  [Fintype κ] [Finite Γ] [Nonempty Γ] [Finite Δ] [Nonempty Δ]

open CenteredFamily HeightUpperBound

variable {Λ : ℝ} {n : κ → ℕ} {a : ι → DigitProfile}

theorem entropy_le_sum_of_card_le {T : SampleSpace → Γ} (hT : Uniform T) (f : Γ → κ → ℤ) (t : κ → Finset ℤ)
    (e : κ → ℕ) (mem : ∀ x k, f x k ∈ t k) (card : ∀ k, #(t k) ≤ 2 ^ e k) :
    entropy (f ∘ T) ≤ (∑ k, (e k : ℝ)) * Real.log 2 := by
  classical
  have := Fintype.ofFinite Γ
  rw [hT.entropy_comp]
  refine (entropy_le_log_card (t := Fintype.piFinset t) univ_nonempty fun x _ =>
    Fintype.mem_piFinset.2 (mem x)).trans ?_
  rw [← Nat.cast_sum, ← Real.log_pow, ← prod_pow_eq_pow_sum, Fintype.card_piFinset]
  exact Real.log_le_log (mod_cast prod_pos fun k _ => card_pos.2 ⟨_, mem (Classical.arbitrary Γ) k⟩)
    (mod_cast prod_le_prod' fun k _ => card k)

theorem hasSmallCarry_boxVal (n : κ → ℕ) : HasSmallCarry √(Fintype.card κ) (Box.val (n := n)) id Box.val := by
  refine fun E D h => Real.sqrt_le_sqrt ((entropy_le_sum_of_card_le h
    (fun q => Box.val (q.1 + q.2) - (Box.val q.1 + Box.val q.2)) (fun k => {0, -((2 ^ n k : ℕ) : ℤ)}) 1
    (fun q k => ?_) fun k => card_le_two).trans ?_)
  · simp only [Pi.sub_apply, Pi.add_apply, Box.val, mem_insert, mem_singleton]
    rcases lt_or_ge ((q.1 k).val + (q.2 k).val) (2 ^ n k) with lt | le
    · have := ZMod.val_add_of_lt lt; omega
    · have := ZMod.val_add_val_of_le le; omega
  · simpa using mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.log_two_lt_d9.le.trans (by norm_num))

theorem abs_mulVec_boxVal_le {σ : Type} (T : Matrix σ κ ℤ) (d : Box n) (i : σ) :
    |(T *ᵥ Box.val d) i| ≤ ∑ k, |T i k| * 2 ^ n k := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_mul, Box.val, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (mod_cast (d k).val_le) (abs_nonneg _)

theorem leAlong_zeta_one_of_carry {G : Type} [Finite G] [AddCommGroup G] {α : κ → DigitProfile} {φ : G → κ → ℤ}
    {e : ℝ} (full : Full X α φ) (le : α ≤ (1 : ℝ≥0) • 1) (carry : HasSmallCarry e φ id φ) :
    LeAlong id (zeta X α φ) 1 (4 * e) := by
  classical
  have := Fintype.ofFinite G
  intro E D h
  have near := (carry.comp (piIntCastHom κ F)).dist_digitFamily_le (X := X) le h
  have eq := (full E h.fst).digitPoint_add_coneAdd_info (Z := D) (V' := fun o k => φ (D o) k)
    (h.independent.comp_left fun d k => (φ d k : 𝓞 F)) (fun _ _ e => by simp only [e]) le
  rw [one_smul] at eq
  rw [one_apply h.snd, zeta_apply _ _ h.fst, ← eq]
  rw [NNReal.coe_one, mul_one] at near
  exact (dist_coneAdd_right_le ..).trans near

variable [DecidableEq κ]

theorem hasData_backward (hΛ : 0 ≤ Λ) {s : Finset κ} {n' : s → ℕ} {J : Matrix κ κ ℤ} (hJ : J.det ≠ 0)
    {B : Matrix s s ℤ} (hB : B.det ≠ 0) (short : ∀ i, ∑ k, |∑ j, B i j * J j k| * 2 ^ n k ≤ 2 ^ n' i)
    (le : ∀ i, a i ≤ 1) (fits : ∀ i k, Fits (n k) (a i)) (fits' : ∀ i k, Fits (n' k) (a i)) :
    HasData X (fun d : Box n => J *ᵥ Box.val d) Λ (4 * √(Fintype.card κ)) (fun i k => if k ∈ s then a i else 0)
      (fun i => #s * logMass (a i))
      (∑ k, cost (2 * Λ) (boxPoint X a fun _ => n' k) + 100 * Λ * Fintype.card ι * #s) := by
  have full (i) : Full X (fun _ => a i) fun d : Box n => J *ᵥ Box.val d :=
    (full_box (fits i)).mulVec hJ fun _ _ _ => le_rfl
  have below (i) : (fun k => if k ∈ s then a i else 0) ≤ fun _ => a i := fun k => by
    beta_reduce; split_ifs <;> simp
  let φ (d : Box n) := B *ᵥ fun k : s => (J *ᵥ Box.val d) k
  have full' (i) : Full X (fun _ => a i) φ :=
    ((full i).restrict (e := fun k : s => k.1) Subtype.val_injective).mulVec hB fun _ _ _ => le_rfl
  have eq (i) : zeta X (fun _ => a i) φ =
      zeta X (fun k => if k ∈ s then a i else 0) fun d : Box n => J *ᵥ Box.val d := by
    rw [zeta_mulVec hB fun _ _ _ => le_rfl, ← zeta_embedding (.subtype (· ∈ s)) (by simp +contextual)]
    congr 1
    exact funext fun k => (if_pos k.2).symm
  refine ⟨fun i => zeta X (fun _ => a i) φ, fun i => ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa only [eq] using ((full i).of_le (below i)).absorbs
  · simp only [eq]
    exact leAlong_zeta_one_of_carry ((full i).of_le (below i)) ((below i).trans fun _ => by simpa using le i)
      ((hasSmallCarry_boxVal n).comp J.mulVecLin)
  · simp [(full' i).inner_one, profileMass]
  · refine (cost_penalisedHeight_pi_zeta_le hΛ full' (n := n') (fun i _ => le i) fun d i => ?_).trans
      (add_le_add (cost_penalisedHeight_pi_box_le (by positivity) fits') (by simp))
    have h := abs_mulVec_boxVal_le (B * J.submatrix (fun k : s => k.1) id) d i
    rw [← Matrix.mulVec_mulVec] at h
    exact h.trans (short i)

theorem hasData_forward (hΛ : 0 ≤ Λ) {s : Finset κ} {n' : s → ℕ} {J : Matrix κ κ ℤ} {b : Matrix κ s ℤ}
    (inj : Function.Injective b.mulVec) (zero : ∀ k ∉ s, ∀ i, (J * b) k i = 0)
    (short : ∀ k, ∑ i, |b k i| * 2 ^ n' i ≤ 2 ^ n k) (le : ∀ i, a i ≤ 1) (fits : ∀ i k, Fits (n' k) (a i)) :
    HasData X (fun d : Box n => J *ᵥ Box.val d) Λ (4 * √(Fintype.card κ)) (fun i k => if k ∈ s then a i else 1)
      (fun i => (∑ k, (n k : ℝ) + 2 * Fintype.card κ - ∑ k, (n' k : ℝ)) * Real.log 2 + #s * logMass (a i))
      (∑ k, cost Λ (boxPoint X a fun _ => n' k)) := by
  let U (q : Box n × Box n') : κ → ℤ := Box.val q.1 - b *ᵥ Box.val q.2
  let y (i) : CenteredFamily X (Box n × Box n') := (boxPoint X (fun _ => a i) n').comap Prod.snd isBalanced_snd
  have full (i) : Full X (fun _ => a i) (Box.val (n := n')) := full_box (fits i)
  refine ⟨fun i => (y i ∔ infoComp X U).map Prod.fst isBalanced_fst, fun i => ⟨?_, ?_, ?_⟩, ?_⟩
  · have h₁ := ((full i).absorbs.mulVec (β := fun k => if k ∈ s then a i else 1) (J * b) fun k j ne =>
      (if_pos (not_not.1 fun h => ne (zero k h j))).le).comap (isBalanced_snd (α := Box n))
    have h₂ := absorbs_infoComp (X := X) (α := fun k => if k ∈ s then a i else 1) (φ := fun q => J *ᵥ U q)
      (π := U) (c := 1) (fun k => by beta_reduce; split_ifs <;> simp [le i])
      fun _ _ _ _ e => by simp only [e]
    rw [one_smul] at h₂
    have e : (fun d : Box n => J *ᵥ Box.val d) ∘ Prod.fst =
        (fun d => (J * b) *ᵥ Box.val d) ∘ Prod.snd + fun q => J *ᵥ U q := by
      funext q; simp [U, Matrix.mulVec_sub]
    exact Absorbs.map (e ▸ (h₁.coneAdd_right h₂).add (h₂.coneAdd_left h₁)) _
  · have carry : HasSmallCarry √(Fintype.card κ) U (fun d : Box n => (d, 0)) Box.val := fun E D h => by
      refine le_trans (le_of_eq ?_) (hasSmallCarry_boxVal n (E := Prod.fst ∘ E) (D := D)
        (h.comp (isBalanced_fst.prodMap isBalanced_id)))
      congr 2
      funext o
      simp only [U, Pi.sub_apply, Pi.add_apply, Function.comp_apply, Prod.fst_add, Prod.snd_add, add_zero, id]
      abel
    have h₁ : LeAlong (fun d : Box n => (d, 0)) (y i) 0 :=
      LeAlong.zero.comap_left (AddMonoidHom.snd (Box n) (Box n')) isBalanced_snd rfl
    have h₂ := h₁.coneAdd (carry.leAlong_infoComp_of_factorsThrough (X := X) (π := id) fun _ _ => congrArg _)
    rw [zero_coneAdd] at h₂
    exact (h₂.map_left (AddMonoidHom.fst _ _) isBalanced_fst).mono (by linarith [Real.sqrt_nonneg (Fintype.card κ)])
  · obtain ⟨τ, hτ⟩ : ∃ τ : (κ → ℤ) → s → ℤ, ∀ u x, τ (u - b *ᵥ x) = τ u - x := by
      let R := LinearMap.range b.mulVecLin
      choose rep hrep using R.mkQ_surjective
      have ex (u) : ∃ x, b *ᵥ x = u - rep (R.mkQ u) := (Submodule.Quotient.eq R).1 (hrep (R.mkQ u)).symm
      choose τ hτ using ex
      refine ⟨τ, fun u x => inj ?_⟩
      rw [Matrix.mulVec_sub, hτ, hτ, map_sub, show R.mkQ (b *ᵥ x) = 0 from
        (Submodule.Quotient.mk_eq_zero R).2 ⟨x, rfl⟩, sub_zero, sub_right_comm]
    let π (q : Box n × Box n') : Box n' := fun k => τ (U q) k
    have hπ (q) : π q = (fun k => τ (Box.val q.1) k : Box n') - q.2 := by
      funext k; simp only [π, U, hτ, Pi.sub_apply, Int.cast_sub]; simp [Box.val]
    have both : Function.Bijective fun q : Box n × Box n' => (q.1, π q) :=
      Function.Involutive.bijective fun q => by simp [hπ]
    have bal : IsBalanced π := isBalanced_snd.comp (.of_bijective both)
    have hT := uniform_uniformVariable (Box n × Box n')
    have h₁ := inner_map_one_add_le both isBalanced_fst bal (y i ∔ infoComp X U)
    have h₂ := inner_add_inner_le (.comap 1 π bal) (y i) (infoComp X U)
    have h₃ := (inner_comap_one_mem_Icc bal (y i)).1
    have h₄ : (∑ k, (n' k : ℝ)) * Real.log 2 ≤ ⟪infoComp X U, .comap 1 π bal⟫ := by
      rw [one_comap, ← CenteredFamily.inner_apply _ _ (uniformVariable _), infoComp_apply _ hT, infoComp_apply _ hT]
      refine le_trans ?_ (norm_sq_le_inner_info (hT.isLocal.comp U) fun _ _ e =>
        congrArg (fun u => (fun k => τ u k : Box n')) e)
      rw [(hT.comp bal).norm_info_sq, Fintype.card_pi]
      simp [prod_pow_eq_pow_sum]
    have h₅ := entropy_le_sum_of_card_le hT U (fun k => Ico (-(2 ^ n k : ℕ)) (3 * (2 ^ n k : ℕ))) (n · + 2)
      (fun q k => by
        have h : |(b *ᵥ Box.val q.2) k| ≤ (2 ^ n k : ℕ) := (abs_mulVec_boxVal_le b q.2 k).trans (mod_cast short k)
        have lt := (q.1 k).val_lt
        rw [abs_le] at h
        rw [mem_Ico, show U q k = (q.1 k).val - (b *ᵥ Box.val q.2) k from rfl]
        omega) fun k => by rw [Int.card_Ico, pow_add]; omega
    have h₆ : ⟪y i, 1⟫ = #s * logMass (a i) := by
      rw [inner_comap_one, boxPoint, (full i).inner_one]; simp [profileMass]
    rw [inner_coneAdd_one, inner_infoComp_one _ hT, h₆] at h₁
    simp only [EuclideanCone.inner_comm (CenteredFamily.comap 1 π bal)] at h₂
    simp only [Nat.cast_add, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Nat.cast_ofNat] at h₅
    linarith
  · rw [← map_pi_eq_pi_map]
    refine (cost_penalisedHeight_map_le hΛ _).trans ((cost_penalisedHeight_pi_coneAdd_le_of_heightLE_zero hΛ y fun D hD => ?_).trans ?_)
    · rw [infoComp_apply _ hD]; exact heightLE_info_zero _
    · rw [cost_penalisedHeight_pi_comap hΛ]; exact cost_penalisedHeight_pi_box_le hΛ fits

end FontaineMazurTheory.Heights
