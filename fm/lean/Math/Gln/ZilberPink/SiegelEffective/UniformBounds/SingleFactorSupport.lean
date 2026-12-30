import Gln.ZilberPink.SiegelEffective.UniformBounds.BlockDiagonal
import Gln.ZilberPink.SiegelEffective.OptimalSubvarieties.SpecialDimensionCount

set_option autoImplicit false
noncomputable section
namespace SiegelEffective.U.SingleFactorSupport
open SiegelZilberPink Matrix SiegelEffective.U.FibrePowerBlockStatement SiegelEffective.SpecialDimensionCount Module Function
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g j : ℕ}

def slot (𝔥 : Lie (j * g)) (i : Fin j) : Lie g where
  carrier := {A | φ ℚ (Pi.single i A) ∈ 𝔥}
  add_mem' a b := by rw [Set.mem_setOf_eq, Pi.single_add, map_add]; exact add_mem a b
  zero_mem' := by rw [Set.mem_setOf_eq, Pi.single_zero, map_zero]; exact zero_mem _
  smul_mem' c A a := by rw [Set.mem_setOf_eq, Pi.single_smul, map_smul]; exact 𝔥.smul_mem c a
  lie_mem' {A B} a b := by
    show φ ℚ (Pi.single i (A * B - B * A)) ∈ 𝔥
    rw [Pi.single_sub, Pi.single_mul, Pi.single_mul, map_sub, map_mul, map_mul]
    exact 𝔥.lie_mem a b
variable {𝔥 : Lie (j * g)} {i : Fin j}
theorem φ_single {R R' : Type} [CommRing R] [CommRing R'] (f : R → R') (h : f 0 = 0) (A : Mat g R) :
    (φ R (Pi.single i A)).map f = φ R' (Pi.single i (A.map f)) := (bd_map _ _ h _).trans (congrArg _ (funext fun k =>
  Pi.apply_single (fun _ (A : Mat g R) => A.map f) (fun _ => Matrix.map_zero _ h) i A k))
theorem mem_rs_slot_iff_single (Y : Mat g ℝ) : Y ∈ rs (slot 𝔥 i) ↔ φ ℝ (Pi.single i Y) ∈ rs 𝔥 := by
  simp only [mem_realSpan_iff_map_mem]
  exact forall_congr' fun l => by rw [φ_single _ (map_zero l)]; rfl
theorem nor_slot_of_blockDiagonal {q : Fin j → Pt g} (hq : ∀ k, q k ∈ siegel g) (h : Nor 𝔥 (bl q)) : Nor (slot 𝔥 i) (q i) := by
  refine ⟨hq i, fun A hA => by simpa using (isSp_blockDiagonal_iff _).1 (h.2.1 _ hA) i, fun A hA => (mem_rs_slot_iff_single _).2 ?_⟩
  have := h.2.2 _ hA
  rw [cx_blockDiagonal hq, toR, φ_single _ Rat.cast_zero, ← map_mul, ← map_mul, ← map_sub, ← Pi.single_mul_right,
    ← Pi.single_mul_left, ← Pi.single_sub] at this
  exact this
theorem upd {p : Fin j → Pt g} (hp : ∀ k, p k ∈ siegel g) {τ : Pt g} (h : τ ∈ siegel g) (k) : update p i τ k ∈ siegel g := by
  rw [update_apply]; split_ifs; exacts [h, hp k]
theorem mem_ws_slot_iff_update {p : Fin j → Pt g} (hp : ∀ k, p k ∈ siegel g) {τ τ' : Pt g} (h : τ ∈ siegel g) (h' : τ' ∈ siegel g) :
    τ' ∈ ws (slot 𝔥 i) τ ↔ bl (update p i τ') ∈ ws 𝔥 (bl (update p i τ)) := by
  have e : cx (bl (update p i τ')) - cx (bl (update p i τ)) = φ ℝ (Pi.single i (cx τ' - cx τ)) := by
    rw [cx_blockDiagonal (upd hp h), cx_blockDiagonal (upd hp h'), ← map_sub]
    refine congrArg _ (funext fun k => ?_)
    by_cases hk : k = i
    · simp [hk]
    · simp [hk]
  exact ⟨fun a => ⟨blockDiagonal_mem_siegel (upd hp h'), e ▸ (mem_rs_slot_iff_single _).1 a.2⟩, fun a => ⟨h', (mem_rs_slot_iff_single _).2 (e ▸ a.2)⟩⟩
theorem conj_slot_of_blockDiagonal (l2 : L2) (δ : Fin j → Sp g) {𝔥' : Lie (j * g)} (h : IsConjugateLieAlgebra (toQ (φS δ).1) 𝔥 𝔥') :
    IsConjugateLieAlgebra (toQ (δ i).1) (slot 𝔥 i) (slot 𝔥' i) := fun A => (h _).trans (by
  rw [show toQ (φS δ).1 = φ ℚ fun k => toQ (δ k).1 from bd_map _ _ Int.cast_zero _,
    bd_inv _ fun k => SymplecticGroup.symplectic_det ((l2 g).2.1 (δ k)).1, ← map_mul, ← map_mul, ← Pi.single_mul_right,
    ← Pi.single_mul_left]
  rfl)
theorem cover (f : SiegelBackgroundResults) {M : ℕ} {𝒯} (hl : Lvl g M 𝒯) {V : Set (Pt g)} (hV : Sub M V) {ι : Type} [Countable ι]
    (Z : ι → Set (Pt g)) (hZ : ∀ a, Closed (thForms M) (Z a)) (h : ∀ τ ∈ V, ∃ a, τ ∈ Z a) : ∃ a, V ⊆ Z a := by
  by_contra! n
  have : ∀ a, ∃ (k : ℕ) (P : MvPolynomial (LevelCharacteristic g M) ℂ), P.IsHomogeneous k ∧ (∀ τ ∈ Z a, MvPolynomial.eval (thetaNull₂ M τ) P = 0) ∧
      ∃ τ ∈ V, MvPolynomial.eval (thetaNull₂ M τ) P ≠ 0 := fun a => by
    obtain ⟨T, t, e⟩ := hZ a
    obtain ⟨τ, a1, a2⟩ := Set.not_subset.1 (n a)
    obtain ⟨T', -, e'⟩ := hV.1
    by_contra! H
    refine a2 (e ▸ ⟨(e'.subset a1).1, fun F hF => ?_⟩)
    obtain ⟨k, P, p1, -, rfl⟩ := t hF
    exact H k P p1 (fun x hx => (e.subset hx).2 _ hF) τ a1
  choose k P p1 p2 p3 using this
  obtain ⟨q, q1, q2⟩ := (f.fP2 _ _ _ _ _ (f.firstAuxiliaryFact g M 𝒯 hl)).1 V _ hV
    (Set.countable_range fun x : ι × (LevelCharacteristic g M →₀ ℕ) => (P x.1).coeff x.2)
  obtain ⟨a, ha⟩ := h q q1
  obtain ⟨τ, t1, t2⟩ := p3 a
  exact t2 ((q2 t1).2 _ ⟨k a, P a, p1 a, fun m => ⟨(a, m), rfl⟩, rfl⟩ (p2 a q ha))

theorem low (f : SiegelBackgroundResults) (l4 : L4) (alg : WeaklySpecialAlgebraicity) : FibrePowerSliceStatement := by
  intro g j M V p k hl hV hp hk h
  have sv : V ⊆ siegel g := fun τ hτ => let ⟨_, _, e⟩ := hV.1; (e.subset hτ).1
  have hs : ∀ i, p i ∈ siegel g := fun i => sv (hp i)
  have l2 := f.fL2
  have ad : ∀ {G : ℕ} {x : Pt G}, x ∈ siegel G → Adm (mt x) x := fun hx => ((l4 _).2.2.2.2 _ hx).1
  have nor : ∀ {G : ℕ} {x : Pt G} {𝔪}, Adm 𝔪 x → Nor 𝔪 x := fun hx => ((f.specialDomainsAdmissible₂ _ _).2.1 _ hx).1
  have slotk : ∀ i, k ≤ md (slot (mt (bl p)) i) (p i) := fun i => by
    choose 𝔪 h𝔪 using fun γ : Sp (j * g) => (f.lieTransportOfStructure₂ _ _ ((l2 _).2.1 γ).1).1 (mt (bl p))
    let Y : Sp (j * g) → Pt g → Prop := fun γ τ => τ ∈ siegel g ∧ Adm (𝔪 γ) (bl (update p i τ)) ∧
      md (𝔪 γ) (bl (update p i τ)) = sd (bl p)
    have nY : ∀ γ τ, Y γ τ → Nor (slot (𝔪 γ) i) τ := fun γ τ y => by
      simpa using nor_slot_of_blockDiagonal (i := i) (upd hs y.1) (nor y.2.1)
    haveI : Countable (Mat (j * g) ℤ) := inferInstanceAs (Countable (SymplecticIndex (j * g) → SymplecticIndex (j * g) → ℤ))
    obtain ⟨⟨γ, hγ⟩, c⟩ := cover f hl.1 hV (fun a : {γ // ∃ τ, Y γ τ} => orb (stab g M) (ws (slot (𝔪 a.1) i) a.2.choose))
      (fun a => ((alg g M _ hl.1).1 _ _ (nY _ _ a.2.choose_spec)).1.1) fun τ hτ => by
        obtain ⟨γ, -, x, hx, e⟩ := h (update p i τ) fun l => by rw [update_apply]; split_ifs; exacts [hτ, hp l]
        obtain ⟨n0, d, -, a, -⟩ := (f.specialDomainsAdmissible₂ _ _).2.1 _ (ad (blockDiagonal_mem_siegel hs))
        obtain ⟨-, -, b1, -, b2⟩ := ((f.lieTransportOfStructure₂ _ _ ((l2 _).2.1 γ).1).2.2 _ _ (h𝔪 γ)).2.2 x hx.1
        rw [← (l2 _).1, ← e] at b1 b2
        have y : Y γ τ := ⟨sv hτ, b1 ((a x).1 hx), b2.trans ((f.fL9 _ _ _ n0).2.1 x (d ▸ hx)).2.2⟩
        have y' := (⟨τ, y⟩ : ∃ τ, Y γ τ).choose_spec
        exact ⟨⟨γ, τ, y⟩, 1, one_mem _, τ, (mem_ws_slot_iff_update hs y'.1 y.1).2 ⟨y.2.1.1, sub_mem y.2.1.2.2 y'.2.1.2.2⟩,
          (act_one_eq l2 τ).symm⟩
    have y := hγ.choose_spec
    dsimp only at c
    generalize hγ.choose = τ₁ at c y
    obtain ⟨δ, -, τ₂, t, e⟩ := c (hp i)
    have k₁ := (hk _ _ (nY γ τ₁ y) c).trans_eq ((f.fL9 _ _ _ (nY γ τ₁ y)).2.1 τ₂ t).2.2.symm
    have w := (mem_ws_slot_iff_update hs y.1 t.1).1 t
    obtain ⟨n₂, -, m₂⟩ := (f.fL9 _ _ _ (nor y.2.1)).2.1 _ w
    have eQ : rationalSiegelAction (toQ (φS (update 1 i δ)).1) (bl (update p i τ₂)) = bl p := by
      rw [← (l2 _).1, act_blockDiagonal₂ l2 _ (upd hs t.1)]
      refine congrArg _ (funext fun l => ?_)
      by_cases hl : l = i
      · rw [hl, update_self, update_self, e]
      · rw [update_of_ne hl, update_of_ne hl]; exact act_one_eq l2 _
    obtain ⟨c₁, c₂, -⟩ := (f.lieTransportOfStructure₂ _ _ ((l2 _).2.1 (φS (update 1 i δ))).1).2.1 _ w.1
    rw [eQ] at c₁ c₂
    have le : mt (bl (update p i τ₂)) ≤ 𝔪 γ := sInf_le (by simpa using add_mem w.2 y.2.1.2.2)
    have r := ((f.fL9 _ _ _ n₂).2.2.2.1 _ (nor (ad w.1))).1.1 ((((f.fL9 _ _ _ (nor (ad w.1))).2.2.2.1 _ n₂).2
      fun x hx => ⟨hx.1, lie_construction_mono le hx.2⟩).2 (m₂.trans (y.2.2.trans c₂)).le).ge
    have c₃ := conj_slot_of_blockDiagonal (i := i) l2 _ c₁
    rw [update_self] at c₃
    have m₃ := (((f.lieTransportOfStructure₂ _ _ ((l2 _).2.1 δ).1).2.2 _ _ c₃).2.2 τ₂ t.1).2.2.2.2
    rw [← (l2 _).1, ← e] at m₃
    rw [m₃]
    refine k₁.trans (Nat.div_le_div_right (Submodule.finrank_mono fun X hX => ⟨(mem_rs_slot_iff_single _).2 (r ⟨(mem_rs_slot_iff_single _).1 hX.1,
      (blockDiagonal_mem_anti_iff (upd hs t.1) _).2 fun l => ?_⟩), hX.2⟩))
    by_cases hl : l = i
    · rw [hl, update_self, Pi.single_eq_same]; exact hX.2
    · rw [Pi.single_eq_of_ne hl]; exact zero_mem _
  have h₁ : ∑ i, finrank ℝ ↥(rs (slot (mt (bl p)) i) ⊓ anti (p i)) ≤ finrank ℝ ↥(rs (mt (bl p)) ⊓ anti (bl p)) := by
    rw [← finrank_pi_fintype]
    refine LinearMap.finrank_le_finrank_of_injective (f := LinearMap.codRestrict _ ((φ ℝ).toLinearMap.comp
      (LinearMap.pi fun i => (Submodule.subtype _).comp (LinearMap.proj i))) fun X => ⟨?_, (blockDiagonal_mem_anti_iff hs _).2 fun i => (X i).2.2⟩)
      fun X Z e => funext fun i => Subtype.ext (congrFun (bd_inj _ (congrArg Subtype.val e)) i)
    show φ ℝ (fun i => (X i).1) ∈ rs (mt (bl p))
    rw [← Finset.univ_sum_single fun i => (X i).1, map_sum]
    exact sum_mem fun i _ => (mem_rs_slot_iff_single _).1 (X i).2.1
  have h₂ := Finset.card_nsmul_le_sum Finset.univ _ (k * 2) fun i _ => (Nat.le_div_iff_mul_le two_pos).1 (slotk i)
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc] at h₂
  exact (Nat.le_div_iff_mul_le two_pos).2 (h₂.trans h₁)
theorem low_of (f : SiegelBackgroundResults) (l4 : L4) (alg : WeaklySpecialAlgebraicity) : FibrePowerLowerOfParts := fun _ => low f l4 alg

end SiegelEffective.U.SingleFactorSupport
