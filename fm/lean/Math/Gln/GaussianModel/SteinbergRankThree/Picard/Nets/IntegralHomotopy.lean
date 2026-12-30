import Gln.GaussianModel.SteinbergRankThree.Picard.PresentedModules

namespace SteinbergRankThree.Picard

open GaussianFoundations RankTwoForms Finset

open Matrix in
theorem exists_homotopy {R α : Type} [Ring R] [Fintype α] (deg : α → ℕ) {d e : Matrix α α R} (dd : d * d = 0) (de : d * e = d) (ed : e * d = d) (ee : e * e = e)
    (up : ∀ I J, deg I ≤ deg J → d I J = 0) (ex : ∀ x, e *ᵥ x = x → d *ᵥ x = 0 → ∃ y, d *ᵥ y = x) : ∃ h, d * (e * h) + h * d = e := by
  simp only [← mul_assoc, de]
  suffices ∃ h, e * h = h ∧ ∀ I J, 0 ≤ deg J → (e - (d * h + h * d)) I J = 0 from
    this.imp fun _ h => (sub_eq_zero.1 (Matrix.ext fun I J => h.2 I J (Nat.zero_le _))).symm
  refine Nat.decreasingInduction (motive := fun k _ => ∃ h, e * h = h ∧ ∀ I J, k ≤ deg J → (e - (d * h + h * d)) I J = 0) ?_
    ⟨0, by simp, fun _ J l => (Nat.not_le.2 l (le_sup (mem_univ J))).elim⟩ (univ.sup deg + 1).zero_le
  rintro k - ⟨h, eh, z⟩
  set u := e - (d * h + h * d)
  have du : d * u = u * d := by simp [u, mul_sub, sub_mul, mul_add, add_mul, de, ed, mul_assoc h, ← mul_assoc d, dd]
  have eu : e * u = u := by simp [u, mul_sub, mul_add, ← mul_assoc, ee, ed, eh]
  have (J : α) : ∃ y, (k < deg J → y = 0) ∧ (k ≤ deg J → d *ᵥ y = (u · J)) := by
    obtain l | rfl | l := lt_trichotomy k (deg J)
    · exact ⟨0, fun _ => rfl, fun _ => by ext I; simp [z I J l]⟩
    · refine (ex (u · J) (funext fun I => congr($eu I J)) (funext fun I => congr($du I J).trans (sum_eq_zero fun M _ => ?_))).imp (by simp)
      obtain l | l := le_or_gt (deg M) (deg J); exacts [by simp [up M J l], by simp [z I M l]]
    · exact ⟨0, fun _ => rfl, by omega⟩
  choose y zero dy using this
  refine ⟨h + e * (of y)ᵀ, by rw [mul_add, eh, ← mul_assoc, ee], fun I J l => ?_⟩
  have a : (d * (of y)ᵀ) I J = u I J := congrFun (dy J l) I
  have b (I : α) : ((of y)ᵀ * d) I J = 0 := sum_eq_zero fun M _ => by
    obtain m | m := le_or_gt (deg M) (deg J); exacts [by simp [up M J m], by simp [zero M (l.trans_lt m)]]
  rw [mul_add, ← mul_assoc, de, add_mul, mul_assoc, add_add_add_comm, ← sub_sub, Matrix.sub_apply, Matrix.add_apply, a, Matrix.mul_apply]; simp [b, u]

variable [Datum] {K : Lin} [Tensor K] [ValuedField K] {κ B : Type} [Finite κ] [CommRing B] {sec : (κ → ℕ) → AddSubgroup B} {D d : κ → ℕ} {n : ℕ}

theorem Presented.Splits.exists_sites {Q : Presented (integers K .univ) sec D} {q : Fin n → B} (s : Q.Splits d q) (m : ∀ c, q c ∈ sec d) :
    ∃ S₀ : Set Site, S₀.Countable ∧ ∀ S, S₀ ⊆ S → ∀ P : Presented (integers K S) sec D,
      (∀ {a d c s}, a + d = c → c ≤ D → s ∈ sec d → (P.op a c s).1 = Q.op a c s) → P.Splits d q := by
  choose! h k eq using s
  obtain ⟨S₀, c₀, o⟩ := Bop.exists_on_family fun p : (κ → ℕ) × Finset (Fin n) × Finset (Fin n) × Bool => (cond p.2.2.2 h k p.1 p.2.1 p.2.2.1).1
  refine ⟨S₀, c₀, fun S s P p a le => ?_⟩
  have lt (I : Finset (Fin n)) : a + #I • d ≤ D := le_trans (by gcongr; simpa using card_le_univ I) le
  have ko (I J) : (P.koszul a d q I J).1 = Q.koszul a d q I J := by
    simp only [Presented.koszul, Matrix.of_apply, AddSubmonoidClass.coe_finsetSum]
    refine sum_congr rfl fun c k => ?_
    split_ifs with o; swap; rfl
    have e : a + #J • d + d = a + #I • d := by rw [← card_erase_add_one k, succ_nsmul, add_assoc, o]
    simp only [AddSubgroupClass.coe_zsmul, p e (lt I) (m c)]
  refine ⟨.of fun I J => ⟨_, (h a I J).2.1, (o (a, I, J, true)).mono s⟩, .of fun I J => ⟨_, (k a I J).2.1, (o (a, I, J, false)).mono s⟩,
    Matrix.ext fun I J => Subtype.ext ?_⟩
  simpa only [Matrix.add_apply, Matrix.mul_apply, Subring.coe_add, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, ko, Matrix.of_apply, Presented.terms,
    Matrix.diagonal_apply, apply_ite Subtype.val, ZeroMemClass.coe_zero, p (add_zero _) (lt _) P.one_mem] using congr(($(eq a le) I J).1)

end SteinbergRankThree.Picard
