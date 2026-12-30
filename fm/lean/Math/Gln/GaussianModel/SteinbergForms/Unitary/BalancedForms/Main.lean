import Gln.GaussianModel.SteinbergForms.Unitary.BalancedForms.StaircaseBits

namespace SteinbergForms.Unitary

variable {m q p : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] {e c d : Fin (m + 1) → Module.End ℝ E}

theorem Flow.eq_zero_of_smul (lt : 1 < q) {X : Fin (m + 1) → E} (h : ∀ k, (q : ℝ) • X k - X (k - 1) = 0) (k) : X k = 0 := by
  have this (j : ℕ) : X (k - j • 1) = (q : ℝ) ^ j • X k := by
    induction j with
    | zero => simp
    | succ j i => rw [succ_nsmul, ← sub_sub, ← sub_eq_zero.1 (h _), i, smul_smul, pow_succ']
  have := this (Fintype.card (Fin (m + 1)))
  rw [card_nsmul_eq_zero, sub_zero] at this
  by_contra ne
  exact (one_lt_pow₀ (Nat.one_lt_cast.2 lt) Fintype.card_ne_zero).ne (smul_left_injective ℝ ne ((one_smul ..).trans this))

theorem IsClifford.exists_edges [FiniteDimensional ℝ E] (h : IsClifford c d) (lt : 1 < q) :
    ∃ C, (∀ k, c k = (q : ℝ) • C k - C (k - 1)) ∧ IsClifford C fun k => (q : ℝ) • d k - d (k + 1) := by
  let L : Module.End ℝ (Fin (m + 1) → Module.End ℝ E) := (q : ℝ) • .id - .funLeft ℝ _ (· - 1)
  obtain ⟨C, e⟩ := (LinearMap.injective_iff_surjective (f := L)).1 ((injective_iff_map_eq_zero L).2 fun _ z => funext (Flow.eq_zero_of_smul lt (congrFun z))) c
  replace e (k) : c k = (q : ℝ) • C k - C (k - 1) := congrFun e.symm k
  have this (x) (y : Fin (m + 1) → Module.End ℝ E) (h : ∀ k, x * c k + c k * x = (q : ℝ) • y k - y (k - 1)) (k) : x * C k + C k * x = y k :=
    sub_eq_zero.1 <| Flow.eq_zero_of_smul (X := fun k => x * C k + C k * x - y k) lt (fun k => by
      have := h k; simp only [e, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc] at this; linear_combination (norm := module) this) k
  refine ⟨C, e, fun i => this _ (fun _ => 0) fun j => ?_, fun i j => ?_, fun i => this _ _ fun j => ?_⟩
  · simpa [add_comm] using this (c j) 0 (by simp [h.cc]) i
  · simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    linear_combination (norm := module) (q : ℝ) ^ 2 • h.dd i j - (q : ℝ) • h.dd (i + 1) j - (q : ℝ) • h.dd i (j + 1) + h.dd (i + 1) (j + 1)
  · simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, eq_sub_iff_add_eq (a := i), ← h.dc]; module

theorem IsHecke.acyclic (h : IsHecke q e) (cl : IsClifford c d) (ec : ∀ k l, Commute (e k) (c l)) (ed : ∀ k l, Commute (e k) (d l)) (pos : 0 < p) (le : p ≤ m) :
    Acyclic (walls q e c d · ⊓ ofDegree c d p) := by
  have := h.finite
  obtain ⟨C, hC, s⟩ := cl.exists_edges h.one_lt
  generalize hD : (fun k => (q : ℝ) • d k - d (k + 1)) = D at s
  have eC (k j x) : e k (C j x) = C j (e k x) := sub_eq_zero.1 <| LinearMap.congr_fun (Flow.eq_zero_of_smul (X := fun j => e k * C j - C j * e k) h.one_lt (fun j => by
    have := (ec k j).eq; simp only [hC, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc] at this; linear_combination (norm := module) this) j) x
  have eD (k j x) : e k (D j x) = D j (e k x) := hD ▸ LinearMap.congr_fun (((ed k j).smul_right (q : ℝ)).sub_right (ed k _)) x
  have CC (i j x) : C i (C j x) = -C j (C i x) := eq_neg_of_add_eq_zero_left congr($(s.cc i j) x)
  have DD (i j x) : D i (D j x) = -D j (D i x) := eq_neg_of_add_eq_zero_left congr($(s.dd i j) x)
  have DC (i j x) : D i (C j x) = (if i = j then x else 0) - C j (D i x) := eq_sub_of_add_eq (congr($(s.dc i j) x).trans (by split <;> rfl))
  have C2 (j x) : C j (C j x) = 0 := by linear_combination (norm := module) (2⁻¹ : ℝ) • CC j j x
  have D2 (j x) : D j (D j x) = 0 := by linear_combination (norm := module) (2⁻¹ : ℝ) • DD j j x
  let F : Flow.FockOperators (m + 1) E :=
    { q, e
      N := fun j : Fin _ => C j * D j
      M := fun j : Fin _ => C j + D j
      one_lt := Nat.one_lt_cast.2 h.one_lt
      idem k := LinearMap.congr_fun (h.idem k)
      comm a b := LinearMap.congr_fun (h.comm a b)
      braid k := LinearMap.congr_fun (h.braid k)
      inner := h.inner.imp fun _ => And.right
      free := h.free
      Ne := fun (j k : Fin _) x => by simp [eC, eD]
      eM := fun (k j : Fin _) x => by simp [eC, eD]
      NN := fun i j : Fin _ => by
        obtain rfl | ne := eq_or_ne i j
        · rfl
        ext; simp [DC, ne, ne.symm, CC i j, DD i j]
      N_sq := fun j : Fin _ => by ext; simp [DC, C2]
      NM := fun (i j : Fin _) x => show _ = (C j + D j) (if i = j then x - (C i * D i) x else (C i * D i) x) by
        obtain rfl | ne := eq_or_ne i j
        · simp [DC, C2, D2]
        · simp [DC, ne, ne.symm, CC i j, DD i j]
      MM := fun {i j : Fin _} (ne : i ≠ j) x => by simp [DC, ne, ne.symm, CC i j, DD i j]; abel
      M_sq := fun (j : Fin _) x => by simp [DC, C2, D2] }
  have wall (k : Fin (m + 1)) (x) : F.wall k x = (q + 1 : ℝ) • ((e k + normal q c d k) x - x) := by
    have ne : k - 1 ≠ k := by have := h.two_le; simp; omega
    have : (q + 1 : ℝ) • normal q c d k = c k * (D k - D (k - 1)) := by
      rw [normal, ← mul_smul_comm, smul_sub, smul_inv_smul₀ (by positivity), ← hD]; congr 1; simp only [sub_add_cancel]; module
    rw [smul_sub, LinearMap.add_apply, smul_add, ← LinearMap.smul_apply _ (normal ..), this]
    change ((q + 1 : ℝ) • (e k - 1) + (q : ℝ) • (C k * D k) + C (k - 1) * D (k - 1) + ((q : ℝ) • (C k * D k * (1 - C (k - 1) * D (k - 1))) -
      C (k - 1) * D (k - 1) * (1 - C k * D k)) * ((C (k - 1) + D (k - 1)) * (C k + D k)) : Module.End ℝ E) x = _
    simp [hC, DC, C2, D2, ne, ne.symm, CC k (k - 1), DD k (k - 1)]; module
  have degree : ∑ k, F.N k = ∑ k, c k * d k := by
    change ∑ k, C k * D k = _
    simp only [hC, ← hD, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, Finset.sum_sub_distrib, sub_right_inj]
    exact Fintype.sum_equiv (.addRight 1) _ _ (by simp)
  have a := F.acyclic ⟨fun b => if b then p else m + 1 - p, by simp; omega, by simp⟩
  refine (congrArg Acyclic (funext fun T : Set (Fin (m + 1)) => congrArg₂ _ (iInf_congr fun k : Fin _ => iInf_congr fun _ => ?_) (by rw [degree]; rfl))).mp a
  ext x; exact (congrArg (· = 0) (wall k x)).to_iff.trans ((smul_eq_zero_iff_right (by positivity)).trans sub_eq_zero)

end SteinbergForms.Unitary
