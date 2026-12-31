import Gln.GaussianModel.Ramanujan.Lattice.WittDigits

noncomputable section

namespace RamanujanBound.Minors

open Matrix Submodule Function Module

variable {k S : Type} [Field k] {n d r t : ℕ} {v w : Fin d → Fin n → k} {x : Fin n → k}

variable (k n d) in
abbrev Alt : Type := (Fin n → k) [⋀^Fin d]→ₗ[k] k

def minor (I : Fin d → Fin n) : Alt k n d := detRowAlternating.compLinearMap (.funLeft k k I)

theorem minor_apply (I : Fin d → Fin n) : minor I v = (of fun i j => v i (I j)).det := rfl

theorem independent {ω : Alt k n d} (h : ω v ≠ 0) : LinearIndependent k v := not_not.1 (mt (ω.map_linearDependent v) h)

theorem exists_minor (h : LinearIndependent k v) : ∃ I, minor I v ≠ 0 := by
  obtain ⟨κ, a, -, s, i⟩ := exists_linearIndependent' k (flip v)
  rw [span_flip_eq_top_iff_linearIndependent.2 h] at s
  let e := (Pi.basisFun k (Fin d)).indexEquiv (.mk i s.ge)
  exact ⟨a ∘ e, ((isUnit_iff_isUnit_det (of fun i j => v i (a (e j)))).1 (linearIndependent_cols_iff_isUnit.1 (i.comp e e.injective))).ne_zero⟩

theorem alt_comb (ω : Alt k n d) (M : Matrix (Fin d) (Fin d) k) : (ω fun i => ∑ j, M i j • v j) = M.det * ω v := by
  have := congr($((ω.compLinearMap (Fintype.linearCombination k v)).eq_smul_basis_det (Pi.basisFun ..)) fun i j => M i j)
  simp only [AlternatingMap.smul_apply, AlternatingMap.compLinearMap_apply, Pi.basisFun_apply, Fintype.linearCombination_apply_single, one_smul,
    Pi.basisFun_det] at this
  exact this.trans (mul_comm ..)

theorem exists_factor (h : ∀ i, w i ∈ span k (.range v)) :
    ∃ c, (∀ ω : Alt k n d, ω w = c * ω v) ∧ ∀ (σ : k →+* k) (ω : Alt k n d), ω (σ ∘ w ·) = σ c * ω (σ ∘ v ·) := by
  choose M e using fun i => (mem_span_range_iff_exists_fun k).1 (h i)
  obtain rfl := funext e
  exact ⟨_, fun ω => alt_comb ω (of M), fun σ ω => by rw [σ.map_det, ← alt_comb]; congr 1; ext; simp⟩

theorem alt_eq_zero (ω : Alt k n (d + 1)) (m : x ∈ span k (.range v)) (h : ∀ i, w i ∈ span k (.range v)) : ω (vecCons x w) = 0 := by
  obtain ⟨c, e, -⟩ := exists_factor h
  exact (e (ω.curryLeft x)).trans (mul_eq_zero_of_right _ (ω.map_linearDependent _ fun i => (linearIndependent_finCons.1 i).2 m))

theorem span_eq_of_independent (i : LinearIndependent k w) (h : ∀ i, w i ∈ span k (.range v)) : span k (.range w) = span k (.range v) :=
  eq_of_le_of_finrank_le (span_le.2 (Set.range_subset_iff.2 h)) (finrank_span_eq_card i ▸ finrank_range_le_card v)

theorem comp_mem_span (σ : k →+* k) {U : Submodule k (Fin n → k)} (h : ∀ i, σ ∘ v i ∈ U) (m : x ∈ span k (.range v)) : σ ∘ x ∈ U := by
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun k).1 m
  convert U.sum_mem (t := .univ) fun i _ => U.smul_mem (σ (c i)) (h i)
  ext; simp

theorem alt_mem {C : Subalgebra k (S → k)} (ω : Alt k n d) {v : S → Fin d → Fin n → k} (h : ∀ i j, (v · i j) ∈ C) : (fun s => ω (v s)) ∈ C := by
  convert fun_sum_mem (I := .univ) fun I : Fin d → Fin n => mul_mem (fun_prod_mem (I := .univ) fun i => h i (I i))
    (C.algebraMap_mem (ω fun i => Pi.single (I i) 1)) with s
  conv_lhs => rw [show v s = fun i => ∑ j, v s i j • Pi.single j 1 by ext; simp [Pi.single_apply]]
  exact (ω.toMultilinearMap.map_sum _).trans (Finset.sum_congr rfl fun _ _ => ω.map_smul_univ ..)

theorem alt_cons_mem {C : Subalgebra k (S → k)} (ω : Alt k n (d + 1)) {x : S → Fin n → k} {v : S → Fin d → Fin n → k} (m : ∀ j, (x · j) ∈ C)
    (h : ∀ i j, (v · i j) ∈ C) : (fun s => ω (vecCons (x s) (v s))) ∈ C := alt_mem ω (Fin.cases m h)

variable (n d r) in
abbrev Index : Type := Fin (r + 1) → Fin d → Fin n

def rows (φ : Index n d r → k) (h : Index n d r) (j : Fin d) (c : Fin n) : k := φ (update h 0 (update (h 0) j c))

theorem rows_spec {φ : Index n d r → k} {κ : k} (e : ∀ I, φ I = κ * ∏ l, minor (I l) v) (h : Index n d r) :
    (∀ j, rows φ h j ∈ span k (.range v)) ∧ minor (h 0) (rows φ h) = φ h ^ d := by
  let N := of fun i j => v i (h 0 j)
  let c := κ * ∏ l : Fin r, minor (h l.succ) v
  have key (j) : rows φ h j = c • ∑ i, N.adjugate j i • v i := funext fun x => by
    have : minor (update (h 0) j x) v = N.cramer (v · x) j := by
      rw [cramer_apply, minor_apply]; congr 1; ext i l; by_cases e : l = j <;> simp [e, N]
    simp [rows, e, Fin.prod_univ_succ, this, cramer_eq_adjugate_mulVec, mulVec, dotProduct, c]; ring
  refine ⟨fun j => key j ▸ smul_mem _ _ ((mem_span_range_iff_exists_fun k).2 ⟨_, rfl⟩), ?_⟩
  rw [minor_apply, show (of fun i j => rows φ h i (h 0 j)) = c • (N.adjugate * N) by ext; simp [key, mul_apply, N], adjugate_mul, smul_smul,
    det_smul, e, Fin.prod_univ_succ, minor_apply]
  simp only [det_one, Fintype.card_fin, c, N]; ring

def mon (I : Index n d r × Index n (d + 1) t) (v : Fin d → Fin n → k) (w : Fin (d + 1) → Fin n → k) : k :=
  (∏ l, minor (I.1 l) v) * ∏ l, minor (I.2 l) w

variable {χ : Index n d r × Index n (d + 1) t → k} {w : Fin (d + 1) → Fin n → k} {κ : k}

theorem left_spec (e : ∀ I, χ I = κ * mon I v w) (h : Index n d r × Index n (d + 1) t) :
    (∀ j, rows (χ ⟨·, h.2⟩) h.1 j ∈ span k (.range v)) ∧ minor (h.1 0) (rows (χ ⟨·, h.2⟩) h.1) = χ h ^ d :=
  rows_spec (κ := κ * ∏ l, minor (h.2 l) w) (fun _ => by rw [e, mon]; ring) _

theorem right_spec (e : ∀ I, χ I = κ * mon I v w) (h : Index n d r × Index n (d + 1) t) :
    (∀ j, rows (χ ⟨h.1, ·⟩) h.2 j ∈ span k (.range w)) ∧ minor (h.2 0) (rows (χ ⟨h.1, ·⟩) h.2) = χ h ^ (d + 1) :=
  rows_spec (κ := κ * ∏ l, minor (h.1 l) v) (fun _ => by rw [e, mon]; ring) _

def InCone (σ : k →+* k) (χ : Index n d r × Index n (d + 1) t → k) : Prop :=
  ∃ κ v w, (∀ j, v j ∈ span k (.range w) ∧ σ ∘ v j ∈ span k (.range w)) ∧ ∀ I, χ I = κ * mon I v w

theorem inCone_iff (σ : k →+* k) : InCone σ χ ↔ ∀ h : Index n d r × Index n (d + 1) t,
    letI v := rows (χ ⟨·, h.2⟩) h.1; letI w := rows (χ ⟨h.1, ·⟩) h.2
    (∀ I J, χ I * mon J v w = χ J * mon I v w) ∧ minor (h.1 0) v = χ h ^ d ∧ minor (h.2 0) w = χ h ^ (d + 1) ∧
      ∀ j (ω : Alt k n (d + 2)), ω (vecCons (v j) w) = 0 ∧ ω (vecCons (σ ∘ v j) w) = 0 := by
  refine ⟨fun ⟨κ, v, w, m, e⟩ h => ?_, fun e => ?_⟩
  · obtain ⟨⟨a, a'⟩, b, b'⟩ := And.intro (left_spec e h) (right_spec e h)
    obtain ⟨⟨_, c, -⟩, _, c', -⟩ := And.intro (exists_factor a) (exists_factor b)
    refine ⟨fun I J => ?_, a', b', fun j ω =>
      ⟨alt_eq_zero ω (comp_mem_span (.id k) (m · |>.1) (a j)) b, alt_eq_zero ω (comp_mem_span σ (m · |>.2) (a j)) b⟩⟩
    rw [e I, e J]; simp only [mon, c, c', Finset.prod_mul_distrib]; ring
  by_cases! z : ∀ h, χ h = 0
  · exact ⟨0, 0, 0, by simp [funext_iff], by simpa only [zero_mul]⟩
  obtain ⟨h, z⟩ := z
  obtain ⟨e, a, b, m⟩ := e h
  generalize rows (χ ⟨·, h.2⟩) h.1 = v, rows (χ ⟨h.1, ·⟩) h.2 = w at e a b m
  have key {x} (e : ∀ ω : Alt k n (d + 2), ω (vecCons x w) = 0) : x ∈ span k (.range w) := by_contra fun l =>
    let ⟨_, i⟩ := exists_minor (linearIndependent_finCons.2 ⟨independent (b ▸ pow_ne_zero _ z), l⟩); i (e _)
  let J : Index n d r × Index n (d + 1) t := ⟨fun _ => h.1 0, fun _ => h.2 0⟩
  exact ⟨χ J / mon J v w, v, w, fun j => ⟨key (m j · |>.1), key (m j · |>.2)⟩, fun I => by
    rw [div_mul_eq_mul_div, ← e, mul_div_cancel_right₀ _ (by simp [mon, J, a, b, z])]⟩

theorem _root_.RamanujanBound.Affine.closed_eq {p : ℕ} {A : Affine k p S} {f g : S → k} (a : f ∈ A.ring) (b : g ∈ A.ring) : A.Closed {s | f s = g s} :=
  (Affine.closed_zeros (sub_mem a b)).congr fun _ _ => sub_eq_zero

open RamanujanBound.Affine in
theorem closed_inCone {p : ℕ} {A : Affine k p S} (σ : k →+* k) (s : ∀ f ∈ A.ring, σ ∘ f ∈ A.ring) {χ : Index n d r × Index n (d + 1) t → S → k}
    (m : ∀ I, χ I ∈ A.ring) : A.Closed {s | InCone σ (χ · s)} := by
  simp only [inCone_iff]
  refine closed_forall fun h => ?_
  have a (I : Index n d r × Index n (d + 1) t) : (fun s => mon I (rows (χ ⟨·, h.2⟩ s) h.1) (rows (χ ⟨h.1, ·⟩ s) h.2)) ∈ A.ring :=
    A.ring.mul_mem (fun_prod_mem fun _ => alt_mem _ fun _ _ => m _) (fun_prod_mem fun _ => alt_mem _ fun _ _ => m _)
  exact (closed_forall fun I => closed_forall fun J => closed_eq (mul_mem (m I) (a J)) (mul_mem (m J) (a I))).inter <|
    .inter (closed_eq (alt_mem _ fun _ _ => m _) (pow_mem (m h) _)) <| .inter (closed_eq (alt_mem _ fun _ _ => m _) (pow_mem (m h) _)) <|
      closed_forall fun j => closed_forall fun ω => .inter (closed_zeros (alt_cons_mem ω (fun _ => m _) fun _ _ => m _))
        (closed_zeros (alt_cons_mem ω (fun _ => s _ (m _)) fun _ _ => m _))

end RamanujanBound.Minors
