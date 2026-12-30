import Gln.GaussianModel.SteinbergForms.HodgeMetric.TateLimit.ZeroOneMultipliers

noncomputable section

namespace SteinbergForms.Cover

open GaussianFoundations GaussianFoundations.Laurent Finset

variable {R : Type} [MeanField R] {n : ℕ}

namespace Koszul

def sign (S : Finset (Fin n)) (i : Fin n) : ℤˣ := ∏ j ∈ S, if j < i then -1 else 1

def d (x : Fin n → R) : (Finset (Fin n) → R) →ₗ[R] Finset (Fin n) → R where
  toFun f S := ∑ i ∈ Sᶜ, sign S i • (f (insert i S) * x i)
  map_add' _ _ := by ext; simp [add_mul, sum_add_distrib]
  map_smul' _ _ := by ext; simp [mul_sum, mul_assoc, mul_smul_comm]

theorem d_apply (x : Fin n → R) (f S) : d x f S = ∑ i ∈ Sᶜ, sign S i • (f (insert i S) * x i) := rfl

theorem d_d {x : Fin n → R} (c : Pairwise fun i j => Commute (x i) (x j)) (f) : d x (d x f) = 0 := by
  ext S
  simp only [d_apply, sum_mul, smul_sum, sum_sigma']
  refine sum_involution (fun p _ => ⟨p.2, p.1⟩) (fun ⟨i, j⟩ m => ?_) (by simp +contextual [Sigma.forall]) (by simp; grind) fun _ _ => rfl
  simp only [mem_sigma, mem_compl, mem_insert, not_or] at m
  simp only [sign, prod_insert m.1, prod_insert m.2.2, insert_comm i j, smul_mul_assoc, mul_assoc, (c m.2.1).eq]
  rcases lt_or_gt_of_ne m.2.1 with h | h <;> simp [h, h.not_gt, smul_smul, mul_comm]

theorem d_single (x : Fin n → R) (T y) (c : ∀ i, Commute y (x i)) :
    d x (Pi.single T y) = ∑ i ∈ T, x i • Pi.single (T.erase i) (sign (T.erase i) i • y) := by
  ext S
  rw [d_apply, Finset.sum_apply, ← sum_ite_mem_eq, ← sum_ite_mem_eq T]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ T ∧ S = T.erase i
  · obtain ⟨m, rfl⟩ := h
    simp [m, (c i).eq, mul_smul_comm]
  · have : ¬ (i ∉ S ∧ insert i S = T) := by rintro ⟨m, rfl⟩; simp [m] at h
    simp only [Pi.smul_apply, Pi.single_apply]; split_ifs <;> simp_all

end Koszul

namespace Data

variable (H : Data R) (L : Fin n → H.Line) (x : Fin n → R)

def InIdeal (M E : H.Line) (T : Finset (Fin n)) (f : R) : Prop :=
  ∃ c : Fin n → R, (∀ i ∈ T, c i ∈ H.Hom M (E * ∏ j ∈ T.erase i, L j)) ∧ f = ∑ i ∈ T, x i * c i

structure Regular : Prop where
  line (i) : H.IsLine (L i)
  hom (i) : x i ∈ H.Hom 1 (L i)
  unit (i) : IsUnit (x i)
  disjoint : Pairwise fun i j => (L i, x i) ⫫ (L j, x j)
  cancel {M E T k f} : H.IsLine M → H.IsLine E → H.width M ≤ H.width E → (∀ i, (L i, x i) ⫫ E) → k ∉ T → f ∈ H.Hom M (E * ∏ j ∈ T, L j) →
    H.InIdeal L x M (E * L k) T (x k * f) → H.InIdeal L x M E T f
  onto {M E f} : H.IsLine M → H.IsLine E → H.width M ≤ H.width E → (∀ i, (L i, x i) ⫫ E) → f ∈ H.Hom M (E * ∏ j, L j) → H.InIdeal L x M E univ f

variable {H L x} {M E : H.Line}

theorem apart_prod' {α : Type*} [MulAction Laurent.Sym α] [Nominal α] {z : α} {S : Finset (Fin n)} (h : ∀ i ∈ S, L i ⫫ z) : ∏ i ∈ S, L i ⫫ z :=
  prod_induction _ (· ⫫ z) (fun _ _ => apart_mul) apart_one h

theorem width_prod (S : Finset (Fin n)) : H.width (∏ i ∈ S, L i) = ∑ i ∈ S, H.width (L i) := by
  induction S using Finset.induction <;> simp [*]

theorem Regular.apart_prod (r : H.Regular L x) {S : Finset (Fin n)} {i} (h : i ∉ S) : (L i, x i) ⫫ ∏ j ∈ S, L j :=
  (apart_prod' fun _ m => (prod_apart.1 (r.disjoint (ne_of_mem_of_not_mem m h))).1).symm

theorem Regular.isLine (r : H.Regular L x) (l : H.IsLine M) (a : ∀ i, (L i, x i) ⫫ M) (S) : H.IsLine (M * ∏ j ∈ S, L j) := by
  induction S using Finset.induction with
  | empty => simpa
  | insert i S h ih =>
    rw [prod_insert h, mul_left_comm]
    exact H.isLine_mul (r.line i) ih (apart_mul (prod_apart.1 (a i)).1.symm (prod_apart.1 (r.apart_prod h)).1.symm).symm

open Koszul in
theorem Regular.left (r : H.Regular L x) (l : H.IsLine M) (l' : H.IsLine E) (w : ∀ S, H.width M + ∑ i ∈ S, H.width (L i) ≤ H.width E) {y : R}
    (m : y ∈ H.Hom M E) (a : ∀ i, (L i, x i) ⫫ (y, M, E)) : ∃ c : Fin n → R, (∀ i, c i ∈ H.Hom (M * L i) E) ∧ y = ∑ i, c i * x i := by
  have aM (i) := (Laurent.apart_prod.1 (Laurent.apart_prod.1 (a i)).2).1
  have aE (i) := (Laurent.apart_prod.1 (Laurent.apart_prod.1 (a i)).2).2
  let B (T : Finset (Fin n)) (f : Finset (Fin n) → R) := ∀ S, f S ∈ H.Hom (M * ∏ j ∈ S, L j) (E * ∏ j ∈ T, L j)
  have Bd {T f} (b : B T f) : B T (d x f) := fun S => sum_mem fun i h => Submodule.smul_of_tower_mem _ _ <| H.comp (b _) <| by
    rw [mem_compl] at h
    obtain ⟨_, _⟩ := prod_apart.1 (aM i)
    obtain ⟨_, _⟩ := prod_apart.1 (r.apart_prod h)
    exact H.twist (r.hom i) (r.isLine l aM S) (by apart) (by simp) (by rw [prod_insert h, mul_left_comm])
  have Bs (T) (u : ℤˣ) : B T (Pi.single T (u • y)) := fun S => by
    obtain rfl | h := eq_or_ne S T
    · simpa using H.twist' m (by simpa using r.isLine H.isLine_one (fun _ => apart_one.symm) S) (apart_prod' fun i _ => (prod_apart.1 (a i)).1).symm
    · simp [h]
  replace w (S) : H.width (M * ∏ j ∈ S, L j) ≤ H.width E := by simpa [width_prod] using w S
  have key (T : Finset (Fin n)) : ∃ f, B Tᶜ f ∧ ∀ S, H.InIdeal L x (M * ∏ j ∈ S, L j) E Tᶜ ((Pi.single Tᶜ y - d x f : _ → R) S) := by
    induction T using Finset.induction with
    | empty => exact ⟨0, fun _ => zero_mem _, fun S => by simpa using r.onto (r.isLine l aM S) l' (w S) aE (Bs univ 1 S)⟩
    | insert k T h ih =>
      rw [← insert_compl_insert h] at ih
      replace h : k ∉ (insert k T)ᶜ := by simp
      generalize (insert k T)ᶜ = T at *
      obtain ⟨f, -, ih⟩ := ih
      choose c mc e using ih
      replace e : Pi.single (insert k T) y - d x f = ∑ i ∈ insert k T, x i • (c · i) := funext fun S => by simpa using e S
      apply congrArg (d x) at e
      simp only [map_sub, d_d fun i j h => MeanField.commute (Laurent.apart_prod.1 (prod_apart.1 (r.disjoint h)).2).2, sub_zero, map_sum, map_smul,
        d_single x _ y fun i => (MeanField.commute (Laurent.apart_prod.1 (prod_apart.1 (a i)).2).1).symm] at e
      simp only [sum_insert h, erase_insert h] at e
      have bk : B T (c · k) := fun S => by simpa only [erase_insert h] using mc S k (by simp)
      refine ⟨sign T k • (c · k), fun S => Submodule.smul_of_tower_mem _ (sign T k) (bk S), fun S => ?_⟩
      obtain ⟨b, mb, eq⟩ := r.cancel (r.isLine l aM S) l' (w S) aE h (sub_mem (Bs T (sign T k) S) (Bd bk S))
        ⟨fun i => d x (c · i) S - (Pi.single ((insert k T).erase i) (sign ((insert k T).erase i) i • y) : _ → R) S, fun i m => by
          have := sub_mem (Bd (fun S => mc S i (mem_insert_of_mem m)) S) (Bs ((insert k T).erase i) (sign ((insert k T).erase i) i) S)
          rwa [mul_assoc, ← prod_insert (by simp [h]), ← erase_insert_of_ne (ne_of_mem_of_not_mem m h).symm], by
          have := congrFun e S
          simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
          simp only [mul_sub, sum_sub_distrib]
          rw [sub_eq_sub_iff_add_eq_add, this, add_comm]⟩
      refine ⟨sign T k • b, fun i m => Submodule.smul_of_tower_mem _ (sign T k) (mb i m), ?_⟩
      simp only [Pi.smul_apply, mul_smul_comm, ← smul_sum, ← eq, LinearMap.map_smul_of_tower, Pi.single_smul, smul_sub, smul_smul, Int.units_mul_self,
        one_smul, Pi.sub_apply]
  obtain ⟨f, b, e⟩ := key univ
  obtain ⟨_, -, e⟩ := e ∅
  exact ⟨fun i => f {i}, fun i => by simpa using b {i}, by simpa [sub_eq_zero, d_apply, sign] using e⟩

theorem koszul_of (reg : ∀ w : Width, w.Pos → ∀ z : H.Line × Laurent.Frame, ∃ (L : Fin (n + 1) → H.Line) (x : Fin (n + 1) → R),
    H.Regular L x ∧ ∀ i, H.width (L i) = w ∧ (L i, x i) ⫫ z) (s Λ) (l : H.IsLine Λ) (pos : (-H.width Λ).Pos) (ws : both (-s) ≤ H.width Λ)
    (z : Laurent.Frame) (dz : Λ ⫫ z) :
    ∃ (e : Fin (n + 1) → R) (p : R) (y : Laurent.Frame), IsUnit p ∧ (Λ, z) ⫫ y ∧ (∀ i, e i ∈ H.Hom Λ 1 ∧ e i ⫫ z) ∧
      (∀ i, ∃ N, H.IsLine N ∧ H.width N ≤ both s ∧ ∃ t ∈ H.Hom 1 N, IsUnit t ∧ t * (e i * p) ∈ H.Hom 1 N) ∧
      ∀ E M, H.IsLine E → H.IsLine M → Lies (Set.range z) E → H.width E + both ((n + 1) * s) ≤ H.width M → ∀ h ∈ H.Hom (Λ * E) M, (h, M) ⫫ y →
        ∃ c : Fin (n + 1) → R, (∀ i, c i ∈ H.Hom E M) ∧ h = ∑ i, c i * e i := by
  obtain ⟨L, x, r, k⟩ := reg _ pos (Λ, z)
  choose w a using k
  obtain ⟨y, dy, on⟩ := (pi_apart.2 a).exists_frame
  simp only [prod_apart, apart_prod] at a
  choose τ mτ uτ dτ using fun i => H.exists_unit (H.isLine_mul (r.line i) l (a i).1.1) H.isLine_one (by simp [w]) z
    ((apart_mul (a i).2.1 dz).prod apart_one)
  have rel {i j} (h : i ≠ j) : x i * (τ j)⁻¹ ∈ H.Hom 1 (L i * (L j * Λ)) := by
    obtain ⟨⟨_, _⟩, -⟩ := a i
    obtain ⟨_, _⟩ := prod_apart.1 (apart_prod.1 (r.disjoint h)).1
    exact H.comp (H.twist (r.hom i) (H.isLine_mul (r.line j) l (a j).1.1) (by apart) (by simp) rfl) (H.inv_hom (mτ j) (uτ j) (by simp [w]))
  replace ws (i) : -H.width Λ i ≤ s := neg_le.1 (ws i)
  refine ⟨fun i => τ i * x i, (x 0)⁻¹ * (τ 0)⁻¹, y, (isUnit_inv (r.unit 0)).mul (isUnit_inv (uτ 0)), dy.symm, fun i => ?_, fun i => ?_,
    fun E M lE lM oE big h m d => ?_⟩
  · obtain ⟨⟨_, _⟩, -, k⟩ := a i
    exact ⟨H.comp (mτ i) (H.twist (r.hom i) l), apart_mul' (dτ i) k⟩
  · obtain rfl | h := eq_or_ne i 0
    · exact ⟨_, r.line 0, w 0 ▸ ws, _, r.hom 0, r.unit 0, by simpa [mul_assoc, mul_inv_left (r.unit 0), mul_inv (uτ 0)] using r.hom 0⟩
    have := r.disjoint h
    simp only [prod_apart, apart_prod] at this
    refine ⟨_, H.isLine_mul (r.line 0) (H.isLine_mul (r.line i) l (a i).1.1) (apart_mul this.1.1 (a 0).1.1.symm).symm, fun j => by simpa [w] using ws j,
      _, rel h.symm, (r.unit 0).mul (isUnit_inv (uτ i)), ?_⟩
    simpa only [mul_assoc, inv_mul_left (uτ i), left_comm _ _ this.2.2.symm, mul_inv_left (r.unit 0), mul_left_comm (L i)] using rel h
  obtain ⟨c, mc, e⟩ := r.left (H.isLine_mul l lE (apart_of_lies oE dz)) lM (fun S j => by
    have : (S.card : ℝ) ≤ n + 1 := by exact_mod_cast S.card_le_univ.trans (by simp)
    have b : H.width E j + (n + 1) * s ≤ H.width M j := big j
    have p : 0 < -H.width Λ j := pos j
    simp [w]; nlinarith [ws j]) m fun i => by
    obtain ⟨_, _⟩ := prod_apart.1 (apart_of_lies (on.apply i) d)
    have := prod_apart.2 (a i).1
    have := apart_of_lies oE (prod_apart.2 (a i).2)
    refine .symm ?_; apart
  refine ⟨fun i => c i * (τ i)⁻¹, fun i => H.comp (mc i) ?_, by simpa only [mul_assoc, inv_mul_left (uτ _)]⟩
  have := dτ i
  have := (a i).2.1
  exact H.twist (H.inv_hom (mτ i) (uτ i) (by simp [w])) lE (apart_of_lies oE (by apart))

end Data

end SteinbergForms.Cover
