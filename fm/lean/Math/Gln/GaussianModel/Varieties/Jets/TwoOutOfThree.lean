import Gln.GaussianModel.Varieties.Jets.RelativeLength

noncomputable section
namespace GaussianVarieties.Jets
open Finset RamanujanBound Function
open Fintype (card)
open scoped ENNReal

variable {σ Λ : Type} [Ring Λ] [BigLength Λ] [Fintype σ] [LinearOrder σ]

def loss (σ : Type) [Fintype σ] (c : ℕ) : ℝ := (card σ + 1) ^ (card σ + 1) * (c + 1) ^ card σ

omit [LinearOrder σ] in
theorem loss_pos (c) : 0 < loss σ c := by unfold loss; positivity

namespace Axial
variable {M N : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N] {P : Axial σ Λ M} {Q : Axial σ Λ N} {f : M →ₗ[Λ] N} {g : ℤ} {ε : ℝ} {c : ℕ}

omit [BigLength Λ] [Fintype σ] [LinearOrder σ] in
theorem Hom.pow {e} (h : P.Hom Q e f) (j) (c : ℕ) (m) : f ((P.axis j ^ c) m) = (Q.axis j ^ c) (f m) := by
  induction c with
  | zero => rfl
  | succ c k => simp [pow_succ', h.comm, k]

theorem mlen_pi_ne_top_of_forall {ι : Type} [Fintype ι] {A : ι → Submodule Λ M} (h : ∀ i, moduleLength Λ (A i) ≠ ⊤) : moduleLength Λ (Submodule.pi .univ A) ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp [h]) <| (moduleLength_mono (B := (LinearMap.piMap fun i => (A i).subtype).range)
    (by exact fun v m => ⟨fun i => ⟨v i, m i trivial⟩, rfl⟩)).trans <| (moduleLength_range_le _).trans (moduleLength_pi_le _)

omit [Fintype σ] in
theorem homOf_one : P.homOf 1 g = hom (kos P.axis) (P.chains g) := by simp [homOf, chainsOf, kosOf, chains]

theorem defect_eq (h : P.Finite) : P.homOf 1 g ≠ ⊤ ∧ (P.homOf 1 g).toReal = P.defect g := by
  rw [homOf_one, defect, two_mul, ← sub_sub]
  refine gap_eq _ (mlen_pi_ne_top_of_forall fun _ => h _) (Submodule.map_le_iff_le_comap.2 fun c m => ⟨?_, kos_kos P.comm c⟩)
  simpa [chainsOf, kosOf, chains] using P.kosOf_mem (e := 1) (g := g) (c := c) (by simpa [chainsOf, chains] using m)

theorem defect_nonneg (h : P.Finite) : 0 ≤ P.defect g := (defect_eq h).2 ▸ ENNReal.toReal_nonneg

theorem ofReal_defect (h : P.Finite) : .ofReal (P.defect g) = P.homOf 1 g := by rw [← (defect_eq h).2, ENNReal.ofReal_toReal (defect_eq h).1]

theorem homOf_le {ε : ℝ≥0∞} (e : σ → ℕ) (h : ∀ q ≤ ∑ j, e j, P.homOf 1 (g + q) ≤ ε) : P.homOf (e + 1) g ≤ (∏ j, (e j + 1) : ℕ) * ε := by
  induction e using WellFoundedLT.induction generalizing g with | _ e ih
  obtain rfl | n := eq_or_ne e 0
  · simpa using h 0 (by simp)
  obtain ⟨j, n⟩ := Function.ne_iff.1 n
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero n
  have u (b) : update e j b + 1 = update (e + 1) j (b + 1) := by ext i; by_cases h : i = j <;> simp [h]
  have s (b) : ∑ i, update e j b i + e j = ∑ i, e i + b := by
    rw [sum_update_of_mem (mem_univ j), ← add_sum_erase _ _ (mem_univ j), sdiff_singleton_eq_erase]; omega
  have p (b) : ∏ i, (update e j b i + 1) = (b + 1) * ∏ i ∈ univ \ {j}, (e i + 1) :=
    (prod_congr rfl fun i _ => congrFun (u b) i).trans (prod_update_of_mem (mem_univ j) ..)
  have := P.homOf_add (e + 1) j 1 (a + 1) g
  rw [← u, add_comm 1, ← u, ← u 0, ← Nat.succ_eq_add_one, ← ha, update_eq_self] at this
  refine this.trans ((add_le_add (ih _ (update_lt_self_iff.2 (by omega)) fun q l => ?_)
    (ih _ (update_lt_self_iff.2 (by omega)) fun q l => h q (by have := s 0; omega))).trans_eq ?_)
  · simpa [add_assoc] using h (1 + q) (by have := s a; omega)
  · have := p (e j)
    rw [update_eq_self] at this
    rw [this, p, p, ha]; push_cast; ring

theorem homOf_const (fin : P.Finite) (h : ∀ q ≤ card σ * c, P.defect (g + q) ≤ ε) :
    P.homOf (fun _ => c + 1) g ≤ .ofReal ((c + 1) ^ card σ * ε) := by
  refine (homOf_le (ε := .ofReal ε) (fun _ => c) fun q l => ofReal_defect fin ▸ ENNReal.ofReal_le_ofReal (h q (by simpa using l))).trans_eq ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]; simp

theorem stairs {M : ℕ → Type} [∀ p, AddCommGroup (M p)] [∀ p, Module Λ (M p)] (P : ∀ p, Axial σ Λ (M p))
    (d : ∀ p, M (p + 1) →ₗ[Λ] M p) (hd : ∀ p, (P (p + 1)).Hom (P p) 0 (d p)) (dd : ∀ p m, d p (d (p + 1) m) = 0)
    (h : σ → ∀ p, M p →ₗ[Λ] M (p + 1)) (hh : ∀ j p, (P p).Hom (P (p + 1)) c (h j p))
    (split : ∀ j, ∀ p ≤ card σ, ∀ m, h j p (d p m) + d (p + 1) (h j (p + 1) m) = ((P (p + 1)).axis j ^ c) m) :
    gap ((P 1).deg g ⊓ (d 0).ker) (((P 2).deg g).map (d 1)) ≤ ∑ p ∈ range (card σ + 1), (P (p + 1)).homOf (fun _ => c) g := by
  let C p := (P p).chainsOf (fun _ => c) g
  let κ p := (P p).kosOf fun _ => c
  let D p := (d p).compLeft (Finset σ)
  have Dκ (p z) : D p (κ _ z) = κ _ (D p z) := kos_comp (fun j => (hd p).pow j c) z
  obtain ⟨Z, Z₀, Z₁, Z₂⟩ : ∃ Z : ∀ p, M 1 →ₗ[Λ] Finset σ → M (p + 1), (∀ z, Z 0 z = Pi.single ∅ z) ∧ (∀ p z, Z (p + 1) z ∅ = 0) ∧
      ∀ p z j T, (∀ i ∈ T, j < i) → Z (p + 1) z (insert j T) = h j (p + 1) (Z p z T) := by
    refine ⟨fun p => p.rec (LinearMap.single Λ (fun _ : Finset σ => M 1) ∅) fun p Z =>
      .pi fun T => if n : T.Nonempty then h (T.min' n) (p + 1) ∘ₗ .proj (T.erase (T.min' n)) ∘ₗ Z else 0, fun _ => rfl, by simp, fun p z j T l => ?_⟩
    have : (insert j T).min' (by simp) = j := le_antisymm (min'_le _ _ (by simp)) (le_min' _ _ _ (by grind))
    simp [this, erase_eq_of_notMem fun m => (l j m).false]
  let Y := (P 1).deg g ⊓ (d 0).ker
  have mem (z) (m : z ∈ Y) (p T) : Z p z T ∈ (P (p + 1)).deg (g + ∑ _ ∈ T, (c : ℤ)) ∧ (#T < p → Z p z T = 0) := by
    induction p generalizing T with
    | zero => have := m.1; by_cases e : T = ∅ <;> simp_all
    | succ p ih =>
      induction T using induction_on_min with
      | empty => simp [Z₁]
      | insert j T l _ =>
        have n : j ∉ T := fun m => (l j m).false
        rw [Z₂ _ _ _ _ l, sum_insert n, card_insert_of_notMem n, add_comm (c : ℤ), ← add_assoc]
        exact ⟨(hh j _).mem (ih T).1, fun l => by rw [(ih T).2 (by omega), map_zero]⟩
  have step (z) (m : z ∈ Y) (p) (l : p ≤ card σ) : D (p + 1) (Z (p + 1) z) = κ _ (Z p z) := by
    induction p using Nat.strong_induction_on with | _ p ih
    ext T
    induction T using induction_on_min with
    | empty => simp [D, κ, Z₁, kos_apply]
    | insert j T o _ =>
      change d _ (Z _ z _) = kos _ _ _
      rw [Z₂ _ _ _ _ o, kos_insert o, eq_sub_of_add_eq' (split j p l _)]
      congr 1
      obtain _ | p := p
      · have : d 0 z = 0 := m.2
        by_cases e : T = ∅ <;> simp [Z₀, kos_apply, e, this]
      · refine (congrArg (h j _) (congrFun (ih p (by omega) (by omega)) T)).trans ?_
        simp only [κ, kos_apply, map_sum, map_zsmul, (hh j _).pow]
        exact sum_congr rfl fun i _ => by rw [Z₂ _ _ _ _ fun i m => o i (mem_of_mem_erase m)]
  let B p := (C (p + 1)).map (κ _) ⊔ (C (p + 1 + 1)).map (D _)
  have down (p) (l : p ≤ card σ) : gap (Y ⊓ (B (p + 1)).comap (Z _)) ((B p).comap (Z p)) ≤ (P (p + 1)).homOf (fun _ => c) g := by
    rw [gap_comap]
    refine gap_mono ?_ le_sup_left
    rintro _ ⟨z, ⟨m, b⟩, rfl⟩
    obtain ⟨_, ⟨b, hb, rfl⟩, _, ⟨b', -, rfl⟩, e⟩ := Submodule.mem_sup.1 b
    refine Submodule.mem_sup.2 ⟨Z p z - D _ b, ⟨fun T t => sub_mem (mem z m p T).1 (by simpa using! (hd _).mem (hb T t)), ?_⟩, _,
      Submodule.mem_sup_right ⟨b, hb, rfl⟩, by simp⟩
    change κ _ _ = 0
    rw [map_sub, ← step z m p l, ← e, map_add, Dκ, add_sub_cancel_left]
    exact funext fun _ => dd ..
  have sum (n) (l : n ≤ card σ + 1) : gap Y ((B 0).comap (Z 0)) ≤ gap Y ((B n).comap (Z n)) + ∑ p ∈ range n, (P (p + 1)).homOf (fun _ => c) g := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ_comm, ← add_assoc]
      exact (ih (by omega)).trans (add_le_add ((gap_trans _).trans (add_le_add le_rfl (down n (by omega)))) le_rfl)
  refine (gap_le le_rfl fun z m => ?_).trans ((sum _ le_rfl).trans_eq ?_)
  · obtain ⟨_, ⟨b, -, rfl⟩, _, ⟨b', hb, rfl⟩, e⟩ := Submodule.mem_sup.1 m
    exact ⟨b' ∅, by simpa using hb ∅ trivial, by simpa [Z₀, κ, D, kos_apply] using congrFun e ∅⟩
  · rw [gap_eq_zero, zero_add]
    intro z m
    rw [Submodule.mem_comap, show Z _ z = 0 from funext fun T => (mem z m _ T).2 (Nat.lt_succ_of_le (card_le_univ T))]
    exact zero_mem _

theorem homology_le' {M : ℕ → Type} [∀ p, AddCommGroup (M p)] [∀ p, Module Λ (M p)] (P : ∀ p, Axial σ Λ (M p)) (fin : ∀ p, (P p).Finite)
    (d : ∀ p, M (p + 1) →ₗ[Λ] M p) (hd : ∀ p, (P (p + 1)).Hom (P p) 0 (d p)) (dd : ∀ p m, d p (d (p + 1) m) = 0)
    (split : ∀ j, ∃ h : ∀ p, M p →ₗ[Λ] M (p + 1), (∀ p, (P p).Hom (P (p + 1)) c (h p)) ∧
      ∀ p ≤ card σ, ∀ m, h p (d p m) + d (p + 1) (h (p + 1) m) = ((P (p + 1)).axis j ^ c) m)
    (small : ∀ p ≤ card σ, ∀ q ≤ card σ * c, (P (p + 1)).defect (g + q) ≤ (card σ + 1) ^ card σ * ε) :
    rlen Λ ((P 1).deg g) ≤ rlen Λ (((P 1).deg g).map (d 0)) + rlen Λ (((P 2).deg g).map (d 1)) + loss σ c * ε := by
  choose h hh split using split
  have pos : 0 ≤ ε := nonneg_of_mul_nonneg_right ((defect_nonneg (fin 1)).trans (small 0 (by simp) 0 (by simp))) (by positivity)
  have := stairs (g := g) (c := c + 1) P d hd dd (fun j p => h j p ∘ₗ (P p).axis j)
    (fun j p => ⟨fun m => by simpa [add_assoc, add_comm (1 : ℤ)] using (hh j p).mem ((P p).axis_mem j m),
      fun i m => (congrArg (h j p) (LinearMap.congr_fun ((P p).comm j i) m)).trans ((hh j p).comm ..)⟩)
    fun j p l m => by simpa [pow_succ, (hd p).comm] using split j p l ((P _).axis j m)
  replace := this.trans (sum_le_sum fun p l => homOf_const (fin _) (small p (mem_range_succ_iff.1 l)))
  rw [sum_const, ← ENNReal.ofReal_nsmul] at this
  replace := ENNReal.toReal_le_of_le_ofReal (by positivity) this
  rw [(gap_eq _ (fin 1 g) (Submodule.map_le_iff_le_comap.2 fun m h => by exact ⟨by simpa using (hd 1).mem h, dd 0 m⟩)).2] at this
  simp only [card_range, nsmul_eq_mul, Nat.cast_succ] at this
  rw [loss]
  linear_combination this

theorem homology_le {M : ℕ → Type} [∀ p, AddCommGroup (M p)] [∀ p, Module Λ (M p)] (P : ∀ p, Axial σ Λ (M p)) (fin : ∀ p, (P p).Finite)
    (d : ∀ p, M (p + 1) →ₗ[Λ] M p) (hd : ∀ p, (P (p + 1)).Hom (P p) 0 (d p)) (dd : ∀ p m, d p (d (p + 1) m) = 0)
    (split : ∀ j, ∃ h : ∀ p, M p →ₗ[Λ] M (p + 1), (∀ p, (P p).Hom (P (p + 1)) c (h p)) ∧
      ∀ p ≤ card σ, ∀ m, h p (d p m) + d (p + 1) (h (p + 1) m) = ((P (p + 1)).axis j ^ c) m)
    (small : ∀ p ≤ card σ, ∀ q ≤ card σ * c, (P (p + 1)).defect (g + q) ≤ ε) :
    rlen Λ ((P 1).deg g) ≤ rlen Λ (((P 1).deg g).map (d 0)) + rlen Λ (((P 2).deg g).map (d 1)) + loss σ c * ε :=
  homology_le' P fin d hd dd split fun p l q m => (small p l q m).trans <|
    le_mul_of_one_le_left ((defect_nonneg (fin _)).trans (small p l q m)) (one_le_pow₀ (by simp))

theorem saturated' {Q : Axial σ Λ M} (fin : P.Finite) (axis : Q.axis = P.axis) (le : ∀ g, Q.deg g ≤ P.deg g) {A : Submodule Λ M} (hA : A ≤ P.deg g)
    (h : ∀ j, ∀ m ∈ A, (P.axis j ^ c) m ∈ Q.deg (g + c)) (small : ∀ q ≤ card σ * c, P.defect (g + q) ≤ ε ∧ Q.defect (g + q) ≤ ε) :
    rlen Λ A ≤ rlen Λ (Q.deg g) + 2 * loss σ c * ε := by
  have fin' : Q.Finite := fun g => ne_top_of_le_ne_top (fin g) (moduleLength_mono (le g))
  have pos : 0 ≤ ε := (defect_nonneg fin).trans (small 0 (by simp)).1
  let e (_ : σ) := c + 1
  have κ : Q.kosOf e = P.kosOf e := by rw [kosOf, axis]
  have : gap A (Q.deg g) ≤ Q.homOf e g + P.homOf e g := by
    refine (gap_trans (((Q.chainsOf e g).map (Q.kosOf e)).comap (Q.kosOf e ∘ₗ .single Λ (fun _ => M) ∅))).trans (add_le_add ?_ ?_)
    · rw [gap_comap]
      refine gap_le (Submodule.map_le_iff_le_comap.2 fun m hm => ⟨fun T _ => ?_, Q.kosOf_kosOf e _⟩) le_rfl
      rw [LinearMap.comp_apply, κ, kos_apply]
      refine Submodule.sum_mem _ fun j hj => zsmul_mem ?_ _
      by_cases z : T.erase j = ∅
      · obtain rfl : T = {j} := by rw [← insert_erase hj, z]; rfl
        simpa [e, pow_succ', add_assoc, axis] using Q.axis_mem j (h j m hm)
      · simp [z]
    · refine (gap_mono (A' := (P.chainsOf e g ⊓ (P.kosOf e).ker).map (.proj ∅)) ?_ le_rfl).trans ?_
      · rintro m ⟨hm, b, hb, z⟩
        refine Submodule.mem_sup.2 ⟨_, ⟨Pi.single ∅ m - b, ⟨fun T t => sub_mem ?_ (le _ (hb T t)), by simp [← κ, z]⟩, rfl⟩,
          b ∅, by simpa using hb ∅ trivial, by simp⟩
        by_cases z : T = ∅ <;> simp [z, hA hm]
      rw [← gap_comap]
      exact gap_le le_rfl (Submodule.map_le_iff_le_comap.2 fun _ _ => by simp [kos_apply])
  replace := this.trans (add_le_add (homOf_const fin' fun q l => (small q l).2) (homOf_const fin fun q l => (small q l).1))
  replace := gap_add.ge.trans (add_le_add this (moduleLength_mono inf_le_right))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at this
  replace := ENNReal.toReal_le_add this (by simp) (fin' g)
  rw [ENNReal.toReal_ofReal (by positivity)] at this
  have l : (c + 1) ^ card σ ≤ loss σ c := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by simp))
  unfold rlen
  nlinarith

theorem saturated {Q : Axial σ Λ M} (fin : P.Finite) (axis : Q.axis = P.axis) (le : ∀ g, Q.deg g ≤ P.deg g)
    (h : ∀ j, ∀ m ∈ P.deg g, (P.axis j ^ c) m ∈ Q.deg (g + c)) (small : ∀ q ≤ card σ * c, P.defect (g + q) ≤ ε ∧ Q.defect (g + q) ≤ ε) :
    rlen Λ (P.deg g) ≤ rlen Λ (Q.deg g) + 2 * loss σ c * ε := saturated' fin axis le le_rfl h small

@[simps] def Hom.ker {e} (h : P.Hom Q e f) : Axial σ Λ M :=
  ⟨fun g => P.deg g ⊓ f.ker, P.axis, fun j _ _ ⟨a, (b : _ = _)⟩ => ⟨P.axis_mem j a, by simp [h.comm, b]⟩, P.comm⟩

@[simps] def Hom.image {e} (h : P.Hom Q e f) : Axial σ Λ N :=
  ⟨fun g => (P.deg g).map f, Q.axis, fun j _ _ ⟨_, a, b⟩ => ⟨_, P.axis_mem j a, b ▸ h.comm ..⟩, Q.comm⟩

omit [Fintype σ] [LinearOrder σ] in
theorem Finite.ker {e} (fin : P.Finite) (h : P.Hom Q e f) : h.ker.Finite := fun g => ne_top_of_le_ne_top (fin g) (moduleLength_mono inf_le_left)

omit [Fintype σ] [LinearOrder σ] in
theorem Finite.image {e} (fin : P.Finite) (h : P.Hom Q e f) : h.image.Finite := fun g => ne_top_of_le_ne_top (fin g) (moduleLength_map_le ..)

theorem Hom.defect_le {e} (h : P.Hom Q e f) (fin : P.Finite) (g) : P.defect g ≤ h.image.defect g + h.ker.defect g ∧
    h.ker.defect g ≤ P.defect g + h.image.defect g ∧ h.image.defect g ≤ h.ker.defect g + P.defect g := by
  have := hom_le (A := P.chains g) (f := f.compLeft _) (kos_kos P.comm) (kos_comp h.comm) fun c m => by
    simpa [chainsOf, kosOf, chains] using P.kosOf_mem (e := 1) (g := g) (c := c) (by simpa [chainsOf, chains] using m)
  have a : (P.chains g).map (f.compLeft _) = h.image.chains g := SetLike.coe_injective (Set.piMap_image_univ_pi (fun _ => f) _)
  have b : P.chains g ⊓ (f.compLeft _).ker = h.ker.chains g := by ext; simp [chains, funext_iff, forall_and]
  have i : hom (kos Q.axis) _ = _ := (homOf_one (P := h.image) (g := g)).symm
  have k : hom (kos P.axis) _ = _ := (homOf_one (P := h.ker) (g := g)).symm
  rw [a, b, ← homOf_one, i, k, ← ofReal_defect fin, ← ofReal_defect (fin.ker h),
    ← ofReal_defect (fin.image h)] at this
  simpa only [← ENNReal.ofReal_add, ENNReal.ofReal_le_ofReal_iff, add_nonneg, defect_nonneg fin, defect_nonneg (fin.ker h), defect_nonneg (fin.image h)] using this

end Axial
end GaussianVarieties.Jets
