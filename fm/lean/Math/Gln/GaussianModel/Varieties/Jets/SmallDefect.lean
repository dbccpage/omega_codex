import Gln.GaussianModel.Varieties.Jets.SplitComplex

noncomputable section
namespace GaussianVarieties.Jets.Axial
open Finset RamanujanBound Function
open Fintype (card)

variable {σ ι Λ M N : Type} [Ring Λ] [BigLength Λ] [Fintype σ] [LinearOrder σ] [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N]
  {P Q Z : Axial σ Λ M} {g : ℤ} {ε : ℝ} {c : ℕ}

@[simps] def family (P : Axial σ Λ M) (Q : ι → Axial σ Λ M) (h : ∀ i, (Q i).axis = P.axis) : Axial σ Λ (ι → M) :=
  ⟨fun g => .pi .univ fun i => (Q i).deg g, (P.pi ι 0).axis, fun j _ _ m i t => by simpa [h] using (Q i).axis_mem j (m i t), (P.pi ι 0).comm⟩

theorem defect_family [Fintype ι] {Q : ι → Axial σ Λ M} (h) (fin : ∀ i, (Q i).Finite) : (P.family Q h).defect g ≤ ∑ i, (Q i).defect g := by
  rw [← ENNReal.ofReal_le_ofReal_iff (sum_nonneg fun i _ => defect_nonneg (fin i)), ENNReal.ofReal_sum_of_nonneg fun i _ => defect_nonneg (fin i),
    ofReal_defect fun _ => mlen_pi_ne_top_of_forall fun i => fin i _]
  simp only [ofReal_defect (fin _), homOf_one, h]
  let t : (Finset σ → ι → M) →ₗ[Λ] ι → Finset σ → M := ⟨⟨swap, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have e (c T i) : kos (P.pi ι 0).axis c T i = kos P.axis (c · i) T := by simp [kos_apply]
  refine le_trans (le_trans (gap_le le_rfl ?_) ((gap_comap t _).trans_le (gap_le ?_ le_rfl))) gap_pi
  · intro c m
    choose b hb q using fun i => m i trivial
    exact ⟨swap b, fun T t i _ => hb i T t, funext₂ fun T i => (e ..).trans (congrFun (q i) T)⟩
  · rintro _ ⟨c, ⟨m, z⟩, rfl⟩ i t
    exact ⟨fun T u => m T u i t, funext fun T => (e ..).symm.trans (congrFun₂ z T i)⟩

@[simps] def shift (P : Axial σ Λ M) (a : ℤ) : Axial σ Λ M := ⟨fun g => P.deg (g + a), P.axis, fun j g _ h => add_right_comm g a 1 ▸ P.axis_mem j h, P.comm⟩

omit [Fintype σ] in
theorem defect_shift (a) : (P.shift a).defect g = P.defect (g + a) := by
  rw [defect, show (P.shift a).chains g = P.chains (g + a) by simp [chains, add_right_comm]]; rfl

theorem realLength_mono {A B : Submodule Λ M} (l : A ≤ B) (fin : moduleLength Λ B ≠ ⊤) : rlen Λ A ≤ rlen Λ B := ENNReal.toReal_mono fin (moduleLength_mono l)

omit [BigLength Λ] [Fintype σ] in
theorem kos_contract {x : σ → Module.End Λ M} {m} (z : kos x m = 0) (j T) : kos x (fun T => if j ∈ T then 0 else Koszul.sign j T • m (insert j T)) T = x j (m T) := by
  replace z := congrFun z (insert j T)
  simp only [kos_apply] at z ⊢
  by_cases b : j ∈ T
  · rw [sum_eq_single_of_mem j b fun i _ n => by simp [b, n.symm]]
    simp [b, smul_smul, Koszul.sign_erase _ b, Koszul.sign_mul_self]
  · rw [sum_insert b, erase_insert b, Pi.zero_apply, add_eq_zero_iff_eq_neg] at z
    refine .trans ?_ ((congrArg (Koszul.sign j T • ·) z).symm.trans (by simp [smul_smul, Koszul.sign_insert _ b, Koszul.sign_mul_self]))
    simp only [← sum_neg_distrib, smul_sum]
    refine sum_congr rfl fun i k => ?_
    have n := ne_of_mem_of_not_mem k b
    obtain l | l := n.lt_or_gt <;> simp [b, smul_smul, Koszul.sign_insert _ b, Koszul.sign_erase _ k, erase_insert_of_ne n.symm, l, l.not_gt, mul_comm]

theorem near_le {R : Axial σ Λ N} (fin : R.Finite) (fin' : P.Finite) {f} (hf : R.Hom P 0 f) (h : σ → M →ₗ[Λ] N) (hh : ∀ j, P.Hom R c (h j)) {A : Submodule Λ M}
    (le : A ≤ P.deg 0) (eq : ∀ j m, m ∈ A ∨ m ∈ f.range → f (h j m) = (P.axis j ^ c) m) (small : ∀ q : ℤ, |q| ≤ card σ * c → R.defect q ≤ ε ∧ P.defect q ≤ ε) :
    rlen Λ A ≤ rlen Λ ((R.deg 0).map f) + loss σ c * ε := by
  let G : M →ₗ[Λ] σ → M := .pi fun j => P.axis j ^ c - f ∘ₗ h j
  have hG : P.Hom (P.pi σ c) 0 G := ⟨fun m j _ => sub_mem (P.pow_mem j _ m (by simp)) (by simpa using hf.mem ((hh j).mem m)), fun j m => funext fun i => by
    simpa [G, (hh i).comm, hf.comm] using LinearMap.congr_fun ((P.comm i j).pow_left c) m⟩
  have zero (m k) : G m = 0 := funext fun j => sub_eq_zero.2 (eq j m k).symm
  have a := exact_le fin fin' fin'.pi hf hG (fun m => zero _ (.inr ⟨m, rfl⟩))
    (fun j => ⟨.proj j, h j, ⟨fun m => m j trivial, fun _ _ => rfl⟩, hh j, fun m => sub_add_cancel ..⟩) small
  have b := gap_eq (B := A) G (fin' 0) (le_inf le fun m k => zero m (.inl k))
  linarith [ENNReal.toReal_nonneg.trans_eq b.2]

set_option maxHeartbeats 600000 in
theorem defect_retract (fin : P.Finite) {K : Submodule Λ M} (axis : Q.axis = P.axis) (deg : ∀ g, Q.deg g = P.deg g ⊓ K) (stable : ∀ j, ∀ m ∈ K, P.axis j m ∈ K)
    (ρ : σ → Module.End Λ M) (hom : ∀ j, P.Hom P c (ρ j)) (mem : ∀ j m, ρ j m ∈ K) (eq : ∀ j, ∀ m ∈ K, ρ j m = (P.axis j ^ c) m)
    (small : ∀ q : ℤ, |q| ≤ (card σ + 1) * (c + 2) → P.defect (g + q) ≤ ε) : Q.defect g ≤ loss σ (c + 1) * (2 ^ card σ * ((card σ + 1) * ε)) := by
  have pos : 0 ≤ ε := (defect_nonneg fin).trans (small 0 (by simp; positivity))
  let C := P.family (fun T : Finset σ => P.shift (g + #T)) fun _ => rfl
  have finC : C.Finite := fun _ => mlen_pi_ne_top_of_forall fun _ => fin _
  have pow (j) (n : ℕ) (m T) : (C.axis j ^ n) m T = (P.axis j ^ n) (m T) := by induction n <;> simp [pow_succ']; exact congrArg (P.axis j) ‹_›
  have hC (j m T) : C.axis j m T = P.axis j (m T) := rfl
  let κ := kos P.axis
  have κx (j m) : κ (C.axis j m) = C.axis j (κ m) := (kos_comp (fun i => LinearMap.congr_fun (P.comm j i)) m).symm
  let r : (σ → Finset σ → M) →ₗ[Λ] Finset σ → M := ∑ j, (ρ j).compLeft _ ∘ₗ .proj j
  have hr (m T) : r m T = ∑ j, ρ j (m j T) := by simp [r]
  have rK (m T) : r m T ∈ K := hr m T ▸ sum_mem fun j _ => mem j _
  have rP {q m} (h : m ∈ (C.pi σ (-c)).deg q) (T) : r m T ∈ P.deg (q + (g + #T)) :=
    hr m T ▸ sum_mem fun j _ => (congrArg P.deg (by ring)).le ((hom j).mem (h j trivial T trivial))
  have κK {m : Finset σ → M} (h : ∀ T, m T ∈ K) (T) : κ m T ∈ K := by rw [kos_apply]; exact sum_mem fun j _ => zsmul_mem (stable j _ (h _)) _
  have hf : (C.pi σ (-c)).Hom C 0 (κ ∘ₗ r) := ⟨fun h T _ => by
    rw [LinearMap.comp_apply, kos_apply]
    exact Submodule.sum_mem _ fun j k => zsmul_mem ((congrArg P.deg (by have := card_erase_add_one k; omega)).le (P.axis_mem j (rP h (T.erase j)))) _,
    fun j m => (congrArg κ (funext fun T => by simp [hr, hC, (hom _).comm])).trans (κx j (r m))⟩
  let ι (j) : Module.End Λ (Finset σ → M) := .pi fun T => if j ∈ T then 0 else Koszul.sign j T • .proj (insert j T)
  have hι (j m T) : ι j m T = if j ∈ T then 0 else Koszul.sign j T • m (insert j T) := by simp [ι, DFunLike.ite_apply]
  let h (j) := LinearMap.single Λ (fun _ : σ => Finset σ → M) j ∘ₗ ι j
  have hh (j) : C.Hom (C.pi σ (-c)) (c + 1 : ℕ) (h j) := ⟨fun {q m} k i _ T _ => by
    by_cases a : i = j <;> by_cases b : j ∈ T <;> simp [h, hι, a, b]
    exact zsmul_mem ((congrArg P.deg (by simp [b]; ring)).le (k (insert j T) trivial)) _,
    fun l m => funext₂ fun i T => by by_cases a : i = j <;> by_cases b : j ∈ T <;> simp [h, hι, a, b, hC]⟩
  have zero (j m) (k : ∀ T, m T ∈ K) (z : κ m = 0) : (C.axis j ^ (c + 1)) m = κ (r (h j m)) := by
    have : r (h j m) = (P.axis j ^ c).compLeft _ (ι j m) := funext fun T => by
      rw [hr, Fintype.sum_eq_single j (by simp +contextual [h])]
      by_cases b : j ∈ T <;> simp [h, hι, b, eq j _ (k _)]
    refine funext fun T => (pow ..).trans (.symm ?_)
    rw [this, ← kos_comp (x := P.axis) fun i => LinearMap.congr_fun ((P.comm j i).pow_left c), pow_succ]
    refine congrArg (P.axis j ^ c) ?_
    exact funext (hι j m) ▸ kos_contract z j T
  have smallC (q : ℤ) (l : |q| ≤ card σ * (c + 1) + c) : C.defect q ≤ 2 ^ card σ * ε :=
    (defect_family (P := P) (Q := fun T : Finset σ => P.shift (g + #T)) (fun _ => rfl) fun _ _ => fin _).trans <| (sum_le_sum (g := fun _ => ε) fun T _ => by
      rw [defect_shift, add_left_comm]
      exact small _ (by grw [abs_add_le, l, Nat.abs_cast, card_le_univ T]; linarith)).trans (by simp)
  have le : Q.chains g ≤ C.deg 0 := fun m h T t => by simpa using ((deg _).le (h T t)).1
  have := near_le (A := Q.chains g ⊓ κ.ker) (ε := 2 ^ card σ * ((card σ + 1) * ε)) finC.pi finC hf h hh (inf_le_left.trans le)
    (by rintro j m (k | ⟨m, rfl⟩); exacts [(zero j m (fun T => ((deg _).le (k.1 T trivial)).2) k.2).symm, (zero j _ (κK (rK m)) (kos_kos P.comm (r m))).symm]) fun q l =>
      ⟨(defect_pi finC).trans (by grw [smallC _ (by grw [abs_add_le, l]; simp)]; nlinarith only [show 0 ≤ 2 ^ card σ * ε by positivity]),
        (smallC q (by grw [l]; simp)).trans (by gcongr; exact le_mul_of_one_le_left pos (by simp))⟩
  have finQ := ne_top_of_le_ne_top (finC 0) (moduleLength_mono le)
  have a := realLength_mono (A := ((C.pi σ (-c)).deg 0).map (κ ∘ₗ r)) (B := (Q.chains g).map κ)
    (Submodule.map_le_iff_le_comap.2 fun m h => ⟨r m, fun T _ => (deg _).ge ⟨by simpa using rP h T, rK m T⟩, rfl⟩) (ne_top_of_le_ne_top finQ (moduleLength_map_le ..))
  have b := (gap_eq κ finQ le_rfl).2
  rw [gap_eq_zero le_rfl, ENNReal.toReal_zero] at b
  rw [defect, axis]
  change _ - 2 * rlen Λ ((Q.chains g).map κ) ≤ _
  generalize rlen Λ (((C.pi σ (-c)).deg 0).map (κ ∘ₗ r)) = x at a this
  generalize rlen Λ ((Q.chains g).map κ) = y at a b ⊢
  generalize rlen Λ ↥(Q.chains g ⊓ κ.ker) = z at b this
  linear_combination this + a - b

def Small (P : Axial σ Λ M) (E : ℤ →o NNReal) (g : ℤ) (n : ℕ) : Prop := ∀ q ≥ g, P.defect q ≤ n * E (q + n)

variable {E : ℤ →o NNReal} {n n' : ℕ}

theorem error_le {q q' : ℤ} (l : n ≤ n') (k : q ≤ q') : (n * E q : ℝ) ≤ n' * E q' := by gcongr

omit [Fintype σ] in
theorem Small.mono (h : P.Small E g n) (l : n ≤ n') : P.Small E g n' := fun q k => (h q k).trans (error_le l (by omega))

omit [Fintype σ] in
theorem Small.add {R : Axial σ Λ N} (a : P.Small E g n) (b : Q.Small E g n') (h : ∀ q, R.defect q ≤ P.defect q + Q.defect q) : R.Small E g (n + n') := fun q l => by
  grw [h, a q l, b q l, Nat.cast_add (R := ℝ), add_mul]
  exact add_le_add (error_le le_rfl (by omega)) (error_le le_rfl (by omega))

theorem small_family [Fintype ι] {Q : ι → Axial σ Λ M} (h) (fin : ∀ i, (Q i).Finite) (s : ∀ i, (Q i).Small E g n) : (P.family Q h).Small E g (card ι * n + n) := fun q l =>
  (defect_family h fin).trans <| (sum_le_sum fun i _ => s i q l).trans <| le_of_eq_of_le (by simp [mul_assoc]) (error_le le_self_add (q := q + n) (by omega))

variable (σ) in
def grow (c n : ℕ) : ℕ := n + card σ * (c + 1) + 2 ^ card σ * (⌈2 * loss σ c⌉₊ * n)

theorem Small.sandwich (a : P.Small E g n) (b : Q.Small E g n) (fin : P.Finite) (x : Q.axis = P.axis) (y : Z.axis = P.axis) (low : ∀ q, Q.deg q ≤ Z.deg q)
    (high : ∀ q, Z.deg q ≤ P.deg q) (h : ∀ q j, ∀ m ∈ Z.deg q, (P.axis j ^ c) m ∈ Q.deg (q + c)) :
    Z.Small E g (grow σ c n) ∧ ∀ q ≥ g, rlen Λ (Z.deg q) - rlen Λ (Q.deg q) ≤ grow σ c n * E (q + grow σ c n) := by
  have near (q) (l : g ≤ q) (p : ℕ) (k : p ≤ card σ) : rlen Λ (Z.deg (q + p)) - rlen Λ (Q.deg (q + p)) ≤ (⌈2 * loss σ c⌉₊ * n : ℕ) * E (q + grow σ c n) := by
    have := saturated' (ε := n * E (q + grow σ c n)) fin x (fun q => (low q).trans (high q)) (high (q + p)) (h _) fun r o =>
      have := error_le (E := E) (le_refl n) (q := q + p + r + n) (q' := q + grow σ c n) (by rw [grow, mul_add_one]; omega)
      ⟨(a _ (by omega)).trans this, (b _ (by omega)).trans this⟩
    grw [Nat.le_ceil (2 * loss σ c)] at this
    push_cast; linarith
  refine ⟨fun q l => ?_, fun q l => ?_⟩
  swap
  · have := near q l 0 (by simp)
    rw [Nat.cast_zero, add_zero] at this
    exact this.trans (error_le (le_add_left (Nat.le_mul_of_pos_left _ (by positivity))) le_rfl)
  have finZ (q) := ne_top_of_le_ne_top (fin q) (moduleLength_mono (high q))
  have eq {M : Type} [AddCommGroup M] [Module Λ M] {A B : Submodule Λ M} (f : moduleLength Λ A ≠ ⊤) (l : B ≤ A) : gap A B = .ofReal (rlen Λ A - rlen Λ B) := by
    have := gap_eq (0 : M →ₗ[Λ] M) f (B := B) (by simpa)
    rw [Submodule.map_zero, LinearMap.ker_zero, inf_top_eq] at this
    rw [← ENNReal.ofReal_toReal this.1, this.2]; simp [rlen]
  have finC : moduleLength Λ (Z.chains q) ≠ ⊤ := mlen_pi_ne_top_of_forall fun _ => finZ _
  have le : Q.chains q ≤ Z.chains q := Submodule.pi_mono fun _ _ => low _
  have := (eq finC le).ge.trans (gap_pi.trans (sum_le_sum fun (T : Finset σ) _ => (eq (finZ _) (low _)).trans_le (ENNReal.ofReal_le_ofReal (near q l _ (card_le_univ T)))))
  rw [sum_const, ← ENNReal.ofReal_nsmul, ENNReal.ofReal_le_ofReal_iff (by positivity), card_univ, Fintype.card_finset, nsmul_eq_mul] at this
  have r := realLength_mono (Submodule.map_mono (f := kos P.axis) le) (ne_top_of_le_ne_top finC (moduleLength_map_le ..))
  have s := (b q l).trans (error_le le_rfl (q' := q + grow σ c n) (by rw [grow]; omega))
  refine le_trans ?_ (error_le (n := n + 2 ^ card σ * (⌈2 * loss σ c⌉₊ * n)) (by rw [grow]; omega) le_rfl)
  rw [defect, x] at s
  rw [defect, y]
  push_cast at this ⊢; linarith

theorem exists_small_top (c n : ℕ) : ∃ n', ∀ (Λ M : Type) [Ring Λ] [BigLength Λ] [AddCommGroup M] [Module Λ M] (E g) (P Q : ℕ → Axial σ Λ M) (y : σ → Module.End Λ M),
    (∀ p, (P p).Finite ∧ (P p).axis = (P 0).axis ∧ (Q p).axis = (P 0).axis ∧ ∀ q, (Q p).deg q ≤ (P p).deg q) → (∀ i j, Commute (y i) (y j)) →
    (∀ p j, (Q p).Hom (Q (p + 1)) 0 (y j)) → (∀ q j (m : Finset σ → M), (∀ T, m T ∈ (Q #T).deg q) → kos y m = 0 →
      ∃ b : Finset σ → M, (∀ T, b T ∈ (Q #T).deg (q + c)) ∧ ∀ T, kos y b T = ((P 0).axis j ^ c) (m T)) →
    (∀ p ≤ card σ, (P p).Small E g n) → (∀ p < card σ, (Q p).Small E g n) → (Q (card σ)).Small E g n' ∧ ∀ q ≥ g,
      letI C := Submodule.pi .univ fun T : Finset σ => (Q #T).deg q; rlen Λ C - 2 * rlen Λ (C.map (kos y)) ≤ n' * E (q + n') := by
  let a := card (Finset σ) * n + n
  let f (p : ℕ) : ℕ := p.rec a fun _ m => grow σ c m + a
  have fa (p) : a ≤ f p := by cases p; exacts [le_rfl, le_add_self]
  refine ⟨grow σ c (f (card σ - 1)) + grow σ c (f (card σ)), fun Λ M _ _ _ _ E g P Q y h comm hom exact sP sQ => ?_⟩
  choose fin xP xQ le using h
  have null {M : Type} [AddCommGroup M] [Module Λ M] {P : Axial σ Λ M} (z : ∀ q, P.deg q = ⊥) (n) : P.Small E g n := fun q _ => by
    rw [defect, show P.chains q = ⊥ by simp [chains, z], Submodule.map_bot]; simp [rlen]; positivity
  let A := (P 0).family (fun T : Finset σ => P #T) fun _ => xP _
  let O : Axial σ Λ M := ⟨⊥, (P 0).axis, by simp +contextual, (P 0).comm⟩
  let C (p) := (P 0).family (fun T : Finset σ => if #T < p then Q #T else O) fun _ => by split; exacts [xQ _, rfl]
  have mem {p q m} : m ∈ (C p).deg q ↔ ∀ T, m T ∈ (Q #T).deg q ∧ (p ≤ #T → m T = 0) := forall_congr' fun T => by
    obtain l | l := lt_or_ge #T p; exacts [by simp [l, l.not_ge], by simp +contextual [l, l.not_gt, O]]
  have finA : A.Finite := fun _ => mlen_pi_ne_top_of_forall fun _ => fin _ _
  have sub (p q) : (C p).deg q ≤ A.deg q := fun m h T _ => le _ _ (mem.1 h T).1
  have finC (p) : (C p).Finite := fun q => ne_top_of_le_ne_top (finA q) (moduleLength_mono (sub p q))
  have κ (p) : (C p).Hom (C (p + 1)) 0 (kos y) := ⟨fun h => mem.2 fun T => by
    rw [kos_apply]
    exact ⟨sum_mem fun j k => zsmul_mem (card_erase_add_one k ▸ (hom _ j).mem (mem.1 h _).1) _,
      fun l => sum_eq_zero fun j k => by rw [(mem.1 h _).2 (by have := card_erase_add_one k; omega), map_zero, smul_zero]⟩,
    fun j m => (kos_comp (fun i m => by simpa [xQ] using ((hom 0 i).comm j m).symm) m).symm⟩
  have step (p) (s : (κ p).image.Small E g (f p)) := Small.sandwich (Z := (κ (p + 1)).ker) (c := c)
    ((small_family (P := P 0) (fun _ => xP _) (fun _ => fin _) fun T : Finset σ => sP _ (card_le_univ T)).mono (fa p)) s finA rfl rfl
    (fun q => Submodule.map_le_iff_le_comap.2 fun m h => ⟨add_zero q ▸ (κ p).mem h, kos_kos comm m⟩) (fun q => inf_le_left.trans (sub _ q)) fun q j m h => by
      obtain ⟨b, k, eq⟩ := exact q j m (fun T => (mem.1 h.1 T).1) h.2
      have pow (T) (n : ℕ) : (A.axis j ^ n) m T = ((P 0).axis j ^ n) (m T) := by induction n <;> simp [pow_succ']; exact congrArg ((P 0).axis j) ‹_›
      refine ⟨fun T => if #T < p then b T else 0, mem.2 fun T => by split <;> simp [*], funext fun T => .trans ?_ (pow T c).symm⟩
      obtain l | l := le_or_gt #T p
      · rw [← eq, kos_apply, kos_apply]
        exact sum_congr rfl fun i k => by rw [ite_eq_left ((card_erase_lt_of_mem k).trans_le l)]
      · rw [(mem.1 h.1 T).2 l, map_zero, kos_apply]
        exact sum_eq_zero fun i k => by rw [ite_eq_right (by have := card_erase_add_one k; omega), map_zero, smul_zero]
  have all (p) (l : p ≤ card σ) : (κ p).image.Small E g (f p) := by
    induction p with
    | zero => exact null (fun q => by simp [C, O]) _
    | succ p ih =>
      refine (step p (ih (by omega))).1.add (Q := C (p + 1)) (small_family _ (fun T q => ?_) fun T => ?_) fun q => ((κ _).defect_le (finC _) q).2.2
      · exact ne_top_of_le_ne_top (fin #T q) (moduleLength_mono (by split; exacts [le .., bot_le]))
      · split; exacts [sQ _ (by omega), null (fun _ => rfl) _]
  have ⟨top, near⟩ := step _ (all _ le_rfl)
  have full {q m} : m ∈ (C (card σ + 1)).deg q ↔ ∀ T, m T ∈ (Q #T).deg q := mem.trans (forall_congr' fun T => by simp [(card_le_univ T).not_gt])
  constructor
  · have π : (κ (card σ + 1)).ker.Hom (Q (card σ)) 0 (.proj univ) := ⟨fun h => by simpa using full.1 h.1 univ, fun j m => by rw [xQ]; rfl⟩
    have congr {M : Type} [AddCommGroup M] [Module Λ M] {P Q : Axial σ Λ M} (a : P.axis = Q.axis) (b : ∀ q m, m ∈ P.deg q ↔ m ∈ Q.deg q) : P = Q := by
      cases P; cases Q; congr; exact funext fun q => SetLike.ext (b q)
    refine Small.add (P := (κ (card σ)).ker) ?_ top fun q => ?_
    · obtain z | ⟨r, z⟩ := (card σ).eq_zero_or_pos.imp_right Nat.exists_eq_add_one.2 <;> rw [z]
      exacts [null (fun q => by simp [C, O]) _, (step r (all r (by omega))).1]
    convert (π.defect_le ((finC _).ker _) q).2.2 using 2
    · refine congr rfl fun q m => ⟨fun h => ⟨Pi.single univ m, ⟨full.2 fun T => ?_, funext fun T => ?_⟩, by simp⟩, fun ⟨_, h, k⟩ => k ▸ full.1 h.1 univ⟩
      · by_cases k : T = univ <;> simp [k, h]
      · simp [kos_apply, show ∀ j, T.erase j ≠ univ from fun j h => notMem_erase j T (h ▸ mem_univ j)]
    · refine congrArg (defect · q) (congr rfl fun q m => ⟨fun h => ⟨⟨full.2 fun T => (mem.1 h.1 T).1, h.2⟩, (mem.1 h.1 univ).2 le_rfl⟩,
        fun h => ⟨mem.2 fun T => ⟨full.1 h.1.1 T, fun l => T.eq_univ_of_card (l.antisymm' (card_le_univ T)) ▸ h.2⟩, h.1.2⟩⟩)
  intro q l
  rw [show (Submodule.pi .univ fun T : Finset σ => (Q #T).deg q) = (C (card σ + 1)).deg q from SetLike.ext fun _ => .trans (by simp) full.symm]
  have x := realLength_mono (Submodule.map_mono (f := kos y) (p := (C (card σ)).deg q) fun m h => full.2 fun T => (mem.1 h T).1) ((finC _).image (κ _) q)
  have z := congrArg ENNReal.toReal (moduleLength_map_add (A := (C (card σ + 1)).deg q) (kos y))
  rw [ENNReal.toReal_add (by exact (finC _).image (κ _) q) (by exact (finC _).ker (κ _) q)] at z
  refine le_trans ?_ ((near q l).trans (error_le le_add_self (by omega)))
  change _ ≤ rlen Λ ↥((C (card σ + 1)).deg q ⊓ (kos y).ker) - rlen Λ (((C (card σ)).deg q).map (kos y))
  unfold rlen at x ⊢; linarith

end GaussianVarieties.Jets.Axial
