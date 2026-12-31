import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.OddTheta
noncomputable section
namespace SteinbergRankThree.Isogeny
open Module
open scoped UpperHalfPlane
variable {τ : ℍ} {d d' e : ℤ} {c c' b : ℂ} {f g : ℂ → ℂ} {α : Type*} [Fintype α] {y : α → ℂ}

theorem Sec.eq_zero_of_lt_card (h : f ∈ Sec τ d c) (ap : Apart τ y) (hd : d < Fintype.card α) (z : ∀ i, f (y i) = 0) : f = 0 := by
  obtain ⟨g, m, e⟩ := Sec.exists_factors h ap z
  ext; simp [e, Sec.eq_zero_of_neg m (by omega)]

theorem Sec.eq_zero_of_le_card (h : f ∈ Sec τ d c) (ap : Apart τ y) (hd : d ≤ Fintype.card α) (hc : ∑ i, y i + c ∉ periods τ)
    (z : ∀ i, f (y i) = 0) : f = 0 := by
  rcases hd.lt_or_eq with l | rfl
  · exact Sec.eq_zero_of_lt_card h ap l z
  obtain ⟨g, m, e⟩ := Sec.exists_factors h ap z
  ext; simp [e, Sec.eq_zero_of_notMem (Sec.cast m (sub_self _) (add_comm ..)) hc]

open Classical in
def lagrange (τ : ℍ) (c : ℂ) (y : α → ℂ) (i : α) (z : ℂ) : ℂ :=
  sigma τ (z - y i + (∑ j, y j + c)) * (∏ j ∈ {i}ᶜ, sigma τ (z - y j)) / (sigma τ (∑ j, y j + c) * ∏ j ∈ {i}ᶜ, sigma τ (y i - y j))

theorem lagrange_mem (τ : ℍ) (c : ℂ) (y : α → ℂ) (i : α) : lagrange τ c y i ∈ Sec τ (Fintype.card α) c := by
  classical
  refine Sec.cast (Sec.mul (Sec.mul (Sec.shift (sigma_add_mem τ (∑ j, y j + c)) (-y i)) (prod_sigma_mem τ {i}ᶜ y)) (Sec.const _)) ?_ ?_
  · have := Fintype.card_pos_iff.2 ⟨i⟩
    simp [Finset.card_compl]; omega
  · rw [Fintype.sum_eq_add_sum_compl i]; push_cast; ring

theorem lagrange_self (ap : Apart τ y) (hc : ∑ i, y i + c ∉ periods τ) (i : α) : lagrange τ c y i (y i) = 1 := by
  rw [lagrange, sub_self, zero_add]
  exact div_self (mul_ne_zero (sigma_ne_zero hc) (Finset.prod_ne_zero_iff.2 fun j m => sigma_ne_zero (ap (Ne.symm (by simpa using m)))))

theorem lagrange_of_ne {i j : α} (h : i ≠ j) : lagrange τ c y i (y j) = 0 := by
  rw [lagrange, Finset.prod_eq_zero (i := j) (by simpa using h.symm) (by simp)]; simp

theorem Sec.eq_sum_lagrange (h : f ∈ Sec τ d c) (ap : Apart τ y) (hd : Fintype.card α = d) (hc : ∑ i, y i + c ∉ periods τ) (z : ℂ) :
    f z = ∑ i, lagrange τ c y i z * f (y i) := by
  subst hd
  have e := Sec.eq_zero_of_le_card (sub_mem h (Submodule.sum_smul_mem _ (t := .univ) (fun i => f (y i)) fun i _ => lagrange_mem τ c y i))
    ap le_rfl hc fun j => ?_
  · simpa [sub_eq_zero, mul_comm] using congrFun e z
  rw [Pi.sub_apply, Finset.sum_apply, Fintype.sum_eq_single j fun i n => by simp [lagrange_of_ne n]]
  simp [lagrange_self ap hc]

theorem Sec.existsUnique_eval (ap : Apart τ y) (hd : Fintype.card α = d) (hc : ∑ i, y i + c ∉ periods τ) (w : α → ℂ) :
    ∃! f, f ∈ Sec τ d c ∧ ∀ i, f (y i) = w i := by
  refine ⟨∑ i, w i • lagrange τ c y i, ⟨Submodule.sum_smul_mem _ _ fun i _ => hd ▸ lagrange_mem τ c y i, fun j => ?_⟩, fun f h => ?_⟩
  · rw [Finset.sum_apply, Fintype.sum_eq_single j fun i n => by simp [lagrange_of_ne n]]
    simp [lagrange_self ap hc]
  · ext z; simp [Sec.eq_sum_lagrange h.1 ap hd hc z, h.2, mul_comm]

theorem Sec.exists_avoid (τ : ℍ) (hd : 2 ≤ d) (c : ℂ) {s : Set ℂ} (h : s.Countable) : ∃ g ∈ Sec τ d c, ∀ y ∈ s, g y ≠ 0 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = n + 1 := ⟨(d - 1).toNat, by omega⟩
  obtain ⟨t, ht⟩ := exists_notMem_of_countable (h.biUnion fun y _ => (countable_affine (countable_periods τ) one_ne_zero y).union
    (countable_affine (countable_periods τ) (r := -n) (by simp; omega) (y + c)))
  refine ⟨_, Sec.cast (Sec.mul (Sec.pow (sigma_add_mem τ t) n) (sigma_add_mem τ (c - n * t))) (by ring) (by ring), fun y m => ?_⟩
  refine mul_ne_zero (pow_ne_zero _ (sigma_ne_zero fun k => ht (Set.mem_biUnion m (.inl ?_))))
    (sigma_ne_zero fun k => ht (Set.mem_biUnion m (.inr ?_))) <;> change _ ∈ periods τ <;> convert k using 1 <;> ring

theorem Sec.exists_eval (ap : Apart τ y) (hd : Fintype.card α < d) (c : ℂ) (w : α → ℂ) : ∃ f ∈ Sec τ d c, ∀ i, f (y i) = w i := by
  classical
  have k (i) : ∃ f ∈ Sec τ d c, f (y i) ≠ 0 ∧ ∀ j ≠ i, f (y j) = 0 := by
    have := Fintype.card_pos_iff.2 ⟨i⟩
    obtain ⟨g, m, n⟩ := Sec.exists_avoid τ (d := d - ({i}ᶜ : Finset α).card) (by simp [Finset.card_compl]; omega)
      (c + ∑ j ∈ {i}ᶜ, y j) (Set.countable_singleton (y i))
    exact ⟨_, Sec.cast (Sec.mul m (prod_sigma_mem τ {i}ᶜ y)) (by ring) (by ring),
      mul_ne_zero (n _ rfl) (Finset.prod_ne_zero_iff.2 fun j m => sigma_ne_zero (ap (Ne.symm (by simpa using m)))),
      fun j n => mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := j) (by simpa) (by simp))⟩
  choose f m n z using k
  refine ⟨∑ i, (w i / f i (y i)) • f i, Submodule.sum_smul_mem _ _ fun i _ => m i, fun j => ?_⟩
  rw [Finset.sum_apply, Fintype.sum_eq_single j fun i n => by simp [z i j n.symm]]
  simp [n]

def secEval (τ : ℍ) (d : ℤ) (c : ℂ) (y : α → ℂ) : Sec τ d c →ₗ[ℂ] α → ℂ := (LinearMap.funLeft ℂ ℂ y).domRestrict _

instance : FiniteDimensional ℂ (Sec τ d c) := by
  obtain ⟨y, ap, -⟩ := exists_apart τ (Fin (d.toNat + 1)) Set.countable_empty
  exact .of_injective (secEval τ d c y) ((injective_iff_map_eq_zero _).2 fun f z =>
    Subtype.ext (Sec.eq_zero_of_lt_card f.2 ap (by rw [Fintype.card_fin]; omega) (congrFun z)))

theorem sec_eq_bot (hd : d < 0) : Sec τ d c = ⊥ := (Submodule.eq_bot_iff _).2 fun _ h => Sec.eq_zero_of_neg h hd

theorem finrank_sec (hd : 0 < d) : (finrank ℂ (Sec τ d c) : ℤ) = d := by
  lift d to ℕ using hd.le
  have : NeZero d := ⟨by omega⟩
  obtain ⟨y, ap, n, -⟩ := exists_apart_sum τ (Fin d) c Set.countable_empty
  have e := LinearEquiv.ofBijective (secEval τ d c y) ⟨(injective_iff_map_eq_zero _).2 fun f z =>
    Subtype.ext (Sec.eq_zero_of_le_card f.2 ap (by simp) n (congrFun z)), fun w =>
    let ⟨f, h, _⟩ := Sec.existsUnique_eval (d := d) ap (by simp) n w; ⟨⟨f, h.1⟩, funext h.2⟩⟩
  simpa using e.finrank_eq

open Classical in
theorem finrank_sec_eq : finrank ℂ (Sec τ d c) = if d = 0 ∧ c ∈ periods τ then 1 else d.toNat := by
  rcases lt_trichotomy d 0 with l | rfl | l
  · rw [sec_eq_bot l]; simp [l.ne]; omega
  · by_cases m : c ∈ periods τ
    · rw [ite_eq_left ⟨rfl, m⟩]
      exact finrank_eq_one ⟨_, expUnit_mem m⟩ (fun z => expUnit_ne_zero c 0 (congrArg (·.1 0) z))
        fun f => ⟨f.1 0, Subtype.ext (funext fun y => (Sec.eq_expUnit f.2 y).symm)⟩
    · simpa [m, Submodule.eq_bot_iff] using fun f h => Sec.eq_zero_of_notMem h m
  · have := finrank_sec (τ := τ) (c := c) l
    simp [l.ne']; omega

theorem Sec.exists_eq_prod {n : ℕ} (h : f ∈ Sec τ n c) (hn : 0 < n) :
    ∃ (r : ℂ) (a : Fin n → ℂ), ∑ i, a i = -c ∧ ∀ y, f y = r * ∏ i, sigma τ (y - a i) := by
  induction n, hn using Nat.le_induction generalizing f c with
  | base =>
    obtain ⟨a, z⟩ := Sec.exists_zero h one_ne_zero
    have z : f (-c) = 0 := by
      by_cases k : c + a ∈ periods τ
      · exact h.2.eq_zero_of_sub_mem z (by convert neg_mem k using 1; ring)
      obtain ⟨g, m, e⟩ := Sec.exists_factor h z
      simp [e, Sec.eq_zero_of_notMem m k]
    obtain ⟨g, m, e⟩ := Sec.exists_factor h z
    exact ⟨g 0, fun _ => -c, by simp, fun y => by simp [e, Sec.eq_expUnit m y, mul_comm]⟩
  | succ n _ ih =>
    obtain ⟨a, z⟩ := Sec.exists_zero h (by omega)
    obtain ⟨g, m, e⟩ := Sec.exists_factor h z
    obtain ⟨r, b, s, k⟩ := ih (Sec.cast m (by simp) rfl)
    exact ⟨r, Fin.cons a b, by simp [s], fun y => by simp [e, k, Fin.prod_univ_succ, mul_left_comm]⟩

def secBasis₀ (τ : ℍ) (n : ℕ) : Fin n → ℂ → ℂ := fun i =>
  finBasisOfFinrankEq ℂ (Sec τ n 0) (Int.ofNat_inj.1 (finrank_sec (Int.natCast_pos.2 i.pos))) i

def secBasis (τ : ℍ) (n : ℕ) (c : ℂ) (i : Fin n) (y : ℂ) : ℂ := secBasis₀ τ n i (y + c / n)

@[fun_prop] theorem differentiable_secBasis₀ (τ : ℍ) (n : ℕ) (i : Fin n) : Differentiable ℂ (secBasis₀ τ n i) := (mem_sec.1 (Submodule.coe_mem _)).1

theorem secBasis_mem (τ : ℍ) (n : ℕ) (c : ℂ) (i : Fin n) : secBasis τ n c i ∈ Sec τ n c :=
  Sec.cast (Sec.shift (Submodule.coe_mem _) (c / n)) rfl (by simp [mul_div_cancel₀, i.pos.ne'])

theorem secBasis_independent (τ : ℍ) (n : ℕ) (c : ℂ) : LinearIndependent ℂ (secBasis τ n c) := by
  refine Fintype.linearIndependent_iff.2 fun w z i => Fintype.linearIndependent_iff.1
    (finBasisOfFinrankEq ℂ (Sec τ n 0) (Int.ofNat_inj.1 (finrank_sec (Int.natCast_pos.2 i.pos)))).linearIndependent w ?_ i
  ext y; simpa [secBasis, secBasis₀] using congrFun z (y - c / n)

theorem span_secBasis (τ : ℍ) {n : ℕ} (hn : 0 < n) (c : ℂ) : .span ℂ (.range (secBasis τ n c)) = Sec τ n c := by
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (Set.range_subset_iff.2 (secBasis_mem τ n c))) ?_
  simp [finrank_span_eq_card (secBasis_independent τ n c), finrank_sec_eq, hn.ne']

theorem Sec.exists_coprime (h : f ∈ Sec τ d c) (n : f ≠ 0) (hd : 2 ≤ d') (c' : ℂ) : ∃ g ∈ Sec τ d' c', ∀ y, f y ≠ 0 ∨ g y ≠ 0 :=
  (Sec.exists_avoid τ hd c' (countable_zeros h.1 n)).imp fun _ k => ⟨k.1, fun y => not_or_of_imp (k.2 y)⟩

theorem exists_pencil (τ : ℍ) (hd : 2 ≤ d) (c : ℂ) : ∃ f ∈ Sec τ d c, ∃ g ∈ Sec τ d c, ∀ y, f y ≠ 0 ∨ g y ≠ 0 :=
  (Sec.exists_avoid τ hd c (Set.countable_singleton 0)).imp fun _ k => ⟨k.1, Sec.exists_coprime k.1 (Function.ne_iff.2 ⟨0, k.2 0 rfl⟩) hd c⟩

theorem Sec.koszul_exact (hf : f ∈ Sec τ d c) (hg : g ∈ Sec τ d' c') (h : ∀ y, f y ≠ 0 ∨ g y ≠ 0) {u v : ℂ → ℂ}
    (hu : u ∈ Sec τ (e + d) (b + c)) (hv : v ∈ Sec τ (e + d') (b + c')) (k : ∀ y, u y * g y = v y * f y) :
    ∃ w ∈ Sec τ e b, ∀ y, u y = w y * f y ∧ v y = w y * g y := by
  let w y := if f y = 0 then v y / g y else u y / f y
  have l (y) : u y = w y * f y ∧ v y = w y * g y := by have := h y; have := k y; simp only [w]; grind
  have key {d c f u y} (hf : f ∈ Sec τ d c) (hu : u ∈ Sec τ (e + d) (b + c)) (l : ∀ y, u y = w y * f y) (n : f y ≠ 0) :
      DifferentiableAt ℂ w y ∧ ∀ p, w (y + period τ p) = multiplier τ e b p y • w y := by
    refine ⟨((hu.1 y).div (hf.1 y) n).congr_of_eventuallyEq (((hf.1 y).continuousAt.eventually_ne n).mono fun z m => by simp [l, m]), fun p => ?_⟩
    have m : f (y + period τ p) ≠ 0 := by simpa [hf.2 p y]
    simpa [l, m, n] using hu.2.div hf.2 p y
  have all y := (h y).elim (key hf hu (l · |>.1)) (key hg hv (l · |>.2))
  exact ⟨w, ⟨fun y => (all y).1, fun p y => (all y).2 p⟩, l⟩

theorem Sec.koszul_onto (hf : f ∈ Sec τ d c) (hg : g ∈ Sec τ d' c') (h : ∀ y, f y ≠ 0 ∨ g y ≠ 0) (he : 0 < e ∨ e = 0 ∧ b ∉ periods τ)
    {w : ℂ → ℂ} (hw : w ∈ Sec τ (e + d + d') (b + c + c')) :
    ∃ u ∈ Sec τ (e + d) (b + c), ∃ v ∈ Sec τ (e + d') (b + c'), ∀ y, w y = u y * g y + v y * f y := by
  by_cases! zf : ∀ y, f y ≠ 0
  · exact ⟨0, zero_mem _, w / f, Sec.cast ⟨hw.1.div hf.1 zf, hw.2.div hf.2⟩ (by ring) (by ring), by simp [zf]⟩
  by_cases! zg : ∀ y, g y ≠ 0
  · exact ⟨w / g, Sec.cast ⟨hw.1.div hg.1 zg, hw.2.div hg.2⟩ (by ring) (by ring), 0, zero_mem _, by simp [zg]⟩
  obtain ⟨x, zf⟩ := zf
  obtain ⟨y, zg⟩ := zg
  have pos {d c f x y} (hf : f ∈ Sec τ d c) (z : f x = 0) (n : f y ≠ 0) : 0 < d := not_le.1 fun l => by
    rw [Sec.eq_expUnit_of_nonpos hf l] at z n
    simp at z n; exact n z
  have p := pos hf zf ((h y).resolve_right (by simpa))
  have p' := pos hg zg ((h x).resolve_left (by simpa))
  let times {d c f} (hf : f ∈ Sec τ d c) {e b e' b'} (k : e + d = e') (l : b + c = b') : Sec τ e b →ₗ[ℂ] Sec τ e' b' :=
    (LinearMap.mulRight ℂ f).restrict fun u m => Sec.cast (Sec.mul m hf) k l
  let A : Sec τ e b →ₗ[ℂ] _ := (times hf rfl rfl).prod (-times hg rfl rfl)
  let B : Sec τ (e + d) (b + c) × Sec τ (e + d') (b + c') →ₗ[ℂ] Sec τ (e + d + d') (b + c + c') :=
    (times hg rfl rfl).coprod (times hf (by ring) (by ring))
  have le : LinearMap.ker B ≤ LinearMap.range A := fun u m => by
    obtain ⟨t, k, l⟩ := Sec.koszul_exact hf hg h u.1.2 (neg_mem u.2.2) fun y => by
      have : u.1.1 y * g y + u.2.1 y * f y = 0 := congrArg (·.1 y) m
      rw [Pi.neg_apply]; linear_combination this
    exact ⟨⟨t, k⟩, by ext y; exacts [(l y).1.symm, (neg_eq_iff_eq_neg.1 (l y).2).symm]⟩
  have top : LinearMap.range B = ⊤ := Submodule.eq_top_of_finrank_eq <| (Submodule.finrank_le _).antisymm <| by
    have a := (Submodule.finrank_mono le).trans A.finrank_range_le
    have k := B.finrank_range_add_finrank_ker
    rw [finrank_sec_eq, ite_eq_right (by grind)] at a
    rw [finrank_prod] at k
    have := finrank_sec (τ := τ) (d := e + d) (c := b + c) (by omega)
    have := finrank_sec (τ := τ) (d := e + d') (c := b + c') (by omega)
    have := finrank_sec (τ := τ) (d := e + d + d') (c := b + c + c') (by omega)
    omega
  obtain ⟨u, k⟩ := LinearMap.range_eq_top.1 top ⟨w, hw⟩
  exact ⟨_, u.1.2, _, u.2.2, fun y => congrArg (·.1 y) k.symm⟩
