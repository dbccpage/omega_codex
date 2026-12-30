import Gln.GaussianModel.MaassForms.Classes.Invariance.VolumeInvariance

noncomputable section
namespace Maass.Invariance
open GaussianFoundations GaussianFoundations.Galois Filter Topology Varieties Products Finset
open scoped Nat

theorem polarise_nat {R : Type*} [CommRing R] [Algebra ℝ R] (D : AddSubmonoid R) {c : R} (mem : c ∈ Algebra.adjoin ℝ (D : Set R)) (L : R →ₗ[ℝ] ℝ)
    (h : ∀ x ∈ D, ∀ m : ℕ, L (x ^ m) = 0) : L c = 0 := by
  refine polarise (B := {x | ∀ z ∈ D, ∀ m : ℕ, L ((x + z) ^ m) = 0}) ⟨0, by simpa⟩ (fun x b y d t _ z d' m => ?_) mem L fun x b => by simpa using b 0 D.zero_mem
  obtain ⟨P, e⟩ : ∃ P : Polynomial ℝ, ∀ t, P.eval t = L ((x + t • y + z) ^ m) :=
    ⟨∑ j ∈ range (m + 1), .monomial j (L (y ^ j * (x + z) ^ (m - j) * m.choose j)), fun t => by
      rw [add_right_comm, add_comm (x + z), add_pow]; simp [Polynomial.eval_finsetSum, smul_pow, mul_comm (t ^ _)]⟩
  rw [← e, P.eq_zero_of_infinite_isRoot (Set.infinite_of_injective_forall_mem Nat.cast_injective fun n => ?_), Polynomial.eval_zero]
  exact (e n).trans (by rw [add_assoc, Nat.cast_smul_eq_nsmul]; exact b _ (add_mem (nsmul_mem d n) d') m)

variable {I : Type} {Ω Ω' : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] [∀ n, Tensor (Ω' n)] [∀ n, Complete (Ω' n)] {ι ι' κ : Type}
  [Fintype ι] [Fintype ι'] [Fintype κ] {𝓕 : Varieties Ω ι} {𝓖 : Varieties Ω' ι'} {𝓥 : Products Ω ι} {𝓦 : Products Ω' ι'} {t : κ ↪ ι} {e : κ ↪ ι'}
  {s : κ → ℝ} {X R : ∀ n, Sys (Ω n)} {S : Set ι}

theorem exists_isSub_of_incl (h : 𝓕.Incl X R) (x : 𝓕.Over X) (r : 𝓕.Over R) : ∃ K C : ∀ n, Sys (Ω n),
    (∀ᶠ n in 𝓕.𝒰, (K n).IsSub (𝓕.const n) (R n) ∧ (C n).Over (𝓕.const n) (𝓕.const n)) ∧ Tendsto (fun n => (K n).rank / (R n).rank) 𝓕.𝒰 (𝓝 1) ∧
      𝓕.Over K ∧ 𝓕.Incl X K ∧ 𝓕.Incl K (X * C) := by
  obtain ⟨δ, z, h⟩ : ∃ δ : I → ℝ, Tendsto δ 𝓕.𝒰 (𝓝 0) ∧ ∀ᶠ n in 𝓕.𝒰, Sys.Incl (𝓕.const n) (δ n) (X n) (R n) :=
    let ⟨k, z, h⟩ := (slow_tendsto.and (slow_of_eventually (.of_forall fun j : ℕ => h (1 / (j + 1)) (by positivity)))).exists
    ⟨_, tendsto_one_div_add_atTop_nhds_zero_nat.comp z, h⟩
  have : ∀ᶠ n in 𝓕.𝒰, ∃ K C : Sys (Ω n), (K.IsSub (𝓕.const n) (R n) ∧ C.Over (𝓕.const n) (𝓕.const n)) ∧ 1 - δ n ≤ K.rank / (R n).rank ∧
      K.Over (𝓕.const n) (𝓕.field n) ∧ Sys.Incl (𝓕.const n) (2 * δ n) (X n) K ∧ Sys.Incl (𝓕.const n) (2 * δ n) K (X n * C) := by
    filter_upwards [h, x, r, z.eventually_le_const (u := 4⁻¹) (by simp)] with n ⟨Q, N, A, M, B, q, z, e, e', l, d, s⟩ x o le
    have sub := e' ▸ Sys.isSub_sys (Sys.over_sys.1 (e ▸ x.mul (Sys.over_const q z))).1 l B
    have p := o.pos
    rw [sup_comm, Hulls.exc_sup_eq_sub_of_le l, ← Sys.rank_sys, e'] at s
    have d0 : 0 ≤ δ n := nonneg_of_mul_nonneg_left (dist_nonneg.trans d) p
    have b : 3 / 4 * (R n).rank ≤ exc N B := by nlinarith
    have a : (R n).rank / 2 ≤ exc N A := by nlinarith [Hulls.excess_le_add_inf₂ N B A, Hulls.dist_inf_eq N A B, exc_nonneg (N ⊓ B) A]
    refine ⟨_, _, ⟨sub, Sys.over_const q z⟩, (le_div_iff₀ p).2 (by simp; linarith), sub.over o (by simp; linarith),
      Sys.incl_sys_iff.2 ⟨Q, N, A, q, z, e, le_rfl, by nlinarith, by rw [excess_eq_zero₂.2 le_sup_left]; nlinarith⟩,
      e ▸ Sys.incl_sys le_rfl (by rw [dist_comm]; nlinarith) (by nlinarith)⟩
  obtain ⟨K, this⟩ := skolem.1 this; obtain ⟨C, h⟩ := skolem.1 this
  refine ⟨K, C, h.mono fun _ h => h.1, Tendsto.squeeze' (by simpa using z.const_sub 1) tendsto_const_nhds (h.mono fun _ h => h.2.1)
    (h.mono fun _ h => div_le_one_of_le₀ h.1.1.rank_le (Sys.rank_nonneg _)), h.mono fun _ h => h.2.2.1, fun ε p => ?_, fun ε p => ?_⟩ <;>
    filter_upwards [h, z.eventually_le_const (half_pos p)] with n h l
  exacts [h.2.2.2.1.mono (by linarith), h.2.2.2.2.mono (by linarith)]

variable (𝓕) in
theorem eventually_up_others (S) : ∀ᶠ k in 𝓕.slow, 𝓕.upChow k (𝓕.otherRulings S) = (𝓕.scale k).otherRulings S :=
  (eventually_all.2 𝓕.up_ruling).mono fun _ h => by simp [otherRulings, h]

theorem box_of_le {U : ∀ n, Product (Ω n) κ} {a} (h : ∀ n, (U n).IsSubproduct (𝓥.term n) t) (l : ∀ n, (U n).const ≤ (𝓥.term n).const) (v : (𝓥.on U).out.Box X a) :
    𝓥.out.Box X (Function.extend t a 0) := by simpa using (𝓥.inclusion h l).box v

variable [Nonempty κ] [Nonempty ι] [Nonempty ι']

theorem inter_others_rulings : 𝓕.inter (𝓕.otherRulings (.range t) * (𝓕.rulings : 𝓕.Chow) ^ Fintype.card κ) = (Fintype.card κ)! := by
  classical
  have := 𝓕.inter_sum_ruling_pow (univ.map t) 1 (𝓕.otherRulings (.range t))
  rw [𝓕.otherRulings_eq (univ.map t)ᶜ (by simp)] at this ⊢
  rw [prod_compl_mul_prod, inter_prod_ruling, card_map, card_univ] at this
  generalize univ.map t = F at *
  simp only [Pi.one_apply, one_smul, prod_const_one, mul_one] at this
  rw [← this, ← sub_eq_zero, ← map_sub, ← mul_sub]
  obtain ⟨c, h⟩ := sub_dvd_pow_sub_pow (𝓕.rulings : 𝓕.Chow) (∑ j ∈ F, (𝓕.ruling j : 𝓕.Chow)) (Fintype.card κ)
  rw [h, rulings, Cl.coe_sum, ← sum_compl_add_sum F, add_sub_cancel_right, sum_mul, mul_sum, map_sum]
  refine sum_eq_zero fun j m => ?_
  rw [← mul_prod_erase _ _ m, mul_mul_mul_comm, ← sq, inter_ruling_sq]

section
variable (f : (𝓥.overOthers t).Hom 𝓦 e s) (onto : Function.Surjective e)
include onto

theorem loss_mono (h : 𝓥.out.Incl X R) (x : 𝓥.out.Rational X) (r : 𝓥.out.Rational R) : loss f X ≤ loss f R := by
  classical
  obtain ⟨K, C, h, share, k, a, b⟩ := exists_isSub_of_incl h x.over r.over
  have c : 𝓥.From ∅ C := h.mono fun _ h => by simpa using! h.2
  have c' := f.from_sys (R := ∅) (h.mono fun _ h => h.2.mono (Product.const_le_fieldOn ..) (by simpa using! Product.const_le_fieldOn ..))
  obtain ⟨c, z⟩ := rational_of_const c
  have z' := cls_eq_zero (rational_of_const (Set.image_empty e ▸ c')).2
  have k := b.rational k (x.mul c)
  have up {X Y} (h : 𝓥.out.Incl X Y) (x : 𝓥.out.Rational X) (y : 𝓥.out.Rational Y) :=
    have x := rational_overOthers t x; have y := rational_overOthers t y
    (f.incl (incl_overOthers t h) x.over y.over).cls_le (f.over_sys x.over) (f.rational y)
  refine le_of_eq_of_le ?_ (loss_le_of_isSub f onto k r (h.mono fun _ h => h.1) share)
  rw [loss, loss, (a.cls_le x.over k).antisymm (by simpa [Varieties.cls_mul x c, cls_eq_zero z] using b.cls_le k.over (x.mul c)),
    (up a x k).antisymm (by simpa [f.cls_mul (rational_overOthers t x) (rational_overOthers t c), z'] using up b k (x.mul c))]

theorem loss_le_prod_mul_pow_sub_vol {ε C Y} (h : 𝓥.out.Roof ε X Y) (x : 𝓥.out.Rational X) (y : 𝓥.out.Over Y) (c : 𝓥.out.cls Y = C • 𝓥.out.rulings) (p : 0 ≤ C + ε) :
    loss f X ≤ (∏ b, s b) * (C + ε) ^ Fintype.card κ - 𝓦.out.vol (𝓦.out.cls (f.sys Y)) := by
  obtain ⟨R, r, a, b, l⟩ := h
  have y := over_overOthers t y; have r' := rational_overOthers t r
  refine (loss_mono f onto a x r).trans (sub_le_sub (mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).2 ?_) (prod_nonneg fun b _ => (f.pos b).le))
    (vol_le_of_num (.cls _) (.cls _) (num_mono ((f.incl (incl_overOthers t b) y r'.over).cls_le (f.over_sys y) (f.rational r')))))
  rw [c, ← add_smul] at l
  simpa [mul_comm _ (𝓥.out.otherRulings _), smul_pow, inter_others_rulings] using
    num_le_iff.1 (num_pow_le (.of (.cls R)) (.of ((nef_rulings _).smul p)) (num_mono l) (Fintype.card κ)) _ (moving_otherRulings _ (.range t))

theorem loss_eq_zero (x : 𝓥.out.Rational X) : loss f X = 0 := by
  classical
  refine le_antisymm ?_ (le_of_eq_of_le (by simp [loss, Varieties.vol]) (loss_mono f onto (one_mul X ▸ incl_mul .one x.over) .one x))
  obtain ⟨C, p, big⟩ := ((eventually_ge_atTop 0).and (eventually_effective (𝓥.out.cls X))).exists
  obtain ⟨Y, y, c, v⟩ : ∃ Y, 𝓥.out.Rational Y ∧ 𝓥.out.cls Y = C • 𝓥.out.rulings ∧ (∏ b, s b) * C ^ Fintype.card κ ≤ 𝓦.out.vol (𝓦.out.cls (f.sys Y)) := by
    obtain ⟨V, v⟩ := (𝓥.on fun n => (𝓥.term n).restrict t).out.exists_box (a := fun _ => C) fun _ => p
    have a := box_of_le (fun n => (𝓥.term n).restrict_le t) (fun _ => le_rfl) v
    have b := box_of_le (𝓥 := 𝓥.overOthers t) (U := fun n => (𝓥.term n).restrict t) (t := .refl _)
      (fun n => .of_const (fun _ => rfl) ((𝓥.term n).const_le_fieldOn _)) (fun n => (𝓥.term n).const_le_fieldOn _) v
    rw [show ⇑(Function.Embedding.refl κ) = id from rfl, Function.extend_id] at b
    obtain ⟨W, w⟩ := 𝓥.out.exists_box (a := (fun _ => C) - Function.extend t (fun _ => C) 0) fun i => by simp [Function.extend]; split <;> simp [p]
    refine ⟨_, (a.mul w).even.rational, by simp [(a.mul w).cls_eq, rulings, smul_sum], le_of_eq_of_le ?_ (vol_le_of_num (.cls (f.sys V)) (.cls _) (num_mono ?_))⟩
    · let q := Equiv.ofBijective e ⟨e.injective, onto⟩
      have := 𝓦.out.vol_sum_rulings fun j => s (q.symm j) * C
      simp only [← q.prod_comp, ← q.sum_comp, q.symm_apply_apply] at this
      simpa [f.cls_box b, q, prod_mul_distrib] using! this.symm
    · rw [f.cls_mul b.even.rational (rational_overOthers t w.even.rational)]; exact le_add_of_nonneg_right (Nef.cls _).nonneg
  refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun ε => (∏ b, s b) * (C + ε) ^ Fintype.card κ - (∏ b, s b) * C ^ Fintype.card κ)
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono fun ε z => ?_)
  refine frequently_const.1 ((((effective_iff_precedes x y).1 (c ▸ big)).frequently z).mp ?_)
  have vol Z (z : 𝓥.out.Rational Z) : ∀ᶠ k in 𝓥.out.slow,
      (𝓦.scale k).out.vol ((𝓦.scale k).out.cls (f.sys fun n => Z n ^ k n)) = 𝓦.out.vol (𝓦.out.cls (f.sys Z)) :=
    ((f.up_cls (rational_overOthers t z)).and (f.slow_eq ▸ eventually_vol_up (𝓦.out.cls (f.sys Z)))).mono fun k h => (congrArg _ h.1).symm.trans h.2
  filter_upwards [vol X x, vol Y y, x.slow, up_cls x, up_cls y, eventually_up_rulings _, eventually_up_others _ (.range t),
    𝓥.out.inter_up (𝓥.out.otherRulings (.range t) * (𝓥.out.cls X : 𝓥.out.Chow) ^ Fintype.card κ)] with k vx vy x' ux uy ur uo i roof
  rw [map_mul, map_pow, upChow_coe, uo, ux] at i
  refine le_of_eq_of_le (congrArg₂ (fun a b => (∏ b, s b) * (a / _) - b) i vx).symm ((loss_le_prod_mul_pow_sub_vol (𝓥 := 𝓥.scale k) (t := t) (C := C) (f.rescale k) onto roof
    x'.rational (y.over.pows k) (uy.symm.trans (by rw [c, map_smul, ur]; rfl)) (add_nonneg p (le_of_lt z))).trans (sub_le_sub_left (v.trans vy.ge) _))

theorem inter_pow_eq (x : 𝓥.out.Rational X) (m : ℕ) : 𝓦.out.inter ((𝓦.out.cls (f.sys X) : 𝓦.out.Chow) ^ m) =
    (∏ b, s b) * 𝓥.out.inter ((𝓥.out.cls X : 𝓥.out.Chow) ^ m * 𝓥.out.otherRulings (.range t)) := by
  classical
  have d := Fintype.card_of_bijective ⟨e.injective, onto⟩
  obtain rfl | ne := eq_or_ne m (Fintype.card κ)
  · have := loss_eq_zero f onto x
    rwa [loss, sub_eq_zero, Varieties.vol, ← d, ← mul_div_assoc, div_left_inj' (by positivity), mul_comm (otherRulings ..), eq_comm] at this
  have a := 𝓦.out.isInter.other (range m) (fun _ => 𝓦.out.cls (f.sys X)) (by simpa [← d])
  have b := 𝓥.out.isInter.other ((range m).disjSum (univ.map t)ᶜ) (Sum.elim (fun _ => 𝓥.out.cls X) 𝓥.out.ruling)
    (by rw [← card_add_card_compl (univ.map t), card_disjSum]; simpa)
  simp [prod_disjSum] at a b
  rw [a, otherRulings_eq _ (univ.map t)ᶜ (by simp), b, mul_zero]

end

def pairs (𝓕 : Varieties Ω ι) (g : (∀ n, Sys (Ω n)) → 𝓖.Cl) : Set (𝓕.Chow × 𝓖.Chow) := (fun X => ((𝓕.cls X : 𝓕.Chow), (g X : 𝓖.Chow))) '' {X | 𝓕.Rational X}

omit [Nonempty ι] [Nonempty ι'] in
theorem mem_pairs (g : (∀ n, Sys (Ω n)) → 𝓖.Cl) (x : 𝓕.Rational X) : ((𝓕.cls X : 𝓕.Chow), (g X : 𝓖.Chow)) ∈ Algebra.adjoin ℝ (pairs 𝓕 g) :=
  Algebra.subset_adjoin ⟨X, x, rfl⟩

theorem range_refl (ι : Type) : Set.range (Function.Embedding.refl ι) = .univ := Set.range_id

theorem eq_of_pow_eq {g : (∀ n, Sys (Ω n)) → 𝓖.Cl} (mul : ∀ {X Y}, 𝓕.Rational X → 𝓕.Rational Y → g (X * Y) = g X + g Y) (L : 𝓕.Chow →ₗ[ℝ] ℝ) (L' : 𝓖.Chow →ₗ[ℝ] ℝ)
    (h : ∀ X, 𝓕.Rational X → ∀ m : ℕ, L' ((g X : 𝓖.Chow) ^ m) = L ((𝓕.cls X : 𝓕.Chow) ^ m)) {c} (mem : c ∈ Algebra.adjoin ℝ (pairs 𝓕 g)) : L' c.2 = L c.1 := by
  refine sub_eq_zero.1 (polarise_nat ⟨⟨pairs 𝓕 g, ?_⟩, 1, .one, by simp [show g 1 = 0 by simpa using mul .one .one]⟩ mem (L' ∘ₗ .snd .. - L ∘ₗ .fst ..) ?_)
  · rintro _ _ ⟨X, x, rfl⟩ ⟨Y, y, rfl⟩; exact ⟨X * Y, .mul x y, by simp [mul x y, Varieties.cls_mul x y]⟩
  · rintro _ ⟨X, x, rfl⟩ m; exact sub_eq_zero.2 (h X x m)

end Maass.Invariance
