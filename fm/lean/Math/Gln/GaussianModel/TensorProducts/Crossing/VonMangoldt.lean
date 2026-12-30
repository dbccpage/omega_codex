import Gln.GaussianModel.TensorProducts.Crossing.NumbersOverPrime
import Gln.GaussianModel.TensorProducts.Crossing.Sublattices
import Gln.GaussianModel.TensorProducts.Cycles.Defs

noncomputable section
namespace GaussianTensorProducts.Cross
open Grand.Limit Finset Theory _root_.GaussianTensorProducts.Cycle
open scoped Classical

variable {I P ι : Type} {r : I → ℕ} [Fintype I] [Setting I r P] {R : ι → ℝ} {𝒯 : Theory R P} {Z ϑ W ξ α β : ι → P → ℝ} {C X X' Y Y' T : ι → Loc P} {t t' κ : ι → ℂ} {m n : ℕ}

theorem test_theta (a : 𝒯.IsTest ϑ X) (b : 𝒯.IsTest ϑ Y) : ∀ n, 𝒯.IsTest ϑ fun i => theta (X i) (Y i) n
  | 0 => .zero a.slim
  | n + 1 => (a.mul (test_theta a b n)).add (b.pow n)

theorem test_rest (a : 𝒯.IsTest ϑ X) (b : 𝒯.IsTest ϑ Y) : ∀ n, 𝒯.IsTest ϑ fun i => rest (X i) (Y i) n
  | 0 => .zero a.slim
  | n + 1 => (a.mul (test_rest a b n)).add (test_theta a b n)

theorem cong_theta (a : 𝒯.Cong C X X') (b : 𝒯.Cong C Y Y') : ∀ n, 𝒯.Cong C (fun i => theta (X i) (Y i) n) fun i => theta (X' i) (Y' i) n
  | 0 => .refl .zero
  | n + 1 => (a.mul (cong_theta a b n)).add (b.pow n)

theorem tame_theta (a : 𝒯.Tame X) (b : 𝒯.Tame Y) (n) : 𝒯.Tame fun i => theta (X i) (Y i) n := (cong_theta (C := X) (.refl a) (.refl b) n).1

theorem exists_third (k : 𝒯.IsTest ϑ T) (a : 𝒯.IsTest ϑ X) (b : 𝒯.IsTest ϑ Y) : ∀ n, ∃ H, 𝒯.IsTest ϑ H ∧
    ∀ i, theta (T i) (X i) n - (T i - Y i) * H i = theta (Y i) (X i) n ∧ theta (T i) (Y i) n - (T i - X i) * H i = theta (Y i) (X i) n
  | 0 => ⟨_, .zero a.slim, by simp [theta]⟩
  | n + 1 => let ⟨_, h, e⟩ := exists_third k a b n; ⟨_, (k.mul h).add (test_theta b a n), fun i =>
    ⟨by rw [theta, theta]; linear_combination T i * (e i).1, by rw [theta, theta_succ]; linear_combination T i * (e i).2⟩⟩

theorem IsFibre.cong {S} (f : IsFibre 𝒯 Z) (l : 𝒯.Lives S C) (a : 𝒯.Good α) (b : 𝒯.Good β) (e : ∀ i, ∀ p ∈ 𝒯.good i, p ∈ S i → α i p = β i p) :
    𝒯.Cong C (fun i => GaussianTensorProducts.dv (α i)) fun i => GaussianTensorProducts.dv (β i) :=
  ⟨.dv a, .dv b, ((l.mul (f.dv (a.sub b))).null fun i p o m => m.2 (sub_eq_zero.2 (e i p o m.1))).congr fun _ => by rw [divisor_sub₂]⟩

namespace Site
variable (σ : Site 𝒯 Z ϑ) in
abbrev Gap (n : ℕ) (ξ α : ι → P → ℝ) (t : ι → ℂ) : Prop := σ.Val α (fun i => theta (dv (ξ i)) (dv (ξ i) - dv (α i)) n) t

variable {σ : Site 𝒯 Z ϑ}

theorem Eqv.pow (h : σ.Eqv W X X') (n : ℕ) : σ.Eqv W (fun i => X i ^ n) fun i => X' i ^ n := by simpa using h.small.prod (fun _ => h) (range n)

theorem Small.exists_gap (h : σ.Small α) (g : 𝒯.Good ξ) (n) : ∃ t, σ.Gap n ξ α t := h.exists_val (test_theta (.dv σ.isCuttingDivisor_theta g) (.sub (.dv σ.isCuttingDivisor_theta g) (.dv σ.isCuttingDivisor_theta h.1)) n)

theorem Gap.sub (a : σ.Gap n ξ α t) (b : σ.Gap n ξ β t') (g : 𝒯.Good ξ) :
    σ.Val (fun i p => α i p - β i p) (fun i => theta (dv (ξ i) - dv (β i)) (dv (ξ i) - dv (α i)) n) fun i => t i - t' i := by
  have x := IsTest.dv σ.isCuttingDivisor_theta g
  obtain ⟨H, h, e⟩ := exists_third x (x.sub (.dv σ.isCuttingDivisor_theta a.1.1)) (x.sub (.dv σ.isCuttingDivisor_theta b.1.1)) n
  simp only [sub_sub_cancel] at e
  obtain ⟨u, k⟩ := a.1.exists_val (.mul (.dv σ.isCuttingDivisor_theta b.1.1) h)
  simpa using ((Val.sub a k).congr (e · |>.1) fun _ => rfl).sub_left ((Val.sub b (k.swap b.1 h)).congr (e · |>.2) fun _ => rfl)

variable (g : 𝒯.Good ξ) (z : σ.Val Z (fun i => dv (ξ i) ^ m) κ)
include g z

theorem Gap.step {b : Fin (m + 1) → ι → P → ℝ} {c : ι → ℝ} (j) (h : σ.Gap (m + 1) ξ (fun i p => univ.inf' univ_nonempty (b · i p)) t) (good : ∀ k, 𝒯.Good (b k))
    (flat : ∀ k, 𝒯.Null fun i => cut (ϑ i) * (dv (b k i) - dv (ξ i))) (bc : Bounded R c) (pos : ∀ i, 0 ≤ c i) :
    σ.Gap (m + 1) ξ (fun i p => univ.inf' univ_nonempty fun k => b k i p + (if k = j then c i else 0) * Z i p) fun i => t i + c i * κ i := by
  obtain ⟨β, hβ⟩ : ∃ β, (fun i p => univ.inf' univ_nonempty fun k => b k i p + (if k = j then c i else 0) * Z i p) = β := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α, (fun i p => univ.inf' univ_nonempty (b · i p)) = α := ⟨_, rfl⟩
  have key (i p) (o : p ∈ 𝒯.good i) : α i p ≤ β i p ∧ β i p - α i p ≤ c i * Z i p ∧ (α i p < β i p → α i p = b j i p) ∧
      (β i p - α i p < c i * Z i p → ∃ k ≠ j, b k i p = β i p) := by
    have := mul_nonneg (pos i) (σ.fibre.nonneg i p o)
    have least (f : Fin (m + 1) → ℝ) : ∃ k, univ.inf' univ_nonempty f = f k ∧ ∀ l, f k ≤ f l :=
      let ⟨k, _, e⟩ := exists_mem_eq_inf' univ_nonempty f; ⟨k, e, fun l => e.ge.trans (inf'_le _ (mem_univ l))⟩
    obtain ⟨⟨k, e, x⟩, l, e', y⟩ := And.intro (least (b · i p)) (least fun k => b k i p + (if k = j then c i else 0) * Z i p)
    simp only [← hα, ← hβ, e, e']
    specialize x l; specialize y k
    simp only [ite_mul, zero_mul] at y ⊢
    generalize c i * Z i p = u at this y ⊢
    clear * - this x y; grind
  rw [hα] at h
  have gβ : 𝒯.Good β := hβ ▸ .inf' _ (fun k _ => (good k).add (σ.fibre.1.const_mul (by bounded))) (hβ ▸ ((σ.vertical h.1.1).abs.add (σ.fibre.2.const_mul bc)).of_le
    fun i p o => by have := key i p o; clear * - this; grind)
  rw [hβ]
  have u : 𝒯.Slim fun i p => β i p - α i p := ⟨gβ.sub h.1.1, σ.vertical (gβ.sub h.1.1), fun i p o => sub_nonneg.2 (key i p o).1⟩
  have u' := (σ.fibre.const_mul bc pos).sub u fun i p o => (key i p o).2.1
  have s := (z.1.const_mul bc).of_le u.1 fun i p o => abs_le_abs_of_nonneg (u.3 i p (σ.good o)) (key i p (σ.good o)).2.1
  have sβ : σ.Small β := by simpa using s.add h.1
  have same {U} (u : 𝒯.Slim U) (k) : 𝒯.Cong (fun i => cut (ϑ i) * σ.Y i * cut (U i)) (fun i => dv (b k i)) fun i => dv (ξ i) :=
    ⟨.dv (good k), .dv g, ((flat k).mul (σ.test.tame.mul (.cut u))).congr fun i => by linear_combination σ.Y i * cut (U i) * (dv (b k i) - dv (ξ i)) * cut_mul_self (ϑ i)⟩
  have z' := (Eqv.pow ⟨.dv σ.isCuttingDivisor_theta g, .sub (.dv σ.isCuttingDivisor_theta g) (.dv σ.isCuttingDivisor_theta gβ), fun x => by simpa using sβ.kills z.1 x fun _ _ _ _ => rfl⟩ m).mp z
  obtain ⟨t', k⟩ := sβ.exists_gap g (m + 1)
  have one := (k.sub h g).cong z'.2 u (.refl u) (by
    simpa [theta] using cong_theta (.sub (.refl (.dv g)) ((σ.cong (σ.lives.mul (.cut u)) h.1.1 (good j) fun i p o l => (key i p o).2.2.1 (sub_pos.1 l.2)).trans (same u j)))
      (.refl (.sub (.dv g) (.dv gβ))) (m + 1))
  have two := ((z.1.const_mul bc).sub s).null_on z'.2 u' (.refl u') (by
    have := ((σ.lives.mul (.cut u')).mul (.prod (s := univ.erase j) fun k _ => σ.dv ((good k).sub gβ))).null fun i p o l =>
      let ⟨k, ne, e⟩ := (key i p o).2.2.2 (sub_pos.1 l.1.2); l.2 k (by simpa) (sub_eq_zero.2 e)
    exact (this.sub (Cong.prod (s := univ.erase j) fun k _ => (same u' k).sub (.refl (.dv gβ))).null).congr fun i => by simp [divisor_sub₂, ← mul_sub])
  exact k.near ((((one.add_left two).left (z.1.const_mul bc).1 (by simp)).unique (z'.const_mul bc)).congr fun _ => by ring)

theorem gap_smith {b : Fin (m + 1) → ι → P → ℝ} {c : Fin (m + 1) → ι → ℝ} (good : ∀ k, 𝒯.Good (b k)) (flat : ∀ k, 𝒯.Null fun i => cut (ϑ i) * (dv (b k i) - dv (ξ i)))
    (young : ∀ i, ∀ p ∈ σ.S i, univ.inf' univ_nonempty (b · i p) = 0) (bc : ∀ k, Bounded R (c k)) (pos : ∀ k i, 0 ≤ c k i) (s : Finset (Fin (m + 1))) :
    σ.Gap (m + 1) ξ (fun i p => univ.inf' univ_nonempty fun k => b k i p + (if k ∈ s then c k i else 0) * Z i p) fun i => ∑ k ∈ s, c k i * κ i := by
  induction s using cons_induction with
  | empty =>
    have a : 𝒯.Good fun i p => univ.inf' univ_nonempty (b · i p) := .inf' _ (fun k _ => good k) <| (Below.sum (s := univ) fun k _ => (σ.vertical (good k)).abs).of_le fun i p _ =>
      let ⟨k, o, e⟩ := exists_mem_eq_inf' univ_nonempty (b · i p); e ▸ single_le_sum (f := (|b · i p|)) (by simp) o
    obtain ⟨t, h⟩ := (z.1.of_le a fun i p o => by simp [young i p o]).exists_gap g (m + 1)
    simpa using (h.const_mul (.const 0)).left a fun i p o => by simp [young i p o]
  | cons j s o ih =>
    have k (k) : Bounded R fun i => if k ∈ s then c k i else 0 := (bc k).ite (.const _)
    convert ih.step g z j (fun l => (good l).add (σ.fibre.1.const_mul (k l))) (fun l => ((flat l).add ((σ.flat.smul (k l).ofReal).mul_left (.cut σ.isCuttingDivisor_theta))).congr
      fun i => by rw [divisor_add₂, divisor_const_mul]; ring) (bc j) (pos j) using 4
    · clear * - o; grind
    rw [sum_cons, add_comm]

omit z in
theorem mangoldt {ℓ j : ι → ℕ} {L : ∀ i, Subs n (ℓ i) (j i)} {α d : (Σ i, (L i).ι) → P → ℝ} (b : Bounded R fun i => (ℓ i : ℝ) ^ j i) (small : (σ.comp Sigma.fst).Small d)
    (sum : ∀ x, ∀ p ∈ σ.S x.1, ∑ y with x.2 ≤ y, d ⟨x.1, y⟩ p = α x p) (nested : ∀ i, ∀ p ∈ σ.S i, ∀ x y, d ⟨i, x⟩ p ≠ 0 → d ⟨i, y⟩ p ≠ 0 → x ≤ y ∨ y ≤ x)
    (gap : (σ.comp Sigma.fst).Gap n (ξ ·.1) α fun x => (L x.1).len x.2 * κ x.1) :
    (σ.comp Sigma.fst).Val d (fun x => theta (dv (ξ x.1) - dv (α x) + dv (d x)) (dv (ξ x.1) - dv (α x)) n) fun x => (L x.1).ν x.2 * κ x.1 := by
  have card : Bounded (fun a : Σ i, Finset (L i).ι => R a.1) fun a => (#a.2 : ℝ) :=
    ((b.comp Sigma.fst).pow (n * n)).of_nonneg (by simp) fun a => mod_cast a.2.card_le_univ.trans (L a.1).card_le
  have s := Small.sum (σ := σ.comp fun a : Σ i, Finset (L i).ι => a.1) (W := fun a y => d ⟨a.1, y⟩) card (small.comp fun a : Σ a : Σ i, Finset (L i).ι, a.2 => ⟨a.1.1, a.2⟩)
  obtain ⟨F, hF⟩ := s.exists_gap (g.comp _) n
  have ϑ' := (σ.comp fun a : Σ i, (L i).ι => a.1).isCuttingDivisor_theta
  have x := (IsTest.dv ϑ' (g.comp Sigma.fst)).sub (.dv ϑ' gap.1.1)
  obtain ⟨c, hc⟩ := small.exists_val (test_theta (x.add (.dv ϑ' small.1)) x n)
  let up (x : Σ i, (L i).ι) : Σ i, Finset (L i).ι := ⟨x.1, univ.filter (x.2 ≤ ·)⟩
  choose T hT tele using fun x : Σ i, (L i).ι => (L x.1).exists_earlier (up x).2
  let f (a : Σ x, (up x).2) : Σ i, (L i).ι := ⟨a.1.1, a.2⟩
  let lo (a : Σ x, (up x).2) : Σ i, Finset (L i).ι := ⟨a.1.1, T a.1 a.2⟩
  let hi (a : Σ x, (up x).2) : Σ i, Finset (L i).ι := ⟨a.1.1, insert a.2.1 (T a.1 a.2)⟩
  have new (a : Σ x, (up x).2) : a.2.1 ∉ T a.1 a.2 := fun o => (hT _ _ a.2.2).2 _ o le_rfl
  have u := (Slim.abs small.1 ((σ.comp _).vertical small.1)).comp f
  have same := Cong.sub (.refl (.dv (g.comp fun a : Σ x, (up x).2 => a.1.1))) <| (σ.comp _).cong ((σ.comp _).lives.mul (.cut u)) (gap.1.1.comp f) (s.1.comp hi) fun a p _ o => by
    refine (sum (f a) p o.1).symm.trans (sum_subset (fun y l => ?_) fun y k l => ?_)
    · replace l : a.2.1 ≤ y := (mem_filter.1 l).2
      exact mem_insert.2 (l.eq_or_lt'.imp_right ((hT _ _ a.2.2).1 y (mem_filter.2 ⟨mem_univ _, (mem_filter.1 a.2.2).2.trans l⟩)))
    replace l : ¬a.2.1 ≤ y := fun h => l (mem_filter.2 ⟨mem_univ _, h⟩)
    exact by_contra fun h => (nested _ p o.1 _ y (abs_pos.1 o.2) h).elim l ((hT _ _ a.2.2).2 y (mem_of_mem_insert_of_ne k (l ·.ge)))
  have v := (Gap.sub (hF.comp hi) (hF.comp lo) (g.comp _)).left (small.1.comp f) fun a p _ => eq_sub_of_add_eq (sum_insert (f := (d ⟨a.1.1, ·⟩ p)) (new a)).symm
  have each := (hc.comp f).cong v.2 u (.of_le fun _ _ _ => le_rfl) (by
    convert cong_theta (same.add (.refl (.dv (small.1.comp f)))) same n using 1 <;> try rfl
    funext a; congr 1
    rw [derivative_congr fun p => sum_insert (f := (d ⟨a.1.1, ·⟩ p)) (new a), divisor_add₂]; simp only [hi, lo, f]; ring) |>.unique v
  have none := hF.comp fun x : Σ i, (L i).ι => ⟨x.1, ∅⟩
  have total : Negligible (fun x : Σ i, (L i).ι => R x.1) fun x => ∑ y with x.2 ≤ y, c ⟨x.1, y⟩ - (L x.1).len x.2 * κ x.1 :=
    (((Negligible.sum_finset (f := fun x y => c ⟨x.1, y⟩ - (F ⟨x.1, insert y (T x y)⟩ - F ⟨x.1, T x y⟩)) (card.comp up) each).add
      ((hF.comp up).unique (show (σ.comp Sigma.fst).Val _ _ _ from (gap.left (s.1.comp up) sum).cong (hF.comp up).2 ϑ' (s.comp up).2 (cong_theta (.refl (.dv (g.comp _)))
        (.sub (.refl (.dv (g.comp _))) ((σ.comp _).cong ((σ.comp _).lives.mul (.cut ϑ')) gap.1.1 (s.1.comp up) fun x p _ o => (sum x p o.1).symm)) n)))).sub
      (none.unique ((none.const_mul (.const 0)).left none.1.1 (by simp)))).congr fun x => by
        rw [sum_sub_distrib, tele x (F ⟨x.1, ·⟩)]; simp only [up]; push_cast; ring
  let f' (a : Σ x : Σ i, (L i).ι, (L x.1).ι) : Σ i, (L i).ι := ⟨a.1.1, a.2⟩
  refine hc.near ((Negligible.sum_many (f := fun (x : Σ i, (L i).ι) y => ((L x.1).mu x.2 y : ℂ) * (∑ w with y ≤ w, c ⟨x.1, w⟩ - (L x.1).len y * κ x.1))
    (card.comp fun x : Σ i, (L i).ι => ⟨x.1, univ⟩) ((((b.comp fun a => (f' a).1).pow _).of_abs_le fun a => (L a.1.1).abs_mu_le a.1.2 a.2).ofReal.mul_negligible (total.comp f'))).congr fun x => ?_)
  simp only [mul_sub, sum_sub_distrib, ← mul_assoc, ← sum_mul]
  exact congrArg₂ _ ((L x.1).inversion (c ⟨x.1, ·⟩) x.2) (congrArg (· * _) (mod_cast (L x.1).nu_eq x.2))

end Site
end GaussianTensorProducts.Cross
