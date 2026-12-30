import Gln.GaussianModel.RankTwo.Leaf.Jensen.LatticeDegreeSums

noncomputable section
namespace RankTwoForms.Leaf
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology ValuedField Finset

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {β : Type} {α α' γ : Type*} {𝒜 : Line τ F} {𝓕 : Functions 𝒜} {A : Pt → F.Sub Unit}

namespace Jensen
variable (g : ℕ → Equiv.Perm Site) (k : ℕ)

def power (X : F.Sub Unit) : F.Sub Unit := (range k).sup fun a => perm (g a) X

def powerMod (M : K.Mod Unit) : K.Mod Unit := ∏ a ∈ range k, move (g a) M

omit [ValuedField K] in
@[simp] theorem map_power (e : SitedFieldEmbedding F K) (X) : e (power g k X) = power g k (e X) := by simp [power]

theorem power_succ (X : F.Sub Unit) : power g (k + 1) X = power g k X ⊔ perm (g k) X := by simp [power, range_add_one, sup_comm]

variable {g} {S T : Set Site} (c : Copies S T g) {X : F.Sub Unit} {M N : K.Mod Unit}
include c

theorem on_power (o : On T X) : On (g k '' T)ᶜ (power g k X) := Class.finsetSup _ fun a m => On.compl (On.image o _) (c.pairwise (mem_range.1 m).ne')

theorem within_powerMod (o : Lies T M) (o' : Lies T N) (w : M ≲ N) : powerMod g k M ≲ powerMod g k N := .finsetProd fun _ _ => w.move _

theorem corank_power₂ (o : On T X) : exc ⊤ (power g k X) = exc ⊤ X ^ k := by
  induction k with
  | zero => simp [power]
  | succ k ih => rw [power_succ, sup_comm, ← top_inf_eq ⊤, Maass.excess_inf_sup_of_on_compl₂ (by sites) (On.image o _) (by sites) (on_power k c o), ih]; simp [exc, pow_succ']

theorem Full.power {M : β → K.Mod Unit} (m : Full M) (o : ∀ i, Lies T (M i)) : Full fun i => powerMod g k (M i) := by
  have s (i) : ValuedField.span (powerMod g k (M i)) = ⊤ := by simp [powerMod, m.span]
  refine ⟨s, fun i => ?_, fun i j => within_powerMod k c (o i) (o j) (m.comm i j)⟩
  have : frk (powerMod g k (M i)) = 1 := by rw [powerMod, fibreRank_finsetProd]; simp [freeRk, m.span, m.core]
  simpa [freeRk, s] using this

variable (V : Place 𝓕 K) (H : Heights 𝓕) (f : 𝓕.Fn A) (o : ∀ z, On T (A z))
include f

omit c in
@[fun_prop] theorem fn_power : 𝓕.Fn fun z => power g k (A z) := .finsetSup fun _ => f.perm _

omit c in
theorem tendsto_corank : Tendsto (fun z => exc ⊤ (A z)) generic (𝓝 (corank A)) := by simpa [exc, corank] using f.tendsto.const_sub 1

include o

theorem corank_power : (corank fun z => power g k (A z)) = corank A ^ k :=
  tendsto_nhds_unique (tendsto_corank (fn_power k f)) (by simpa only [corank_power₂ k c (o _)] using (tendsto_corank f).pow k)

theorem ht_power : corank A * H.ht (fun z => power g k (A z)) ≤ k * corank A ^ k * H.ht A := by
  induction k with
  | zero => simp [power, H.const]
  | succ k ih =>
    have := ht_sup_pow H (f.perm (g k)) (fn_power k f) (fun z => On.image (o z) _) fun z => on_power k c (o z)
    simp only [pow_unit, corank_power k c f o, show (target fun z => perm (g k) (A z)) = corank A by simp [target, corank]] at this
    have := f.corank_nonneg
    simp only [power_succ, sup_comm (power ..)]
    grw [‹H.ht _ ≤ _›, ih, H.perm _ f]; push_cast; apply le_of_eq; ring

omit c f o in
theorem abs_len_sub_le {m v} (h : Concentrated M N m v) : |len N M - frk M * max (-m) 0| ≤ frk M * √v := by
  have := h.comm
  have e : len (twist m M) M = frk M * max (-m) 0 := by
    obtain l | l := le_total 0 m
    · simp [len_of_le (twist_le M l), l]
    · rw [len_twist_left _ _ _, len_twist_eq_fibreRank _ (neg_nonneg.2 l)]; simp [l, mul_comm]
  rw [abs_le]; constructor <;> linarith [len_triangle N (twist m M) M, len_triangle (twist m M) N M, h.len_twist_le, h.twist_len_le]

theorem eventually_power {M : β → K.Mod Unit} (m : Full M) (l : ∀ i, Lies T (M i)) (r : 0 < corank A) {η} (p : 0 < η) (i j) : ∀ᶠ k : ℕ in atTop, ∀ᶠ z in generic,
    |corank A / (k * corank A ^ k) * V.lenAt (fun z => power g k (A z)) (powerMod g k (M j)) (powerMod g k (M i)) z - max (V.expAt A (M i) (M j) z) 0| ≤ η := by
  have w : M i ≋ M j := ⟨m.comm .., m.comm ..⟩
  obtain ⟨d, d0, a, b⟩ := w.exists_pos
  obtain ⟨C, bdd⟩ := ((V.regular_expAt f _ _ w).max (.const 0)).bdd
  filter_upwards [((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop (corank A * d)).eventually_lt_const p, eventually_gt_atTop 0] with k lt k0
  let q := corank A / (k * corank A ^ k)
  have : ContinuousAt (fun ρ => q * (ρ ^ k * (√k * d)) + |q * k * ρ ^ k / ρ - 1| * C) (corank A) := by fun_prop (disch := positivity)
  filter_upwards [bdd, (tendsto_corank f).eventually_const_lt r, (this.tendsto.comp (tendsto_corank f)).eventually_lt_const (u := η)
    (lt.trans_eq' (by simp only [q, Function.comp]; field_simp; simp [mul_left_comm (√k)]))] with z bdd ρ lt
  have o' := V.emb.on (o z)
  have e : frk (M i ⊔ sub (V.emb (A z))) = exc ⊤ (A z) := by simp [freeRk, m.span, m.core, exc]
  have := abs_len_sub_le (Concentrated.finsetProd (F := range k) (N := fun a => move (g a) (M i)) (I := fun a => move (g a) (M j))
    (A := fun a => perm (g a) (V.emb (A z))) (m := fun _ => -V.expAt A (M i) (M j) z / exc ⊤ (A z)) (v := fun _ => d ^ 2) (fun n _ => by
      simpa [expMean, e, Place.expAt, ← vol_swap] using ((concentrated_of_le (M := M i ⊔ sub (V.emb (A z))) (Y := M j ⊔ sub (V.emb (A z))) (a := -d) (b := d)
        (by simpa using le_sup_of_le_left (twist_le_iff.1 b)) (by simpa using le_sup_of_le_left a)).mono (v' := d ^ 2) (by linarith)).move (g n))
    (by have := l i; have := l j; spaced))
  rw [finsetProd_target (by have := l i; spaced), len_sup_of_le le_sup_right] at this
  simp only [← move_sub, ← Hom.map_sup, fibreRank_move, e, prod_const, sum_const, card_range, nsmul_eq_mul, neg_div, mul_neg, neg_neg, Real.sqrt_mul k.cast_nonneg,
    Real.sqrt_sq d0.le] at this
  rw [show max (k * (V.expAt A (M i) (M j) z / exc ⊤ (A z))) 0 = k * (max (V.expAt A (M i) (M j) z) 0 / exc ⊤ (A z)) by
    simp [← max_div_div_right ρ.le, mul_max_of_nonneg]] at this
  refine lt.le.trans' ?_
  dsimp only [Function.comp]
  grw [← this, ← bdd, ← abs_mul]
  nth_rw 1 [← abs_of_nonneg (a := q) (by positivity)]
  rw [← abs_mul, Place.lenAt, map_power]
  exact (abs_add_le ..).trans_eq' (congrArg _ (by simp only [q, power, powerMod]; ring))

end Jensen

namespace Place.Degree
open Leaf.Jensen
variable {V : Place 𝓕 K} {H : Heights 𝓕} {n : ℝ} {W : α → Pt → ℝ} (h : V.Degree H n W)
include h

protected theorem min (a b : α' → α) : V.Degree H n fun i z => min (W (a i) z) (W (b i) z) := by
  refine ⟨fun i j => (((h.regular (a i) (a j)).min (h.regular (b i) (a j))).max ((h.regular (a i) (b j)).min (h.regular (b i) (b j)))).congr
    (.of_forall (by grind)), fun {β} _ e l η t p => ?_⟩
  obtain ⟨A, M, c, c0, f, r, m, le, near⟩ := h.approx (Sum.elim (a ∘ e) (b ∘ e)) t (η := η / 8) (by positivity)
  obtain ⟨⟨S, s, o⟩, T, s', o'⟩ := And.intro f.exists_on (exists_lies_family M)
  replace o (z) : On (S ∪ T) (A z) := On.inl (o z)
  replace o' (i) : Lies (S ∪ T) (M i) := Lies.inr (o' i)
  obtain ⟨g, cp, -⟩ := exists_copies ℕ Set.countable_empty (s.union s') s (by simp)
  obtain ⟨δ, d, lt⟩ := exists_pos_mul_lt (a := η / 8) (by positivity) c
  obtain ⟨k, k0, pow⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i => eventually_all.2 (eventually_power cp V f o m o' r d i))).exists
  replace m := m.power k cp o'
  refine ⟨_, fun i => powerMod g k (M (.inl i)) ⊔ powerMod g k (M (.inr i)), c * (corank A / (k * corank A ^ k)), by positivity, fn_power (g := g) k f,
    by rw [corank_power k cp f o]; positivity, ⟨by simp [m.span], by simp [m.core], fun i j => ((m.comm ..).sup (m.comm ..)).trans_le le_sup_left⟩,
    by grw [mul_assoc, div_mul_eq_mul_div, ht_power k cp H f o]; field_simp; linarith, fun i j => ?_⟩
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => (near i j).and (t.generic (pow i j))] with z near
  generalize corank A / (k * corank A ^ k) = q, (fun z => power g k (A z)) = B at near ⊢
  let N (i) := powerMod g k (M i)
  have w (i j) : N i ≲ N j := m.comm i j
  have key (i j) : |c * q * V.lenAt B (N j) (N i) z - max (W (Sum.elim (a ∘ e) (b ∘ e) i) z - W (Sum.elim (a ∘ e) (b ∘ e) j) z) 0| ≤ η / 4 := by
    have x := (near i j).1
    have y := mul_le_mul_of_nonneg_left (near i j).2 c0
    rw [← abs_of_nonneg c0, ← abs_mul, abs_of_nonneg c0, mul_sub, mul_max_of_nonneg _ _ c0, ← mul_assoc, mul_zero] at y
    exact (abs_sub_le _ _ _).trans ((add_le_add y ((abs_max_sub_max_le_abs ..).trans x)).trans (by linarith))
  have sup (i j) : V.expAt B (N i) (N i ⊔ N j) z = V.lenAt B (N j) (N i) z := by
    simpa [expAt_eq, lenAt, sup_comm (N i) (N j), len_sup_of_le] using len_of_le (Y := N i) (by order)
  change |_ * V.expAt B (N _ ⊔ N _) (N _ ⊔ N _) z - _| ≤ _
  rw [← V.expAt_add B _ (N (.inl i)) _ _ ⟨(w ..).sup (w ..), le_sup_left.within⟩ ⟨(w ..).trans_le le_sup_left, (w ..).sup (w ..)⟩,
    ← V.expAt_add B (N (.inl i)) (N (.inl j)) _ _ ⟨w .., w ..⟩ ⟨le_sup_left.within, (w ..).sup (w ..)⟩, V.expAt_swap B (N _), sup, sup, expAt_eq]
  have := abs_le.1 (key (.inl i) (.inr i)); have := abs_le.1 (key (.inl j) (.inr j)); have := abs_le.1 (key (.inl i) (.inl j)); have := abs_le.1 (key (.inl j) (.inl i))
  have x (x y : ℝ) : max (x - y) 0 = x - min x y := by grind only [max_def, min_def]
  simp only [x, Sum.elim_inl, Sum.elim_inr, Function.comp] at *
  rw [abs_le]; constructor <;> linarith [min_comm (W (a (e i)) z) (W (a (e j)) z)]

protected theorem iInf [Finite γ] [Nonempty γ] (e : α' → γ → α) : V.Degree H n fun i z => ⨅ k, W (e i k) z := by
  have := Fintype.ofFinite γ
  suffices ∀ (s : Finset γ) (o : s.Nonempty), V.Degree H n fun (e : γ → α) z => s.inf' o fun k => W (e k) z by
    simpa only [inf'_univ_eq_ciInf] using (this univ univ_nonempty).comp e
  intro s o
  induction o using Finset.Nonempty.cons_induction with
  | singleton k => exact h.comp fun e : γ → α => e k
  | cons k s _ o ih => simpa [inf'_cons o] using ih.min (fun e _ => e k) id

protected theorem inf' (s : α' → Finset α) (o : ∀ i, (s i).Nonempty) : V.Degree H n fun i z => (s i).inf' (o i) (W · z) := by
  classical
  have key {β : Type} [Finite β] (e : β → α') : V.Degree H n fun i z => (s (e i)).inf' (o _) (W · z) := by
    let f (i) (k : Option (Σ j, s (e j))) := k.elim (o (e i)).choose fun k => if k.1 = i then k.2.1 else (o (e i)).choose
    convert h.iInf f using 3 with i z
    exact le_antisymm (le_ciInf fun k => inf'_le _ (by have := (o (e i)).choose_spec; cases k <;> simp only [f] <;> grind))
      (le_inf' _ _ fun k m => (Finite.ciInf_le _ (some ⟨i, k, m⟩)).trans (by simp [f]))
  exact ⟨fun i j => (key ![i, j]).regular 0 1, fun e => (key e).approx id⟩

end Place.Degree
end RankTwoForms.Leaf
