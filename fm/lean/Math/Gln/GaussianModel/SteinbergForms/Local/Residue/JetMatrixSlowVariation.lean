import Gln.GaussianModel.SteinbergForms.Local.Residue.JetBounds
import Gln.GaussianModel.SteinbergForms.Local.Residue.JetsNearBase

noncomputable section
namespace SteinbergForms.Local.Residue
open Maass MvPolynomial SteinbergRankThree.Half
open Filter hiding map
open SteinbergRankThree.Datum (ℓ)
open Finset (univ)
open Fintype (card)

variable {ι φ α : Type} [Fintype ι] [Fintype φ] {e : ι → ℝ} {n : ℕ} {t : ℝ} {J : ι →₀ ℕ}

open Classical in
def rows (e : ι → ℝ) (t : ℝ) : Finset (ι →₀ ℕ) := {J ∈ Finset.Iic (Finsupp.equivFunOnFinite.symm fun j => ⌊t / e j⌋₊) | wt e J < t}

section
variable (p : ∀ j, 0 < e j)
include p

theorem wt_nonneg : 0 ≤ wt e J := Finset.sum_nonneg fun j _ => mul_nonneg (p j).le (Nat.cast_nonneg _)

theorem le_wt (j) : e j * J j ≤ wt e J := Finset.single_le_sum (fun j _ => mul_nonneg (p j).le (J j).cast_nonneg) (Finset.mem_univ j)

theorem mem_rows : J ∈ rows e t ↔ wt e J < t := by
  simp only [rows, Finset.mem_filter, Finset.mem_Iic, and_iff_right_iff_imp]
  exact fun h j => Nat.le_floor ((le_div_iff₀' (p j)).2 ((le_wt p j).trans h.le))

theorem exists_box (ω : ℝ) : ∃ A > 0, ∀ N : ℕ, ∀ J ∈ rows e (ω * N), ∀ j, J j < A * N := by
  obtain ⟨A, q, h⟩ := ((eventually_gt_atTop (0 : ℕ)).and (eventually_all.2 fun j => tendsto_natCast_atTop_atTop.eventually_ge_atTop (ω / e j))).exists
  refine ⟨A, q, fun N J m j => ?_⟩
  have := (le_wt p j).trans_lt ((mem_rows p).1 m)
  grw [(div_le_iff₀' (p j)).1 (h j), mul_assoc] at this
  exact_mod_cast (lt_of_mul_lt_mul_left this (p j).le :)

theorem card_rows (ω : ℝ) : ∃ c, ∀ N : ℕ, (rows e (ω * N)).card ≤ c * N ^ card ι := by
  classical
  obtain ⟨A, -, h⟩ := exists_box p ω
  exact ⟨A ^ card ι, fun N => (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => .range (A * N)) _ (fun J m => by simpa using h N J m)
    DFunLike.coe_injective.injOn).trans (by simp [mul_pow])⟩

theorem card_shell (ω : ℝ) : ∃ c, ∀ N k : ℕ, Finset.card {J ∈ rows e (ω * N) | ω * N ≤ wt e J + (∑ j, e j) * k} * N ≤ c * N ^ card ι * k := by
  classical
  obtain _ | ⟨⟨j⟩⟩ := isEmpty_or_nonempty ι
  · exact ⟨0, fun N k => by simp [mem_rows p]⟩
  obtain ⟨A, q, h⟩ := exists_box p ω
  obtain ⟨E, l⟩ := exists_nat_ge ((∑ j, e j) / e j)
  rw [div_le_iff₀' (p j)] at l
  refine ⟨A ^ card ι * E, fun N k => ?_⟩
  set S : Finset _ := {J ∈ rows e (ω * N) | ω * N ≤ wt e J + (∑ j, e j) * k}
  have near {J J'} (a : J ∈ S) (b : J' ∈ S) (z : ∀ i ≠ j, J i = J' i) : J j < J' j + E * k := by
    simp only [S, Finset.mem_filter, mem_rows p] at a b
    have : wt e J - wt e J' = e j * J j - e j * J' j := by rw [wt, wt, ← Finset.sum_sub_distrib]; exact Fintype.sum_eq_single j fun i n => by simp [z i n]
    have : (J j : ℝ) < J' j + E * k := lt_of_mul_lt_mul_left (by nlinarith [k.cast_nonneg (α := ℝ)]) (p j).le
    exact mod_cast this
  have := Finset.card_le_card_of_injOn (s := S ×ˢ Finset.range N) (t := (Fintype.piFinset fun _ => .range (A * N)) ×ˢ Finset.range (E * k))
    (fun x => (Function.update x.1 j x.2, x.1 j % (E * k))) (fun x m => by
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Fintype.mem_piFinset] at m ⊢
      refine ⟨fun i => ?_, Nat.mod_lt _ (pos_of_lt_add_right (near m.1 m.1 fun _ _ => rfl))⟩
      rw [Function.update_apply]; split
      exacts [m.2.trans_le (Nat.le_mul_of_pos_left _ q), h N _ (Finset.mem_of_mem_filter _ m.1) i]) fun x a y b z => by
      simp only [Finset.mem_coe, Finset.mem_product, Prod.mk.injEq] at a b z
      have o (i) (n : i ≠ j) : x.1 i = y.1 i := by simpa [n] using congrFun z.1 i
      refine Prod.ext (Finsupp.ext fun i => ?_) (by simpa using congrFun z.1 j)
      obtain rfl | n := eq_or_ne i j
      exacts [(Nat.ModEq.le_of_lt_add z.2 (near a.1 b.1 o)).antisymm (Nat.ModEq.le_of_lt_add z.2.symm (near b.1 a.1 fun i n => (o i n).symm)), o i n]
  simp at this
  exact this.trans_eq (by ring)
end

variable [SteinbergRankThree.Datum] {𝕜 : Coef} {Q : Set (MvPolynomial α 𝕜.int)} {Φ : ι ⊕ φ → MvPolynomial ι (MvPolynomial α 𝕜.int)} {σ : Scale} {κ : σ → Type}

theorem small_eq (t) (i : σ) : small t i = pw (t * σ.N i) := by rw [small, pw, neg_mul]

theorem aeval_le {w : α → Cl} (h : ∀ a, ‖w a‖ ≤ 1) (f : MvPolynomial α 𝕜.int) : ‖aeval w f‖ ≤ 1 :=
  hom_le (aeval w).toRingHom (fun r => (congrArg norm (aeval_C w r)).trans_le r.2.2) (by simpa) f

theorem aeval_sub_le {v w : α → Cl} (a : ∀ a, ‖v a‖ ≤ 1) (b : ∀ a, ‖w a‖ ≤ 1) (p : 0 ≤ t) (h : ∀ a, ‖v a - w a‖ ≤ t) (f : MvPolynomial α 𝕜.int) :
    ‖aeval v f - aeval w f‖ ≤ t := by
  induction f using MvPolynomial.induction_on with
  | C r => simpa
  | add f g a b => rw [map_add, map_add, add_sub_add_comm]; exact add_le a b
  | mul_X f j k =>
    convert add_le ((norm_mul_le_of_le k (a j)).trans (mul_one t).le) ((norm_mul_le_of_le (h j) (aeval_le b f)).trans (mul_one t).le) using 2
    simp only [map_mul, aeval_X]; ring

def under {R β : Type} [CommRing R] (v : β → R →+* Cl) : Subring R where
  carrier := {f | ∀ x, ‖v x f‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' a b x := by rw [map_add]; exact add_le (a x) (b x)
  mul_mem' a b x := by grw [map_mul, norm_mul, a x, b x, mul_one]

namespace Family
variable (F : Family ℓ n Q Φ) {W : Set (α → Cl)}

theorem slow_under {R β : Type} [CommRing R] [Algebra ℚ R] (v : β → R →+* Cl) (ψ ψ' : MvPolynomial α 𝕜.int →+* R) (n₀ : n ≠ 0) {A m M k : ℕ}
    (a : ∀ f, ψ f ∈ under v) (a' : ∀ f, ψ' f ∈ under v) (q : ∀ q ∈ Q, ∀ x, ‖v x (ψ q)‖ ≤ ‖((n * ℓ ^ (F.a + A) : ℕ) : Cl)‖)
    (h : ∀ f x, ‖v x (ψ' f - ψ f)‖ ≤ ‖((n * ℓ ^ (F.a + A) : ℕ) : Cl)‖) (l : M ≤ A * k) (l' : k ≤ m) (r : F.ν × (ι →₀ ℕ)) :
    ∃ b : F.ν × (ι →₀ ℕ) → R, ∀ x, (∀ s, ‖v x (b s)‖ ≤ 1 / pw F.c) ∧ ∀ S : Finset (ι →₀ ℕ), (∀ J ∉ S, ∃ j, r.2 j + k < J j) → ∀ f, map ψ' f = map ψ f →
      ‖v x (ψ (F.jet m M r f)) - ∑ s ∈ univ ×ˢ S, v x (b s) * v x (ψ' (F.jet m M s f))‖ ≤ pw (M - F.c) := by
  have div (n : ℕ) (f x) : v x ((n : ℚ)⁻¹ • f) = v x f / n := by simp [map_rat_smul, Rat.smul_def, inv_mul_eq_div]
  have z : ℓ ≠ 0 := NeZero.ne _
  have dv (f : under v) (h : ∀ x, ‖v x f.1‖ ≤ ‖((n * ℓ ^ (F.a + A) : ℕ) : Cl)‖) : (n * ℓ ^ (F.a + A) : under v) ∣ f := by
    rw [← Nat.cast_pow, ← Nat.cast_mul]
    have z := mul_ne_zero n₀ (pow_ne_zero (F.a + A) z)
    generalize n * _ = n at h z
    refine ⟨⟨(n : ℚ)⁻¹ • f.1, fun x => by rw [div, norm_div]; exact div_le_one_of_le₀ (h x) (norm_nonneg _)⟩, Subtype.ext ?_⟩
    change f.1 = n * (n : ℚ)⁻¹ • f.1
    rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (mod_cast z)]
  have o : (ℓ : under v) ^ M ∣ (ℓ ^ (F.a + A)) ^ k := by rw [← pow_mul]; exact pow_dvd_pow _ (by nlinarith [Nat.zero_le (F.a * k)])
  obtain ⟨b, H⟩ := F.slow (ψ.codRestrict _ a) (ψ'.codRestrict _ a') (pow_dvd_pow _ (Nat.le_add_right _ A))
    (fun f m => dvd_of_mul_left_dvd (dv (ψ.codRestrict _ a f) (q f m))) (fun f => dv (ψ'.codRestrict _ a' f - ψ.codRestrict _ a f) (h f)) (o.trans (pow_dvd_pow _ l')) o r
  refine ⟨fun s => ((ℓ ^ F.c : ℕ) : ℚ)⁻¹ • (b s).1, fun x => ?_⟩
  simp only [div]; push_cast
  refine ⟨fun s => ?_, fun S far f e => ?_⟩
  · rw [norm_div, norm_p_pow]; exact div_le_div_of_nonneg_right ((b s).2 x) (zero_lt_negPower _).le
  obtain ⟨g, E⟩ := H S far f (map_injective (under v).subtype Subtype.val_injective (by rw [MvPolynomial.map_map, MvPolynomial.map_map]; exact e))
  replace E := congrArg ((v x).comp (under v).subtype) E
  simp only [map_sub, map_mul, map_sum, map_pow, map_natCast] at E
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [sub_div' (by simp [z]), norm_div, norm_p_pow, negPower_sub_eq_div, mul_comm]
  exact div_le_div_of_nonneg_right ((congrArg norm E).trans_le ((norm_mul_le_of_le (norm_p_pow M).le (g.2 x)).trans (mul_one _).le)) (zero_lt_negPower _).le

theorem slow_near [Fintype α] (n₀ : n ≠ 0) (hW : ∀ o ∈ W, (∀ a, ‖o a‖ ≤ 1) ∧ ∀ q ∈ Q, aeval o q = 0) (A : ℕ) :
    ∃ r > (0 : ℝ), ∀ {m M k : ℕ}, M ≤ A * k → k ≤ m → ∀ u : F.ν × (ι →₀ ℕ), ∃ b : F.ν × (ι →₀ ℕ) → MvPolynomial (α ⊕ α) Cl,
      (∀ s d, (b s).coeff d ∈ 𝕜) ∧ ∀ o ∈ W, ∀ w w' : α → Cl, ‖w - o‖ ≤ r → ‖w' - o‖ ≤ r → (∀ s, ‖eval (Sum.elim w w') (b s)‖ ≤ 1 / pw F.c) ∧
        ∀ S : Finset (ι →₀ ℕ), (∀ J ∉ S, ∃ j, u.2 j + k < J j) → ∀ f : MvPolynomial ι 𝕜.int,
          ‖aeval w (F.jet m M u (map C f)) - ∑ s ∈ univ ×ˢ S, eval (Sum.elim w w') (b s) * aeval w' (F.jet m M s (map C f))‖ ≤ pw (M - F.c) := by
  set r := ‖((n * ℓ ^ (F.a + A) : ℕ) : Cl)‖
  refine ⟨r, norm_pos_iff.2 (Nat.cast_ne_zero.2 (mul_ne_zero n₀ (NeZero.ne _))), fun l l' u => ?_⟩
  have int {o w} (m : o ∈ W) (h : ‖w - o‖ ≤ r) (a) : ‖w a‖ ≤ 1 := by
    simpa using add_le (((norm_le_pi_norm _ a).trans h).trans (IsUltrametricDist.norm_natCast_le_one ..)) ((hW o m).1 a)
  have near {o w} (m : o ∈ W) (h : ‖w - o‖ ≤ r) := aeval_sub_le (𝕜 := 𝕜) (int m h) (hW o m).1 (norm_nonneg _) fun a => (norm_le_pi_norm _ a).trans h
  let Ω := {x : (α → Cl) × (α → Cl) // ∃ o ∈ W, ‖x.1 - o‖ ≤ r ∧ ‖x.2 - o‖ ≤ r}
  obtain ⟨j, hj⟩ : ∃ j : 𝕜.int →+* 𝕜.field, ∀ c, (j c : Cl) = algebraMap _ _ c := ⟨𝕜.int.subtype.codRestrict _ (·.2.1), fun _ => rfl⟩
  obtain ⟨ψ, ev, same⟩ : ∃ ψ : (α → α ⊕ α) → MvPolynomial α 𝕜.int →+* MvPolynomial (α ⊕ α) 𝕜.field,
      (∀ s (w : _ → Cl) f, (eval w).comp (map (algebraMap 𝕜.field Cl)) (ψ s f) = aeval (w ∘ s) f) ∧ (ψ .inr).comp C = (ψ .inl).comp C :=
    ⟨fun s => (rename s).toRingHom.comp (map j), fun s w f => by
      induction f using MvPolynomial.induction_on with
      | C c => simp [hj]
      | add _ _ a b => simp only [map_add, a, b]
      | mul_X _ _ a => simp only [map_mul, a]; simp, RingHom.ext (by simp)⟩
  obtain ⟨b, h⟩ := F.slow_under (fun x : Ω => (eval (Sum.elim x.1.1 x.1.2)).comp (map (algebraMap 𝕜.field Cl))) (ψ .inl) (ψ .inr) n₀ (A := A)
    (fun f ⟨_, _, m, a, _⟩ => by rw [ev]; exact aeval_le (int m a) f) (fun f ⟨_, _, m, _, b⟩ => by rw [ev]; exact aeval_le (int m b) f)
    (fun q z ⟨_, o, m, a, _⟩ => by rw [ev, ← sub_zero (aeval _ q), ← (hW o m).2 q z]; exact near m a q)
    (fun f ⟨_, o, m, a, b⟩ => by rw [map_sub, ev, ev, ← sub_sub_sub_cancel_right _ _ (aeval o f)]; exact sub_le (near m b f) (near m a f)) l l' u
  refine ⟨fun s => map (algebraMap _ Cl) (b s), fun _ _ => by rw [coeff_map]; exact Subtype.prop _, fun o m w w' a a' => ?_⟩
  specialize h ⟨(w, w'), o, m, a, a'⟩
  simp only [ev] at h
  simp only [RingHom.comp_apply, Sum.elim_comp_inl, Sum.elim_comp_inr] at h
  exact ⟨h.1, fun S far f => h.2 S far _ (by rw [MvPolynomial.map_map, MvPolynomial.map_map, same])⟩

variable (e) (ω : ℝ) (H L : ℕ) (f : ∀ i, κ i → MvPolynomial ι 𝕜.int)

def idx (i : σ) : Finset (F.ν × (ι →₀ ℕ)) := univ ×ˢ rows e (ω * σ.N i)

def mat : PolyMat σ α (fun i => Fin (F.idx e ω i).card) κ := fun i u v =>
  map (algebraMap 𝕜.int Cl) (F.jet (σ.N i / H + 1) (L * σ.N i) ((F.idx e ω i).equivFin.symm u) (map C (f i v)))

variable {e ω H L f}

theorem eval_mat (w i u v) : (F.mat e ω H L f).eval w i u v =
    aeval w (F.jet (σ.N i / H + 1) (L * σ.N i) ((F.idx e ω i).equivFin.symm u) (map C (f i v))) := eval_map ..

theorem isInt_mat : (F.mat e ω H L f).IsInt := ⟨𝕜, fun _ _ _ _ => by rw [mat, coeff_map]; exact Subtype.prop _⟩

variable [∀ i, Fintype (κ i)] (p : ∀ j, 0 < e j) (many : ∃ C : ℝ, ∀ᶠ i in σ.𝒰, (σ.N i : ℝ) ^ card ι ≤ C * card (κ i))
include p many

theorem card_idx : ∃ c : ℝ, ∀ᶠ i in σ.𝒰, (F.idx e ω i).card ≤ c * card (κ i) := by
  obtain ⟨C, many⟩ := many
  obtain ⟨c, h⟩ := card_rows p ω
  refine ⟨card F.ν * c * C, many.mono fun i l => ?_⟩
  grw [idx, Finset.card_product, h]; push_cast; grw [l]; simp [mul_assoc]

theorem slowOn_mat [Fintype α] (n₀ : n ≠ 0) (H₀ : 0 < H) {K} (l : K + 1 ≤ (L : ℝ)) (hW : ∀ o ∈ W, (∀ a, ‖o a‖ ≤ 1) ∧ ∀ q ∈ Q, aeval o q = 0) :
    (F.mat e ω H L f).SlowOn W K := by
  intro ε pos
  obtain ⟨C, many⟩ := many
  obtain ⟨c, shell⟩ := card_shell p ω
  obtain ⟨G, HG, big⟩ := ((eventually_ge_atTop H).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (card F.ν * c * 2 * C / ε))).exists
  obtain ⟨r, r₀, h⟩ := F.slow_near n₀ hW (L * G)
  choose b coef h using fun i : σ => h ((Nat.mul_le_mul_left L (Nat.lt_mul_div_succ (σ.N i) (H₀.trans_le HG)).le).trans (mul_assoc ..).ge)
    (Nat.add_le_add_right (Nat.div_le_div_left HG H₀) 1)
  let I (i : σ) (u) := ((F.idx e ω i).equivFin.symm u).1
  refine ⟨r, r₀, fun i u v => b i (I i u) (I i v), 𝕜, 1 / pw F.c, fun i u v => coef i _ _, ?_⟩
  filter_upwards [many, σ.tendsto_N.eventually_ge_atTop G, σ.tendsto_N.eventually_ge_atTop F.c] with i many GN cN
  specialize shell (σ.N i) (σ.N i / G + 1)
  have kG : (σ.N i / G + 1) * G ≤ 2 * σ.N i := by linarith [Nat.div_mul_le_self (σ.N i) G]
  specialize h i
  generalize σ.N i / G + 1 = k at shell kG h
  set S : Finset _ := {J ∈ rows e (ω * σ.N i) | ω * σ.N i ≤ wt e J + (∑ j, e j) * k}
  classical
  refine ⟨univ.filter fun u => (I i u).2 ∈ S, ?_, fun o m w w' a a' => ?_⟩
  · have a : (univ.filter fun u => (I i u).2 ∈ S).card ≤ ((univ : Finset F.ν) ×ˢ S).card := Finset.card_le_card_of_injOn (I i) (fun _ m => by simpa using m)
      (Subtype.val_injective.comp (Equiv.injective _)).injOn
    have b : (S.card * G : ℝ) ≤ c * 2 * σ.N i ^ card ι := mod_cast Nat.le_of_mul_le_mul_right (c := σ.N i)
      (by grw [mul_right_comm, shell, mul_assoc _ k, kG]; linarith) (by omega)
    refine le_of_mul_le_mul_right (a := (G : ℝ)) ?_ (mod_cast H₀.trans_le HG)
    grw [a, Finset.card_product, Nat.cast_mul, mul_assoc, b, many, mul_right_comm ε, ← (div_le_iff₀' pos).1 big, Finset.card_univ]; linarith
  replace h (u) := h (I i u) o m w w' a a'
  simp only [eval_mat]
  refine ⟨fun u v => (h u).1 _, fun u z v => ?_⟩
  have := (h u).2 (rows e (ω * σ.N i)) (fun J o => by
    contrapose! z
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨(Finset.mem_product.1 ((F.idx e ω i).equivFin.symm u).2).2, ?_⟩⟩
    grw [not_lt.1 (mt (mem_rows p).2 o), wt, wt, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (mod_cast z j) (p j).le) (f i v)
  rw [← idx, ← Finset.sum_coe_sort, ← (F.idx e ω i).equivFin.symm.sum_comp] at this
  refine this.trans ?_
  rw [small_eq, negPower_le_negPower_iff, Nat.cast_mul]
  grw [← l, cN]; linarith

end Family
end SteinbergForms.Local.Residue
