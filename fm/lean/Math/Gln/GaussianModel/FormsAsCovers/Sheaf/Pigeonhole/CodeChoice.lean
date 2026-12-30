import Gln.GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.BlockMatching

noncomputable section

namespace FormsAsCovers.Sheaf.Pigeon.Points

open GaussianFoundations GaussianFoundations.Laurent Maass Lin.Sub Grand Grand.Transport Finset
open Grand.Variety (Consts excess IsGeneric Ray)
open scoped Polynomial Pointwise

attribute [local irreducible] spread

variable {K F β : Type} [OpField K] [OpField F] [Consts K F] [Fintype β] {N W U : Set F} {n m z D D' R e : ℕ} {μ δ ε θ η : ℝ} (P : Points K F)

theorem exists_points (f : W.Finite) (one : 1 ∈ W) (hμ : 0 < μ) (hε : 0 < ε) (l : ε * μ ≤ n) (rich : 1 - ε ≤ excess K μ W ∅) :
    ∃ B : Finset (Fin n), ε * μ ≤ #B ∧ (1 - 3 * ε) * #B ≤ rankAt (fun f (k : Fin n) => toOp P.Ω (P.p k f)) W B := by
  have pos := mul_pos hε hμ
  obtain c | c := le_or_gt (ε * μ) 1
  · obtain ⟨v⟩ : Nonempty (Fin n) := ⟨0, Nat.cast_pos.1 (pos.trans_le l)⟩
    refine ⟨{v}, by simpa, le_trans (by simpa using hε.le) (rk_mono (a := ⊤) fun x _ => Lin.Sub.mem_map.2 ⟨_,
      mem_spread one (Lin.Sub.mem_map.2 ⟨fun _ => x ⟨v, by simp⟩, trivial, rfl⟩), funext fun w => ?_⟩)⟩
    simpa using! congrArg x (Subsingleton.elim ..)
  obtain ⟨B, -, e⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := ⌈ε * μ⌉₊) (by simpa)
  have lo : ε * μ ≤ #B := e ▸ Nat.le_ceil _
  have hi : #B < ε * μ + 1 := e ▸ Nat.ceil_lt_add_one pos.le
  refine ⟨B, lo, (le_div_iff₀ (pos.trans_le lo)).1 ?_⟩
  have a : _ ≤ rankAt (fun f (k : Fin n) => toOp P.Ω (P.p k f)) W B / _ + rankAt (fun f (k : Fin n) => toOp P.Ω (P.p k f)) W B / _ :=
    (P.even n).rich f (card_pos.1 (Nat.cast_pos.1 (pos.trans_le lo))) hμ
  have b : rankAt (fun f (k : Fin n) => toOp P.Ω (P.p k f)) W B ≤ #B := (rk_mono le_top).trans (by simp)
  linarith [(div_le_iff₀ hμ (a := 2 * ε)).2 (b.trans (by linarith))]

theorem sum_nonneg_of_card {α : Type} {f : α → ℝ} {b : ℕ} (p : 0 < b) (h : ∀ B : Finset α, #B = b → 0 ≤ ∑ a ∈ B, f a) (l : b ≤ n) :
    ∀ B : Finset α, #B = n → 0 ≤ ∑ a ∈ B, f a := by
  classical
  induction n, l using Nat.le_induction with
  | base => exact h
  | succ n l ih =>
    intro B e
    obtain ⟨A, sub, c⟩ := exists_subset_card_eq (s := B) (n := n) (by omega)
    obtain ⟨a, m, k⟩ := exists_le_of_sum_le (f := fun _ => 0) (g := f) (s := A) (card_pos.1 (by omega)) (by simpa using ih A c)
    rw [← add_sum_erase _ _ (sub m)]; exact add_nonneg k (ih _ (by simp [sub m, e]))

def Dense {L : Lin} [Tensor L] {α : Type} [Fintype α] (θ ζ : ℝ) (C : L.Sub (Fin n × α)) : Prop := ∃ (b : ℕ) (Γ : Finset α), 0 < b ∧ b ≤ n ∧ Γ.Nonempty ∧
  ∀ B : Finset (Fin n), #B = b → θ * b * #Γ + ζ ≤ rk (C.map (.pull (Subtype.val : (B ×ˢ Γ : Finset _) → _)))

section
variable {L : Lin} [Tensor L] {α : Type} [Fintype α] {ζ : ℝ} {C C' : L.Sub (Fin n × α)}

theorem Dense.mono (h : Dense θ ζ C) (l : C ≤ C') : Dense θ ζ C' :=
  let ⟨b, Γ, p, q, r, h⟩ := h; ⟨b, Γ, p, q, r, fun B e => (h B e).trans (rk_mono (Lin.Sub.map_mono _ l))⟩

theorem Dense.exists_line (h : Dense θ ζ C) {f : Fin n × α → ℝ} (k : ∀ B : Finset _, rk (C.map (.pull (Subtype.val : B → _))) ≤ ∑ v ∈ B, f v + ζ) :
    ∃ y, θ * n ≤ ∑ v, f (v, y) := by
  obtain ⟨b, Γ, p, q, r, h⟩ := h
  have := sum_nonneg_of_card (f := fun v => ∑ y ∈ Γ, f (v, y) - θ * #Γ) p (fun B e => by
    have := (h B e).trans (k _)
    rw [sum_product] at this
    rw [sum_sub_distrib, sum_const, e, nsmul_eq_mul]; linarith) q univ (by simp)
  rw [sum_sub_distrib, sum_comm] at this
  exact (exists_le_of_sum_le r (f := fun _ => θ * n) (g := fun y => ∑ v, f (v, y)) (by simp at this ⊢; linarith)).imp fun _ => And.right
end

theorem dense_code (f : W.Finite) {A : Finset (Fin n)} {ζ θ' : ℝ} (p : 0 < #A) (q : 0 < D) (l : D ≤ z)
    (h : θ' * #A ≤ rankAt (fun f (k : Fin n) => toOp P.Ω (P.p k f)) W A) (big : θ * #A * D + ζ ≤ θ' * #A * D) : Dense θ ζ (P.code n z W D) := by
  classical
  obtain ⟨Γ, -, e⟩ := exists_subset_card_eq (s := (univ : Finset (Fin z))) (n := D) (by simpa)
  let V := f.toFinset.image fun f (k : Fin n) => toOp P.Ω (P.p k f)
  have c : #(Fintype.piFinset fun _ : Fin 1 => Γ) = D := by simpa
  refine ⟨#A, Fintype.piFinset fun _ => Γ, p, by simpa using card_le_univ A, card_pos.1 (by omega), fun B same => ?_⟩
  replace h : _ ≤ rankAt (fun f (k : Fin n) => toOp P.Ω (P.p k f)) W B := h.trans ((P.even n).even f same).ge
  rw [Code.rankAt_eq (V := V) (by simp [V])] at h
  refine le_trans ?_ ((Code.rankAt_withPowers (D := D) (V := V) fun _ => by omega).trans (Code.rankAt_eq (fun u => ?_) _).ge)
  · rw [c]; exact big.trans (by gcongr)
  simp only [Code.mem_withPowers, V, mem_image, Set.Finite.mem_toFinset, exists_exists_and_eq_and]
  exact ⟨fun ⟨a, p, w, q, e⟩ => ⟨(a, w), ⟨p, q⟩, e⟩, fun ⟨a, p, e⟩ => ⟨a.1, p.1, a.2, p.2, e⟩⟩

variable (R ε U D) in
def Matched (Z : ℕ) (d : β → F[X]) : Prop := ∃ T z Λ σ, Near (.id _) R Z ε 0 T z (fun i => (d i).map P.ρ.toRingHom) (P.i ∘ Λ) σ ∧ (Λ ⫫ fun i k => (d i).coeff k) ∧
  ∀ b, (σ b).natDegree ≤ D ∧ ∀ k, ∃ x, P.Comb U x ((σ b).coeff k)

variable {P} {d : β → F[X]} {Z Z' R' : ℕ}

theorem Comb.mono {x y} (h : P.Comb W x y) (l : W ⊆ U) : P.Comb U x y := by
  induction h with
  | zero => exact .zero
  | add _ _ a b => exact a.add b
  | term a m => exact .term a (l m)

theorem Matched.mono (h : P.Matched W D R ε Z d) (l : W ⊆ U) (p : D ≤ D') (q : R ≤ R') : P.Matched U D' R' ε Z d :=
  let ⟨T, z, Λ, σ, M, o, h⟩ := h
  ⟨T, z, Λ, σ, { M with index := ⟨M.index.1, fun b => (M.index.2.1 b).trans (Icc_subset_Icc_right q), M.index.2.2⟩ }, o,
    fun b => ⟨(h b).1.trans p, fun k => ((h b).2 k).imp fun _ c => c.mono l⟩⟩

theorem matched_of_code {V : Set F} (h : Transport.Pigeon (onGrid (s := 1) (fun v : Fin n => ((toOp P.Ω).comp (P.p v)).toRingHom) z) (V ×ˢ {w | ∀ i, w i ≤ D'})
    (fun _ : Unit => Option β) R η) (fV : V.Finite) (fW : W.Finite) (fN : N.Finite) (sep : Transport.Sep V (N ∪ W)) (mem : ∀ (i : Option β) k, (i.elim 1 d).coeff k ∈ N)
    (sharp : P.Sharp (Option β) U n ε) (sub : N * W ⊆ U) (inv : exc (P.code n z (V * W) (D' + D)) (P.code n z W D) ≤ δ) (pos : 0 < η)
    (big : Dense (1 - ε / 2) (4 * δ + 2 * η * (n * z)) (P.code n z W D)) : P.Matched W D R ε z d := by
  obtain ⟨T, cT, new, old⟩ := sep.exists_sites fV (fN.union fW)
  obtain ⟨S, cS, on, -⟩ := sep.symm.exists_sites (fN.union fW) fV
  have lies {t} (m : t ∈ N ∪ W) v : Lies (S \ T) (P.p v t) := (P.p v).lies_iff.2 ((on t m).inter (old t m))
  have grid {A : Set Site} {g : F × (Fin 1 → ℕ)} {v : Fin n × (Fin 1 → Fin z)} (l : Lies A (P.p v.1 g.1)) :
      Lies A (onGrid (fun v : Fin n => ((toOp P.Ω).comp (P.p v)).toRingHom) z g v) :=
    onGrid_eq (P := P) g v ▸ (toOp P.Ω).lies_iff.2 ((lying P.Ω A).mul_mem l (pow_mem (natCast_mem ..) _))
  obtain ⟨w, x, ok, le, large, rank⟩ := exists_words h (f := fun i v => (i.elim 1 d).map (P.p v.1).toRingHom) (C := P.code n z W D) (·.2 0) (by simp) cS cT
    (fun g m v => grid ((P.p _).lies_iff.2 (new _ m.1))) (on_spread (fun g m v => grid (lies (.inr m.1) _)) (by unfold consts; in_class))
    (fun i v k => by rw [Polynomial.coeff_map]; exact lies (.inl (mem i k)) _) ((excess_mono₃ (spread_code fW) le_rfl).trans inv) pos
  obtain ⟨y, large⟩ := big.exists_line (f := (‖x false ·‖)) fun B => (large B).trans (by simp)
  choose σ u deg coeff comb val using fun b => exists_polynomial fW (ok b).2
  refine ⟨w.T, y 0, w.Λ, σ, ⟨⟨w.disjoint, w.subset, (y 0).2⟩, fun b => norm_le_zero_iff.2 ?_, fun b i k => norm_le_zero_iff.2 (sub_eq_zero.2 ?_),
    fun b => sub_nonpos.2 ?_, fun ⟨c, l⟩ => sub_nonpos.2 ?_⟩,
    Lies.apart (lies_pi.2 fun b => (ok b).1) (lies_pi.2 fun i => lies_pi.2 fun k => on _ (.inl (mem (some i) k))) disjoint_compl_left, fun b => ⟨deg b, coeff b⟩⟩
  · exact (Polynomial.aeval_algHom_apply P.i.toRingHom.toIntAlgHom ..).trans (by rw [w.root, map_zero])
  · rw [Polynomial.coeff_map]; exact (Lies.apart (P.i.lies_iff.2 (ok b).1) (P.ρ.lies_iff.2 (on _ (.inl (mem i k)))) disjoint_compl_left).commute
  · exact sharp.lower ((comb b _).mono ((Set.subset_mul_right _ (by simpa using mem none 0)).trans sub))
      (large.trans (sum_le_sum fun v _ => (le b _).trans (congrArg norm (val b (v, y))).ge))
  refine le_trans (le_of_eq ?_) (sharp.upper (fun b i => ((comb b c).eval (mem i) (fun t m => on t (.inr m))
    ((lying P.Ω Sᶜ).mul_mem (ok b).1 (natCast_mem _ c))).mono sub) fun v k => ?_)
  · congr 1; ext b (_ | i) <;> simp
  simpa only [← val] using rank (⟨v, k⟩, fun _ => ⟨c, l⟩)

theorem matched_of_factors {V : Fin m → Set F} (h : ∀ j, Transport.Pigeon (onGrid (s := 1) (fun v : Fin n => ((toOp P.Ω).comp (P.p v)).toRingHom) z)
    (V j ×ˢ {w | ∀ i, w i ≤ D'}) (fun _ : Unit => Option β) R η) (pos : 0 < m) (fU : U.Finite) (fN : N.Finite) (one : ∀ j, 1 ∈ V j) (oW : 1 ∈ W)
    (vv : Pairwise fun i j => Transport.Sep (V i) (V j)) (vw : ∀ j, Transport.Sep (V j) W) (sep : Transport.Sep U N) (tot : (List.ofFn V).prod * W ⊆ U)
    (mem : ∀ (i : Option β) k, (i.elim 1 d).coeff k ∈ N) (sharp : P.Sharp (Option β) (N * U) n ε) (many : n * z ≤ m * δ) (hη : 0 < η)
    (big : Dense (1 - ε / 2) (4 * δ + 2 * η * (n * z)) (P.code n z W D)) : P.Matched U (D + m * D') R ε z d := by
  let Q (j : ℕ) : Set F := ((List.ofFn V).drop j).prod * W
  let e (j : ℕ) := D + (m - j) * D'
  have ones := (List.forall_mem_ofFn_iff (P := fun N : Set _ => 1 ∈ N)).2 one
  have lo j : W ⊆ Q j := Set.subset_mul_right _ (subset_list_prod fun N m => ones N (List.mem_of_mem_drop m)).1
  have hi j : Q j ⊆ U := (Set.mul_subset_mul_right <| by
    rw [← List.prod_take_mul_prod_drop (List.ofFn V) j]
    exact Set.subset_mul_right _ (subset_list_prod fun N m => ones N (List.mem_of_mem_take m)).1).trans tot
  obtain ⟨j, step⟩ := exists_small_step (δ := δ) (fun j => rk (P.code n z (Q j) (e j))) pos
    ((sub_le_self _ (rk_nonneg _)).trans ((rk_mono le_top).trans (by simpa using many)))
  have eQ : Q j = V j * Q (j + 1) := by simp only [Q]; rw [List.drop_eq_getElem_cons (by simp), List.prod_cons, mul_assoc, List.getElem_ofFn]
  have ee : e j = D' + e (j + 1) := by simp only [e]; rw [show m - j = m - (j + 1) + 1 by omega]; ring
  have v : V j ⊆ U := (Set.subset_mul_left _ (lo _ oW)).trans (eQ ▸ hi j)
  have mono {A A' a a'} (p : A ⊆ A') (q : a ≤ a') : P.code n z A a ≤ P.code n z A' a' := spread_mono (Set.prod_mono p fun _ h i => (h i).trans q) le_rfl
  refine (matched_of_code (W := Q (j + 1)) (D := e (j + 1)) (δ := δ) (h j) (fU.subset v) (fU.subset (hi _)) fN (fun a m b => Or.rec (sep a (v m) b) (sep_mul (sep_prod fun N m => ?_) (vw j) a m b))
    mem sharp (Set.mul_subset_mul_left (hi _)) ?_ hη (big.mono (mono (lo _) le_self_add))).mono (hi _) (by simp only [e]; gcongr; omega) le_rfl
  · rwa [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, inf_eq_right.2 (mono (Set.subset_mul_right _ (one j)) le_add_self), ← eQ, ← ee]
  obtain ⟨k, l, rfl⟩ := List.mem_drop_iff_getElem.1 m
  rw [List.getElem_ofFn]; exact vv (Fin.ne_of_val_ne (by simp; omega))

theorem exists_matched (k : ℝ) {C : ℝ} (e Z : ℕ) (β : Type) [Fintype β] (hC : 0 < C) (hε : 0 < ε) (le : ε ≤ 1) : ∃ R : ℕ, ∀ J ≥ R, ∃ z ≥ Z * J,
    ∀ {K F : Type} [OpField K] [OpField F] [Consts K F] {P : Points K F} {μ δ : ℝ} (r : Ray K F e μ δ) {n : ℕ} {N : Set F} {d : β → F[X]},
      RamanujanBound.HardWith (lin K) k → 0 < μ → δ ≤ ε / 8 → μ ≤ n → n ≤ C * μ → excess K n r.prod ∅ ≤ 1 / 4 → N.Finite → Transport.Sep r.prod N →
      (∀ (i : Option β) k, (i.elim 1 d).coeff k ∈ N) → P.Sharp (Option β) (N * r.prod) n ε → P.Matched r.prod ⌊ε * J⌋₊ R ε z d := by
  obtain ⟨q, hq⟩ := exists_nat_gt (4 * Z / ε + 4)
  have q4 : (4 : ℝ) ≤ q := le_trans (le_add_of_nonneg_left (by positivity)) hq.le
  replace hq : 4 * Z ≤ q * ε := (div_le_iff₀ hε).1 (by linarith)
  obtain ⟨m, hm⟩ := exists_nat_gt (384 * C * q / ε ^ 2)
  have m0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  rw [div_lt_iff₀ (by positivity)] at hm
  have m1 : 0 < m := mod_cast m0
  have q1 : 4 ≤ q := mod_cast q4
  obtain ⟨R, grids⟩ := Grids.out k C e 1 (q * m) m (fun _ : Unit => Option β) (η := 1 / m) (le_mul_of_le_of_one_le q1 m1) (by positivity)
  obtain ⟨J₀, hJ⟩ := exists_nat_ge (2 * m / ε)
  refine ⟨R + J₀, fun J big => ?_⟩
  obtain ⟨D, d₁, d₂⟩ : ∃ D : ℕ, (D + 1) * (2 * m) ≤ ε * J ∧ ε * J ≤ (D + 2) * (2 * m) := by
    have l : 1 ≤ ε * J / (2 * m) := (one_le_div (by positivity)).2 ((div_le_iff₀' hε).1 (hJ.trans (mod_cast by omega)))
    exact ⟨⌊ε * J / (2 * m) - 1⌋₊, (le_div_iff₀ (by positivity)).1 (by linarith [Nat.floor_le (sub_nonneg.2 l)]),
      (div_le_iff₀ (by positivity)).1 (by linarith [Nat.lt_floor_add_one (ε * J / (2 * m) - 1)])⟩
  refine ⟨q * m * (D + 1), Nat.cast_le (α := ℝ) |>.1 ?_, fun {K F} _ _ _ P μ δ r n N d hard hμ hδ lo hi few fN sep mem sharp => ?_⟩
  · push_cast
    linarith [mul_le_mul_of_nonneg_right hq J.cast_nonneg, mul_le_mul_of_nonneg_left d₂ q.cast_nonneg, show (0 : ℝ) ≤ q * m * D by positivity]
  have n0 := hμ.trans_le lo
  obtain ⟨V, one, vv, vw, tot, pig⟩ := grids _ r D (hard.map P.j.toLin.toEmb) (P.even n) (mod_cast n0) hμ hi (by linarith)
    ((P.rankAt_eq (finite_ray r) _).trans_le (P.generic.rankAt_le.trans (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left few n0.le)))
  obtain ⟨B, size, rank⟩ := P.exists_points (n := n) (ε := ε / 8) (r.finite (0, 0)) (r.one_mem _) hμ (by positivity) (by clear * - le lo hμ; nlinarith)
    (by have := r.rich (l := 0) (k := 0) one_pos; simp only [mul_zero, pow_zero, div_one] at this; linarith)
  refine (matched_of_factors (δ := n * q * (D + 1)) (D := m * (D + 1)) pig m1 (finite_ray r) fN one (r.one_mem _) vv vw sep tot mem sharp (le_of_eq (by push_cast; ring))
    (by positivity) (P.dense_code (r.finite _) (Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) size)) (by positivity)
      (by gcongr; exact Nat.le_mul_of_pos_left _ (by omega)) rank ?_)).mono le_rfl (Nat.le_floor (by push_cast; linarith)) le_self_add
  push_cast
  have : 6 * n * q ≤ ε / 8 * #B * m := calc
    _ ≤ 6 * (C * μ) * q := by gcongr
    _ ≤ ε / 8 * (ε / 8 * μ) * m := by clear * - hm hμ; nlinarith
    _ ≤ _ := by gcongr
  rw [show 2 * (1 / (m : ℝ)) * (n * (q * m * (D + 1))) = 2 * n * q * (D + 1) by field_simp]
  linarith [mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ D + 1 by positivity)]

end FormsAsCovers.Sheaf.Pigeon.Points
