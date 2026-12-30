import Gln.GaussianModel.SteinbergForms.Sheets.Lines.Toric

noncomputable section
namespace SteinbergForms.Sheets.Lines
open GaussianFoundations Maass RankTwoForms Filter Topology SteinbergRankThree SteinbergRankThree.Bop
open Finset hiding val
open SteinbergRankThree.Half (Cl Coef)
open scoped Kronecker

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {k d q : ℕ} {ε δ : ℝ} {ζ : Cl} {T : Set Site}

variable (K) in
def aux (T : Set Site) : Subring (Bop K) where
  carrier := {a | ‖a‖ ≤ 1 ∧ a.On Tᶜ}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' a := ⟨by simpa using a.1, a.2.neg⟩
  add_mem' a b := ⟨Zeros.add_le a.1 b.1, a.2.add b.2⟩
  mul_mem' a b := ⟨Zeros.mul_le a.1 b.1, a.2.mul b.2⟩

section
omit [SteinbergRankThree.Datum]
variable {a b c : Bop K}

theorem rank_of_eq (h : a.rank ≤ ε) (e : b = a) : b.rank ≤ ε := e ▸ h
theorem rank_left (h : a.rank ≤ ε) (b) : (b * a).rank ≤ ε := (rank_mul_le_right ..).trans h
theorem rank_right (h : a.rank ≤ ε) (b) : (a * b).rank ≤ ε := (rank_mul_le_left ..).trans h
theorem rank_add (h : a.rank ≤ ε) (k : b.rank ≤ δ) : (a + b).rank ≤ ε + δ := (rank_add_le ..).trans (add_le_add h k)
theorem rank_sub (h : a.rank ≤ ε) (k : b.rank ≤ δ) : (a - b).rank ≤ ε + δ := (rank_sub_le ..).trans (add_le_add h k)
theorem rank_sum {α : Type} [Fintype α] {a : α → Bop K} (h : ∀ x, (a x).rank ≤ ε) : (∑ x, a x).rank ≤ Fintype.card α * ε :=
  (rank_sum_le ..).trans ((sum_le_sum fun x _ => h x).trans (by simp))

theorem rank_one_sub_comm (a b : Bop K) : (1 - a * b).rank ≤ (1 - b * a).rank := by
  have : (val (1 - b * a)).ker ≤ (val b).image (val (1 - a * b)).ker := fun x h =>
    have e : val b (val a x) = x := .symm (by simpa [sub_eq_zero] using h)
    Lin.Map.mem_image.2 ⟨_, by simp [e], e⟩
  unfold rank
  linarith [(rk_mono this).trans (Lin.Map.rk_image_le ..), (val (1 - b * a)).rk_ker_add_range, (val (1 - a * b)).rk_ker_add_range]

end

structure Matches (T : Set Site) (ε : ℝ) (u c l J : Bop K) : Prop where
  kills : (c * u * (1 - l)).rank ≤ ε
  left : ∃ w ∈ aux K T, (w * c * u - l).rank ≤ ε
  right : ∃ h ∈ aux K T, (J - c * h).rank ≤ ε

theorem Matches.conj {u c l J s t : Bop K} (h : Matches T ε u c l J) (m : s ∈ aux K T) (e : t * s = 1) : Matches T ε (u * t) c (s * l * t) J :=
  have e (x) : t * (s * x) = x := by rw [← mul_assoc, e, one_mul]
  let ⟨w, a, b⟩ := h.left
  ⟨rank_of_eq (rank_right h.kills t) (by noncomm_ring [e]), ⟨_, mul_mem m a, rank_of_eq (rank_right (rank_left b s) t) (by noncomm_ring)⟩, h.right⟩

theorem matches_of {U V J M N l : Bop K} (m : {U, V, J, N, l} ⊆ (aux K T : Set (Bop K))) (e : U * V = 1) (j : J * J = J) (jl : J * l = l)
    (jv : J * (V * J) = V * J) (a : (1 - M * N).rank ≤ ε) (b : (J * (M * (1 - l))).rank ≤ δ) : Matches T (ε + δ + δ) U (U * J * M * V) l J := by
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe] at m
  obtain ⟨mU, mV, mJ, mN, ml⟩ := m
  have r {a b c : Bop K} (e : a * b = c) (x) : a * (b * x) = c * x := by rw [← e, mul_assoc]
  have e' := mul_eq_one_comm.1 e
  have := (rank_nonneg _).trans a; have := (rank_nonneg _).trans b
  refine ⟨(rank_of_eq (rank_left b U) (by simp [mul_assoc, e'])).trans (by linarith), ⟨l * N * J * V, by apply_rules [mul_mem], ?_⟩,
    U * N * V * J, by apply_rules [mul_mem], (rank_of_eq (rank_right (rank_left a (U * J)) (V * J)) ?_).trans (by linarith)⟩
  · have := (rank_one_sub_comm (l * N * J + (1 - J)) (J * M * J + (1 - J))).trans (rank_of_eq (rank_add (rank_right (rank_left a J) J) (rank_right b (N * J)))
      (by noncomm_ring [r j, j, r jl]))
    rw [← rank_neg]
    exact rank_of_eq (rank_sub (rank_right this l) (rank_left b (l * N))) (by noncomm_ring [r j, j, jl, r e', e'])
  · noncomm_ring [r e', jv, r e]

variable [AdicField σ K] {ι : σ → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]

variable (K) in
structure Full (T : Set Site) (R : Chart ι) : Prop where
  off : Disjoint T R.sites
  one : ordMap K R (fun _ => 1) = 1

variable (K) in
theorem exists_full (h : σ.Poly fun i => Fintype.card (ι i)) (n : ∀ i, Nonempty (ι i)) (c : T.Countable) : ∃ R : Chart ι, Full K T R :=
  (exists_chart_one K h (.of_forall n) c).imp fun _ h => ⟨h.1, h.2⟩

namespace Full
variable {R R' : Chart ι} (h : Full K T R)

def op (𝕜 : Coef) : (∀ i, Matrix (ι i) (ι i) 𝕜.int) →+* Bop K :=
  have o (a : ∀ i, Matrix (ι i) (ι i) 𝕜.int) : Ordinary fun i => (a i).map 𝕜.int.subtype := .of_int 𝕜 fun i u v => (a i u v).2
  .mk' ⟨⟨fun a => ordOp K R fun i => (a i).map 𝕜.int.subtype, by simpa using ordOp_eq_one.2 h.one⟩, fun a b => by
    simp only [Pi.mul_apply, Matrix.map_mul]; exact ordOp_mul R (o a) (o b)⟩ fun a b => ordOp_add R (o a) (o b)

theorem op_apply (𝕜 a) : h.op 𝕜 a = ordOp K R fun i => (a i).map 𝕜.int.subtype := rfl

theorem op_mem (𝕜 a) : h.op 𝕜 a ∈ aux K T :=
  ⟨norm_ordOp_le_one R (C := 1) (.of_forall fun i u v => (a i u v).2.2), (on_ordOp ..).mono h.off.subset_compl_left⟩

include h in
theorem exists_conj (h' : Full K T R') (p : σ.Poly fun i => Fintype.card (ι i)) (c : T.Countable) :
    ∃ s ∈ aux K T, ∃ t ∈ aux K T, t * s = 1 ∧ ∀ a, s * ordOp K R a * t = ordOp K R' a := by
  obtain ⟨C, d, o⟩ := exists_chart_one K p (nonempty_of_chart_one h.one) (c.union (R.sites ∪ R'.sites).countable_toSet)
  rw [Set.disjoint_union_left, disjoint_coe, disjoint_union_left] at d
  obtain ⟨s, os, ns, es, hs⟩ := exists_swap_charts h.one o d.2.1
  obtain ⟨t, ot, nt, et, ht⟩ := exists_swap_charts o h'.one d.2.2.symm
  have ms : s ∈ aux K T := ⟨ns, os.mono (h.off.union_right d.1).subset_compl_left⟩
  have mt : t ∈ aux K T := ⟨nt, ot.mono (d.1.union_right h'.off).subset_compl_left⟩
  refine ⟨_, mul_mem mt ms, _, mul_mem ms mt, by rw [mul_assoc, ← mul_assoc t, et, one_mul, es], fun a => ?_⟩
  rw [mul_assoc t, hs, ← mul_assoc t, ht, mul_assoc, ← mul_assoc s, es, one_mul, mul_assoc, et, mul_one]

end Full

omit [SteinbergRankThree.Datum] in
theorem poly_block (β : ℝ) : σ.Poly (block β) :=
  .add (((Scale.Poly.const ⌈β⌉₊).mul .N).mono (.of_forall fun _ => Nat.floor_le_of_le (by push_cast; grw [← Nat.le_ceil]))) (.const 1)

namespace Shape
variable (S : Shape) {R : Chart (S.ToricModelIndex (σ := σ) k)}

theorem poly (k) : σ.Poly fun i => Fintype.card (S.ToricModelIndex k i) := by
  have := (Scale.Poly.const (σ := σ) (ℓ ^ k)).mul (poly_block S.β)
  simpa using ((Scale.Poly.const S.D).mul this).mul this

variable (K) in
def first (R : Chart (S.ToricModelIndex (σ := σ) k)) (s : ℕ) : Bop K := ordOp K R fun i => window Cl _ _ (s * S.len k i)

variable (K) in
def cut (q : ℕ) (R : Chart fun i : σ => Fin (S.D * q * block S.β i)) (s c : ℕ) : Bop K := ordOp K R fun i => cutMat Cl _ (s * q * block S.β i) c

theorem exists_matches {R' : Chart fun i : σ => Fin (S.D * q * block S.β i)} (cT : T.Countable) (f : Full K T R) (f' : Full K T R')
    (h : IsPrimitiveRoot ζ d) (e : d * q = ℓ ^ k) : ∃ u ∈ aux K T, ∃ v ∈ aux K T, u * v = 1 ∧
      ∀ s c, Matches T (61 / S.D) u (ordOp K R (S.toric k s c ζ)) (S.cut K q R' s c) (S.first K R s) := by
  obtain ⟨d0, q0⟩ := CanonicallyOrderedAdd.mul_pos.1 ((NeZero.pos _).trans_eq e.symm)
  obtain ⟨𝕜, m⟩ := exists_int (h.isOfFinOrder d0.ne').norm_eq_one.le
  lift ζ to 𝕜.int using m
  have cyc := isCyclic_nodes (IsPrimitiveRoot.coe_submonoidClass_iff.1 h) e
  have mul (s) (i : σ) : s * S.len k i = d * (s * q * block S.β i) := by rw [len, ← e]; ring
  let E (i : σ) : Fin (S.D * q * block S.β i) × Fin d × Fin (S.len k i) ≃ S.ToricModelIndex k i :=
    (Equiv.prodAssoc ..).symm.trans (.prodCongr (finProdFinEquiv.trans (finCongr (by rw [mul, mul_comm]))) (.refl _))
  obtain ⟨C, off, one⟩ := exists_full K (ι := fun i => Fin d × Fin (S.len k i))
    (by simpa using (Scale.Poly.const d).mul (.mul (.const _) (poly_block S.β))) (fun _ => ⟨⟨0, d0⟩, 0⟩) (cT.union R'.sites.countable_toSet)
  rw [Set.disjoint_union_left, disjoint_coe] at off
  obtain ⟨a, ma, b, mb, ba, conj⟩ := f.exists_conj (R' := (R'.tens C off.2).comap fun i => (E i).symm.toEmbedding)
    ⟨by simp [f'.off, off.1], chart_one_reindex (chart_one_tens f'.one one _) _⟩ (S.poly k) cT
  let U := f.op 𝕜 fun _ => mat 0 (nodes k ζ) _ _ 1
  let V := f.op 𝕜 fun _ => mat (nodes k ζ) 0 _ _ 1
  have prod {x y z} (h : ∀ i, x i * y i = z i) : f.op 𝕜 x * f.op 𝕜 y = f.op 𝕜 z := (map_mul ..).symm.trans (congrArg _ (funext h))
  have uv : U * V = 1 := (prod fun _ => mat_inverse ..).trans (map_one _)
  refine ⟨U * b, mul_mem (f.op_mem ..) mb, a * V, mul_mem ma (f.op_mem ..), by rw [mul_assoc, ← mul_assoc b, ba, one_mul, uv], fun s c => ?_⟩
  choose N thin using fun i : σ => cyc.exists_inverse (S.D * S.len k i) (S.len k i) c
  let J (i : σ) := window 𝕜.int (S.D * S.len k i) (S.len k i) (s * S.len k i)
  let M (i : σ) := mat (nodes k ζ) (nodes k ζ) (S.D * S.len k i) (S.len k i) (shear (.X ^ c)).toLinearMap
  let l (i : σ) := Matrix.reindex (E i) (E i) (cutMat 𝕜.int _ (s * q * block S.β i) c ⊗ₖ 1)
  have small (n : ℕ) (A) (h : ∀ᶠ i in σ.𝒰, Thin (n * S.len k i ^ 2) (A i)) : (f.op 𝕜 A).rank ≤ n / S.D :=
    Small.rank_le (A := fun i : σ => (A i).map 𝕜.int.subtype) (ε := n / S.D) (h.mono fun i t => ⟨inferInstance, _, t.map _, le_of_eq (by
      have := S.D_pos; simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; field_simp)⟩) R
  have inv := small 53 (1 - M * N) (((tendsto_nat_floor_atTop.comp (σ.tendsto_cast.const_mul_atTop S.β_pos)).eventually_ge_atTop S.D).mono fun i l =>
    (thin i).mono (by
      have a : d * S.D ≤ S.len k i := Nat.mul_le_mul (e ▸ Nat.le_mul_of_pos_right _ q0) (Nat.le_succ_of_le l)
      have b := (Nat.le_mul_of_pos_right _ S.D_pos).trans a
      generalize S.len k i = L at a b; nlinarith))
  have cut := small 4 (J * (M * (1 - l))) (.of_forall fun i => by
    have a : d * (q * block S.β i + 3) = S.len k i + 3 * d := by rw [len, ← e]; ring
    have b : d ≤ S.len k i := (e ▸ Nat.le_mul_of_pos_right _ q0).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have := cyc.thin_cut (E i) (mul ..) a.ge (fun _ => ⟨Nat.add_comm .., rfl⟩) (s * q * block S.β i) c
    rw [← mul, a] at this
    exact this.mono (by generalize S.len k i = L at b; nlinarith))
  simp only [map_sub, map_mul, map_one] at inv cut
  have := (matches_of (T := T) (by simp [Set.insert_subset_iff, U, V, f.op_mem]) uv (prod fun _ => by simp +contextual [J, window]) (prod fun i => ?_)
    (by rw [prod (x := fun _ => mat _ _ _ _ _) fun _ => rfl]; exact prod fun _ => window_mat ..) inv cut).conj ma ba
  · rw [prod (y := J) fun _ => rfl, prod (y := M) fun _ => rfl, prod (z := S.toric k s c ζ) fun _ => rfl, f.op_apply _ l, conj, f.op_apply _ J, f.op_apply _ (S.toric _ _ _ _)] at this
    have k (i) : (l i).map 𝕜.int.subtype = (cutMat Cl _ (s * q * block S.β i) c ⊗ₖ 1).submatrix (E i).symm (E i).symm := by
      rw [← map_cutMat 𝕜.int.subtype, ← Matrix.map_one 𝕜.int.subtype rfl rfl]; rfl
    simp only [map_toric, J, map_window, k] at this
    rwa [ordOp_reindex, ordOp_kronecker_one one _ (.of_int 𝕜 fun _ _ _ => by rw [← map_cutMat 𝕜.int.subtype]; exact Subtype.property _),
      ← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_add] at this
  ext1 u v
  obtain ⟨u, rfl⟩ := (E i).surjective u
  simp only [J, window, Matrix.diagonal_mul]
  split_ifs with h
  · rw [one_mul]
  have : s * q * block S.β i ≤ u.1 := by
    contrapose! h; rw [mul s]; change u.2.1 + d * u.1 < _; nlinarith [u.2.1.2]
  simp [l, cutMat_eq_zero this]

theorem exists_fill (f : Full K T R) {n s : ℕ} (l : S.D ≤ s * n) :
    ∃ g h : Fin n → Bop K, (∀ m, g m ∈ aux K T ∧ h m ∈ aux K T) ∧ ∑ m, g m * S.first K R s * h m = 1 := by
  have s0 : 0 < s := Nat.pos_of_mul_pos_right (S.D_pos.trans_le l)
  let r (i : σ) (u : S.ToricModelIndex k i) : S.ToricModelIndex k i := (⟨u.1 % (s * S.len k i), (Nat.mod_le ..).trans_lt u.1.2⟩, u.2)
  let t (i : σ) (u : S.ToricModelIndex k i) : Fin n := ⟨u.1 / (s * S.len k i), Nat.div_lt_of_lt_mul (u.1.2.trans_le (by rw [mul_right_comm]; gcongr))⟩
  have inj (i u v) : t i u = t i v ∧ r i u = r i v ↔ u = v := by simp [t, r, Prod.ext_iff, ← and_assoc, ← Nat.ext_div_mod_iff, Fin.val_inj]
  have lt (i u) : (r i u).1 < s * S.len k i := Nat.mod_lt _ (Nat.mul_pos s0 (NeZero.pos _))
  clear_value r t
  let g (m : Fin n) (i : σ) : Matrix _ _ (⊥ : Coef).int := .of fun u v => if t i u = m ∧ r i u = v then 1 else 0
  refine ⟨fun m => f.op ⊥ (g m), fun m => f.op ⊥ fun i => (g m i).transpose, fun _ => ⟨f.op_mem .., f.op_mem ..⟩, ?_⟩
  rw [show S.first K R s = f.op ⊥ fun i => window _ _ _ (s * S.len k i) by simp only [f.op_apply, map_window]; rfl]
  simp only [← map_mul]
  rw [← map_sum, ← map_one (f.op ⊥)]
  congr 1; ext1 i; ext1 u v
  simp only [Finset.sum_apply, Matrix.sum_apply, Pi.mul_apply, Matrix.mul_apply (M := _ * _), window, Matrix.mul_diagonal]
  rw [Fintype.sum_eq_single (t i u) fun _ n => by simp [g, n.symm], Fintype.sum_eq_single (r i u) fun _ n => by simp [g, n.symm]]
  simp [g, lt, inj, Matrix.one_apply, eq_comm]

end Shape
end SteinbergForms.Sheets.Lines
