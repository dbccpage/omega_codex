import Gln.GaussianModel.SteinbergForms.FactorTheorem.Forms.PoincareSeries

namespace SteinbergForms.Factor.Forms

open GaussianFoundations Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Lam Filter Topology MeasureTheory Matrix
open scoped NNReal

noncomputable section

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {S : Set Site}

variable (K) in
structure Shift (S : Set Site) (M : ℕ) where
  (t t' e : Bop K)
  Δ : ℝ → Bop K
  on_t : t.On S
  on_t' : t'.On S
  on_e : e.On S
  on_Δ (x : ℝ) : (Δ x).On S
  norm_t : ‖t‖ ≤ 1
  norm_t' : ‖t'‖ ≤ 1
  norm_e : ‖e‖ ≤ 1
  idem : e * e = e
  half : 1 / 2 ≤ e.rank
  back {k : ℕ} : k ≤ M → e * t ^ k * t' ^ k = e
  inv (x : ℝ) : Δ (-x) * Δ x = 1
  Δ_t (x : ℝ) : Δ x * t = dilate K x * t * Δ x
  Δ_e (x : ℝ) : Commute (Δ x) e

variable (K) in
theorem exists_shift {M : ℕ} (p : 0 < M) (c : S.Countable) : ∃ T : Set Site, T.Countable ∧ Disjoint S T ∧ Nonempty (Shift K T M) := by
  obtain ⟨R, d, one⟩ := exists_chart_one (K := K) (ι := fun _ : σ => Fin (2 * M)) (.const _) (.of_forall fun _ => ⟨0, by omega⟩) c
  replace one := ordOp_eq_one.2 one
  let h : Matrix (Fin (2 * M)) (Fin (2 * M)) Cl →+* Bop K :=
    ⟨⟨⟨fun a => ordOp K R fun _ => a, one⟩, fun _ _ => ordOp_mul _ (.const _) (.const _)⟩, ordOp_zero _, fun _ _ => ordOp_add _ (.const _) (.const _)⟩
  let t (k : ℕ) : Matrix (Fin (2 * M)) (Fin (2 * M)) Cl := .of fun u v => if v.1 = u + k then 1 else 0
  let e : Matrix (Fin (2 * M)) (Fin (2 * M)) Cl := diagonal fun u => if u.1 < M then 1 else 0
  have mul (k) (a : Matrix (Fin (2 * M)) (Fin (2 * M)) Cl) (u v : Fin (2 * M)) : (t k * a) u v = if l : u.1 + k < 2 * M then a ⟨_, l⟩ v else 0 := by
    rw [mul_apply]; split
    · rw [Finset.sum_eq_single ⟨_, ‹_›⟩] <;> simp +contextual [t, Fin.ext_iff]
    · exact Finset.sum_eq_zero fun w _ => by simp [t]; omega
  have pow (k) : t 1 ^ k = t k := by
    induction k with
    | zero => ext; simp [t, one_apply, Fin.ext_iff, eq_comm]
    | succ k ih => ext u v; rw [pow_succ', mul, ih]; simp only [t, of_apply]; grind
  let r (x : ℝ) (i : σ) := (ℓ : Cl) ^ expo (-x) i / (ℓ : Cl) ^ expo x i
  have scalar (x) : OrdScalar (r x) := by simpa only [r, div_eq_mul_inv, inv_pow] using (ordScalar_pow_exponent (σ := σ) ℓ (-x)).mul (ordScalar_pow_exponent (ℓ : Cl)⁻¹ x)
  have inv (x i) : r x i * r (-x) i = 1 := by have := ell_ne_zero; simp only [r, neg_neg]; field_simp
  let Δ (x i) : Matrix (Fin (2 * M)) (Fin (2 * M)) Cl := diagonal fun u => r (-x) i ^ u.1
  have ord (x) : Ordinary (Δ x) := by
    simpa only [smul_single, smul_eq_mul, mul_one, sum_single_eq_diagonal] using
      Ordinary.sum (s := .univ) fun (u : Fin (2 * M)) _ => (Ordinary.const (single u u 1)).smul ((scalar (-x)).pow u)
  have norm {a} (l : ∀ u v, ‖(a : Matrix _ _ Cl) u v‖ ≤ 1) : ‖h a‖ ≤ 1 := norm_ordOp_le_one _ (.of_forall fun _ => l)
  refine ⟨R.sites, R.sites.countable_toSet, d, ⟨h (t 1), h (t 1)ᵀ, h e, fun x => ordOp K R (Δ x), on_ordOp .., on_ordOp .., on_ordOp .., fun _ => on_ordOp ..,
    norm fun _ _ => ?_, norm fun _ _ => ?_, norm fun _ _ => ?_, ?_, ?_, fun l => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩⟩
  iterate 3 simp only [t, e, diagonal, transpose_apply, of_apply]; split_ifs <;> simp
  · rw [← map_mul]; simp +contextual [e]
  · have : e + (t M)ᵀ * e * t M = 1 := by
      ext u v
      rw [Matrix.add_apply, mul_apply, Finset.sum_eq_single ⟨u - M, by omega⟩]
      · simp only [e, mul_diagonal, t, transpose_apply, of_apply, diagonal_apply, one_apply, Fin.ext_iff]; split_ifs <;> first | omega | simp
      · simp [e, t, Fin.ext_iff]; omega
      · simp
    have := (congrArg (fun a => (h a).rank) this).ge
    rw [map_add, map_mul, map_mul, map_one, Bop.rank_one] at this
    linarith [Bop.rank_add_le (h e) (h (t M)ᵀ * h e * h (t M)), Bop.rank_mul_le_left (h (t M)ᵀ * h e) (h (t M)), Bop.rank_mul_le_right (h (t M)ᵀ) (h e)]
  · simp only [← map_pow, ← map_mul, ← transpose_pow, pow]
    congr 1; ext u v
    simp only [mul_assoc, e, diagonal_mul, mul]; simp only [t, transpose_apply, of_apply, diagonal_apply, Fin.ext_iff]; split_ifs <;> first | omega | simp
  · rw [← ordOp_mul _ (ord _) (ord _), ← one]; simp [Δ, ← mul_pow, inv]
  · change _ * ordOp K R _ = scalarOp K (r x) * ordOp K R _ * _
    rw [mul_assoc, ← ordOp_mul _ (ord x) (.const _), ← ordOp_mul _ (.const _) (ord x), ← ordOp_smul _ (scalar x) ((Ordinary.const _).mul (ord x))]
    congr 1; ext i u v
    simp only [Δ, diagonal_mul, Matrix.smul_apply, mul_diagonal, t, of_apply]; split <;> simp [*, pow_succ', ← mul_assoc]
  · exact (ordOp_mul _ (ord x) (.const e)).symm.trans (.trans (by simp only [Δ, e, diagonal_mul_diagonal, mul_comm (_ ^ _)]) (ordOp_mul _ (.const e) (ord x)))

variable {P H : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H] {L : Cuts K P H} {Z : Set H} {Y : Set P}

variable (K S) in
def onSites : Subring (Bop K) := ⟨⟨⟨⟨{a | a.On S}, .mul⟩, .one⟩, .add, .zero⟩, .neg⟩

def leftHom (d : Disjoint S L.allSites) : onSites K S →+* L.End :=
  haveI o (a : onSites K S) : L.Off a.1 := .of_on a.2 (d.mono_right le_sup_right)
  ⟨⟨⟨(L.left ·.1), Jets.left_one⟩, fun a b => (o a).left_mul (o b)⟩, Jets.left_zero, fun a b => (o a).left_add (o b)⟩

theorem conj_term {A : Type*} [Monoid A] {d v a v' ψ θ b : A} (e : d * (v * a * v') = b) (c : Commute v' ψ) (k : Commute d (v * (a * ψ) * v' * θ)) :
    v * (a * ψ) * v' * (θ * d) = b * (ψ * θ) := by
  rw [← mul_assoc _ θ, ← k.eq, ← e]; simp only [mul_assoc, c.left_comm]

variable [Lower L.toJets] (d : Disjoint S L.allSites)
include d

theorem exists_inverse {Φ C E V V' : L.End} {a b c} (x : Small L S Z Y a C) (v : Small L S Z Y b V) (v' : Small L S Z Y c V') (e : V * V' = 1) (e' : V' * V = 1)
    (i : E * E = E) (f : E * Φ = Φ) (s : Small L S Z Y (-1) (V * (E - Φ * C) * V')) : ∃ C u, Small L S Z Y u C ∧ Small L S Z Y (-1) (Φ * C - E) := by
  have pow (n : ℕ) : Small L S Z Y (c + n * -1 + b) ((E - Φ * C) ^ n) := by
    have := (v'.mul (s.pow n)).mul v
    rwa [show (V * (E - Φ * C) * V') ^ n = V * _ * V' from Units.conj_pow ⟨V, V', e, e'⟩ .., ← mul_assoc V', ← mul_assoc V', e', one_mul, mul_assoc _ V', e', mul_one] at this
  obtain ⟨n, l⟩ := exists_nat_ge (c + b)
  refine ⟨_, _, x.mul (.sum (u := c + b) (F := .range (n + 1)) fun k _ => (pow k).mono (by simp)), ?_⟩
  convert (pow (n + 1)).neg.mono (u := -1) (by push_cast; linarith) using 1
  have k : E * (E - Φ * C) = E - Φ * C := by rw [mul_sub, ← mul_assoc, i, f]
  rw [← mul_assoc]; nth_rw 1 [← sub_sub_cancel E (Φ * C)]
  generalize E - Φ * C = X at k
  clear l
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, add_sub_right_comm, ih, sub_mul, pow_succ' X (n + 1), pow_succ' X n, ← mul_assoc E, k]; abel

theorem Shift.onto {J n M} (pos : n ≠ 0) (A : Shift K S M) (big : n * J ≤ M) {Ψ : Fin J → L.End} {T} {p : Bop K} (sub : T ⊆ S) (far : ∀ {Φ}, Word L T Φ → ∀ x, Commute (L.left (A.Δ x)) Φ)
    (op : p.On T) (np : ‖p‖ ≤ 1) (idem : p * p = p) (ct : Commute A.t p) (ct' : Commute A.t' p) (ce : Commute A.e p) {θ θ'} (a : IsMult θ) (b : IsMult θ')
    (inv : ∀ i, θ i * θ' i = 1) {B B' : ℝ} (pB : 0 ≤ B + B') (bθ : Small L S Z Y B' (L.mul θ')) (bd : ∀ l, Small L T Z Y B (Ψ l)) (j)
    (near : Small L T Z Y (-1 - B') (Ψ j - L.mul θ * L.left p)) {Φ} (eq : Φ = ∑ l : Fin J, L.left (dilate K (-(B + B' + 1) * l ^ 2) * A.t ^ l.1) * Ψ l)
    (into : L.left p * Φ ^ n = Φ ^ n) : ∃ C u, Small L S Z Y u C ∧ Small L S Z Y (-1) (L.left A.e * Φ ^ n * L.left p * C - L.left (A.e * p)) := by
  obtain ⟨h, eh⟩ : ∃ h : onSites K S →+* L.End, ∀ a, L.left a.1 = h a := ⟨leftHom d, fun _ => rfl⟩
  have wd (a) : Word L S (h a) := eh a ▸ .left a.2
  let t : onSites K S := ⟨_, A.on_t⟩; let t' : onSites K S := ⟨_, A.on_t'⟩; let e : onSites K S := ⟨_, A.on_e⟩; let q : onSites K S := ⟨p, op.mono sub⟩
  let Δ (x) : onSites K S := ⟨_, A.on_Δ x⟩; let δ (x) : onSites K S := ⟨dilate K x, on_scalarOp ..⟩
  replace far {Φ} (w : Word L T Φ) (x) : Commute (h (Δ x)) Φ := eh (Δ x) ▸ far w x
  replace eq : Φ = ∑ l : Fin J, h (δ (-(B + B' + 1) * l ^ 2) * t ^ l.1) * Ψ l := eq.trans (Finset.sum_congr rfl fun l _ => by rw [← eh]; rfl)
  rw [show L.left p = _ from eh q] at near into ⊢
  rw [show L.left A.e = _ from eh e, show L.left (A.e * p) = _ from eh (e * q)]
  obtain ⟨D, eD⟩ : ∃ D, D = B + B' + 1 := ⟨_, rfl⟩
  obtain ⟨x, ex⟩ : ∃ x, x = 2 * D * j.1 := ⟨_, rfl⟩
  have unit {a : onSites K S} (l : ‖a.1‖ ≤ 1) : Small L S Z Y 0 (h a) := eh a ▸ .left a.2 d (by simpa)
  have any (a : onSites K S) : ∃ u, Small L S Z Y u (h a) := (Jets.exists_norm_le_rpow a.1).imp fun _ l => eh a ▸ .left a.2 d l
  have sδ (x) : Small L S Z Y x (h (δ x)) := eh (δ x) ▸ .left (δ x).2 d (norm_dilate x).le
  have cancel (x) : h (Δ (-x)) * h (Δ x) = 1 := by rw [← map_mul, ← map_one h]; exact congrArg h (Subtype.ext (A.inv x))
  have cancel' : h (Δ x) * h (Δ (-x)) = 1 := by simpa using cancel (-x)
  have wδ (x) : Word L ∅ (h (δ x)) := eh (δ x) ▸ .left (on_scalarOp ..)
  let c := L.mul θ' * h (δ (-D * j ^ 2))
  have central {X} (w : Word L S X) : Commute c X := ((Word.fn (S := ∅) b).mul (wδ _)).commute w (by simp) (by simp) d
  have word : Word L S Φ := eq ▸ .sum fun l => (wd _).mul ((bd l).1.mono sub)
  have conj : h (Δ x) * Φ * h (Δ (-x)) * c = ∑ l : Fin J, h (δ (-D * (l - j : ℝ) ^ 2)) * h t ^ l.1 * (Ψ l * L.mul θ') := by
    simp only [eq, Finset.mul_sum, Finset.sum_mul, ← eD]
    refine Finset.sum_congr rfl fun l _ => ?_
    have k : δ (-D * j ^ 2) * (Δ x * (δ (-D * l ^ 2) * t ^ l.1) * Δ (-x)) = δ (-D * (l - j : ℝ) ^ 2) * t ^ l.1 := Subtype.ext <| by
      have dil (n : ℕ) : dilate K x ^ n = dilate K (n * x) := by induction n <;> simp [pow_succ, add_mul, dilate_add, *, -ex]
      change dilate K _ * (A.Δ x * (dilate K _ * A.t ^ l.1) * A.Δ (-x)) = dilate K _ * A.t ^ l.1
      rw [← (commute_dilate ..).left_comm (A.t ^ _), (SemiconjBy.pow_right (A.Δ_t x) l).eq, (commute_dilate ..).mul_pow, dil]
      simp only [mul_assoc, show A.Δ x * A.Δ (-x) = 1 by simpa using A.inv (-x)]; simp only [← mul_assoc, ← dilate_add, mul_one]
      congr 2; rw [ex]; ring
    exact conj_term (by simpa only [map_mul, map_pow] using congrArg h k) (far (bd l).1 _)
      ((wδ _).commute ((((wd _).mul ((wd _).mul ((bd l).1.mono sub))).mul (wd _)).mul (.fn b)) (by simp) (by simp) d)
  have close : Small L S Z Y (-1 + 0) (h (Δ x) * Φ * h (Δ (-x)) * c - h (t ^ j.1 * q)) := by
    rw [conj, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_sub_right_comm]
    refine .add ?_ (.sum fun l m => (((sδ _).mul ((unit (a := t) A.norm_t).pow _)).mul (((bd l).mono le_rfl le_rfl sub).mul bθ)).mono ?_)
    · convert (((unit (a := t) A.norm_t).pow j).mul ((near.mono le_rfl le_rfl sub).mul bθ)).mono (u := -1 + 0) (by simp) using 1
      rw [sub_mul, ((Word.fn (S := ∅) a).commute (wd q) (by simp) (by simp) d).eq, mul_assoc (h q), ← L.mul_mul a b]
      simp only [inv, L.mul_one', show δ (-D * (j - j : ℝ) ^ 2) = 1 by ext; simp [δ], map_one, one_mul, mul_one, map_mul, map_pow, mul_sub]
    have : (1 : ℝ) ≤ (l - j : ℝ) ^ 2 := by
      have : (l.1 - j.1 : ℤ) ≠ 0 := by have := Finset.ne_of_mem_erase m; omega
      exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs this)
    nlinarith
  replace close := Small.pow_sub (by simpa using ((unit (a := t) A.norm_t).pow j).mul (unit (a := q) np)) close (by simp) n
  have k : e * (t ^ j.1 * q) ^ n * q * t' ^ (j.1 * n) = e * q := Subtype.ext <| by
    change A.e * (A.t ^ j.1 * p) ^ n * p * A.t' ^ _ = A.e * p
    rw [(ct.pow_left _).mul_pow, IsIdempotentElem.pow_eq idem pos, ← pow_mul, ← mul_assoc, mul_assoc _ p p, idem, ← (ct'.pow_left _).right_comm, A.back (by nlinarith [j.2])]
  have ⟨_, v⟩ := any (Δ x)
  have ⟨_, v'⟩ := any (Δ (-x))
  have eΔ : Commute (h (Δ x)) (h e) := Commute.map (x := Δ x) (y := e) (Subtype.ext (A.Δ_e x)) h
  have eq' : Commute (h e) (h q) := Commute.map (x := e) (y := q) (Subtype.ext ce) h
  have ee : h e * h e = h e := (map_mul ..).symm.trans (congrArg h (Subtype.ext A.idem))
  have qq : h q * h q = h q := (map_mul ..).symm.trans (congrArg h (Subtype.ext idem))
  refine exists_inverse d (((v'.mul ((bθ.mul (sδ (-D * j ^ 2))).pow n)).mul ((unit (a := t') A.norm_t').pow (j.1 * n))).mul v) v v' cancel' (cancel x)
    (by rw [map_mul, eq'.symm.mul_mul_mul_comm, ee, qq]) (by rw [map_mul, ← mul_assoc, eq'.symm.mul_mul_mul_comm, ee, into]) ?_
  convert ((((unit (a := e) A.norm_e).mul close).mul (unit (a := q) np)).mul ((unit (a := t') A.norm_t').pow (j.1 * n))).neg.mono (u := -1) (by simp) using 1
  rw [mul_sub, mul_sub, sub_mul, sub_mul, sub_mul, neg_sub, (central ((v.1.mul word).mul v'.1)).symm.mul_pow,
    show (h (Δ x) * Φ * h (Δ (-x))) ^ n = h (Δ x) * _ * h (Δ (-x)) from Units.conj_pow ⟨_, _, cancel', cancel x⟩ ..]
  congr 1
  · rw [← map_pow, ← map_pow, ← map_mul h e, ← map_mul h _ q, ← map_mul h _ (t' ^ _), k, map_mul, (eΔ.mul_right (c := h q) (far (eh q ▸ .left op) x)).eq, mul_assoc, cancel', mul_one]
  · simp only [mul_assoc, cancel', mul_one, eΔ.left_comm, ((central (wd q)).pow_left n).left_comm, (far (Φ := h q) (eh q ▸ .left op) (-x)).left_comm, c]

end

end SteinbergForms.Factor.Forms
