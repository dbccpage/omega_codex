import Gln.GaussianModel.Varieties.Contraction.IntegralPlaces.AdmissibleMatrix
import Gln.GaussianModel.Varieties.Contraction.IntegralPlaces.LucasCongruence
import Gln.GaussianModel.Varieties.Transfer.LinesDetermineVariety

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties
open GaussianFoundations GaussianFoundations.Laurent Filter Setting Ground Matrix MulOpposite Integral Polynomial Topology
open RankTwoForms.Planes (Width Adm Entries Short)
open scoped Kronecker
variable [Ground] {v : L.Place} {D : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {n : τ → Λ → ℕ}

def Integral.Root.Congruent (ρ : Root D v) (q : ℕ) (η : ℝ) (a b : Qbar) : Prop := ∃ (O : Subring Qbar) (a' b' p : O) (g : O[X]) (h : τ → ℕ), ActsAt v O ∧ a' = a ∧ b' = b ∧
  expand O q (X - C a') + C p * g = (X - C b') ^ q ∧ (∀ i, p ^ h i = 0 ∨ p ^ h i = ρ.m i) ∧ ∀ᶠ i in τ.𝒰, h i + 1 ≤ η * τ.N i

theorem Integral.Root.congruent_self (ρ : Root D v) {η : ℝ} (pos : 0 < η) {a} (m : a ∈ away D) : ρ.Congruent 1 η a a :=
  ⟨_, ⟨a, m⟩, ⟨a, m⟩, 0, 0, 1, ρ.acts, rfl, rfl, by simp, by simp, ((Width.N τ).tendsto_cast.const_mul_atTop pos).eventually_ge_atTop ((1 : ℕ) + 1)⟩

theorem Integral.adm_binomials {n : τ → ℕ} (h : Short n) (a : Qbar) : Entries Adm fun i => binomials a (n i) := .of_nat (fun _ p q => ((X - C a) ^ p).coeff q) fun p q l _ => by
  simpa only [sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow] using (Adm.pow (-a) (h.mono (l.mono fun i l => (Nat.sub_le _ (q i)).trans l.le))).mul (.choose (h.mono (l.mono fun _ => le_of_lt)) q)

theorem Integral.adm_diagonal {n : τ → ℕ} (p : ∀ i, Fin (n i) → Prop) [∀ i, DecidablePred (p i)] : Entries Adm fun i => diagonal fun j => if p i j then 1 else 0 :=
  (Entries.of_admissible (Rat.castHom _) (a := fun i => diagonal fun j => if p i j then 1 else 0) (.of_zero_one (by grind [diagonal_apply]))).congr (by simp [apply_ite Rat.cast])

theorem Integral.adm_rem {n : τ → ℕ} (h : Short n) (a : Qbar) (t) : Entries Adm fun i => Line.rem (n i) a t := by
  have p : τ.Poly fun i => Fintype.card (Fin (n i)) := let ⟨C, h⟩ := h; ((Maass.Scale.Poly.const C).mul .N).mono (by simpa using h)
  simpa only [rem_eq] using! (adm_binomials h _).mul ((adm_diagonal _).mul (adm_binomials h a) p) p

namespace Ground.Legs
variable (P : Legs n) (k : Λ)

def spread (i) : Matrix (Fin (n i k)) (Fin (n i k)) Qbar →+* Matrix (Fin (P.width i)) (Fin (P.width i)) Qbar :=
  letI : Fintype (P.rest i) := .ofSurjective _ (Prod.fst_surjective (h := ⟨((P.equiv i).symm ⟨0, P.width.pos i⟩).2⟩) |>.comp (P.equiv i).symm.surjective)
  (reindexRingEquiv Qbar (P.equiv i)).toRingHom.comp ((Transfer.oneKroneckerHom _).comp (Transfer.slot (Fin <| n i ·) k))

theorem spread_apply (i a x y) : P.spread k i a (P.equiv i x) (P.equiv i y) = if x.1 = y.1 ∧ ∀ l ≠ k, x.2 l = y.2 l then a (x.2 k) (y.2 k) else 0 := by
  simp [spread, one_apply, ite_and, show Transfer.slot _ k a x.2 y.2 = _ from Pascal.kron_single ..]; grind

theorem spread_mem {S : Set Qbar} (z : 0 ∈ S) {i a} (h : ∀ p q, a p q ∈ S) : ∀ p q, P.spread k i a p q ∈ S :=
  (P.equiv i).surjective.forall₂.2 fun _ _ => by rw [spread_apply]; split_ifs <;> simp [*]

def on {a : ∀ i, Matrix (Fin (n i k)) (Fin (n i k)) Qbar} (h : Entries Adm a) : admissible P.width := ⟨fun i => P.spread k i (a i),
  h.of_entries (.of_forall fun i => P.spread_mem k (S := {x | x = 0 ∨ ∃ u v, a i u v = x}) (.inl rfl) fun _ _ => .inr ⟨_, _, rfl⟩)⟩

variable {k}

theorem jet_eq (h : Short (n · k)) (a t) : P.jet (k, a, t) = onRows P.frame (P.on k (adm_rem h a t)) := by simp only [jet, Pascal.jet_eq]; rfl

theorem exists_up {O : Subring Qbar} (acts : ActsAt v O) (h : Short (n · k)) {a} (m : a ∈ O) (t) : ∃ y : (integralOperators₂ v)ᵐᵒᵖ, up y = P.jet (k, a, t) :=
  P.jet_eq h a t ▸ Integral.exists_up _ acts _ fun _ => P.spread_mem k O.zero_mem fun _ _ => by
    beta_reduce; erw [← rem_map ⟨a, m⟩ t O.subtype]; exact Subtype.prop _

theorem norm_diagonal (s : τ → Finset ℕ) {η : ℝ} (l : ∀ᶠ i in τ.𝒰, (s i).card ≤ η * n i k) : ‖onRows P.frame (P.on k (adm_diagonal fun i j => j.1 ∈ s i))‖ ≤ η := by
  have lim := RankTwoForms.Planes.Acts.Faithful.ratio_rank (𝒜 := P.frame.toActs) (.block _) (.block _) (P.on k (adm_diagonal fun i j => j.1 ∈ s i)).2.transpose
  rw [RankTwoForms.Planes.Acts.op_block, Lin.Map.range, Lin.Map.image, Lin.Sub.relImage_top, ← graph_asOp] at lim
  refine le_of_tendsto lim (l.mono fun i l => ?_)
  let f (p) := ((P.equiv i).symm p).2 k
  have e : (P.on k (adm_diagonal fun i j => j.1 ∈ s i)).1 i = diagonal fun p => if (f p).1 ∈ s i then 1 else 0 := Matrix.ext <| (P.equiv i).surjective.forall₂.2 fun x y => by
    simp only [on, spread_apply, diagonal_apply, f, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq, Prod.ext_iff, funext_iff]; grind
  have c := Fintype.card_le_of_injective (fun x : {p // (f p).1 ∈ s i} × Fin (n i k) =>
    ((⟨_, x.1.2⟩ : s i), P.equiv i (((P.equiv i).symm x.1).map id (Function.update · k x.2)))) (by
      rintro ⟨⟨x, _⟩, a⟩ ⟨⟨y, _⟩, b⟩
      simp only [Prod.ext_iff, Subtype.mk.injEq, Fin.val_inj, Equiv.apply_eq_iff_eq, Prod.map, id, funext_iff, f]
      exact fun ⟨p, q, r⟩ => ⟨(P.equiv i).symm.injective (Prod.ext q (funext fun l => (eq_or_ne k l).elim (· ▸ p) fun e => by simpa [e.symm] using r l)), by simpa using r k⟩)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, ← Nat.cast_le (α := ℝ), Nat.cast_mul] at c
  grw [l, mul_right_comm] at c
  classical simpa [e, rank_diagonal, div_le_iff₀ (P.width.cast_pos i)] using le_of_mul_le_mul_right c (mod_cast (f ⟨0, P.width.pos i⟩).pos)

abbrev coarse {m : τ → ℕ} {c : Λ → ℕ} (P : Legs fun i k => m i * c k) : Legs fun i (_ : Λ) => m i where
  frame := P.frame
  rest i := P.rest i × ∀ k, Fin (c k)
  equiv i := (Equiv.prodAssoc ..).trans (.trans (.prodCongr (.refl _) ((Equiv.prodComm ..).trans ((Equiv.arrowProdEquivProdArrow ..).symm.trans (.piCongrRight fun _ => finProdFinEquiv)))) (P.equiv i))

theorem lucas {m : τ → ℕ} {c : Λ → ℕ} (P : Legs fun i k => m i * c k) (short : Short m) (le : ∀ i, τ.N i ≤ m i) (pos : 0 < c k) {ρ : Root D v} {η a b} (η0 : 0 ≤ η)
    (h : ρ.Congruent (c k) η a b) (t) : ∃ y, ‖P.jet (k, b, t) - P.coarse.jet (k, a, t) - up (y * op ρ.π)‖ ≤ η := by
  obtain ⟨O, a, b, p, g, h, acts, rfl, rfl, e, root, small⟩ := h
  have long : Short (m · * c k) := by simpa only [mul_comm] using short.mul (c k)
  let s (i) := Finset.Ico ⌈t * (m i * c k : ℕ)⌉₊ (c k * (⌈t * m i⌉₊ + h i))
  have adm : Entries Adm fun i => (Line.rem (m i) a.1 t ⊗ₖ (1 : Matrix (Fin (c k)) _ Qbar)).reindex finProdFinEquiv finProdFinEquiv :=
    ((adm_rem short ..).kronecker (.one (P := Adm)) fun _ _ => .mul).submatrix _ _
  have same : P.coarse.jet (k, a, t) = onRows P.frame (P.on k adm) := congrArg (rows P.frame) <| funext fun i => Matrix.ext <| (P.coarse.equiv i).surjective.forall₂.2 fun x y => by
    rw [Pascal.jet_eq]
    refine (P.coarse.spread_apply k i _ x y).trans (.trans ?_ (P.spread_apply k i _ (x.1.1, fun l => finProdFinEquiv (x.2 l, x.1.2 l)) (y.1.1, fun l => finProdFinEquiv (y.2 l, y.1.2 l))).symm)
    simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq, kroneckerMap_apply, one_apply, mul_boole, ← ite_and, Prod.ext_iff, funext_iff]
    exact if_congr (by clear * -; grind) rfl rfl
  let E := P.on k (adm_diagonal fun i j => j.1 ∈ s i); let T (b) := P.on k (adm_binomials long b); let J := P.on k (adm_rem long b t) - P.on k adm
  have dvd (i) : ∀ x y, ∃ z ∈ O, ((1 - E) * (T b * J)).1 i x y = p ^ h i * z := by
    rw [show ((1 - E) * (T b * J)).1 i = P.spread k i ((1 - diagonal fun j => if j.1 ∈ s i then 1 else 0) * O.subtype.mapMatrix (binomials b _ *
        (Line.rem _ b t - (Line.rem (m i) a t ⊗ₖ (1 : Matrix (Fin (c k)) _ O)).reindex finProdFinEquiv finProdFinEquiv))) by
      simp only [map_mul, map_sub, _root_.map_one]
      refine congrArg (_ * ·) (congrArg₂ (P.spread k i · * ·) ?_ (congrArg₂ (P.spread k i · - P.spread k i ·) (rem_map b t O.subtype).symm ?_)) <;> ext
      · exact .trans (by simp [binomials]) (coeff_map O.subtype _)
      · simp [← show _ = Line.rem _ a.1 t from rem_map a t O.subtype, one_apply, apply_ite Subtype.val]]
    refine P.spread_mem k (S := {x | ∃ z ∈ O, x = p ^ h i * z}) ⟨0, by simp⟩ fun x y => ?_
    rw [← diagonal_one, diagonal_sub, diagonal_mul]; split_ifs with l
    · exact ⟨0, by simp⟩
    obtain ⟨z, e⟩ := Integral.lucas a b t pos e (h i) x y (by simpa only [s, Finset.mem_Ico, not_and_or, not_le, not_lt] using l)
    exact ⟨z, z.2, by rw [sub_zero, one_mul]; exact congrArg Subtype.val e⟩
  choose z mem dvd using dvd
  let Z : admissible P.width := ⟨fun i => (p.1⁻¹ ^ h i) • ((1 - E) * (T b * J)).1 i, .smul_of (Adm.pow _ ⟨⌈η⌉₊, small.mono fun i l =>
    (Nat.cast_le (α := ℝ)).1 (by grw [Nat.cast_mul, ← Nat.le_ceil, ← l]; simp)⟩) ((1 - E) * (T b * J)).2 fun _ _ => .mul⟩
  obtain ⟨y, hy⟩ := Integral.exists_up P.frame acts Z fun i x y => show _ * _ ∈ O by rw [dvd, inv_pow]; by_cases e : p.1 ^ h i = 0 <;> simp only [e, inv_mul_cancel_left₀, ne_eq, not_false_eq_true, zero_mul, mul_zero, zero_mem, mem]
  obtain ⟨u, hu⟩ := Integral.exists_up P.frame acts (T (-b)) fun i => P.spread_mem k O.zero_mem fun _ _ => by
    simpa [binomials, coeff_X_add_C_pow] using mul_mem (pow_mem b.2 _) (natCast_mem O _)
  have inv : T (-b) * T b = 1 := Subtype.ext (funext fun i => (map_mul (P.spread k i) ..).symm.trans (by rw [binomials_inv]; exact _root_.map_one _))
  refine ⟨u * y, le_trans ?_ (P.norm_diagonal (k := k) s (small.mono fun i l => ?_))⟩
  · rw [mul_assoc, map_mul, map_mul, hy, hu, ← ρ.onRows_smul P.frame (a := (1 - E) * (T b * J)) (b := Z) fun i => Matrix.ext fun x y => by
      change _ = ρ.m i * (p.1⁻¹ ^ h i * ((1 - E) * (T b * J)).1 i x y)
      rw [dvd, inv_pow, ← Subring.coe_pow]; obtain e | e := root i <;> simp [e, NeZero.ne], same, P.jet_eq long, ← map_sub, ← map_mul, ← map_sub]
    rw [show J - _ = T (-b) * E * (T b * J) by rw [one_sub_mul, mul_sub (T (-b)), ← mul_assoc (T (-b)) (T b), inv, one_mul, sub_sub_cancel, mul_assoc], map_mul, map_mul]
    exact GaussianCohomology.Neumann.mul_le_mid ..
  have : c k * ⌈t * m i⌉₊ ≤ ⌈t * (m i * c k : ℕ)⌉₊ + c k := by
    obtain n | n := le_total (t * m i) 0; · simp [Nat.ceil_eq_zero.2 n]
    rify; grw [Nat.ceil_lt_add_one n, ← Nat.le_ceil]; linarith only
  grw [show (s i).card ≤ (h i + 1) * c k by simp only [s, Nat.card_Ico, tsub_le_iff_right]; linarith only [this]]; push_cast; grw [l, le, mul_assoc]

theorem isSeparable (h : Short (n · k)) (a) : TopologicalSpace.IsSeparable (.range fun t => P.jet (k, a, t)) := by
  have mul (s t) : P.jet (k, a, s) * P.jet (k, a, t) = P.jet (k, a, min s t) := by
    simp only [P.jet_eq h, ← map_mul]; exact congrArg _ (Subtype.ext (funext fun i => (map_mul (P.spread k i) ..).symm.trans (congrArg _ (rem_mul ..))))
  refine have := (Isometry.of_dist_eq (f := fun x : Set.range fun t => P.jet (k, a, t) => ‖x.1‖) ?_).isEmbedding.secondCountableTopology; .of_subtype _
  rintro ⟨_, s, rfl⟩ ⟨_, t, rfl⟩
  wlog l : t ≤ s generalizing s t; · exact (dist_comm ..).trans ((this t s (by linarith)).trans (dist_comm ..))
  have := GaussianCohomology.Neumann.add (e := P.jet (k, a, s) - P.jet (k, a, t)) (f := P.jet (k, a, t)) (by simp [mul_sub, sub_mul, mul, l]) (by simp [mul]) (by simp [sub_mul, mul, l]) (by simp [mul_sub, mul, l])
  rw [sub_add_cancel] at this; simp [Subtype.dist_eq, dist_eq_norm, this]

variable (D) (A : Type) [CommRing A] [IsLocalization.Away (D : ℤ) A] [Algebra A Qbar]

structure Fits : Prop where
  off : Set.range coefSites ⊆ P.frame.sitesᶜ
  legs {u : L.Place} (ρ : Root D u) : ∃ P' : Transfer.Legs (ρ.toLocal A) n, ∀ s y, IsIntegral A s.2.1 → up y = P.jet s → ∀ 𝔣, P'.jet 𝔣 s = op (𝔣.shift (Hat.of y.unop))

theorem exists_fits [Transfer.Rational A] (short : ∀ k, Short (n · k)) (le : ∀ i k, τ.N i ≤ n i k) : ∃ P : Legs n, P.Fits D A := by
  have ex (Q) := (exists_letter Q).imp fun 𝔉 c => And.intro c (show Set.range coefSites ⊆ 𝔉.sitesᶜ by
    rintro _ ⟨s, rfl⟩ m; obtain ⟨_, _, _, _, _, e⟩ := (Word.letter Q).mem.1 (c ▸ show _ ∈ 𝔉.chart.sites from m); simp [coefSites] at e)
  obtain _ | ⟨⟨k⟩⟩ := isEmpty_or_nonempty Λ
  · obtain ⟨𝔉, -, o⟩ := ex (.N τ)
    exact ⟨⟨𝔉, fun _ => .prodUnique ..⟩, o, fun ρ => ⟨{ frame := .one, has := ⟨(ρ.toLocal A).one_mem⟩, equiv _ := .ofUnique _ Unit }, isEmptyElim⟩⟩
  have big (i) : τ.N i ≤ ∏ k, n i k := (le i k).trans (Finset.single_le_prod (fun k _ => (τ.N_pos i).trans_le (le i k)) (Finset.mem_univ k))
  let Q : Width τ := ⟨_, fun i => (τ.N_pos i).trans_le (big i), by
    simpa only [Finset.prod_fn] using Finset.prod_induction (s := .univ) (fun k i => n i k) τ.Poly (fun _ _ => .mul) (.const 1) fun k _ =>
      let ⟨C, h⟩ := short k; ((Maass.Scale.Poly.const C).mul .N).mono h, tendsto_atTop_mono big τ.tendsto_N⟩
  obtain ⟨𝔉, c, o⟩ := ex Q
  have e (i) : (∀ k, Fin (n i k)) ≃ Fin (Q i) := Fintype.equivFinOfCardEq (by simp [Q])
  let P : Legs n := ⟨𝔉, fun i => (Equiv.punitProd _).trans (e i)⟩
  refine ⟨P, o, fun ρ => ?_⟩
  have has : (ρ.toLocal A).Has (ρ.frame (.letter Q)) := ⟨_, rfl⟩
  refine ⟨{ frame := ρ.frame (.letter Q), has, equiv := e }, fun ⟨k, a, t⟩ y int h 𝔣 => congrArg (op <| 𝔣.shift ·) (ρ.eq_of_pairs 𝔉 c (h.trans (P.jet_eq (short k) ..)) (A := A) ?_)⟩
  have := Algebra.finite_adjoin_simple_of_isIntegral int
  have m := @Transfer.wide_mem _ _ _ _ _ has _ (Algebra.adjoin A {a}) this fun i => (Line.jet (n i) (k, ⟨a, Algebra.self_mem_adjoin_singleton A a⟩, t)).reindex (e i) (e i)
  have eq (i) : ((Line.jet (n i) (k, ⟨a, Algebra.self_mem_adjoin_singleton A a⟩, t)).reindex (e i) (e i)).map (Subalgebra.val _) = (Line.jet (n i) (k, a, t)).reindex (e i) (e i) :=
    congrArg (reindex (e i) (e i)) (Transfer.jet_map' (Algebra.adjoin A {a}).val.toRingHom ..)
  simp only [eq] at m; convert m using 2
  ext i p q; rw [Pascal.jet_eq]; exact one_mul _

end Ground.Legs
end GaussianVarieties
