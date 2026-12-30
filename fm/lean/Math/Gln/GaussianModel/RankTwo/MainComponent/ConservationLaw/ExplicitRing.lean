import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.Jets
import Gln.GaussianModel.RankTwo.Points.Grid.ColumnInclusion

noncomputable section
namespace RankTwoForms.Component.JetRanks
open Finset Polynomial Points.Grid
open Module (End)
open scoped Classical

variable {p : RayPrime} {π a ξ : LocalRingAtPrime p} {d e e' L Q : ℕ}

variable (π L Q) in
def sections : Submodule (LocalRingAtPrime p) (Fin L → Fin Q → LocalRingAtPrime p) := ⨅ (A : Type) (_ : CommRing A) (_ : Algebra (LocalRingAtPrime p) A) (t : A) (u : A) (x : A)
  (_ : t * (x - u ^ (p : ℕ)) = algebraMap _ _ π), (ring (LocalRingAtPrime p) 1 p 0 t x u).comap (value _ L Q u (t ^ ·))

theorem mem_sections {F} : F ∈ sections π L Q ↔ ∀ (A : Type) [CommRing A] [Algebra (LocalRingAtPrime p) A] (t u x : A), t * (x - u ^ (p : ℕ)) = algebraMap _ _ π →
    value _ L Q u (t ^ ·) F ∈ ring (LocalRingAtPrime p) 1 p 0 t x u := by simp [sections]

theorem le_sections (o : Associated π (p : ℕ)) {i w θ : ℕ} (h : w + p * θ ≤ 2 * p * i) :
    deep _ _ L i ⊓ coeffs L (cutAt _ Q w).range ≤ sections π L Q ⊔ (((p : ℕ) : LocalRingAtPrime p) ^ θ • .id : End (LocalRingAtPrime p) _).range := by
  let e (l k : ℕ) (i : Fin L) (q : Fin Q) : LocalRingAtPrime p := if i.1 = l ∧ q.1 = k then 1 else 0
  have single {l k} (h : l < L) (c : k < Q) : e l k = Pi.single ⟨l, h⟩ (Pi.single ⟨k, c⟩ 1) := by
    ext; simp [e, Pi.single_apply, ite_apply, Fin.ext_iff, ite_and]
  set U := sections π L Q ⊔ _
  have key (l) : ∀ k m, l < L → k < Q → k + p * θ ≤ 2 * p * l + p * m → π ^ m • e l k ∈ U := by
    induction l using Nat.strong_induction_on with | _ l ih => ?_
    intro k m hl hk le
    obtain big | small := le_total θ m
    · obtain ⟨c, q⟩ := pow_dvd_pow_of_dvd_of_le o.symm.dvd big
      exact Submodule.mem_sup_right ⟨c • e l k, by simp [q, smul_smul, mul_comm]⟩
    obtain ⟨s, a, b, c⟩ : ∃ s ≤ l, p * s ≤ k ∧ k ≤ p * s + p * l := by
      obtain q | q := le_or_gt (p * l) k
      · exact ⟨l, le_rfl, q, by nlinarith⟩
      · exact ⟨0, by simp, by simp, by omega⟩
    have : ∑ j ∈ range (s + 1), s.choose j • π ^ j • e (l - j) (k - p * j) ∈ U := Submodule.mem_sup_left <| mem_sections.2 fun A _ _ t u x r => by
      convert mem_ring (R := LocalRingAtPrime p) (l := 1) (m := p) (e := 0) (t := t) (u := x) (x := u) l (a := s) (b := k - p * s) (by simpa) (by grind) using 1
      obtain ⟨l, rfl⟩ := exists_add_of_le a; obtain ⟨k, rfl⟩ := exists_add_of_le b
      trans (algebraMap _ _ π + t * u ^ (p : ℕ)) ^ s * (t ^ l * u ^ k); swap; rw [← r, ← mul_add, sub_add_cancel, Nat.add_sub_cancel_left]; ring
      rw [add_pow, sum_mul, map_sum]; refine sum_congr rfl fun j m => ?_
      obtain ⟨s, rfl⟩ := exists_add_of_le (mem_range_succ_iff.1 m)
      rw [single (by omega) (by omega), map_nsmul, map_smul, value_single, evalAt_single]
      simp [Algebra.smul_def, mul_add, add_assoc]; ring
    have := U.smul_mem (π ^ m) this
    rw [Finset.smul_sum, sum_range_succ', add_mem_cancel_left] at this; simpa
    refine sum_mem fun j n => ?_
    have n := mem_range.1 n; have := Nat.mul_le_mul_left p n
    rw [smul_comm, smul_smul, ← pow_add]; refine nsmul_mem (ih _ (by omega) _ _ (by omega) (by omega) ?_) _
    zify [show p * (j + 1) ≤ k from this.trans b, show j + 1 ≤ l from n.trans_le a] at le ⊢; linarith
  intro F m
  rw [← univ_sum_single F]; refine sum_mem fun l _ => ?_
  obtain c | c := lt_or_ge l.1 i; simp [mem_deep.1 m.1 l c]
  change LinearMap.single (LocalRingAtPrime p) (fun _ : Fin L => Fin Q → LocalRingAtPrime p) l (F l) ∈ U
  rw [← univ_sum_single (F l), map_sum]; refine sum_mem fun k _ => ?_
  obtain b | b := le_total w k; simp [mem_range_cutAt.1 (mem_coeffs.1 m.2 l) k b]
  simpa [single l.2 k.2, ← Pi.single_smul] using U.smul_mem (F l k) (key l k 0 l.2 k.2 (by nlinarith))

theorem aeval_moebius {T : Type} [CommRing T] [Algebra (LocalRingAtPrime p) T] [Algebra (Jet p a d) T] [IsScalarTower (LocalRingAtPrime p) (Jet p a d) T] {w z : T}
    (k : w * (1 + aeval (algebraMap _ T (Jet.var p a d)) (fermat π a) * (algebraMap _ _ π * z)) = 1) (F) : aeval (algebraMap _ _ π * z) (moebius π a d L Q F) =
      (1 + aeval (algebraMap _ T (Jet.var p a d)) (fermat π a) * (algebraMap _ _ π * z)) ^ (L - 1) * value _ L Q (algebraMap _ T (Jet.var p a d)) ((π • (w * z)) ^ ·) F := by
  simp only [value_apply, evalAt_C]
  simp only [mul_sum, map_sum, aeval_C, map_mul, map_pow, aeval_X, denom, map_add, map_one, ← aeval_algebraMap_apply, ← aeval_ofFn]
  congr 1 with l : 1; have k := congrArg (· ^ l.1) k; simp only [mul_pow, one_pow] at k
  rw [← pow_sub_mul_pow _ (Nat.le_sub_one_of_lt l.2), Algebra.smul_def]; generalize (1 + _ : T) = D at k ⊢; generalize aeval (algebraMap _ T (Jet.var p a d)) (ofFn Q (F l)) = q
  linear_combination -(q * (algebraMap _ _ π * z) ^ l.1 * D ^ (L - 1 - l)) * k

variable (π a ξ d e e' L Q) in
structure Spot where
  T : Type
  [commRing : CommRing T]
  [algebra : Algebra (LocalRingAtPrime p) T]
  [finite : Module.Finite (LocalRingAtPrime p) T]
  (v u x : T)
  mul : v * (x - u ^ (p : ℕ)) = 1
  u_pow : (u - algebraMap _ _ a) ^ d = 0
  x_pow : (x - algebraMap _ _ ξ) ^ e' = 0
  out : T →ₗ[LocalRingAtPrime p] Fin L → Fin Q → LocalRingAtPrime p
  eq (F) : ofOper (valAt π (Ring.inverse (ξ - a)) e) (ev π a d L Q F) = out (value _ L Q u ((π • v) ^ ·) F)

attribute [instance] Spot.commRing Spot.algebra Spot.finite

theorem nonempty_spot (o : Associated π (p : ℕ)) (h : IsUnit (ξ - a)) (l : d + p * e ≤ p * e') : Nonempty (Spot π a ξ d e e' L Q) := by
  let m := (X - C (algebraMap _ (Jet p a d) (Ring.inverse (ξ - a)))) ^ e
  have monic : m.Monic := (monic_X_sub_C _).pow e
  let T := AdjoinRoot m; let z : T := AdjoinRoot.root m; let u : T := algebraMap _ _ (Jet.var p a d); let φ := algebraMap (LocalRingAtPrime p) T
  have := monic.finite_adjoinRoot; have : Module.Finite (LocalRingAtPrime p) T := .trans (Jet p a d) _
  have nz : (z - φ (Ring.inverse (ξ - a))) ^ e = 0 := by
    have := (AdjoinRoot.aeval_eq m).trans (AdjoinRoot.mk_self (f := m)); rwa [map_pow, map_sub, aeval_X, aeval_C] at this
  have nu : (u - φ a) ^ d = 0 := Jet.map_var_pow (IsScalarTower.toAlgHom (LocalRingAtPrime p) _ T)
  obtain ⟨z', i⟩ := (sub_add_cancel z _ ▸ IsNilpotent.isUnit_add_right_of_commute ⟨e, nz⟩ (h.ringInverse.map φ) (.all ..) : IsUnit z).exists_left_inv
  obtain ⟨w, k⟩ : ∃ w, w * (1 + aeval u (fermat π a) * (φ π * z)) = 1 := IsUnit.exists_left_inv <| by_contra fun n => by
    obtain ⟨I, x, m⟩ := exists_max_ideal_of_mem_nonunits n
    have : π ∈ I.comap φ := by
      rw [IsLocalRing.eq_maximalIdeal (I.isMaximal_comap_of_isIntegral_of_isMaximal φ (algebraMap_isIntegral_iff.2 inferInstance)), Ideal.mem_iff_of_associated o]
      simpa using LocalRingAtPrime.not_isUnit_prime (p := p)
    exact x.ne_top (I.eq_top_iff_one.2 ((add_mem_cancel_right (I.mul_mem_left _ (I.mul_mem_right _ this))).1 m))
  have f := congrArg (aeval u) (mul_fermat o a); simp only [map_mul, map_sub, map_add, map_pow, aeval_C, aeval_X] at f
  refine ⟨T, w * z, u, z' + φ a + (u - φ a) ^ (p : ℕ), by linear_combination k + w * i - w * z * f, nu, ?_,
    ofPoly L Q ∘ₗ (AdjoinRoot.modByMonicHom monic).restrictScalars _ ∘ₗ .mulLeft _ ((1 + aeval u (fermat π a) * (φ π * z)) ^ (L - 1)), fun F => ?_⟩
  · have c := congrArg φ (Ring.inverse_mul_cancel _ h); rw [map_mul, map_one, map_sub] at c
    obtain ⟨e', rfl⟩ := exists_add_of_le (Nat.le_of_mul_le_mul_left (le_of_add_le_right l) p.2.pos)
    rw [add_sub_right_comm]; refine (Commute.all ..).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero ?_ ?_ (Nat.le_succ _)
    · exact zero_dvd_iff.1 (nz ▸ pow_dvd_pow_of_dvd ⟨z' * (φ a - φ ξ), by linear_combination (φ ξ - φ a) * i - z' * c⟩ _)
    · rw [← pow_mul]; exact pow_eq_zero_of_le (by linarith) nu
  rw [ev_apply, valAt_ofPoly (degree_moebius F), valAt_apply, ← AdjoinRoot.modByMonicHom_mk monic, ← AdjoinRoot.aeval_eq, aeval_comp]
  refine congrArg (fun x : T => ofPoly L Q (AdjoinRoot.modByMonicHom monic x)) ?_
  rw [map_mul, aeval_C, aeval_X]; exact aeval_moebius (T := T) k F

variable {ρ : Type} {y z : ρ → LocalRingAtPrime p} {m : LocalRingAtPrime p} {U : Submodule (LocalRingAtPrime p) (Fin L → Fin Q → LocalRingAtPrime p)} {V : Submodule (LocalRingAtPrime p) (Fin Q → LocalRingAtPrime p)}

variable (π ξ d e e' y z m U V) in
def Factors : Prop := ∃ G : ρ → End (LocalRingAtPrime p) (Fin L → Fin Q → LocalRingAtPrime p), (∀ r, ∀ F ∈ coeffs L (jet Q (z r) d).ker, G r F = 0) ∧
  ∀ F ∈ U, ∃ F' ∈ coeffs L V ⊓ .pi {l | e' ≤ l.1} fun _ => ⊥, ∀ r, ∃ w, m • w = ofOper (valAt π (Ring.inverse (ξ - y r)) e) (ev π (y r) d L Q F) - G r F'

variable (P : ∀ r, Spot π (y r) ξ d e e' L Q) (l : e' ≤ L)
include P l

theorem factors_of_mem {k q : ∀ r, (P r).T} (n : ∀ r, (k r - algebraMap _ _ (z r)) ^ d = 0) (h : ∀ F ∈ U,
    ∃ f ∈ V.map (evalAt _ Q k) * (Algebra.adjoin (LocalRingAtPrime p) {fun r => (P r).x}).toSubmodule ⊔ (m • .id : End (LocalRingAtPrime p) _).range,
      q * f = value _ L Q (fun r => (P r).u) ((π • fun r => (P r).v) ^ ·) F) : Factors π ξ d e e' y z m U V := by
  let x (r) := (P r).x
  have : V.map (evalAt _ Q k) * (Algebra.adjoin (LocalRingAtPrime p) {x}).toSubmodule ≤ (coeffs L V ⊓ .pi {l | e' ≤ l.1} fun _ => ⊥).map (value _ L Q k (x ^ ·)) := by
    rw [Submodule.mul_le]; rintro _ ⟨v, m, rfl⟩ f h
    obtain ⟨g, rfl⟩ := (range_evalAt_cutAt x l).ge (mem_below_of_pow (c := ξ) (funext fun r => (P r).x_pow) h)
    refine ⟨fun l => cutAt _ L e' g l • v, ⟨fun _ _ => V.smul_mem _ m, by simp +contextual⟩, ?_⟩
    rw [value_apply, LinearMap.comp_apply, evalAt.eq_1 _ L, Fintype.linearCombination_apply, mul_sum]; simp only [map_smul, smul_mul_assoc, mul_smul_comm]
  refine ⟨fun r => (P r).out ∘ₗ .mulLeft _ (q r) ∘ₗ value _ L Q (k r) (x r ^ ·), fun r F m => ?_, fun F m => ?_⟩
  · have (l : _) := map_evalAt (Jet.lift (n r)) (Jet.var ..) (F l)
    simp only [LinearMap.mem_ker.1 (mem_coeffs.1 m _), map_zero, Jet.lift_var] at this; simp [value_apply, ← this]
  obtain ⟨_, m, e⟩ := h F m; obtain ⟨_, a, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 m; obtain ⟨F', b, rfl⟩ := this a
  refine ⟨F', b, fun r => ⟨(P r).out (q r * w r), ?_⟩⟩
  have e := congrArg (Pi.evalAlgHom (LocalRingAtPrime p) _ r) e; rw [map_mul, map_add, map_value, map_value] at e
  simp only [Pi.evalAlgHom_apply, Pi.pow_apply, Pi.smul_apply] at e; simp [(P r).eq, ← e, mul_add]

theorem factors_plain {w w' : ℕ} (h : w + p * L ≤ w') (fit : w' ≤ Q) : Factors π ξ d e e' y y m (coeffs L (cutAt _ Q w).range) (cutAt _ Q w').range := by
  refine factors_of_mem P l (q := (fun r => (P r).v) ^ L) (fun r => (P r).u_pow) fun F m => ?_
  set u := fun r => (P r).u; set x := fun r => (P r).x; set v := fun r => (P r).v
  have e : v * (x - u ^ (p : ℕ)) = 1 := funext fun r => (P r).mul
  refine ⟨(x - u ^ (p : ℕ)) ^ L * _, Submodule.mem_sup_left ?_, by rw [← mul_assoc, ← mul_pow, e, one_pow, one_mul]⟩
  rw [value_apply, mul_sum, ← LinearMap.range_comp, range_evalAt_cutAt _ fit]; refine sum_mem fun l _ => ?_
  rw [mul_left_comm, ← pow_sub_mul_pow _ l.2.le, mul_assoc, ← mul_pow, mul_smul_comm, mul_comm _ v, e, _root_.smul_pow, one_pow, mul_smul_comm, mul_smul_comm,
    mul_one, sub_pow, evalAt, Fintype.linearCombination_apply, sum_mul_sum]
  refine Submodule.smul_mem _ _ (sum_mem fun k _ => sum_mem fun j _ => ?_)
  obtain b | b := le_or_gt w k; simp [mem_range_cutAt.1 (mem_coeffs.1 m l) k b]
  convert Submodule.smul_mem _ (F l k * (-1) ^ (j + (L - l)) * (L - l).choose j) (Submodule.mul_mem_mul (N := (Algebra.adjoin (LocalRingAtPrime p) {x}).toSubmodule)
    (pow_mem_below (x := u) (a := k + p * (L - l - j)) (lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le b (Nat.mul_le_mul_left _ (by omega))) h)) (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton _ x) j)) using 1
  simp only [Algebra.smul_def, map_mul, map_pow, map_neg, map_one, map_natCast]; ring

theorem factors_sections [Finite ρ] {c m : ℕ} (nat : ξ = c) (o : Associated π (p : ℕ)) (apart : ∀ r, IsUnit (ξ - y r)) (h : ContainsScaledPolynomials p m V) :
    Factors π ξ d e e' y (fun r => LocalRingAtPrime.muInv p * Ring.inverse (ξ - y r)) ((p : ℕ) ^ m) ((sections π L Q).map (((p : ℕ) : LocalRingAtPrime p) ^ (e' + e') • .id)) V := by
  subst nat
  choose w hw using fun r => (show IsUnit ((P r).u - c) by
    simpa using IsNilpotent.isUnit_add_right_of_commute ⟨d, (P r).u_pow⟩ ((apart r).neg.map (algebraMap _ (P r).T)) (.all ..)).exists_left_inv
  refine factors_of_mem P l (k := (LocalRingAtPrime.muInv p).1 • -w) (q := (((fun r => (P r).u) - c) ^ (p : ℕ)) ^ e') (fun r => zero_dvd_iff.1 <| (P r).u_pow ▸ pow_dvd_pow_of_dvd
    ⟨-(w r * algebraMap _ _ (LocalRingAtPrime.muInv p * Ring.inverse (c - y r))), ?_⟩ _) ?_
  · have k := congrArg (algebraMap _ (P r).T) (Ring.inverse_mul_cancel _ (apart r)); simp only [map_mul, map_sub, map_natCast, map_one] at k
    rw [Pi.smul_apply, Pi.neg_apply, Algebra.smul_def, map_mul]
    linear_combination algebraMap _ _ (LocalRingAtPrime.muInv p).1 * (w r * k + algebraMap _ _ (Ring.inverse (c - y r)) * hw r)
  rintro _ ⟨F, mem, rfl⟩
  set u := fun r => (P r).u; set x := fun r => (P r).x; set v := fun r => (P r).v
  let W := V.map (evalAt _ Q ((LocalRingAtPrime.muInv p).1 • -w)) * (Algebra.adjoin (LocalRingAtPrime p) {x}).toSubmodule ⊔ (((p : ℕ) : LocalRingAtPrime p) ^ m • .id : End (LocalRingAtPrime p) _).range
  have e : v * (x - u ^ (p : ℕ)) = 1 := funext fun r => (P r).mul
  have hw : w * (u - c) = 1 := funext hw
  let G : Submonoid (∀ r, (P r).T) := ⟨⟨{f | ∃ i k j : ℕ, k ≤ p * i ∧ f = (p : ℕ) ^ i * (-w) ^ k * x ^ j}, by
    rintro _ _ ⟨i, k, j, l, rfl⟩ ⟨i', k', j', l', rfl⟩; exact ⟨i + i', k + k', j + j', by linarith, by ring⟩⟩, 0, 0, 0, by simp⟩
  let S := Algebra.adjoin (LocalRingAtPrime p) (G : Set (∀ r, (P r).T))
  have gen (j) : ∀ k ≤ (p : ℕ), j ≤ k → (p : ℕ) * w ^ k * u ^ j ∈ S := by
    induction j with
    | zero =>
      intro k l _
      convert S.mul_mem (Algebra.subset_adjoin ⟨1, k, 0, by simpa, rfl⟩) (pow_mem (neg_mem S.one_mem) k) using 1
      simp [mul_assoc, ← mul_pow]
    | succ j ih =>
      rintro (_ | k) l h; omega
      convert add_mem (ih k (by omega) (by omega)) (mul_mem (ih _ l (by omega)) (natCast_mem S c)) using 1
      linear_combination (p : ℕ) * w ^ k * u ^ j * hw
  have le : S.toSubmodule ≤ W := (Algebra.adjoin_toSubmodule_le _).2 <| by
    rw [G.closure_eq]; rintro _ ⟨i, k, j, le, rfl⟩
    obtain lt | ge := lt_or_ge i m
    · obtain ⟨_, m⟩ := h i lt k le
      exact Submodule.mem_sup_left (Submodule.mul_mem_mul ⟨_, V.smul_mem ((LocalRingAtPrime.muInv p)⁻¹.1 ^ k) m, by
        rw [map_smul, map_smul, evalAt_single, smul_comm, ← _root_.smul_pow, smul_smul, Units.inv_mul, one_smul, Algebra.smul_def, map_pow, map_natCast]⟩
        (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton _ x) j))
    obtain ⟨i, rfl⟩ := exists_add_of_le ge
    refine Submodule.mem_sup_right ⟨(p : ℕ) ^ i * (-w) ^ k * x ^ j, ?_⟩
    rw [LinearMap.smul_apply, LinearMap.id_apply, Algebra.smul_def, map_pow, map_natCast]; ring
  obtain ⟨b, rfl⟩ := o.symm.dvd
  refine ⟨_, le <| mul_mem_of_mem_ring (S := S) (l := 1) (m := p) (e := e') (t := (p : ℕ) * v) (u := x) (x := u) (w := w ^ (p : ℕ)) (y := c) p.2 ⟨0, rfl⟩ ⟨1, (pow_one _).symm⟩
    (funext fun r => by simpa using (P r).x_pow) (by rw [pow_one]; exact .of_mul_eq_one_right _ e) (by rw [pow_one, mul_assoc, e, mul_one])
    (by rw [← mul_pow, hw, one_pow]) (Algebra.subset_adjoin ⟨0, 0, 1, by simp⟩) (gen · _ le_rfl) <|
      ring_le (fun i j k h l => ?_) (mem_sections.1 mem _ (((p : ℕ) * b) • v) u x (by rw [smul_mul_assoc, e, Algebra.algebraMap_eq_smul_one])), ?_⟩
  · convert Submodule.smul_mem _ (b ^ i) (ring_mono e'.zero_le (mem_ring (R := LocalRingAtPrime p) (t := (p : ℕ) * v) (u := x) (x := u) i h l)) using 1
    simp only [Algebra.smul_def, map_mul, map_pow, map_natCast]; ring
  have := congrArg (fun x => (x ^ (p : ℕ)) ^ e') hw; simp only [mul_pow, one_pow] at this
  rw [LinearMap.smul_apply, LinearMap.id_apply, map_smul]; generalize value _ L Q u _ F = f
  rw [Algebra.smul_def, map_pow, map_natCast]; linear_combination (p : ℕ) ^ (e' + e') * f * this

end RankTwoForms.Component.JetRanks
