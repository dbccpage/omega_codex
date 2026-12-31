import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.TwoVariablePolynomials
import Gln.GaussianModel.RankTwo.Points.Grid.Action.LocalRingMatrices

noncomputable section
namespace RankTwoForms.Component.JetRanks
open Finset Polynomial Points.Grid
open Module (End)
open scoped Classical

section
variable {Z A A' V : Type} [CommRing Z] [CommRing A] [Algebra Z A] [CommRing A'] [Algebra Z A'] [AddCommGroup V] [Module Z V] {L L' Q k w w' : ℕ}

variable (Z L V) in
def deep (k : ℕ) : Submodule Z (Fin L → V) := .pi {l | l.1 < k} fun _ => ⊥

variable (L) in
def coeffs (U : Submodule Z V) : Submodule Z (Fin L → V) := .pi .univ fun _ => U

@[simp] theorem mem_deep {F} : F ∈ deep Z V L k ↔ ∀ l : Fin L, l < k → F l = 0 := .rfl
@[simp] theorem mem_coeffs {U : Submodule Z V} {F} : F ∈ coeffs L U ↔ ∀ l, F l ∈ U := by simp [coeffs]

theorem mem_range_cutAt {v} : v ∈ (cutAt Z Q w).range ↔ ∀ k : Fin Q, w ≤ k → v k = 0 :=
  ⟨by rintro ⟨v, rfl⟩ k h; simp [h], fun h => ⟨v, by ext k; simpa [eq_comm] using h k⟩⟩

theorem aeval_ofFn (y : A) (v) : aeval y (ofFn Q v) = evalAt Z Q y v := by
  simp [ofFn_eq_sum_monomial, evalAt, Fintype.linearCombination_apply, Algebra.smul_def]

theorem ofFn_toFn {f : Z[X]} (h : f.degree < Q) : ofFn Q (toFn Q f) = f := by
  by_cases z : f = 0; simp [z]; exact ofFn_comp_toFn_eq_id_of_natDegree_lt ((natDegree_lt_iff_degree_lt z).2 h)

theorem degree_mul_lt {e f : Z[X]} (h : f.degree < w) (l : e.natDegree + w ≤ w') : (e * f).degree < w' := by
  by_cases z : f = 0; simp [z]
  have := (natDegree_lt_iff_degree_lt z).2 h
  exact degree_le_natDegree.trans_lt (mod_cast natDegree_mul_le.trans_lt (by omega))

theorem exists_mul (e : Z[X]) (l : e.natDegree + w ≤ w') (l' : w' ≤ Q) : ∃ a : End Z (Fin Q → Z), ∀ v ∈ (cutAt Z Q w).range,
    a v ∈ (cutAt Z Q w').range ∧ ofFn Q (a v) = e * ofFn Q v := by
  refine ⟨toFn Q ∘ₗ .mulLeft Z e ∘ₗ ofFn Q, fun v m => ?_⟩
  rw [mem_range_cutAt] at m ⊢
  have := degree_mul_lt (f := ofFn Q v) ((degree_lt_iff_coeff_zero ..).2 fun k h => by obtain n | n := lt_or_ge k Q <;> simp [*]) l
  exact ⟨fun k h => (degree_lt_iff_coeff_zero ..).1 this k h, ofFn_toFn (this.trans_le (mod_cast l'))⟩

variable (Z L Q) in
def value (y : A) (b : ℕ → A) : (Fin L → Fin Q → Z) →ₗ[Z] A := ∑ l : Fin L, .mulRight Z (b l) ∘ₗ evalAt Z Q y ∘ₗ .proj l

theorem value_apply (y : A) (b F) : value Z L Q y b F = ∑ l, evalAt Z Q y (F l) * b l := by simp [value]

theorem map_value (φ : A →ₐ[Z] A') (y b F) : φ (value Z L Q y b F) = value Z L Q (φ y) (φ <| b ·) F := by simp [value_apply, map_evalAt]

theorem value_single (y : A) (b l v) : value Z L Q y b (Pi.single l v) = evalAt Z Q y v * b l := by
  rw [value_apply, Fintype.sum_eq_single l] <;> simp +contextual

theorem evalAt_C (y : A) (v) : evalAt Z Q (C y) v = C (evalAt Z Q y v) := (map_evalAt CAlgHom y v).symm

theorem ofOper_apply (T : Z[X] →ₗ[Z] Z[X]) (F : Fin L → Fin Q → Z) (l : Fin L') (k) : ofOper T F l k = (T (ofFn L (F · k))).coeff l := by
  simp [ofOper, ofFn_eq_sum_monomial, ← smul_X_eq_monomial, mul_comm]

theorem raise_apply (F : Fin L → V) (l : Fin L') : ofOper (X ^ k * · : Z[X] → _) F l = if h : k ≤ l ∧ l - k < L then F ⟨_, h.2⟩ else 0 := by
  simp only [ofOper, ofMatrix_apply, Matrix.of_apply, ← pow_add, coeff_X_pow, ite_smul, one_smul, zero_smul]
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨_, h.2⟩] <;> grind
  · exact sum_eq_zero (by grind)

theorem value_raise (y : A) (b F) (h : k + L ≤ L') : value Z L' Q y b (ofOper (X ^ k * · : Z[X] → _) F) = value Z L Q y (b <| k + ·) F := by
  simp only [value_apply, ofOper, ofMatrix_apply, Matrix.of_apply, ← pow_add, coeff_X_pow, map_sum, sum_mul]
  rw [sum_comm]; congr 1 with l
  rw [Fintype.sum_eq_single ⟨k + l, by omega⟩] <;> simp +contextual [Fin.ext_iff]

end

variable {p : RayPrime} {π a : LocalRingAtPrime p} {d L L' Q k : ℕ}

def fermat (π a : LocalRingAtPrime p) : (LocalRingAtPrime p)[X] := Classical.epsilon (C π * · = (X - C a) ^ (p : ℕ) + C a - X ^ (p : ℕ))

theorem mul_fermat (h : Associated π (p : ℕ)) (a) : C π * fermat π a = (X - C a) ^ (p : ℕ) + C a - X ^ (p : ℕ) := by
  obtain ⟨m, c, -, e, -⟩ := Action.exists_int 1 (-a)
  have := Fact.mk p.2
  obtain ⟨k, f⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (m ^ (p : ℕ) - m) p).1 (by simp)
  obtain ⟨r, s⟩ := exists_add_pow_prime_eq p.2 (X : (LocalRingAtPrime p)[X]) (-C a)
  obtain ⟨q, t⟩ := sub_dvd_pow_sub_pow (-C a) m p
  have e := congrArg C e; have f := congrArg (Int.cast : ℤ → (LocalRingAtPrime p)[X]) f
  simp only [map_neg, map_add, map_intCast, map_mul, pow_one, map_natCast] at e; push_cast at f
  obtain ⟨g, e⟩ : C π ∣ (X - C a) ^ (p : ℕ) + C a - X ^ (p : ℕ) := (_root_.map_dvd C h.dvd).trans ⟨-X * C a * r + C c * (q - 1) + (k : (LocalRingAtPrime p)[X]), by
    rw [map_natCast, sub_eq_add_neg X]; linear_combination s + t + f + (q - 1) * e⟩
  exact Classical.epsilon_spec (p := (C π * · = _)) ⟨g, e.symm⟩

variable (Q a d) in
def remainder : Jet p a d →ₗ[LocalRingAtPrime p] Fin Q → LocalRingAtPrime p := toFn Q ∘ₗ AdjoinRoot.modByMonicHom ((monic_X_sub_C a).pow d)

theorem remainder_aeval (f) : remainder a d Q (aeval (Jet.var ..) f) = toFn Q (f %ₘ (X - C a) ^ d) :=
  congrArg (remainder a d Q) (AdjoinRoot.aeval_eq f)

theorem degree_mod_lt {A : Type} [CommRing A] (f : A[X]) (a : A) (d : ℕ) : (f %ₘ (X - C a) ^ d).degree < d := by
  nontriviality A; simpa [((monic_X_sub_C a).pow d).ne_zero, degree_eq_natDegree, (monic_X_sub_C a).natDegree_pow] using degree_modByMonic_lt f ((monic_X_sub_C a).pow d)

theorem jet_remainder (h : d ≤ Q) (s) : jet Q a d (remainder a d Q s) = s := by
  obtain ⟨v, rfl⟩ := jet_surjective h s
  rw [jet, ← aeval_ofFn _ v, remainder_aeval, ← aeval_ofFn, ofFn_toFn ((degree_mod_lt ..).trans_le (mod_cast h)), aeval_modByMonic_eq_self_of_root]
  simpa using Jet.var_pow

variable (Q) in
def mulJet (s : Jet p a d) : End (LocalRingAtPrime p) (Fin Q → LocalRingAtPrime p) := remainder a d Q ∘ₗ .mulLeft _ s ∘ₗ jet Q a d

variable (L Q) in
def ofPoly : (Jet p a d)[X] →ₗ[LocalRingAtPrime p] Fin L → Fin Q → LocalRingAtPrime p := .pi fun l => remainder a d Q ∘ₗ (lcoeff _ l).restrictScalars _

theorem ofPoly_apply (f l) : ofPoly L Q f l = remainder a d Q (f.coeff l) := rfl

theorem ofPoly_congr {f g : (Jet p a d)[X]} (h : X ^ L ∣ f - g) : ofPoly L Q f = ofPoly L Q g :=
  funext fun l => congrArg (remainder a d Q) (by simpa [sub_eq_zero] using X_pow_dvd_iff.1 h l l.2)

theorem mulJet_ofPoly (h : d ≤ Q) (s : Jet p a d) (f) : (mulJet Q s).compLeft _ (ofPoly L Q f) = ofPoly L Q (C s * f) := by
  ext l : 1; simp [ofPoly_apply, mulJet, jet_remainder h]

theorem ofOper_ofPoly {T : (LocalRingAtPrime p)[X] → (LocalRingAtPrime p)[X]} (T' : End (Jet p a d) (Jet p a d)[X]) (e : ∀ n, T' (X ^ n) = (T (X ^ n)).map (algebraMap ..)) {f : (Jet p a d)[X]}
    (h : f.degree < L) : ofOper T (ofPoly L Q f) = ofPoly L' Q (T' f) := by
  conv_rhs => rw [← ofFn_toFn h]
  ext l : 1; simp [ofOper, ofPoly_apply, ofFn_eq_sum_monomial, ← smul_X_eq_monomial, e, toFn, mul_comm _ (algebraMap _ _ _), ← Algebra.smul_def]

variable (a d L Q) in
abbrev toPoly := value (LocalRingAtPrime p) L Q (C (Jet.var p a d)) (X ^ ·)

theorem coeff_toPoly (F) (l : Fin L) : (toPoly a d L Q F).coeff l = jet Q a d (F l) := by simp [value_apply, evalAt_C, Fin.val_inj]

theorem toPoly_eq (F) : toPoly a d L Q F = ofFn L fun l => jet Q a d (F l) := by simp [value_apply, evalAt_C, ofFn_eq_sum_monomial, C_mul_X_pow_eq_monomial]

theorem degree_toPoly (F) : (toPoly a d L Q F).degree < L := toPoly_eq (a := a) (d := d) F ▸ ofFn_degree_lt _

theorem ofPoly_toPoly (F) : ofPoly L Q (toPoly a d L Q F) = (mulJet Q (1 : Jet p a d)).compLeft _ F := by ext l : 1; simp [ofPoly_apply, coeff_toPoly, mulJet]

theorem toPoly_ofPoly (h : d ≤ Q) {f : (Jet p a d)[X]} (l : f.degree < L) : toPoly a d L Q (ofPoly L Q f) = f := by
  simp only [toPoly_eq, ofPoly_apply, jet_remainder h]; exact ofFn_toFn l

theorem dvd_toPoly_ofPoly (h : d ≤ Q) (f) : X ^ L ∣ toPoly a d L Q (ofPoly L Q f) - f := X_pow_dvd_iff.2 fun l m => by
  rw [coeff_sub, coeff_toPoly _ ⟨l, m⟩, ofPoly_apply, jet_remainder h, sub_self]

variable (L Q) in
def mulPoly (u : (Jet p a d)[X]) : End (LocalRingAtPrime p) (Fin L → Fin Q → LocalRingAtPrime p) := ofPoly L Q ∘ₗ .mulLeft _ u ∘ₗ toPoly a d L Q

theorem mulPoly_ofPoly (h : d ≤ Q) (u f : (Jet p a d)[X]) : mulPoly L Q u (ofPoly L Q f) = ofPoly L Q (u * f) :=
  ofPoly_congr (f := u * _) (mul_sub u .. ▸ (dvd_toPoly_ofPoly h f).mul_left u)

theorem dvd_value {F} (m : F ∈ deep (LocalRingAtPrime p) _ L k) (y) {b : ℕ → (Jet p a d)[X]} (h : ∀ l, X ^ l ∣ b l) : X ^ k ∣ value (LocalRingAtPrime p) L Q y b F :=
  value_apply y b F ▸ dvd_sum fun l _ => by
    obtain n | n := lt_or_ge l.1 k; simp [mem_deep.1 m l n]; exact ((pow_dvd_pow X n).trans (h l)).mul_left _

theorem ofPoly_mem_deep {f : (Jet p a d)[X]} (h : X ^ k ∣ f) : ofPoly L Q f ∈ deep (LocalRingAtPrime p) _ L k :=
  mem_deep.2 fun l n => by rw [ofPoly_apply, X_pow_dvd_iff.1 h l n, map_zero]

variable (π a d) in
def denom : (Jet p a d)[X] := 1 + C (aeval (Jet.var ..) (fermat π a)) * X

variable (π a d L Q) in
abbrev moebius := value (LocalRingAtPrime p) L Q (C (Jet.var p a d)) fun l => X ^ l * denom π a d ^ (L - 1 - l)

variable (π a d L Q) in
def ev : End (LocalRingAtPrime p) (Fin L → Fin Q → LocalRingAtPrime p) := ofPoly L Q ∘ₗ moebius π a d L Q

theorem ev_apply (F) : ev π a d L Q F = ofPoly L Q (moebius π a d L Q F) := rfl

theorem degree_moebius (F) : (moebius π a d L Q F).degree < L := by
  rw [← mem_degreeLT, value_apply]; refine sum_mem fun l _ => ?_
  rw [evalAt_C, ← smul_eq_C_mul]; refine Submodule.smul_mem _ _ (mem_degreeLT.2 (degree_le_natDegree.trans_lt ?_))
  have : (denom π a d).natDegree ≤ 1 := by unfold denom; compute_degree
  exact mod_cast (natDegree_mul_le_of_le (natDegree_X_pow_le l) (natDegree_pow_le_of_le _ this)).trans_lt (by omega)

theorem ev_mem_deep {F} (m : F ∈ deep (LocalRingAtPrime p) _ L k) : ev π a d L Q F ∈ deep (LocalRingAtPrime p) _ L k := ofPoly_mem_deep (dvd_value m _ fun _ => dvd_mul_right ..)

theorem ev_of_jet (h : d ≤ Q) {F F' s} (e : ∀ l, jet Q a d (F l) = s * jet Q a d (F' l)) : ev π a d L Q F = (mulJet Q s).compLeft _ (ev π a d L Q F') := by
  simp only [ev_apply, mulJet_ofPoly h, value_apply, evalAt_C, e, C_mul, mul_sum, mul_assoc]

theorem exists_ev (h : d ≤ Q) {F} (m : F ∈ deep (LocalRingAtPrime p) _ L k) :
    (mulJet Q (1 : Jet p a d)).compLeft _ F ∈ (deep (LocalRingAtPrime p) _ L k ⊓ coeffs L (cutAt _ Q d).range).map (ev π a d L Q) := by
  rw [ev, Submodule.map_comp, ← ofPoly_toPoly]; apply Submodule.mem_map_of_mem
  set U := Submodule.map (moebius π a d L Q) _
  have (n : ℕ) : ∀ (l i : ℕ) (s : Jet p a d), k ≤ l → l + i + n + 1 = L → C s * (X ^ l * denom π a d ^ i) ∈ U := by
    induction n with intro l i s le e
    | zero =>
      obtain ⟨v, rfl⟩ := (range_evalAt_cutAt _ h).ge (Jet.mem_below s)
      refine ⟨Pi.single ⟨l, by omega⟩ (cutAt _ Q d v), ⟨mem_deep.2 (by grind), mem_coeffs.2 fun _ => ?_⟩, ?_⟩
      · rw [Pi.single_apply]; split_ifs; exacts [⟨v, rfl⟩, zero_mem _]
      · rw [value_single, evalAt_C]; congr; grind
    | succ n ih =>
      convert sub_mem (ih l (i + 1) s le (by omega)) (ih (l + 1) i (s * aeval (Jet.var ..) (fermat π a)) (by omega) (by omega)) using 1
      rw [pow_succ]; generalize denom π a d ^ i = q; rw [denom, C_mul]; ring
  rw [value_apply]; refine sum_mem fun l _ => ?_
  obtain n | n := lt_or_ge l.1 k; simp [mem_deep.1 m l n]
  simpa [evalAt_C] using this (L - 1 - l) l 0 _ n (by omega)

theorem exists_ev_raise (h : d ≤ Q) (l : k + L ≤ L') : ∃ u v : (Jet p a d)[X], ∀ F,
    ev π a d L' Q (ofOper (X ^ k * · : (LocalRingAtPrime p)[X] → _) F) = mulPoly L' Q u (ofOper (X ^ k * · : (LocalRingAtPrime p)[X] → _) (ev π a d L Q F)) ∧
    ofOper (X ^ k * · : (LocalRingAtPrime p)[X] → _) (ev π a d L Q F) = mulPoly L' Q v (ev π a d L' Q (ofOper (X ^ k * · : (LocalRingAtPrime p)[X] → _) F)) := by
  obtain ⟨v, w, e⟩ := (show IsCoprime (denom π a d) X from isCoprime_one_left.add_mul_right_left _).pow (m := L' - k - L) (n := L')
  refine ⟨denom π a d ^ (L' - k - L), v, fun F => ?_⟩
  have : moebius π a d L' Q (ofOper (X ^ k * · : (LocalRingAtPrime p)[X] → _) F) = denom π a d ^ (L' - k - L) * (X ^ k * moebius π a d L Q F) := by
    simp only [value_raise _ _ _ l]; simp only [value_apply, mul_sum]; congr 1 with i : 1
    rw [show L' - 1 - (k + i) = L' - k - L + (L - 1 - i) by omega]; ring
  rw [ev_apply, ev_apply, this, ofOper_ofPoly (.mulLeft _ (X ^ k)) (by simp) (degree_moebius F), mulPoly_ofPoly h, mulPoly_ofPoly h]
  exact ⟨rfl, ofPoly_congr ⟨w * (X ^ k * moebius π a d L Q F), by rw [LinearMap.mulLeft_apply]; linear_combination -(X ^ k * moebius π a d L Q F) * e⟩⟩

def valAt {A : Type} [CommRing A] (π ζ : A) (e : ℕ) : End A A[X] := modByMonicHom ((X - C ζ) ^ e) ∘ₗ (aeval (C π * X)).toLinearMap

theorem valAt_apply {A : Type} [CommRing A] (π ζ : A) (e f) : valAt π ζ e f = f.comp (C π * X) %ₘ (X - C ζ) ^ e := rfl

variable {ζ : LocalRingAtPrime p} {e : ℕ}

theorem valAt_ofPoly {f : (Jet p a d)[X]} (h : f.degree < L) :
    ofOper (valAt π ζ e) (ofPoly L Q f) = ofPoly L Q (valAt (algebraMap _ _ π) (algebraMap _ _ ζ) e f) :=
  ofOper_ofPoly _ (by simp [valAt_apply, map_modByMonic _ ((monic_X_sub_C ζ).pow e)]) h

theorem valAt_mulPoly (h : d ≤ Q) (l : e ≤ L) (o : Associated π (p : ℕ)) (u : (Jet p a d)[X]) : ∃ G : End (LocalRingAtPrime p) (Fin L → Fin Q → LocalRingAtPrime p), ∀ F, ∃ w,
    ofOper (valAt π ζ e) (mulPoly L Q u F) = G (ofOper (valAt π ζ e) ((mulJet Q (1 : Jet p a d)).compLeft _ F)) + ((p : ℕ) : LocalRingAtPrime p) ^ L • w := by
  let π' := algebraMap _ (Jet p a d) π; let m := (X - C (algebraMap _ (Jet p a d) ζ)) ^ e
  refine ⟨ofPoly L Q ∘ₗ (modByMonicHom m).restrictScalars _ ∘ₗ .mulLeft _ (u.comp (C π' * X)) ∘ₗ toPoly a d L Q, fun F => ?_⟩
  obtain ⟨q, eq⟩ := dvd_toPoly_ofPoly (L := L) h (u * toPoly a d L Q F)
  obtain ⟨c, o⟩ := o.symm.dvd
  use ofPoly L Q ((C (algebraMap _ _ c) * X) ^ L * q.comp (C π' * X) %ₘ m)
  rw [← ofPoly_toPoly, show mulPoly L Q u F = _ from (ofPoly_congr ⟨q, eq⟩).symm, valAt_ofPoly (degree_toPoly _), valAt_ofPoly (degree_toPoly _)]
  simp only [LinearMap.comp_apply, valAt_apply]
  rw [toPoly_ofPoly h ((degree_mod_lt ..).trans_le (mod_cast l)), ← map_smul, ← map_add, ← algebraMap_smul (Jet p a d), ← smul_modByMonic]
  refine congrArg _ ((modByMonic_eq_of_dvd_sub ((monic_X_sub_C _).pow e) ?_).trans (add_modByMonic ..))
  convert (dvd_modByMonic_sub ((toPoly a d L Q F).comp (C π' * X)) m).mul_left (-u.comp (C π' * X)) using 1
  rw [eq_add_of_sub_eq eq]; simp only [LinearMap.mulLeft_apply, add_comp, mul_comp, X_pow_comp, smul_eq_C_mul, π', m, o, map_mul, map_pow]; ring

theorem valAt_eq (f) : valAt π ζ e f = (f %ₘ (X - C (π * ζ)) ^ e).comp (C π * X) := by
  refine (div_modByMonic_unique (C π ^ e * (f /ₘ (X - C (π * ζ)) ^ e).comp (C π * X)) _ ((monic_X_sub_C _).pow e) ⟨?_, ?_⟩).2
  · refine .trans ?_ (congrArg (comp · (C π * X)) (modByMonic_add_div f ((X - C (π * ζ)) ^ e)))
    simp only [add_comp, mul_comp, pow_comp, sub_comp, X_comp, C_comp, C_mul, ← mul_sub, mul_pow]; ring
  · have := degree_mod_lt f (π * ζ) e
    rw [show ((X - C ζ) ^ e : (LocalRingAtPrime p)[X]).degree = (e : WithBot ℕ) by simp]; rw [degree_lt_iff_coeff_zero] at this ⊢; intro k h; rw [comp_C_mul_X_coeff, this k h, zero_mul]

theorem exists_valAt_rem (o : Associated π (p : ℕ)) : ∃ G H : End (LocalRingAtPrime p) (Fin L → Fin Q → LocalRingAtPrime p), ∀ F : Fin L → Fin Q → LocalRingAtPrime p,
    G (ofOper (· %ₘ (X - C (π * ζ)) ^ e) F) = ofOper (valAt π ζ e) F ∧ H (ofOper (valAt π ζ e) F) = ((p : ℕ) : LocalRingAtPrime p) ^ e • ofOper (· %ₘ (X - C (π * ζ)) ^ e) F := by
  choose! c h using fun l (m : l ≤ e) => pow_dvd_pow_of_dvd_of_le o.dvd m
  refine ⟨.pi fun l => π ^ l.1 • .proj l, .pi fun l => c l • .proj l, fun F => ?_⟩
  constructor <;> ext l : 1 <;> simp only [ofOper, valAt_eq, comp_C_mul_X_coeff, LinearMap.pi_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, Pi.smul_apply, ofMatrix_apply, Matrix.of_apply, Finset.smul_sum, smul_smul] <;> congr! 2
  · ring
  obtain m | m := le_total l.1 e
  · rw [h l m]; ring
  · rw [(degree_lt_iff_coeff_zero ..).1 (degree_mod_lt ..) l m]; simp

theorem exists_lagrange (o : Associated π (p : ℕ)) {α : Type} {s : Finset α} {z : α → LocalRingAtPrime p} (h : ∀ c ∈ s, IsUnit (ζ - z c)) (l : #s * e + e ≤ k) (l' : #s * e + e ≤ L)
    (F : Fin L → Fin Q → LocalRingAtPrime p) : ∃ F' : Fin L → Fin Q → LocalRingAtPrime p, ofOper (L' := L) (valAt π ζ e) F' = ((p : ℕ) : LocalRingAtPrime p) ^ k • ofOper (· %ₘ (X ^ e : (LocalRingAtPrime p)[X])) F ∧
      (∀ c ∈ s, ofOper (L' := L) (valAt π (z c) e) F' = 0) ∧ ∀ z, ∃ w, ((p : ℕ) : LocalRingAtPrime p) ^ k • w = ofOper (L' := L) (valAt π z e) F' := by
  obtain ⟨u, v, b⟩ : IsCoprime ((X - C ζ) ^ e) (∏ c ∈ s, (X - C (z c)) ^ e) := .prod_right fun c m => (isCoprime_X_sub_C_of_isUnit_sub (h c m)).pow
  let f (q) := ofFn L (F · q) %ₘ X ^ e
  let g (q) := (∏ c ∈ s, (X - C (z c)) ^ e) * (v * f q %ₘ (X - C ζ) ^ e)
  have deg (q) := (degree_lt_iff_coeff_zero (g q) (#s * e + e)).1 (degree_mul_lt (degree_mod_lt ..) (by simp [natDegree_prod, X_sub_C_ne_zero]))
  choose! c hc using fun l (m : l ≤ k) => pow_dvd_pow_of_dvd_of_le o.dvd m
  have (z : _) : ofOper (valAt π z e) (fun (l : Fin L) q => c l * (g q).coeff l) = ((p : ℕ) : LocalRingAtPrime p) ^ k • fun (l : Fin L) q => (g q %ₘ (X - C z) ^ e).coeff l := by
    ext i q; rw [ofOper_apply, valAt_apply, Pi.smul_apply, Pi.smul_apply, ← coeff_smul, ← smul_modByMonic]
    refine congrArg (fun f : (LocalRingAtPrime p)[X] => (f %ₘ (X - C z) ^ e).coeff i) (Polynomial.ext fun i => ?_)
    rw [comp_C_mul_X_coeff, coeff_smul]
    obtain m | m := lt_or_ge i (#s * e + e)
    · rw [ofFn_coeff_eq_val_of_lt _ (by omega), hc i (by omega), smul_eq_mul]; ring
    · obtain n | n := lt_or_ge i L <;> simp [n, deg q i m]
  refine ⟨_, (this _).trans ?_, fun c m => ?_, fun z => ⟨_, (this z).symm⟩⟩
  · refine congrArg _ (funext₂ fun i q => ?_); refine .trans (congrArg (coeff · i) ?_) (ofOper_apply (modByMonicHom _) F i q).symm
    obtain ⟨w, r⟩ := dvd_modByMonic_sub (v * f q) ((X - C ζ) ^ e)
    refine (div_modByMonic_unique ((∏ c ∈ s, (X - C (z c)) ^ e) * w - u * f q) (f q) ((monic_X_sub_C _).pow e) ⟨?_, (degree_modByMonic_lt _ (monic_X_pow e)).trans_eq (by simp)⟩).2
    linear_combination -f q * b - (∏ c ∈ s, (X - C (z c)) ^ e) * r
  · rw [this]; ext i q
    simp [(modByMonic_eq_zero_iff_dvd (p := g q) ((monic_X_sub_C (z c)).pow e)).2 ((dvd_prod_of_mem _ m).mul_right _)]

end RankTwoForms.Component.JetRanks
