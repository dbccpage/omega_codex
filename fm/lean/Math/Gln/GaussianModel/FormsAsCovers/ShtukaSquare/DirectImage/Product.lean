import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.ApproximateInclusions
import Gln.GaussianModel.AllRanks.Variety.Amalgam

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal

variable {K F₁ F J J' I σ : Type} [OpField K] [OpField F₁] [OpField F] [Consts K F₁] [Consts K F] [Consts F₁ F] {d : ℕ} {U : Ultrafilter J} {U' : Ultrafilter J'}
  {W : Ultrafilter I} {ε : ℝ}

variable (K) in
structure IsSquare (y : F₁ →ₒ F) : Prop where
  y_emb (a : K) : y (emb K F₁ a) = emb K F a
  x_emb (a : K) : emb F₁ F (emb K F₁ a) = emb K F a
  le (V : Set F₁) : V.Finite → ∀ Λ > 0, excess K Λ V ∅ ≤ excess F₁ Λ (y '' V) ∅

theorem isStable_of {κ : J → ℕ} {S : J → Set F} {v : ℝ} (p : 0 < v) (up : ∀ ε > 0, ∀ᶠ i in U, Close K ε (κ i * (v + ε)) (S i) ∅)
    (low : ∀ u ∈ Ioo 0 v, ∀ c < 1, ∀ᶠ i in U, c ≤ excess K (κ i * u) (S i) ∅) : IsStable K U κ S v := fun Λ q => by
  refine tendsto_order.2 ⟨fun c l => ?_, fun c l => ?_⟩
  · obtain ⟨τ, b, a, l⟩ : ∃ τ < (1 : ℝ), 0 < τ ∧ c < min τ (τ * (τ * v / Λ)) :=
      ((eventually_gt_nhds one_pos).and ((Continuous.tendsto (by fun_prop) _).eventually_const_lt (by simpa using l))).exists_lt
    refine (low (τ * v) ⟨by positivity, by nlinarith⟩ τ b).mono fun i k => l.trans_le ?_
    obtain le | le := le_total Λ (τ * v)
    · exact min_le_of_left_le (k.trans (by gcongr))
    have := k.trans (excess_le_mul ((one_le_div (by positivity)).2 le))
    rw [mul_assoc, mul_div_cancel₀ _ (by positivity)] at this
    exact min_le_of_right_le ((mul_le_mul_of_nonneg_right this (by positivity)).trans_eq (by field_simp))
  · obtain l | l := min_lt_iff.1 l
    · exact .of_forall fun _ => excess_le_one.trans_lt l
    obtain ⟨ε, e, l⟩ : ∃ ε > 0, (v + ε) / Λ + ε < c := ((Continuous.tendsto (by fun_prop) _).eventually_lt_const (by simpa)).exists_gt
    exact (up ε e).mono fun i k => (Close.excess (by rwa [mul_assoc, mul_div_cancel₀ _ q.ne']) (by positivity)).trans_lt l

namespace IsSquare
variable {y : F₁ →ₒ F} (h : IsSquare K y)
include h

local notation "x" => emb F₁ F

theorem lower {κ κ' : J → ℕ} {A B : J → Set F₁} {u u' w : ℝ} (f : ∀ i, (A i).Finite) (f' : ∀ i, (B i).Finite) (k : ∀ i, 0 < κ i) (k' : ∀ i, 0 < κ' i) (p : 0 < u)
    (p' : 0 < u') (i : w ∈ Ioo 0 (u * u')) (a : ∀ c < 1, ∀ᶠ i in U, c ≤ excess K (κ i * u) (A i) ∅) (b : ∀ c < 1, ∀ᶠ i in U, c ≤ excess K (κ' i * u') (B i) ∅) :
    ∀ c < 1, ∀ᶠ i in U, c ≤ excess K ((κ i * κ' i : ℕ) * w) (tens (y '' A i) (x '' B i)) ∅ := fun c l => by
  have t : w / (u * u') ∈ Ioo 0 1 := ⟨div_pos i.1 (by positivity), (div_lt_one (by positivity)).2 i.2⟩
  filter_upwards [a (1 - (1 - c) / 2) (by linarith), b (1 - (1 - c) / 2 * (1 - w / (u * u'))) (by nlinarith [t.2])] with j a b
  have k := k j; have k' := k' j
  have := (a.trans (h.le _ (f j) _ (by positivity))).trans (le_excess_tens (Λ' := κ' j * u') h.x_emb ((f j).image y) (f' j) (by positivity) (by positivity) t)
  rw [show w / (u * u') * (κ j * u * (κ' j * u')) = (κ j * κ' j : ℕ) * w by push_cast; field_simp] at this
  linarith [(div_le_iff₀ (sub_pos.2 t.2)).2 (sub_le_comm.1 b)]

theorem stable {κ : J → ℕ} {A : J → Set F₁} {v : ℝ} (s : IsStable K U κ A v) (f : ∀ i, (A i).Finite) (k : ∀ i, 0 < κ i) : IsStable F₁ U κ (y '' A ·) v :=
  fun Λ p => (s Λ p).congr fun i => (h.le _ (f i) _ (mul_pos (Nat.cast_pos.2 (k i)) p)).antisymm <| by
    simpa using excess_image_le (emb K F₁).toRingHom y.toRingHom (fun a => (h.y_emb a).trans (h.x_emb a).symm) (A i) ∅

variable (X : Tower K F₁ W Unit d) {p p' : J → I} {q q' : J' → I}

omit h in
variable (y) in
def _root_.FormsAsCovers.Blur.True.Tower.pad₂ (a b : ℚ) (j i : I) : Set F := tens (y '' X.pad (fun _ => a) j) (x '' X.pad (fun _ => b) i)

theorem terms_of (l : Tendsto p U W) (l' : Tendsto p' U W) {a t : Fin 2 → ℚ} {N N' : J' → Set F₁} (k : X.Terms U' (fun _ => a 0) N)
    (k' : X.Terms U' (fun _ => a 1) N') (pa : Pos a) (pt : Pos t) (e : 0 < ε) :
    ∀ᶠ n in U', ∀ᶠ i in U, excess K (X.κ (p i) * X.κ (p' i) : ℕ) (tens (tens (y '' N n) (x '' N' n)) (X.pad₂ y (t 0) (t 1) (p i) (p' i)))
      (od '' X.pad₂ y (a 0 + t 0) (a 1 + t 1) (p i) (p' i)) ≤ ε := by
  let v (j) := X.v * monomial d fun _ : Unit => a j + t j
  have pv (j) : 0 < v j := mul_pos X.v_pos (Pos.monomial (fun _ => pa.add pt j) d)
  obtain ⟨η, z, small⟩ : ∃ η > 0, (η + (v 1 + η)) * η + (v 0 + η) * η + 5 * η < ε := ((Continuous.tendsto (by fun_prop) _).eventually_lt_const (by simpa)).exists_gt
  have dim (j) := stable_close (isStable_odd_image (X.stable (t := fun _ => a j + t j) fun _ => pa.add pt j) (X.finite _)) (pv j).le z
  filter_upwards [k (t := fun _ => t 0) (fun _ => pt 0) (half_pos z), k' (t := fun _ => t 1) (fun _ => pt 1) (half_pos z)] with n m m'
  filter_upwards [l.eventually (m.and (dim 0)), l'.eventually (m'.and (dim 1))] with i m m'
  have := ((Close.of_excess (Nat.cast_nonneg _) (m.1.trans_lt (half_lt_self z))).hom y h.y_emb).tens₂
    ((Close.of_excess (Nat.cast_nonneg _) (m'.1.trans_lt (half_lt_self z))).hom x h.x_emb) (image_empty y ▸ m.2.hom y h.y_emb) (image_empty x ▸ m'.2.hom x h.x_emb)
  have one : (1 : Set F) = tens 1 1 := by simp [one_tens, Set.singleton_one]
  rw [← one_tens, one, Tower.pad₂, Tower.pad₂, excess_middle]
  simp only [← one_tens, image_tens, Set.image_one, map_one] at this
  exact (Close.excess (this.weaken le_rfl (by push_cast; linarith)) (by have := pv 0; have := pv 1; positivity)).trans small.le

theorem terms (l : Tendsto p U W) (l' : Tendsto p' U W) (k : Tendsto q U' W) (k' : Tendsto q' U' W) {a t : Fin 2 → ℚ} (pa : Pos a) (pt : Pos t) (e : 0 < ε) :
    ∀ᶠ n in U', ∀ᶠ i in U, excess K (X.κ (p i) * X.κ (p' i) : ℕ) (tens (X.pad₂ y (a 0) (a 1) (q n) (q' n)) (X.pad₂ y (t 0) (t 1) (p i) (p' i)))
      (od '' X.pad₂ y (a 0 + t 0) (a 1 + t 1) (p i) (p' i)) ≤ ε :=
  h.terms_of X l l' (fun _ _ t e => k.eventually (X.mul (fun _ => pa 0) t e)) (fun _ _ t e => k'.eventually (X.mul (fun _ => pa 1) t e)) pa pt e

def prod (l : Tendsto p U W) (l' : Tendsto p' U W) : Tower K F U (Fin 2) d :=
  have vol (t : Fin 2 → ℚ) : X.v * X.v * monomial d t = X.v * monomial d (fun _ : Unit => t 0) * (X.v * monomial d fun _ : Unit => t 1) := by simp [monomial]; ring
  have pv {t : Fin 2 → ℚ} (z : Pos t) (j) : 0 < X.v * monomial d fun _ : Unit => t j := mul_pos X.v_pos (Pos.monomial (fun _ => z j) d)
  have mul {c c' : F₁} (a : IsScalar c) (b : IsScalar c') (s s') : y c * x c' * (ev (y s) * od (x s')) = ev (y (c * s)) * od (x (c' * s')) := by
    simp only [map_mul, (a.map y).ev_eq, (b.map x).odd_eq_self]; exact ((b.map x).commute _).mul_mul_mul_comm ..
  { pad t i := X.pad₂ y (t 0) (t 1) (p i) (p' i)
    finite _ _ := finite_tens ((X.finite ..).image _) ((X.finite ..).image _)
    empty {t} n i := by
      obtain n | n := not_and_or.1 (mt Fin.forall_fin_two.2 n) <;> simp [Tower.pad₂, X.empty (t := fun _ => t _) fun z => n (z ())]
    κ i := X.κ (p i) * X.κ (p' i)
    κ_pos _ := mul_pos (X.κ_pos _) (X.κ_pos _)
    v := X.v * X.v
    v_pos := mul_pos X.v_pos X.v_pos
    stable {t} z := by
      have s (j) := X.stable (t := fun _ => t j) fun _ => z j
      have a := s 0; have b := s 1; have pa := pv z 0; have pb := pv z 1
      rw [vol]; generalize X.v * monomial d (fun _ : Unit => t 0) = v, X.v * monomial d (fun _ : Unit => t 1) = v' at a b pa pb
      refine isStable_of (by positivity) (fun ε e => ?_) fun u i => h.lower (fun _ => X.finite ..) (fun _ => X.finite ..) (fun _ => X.κ_pos _) (fun _ => X.κ_pos _) pa pb i
        (fun c k => l.eventually (stable_lower a pa le_rfl k)) fun c k => l'.eventually (stable_lower b pb le_rfl k)
      obtain ⟨η, z, s₁, s₂⟩ : ∃ η > 0, η < ε / 2 ∧ (v' + η) * (v + η) < v * v' + ε :=
        ((eventually_lt_nhds (half_pos e)).and ((Continuous.tendsto (by fun_prop) _).eventually_lt_const (by simpa [mul_comm]))).exists_gt
      filter_upwards [l.eventually (stable_close a pa.le z), l'.eventually (stable_close b pb.le z)] with i a b
      exact (((a.hom y h.y_emb).tens (image_empty x ▸ b.hom x h.x_emb)).subset le_rfl (by simp)).weaken (by linarith) (by grw [← s₂]; push_cast; linarith)
    mul := h.terms X l l' l l'
    scalars a := image2 (fun c c' => y c * x c') (X.scalars fun _ => a 0) (X.scalars fun _ => a 1)
    scalar := by rintro a _ ⟨c, m, c', m', rfl⟩; exact ((X.scalar m).map y).mul ((X.scalar m').map x)
    smul := by
      rintro a t _ z ⟨c, m, c', m', rfl⟩
      filter_upwards [l.eventually (X.smul (t := fun _ => t 0) (fun _ => z 0) m), l'.eventually (X.smul (t := fun _ => t 1) (fun _ => z 1) m')] with i a b
      refine image_subset_iff.2 (tens_subset.2 ?_)
      rintro _ ⟨s, k, rfl⟩ _ ⟨s', k', rfl⟩
      exact mem_preimage.2 (mul (X.scalar m) (X.scalar m') s s' ▸ mul_mem_tens ⟨_, a ⟨s, k, rfl⟩, rfl⟩ ⟨_, b ⟨s', k', rfl⟩, rfl⟩)
    generate {a t u} pa pt z lt := by
      have g (j) {u} := X.generate (a := fun _ => a j) (t := fun _ => t j) (u := u) (fun _ => pa j) fun _ => pt j
      rw [vol] at lt
      obtain ⟨τ, b, q, lt⟩ : ∃ τ < (1 : ℝ), 0 < τ ∧ u < τ * (X.v * monomial d fun _ : Unit => (a + t) 0) * (τ * (X.v * monomial d fun _ : Unit => (a + t) 1)) :=
        ((eventually_gt_nhds one_pos).and ((Continuous.tendsto (by fun_prop) _).eventually_const_lt (by simpa using lt))).exists_lt
      choose C sub fin low using fun j => g j (mul_pos q (pv (pa.add pt) j)) (mul_lt_of_lt_one_left (pv (pa.add pt) j) b)
      refine ⟨_, image2_subset (sub 0) (sub 1), (fin 0).image2 _ (fin 1), fun c k => (h.lower (fun _ => (fin 0).mul (X.finite ..)) (fun _ => (fin 1).mul (X.finite ..))
        (fun _ => X.κ_pos _) (fun _ => X.κ_pos _) (mul_pos q (pv (pa.add pt) 0)) (mul_pos q (pv (pa.add pt) 1)) ⟨z, lt⟩ (fun c k => l.eventually (low 0 c k))
        (fun c k => l'.eventually (low 1 c k)) c k).mono fun i k => k.trans (excess_mono le_rfl (tens_subset.2 ?_) le_rfl)⟩
      rintro _ ⟨_, ⟨c, m, s, k, rfl⟩, rfl⟩ _ ⟨_, ⟨c', m', s', k', rfl⟩, rfl⟩
      exact ⟨_, mem_image2_of_mem m m', _, mul_mem_tens ⟨s, k, rfl⟩ ⟨s', k', rfl⟩, mul (X.scalar (sub 0 m)) (X.scalar (sub 1 m')) s s'⟩ }

theorem above (l : Tendsto p U W) (l' : Tendsto p' U W) (k : Tendsto q U' W) (k' : Tendsto q' U' W) : (h.prod X l l').Above (h.prod X k k') :=
  ⟨fun z _ _ => h.terms X l l' k k' z, fun _ => subset_rfl⟩

theorem above_map (l : Tendsto p U W) (l' : Tendsto p' U W) {φ : F →ₒ F} {γ γ' : F₁ →ₒ F₁} {c : ℚ} (a : IsAuto K φ) {b : IsAuto K γ} {b' : IsAuto K γ'} {z : 0 < c}
    (e : ∀ s, φ (y s) = y (γ s)) (e' : ∀ s, φ (x s) = x (γ' s)) (k : X.Above (X.map b z)) (k' : X.Above (X.map b' z)) :
    (h.prod X l l').Above ((h.prod X l l').map a z) := by
  refine ⟨fun {D} pa _ _ pt q => (h.terms_of X l l' (a := D) (fun _ _ t e => l.eventually (k.terms (fun _ => pa 0) t e))
    (fun _ _ t e => l'.eventually (k'.terms (fun _ => pa 1) t e)) pa pt q).mono fun n m => ?_, ?_⟩
  · have this (A B : Set F₁) : φ '' tens (y '' A) (x '' B) = tens (y '' (γ '' A)) (x '' (γ' '' B)) := by simp only [image_tens, image_image, e, e']
    exact m.mono fun i m => le_of_eq_of_le (congrArg (fun N => excess K _ (tens N _) _) (this ..)) m
  · rintro D pa _ ⟨u, m, u', m', rfl⟩
    obtain ⟨u, m, rfl⟩ := k.scalars (fun _ => pa 0) m; obtain ⟨u', m', rfl⟩ := k'.scalars (fun _ => pa 1) m'
    exact ⟨_, ⟨u, ‹_›, u', ‹_›, rfl⟩, by simp only [map_mul, e, e']⟩

end IsSquare

variable (K F₁) in
theorem exists_isSquare [HasPoints K F₁] : ∃ (F : Type) (_ : OpField F) (_ : Consts K F) (_ : Consts F₁ F) (y : F₁ →ₒ F), HasPoints K F ∧ IsSquare K y :=
  let ⟨F, _, _, _, y, p, a, b, c⟩ := exists_product K F₁ F₁; ⟨F, _, _, _, y, p, a, b, c⟩

end FormsAsCovers.Blur.True
