import Gln.GaussianModel.Foundations.Laurent.Series.Completion
import Gln.GaussianModel.Foundations.Laurent.Series.Filtration

noncomputable section
namespace GaussianFoundations.Laurent.Formal
open Set Function Filter Topology
open HahnSeries (single single_mul_single)
variable {F : Type} [OpField F] {X Y E : LaurentSeries F} {M N b : ℤ} {r s : ℝ}

local notation "𝒱" => filtered F

theorem exists_smith (N) (X : LaurentSeries F) : ∃ Y, (𝒱).Smith N X Y := by
  induction N using Int.inductionOn' (b := X.order) with
  | zero => exact ⟨0, .zero (mem_order X)⟩
  | pred N l _ => exact ⟨0, .zero ((𝒱).mono (mem_order X))⟩
  | succ N _ h =>
    obtain ⟨Y, s⟩ := h
    have m := sub_single_mem s.rest
    generalize (X - X * Y * X).coeff N = x at m
    obtain ⟨y, e⟩ := OpField.regular x
    have t : (𝒱).Smith (N + 1) (single N x) (single (-N) (y * x * y)) := by
      refine ⟨?_, ?_, ?_, single_mem _, ?_⟩ <;> simp only [single_mul_single]
      · rw [show y * x * y * x * (y * x * y) = y * (x * y * x * y * x) * y by noncomm_ring]; simp [e]
      · exact single_mem _
      · exact single_mem _
      · simp [← mul_assoc, e]
    obtain ⟨Z, t⟩ := t.perturb m
    rw [add_sub_cancel] at t
    exact ⟨_, s.add t (by omega)⟩

theorem coeff_idem (i : E * E = E) (m : E ∈ V 0) : E.coeff 0 * E.coeff 0 = E.coeff 0 := by rw [← coeff_zero_mul m m, i]

theorem exists_conj (i : E * E = E) (m : E ∈ V 0) : ∃ u v, u ∈ V 0 ∧ v ∈ V 0 ∧ v * u = 1 ∧ u * single 0 (E.coeff 0) * v = E :=
  let ⟨u, v, _, a, b, _, c⟩ := (𝒱).exists_conj i (by simp [coeff_idem i m]) m (sub_single_mem m); ⟨u, v, a, b, c⟩

theorem rank_lead_le {A B : LaurentSeries F} {f : F} (h : A * single 0 f * B ∈ V N) : ‖(A * single 0 f * B).coeff N‖ ≤ ‖f‖ := by
  have p := mem_order A
  obtain ⟨n, q⟩ : ∃ n : ℕ, single 0 f * B ∈ V (N - A.order - n) :=
    ⟨(N - A.order - (single 0 f * B).order).toNat, (𝒱).mono (mem_order _)⟩
  generalize A.order = a at p q
  have k (i) : f ∣ (single 0 f * B).coeff i := by rw [HahnSeries.coeff_single_zero_mul]; exact dvd_mul_right ..
  rw [mul_assoc] at h ⊢
  generalize single 0 f * B = B at h q k
  induction n generalizing A B with
  | zero =>
    obtain ⟨c, e⟩ := k (N - a)
    simpa [coeff_mul p q, e, mul_assoc] using rank_mul_le_mid (A.coeff a) f c
  | succ n ih =>
    obtain ⟨b, hb⟩ : ∃ b, N - a - (n + 1 : ℕ) = b := ⟨_, rfl⟩
    rw [hb] at q
    obtain ⟨y, r⟩ := OpField.regular (B.coeff b)
    obtain ⟨e, he⟩ : ∃ e, B.coeff b * y = e := ⟨_, rfl⟩
    have i : e * e = e := by rw [← he, ← mul_assoc, r]
    have z : A.coeff a * e = 0 := by rw [← he, ← mul_assoc, ← coeff_lead p q, h _ (by omega), zero_mul]
    have d : f ∣ e := he ▸ (k b).mul_right y
    rw [he] at r
    have E : A * (single (-1) e + single 0 (1 - e)) * ((single 1 e + single 0 (1 - e)) * B) = A * B := by
      rw [mul_assoc, ← mul_assoc _ _ B]; simp only [add_mul, mul_add, single_mul_single]; simp [mul_sub, sub_mul, i]
    rw [← E] at h ⊢
    refine ih (fun j l => ?_) _ h (fun j l => ?_) fun j => ?_ <;>
      simp only [mul_add, add_mul, HahnSeries.coeff_add, HahnSeries.coeff_single_mul, HahnSeries.coeff_mul_single, sub_zero]
    · obtain rfl | l' := eq_or_lt_of_le (show j - -1 ≤ a by omega)
      · rw [z, p j l]; simp
      · rw [p _ l', p j l]; simp
    · obtain rfl | l' := eq_or_lt_of_le (show j ≤ b by omega)
      · simp [q (j - 1), sub_mul, r]
      · simp [q (j - 1) (by omega), q j l']
    · rw [sub_mul, one_mul]; exact (d.mul_right _).add ((k j).sub (d.mul_right _))

def Factors (N : ℤ) (X : LaurentSeries F) (r : ℝ) : Prop := ∃ A f B, X - A * single 0 f * B ∈ V N ∧ ‖f‖ ≤ r
def rk (N : ℤ) (X : LaurentSeries F) : ℝ := sInf {r | Factors N X r}

theorem factors_iff (s : (𝒱).Smith N X Y) : Factors N X r ↔ ‖(X * Y).coeff 0‖ ≤ r := by
  refine ⟨fun ⟨A, f, B, m, l⟩ => le_trans ?_ l, fun l => ?_⟩
  · have k : (X - A * single 0 f * B) * Y ∈ V 1 := (𝒱).mul m s.inverse
    rw [sub_mul, mul_assoc _ B] at k
    rw [show (X * Y).coeff 0 = (A * single 0 f * (B * Y)).coeff 0 from sub_eq_zero.1 (k 0 one_pos)]
    exact rank_lead_le (by simpa using sub_mem s.image ((𝒱).mono k))
  · obtain ⟨u, v, -, -, -, e⟩ := exists_conj s.idem s.image
    exact ⟨u, _, v * X, by rw [← mul_assoc, e]; exact s.rest, l⟩

theorem rk_eq (s : (𝒱).Smith N X Y) : rk N X = ‖(X * Y).coeff 0‖ := by simp only [rk, factors_iff s]; exact csInf_Ici
theorem rk_le_iff : rk N X ≤ r ↔ Factors N X r := let ⟨_, s⟩ := exists_smith N X; by rw [rk_eq s, factors_iff s]
theorem factors (N) (X : LaurentSeries F) : Factors N X (rk N X) := rk_le_iff.1 le_rfl
theorem rk_le_one : rk N X ≤ 1 := let ⟨_, s⟩ := exists_smith N X; rk_eq s ▸ rank_le_one _
theorem rk_mono (X : LaurentSeries F) : Monotone (rk · X) := fun _ N _ => let ⟨A, f, B, m, l⟩ := factors N X; rk_le_iff.2 ⟨A, f, B, (𝒱).mono m, l⟩

theorem rk_le_of_sub (h : X - Y ∈ V N) : rk N X ≤ rk N Y :=
  let ⟨A, f, B, m, l⟩ := factors N Y; rk_le_iff.2 ⟨A, f, B, by simpa using add_mem h m, l⟩

theorem rk_idem (i : E * E = E) (m : E ∈ V 0) : rk 1 E = ‖E.coeff 0‖ := by
  rw [rk_eq (Y := E), i]; constructor <;> simp [i, m]

theorem rk_add_le (N) (X Y : LaurentSeries F) : rk N (X + Y) ≤ rk N X + rk N Y := by
  obtain ⟨A, f, B, m, l⟩ := factors N X
  obtain ⟨A', f', B', m', l'⟩ := factors N Y
  refine le_trans ?_ (add_le_add l l')
  obtain h | h := le_total 1 (‖f‖ + ‖f'‖)
  · exact rk_le_one.trans h
  obtain ⟨e, i, n⟩ := exists_idempotent F (norm_nonneg f) (rank_le_one f)
  obtain ⟨e', j, p, q, n'⟩ := exists_part (IsIdempotentElem.one_sub i) (norm_nonneg f') (by rw [rank_one_sub i]; linarith)
  obtain ⟨a, b, rfl⟩ := exists_factor n.ge
  obtain ⟨a', b', rfl⟩ := exists_factor n'.ge
  replace p : e * e' = 0 := by simpa [sub_mul] using p
  replace q : e' * e = 0 := by simpa [mul_sub] using q
  refine rk_le_iff.2 ⟨A * single 0 (a * e) + A' * single 0 (a' * e'), e + e', single 0 (e * b) * B + single 0 (e' * b') * B', ?_,
    norm_add_le_of_le n.le n'.le⟩
  have k (A B : LaurentSeries F) (a b x y z : F) :
      A * single 0 (a * x) * single 0 y * (single 0 (z * b) * B) = A * single 0 (a * (x * y * z) * b) * B := by
    rw [← mul_assoc]; simp only [mul_assoc A, single_mul_single, add_zero, mul_assoc a, mul_assoc (x * y)]
  convert add_mem m m' using 1
  generalize hw : e + e' = w
  simp only [add_mul, mul_add, k]
  simp [← hw, mul_add, i, j, p, q]; abel

def rank (X : LaurentSeries F) : ℝ := ⨆ N, rk N X

theorem tendsto_rk (X : LaurentSeries F) : Tendsto (rk · X) atTop (𝓝 (rank X)) := tendsto_atTop_ciSup (rk_mono X) ⟨1, forall_mem_range.2 fun _ => rk_le_one⟩
theorem rk_le_rank (N) (X : LaurentSeries F) : rk N X ≤ rank X := (rk_mono X).ge_of_tendsto (tendsto_rk X) N

theorem mul_le_left (X Y : LaurentSeries F) : rank (X * Y) ≤ rank X := ciSup_le fun N =>
  let ⟨A, f, B, m, l⟩ := factors (N - Y.order) X
  rk_le_iff.2 ⟨A, f, B * Y, by rw [← mul_assoc, ← sub_mul]; exact (𝒱).mul m (mem_order Y), l.trans (rk_le_rank ..)⟩

theorem mul_le_right (X Y : LaurentSeries F) : rank (X * Y) ≤ rank Y := ciSup_le fun N =>
  let ⟨A, f, B, m, l⟩ := factors (N - X.order) Y
  rk_le_iff.2 ⟨X * A, f, B, by simp only [mul_assoc X, ← mul_sub]; exact (𝒱).mul (mem_order X) m, l.trans (rk_le_rank ..)⟩

theorem le_of_factor {A B} (h : A * X * B = Y) : rank Y ≤ rank X := h ▸ (mul_le_left ..).trans (mul_le_right ..)

theorem rank_single (n) (x : F) : rank (single n x) = ‖x‖ := by
  refine le_antisymm (ciSup_le fun N => rk_le_iff.2 ⟨1, x, single n 1, by simp, le_rfl⟩) ?_
  obtain ⟨A, f, B, m, l⟩ := factors (n + 1) (single n x)
  have := rank_lead_le (A := A) (f := f) (B := B) (N := n) (by simpa using sub_mem (single_mem (a := n) (n := n) x) ((𝒱).mono m))
  rw [← sub_eq_zero.1 (HahnSeries.coeff_sub.symm.trans (m n (lt_add_one n))), HahnSeries.coeff_single_same] at this
  exact this.trans (l.trans (rk_le_rank ..))

theorem split (i : E * E = E) (m : E ∈ V 0) (h : X * Y = E) : rank ((1 - E) * X) ≤ rank X - ‖E.coeff 0‖ := ciSup_le fun N => by
  obtain ⟨Z, s⟩ := exists_smith N ((1 - E) * X)
  have j := s.idem
  have n : _ ∈ V 0 := s.image
  have k : E * ((1 - E) * X * Z) = 0 := by simp [← mul_assoc, mul_sub, i]
  have l : rank (E + (1 - E) * X * Z * (1 - E)) ≤ rank X := le_of_factor (A := 1) (B := Y + (1 - Y * X) * Z * (1 - E)) (by rw [← h]; noncomm_ring)
  rw [rk_eq s]
  generalize (1 - E) * X * Z = Q at j n k l
  have n' : Q * (1 - E) ∈ V 0 := (𝒱).mul_left n (sub_mem (𝒱).one m)
  have j' : Q * (1 - E) * (Q * (1 - E)) = Q * (1 - E) := by linear_combination (norm := noncomm_ring) (j - Q * k) * (1 - E)
  have p : E * (Q * (1 - E)) = 0 := by simp [← mul_assoc, k]
  have q : Q * (1 - E) * E = 0 := by simp [mul_assoc, sub_mul, i]
  have r : Q * (1 - E) * Q = Q := by linear_combination (norm := noncomm_ring) j - Q * k
  generalize Q * (1 - E) = P at n' j' p q r l
  have a := rank_add (coeff_idem i m) (coeff_idem j' n') (by simp [← coeff_zero_mul m n', p]) (by simp [← coeff_zero_mul n' m, q])
  have b := rk_idem (E := E + P) (by simp [mul_add, add_mul, i, j', p, q]) (add_mem m n')
  have c := rank_mul_le_left (P.coeff 0) (Q.coeff 0)
  rw [← coeff_zero_mul n' n, r] at c
  rw [HahnSeries.coeff_add] at b
  linarith [rk_le_rank 1 (E + P)]

theorem exists_const {γ : Type} [MulAction Sym γ] {z : γ} (i : E * E = E) (h : E ⫫ z) :
    ∃ (a b : LaurentSeries F) (e : F), (a, b, (single 0 e : LaurentSeries F)) ⫫ z ∧ a * single 0 e * b = E ∧ b * E * a = single 0 e := by
  obtain ⟨Y, s⟩ := exists_smith 1 E
  obtain ⟨u, v, -, -, o, c⟩ := exists_conj s.idem s.image
  have r := s.inner i one_pos
  generalize (E * Y).coeff 0 = e at c
  have p : E * Y * u * single 0 e * (v * E) = E := by linear_combination (norm := noncomm_ring) E * Y * c * E + (E * Y + 1) * r
  have q : v * E * E * (E * Y * u) = single 0 e := by
    linear_combination (norm := noncomm_ring) v * (E + 1) * i * Y * u - v * c * u + o * single 0 e * v * u + single 0 e * o
  obtain ⟨g, f, a⟩ := h.exists_copy (E * Y * u, v * E, (single 0 e : LaurentSeries F))
  exact ⟨g • (E * Y * u), g • (v * E), g • e, by rwa [← smul_single], by simpa [f] using congrArg (g • ·) p, by simpa [f] using congrArg (g • ·) q⟩

theorem commute_of_apart (h : X ⫫ Y) : Commute X Y := commute fun _ _ => (coeff_apart (coeff_apart h.symm).symm).commute

variable (F) in
def preField : PreField (LaurentSeries F) where
  rank := rank
  one := by simpa using rank_single 0 (1 : F)
  add_le X Y := le_of_tendsto_of_tendsto' (tendsto_rk _) ((tendsto_rk X).add (tendsto_rk Y)) fun _ => rk_add_le ..
  mul_le_left := mul_le_left
  mul_le_right := mul_le_right
  add {E E'} i j _ q := by
    refine le_antisymm (le_of_tendsto_of_tendsto' (tendsto_rk _) ((tendsto_rk E).add (tendsto_rk E')) fun _ => rk_add_le ..)
      (le_of_tendsto' ((tendsto_rk E).add_const _) fun N => ?_)
    obtain ⟨Y, s⟩ := exists_smith N E
    have a := split (X := E + E') (Y := E * Y) s.idem s.image (by simp [← mul_assoc, add_mul, i, q])
    have b : rank E' ≤ rank ((1 - E * Y) * (E + E')) := le_of_factor (A := E') (B := 1) (by simp [← mul_assoc, mul_sub, mul_add, j, q])
    linarith [rk_eq s]
  regular X ε p := by
    obtain ⟨N, l⟩ := ((tendsto_rk X).eventually_const_lt (sub_lt_self _ p)).exists
    obtain ⟨Y, s⟩ := exists_smith N X
    have := split s.idem s.image rfl
    rw [← rk_eq s, sub_mul, one_mul] at this
    exact ⟨Y, s.outer, by linarith⟩
  lies := Nominal.lies
  commute := commute_of_apart
  tensor {E E'} i j h := by
    obtain ⟨a, b, e, k, p, q⟩ := exists_const i h
    obtain ⟨a', b', e', k', p', q'⟩ := exists_const j (h.prod k).symm
    simp only [prod_apart, apart_prod] at k k'
    casesm* _ ∧ _
    have m {x y z x' y' z' : LaurentSeries F} (a : x' ⫫ y) (b : x' ⫫ z) (c : y' ⫫ z) : x * x' * (y * y') * (z * z') = x * y * z * (x' * y' * z') := by
      rw [(commute_of_apart a).mul_mul_mul_comm, ((commute_of_apart b).mul_left (commute_of_apart c)).mul_mul_mul_comm]
    have t : e ⫫ e' := by
      have : (single 0 e' : LaurentSeries F) ⫫ (single 0 e : LaurentSeries F) := by apart
      simpa using coeff_apart (n := 0) (coeff_apart (n := 0) this).symm
    rw [(le_of_factor p).antisymm (le_of_factor q), (le_of_factor p').antisymm (le_of_factor q'), rank_single, rank_single, ← t.rank_mul,
      ← rank_single (0 + 0), ← single_mul_single]
    exact le_antisymm (le_of_factor (A := a * a') (B := b * b') (by rw [m, p, p'] <;> apart)) (le_of_factor (A := b * b') (B := a * a') (by rw [m, q, q'] <;> apart))
  exists_fraction := let ⟨x, h⟩ := OpField.exists_fraction (R := F); ⟨single 0 x, by rwa [rank_single]⟩
  swaps g T X c f := by
    obtain ⟨θ, u, l, e⟩ := exists_swap_of_countable g (fun p : ℕ × ℤ => (X p.1).coeff p.2) c f
    exact ⟨single 0 θ, u.map HahnSeries.C, l.of (by simp +contextual), fun n => by
      ext i; simpa [HahnSeries.coeff_single_mul, HahnSeries.coeff_mul_single] using e (n, i)⟩

theorem rank_coeff_le (h : X ∈ V b) (l : M < N) : ‖X.coeff M‖ ≤ (M + 1 - b).toNat * rk N X := by
  obtain ⟨Y, s⟩ := exists_smith N X
  obtain ⟨u, v, p, q, -, e⟩ := exists_conj s.idem s.image
  rw [show X.coeff M = (X * Y * X).coeff M from sub_eq_zero.1 (s.rest M l), ← e, mul_assoc,
    coeff_mul ((𝒱).mul_left p (single_mem (a := 0) _)) ((𝒱).mul_left q h)]
  refine (norm_sum_le_of_le (n := fun _ => rk N X) _ fun i _ => ?_).trans_eq (by simp [sub_add_eq_add_sub])
  rw [rk_eq s, HahnSeries.coeff_mul_single_zero]; exact rank_mul_le_mid ..

end GaussianFoundations.Laurent.Formal
