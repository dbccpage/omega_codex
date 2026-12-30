import Gln.GaussianModel.SteinbergForms.Canonical.Forms.RationalKernel

noncomputable section
namespace SteinbergForms.Canonical.Forms
open Matrix Finset Filter Topology GaussianFoundations GaussianFoundations.Laurent Pencil
open Fintype (card)

set_option linter.unusedSectionVars false

class Spanning (A : Type) {m : outParam ℕ} [Ring A] [Sited A] [Filtered A] [Space A m] [Constants A] [Common A] : Prop where
  out : (ℓ : Len m A).Spanned

variable {m : ℕ} {A a b β : Type} [Ring A] [Sited A] [Filtered A] [Space A m] [Constants A] [Common A] [Spanning A] [Fintype a] [Fintype b] [Fintype β]
  [DecidableEq b] [DecidableEq β] {S : Set Site} {v w η : Width} {ε : ℝ}

variable (A) in
theorem exists_dense (z : 0 ≤ w) (c : S.Countable) : ∃ q : (R A)ˣ, Lies Sᶜ q ∧ Dense q w := by
  choose! q o d _ using fun ε (e : ε > 0) => Len.Spanned.free (Spanning.out (A := A)) (v := w + dg ε) (fun k => add_pos_of_nonneg_of_pos (z k) e)
    (r := (0 : Matrix Unit Unit A)) (Q := 1) (by simp) c
  refine ((Lim.unit_lies o).and (Lim.dense (q := q) z fun t p δ l => Lim.pos fun ε e => ?_)).exists.elim fun _ h => ⟨_, h⟩
  exact reach_zero.1 ((reach_zero.2 ((d ε e).2 (v := dg t) fun _ => p)).mono ((sub_le_self _ l.le).trans (vol_mono (by widths))))

abbrev many (β : Type) [DecidableEq β] (J : Matrix a b A) : Matrix (β × a) (β × b) A := of fun i j => if i.1 = j.1 then J i.2 j.2 else 0

@[simp] theorem len_many (J : Matrix a b A) : ℓ.len (fun _ => v) (many β J) = card β * ℓ.len (fun _ => v) J := ℓ.copies (fun _ => v) J

@[simp] theorem null_many (J : Matrix a b A) : ℓ.null (fun _ => v) (many β J) = card β * ℓ.null (fun _ => v) J := by simp [Len.null, mul_sub, mul_assoc]

abbrev pencil (b : Type) [DecidableEq b] (x : Bool → A) : Matrix b (Bool × b) A := of fun i j => if i = j.2 then x j.1 else 0

abbrev half (Q : Matrix a b A) (x : Bool → A) := fromRows (of fun i (j : Bool × b) => cond j.1 (Q i j.2) 0) (pencil b x)

variable (A) in
structure System where
  {a b : Type}
  [rows : Fintype a]
  [cols : Fintype b]
  [dec : DecidableEq b]
  J : Matrix a b A

attribute [instance] System.rows System.cols System.dec

theorem exists_pencil {J : Type} [Fintype J] (v : J → Width) (Q : J → System A)
    (z : 0 ≤ η) (c : S.Countable) (e : 0 < ε) : ∃ (q : (R A)ˣ) (x : Bool → A), Lies Sᶜ q ∧ (∀ i, x i ∈ sec q η) ∧ Lies Sᶜ x ∧
      ∀ j, ℓ.null (fun _ => v j) (half (Q j).J x) ≤ ℓ.null (fun _ => v j - η) (Q j).J + ε := by
  obtain ⟨T, t, lies⟩ := exists_lies fun p : Σ j, (Q j).a × Bool × (Q j).b => cond p.2.2.1 ((Q p.1).J p.2.1 p.2.2.2) 0
  replace c := c.union t
  obtain ⟨q, o, d⟩ := exists_dense A z c
  obtain ⟨y, hy, l⟩ := (Space.toric (A := A)).pair z
  obtain ⟨g, off, -⟩ := exists_off c (cond · y 1) y
  have eq j x : eval (half (Q j).J 0) (fun r s i => half (0 : Matrix (Q j).a _ A) (Pi.single i 1) r s) x = half (Q j).J x := by
    ext (i | i) ⟨_ | _, k⟩ <;> simp [eval, dotProduct]
  obtain ⟨x, hx, on, k⟩ := d.general c o (fun j _ => v j) (fun j => half (Q j).J 0) (fun j r s i => half (0 : Matrix (Q j).a _ A) (Pi.single i 1) r s)
    (y := fun _ => g • (cond · y 1)) (fun _ i => smul_form g (i.rec (one_form z) hy)) (lies_pi.2 fun _ => off) e fun j => Sum.rec
    (fun r => .inl ⟨lies_pi.2 fun s => (lies.apply ⟨j, r, s⟩).mono (by simp), by ext; simp⟩) fun r => .inr ⟨by ext; simp, .of_fixed fun _ => by ext; simp [Pi.single_apply]⟩
  refine ⟨q, x, o.mono (by simp), hx, on.mono (by simp), fun j => ?_⟩
  have i := ℓ.two (f := half (Q j).J (g • (cond · y 1))) (v := fun _ => v j) (u := fun _ => v j - η) (g := (Q j).J) (s := fun _ => v j)
    (h := many (Q j).b (of fun _ : Unit => g • (cond · y 1))) .inl (of fun i k => if i.2 = k then cond i.1 1 (-(g • y)) else 0) (.inr ·.1) .swap
    (by rintro ⟨_ | _, i⟩ k <;> dsimp <;> split; exacts [neg_mem (widen (smul_form g hy)), zero_mem _, one_form (by simpa), zero_mem _])
    (fun _ _ => by rw [mul_apply]; simp [Fintype.sum_prod_type]) (fun _ _ => by rw [mul_apply]; simp [Fintype.sum_prod_type]) fun _ _ => rfl
  have n := mul_le_mul_of_nonneg_left (l (v j)) (card (Q j).b).cast_nonneg
  replace k := k j
  rw [← row_smul g] at n; rw [len_many] at i; rw [eq, eq] at k
  simp only [Len.null, size_const, Fintype.card_prod, Fintype.card_bool]; push_cast; linarith

abbrev test (y : β → A) (J : Matrix a b A) (e : b) := fromRows (of fun (_ : Unit) (j : β × b) => if j.2 = e then y j.1 else 0) (many β J)

variable (A) in
structure Sheaf (S : Set Site) extends System A where
  e : b
  off : Lies Sᶜ J
  rat (i : a) : ∃ q, Lies Sᶜ q ∧ ∀ j, J i j ∈ ratio 1 q

abbrev Sheaf.h (F : Sheaf A S) (v : Width) : ℝ := ℓ.null (fun _ => v) F.J

variable [NeZero m]

theorem exists_product (y : β → A) (z : 0 ≤ η) (c : S.Countable) (n i : ℕ) (T : Finset Width) (e : 0 < ε) : ∃ F : Sheaf A S,
    (∀ v ∈ T, F.h v ≤ vol m (v - (i : ℝ) • η) + ε ∧ ℓ.null (fun _ => v) (test y F.J F.e) ≤ ℓ.null (fun _ => v - (i : ℝ) • η) (of fun _ : Unit => y) + ε) ∧
      ∑ k ∈ range (n + 1), vol m ((k - i : ℝ) • η) ≤ ∑ k ∈ range n, F.h ((k : ℝ) • η) + vol m ((n : ℝ) • η) + ε := by
  classical
  induction i generalizing T ε with
  | zero =>
    refine ⟨⟨⟨(0 : Matrix Unit Unit A)⟩, (), .of_fixed smul_zero, fun _ => ⟨1, .of_fixed smul_one, by simp⟩⟩, fun v _ => ?_, by simpa [Len.null, sum_range_succ] using e.le⟩
    have := ℓ.sub (v := fun _ => v) (u := fun _ => v) (f := test y (0 : Matrix Unit Unit A) ()) (g := of fun _ : Unit => y) .inl (·, ()) (by simp)
    simp only [Len.null, Len.zero, size_const]; simp [-of_apply, e.le]; linarith
  | succ i h =>
    obtain ⟨F, up, low⟩ := h (insert ((n : ℝ) • η) (T.image (· - η))) (half_pos e)
    obtain ⟨U, d, on⟩ := exists_lies F.J
    obtain ⟨q, x, o, hx, off, k⟩ := exists_pencil (J := Bool × T) (·.2) (cond ·.1 ⟨F.J⟩ ⟨test y F.J F.e⟩) z (c.union d) (half_pos e)
    have k₁ v t : ℓ.null (fun _ => v) (half F.J x) ≤ F.h (v - η) + ε / 2 := k (true, ⟨v, t⟩)
    replace k v t : ℓ.null (fun _ => v) (half (test y F.J F.e) x) ≤ ℓ.null (fun _ => v - η) (test y F.J F.e) + ε / 2 := k (false, ⟨v, t⟩)
    refine ⟨⟨⟨fromRows (many Bool F.J) (pencil F.b x)⟩, (true, F.e), lies_pi.2 fun r => lies_pi.2 fun s => ?_, ?_⟩, fun v t => ?_, ?_⟩
    · cases r <;> dsimp <;> split; exacts [(F.off.apply _).apply _, .of_fixed smul_zero, (off.apply _).mono (by grind), .of_fixed smul_zero]
    · rintro (r | r)
      · exact (F.rat r.2).imp fun _ h => ⟨h.1, fun _ => by dsimp; split <;> simp [h]⟩
      · exact ⟨q, o.mono (by grind), fun _ => by dsimp; split; exacts [(hx _).1, zero_mem _]⟩
    · have u := up (v - η) (by simp [t])
      rw [show v - η - (i : ℝ) • η = v - ((i + 1 : ℕ) : ℝ) • η by push_cast; module] at u
      rw [← add_halves ε, ← add_assoc, ← add_assoc]; grw [← u.1, ← u.2]
      grw [← k₁ v t, ← k v t]; constructor
      · dsimp only [Sheaf.h, Len.null]; exact sub_le_sub_left (ℓ.sub (Sum.map (true, ·) id) id (by rintro (r | r) ⟨_ | _, s⟩ <;> simp)) _
      · refine sub_le_sub (by simp [mul_left_comm]) (ℓ.sub (Sum.elim (Sum.map id fun r => (r.1, .inl (true, r.2))) fun r => .inr (r.1, .inr r.2)) (fun s => (s.2.1, s.1, s.2.2)) ?_)
        rintro ((r | r) | r) ⟨_ | _, s⟩ <;> simp [Prod.ext_iff, ite_and]
    have step v : 2 * F.h v - F.h (v + η) ≤ ℓ.null (fun _ => v) (fromRows (many Bool F.J) (pencil F.b x)) := by
      have := ℓ.rel_le (u := fun _ => v) (v := fun _ => v + η) (f := (1 : Matrix F.b F.b A)) (h := F.J) (g := pencil F.b x) (k := many Bool F.J) 1 (pencil _ x) (pencil _ x)
        (fun _ _ => by dsimp; split; exacts [widen (hx _).2, zero_mem _]) (by simp)
        (by ext r s; simpa [-Fintype.univ_bool, mul_apply, Fintype.sum_prod_type] using (commute_of ((on.apply r).apply s.2) ((off.apply s.1).mono (by grind))).eq)
      grw [Len.rel_one, Len.rel, len_many, ← ℓ.sub (f := fromRows (pencil F.b x) (many Bool F.J)) (g := fromRows (many Bool F.J) (pencil F.b x)) (u := fun _ => v) Sum.swap id (by simp)] at this
      simp [Len.null] at this ⊢; linarith
    have u := (up _ (mem_insert_self ..)).1
    have s := (sum_range_succ' (fun k => F.h ((k : ℝ) • η)) n).symm.trans (sum_range_succ ..)
    have : 0 ≤ F.h 0 := sub_nonneg.2 (ℓ.le_source ..)
    grw [← sum_le_sum fun k _ => step _, sum_range_succ', vol_zero (w := (((0 : ℕ) : ℝ) - (i + 1 : ℕ)) • η) (k := 0) (mul_nonpos_of_nonpos_of_nonneg (by simp [-Nat.cast_add]) (z 0))]
    simp only [Nat.cast_succ, add_smul, one_smul, Nat.cast_zero, zero_smul, sum_range_succ, ← sub_smul, add_sub_add_right_eq_sub, sum_sub_distrib, ← Finset.mul_sum] at *
    linarith

theorem exists_sheaf (p : ∀ k, 0 < w k) {δ} (d : 0 < δ) : ∃ v : Width, (∀ k, 0 < v k) ∧ ∀ {β : Type} [Fintype β] [DecidableEq β] (y : β → A) (u) {S : Set Site},
    S.Countable → ∀ ε > 0, ∃ (F : Sheaf A S) (τ : _), v ≤ τ ∧ τ ≤ dg δ ∧ F.h (u + w) ≤ vol m u + ε ∧
      ℓ.row v y ≤ card β * F.h (τ + w) - ℓ.null (fun _ => τ + w) (test y F.J F.e) + ε := by
  classical
  obtain ⟨P, z, l⟩ := ((eventually_gt_atTop 0).and <| eventually_all.2 fun k => (tendsto_const_div_atTop_nhds_zero_nat (2 * w k)).eventually_le_const d).exists
  refine ⟨(w · / P), fun k => div_pos (p k) (by simpa), fun {β} _ _ y u S c ε e => ?_⟩
  obtain ⟨r, z', big⟩ := ((eventually_gt_atTop 0).and <| (tendsto_const_div_atTop_nhds_zero_nat (card β * vol m (((P + 2) / P : ℝ) • w))).eventually_lt_const e).exists
  obtain ⟨ε', e', i, j⟩ := ((small (f := id) (g := fun _ => ε) e).and <|
    small (f := fun t => card β * (vol m (((P + 2) / P : ℝ) • w) + (P * r + r + 1) * t) / r + t) (g := fun _ => ε) (by simpa using big)).pos
  let η : Width := (w · / (P * r))
  have eq : ((P * r : ℕ) : ℝ) • η = w := by ext; simp [η]; field_simp
  obtain ⟨F, up, low⟩ := exists_product y (η := η) (fun k => div_nonneg (p k).le (by positivity)) c (P * r + r + r) (P * r)
    (insert (u + w) ((range (P * r + r + r)).image fun k : ℕ => (k : ℝ) • η)) e'
  simp only [sub_smul, eq, forall_mem_insert, forall_mem_image, add_sub_cancel_right] at up low
  obtain ⟨k, hk, n⟩ := exists_le_of_sum_le (f := fun k => vol m (((P * r + r + k : ℕ) : ℝ) • η - w) - F.h (((P * r + r + k : ℕ) : ℝ) • η))
    (g := fun _ => (vol m (((P + 2) / P : ℝ) • w) + (P * r + r + 1) * ε') / r) (nonempty_range_iff.2 z'.ne') (by
      have s := sum_le_sum (s := range (P * r + r)) fun k h => (up.2 (x := k) (by grind)).1
      rw [sum_range_succ, sum_range_add _ (P * r + r), sum_range_add _ (P * r + r), show ((P * r + r + r : ℕ) : ℝ) • η = ((P + 2) / P : ℝ) • w by
        ext; simp [η]; field_simp; ring] at low
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul] at s
      rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity), sum_sub_distrib]; linarith [vol_nonneg m (((P + 2) / P : ℝ) • w - w)])
  have t := (up.2 (x := P * r + r + k) (by grind)).2
  rw [add_assoc, add_comm (P * r), Nat.cast_add (r + k), add_smul, eq, add_sub_cancel_right] at n t
  have le : (w · / P) ≤ ((r + k : ℕ) : ℝ) • η := fun s => by have := p s; simp [η]; field_simp; simp
  refine ⟨F, _, le, fun s => (l s).trans' (by have := p s; simp [η]; field_simp; norm_cast; grind), by linarith [up.1.1, id_eq ε'], ?_⟩
  grw [t, ℓ.row_mono y le]; rw [mul_div_assoc] at j
  rw [Len.null, size_const]; linarith [mul_le_mul_of_nonneg_left n (card β).cast_nonneg]

theorem Sheaf.exists_section (F : Sheaf A S) {q : (R A)ˣ} {y : β → A} {T : Set Site} (f : Fills (fun _ => q) (fun _ => w) F.J (F.h w)) (hy : ∀ i, y i ∈ form v)
    (c : T.Countable) (on : Lies T y) (off : Lies Tᶜ (q, F.J)) (e : 0 < ε) : ∃ x : F.b → A, (∀ j, x j ∈ sec q w) ∧ F.J *ᵥ x = 0 ∧
      card β * F.h w - ℓ.null (fun _ => w) (test y F.J F.e) ≤ vol m (v + (1 + w)) * (γ (x F.e) + ε) + ε := by
  classical
  obtain ⟨δ, d, i, j⟩ := ((small (f := id) (g := 1) one_pos).and <| small (f := fun t => card β * (F.h (dg t + w) - F.h w + t)) (g := fun _ => ε) (by simpa)).pos
  obtain ⟨ι, _, s, hs, z, l, o⟩ : ∃ (ι : Type) (_ : Fintype ι) (s : Matrix F.b ι A), (∀ j i, s j i ∈ sec q w) ∧ F.J * s = 0 ∧ F.h w ≤ ℓ.len (fun _ => dg δ) s + δ ∧ Lies Tᶜ s := by
    obtain ⟨ι, _, s, hs, z, l⟩ := f δ d
    obtain ⟨g, fix, o⟩ := off.exists_copy c (Nominal.lies s)
    simp only [Prod.smul_mk, Prod.mk.injEq] at fix
    exact ⟨ι, _, _, fun j i => fix.1 ▸ smul_sec g (hs j i), by rw [← fix.2]; ext i j; simpa [mul_apply, smul_sum] using congr(g • $z i j), by rwa [len_smul], o⟩
  obtain ⟨k, hk, n⟩ := exists_unit (y := s F.e) (v := v + 1) (hs _) e
  refine ⟨s *ᵥ k, fun j => dot_sec (hs j) hk, by simp [z], ?_⟩
  let Y : Matrix Unit (β × F.b) A := of fun _ j => if j.2 = F.e then y j.1 else 0
  have r := (ℓ.rel_le (u := fun _ => w) (g := Y) (k := many β F.J) 1 1 1 (.one fun _ => by widths) (by simp) (by simp)).trans
    (ℓ.rel_le_span (u := fun _ => dg δ) (v := fun _ => dg δ + w) (h := many β F.J) (C := many β s) Y
      (fun _ _ => by dsimp; split; exacts [widen (hs ..).2, zero_mem _]) (by ext i j; simpa [mul_apply, Fintype.sum_prod_type] using fun _ => congr($z i.2 j.2)))
  have u : ℓ.len (fun _ => dg δ) (Y * many β s) ≤ ℓ.row (v + 1) (s F.e) := ℓ.row_le (y := (Y * many β s) ()) (s := v) 1 (fun i p => if i = p.2 then y p.1 else 0)
    (fun _ _ => by split <;> simp [hy]) (fun p => by simpa [mul_apply, Y, Fintype.sum_prod_type] using (commute_of (on.apply p.1) ((o.apply F.e).apply p.2)).symm.eq)
    fun _ => by simpa using i.le
  rw [Len.rel, null_many, len_many, len_many] at r; rw [add_assoc] at n
  have : card β * F.h w - ℓ.null (fun _ => w) (test y F.J F.e) = ℓ.len (fun _ => w) (fromRows Y (many β F.J)) - card β * ℓ.len (fun _ => w) F.J := by
    simp only [Len.null, size_const, Fintype.card_prod, Nat.cast_mul, Y]; ring
  rw [mulVec]; linarith [mul_le_mul_of_nonneg_left l (card β).cast_nonneg]

variable {q : Bool → (R A)ˣ} {U : Bool → Set Site} (h : ∀ p, Dense (q p) w)
include h

theorem Sheaf.exists_fills (F : Sheaf A S) (on : Lies S q) (c : S.Countable) (z : ∀ k, 0 < v k) :
    ∃ e : (R A)ˣ, Lies Sᶜ e ∧ ∀ p, Fills (fun _ => e * q p) (fun _ => v + w) F.J (F.h (v + w)) := by
  choose Q o k using F.rat
  obtain ⟨e, off, -, f⟩ := Len.Spanned.lines z (r := many Bool F.J) (q := (q ·.1)) (Q := fun i => q i.1 * Q i.2) (w := fun _ => w) (fun i j => by
    dsimp; split_ifs with e; swap; exact zero_mem _
    simpa [e] using twist_ratio (k i.2 j.2) ((F.off.apply _).apply _) (e := q j.1) (by simpa using on.apply _)) (fun j => (h j.1).2 z) Spanning.out c
  refine ⟨e, off, fun p => .of (fun t => 2 * F.h (v + w) - F.h (dg t + (v + w)) - t) (fun ε z => ?_) (by simp; linarith)⟩
  obtain ⟨ι, _, s, hs, z, l⟩ := f ε z
  replace z p : F.J * s.submatrix (p, ·) id = 0 := by ext i j; simpa [-Fintype.univ_bool, mul_apply, Fintype.sum_prod_type] using congr($z (p, i) j)
  refine ⟨ι, ‹_›, s.submatrix (p, ·) id, fun j => hs (p, j), z p, ?_⟩
  have i := (ℓ.rel_le_len (v := fun _ => dg ε) (s.submatrix (!p, ·) id) (s.submatrix (p, ·) id)).trans (ℓ.le_null (v := fun _ => dg ε + (v + w)) (fun _ _ => widen (hs ..).2) (z !p))
  unfold Len.rel at i
  grw [← ℓ.sub (f := fromRows (s.submatrix (!p, ·) id) (s.submatrix (p, ·) id)) (g := s) (u := fun _ => dg ε) (fun j => if j.1 = p then .inr j.2 else .inl j.2) id
    (by cases p <;> simp)] at i
  simp only [null_many, Fintype.card_bool, Nat.cast_ofNat] at l; linarith

theorem exists_near (z : ∀ k, 0 < w k) (c : ∀ p, (U p).Countable) (on : ∀ p, Lies (U p) (q p)) (far : ∀ p, Lies (U !p)ᶜ (q p)) (e : 0 < ε) :
    ∃ (E : (R A)ˣ) (x : Bool → A), ∀ p, Lies (U p)ᶜ E ∧ x p ∈ sec (E * q p) (w + dg ε) ∧ Lies (U !p)ᶜ (x p) ∧ 1 - ε ≤ γ (x p) ∧
      ∃ c ∈ form (0 + dg ε), ∃ u ∈ form (0 + dg ε), x p * c = x (!p) * u ∧ 1 - ε ≤ γ c := by
  have V : 0 < vol m (dg ε) := vol_pos fun _ => e
  obtain ⟨δ, d, lt, loss⟩ := ((small (f := fun t => t) (g := fun _ => ε) e).and <|
    small (f := fun t => vol m (dg ε + dg t) + t - vol m (dg ε) * (1 - t)) (g := fun _ => vol m (dg ε) * ε) (by simpa [V])).pos
  obtain ⟨v, pos, sheaf⟩ := exists_sheaf (A := A) z d
  obtain ⟨W, wide, big⟩ := ((eventually_gt_atTop 0).and <| ((tendsto_vol m (1 + (dg δ + w))).mul_const (1 - δ)).eventually_lt_const (u := 1) (by simpa)).exists
  rw [div_mul_eq_mul_div, div_lt_one (vol_pos (w := dg W) fun _ => wide)] at big
  obtain ⟨η, n, i, j⟩ := ((small (f := fun t => t) (g := fun _ => δ) d).and <|
    small (f := fun t => vol m (dg W + (1 + (dg δ + w))) * (1 - δ + t) + 2 * t) (g := fun _ => vol m (dg W)) (by simpa)).pos
  obtain ⟨N, y, hy, onto⟩ := ((Space.toric (A := A)).onto pos (w := dg W) (by widths)).exists
  obtain ⟨g, apart⟩ := exists_apart_copy y q
  obtain ⟨T, t, off, lies⟩ := apart.symm.exists_countable
  have s := t.union (Set.countable_iUnion c)
  obtain ⟨F, τ, lo, hi, up, low⟩ := sheaf (g • y) (dg ε + dg δ) s η n
  obtain ⟨E, o, f⟩ := F.exists_fills h (lies_pi.2 fun p => (on p).mono ((Set.subset_iUnion U p).trans Set.subset_union_right)) s fun k => (pos k).trans_le (lo k)
  have sub p : (T ∪ ⋃ p, U p)ᶜ ⊆ (U p)ᶜ := Set.compl_subset_compl.2 ((Set.subset_iUnion U p).trans Set.subset_union_right)
  have k p : ∃ x : F.b → A, (∀ j, x j ∈ sec (E * q p) (dg δ + w)) ∧ F.J *ᵥ x = 0 ∧ Lies (U !p)ᶜ x ∧ 1 - δ ≤ γ (x F.e) := by
    obtain ⟨x, hx, z', l⟩ := F.exists_section (y := g • y) (f p) (fun i => smul_form g (hy i)) t lies (lies_prod.2 ⟨lies_mul (o.mono (by grind)) (off.apply p), F.off.mono (by grind)⟩) n
    obtain ⟨k, fix, o⟩ := (lies_prod.2 ⟨lies_mul (o.mono (sub _)) (far p), F.off.mono (sub _)⟩).exists_copy (c _) (Nominal.lies x)
    simp only [Prod.smul_mk, Prod.mk.injEq] at fix
    refine ⟨k • x, fun j => (fix.1 ▸ smul_sec k (hx j)).imp_right (widen · (add_le_add_left hi _)),
      by rw [← fix.2]; ext i; simpa [mulVec, dotProduct, smul_sum] using congr(k • $z' i), o, ?_⟩
    grw [row_smul, ← onto, ← vol_mono (w := dg W) (w' := v + dg W) (le_add_of_nonneg_left (pos · |>.le))] at low
    have := γ_nonneg (x F.e)
    grw [vol_mono (w := dg W + _) (w' := dg W + (1 + (dg δ + w))) (by gcongr)] at l
    rw [Pi.smul_apply, γ_smul]; nlinarith [vol_nonneg m (dg W + (1 + (dg δ + w)))]
  choose x hx kills off full using k
  refine ⟨E, (x · F.e), fun p => ⟨o.mono (sub p), (hx ..).imp_right (widen ·), (off p).apply _, by linarith [full p], ?_⟩⟩
  obtain ⟨c, hc, u, hu, eq, l⟩ := Space.solve (dg ε) (x p F.e) (dg ε) fun _ : Unit => x (!p) F.e
  refine ⟨c, by simpa, u (), by simp [hu], by simpa [dotProduct] using eq, le_of_mul_le_mul_left ?_ V⟩
  have := (ℓ.sub (u := (Option.elim · (dg ε) fun _ => dg ε)) (g := of fun (_ : Unit) (j : Option Unit) => j.elim (x p F.e) fun _ => x (!p) F.e) (fun _ => F.e)
    (Option.elim · p fun _ => !p) (by rintro _ (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl)).trans
    (ℓ.le_null (u := fun _ => dg ε) (v := fun _ => dg ε + dg δ + w) (h := F.J) (C := of fun j p => x p j) (fun _ _ => widen (hx ..).2) (ext fun i p => congr($(kills p) i)))
  linarith [Space.le_row (dg ε) (x (!p) F.e), mul_le_mul_of_nonneg_left (full !p) V.le]

end SteinbergForms.Canonical.Forms
