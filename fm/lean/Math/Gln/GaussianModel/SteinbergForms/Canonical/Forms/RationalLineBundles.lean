import Gln.GaussianModel.SteinbergForms.Canonical.Forms.Pencils

noncomputable section
namespace SteinbergForms.Canonical.Forms
open Matrix Finset Filter Topology GaussianFoundations GaussianFoundations.Laurent

set_option linter.unusedSectionVars false

variable {m : ℕ} {A a b : Type} [Ring A] [Sited A] [Filtered A] [Space A m] [Constants A] [Common A] [Fintype a] [Fintype b] {S : Set Site} {u v w : Width}
  {q q' e : (R A)ˣ} {ε : ℝ}

def Iso (q e : (R A)ˣ) : Prop := ∃ f ∈ ratio q e ⊓ form 0, ∃ g ∈ form 0, f * g = 1 ∧ g * f = 1

namespace Iso

theorem symm : Iso q e → Iso e q := fun ⟨f, h, g, k, i, j⟩ => ⟨g, ⟨inv_ratio h.1 i, k⟩, f, h.2, j, i⟩

theorem trans : Iso q e → Iso e q' → Iso q q' := fun ⟨f, h, g, k, i, j⟩ ⟨f', h', g', k', i', j'⟩ =>
  ⟨f' * f, ⟨mul_ratio h'.1 h.1, mul_form h'.2 h.2⟩, _, mul_form k k', by rw [mul_assoc, ← mul_assoc f, i, one_mul, i'], by rw [mul_assoc, ← mul_assoc g', j', one_mul, j]⟩

theorem on (h : Iso q e) (c : S.Countable) (o : Lies Sᶜ q) (o' : Lies Sᶜ e) : ∃ f ∈ ratio q e ⊓ form 0, Lies Sᶜ f ∧ ∃ g ∈ form 0, f * g = 1 ∧ g * f = 1 := by
  obtain ⟨f, h, g, k, i⟩ := h
  obtain ⟨p, fix, l⟩ := (lies_prod.2 ⟨o, o'⟩).exists_copy c (Nominal.lies f)
  simp only [Prod.smul_mk, Prod.mk.injEq] at fix
  exact ⟨_, ⟨by simpa [fix] using smul_ratio p h.1, smul_form p h.2⟩, l, _, smul_form p k, by simp only [← smul_mul', i, smul_one, and_self]⟩

theorem smul (p : Laurent.Sym) : Iso q e → Iso (p • q) (p • e) := fun ⟨_, h, _, k, i⟩ =>
  ⟨_, ⟨smul_ratio p h.1, smul_form p h.2⟩, _, smul_form p k, by simp only [← smul_mul', i, smul_one, and_self]⟩

theorem mul (h : Iso q q') (i : e ⫫ q) (j : e ⫫ q') : Iso (e * q) (e * q') := by
  obtain ⟨S, c, o, l⟩ := (i.symm.prod j.symm).exists_countable
  obtain ⟨f, k, o, r⟩ := h.on c (lies_prod.1 o).1 (lies_prod.1 o).2
  exact ⟨f, ⟨twist_ratio k.1 o (by simpa), k.2⟩, r⟩

theorem dense (h : Iso q e) (d : Dense q w) : Dense e w := ⟨d.1, fun p => by
  have ⟨f, h, g, _, _, j⟩ := h; have ⟨ι, _, t, k, l⟩ := d.2 p
  exact ⟨ι, ‹_›, (f * t ·), fun i => ⟨mul_ratio h.1 (k i).1, mul_form h.2 (k i).2⟩, l.trans (ℓ.le_left (f := of fun (_ : Unit) i => f * t i) (g := of fun _ : Unit => t) (of fun _ _ => g) (by ext; simp [mul_apply, ← mul_assoc, j]))⟩⟩

end Iso

theorem _root_.GaussianFoundations.Laurent.Apart.units_comm (h : q ⫫ e) : q * e = e * q := h.elim fun _ h => Forms.units_comm h.1 h.2

theorem apart_mul {β : Type*} [MulAction Laurent.Sym β] {z : β} (h : q ⫫ z) (k : e ⫫ z) : q * e ⫫ z := h.of₂ k (by simp +contextual)

variable [Spanning A] [NeZero m]

theorem exists_fresh {β : Type*} [MulAction Laurent.Sym β] [Nominal β] (A) [Ring A] [Sited A] [Filtered A] [Space A m] [Constants A] [Common A] [Spanning A]
    (p : 0 ≤ w) (z : β) : ∃ q : (R A)ˣ, q ⫫ z ∧ Dense q w :=
  have ⟨_, c, l⟩ := exists_lies z; (exists_dense A p c).imp fun _ h => ⟨h.1.apart l disjoint_compl_left, h.2⟩

theorem Dense.pair (h : Dense q w) (k : Dense e w) (z : ∀ k, 0 < w k) (far : q ⫫ e) : Iso e q ∧ ∃ n : (R A)ˣ, n ⫫ q ∧ Iso 1 (n * q) := by
  obtain ⟨T, t, off, le⟩ := far.exists_countable
  obtain ⟨S, sub, s, lq⟩ := off.exists_countable
  have off' : Lies Sᶜ e := le.mono (by grind)
  choose! E x oE hx ox full c hc u hu eq n using fun ε => exists_near (q := (cond · q e)) (U := (cond · S T)) (ε := ε) (Bool.rec k h) z (Bool.rec t s) (Bool.rec le lq)
    (Bool.rec off' off)
  have k p : ∀ᶠ Λ in lim, Lies (cond p S T)ᶜ (limUnit Λ E) ∧ ∃ h : (R A)ˣ, h.1 ∈ rat ∧ Lies (cond (!p) S T)ᶜ (limForm Λ (x · p)) ∧
      emb (limForm Λ (x · p)) = ↑(limUnit Λ E * cond p q e * h) ∧ ∃ τ ∈ form 0, limForm Λ (x · p) = limForm Λ (x · !p) * τ := by
    filter_upwards [Lim.unit_lies (oE · · p), Lim.sec (hx · · p), Lim.lies (hx · · p |>.2) 0 (Lim.pos (by simpa using (ox · · p))), Lim.full (hx · · p |>.2) (full · · p),
      Lim.unit_mul E fun _ => cond p q e, Lim.unit_const (cond p q e), Lim.form (hc · · p), Lim.form (hu · · p), Lim.full (hc · · p) (n · · p),
      Lim.equation (hx · · p |>.2) (hc · · p) (fun ε z (_ : Unit) => (hx ε z !p).2) (fun ε z _ => hu ε z p) (by simpa [dotProduct] using (eq · · p))]
      with Λ oE hx ox full i j hc hu n eq
    obtain ⟨X, h⟩ := Common.isUnit full
    obtain ⟨d, hd, inv, -⟩ := Common.inverse hc.1 n
    exact ⟨oE, (limUnit Λ E * cond p q e)⁻¹ * X, by rw [i, j] at hx; simpa only [Units.val_mul, h, Units.val_one, mul_one] using mem_ratio.1 hx.1, by simpa using ox, by rw [mul_inv_cancel_left, h], _, mul_form hu.1 hd,
      by simpa [mul_assoc, inv] using congr($eq * d)⟩
  obtain ⟨Λ, ⟨o, h, r, l, i, τ, f, j⟩, o', h', r', l', i', σ, f', j'⟩ := ((k true).and (k false)).exists
  simp only [Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false] at *
  replace j := congr(emb $j); replace j' := congr(emb $j'); replace l := lies_emb l; replace l' := lies_emb l'
  rw [i, lies_val] at l; rw [i', lies_val] at l'
  rw [map_mul, i, i', ← Units.inv_mul_eq_iff_eq_mul, ← Units.val_mul] at j j'
  have inv : τ * σ = 1 ∧ σ * τ = 1 := by constructor <;> exact Common.injective (by simp [← j, ← j', mul_assoc])
  refine ⟨⟨τ, ⟨?_, f⟩, σ, f', inv⟩, _, (lies_mul (lies_inv l') o).apart lq disjoint_compl_left, τ, ⟨by simpa [mem_ratio, ← j, mul_assoc], f⟩, σ, f', inv⟩
  have A₁ := units_comm le (lies_mul (lies_inv (lies_mul o' off)) l)
  have A₂ := units_comm (lies_inv lq) (lies_mul (lies_inv l') o)
  rw [inv_mul_cancel_left] at A₁
  have : q⁻¹ * ((limUnit Λ E * e * h')⁻¹ * (limUnit Λ E * q * h)) * e = h'⁻¹ * h := by
    rw [mul_assoc _ q, ← mul_assoc _ _ (q * h), ← mul_assoc q⁻¹, A₂]; simp [mul_assoc, ← A₁]
  refine mem_ratio.2 ?_
  rw [← j, ← Units.val_mul, ← Units.val_mul, this]; exact mul_mem (Common.inv_rat r' h'.mul_inv) r

theorem Dense.iso (h : Dense q w) (k : Dense e w) (z : ∀ k, 0 < w k) : Iso q e :=
  have ⟨_, f, d⟩ := exists_fresh A h.1 (q, e); (d.pair h z (apart_prod.1 f).1).1.trans (d.pair k z (apart_prod.1 f).2).1.symm

theorem Dense.inverse (h : Dense q w) (z : ∀ k, 0 < w k) : ∃ n : (R A)ˣ, n ⫫ q ∧ Iso 1 (n * q) := have ⟨_, f, d⟩ := exists_fresh A h.1 q; (h.pair d z f.symm).2

def IsLine (q : (R A)ˣ) (w : Width) : Prop := ∀ᶠ v in atTop, ∀ e, q ⫫ e → Dense e v → Dense (q * e) (v + w)

theorem eventually_pos : ∀ᶠ v : Width in atTop, ∀ k, 0 < v k := (eventually_ge_atTop 1).mono fun _ h k => one_pos.trans_le (h k)

theorem Dense.isLine (h : Dense q w) : IsLine q w := .of_forall fun _ _ f d => f.units_comm ▸ d.mul h f

namespace IsLine

theorem one : IsLine (1 : (R A)ˣ) 0 := .of_forall (by simp)

theorem smul (h : IsLine q w) (g : Laurent.Sym) : IsLine (g • q) w := h.mono fun _ h e f d => by
  simpa using (h _ (by simpa using f.smul g⁻¹) (d.smul g⁻¹)).smul g

theorem mul (h : IsLine q v) (k : IsLine q' w) (f : q ⫫ q') : IsLine (q * q') (v + w) := by
  filter_upwards [k, (tendsto_atTop_add_const_right _ w tendsto_id).eventually h] with u k h e far d
  obtain ⟨g, fix, l⟩ := far.exists_copy (q, q')
  replace l := prod_apart.1 (inv_smul_smul g (q, q') ▸ l.smul g⁻¹)
  have := (h _ (apart_mul f.symm l.1.symm).symm (k _ l.2 (d.smul _))).smul g
  rwa [← mul_assoc, smul_mul', fix, smul_inv_smul, id, add_assoc, add_comm w] at this

theorem iso (h : IsLine q w) (k : IsLine q' w) : Iso q q' := by
  obtain ⟨v, p, z, h, k⟩ := (eventually_pos.and (((tendsto_atTop_add_const_right _ w tendsto_id).eventually eventually_pos).and (h.and k))).exists
  obtain ⟨e, -, d⟩ := exists_fresh A (w := v) (p · |>.le) q
  obtain ⟨n, f, i⟩ := d.inverse p
  obtain ⟨g, l⟩ := exists_apart_copy (n, e) (q, q')
  simp only [Prod.smul_mk, prod_apart, apart_prod] at l
  have cancel {q} (l : g • n ⫫ q ∧ g • e ⫫ q) : Iso q (g • n * (q * g • e)) := by
    simpa [← mul_assoc, l.1.units_comm] using (i.smul g).mul (e := q) (.symm (.of_fixed (by simp))) (by simpa using (apart_mul l.1 l.2).symm)
  exact (cancel l.1).trans <| .trans (((h _ l.1.2.symm (d.smul g)).iso (k _ l.2.2.symm (d.smul g)) z).mul
    (apart_mul l.1.1.symm (f.smul g).symm).symm (apart_mul l.2.1.symm (f.smul g).symm).symm) (cancel l.2).symm

theorem dense (h : IsLine q w) (p : 0 ≤ w) : Dense q w := have ⟨_, _, d⟩ := exists_fresh A p q; (d.isLine.iso h).dense d

end IsLine

variable (A) in
theorem exists_line {β : Type*} [MulAction Laurent.Sym β] [Nominal β] (w) (z : β) : ∃ q : (R A)ˣ, q ⫫ z ∧ IsLine q w := by
  obtain ⟨v, p, l⟩ := (eventually_pos.and (eventually_ge_atTop (-w))).exists
  obtain ⟨q, -, d⟩ := exists_fresh A (w := v) (p · |>.le) z
  obtain ⟨n, f, i⟩ := d.inverse p
  have : IsLine n (-v) := by
    filter_upwards [eventually_pos, eventually_ge_atTop v] with u p l e far k
    obtain ⟨g, fix, far'⟩ := far.exists_copy q
    obtain ⟨e', o, h⟩ := exists_fresh A (sub_nonneg.2 l) (n, g • q)
    rw [apart_prod] at o
    replace i : Iso 1 (n * g • q) := by simpa [fix] using i.smul g
    have j := ((sub_add_cancel u v ▸ h.mul (d.smul g) o.2.symm).iso k p).mul (apart_mul o.1 (fix ▸ f.smul g).symm).symm far
    rw [← mul_assoc, ← o.1.units_comm, mul_assoc] at j
    exact ((i.mul (.symm (.of_fixed smul_one)) (apart_mul o.1.symm o.2.symm).symm).trans j).dense (by simpa [sub_eq_add_neg] using h)
  obtain ⟨e, o, h⟩ := exists_fresh A (w := w + v) (neg_le_iff_add_nonneg'.1 l) n
  obtain ⟨g, k⟩ := exists_apart_copy (e * n) z
  exact ⟨_, k, by simpa using (h.isLine.mul this o).smul g⟩

variable (A) in
theorem exists_line_off (w) (c : S.Countable) : ∃ q : (R A)ˣ, Lies Sᶜ q ∧ IsLine q w :=
  have ⟨q, _, h⟩ := exists_line A w (0 : A); have ⟨g, l, _⟩ := exists_off c q q; ⟨_, l, h.smul g⟩

theorem exists_untwist {n : (R A)ˣ} {q : a → (R A)ˣ} {s : a → b → A} (h : ∀ j i, s j i ∈ ratio 1 (n * q j)) (he : IsLine e u) (hn : IsLine n v) (z : u + v = 0)
    (c : S.Countable) (on : Lies S q) (off : Lies Sᶜ n) : ∃ τ ∈ form 0, ∃ x ∈ form 0, ∃ y ∈ form 0, ∃ σ, σ * τ = 1 ∧ x * y = 1 ∧ Lies Sᶜ τ ∧
      ∀ j i, τ * s j i * x ∈ ratio e (q j) := by
  obtain ⟨g, oe, far⟩ := exists_off c e (n, s)
  rw [apart_prod] at far
  obtain ⟨τ, hτ, o, σ, -, -, inv⟩ := ((z ▸ (he.smul g).mul hn far.1).iso .one).on c (lies_mul oe off) (.of_fixed smul_one)
  obtain ⟨x, hx, y, hy, inv', -⟩ := he.iso (he.smul g)
  refine ⟨τ, hτ.2, x, hx.2, y, hy, σ, inv, inv', o, fun j i => mul_ratio (mul_ratio (q' := g • e * (n * q j)) ?_ ?_) hx.1⟩
  · have := twist_ratio hτ.1 o (e := q j) (by simpa using on.apply j)
    rw [units_comm (on.apply j) (lies_mul oe off)] at this; simpa [mul_assoc] using this
  · obtain ⟨U, p, q⟩ := (far.2.symm.apply j).apply i; simpa using twist_ratio (h j i) p q

theorem exists_thin {q : b → (R A)ˣ} {w : b → Width} (h : ∀ j, IsLine (q j) (w j)) (c : S.Countable) (on : Lies S q) (u : Width) : ∃ δ > 0, ∃ n : (R A)ˣ, Lies Sᶜ n ∧
    IsLine n (-u - dg δ) ∧ ∀ j, Gives (n * q j) (-u - dg δ + w j) (dg δ) (vol m (dg δ + (-u - dg δ + w j))) := by
  obtain ⟨δ, d, thin⟩ := (eventually_all.2 fun j => eventually_all.2 fun k => eventually_imp_distrib_left.2 fun p : 0 < w j k - u k =>
    small (f := fun t => t) (g := fun _ => w j k - u k) p).pos
  obtain ⟨n, -, hn⟩ := exists_line A (-u - dg δ) q
  obtain ⟨g, off, -⟩ := exists_off c n q
  refine ⟨δ, d, _, off, hn.smul g, fun j => ?_⟩
  by_cases! p : ∀ k, 0 < w j k - u k
  · exact (((hn.smul g).mul (h j) (off.apart (on.apply j) disjoint_compl_left)).dense fun k => by dsimp; linarith [thin j k (p k)]).2 fun _ => d
  · obtain ⟨k, l⟩ := p; exact ⟨Unit, inferInstance, 0, fun _ => zero_mem _, (vol_zero (k := k) (by dsimp; linarith)).trans_le (ℓ.nonneg ..)⟩

theorem exists_kernel {r : Matrix a b A} {Q : a → (R A)ˣ} {q : b → (R A)ˣ} {w : b → Width} (k : ∀ i j, r i j ∈ ratio (q j) (Q i)) (h : ∀ j, IsLine (q j) (w j))
    (he : IsLine e u) (z : 0 < ε) : ∃ (ι : Type) (_ : Fintype ι) (s : Matrix b ι A), (∀ j i, s j i ∈ ratio e (q j) ⊓ form (w j - u)) ∧ r * s = 0 ∧
      ℓ.null (w · - u) r ≤ ℓ.len (fun _ => dg ε) s + ε := by
  classical
  obtain ⟨S, c, on⟩ := exists_lies (r, q)
  rw [lies_prod] at on
  obtain ⟨δ, d, n, on', hn, g⟩ := exists_thin h c on.2 u
  obtain ⟨T, c', ln⟩ := exists_lies n
  obtain ⟨E, off, hE, f⟩ := Len.Spanned.lines (v := dg δ) (fun _ => d) (fun i j => twist_ratio (k i j) ((on.1.apply i).apply j) on') g Spanning.out (c.union c')
  simp only [show ∀ j, dg δ + (-u - dg δ + w j) = w j - u from fun _ => by abel, ← mul_assoc] at f
  obtain ⟨ι, _, s, hs, kills, l⟩ := f ε z
  obtain ⟨τ, hτ, x, hx, y, hy, σ, inv, inv', o, mem⟩ := exists_untwist (hs · · |>.1) he (hE.isLine.mul hn (off.apart ln (by grind))) (by abel) c on.2
    (lies_mul (off.mono (by grind)) on')
  refine ⟨ι, ‹_›, of fun j i => τ * s j i * x, fun j i => ⟨mem j i, mul_form (Filtered.mul_mem hτ (hs j i).2) hx⟩, ?_, l.trans (add_le_add_left ?_ _)⟩
  · ext i j
    simpa [mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc, (commute_of ((on.1.apply i).apply _) o).left_comm] using congr(τ * $kills i j * x)
  · exact ℓ.le (diagonal fun _ => σ) (diagonal fun _ => y) (fun _ _ => by rw [diagonal_apply]; split <;> simp [hy]) (by ext; simp [mul_assoc, inv']; simp [← mul_assoc, inv])

theorem exists_solution {x : A} {y : b → A} (hx : x ∈ ratio q' q) (hy : ∀ i, y i ∈ ratio e q) (hq : IsLine q' u) (he : IsLine e (u + v))
    (h : ∀ t > 0, ℓ.len (Option.elim · (dg t) fun _ => v + dg t) (of fun (_ : Unit) (j : Option b) => j.elim x y) ≤ ℓ.row (v + dg t) y) :
    ∃ z : b → A, (∀ i, z i ∈ ratio q' e ⊓ form v) ∧ x = y ⬝ᵥ z := by
  classical
  suffices ∀ ε > 0, ∃ (n : (R A)ˣ) (c : A) (z : b → A), c ∈ ratio n q' ∧ c ∈ form (0 + dg ε) ∧ (∀ i, z i ∈ ratio n e) ∧ (∀ i, z i ∈ form (v + dg ε)) ∧
      x * c = y ⬝ᵥ z ∧ 1 - ε ≤ γ c by
    choose! n c z rc hc rz hz eq l using this
    obtain ⟨_, -, f⟩ := exists_width (of fun (_ : Unit) (j : Option b) => j.elim x y)
    refine (lim (A := A)).eventually_const.1 ?_
    filter_upwards [Lim.ratio hc rc, Lim.form hc, Lim.full hc l, eventually_all.2 fun i => (Lim.ratio (hz · · i) (rz · · i)).and ((Lim.form (hz · · i)).and (Lim.form_const (y i))),
      Lim.unit_const e, Lim.unit_const q', Lim.form_const x,
      Lim.equation (x := fun _ => x) (s := fun _ => y) (fun _ => Lim.wide (f () none)) hc (fun _ p i => Lim.wide (f () (some i)) p) hz eq] with Λ rc hc l hz i j k eq
    obtain ⟨d, hd, inv, -⟩ := Common.inverse hc.1 l
    exact ⟨_, fun l => ⟨i ▸ j ▸ mul_ratio (hz l).1 (inv_ratio rc inv), mul_form (hz l).2.1.1 hd⟩,
      by simpa [mul_assoc, inv, k, (hz _).2.2, Finset.sum_mul, dotProduct] using congr($eq * d)⟩
  intro ε p
  specialize h ε p
  set r := of fun (_ : Unit) (j : Option b) => j.elim x y
  set w : Option b → Width := (Option.elim · (dg ε) fun _ => v + dg ε)
  obtain ⟨δ, d, loss⟩ := (small (f := fun t => vol m (dg t + dg ε) * (1 - ε + t) + (ℓ.null (dg t + w ·) r - ℓ.null w r + t)) (g := fun _ => vol m (dg ε))
    (by simpa [vol_pos (w := dg ε) fun _ => p])).pos
  obtain ⟨n, -, hn⟩ := exists_line A (u - dg ε) e
  obtain ⟨S, c, on⟩ := exists_lies (r, fun j : Option b => j.elim q' fun _ => e)
  obtain ⟨E, off, hE⟩ := exists_line_off A (dg ε - u) c
  rw [lies_prod] at on
  obtain ⟨ι, _, s, hs, kills, l⟩ := exists_kernel (r := r) (Q := fun _ => E * q) (q := (E * Option.elim · q' fun _ => e)) (w := w)
    (fun i j => twist_ratio (j.rec hx hy) ((on.1.apply i).apply j) off) (Option.rec
      (by simpa [w] using hE.mul hq (off.apart (on.2.apply none) disjoint_compl_left)) fun i => by
      simpa [w, add_comm v, ← add_assoc] using hE.mul he (off.apart (on.2.apply (some i)) disjoint_compl_left)) .one d
  simp only [sub_zero] at hs l
  obtain ⟨k, hk, full⟩ := exists_unit (v := dg δ) (w := dg ε) (hs none) d
  have mem j := dot_sec (hs j) hk
  obtain ⟨τ, hτ, u, hu, u', -, σ, inv, inv', o, rat⟩ := exists_untwist (fun j (_ : Unit) => (mem j).1) hn hE (by simp) c on.2 off
  have f j := Filtered.mul_mem (Filtered.mul_mem hτ (mem j).2) hu
  refine ⟨n, _, _, rat none (), by simpa [w] using f none, fun i => neg_mem (rat (some i) ()), by simpa [w] using (f <| some ·), ?_, ?_⟩
  · have : ∑ j, r () j * (s j ⬝ᵥ k) = 0 := congrFun (show r *ᵥ s *ᵥ k = 0 by simp [kills]) ()
    replace : ∑ j, r () j * (τ * (s j ⬝ᵥ k) * u) = 0 := by
      simpa only [Finset.mul_sum, Finset.sum_mul, mul_assoc, (commute_of ((on.1.apply ()).apply _) o).left_comm, mul_zero, zero_mul] using congr(τ * $this * u)
    rw [dotProduct.eq_1 y]; simpa [r, add_eq_zero_iff_eq_neg] using this
  have g := γ_mul_le σ (τ * (s none ⬝ᵥ k) * u) u'
  simp only [mul_assoc, inv', mul_one] at g; simp only [← mul_assoc, inv, one_mul] at g
  let X : Matrix Unit (Option b) A := of fun _ j => j.elim 1 0
  have i := (ℓ.rel_le (u := w) (g := X) (k := r) 1 1 1 (.one fun _ => by widths) (by simp) (by simp)).trans
    (ℓ.rel_le_span (u := fun _ => dg δ) (v := (dg δ + w ·)) X (fun _ _ => widen (hs ..).2) kills)
  have j := ℓ.two (v := w) (f := fromRows X r) (u := fun _ => v + dg ε) (g := of fun _ : Unit => y) (s := fun _ => dg ε) (h := (1 : Matrix Unit Unit A)) .inr _ .inl
    (fun _ => none) (.sub (e := some) fun _ => le_rfl) (by simp [mul_apply, one_apply, r]) (by simp [mul_apply, one_apply, X]) (by simp [X])
  rw [Len.rel, show X * s = of fun _ => s none by ext; simp [X, mul_apply]] at i; rw [ℓ.unit] at j
  refine g.trans' (not_lt.1 fun lt => ?_)
  linarith [mul_le_mul_of_nonneg_left lt.le (vol_nonneg m (dg δ + dg ε))]

end SteinbergForms.Canonical.Forms
