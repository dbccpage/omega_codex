import Gln.GaussianModel.SteinbergForms.HodgeMetric.TateLimit.Defs

noncomputable section

namespace SteinbergForms.Cover

open GaussianFoundations GaussianFoundations.Laurent Filter Submodule Topology

variable {R : Type} [MeanField R] {α : Type*} [MulAction Laurent.Sym α] {z : α}

theorem apart_of_lies {β γ : Type*} [MulAction Laurent.Sym β] [MulAction Laurent.Sym γ] {w : γ} {y : Laurent.Frame} {a : β}
    (l : Lies (Set.range y) w) (k : a ⫫ y) : a ⫫ w := .symm ⟨_, l, Laurent.Frame.apart_iff.1 k.symm⟩

theorem exists_cover {β γ : Type*} [MulAction Laurent.Sym β] [MulAction Laurent.Sym γ] {w : γ} (h : z ⫫ w) :
    ∃ y : Laurent.Frame, z ⫫ y ∧ ∀ a : β, a ⫫ y → a ⫫ w := h.symm.exists_frame.imp fun _ k => ⟨k.1.symm, fun _ => apart_of_lies k.2⟩

theorem mul_mem_of {A B C : Submodule ℤ R} {x : R} (m : x ∈ A * B) (l r : R) (h : ∀ a ∈ A, ∀ b ∈ B, l * a * (b * r) ∈ C) : l * x * r ∈ C :=
  Submodule.mul_induction_on m (fun a p b q => by simpa only [mul_assoc] using h a p b q) fun _ _ p q => by
    simpa only [mul_add, add_mul] using add_mem p q

theorem span_mul_mem_of {s : Set R} {B C : Submodule ℤ R} {x : R} (m : x ∈ span ℤ s * B) (l r : R) (h : ∀ a ∈ s, ∀ b ∈ B, l * a * (b * r) ∈ C) :
    l * x * r ∈ C :=
  mul_mem_of m l r fun _ p b q => span_le (p := C.comap ((LinearMap.mulRight ℤ (b * r)).comp (.mulLeft ℤ l))).2 (h · · b q) p

theorem mul_span_mem_of {s : Set R} {A C : Submodule ℤ R} {x : R} (m : x ∈ A * span ℤ s) (l r : R) (h : ∀ a ∈ A, ∀ b ∈ s, l * a * (b * r) ∈ C) :
    l * x * r ∈ C :=
  mul_mem_of m l r fun a p _ q => span_le (p := C.comap ((LinearMap.mulLeft ℤ (l * a)).comp (.mulRight ℤ r))).2 (h a p) q

theorem exists_finset_right {A B : Submodule ℤ R} {x : R} (m : x ∈ A * B) : ∃ s : Finset R, ↑s ⊆ (B : Set R) ∧ x ∈ A * span ℤ s := by
  classical
  refine Submodule.mul_induction_on m (fun a p b q => ⟨{b}, by simpa, Submodule.mul_mem_mul p (subset_span (by simp))⟩) ?_
  rintro x y ⟨s, a, p⟩ ⟨t, b, q⟩
  exact ⟨s ∪ t, by simp [a, b], by rw [Finset.coe_union, span_union, Submodule.mul_sup]; exact add_mem_sup p q⟩

def away (β : Type*) [MulAction Laurent.Sym β] [Nominal α] (z : α) : Filter β where
  sets := {s | ∃ y : Laurent.Frame, z ⫫ y ∧ ∀ a, a ⫫ y → a ∈ s}
  univ_sets := (Laurent.Frame.exists_fresh z).imp fun _ h => ⟨h.symm, by simp⟩
  sets_of_superset := fun ⟨y, a, h⟩ l => ⟨y, a, fun b k => l (h b k)⟩
  inter_sets := fun ⟨_, a, h⟩ ⟨_, a', h'⟩ =>
    have ⟨y, b, k⟩ := exists_cover (β := β) (apart_prod.2 ⟨a, a'⟩)
    ⟨y, b, fun c d => (apart_prod.1 (k c d)).imp (h c) (h' c)⟩

theorem away_apart {β γ : Type*} [MulAction Laurent.Sym β] [MulAction Laurent.Sym γ] [Nominal α] {w : γ} (h : z ⫫ w) : ∀ᶠ a in away β z, a ⫫ w :=
  exists_cover h

macro "split_apart" : tactic => `(tactic| (simp only [Prod.smul_mk, prod_apart, apart_prod] at *; casesm* _ ∧ _))

namespace Host

variable (H : Host R) {L Λ E M : H.Line} {f a x ι q : R} {Ψ Φ : Width} {δ ε s : ℝ}

theorem zero_one {N : H.Line → Submodule ℤ R} (right : ∀ Λ, ∀ x ∈ N Λ, ∀ c ∈ H.S 0, x * c ∈ N Λ)
    (left : ∀ Λ, ∀ x ∈ N Λ, ∀ᶠ p in away (R × H.Line) Λ, p.1 ∈ H.Hom Λ p.2 → p.1 * x ∈ N p.2)
    (copy : ∀ (g : Laurent.Sym) Λ, ∀ x ∈ N Λ, g • x ∈ N (g • Λ)) (move : ∀ u ∈ H.shifts, ∀ Λ, ∀ x ∈ N Λ, u.ring x ∈ N (u.line Λ))
    (l : H.IsLine Λ) (m : x ∈ N Λ) (ne : x ≠ 0) (lM : H.IsLine M) (wM : H.width Λ ≤ H.width M) (p : 0 < ε) : ∃ y ∈ N M, 1 - ε ≤ ‖y‖ := by
  obtain ⟨E, b, θ, lE, wE, uθ, pos, d, mb⟩ : ∃ (E : H.Line) (b θ : R), H.IsLine E ∧ H.width E = H.width Λ ∧ IsUnit θ ∧ 0 < ‖b‖ ∧ E ⫫ b ∧ b * θ ∈ N E := by
    obtain ⟨y, _, h⟩ := left Λ x m
    obtain ⟨L, l', w, _⟩ := H.exists_line (-H.width Λ) (Λ, x, y)
    obtain ⟨E, lE, wE, _⟩ := H.exists_line (H.width Λ) (L, Λ, x, y)
    split_apart
    obtain ⟨τ, t, ut, _⟩ := H.exists_unit (H.isLine_mul l l' (by apart)) H.isLine_one (by simp [w]) (E, y)
    obtain ⟨θ, mθ, uθ, _⟩ := H.exists_unit H.isLine_one (H.isLine_mul lE l' (by apart)) (by simp [w, wE]) (Λ, x, y)
    split_apart
    refine ⟨E, τ * x, θ, lE, wE, uθ, MeanField.norm_pos (ut.mul_right_eq_zero.not.2 ne), by apart, ?_⟩
    rw [mul_assoc, comm x θ, ← mul_assoc]
    exact h (τ * θ, E) (by apart) (H.comp (L' := Λ * L * E) (H.twist t lE (by apart) rfl) (H.twist mθ l (by apart) (by simp)))
  by_contra! no
  have (n : ℕ) : ∃ a ∈ N M, n * (ε * ‖b‖ / 2) ≤ ‖a‖ := by
    induction n with
    | zero => exact ⟨0, zero_mem _, by simp [MeanField.norm_zero']⟩
    | succ n ih =>
      obtain ⟨a, ma, ih⟩ := ih
      obtain ⟨u, mu, h⟩ := H.spread a b (ε * ‖b‖ / 2) (by positivity)
      have := apart_of_conj u.line_smul u.ring_smul d
      obtain ⟨y, _, k⟩ := left _ _ (move u mu _ _ mb)
      obtain ⟨π, dπ⟩ := exists_apart_copy M (u.ring b, y)
      obtain ⟨dπ, _⟩ := apart_prod.1 dπ
      obtain ⟨f, mf, uf, df⟩ := H.exists_unit (u.isLine lE) (H.isLine_smul π lM) (by simpa [wE]) (u.ring b, y)
      obtain ⟨_, _⟩ := apart_prod.1 df
      obtain ⟨g, fix, dg⟩ := Apart.exists_copy (x := M) (z := π⁻¹ • u.ring b) (by simpa using dπ.smul π⁻¹) a
      have := copy (g⁻¹ * π⁻¹) _ _ (k (f, π • M) (by apart) mf)
      dsimp only at this
      rw [map_mul, left_comm f (u.ring b), smul_mul', mul_smul _ _ (π • M), inv_smul_smul, inv_smul_eq_iff.2 fix.symm] at this
      obtain ⟨c, mc, c', mc', h⟩ := h (g⁻¹ * π⁻¹) (by simpa [mul_smul] using dg.symm.smul g⁻¹) _
        ((uf.mul (uθ.map u.ring)).map (MulSemiringAction.toRingHom _ _ (g⁻¹ * π⁻¹)))
      exact ⟨_, add_mem (right _ _ ma c' mc') (right _ _ this c mc), .trans (by push_cast; nlinarith [no a ma]) h⟩
  obtain ⟨n, h⟩ := exists_lt_nsmul (show 0 < ε * ‖b‖ / 2 by positivity) 1
  obtain ⟨a, -, k⟩ := this n
  rw [nsmul_eq_mul] at h
  linarith [MeanField.norm_le_one a]

def Thin (δ : ℝ) (Ψ : Width) (a : R) : Prop := ∃ L, H.IsLine L ∧ H.width L ≤ both δ ∧ ∃ t ∈ H.Hom 1 L, IsUnit t ∧ t * a ∈ H.Hom 1 L * H.S Ψ

theorem mul_right {A : Submodule ℤ R} {Θ : Width} (h : a ∈ A * H.S Ψ) (k : x ∈ H.S Φ) (l : ∀ i, Ψ i + Φ i ≤ Θ i := by weights) :
    a * x ∈ A * H.S Θ := by
  simpa using mul_mem_of h 1 x fun _ p _ q => mul_mem_mul (by simpa using p) (H.mul_mem q k l)

theorem mono_right {A : Submodule ℤ R} (h : a ∈ A * H.S Ψ) (l : ∀ i, Ψ i ≤ Φ i := by weights) : a ∈ A * H.S Φ := by
  simpa using H.mul_right h H.one_mem (by simpa using l)

theorem comp_left {A : Submodule ℤ R} (h : f ∈ H.Hom L M) (k : a ∈ H.Hom E L * A) : f * a ∈ H.Hom E M * A := by
  simpa using mul_mem_of k f 1 fun _ p _ q => mul_mem_mul (H.comp h p) (by simpa using q)

theorem fractions (n : ℕ) (K : ℝ) (p : 0 < ε) : ∃ κ > 0, ∀ η > 0, η ≤ 1 → ∀ δ ≤ κ * η, ∀ Ψ ≤ both (K * η), ∀ a : Fin n → R,
    (∀ i, H.Thin δ Ψ (a i)) → ∃ c ∈ H.S (both η), 1 - ε ≤ ‖c‖ ∧ ∀ i, a i * c ∈ H.S (Ψ + both η) := by
  induction n generalizing K ε with
  | zero => exact ⟨1, one_pos, fun η _ _ _ _ _ _ _ _ => ⟨1, H.mono H.one_mem, by simpa [MeanField.norm_one'] using p.le, nofun⟩⟩
  | succ n ih =>
    obtain ⟨κ, k, ih⟩ := ih (2 * K) (half_pos p)
    obtain ⟨κ', k', h⟩ := H.fraction (2 * K + 1) _ (half_pos p)
    refine ⟨min κ κ' / 2, by positivity, fun η e l δ d Ψ w a t => ?_⟩
    have w (i) : Ψ i ≤ K * η := w i
    obtain ⟨c, m, r, s⟩ := ih _ (half_pos e) (by linarith) δ (by nlinarith [min_le_left κ κ']) Ψ (fun i => by dsimp [both]; linarith [w i]) _
      (t ·.succ)
    obtain ⟨L, i, v, t, mt, u, f⟩ := t 0
    obtain ⟨c', m', r', s'⟩ := h _ (half_pos e) (by linarith) L i (v.trans fun _ => by dsimp [both]; nlinarith [min_le_right κ κ']) t mt u
      (Ψ + both (η / 2)) (fun i => by dsimp [both]; linarith [w i]) (a 0 * c) (mul_assoc t _ _ ▸ H.mul_right f m)
    refine ⟨c * c', H.mul_mem m m', by linarith [MeanField.sylvester c c'], Fin.cases ?_ fun i => ?_⟩ <;> rw [← mul_assoc]
    exacts [H.mono s', H.mul_mem (s i) m']

def Fresh (δ : ℝ) (Λ : H.Line) (P : H.Line → R → Prop) : Prop :=
  ∀ᶠ p in away (R × H.Line) Λ, H.IsLine p.2 → H.width p.2 = both δ → p.1 ∈ H.Hom Λ p.2 → P p.2 p.1

def Weak (δ : ℝ) (Ψ : Width) (Λ : H.Line) : Submodule ℤ R where
  carrier := {ι | H.Fresh δ Λ fun M h => h * ι ∈ H.Hom 1 M * H.S Ψ}
  zero_mem' := by simp [Fresh]
  add_mem' a b := Set.mem_ofPred.2 <| (Eventually.and (f := away _ Λ) (Set.mem_ofPred.1 a) (Set.mem_ofPred.1 b)).mono fun _ k l w m => by simpa only [mul_add] using add_mem (k.1 l w m) (k.2 l w m)
  smul_mem' c _ a := Set.mem_ofPred.2 <| (Set.mem_ofPred.1 a).mono fun _ k l w m => by simpa only [mul_smul_comm] using Submodule.smul_mem _ c (k l w m)

theorem mem_weak : ι ∈ H.Weak δ Ψ Λ ↔ H.Fresh δ Λ fun M h => h * ι ∈ H.Hom 1 M * H.S Ψ := .rfl

theorem weak_mono (m : ι ∈ H.Weak δ Ψ Λ) (l : ∀ i, Ψ i ≤ Φ i := by weights) : ι ∈ H.Weak δ Φ Λ :=
  H.mem_weak.2 <| (H.mem_weak.1 m).mono fun _ k a b c => H.mono_right (k a b c) l

variable {H} in
theorem Fresh.left {P} (h : H.Fresh δ Λ P) : ∀ᶠ p in away (R × H.Line) Λ, p.1 ∈ H.Hom Λ p.2 → H.Fresh δ p.2 fun M h => P M (h * p.1) :=
  have ⟨y, a, h⟩ := h
  ⟨y, a, fun (f, _) b m => ⟨y, (prod_apart.1 b).2, fun (g, M) c l w i =>
    h (g * f, M) ((apart_mul' (prod_apart.1 c).1 (prod_apart.1 b).1).prod (prod_apart.1 c).2) l w (H.comp i m)⟩⟩

variable {H} in
theorem Fresh.smul {P} (h : H.Fresh δ Λ P) (g : Laurent.Sym) : H.Fresh δ (g • Λ) fun M h => P (g⁻¹ • M) (g⁻¹ • h) :=
  have ⟨y, a, h⟩ := h
  ⟨g • y, a.smul g, fun p b l w m => h (g⁻¹ • p) (by simpa using b.smul g⁻¹) (H.isLine_smul _ l) (by simpa) (by simpa using H.smul_hom g⁻¹ m)⟩

theorem weak_large (l : H.IsLine Λ) (m : ι ∈ H.Weak δ Ψ Λ) (ne : ι ≠ 0) (lM : H.IsLine M) (wM : H.width Λ ≤ H.width M) (p : 0 < ε) :
    ∃ y ∈ H.Weak δ Ψ M, 1 - ε ≤ ‖y‖ := by
  refine H.zero_one (fun _ x k c m => H.mem_weak.2 <| (H.mem_weak.1 k).mono fun _ k l w i => by simpa only [mul_assoc] using H.mul_right (k l w i) m)
    (fun _ _ k => (H.mem_weak.1 k).left.mono fun _ k m => by simpa only [mul_assoc, mem_weak] using k m)
    (fun g Λ x k => H.mem_weak.2 <| ((H.mem_weak.1 k).smul g).mono fun p k l w m => ?_) (fun u _ Λ x k => H.mem_weak.2 ?_) l m ne lM wM p
  · have : g • (g⁻¹ • p.1 * x) ∈ H.Hom 1 p.2 * H.S Ψ := Submodule.mul_induction_on (k l w m)
      (fun _ a _ b => by rw [smul_mul']; exact Submodule.mul_mem_mul (by simpa using H.smul_hom g a) (H.smul_mem g b))
      fun _ _ a b => by rw [smul_add]; exact add_mem a b
    simpa using this
  obtain ⟨y, a, k⟩ := H.mem_weak.1 k
  have conj (g : Laurent.Sym) (y : Laurent.Frame) : u.perm • g • y = (u.perm * g * u.perm⁻¹) • u.perm • y := by simp [mul_smul]
  refine ⟨u.perm • y, apart_of_conj u.line_smul conj a, fun (h, N) d l w m => ?_⟩
  obtain ⟨M, l', w', dM⟩ := H.exists_line (both δ) y
  have := apart_of_conj u.line_smul conj dM
  obtain ⟨_, _⟩ := prod_apart.1 d
  dsimp only at l w m ⊢
  obtain ⟨f, i, uf, _⟩ := H.exists_unit l (u.isLine l') (by simp [w, w']) (u.perm • y)
  obtain ⟨v, mv, e⟩ := u.hom_iff.1 (H.comp i m)
  have dv : v ⫫ y := (smul_apart_smul (g := u.perm)).1 <| (show f * h ⫫ u.perm • y by apart).of fun g k => by
    rw [← inv_smul_eq_iff]; refine u.injective ?_
    simpa [mul_smul, e, k, -smul_mul'] using u.ring_smul (u.perm⁻¹ * g * u.perm) v
  have : u.ring (v * x) ∈ H.Hom 1 (u.line M) * H.S Ψ := Submodule.mul_induction_on (k (v, M) (by apart) l' w' mv)
    (fun _ a _ b => by rw [map_mul]; exact Submodule.mul_mem_mul (map_one u.line ▸ u.hom a) (u.form b))
    fun _ _ a b => by rw [map_add]; exact add_mem a b
  simpa [e, mul_assoc, inv_mul_left uf] using H.comp_left (H.inv_hom i uf (by simp [w, w'])) this

def Good (w Ψ : Width) : Prop := ∀ ε > 0, ∃ δ ∈ Set.Icc 0 ε, ∃ Λ, H.IsLine Λ ∧ H.width Λ ≤ -w ∧ ∃ ι ∈ H.Weak δ (Ψ + both ε) Λ, ι ≠ 0

theorem exists_step : ∃ (n : ℕ) (C : ℝ), ∀ s (w : Width), w.Pos → w ≤ both s → ∀ δ ≥ C * s, ∀ E, H.IsLine E → H.width E ≤ 0 → ∀ P, H.Fresh δ E P → ∀ y : R,
    ∃ (Λ : H.Line) (e : Fin n → R) (p : R), H.IsLine Λ ∧ H.width Λ = H.width E - w ∧ IsUnit p ∧
      (∀ i, e i ∈ H.Hom Λ E ∧ e i ⫫ y ∧ H.Thin s 0 (e i * p)) ∧ H.Fresh δ Λ fun M h => ∃ c : Fin n → R, (∀ i, P M (c i)) ∧ h = ∑ i, c i * e i := by
  obtain ⟨n, C, kos⟩ := H.koszul
  refine ⟨n, C, fun s w pos ws δ big E lE wE P ⟨a, da, old⟩ y => ?_⟩
  obtain ⟨L, l, wL, d⟩ := H.exists_line (-w) (E, y, a)
  obtain ⟨z, dz, on⟩ := d.symm.exists_frame
  obtain ⟨e, p, b, u, db, me, rel, gen⟩ := kos s L l (by simpa [wL]) (fun i => by simpa [wL] using ws i) z dz.symm
  have de (i) := apart_of_lies on (me i).2
  have := apart_of_lies on (prod_apart.1 db).2.symm
  have := (prod_apart.1 db).1
  obtain ⟨_, -⟩ := apart_prod.1 ‹b ⫫ _›
  obtain ⟨_, -, _⟩ : L ⫫ E ∧ L ⫫ y ∧ L ⫫ a := by simpa using d
  simp only [apart_prod] at de
  refine ⟨L * E, e, p, H.isLine_mul l lE ‹_›, by simp [wL, neg_add_eq_sub], u, fun i => ⟨?_, (de i).2.1, ?_⟩, ?_⟩
  · have := (de i).1; exact H.twist (me i).1 lE (by apart) rfl
  · obtain ⟨N, l, w, t, m, u, h⟩ := rel i
    exact ⟨N, l, w, t, m, u, by simpa using Submodule.mul_mem_mul h H.one_mem⟩
  filter_upwards [away_apart (show L * E ⫫ (b, a) by apart)] with (h, M) d lM wM m
  obtain ⟨d, d'⟩ := apart_prod.1 d
  dsimp only at lM wM m ⊢
  obtain ⟨c, mc, eq⟩ := gen E M lE lM (lies_prod.1 on).1 (wM ▸ fun i => add_le_of_nonpos_of_le (wE i) big) h m d
  obtain ⟨g, fix, dc⟩ := (d'.prod (da.prod (pi_apart.2 fun i => (de i).2.2))).exists_copy c
  simp only [Prod.smul_mk, Prod.mk.injEq, funext_iff, Pi.smul_apply] at fix
  exact ⟨g • c, fun i => old (_, M) ((dc.apply i).prod (prod_apart.1 d').2) lM wM (by simpa [fix] using H.smul_hom g (mc i)),
    by simpa [Finset.smul_sum, fix] using congrArg (g • ·) eq⟩

theorem exists_good : ∃ C > 0, ∀ s > 0, ∀ w ≤ both s, H.Good w (both (C * s)) := by
  obtain ⟨n, C, kos⟩ := H.exists_step
  obtain ⟨κ, k, fr⟩ := H.fractions n 0 (ε := 1 / 3) (by norm_num)
  have key {η δ} (e : 0 < η) (e' : η ≤ 1) (d : C * (κ * η) ≤ δ) (j : ℕ) : ∃ Λ, H.IsLine Λ ∧ H.width Λ = both (-(j * (κ * η))) ∧
      ∃ ι ∈ H.Weak δ (both (j * η)) Λ, ι ≠ 0 := by
    induction j with
    | zero => exact ⟨1, H.isLine_one, by ext; simp, 1,
        H.mem_weak.2 <| .of_forall fun _ _ _ m => Submodule.mul_mem_mul m (H.mono H.one_mem (by simp)), one_ne_zero⟩
    | succ j ih =>
      obtain ⟨E, lE, wE, y, m, ne⟩ := ih
      obtain ⟨y, m, r⟩ := H.weak_large lE m ne lE le_rfl (ε := 1 / 3) (by norm_num)
      obtain ⟨Λ, x, p, l, w, u, a, gen⟩ := kos _ (both (κ * η)) (fun _ => mul_pos k e) le_rfl δ d E lE
        (wE ▸ fun _ => neg_nonpos.2 (by positivity)) _ (H.mem_weak.1 m) y
      obtain ⟨c, -, rc, mc⟩ := fr η e e' _ le_rfl 0 (fun _ => by simp) (x · * p) (a · |>.2.2)
      obtain ⟨g, fix, b⟩ := (pi_apart.2 (a · |>.2.1)).exists_copy (p * c)
      refine ⟨Λ, l, by ext; simp [w, wE]; ring, g • (p * c) * y, H.mem_weak.2 <| gen.mono fun _ h l w m => ?_, ne_zero_of_norm ?_⟩
      · obtain ⟨v, mv, eq⟩ := h l w m
        simp only [eq, Finset.sum_mul]
        refine sum_mem fun i _ => ?_
        have s := H.smul_mem g (mc i)
        rw [mul_assoc, smul_mul', show g • x i = x i from congrFun fix i] at s
        have := (a i).2.1
        rw [mul_assoc, ← mul_assoc (x i), comm _ y, ← mul_assoc]
        exact H.mul_right (mv i) s (by push_cast; weights)
      · have := MeanField.sylvester (g • (p * c)) y
        rw [MeanField.norm_smul, MeanField.norm_unit_mul _ u] at this; linarith
  refine ⟨κ⁻¹, by positivity, fun s p w ws ε e => ?_⟩
  have t := tendsto_const_div_atTop_nhds_zero_nat (κ⁻¹ * s)
  obtain ⟨j, j₀, j₁, j₂⟩ := ((eventually_gt_atTop 0).and ((t.eventually_le_const one_pos).and
    (((t.const_mul κ).const_mul C).eventually_le_const (by simpa using e : _ < ε)))).exists
  obtain ⟨Λ, l, v, ι, m, ne⟩ := key (by positivity) j₁ j₂ j
  refine ⟨ε, ⟨e.le, le_rfl⟩, Λ, l, v ▸ fun i => neg_le_neg ((ws i).trans_eq (by simp only [both]; field_simp)), ι, H.weak_mono m ?_, ne⟩
  rw [mul_div_cancel₀ _ (by positivity)]; weights

theorem exists_finset_mem_weak_of_forall_mul_mem (l : H.IsLine Λ) (w : (-H.width Λ).Pos) (d : Λ ⫫ z) (pos : 0 < δ) : ∃ e : Finset R, (∃ p ∈ e, IsUnit p) ∧
    (∀ h ∈ e, h ∈ H.Hom Λ 1 ∧ h ⫫ z) ∧ ∀ Ψ ι, (∀ h ∈ e, h * ι ∈ H.S Ψ) → ι ∈ H.Weak δ Ψ Λ := by
  classical
  let Tests (Λ) (e : Finset R) := (∀ h ∈ e, h ∈ H.Hom Λ 1) ∧ H.Fresh δ Λ fun M h => ∀ Ψ ι, (∀ h ∈ e, h * ι ∈ H.S Ψ) → h * ι ∈ H.Hom 1 M * H.S Ψ
  have copy {Λ e} (t : Tests Λ e) (g : Laurent.Sym) : Tests (g • Λ) (e.image (g • ·)) := by
    refine ⟨Finset.forall_mem_image.2 fun h m => by simpa using H.smul_hom g (t.1 h m), (t.2.smul g).mono fun p k l w m Ψ ι s => ?_⟩
    have : g • (g⁻¹ • p.1 * g⁻¹ • ι) ∈ H.Hom 1 p.2 * H.S Ψ := Submodule.mul_induction_on
      (k l w m Ψ _ fun h m => by simpa using H.smul_mem g⁻¹ (s _ (Finset.mem_image_of_mem _ m)))
      (fun _ a _ b => by rw [smul_mul']; exact Submodule.mul_mem_mul (by simpa using H.smul_hom g a) (H.smul_mem g b))
      fun _ _ a b => by rw [smul_add]; exact add_mem a b
    simpa using this
  obtain ⟨n, C, kos⟩ := H.exists_step
  obtain ⟨N, n₀, n₁⟩ := ((eventually_gt_atTop 0).and (((tendsto_const_div_atTop_nhds_zero_nat ‖H.width Λ‖).const_mul C).eventually_le_const
    (by simpa using pos : _ < δ))).exists
  have key (j : ℕ) : ∃ E e, H.IsLine E ∧ H.width E = (j / N : ℝ) • H.width Λ ∧ Tests E e := by
    induction j with
    | zero => exact ⟨1, {1}, H.isLine_one, by simp, by simpa using H.one_hom H.isLine_one,
        .of_forall fun _ _ _ m _ _ h => Submodule.mul_mem_mul m (by simpa using h)⟩
    | succ j ih =>
      obtain ⟨E, e, lE, wE, m, t⟩ := ih
      obtain ⟨L, x, p, l, v, -, a, gen⟩ := kos _ (-H.width Λ · / N) (fun i => div_pos (w i) (by positivity))
        (fun i => div_le_div_of_nonneg_right ((neg_le_abs _).trans (norm_le_pi_norm (H.width Λ) i)) N.cast_nonneg) δ n₁ E lE
        (wE ▸ smul_nonpos_of_nonneg_of_nonpos (by positivity) fun i => by simpa using (w i).le) _ t 1
      refine ⟨L, Finset.image₂ (· * x ·) e .univ, l, by ext; simp [v, wE]; ring, Finset.forall_mem_image₂.2 fun h k i _ => H.comp (m h k) (a i).1,
        gen.mono fun _ h l w m Ψ ι s => ?_⟩
      obtain ⟨c, mc, eq⟩ := h l w m
      simp only [eq, Finset.sum_mul, mul_assoc]
      exact sum_mem fun i _ => mc i _ _ fun h m => mul_assoc h _ _ ▸ s _ (Finset.mem_image₂_of_mem m (Finset.mem_univ i))
  obtain ⟨E, e, lE, wE, m, t⟩ := key N
  obtain ⟨y, _, t⟩ := t.left
  obtain ⟨g, _⟩ := exists_apart_copy Λ y
  have v : H.width E = H.width (g • Λ) := by simp [wE, n₀.ne']
  obtain ⟨f, mf, u, _⟩ := H.exists_unit lE (H.isLine_smul g l) v.le y
  obtain ⟨e, t⟩ : ∃ e, Tests Λ e := ⟨_, inv_smul_smul g Λ ▸ copy (e := e.image (· * f⁻¹)) ⟨Finset.forall_mem_image.2 fun h k =>
    H.comp (m h k) (H.inv_hom mf u v), (t (f, g • Λ) (by apart) mf).mono fun _ h l w m Ψ ι s => by
      simpa [mul_assoc, mul_inv_left u] using h l w m Ψ (f⁻¹ * ι) (by simpa [mul_assoc] using s)⟩ g⁻¹⟩
  obtain ⟨g, fix, ap⟩ := d.exists_copy fun h : e => h.1
  obtain ⟨m, t⟩ := fix ▸ copy t g
  obtain ⟨p, mp, up, dp⟩ := H.exists_unit l H.isLine_one (fun i => by simpa using (w i).le) z (d.of (by simp))
  exact ⟨insert p (e.image (g • ·)), ⟨p, by simp, up⟩, (Finset.forall_mem_insert ..).2 ⟨⟨mp, dp⟩, fun h k =>
    ⟨m h k, let ⟨h, k, e⟩ := Finset.mem_image.1 k; e ▸ ap.apply ⟨h, k⟩⟩⟩,
    fun Ψ ι s => H.mem_weak.2 <| t.mono fun _ h l w m => h l w m Ψ ι fun h k => s h (Finset.mem_insert_of_mem k)⟩

theorem thin_of_weak (p : 0 ≤ δ) (m : ι ∈ H.Weak δ Ψ Λ) : ∀ᶠ f in away R Λ, f ∈ H.Hom Λ 1 → H.Thin δ Ψ (f * ι) := by
  obtain ⟨y, a, m⟩ := H.mem_weak.1 m
  obtain ⟨M, l, w, _⟩ := H.exists_line (both δ) y
  obtain ⟨t, i, u, _⟩ := H.exists_unit H.isLine_one l (fun _ => by simpa [w]) y
  exact ⟨y, a, fun f _ h => ⟨M, l, w.le, t, i, u, mul_assoc t f ι ▸ m (t * f, M) (by apart) l w (H.comp i h)⟩⟩

theorem exists_thin (n : ℕ) (Φ : Width) (p : 0 < ε) : ∀ᶠ δ₀ in 𝓝 (0 : ℝ), ∀ δ ≤ δ₀, ∀ Ψ ≤ Φ, ∀ a : Fin n → R, (∀ i, H.Thin δ Ψ (a i)) →
    ∃ c ∈ H.S (both ε), 1 - ε ≤ ‖c‖ ∧ ∀ i, a i * c ∈ H.S (Ψ + both ε) := by
  obtain ⟨η, e, l, l'⟩ : ∃ η > 0, η ≤ 1 ∧ η ≤ ε := ⟨min 1 ε, by positivity, by simp⟩
  obtain ⟨κ, k, h⟩ := H.fractions n (‖Φ‖ / η) p
  filter_upwards [ge_mem_nhds (mul_pos k e)] with _ d δ d' Ψ w a t
  obtain ⟨c, m, r, s⟩ := h η e l δ (d'.trans d) Ψ (fun i => by simpa [e.ne'] using ((w i).trans (le_abs_self _)).trans (norm_le_pi_norm Φ i)) a t
  exact ⟨c, H.mono m, r, fun i => H.mono (s i)⟩

variable {H} in
theorem Good.exists_right (g : H.Good (-H.width Λ) Ψ) (l : H.IsLine Λ) (w : (-H.width Λ).Pos) :
    ∃ ι, IsUnit ι ∧ ∀ᶠ h in away R Λ, h ∈ H.Hom Λ 1 → h * ι ∈ H.S Ψ := by
  choose e _ me gen using fun k : ℕ => H.exists_finset_mem_weak_of_forall_mul_mem l w (z := (1 : R)) (δ := 1 / (k + 1)) (by apart) (by positivity)
  obtain ⟨ι, u, h⟩ := H.saturated (Ψ := Ψ) (Z := ⋃ k, e k) (Set.countable_iUnion fun k => (e k).countable_toSet) fun s sub ε p => by
    obtain ⟨δ₀, d, h, d'⟩ := ((H.exists_thin s.card (Ψ + both ε) (half_pos p)).and (ge_mem_nhds (half_pos p))).exists_gt
    obtain ⟨δ, ⟨a, b⟩, E, lE, wE, ι, m, ne⟩ := g δ₀ d
    obtain ⟨ι, m, r⟩ := H.weak_large lE m ne l (by simpa using wE) (half_pos p)
    obtain ⟨y, d, t⟩ := H.thin_of_weak a m
    obtain ⟨g, fix, ap⟩ := d.exists_copy fun h : s => h.1
    obtain ⟨c, -, r', k⟩ := h δ b (Ψ + both δ₀) (by weights) (fun i => g • (s.equivFin.symm i).1 * ι) fun i =>
      have ⟨k, i⟩ := Set.mem_iUnion.1 (sub (s.equivFin.symm i).2)
      t _ (ap.apply _) (by simpa [fix] using H.smul_hom g (me k _ i).1)
    exact ⟨g⁻¹ • (ι * c), by rw [MeanField.norm_smul]; linarith [MeanField.sylvester ι c], fun f i =>
      H.mono (Ψ := Ψ + both δ₀ + both (ε / 2)) (by simpa [mul_assoc] using H.smul_mem g⁻¹ (k (s.equivFin ⟨f, i⟩)))⟩
  choose y a t using fun k : ℕ => H.thin_of_weak (by positivity) (gen k Ψ ι fun _ b => h _ (Set.mem_iUnion.2 ⟨k, b⟩))
  refine ⟨ι, u, (away_apart (H.apart_pi a)).mono fun f d m => H.closed fun ε p => ?_⟩
  obtain ⟨k, s⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (H.exists_thin 1 Ψ p)).exists
  simpa using s _ le_rfl Ψ le_rfl (fun _ => f * ι) fun _ => t k f (d.symm.apply k).symm m

def Mult (L : H.Line) (Ψ : Width) (q : R) : Prop := ∀ t ∈ H.Hom 1 L, q * t ∈ H.S Ψ

theorem exists_generators (l : H.IsLine L) (lE : H.IsLine E) (lM : H.IsLine M) (d : L ⫫ E) (w : (H.width L).Pos) (w' : (H.width E - H.width M).Pos)
    (a : L ⫫ z) : ∃ t : Finset R, (∀ x ∈ t, x ∈ H.Hom 1 L ∧ x ⫫ z) ∧ H.Hom M (L * E) ≤ span ℤ t * H.Hom M E :=
  have ⟨y, a, b⟩ := a.symm.exists_frame
  (H.gen_right l lE lM d w w' y a.symm).imp fun _ => .imp_left fun h x m =>
    (h x m).imp_right fun k => .symm ⟨_, b, Laurent.Frame.apart_iff.1 k.symm⟩

theorem exists_sections (l : H.IsLine L) (w : (H.width L).Pos) (a : L ⫫ z) (p : 0 < ε) : ∃ t : Finset R, (∀ x ∈ t, x ∈ H.Hom 1 L ∧ x ⫫ z) ∧
    ∀ s ∈ H.Hom 1 L, ∃ e ∈ H.S (both ε), IsUnit e ∧ s * e ∈ span ℤ t * H.S (both ε) := by
  obtain ⟨C, c, g⟩ := H.exists_good
  obtain ⟨Λ, l', w'⟩ := H.exists_line' (both (-(ε / C)))
  have pos : (-H.width Λ).Pos := fun _ => by simpa [w'] using div_pos p c
  obtain ⟨ι, u, y, d, m⟩ := (g _ (div_pos p c) (-H.width Λ) fun _ => by simp [w']).exists_right l' pos
  rw [mul_div_cancel₀ _ c.ne'] at m
  obtain ⟨t, k, gen⟩ := H.exists_generators l H.isLine_one l' (by apart) w (by simpa using pos) a
  obtain ⟨h, i, v⟩ := H.exists_unit' l' H.isLine_one fun i => by simpa using (pos i).le
  rw [mul_one] at gen
  refine ⟨t, k, fun s j => ?_⟩
  obtain ⟨B, sB, mem⟩ := exists_finset_right (gen (H.comp j i))
  obtain ⟨g, fix, ap⟩ := d.exists_copy (h, fun b : B => b.1)
  have form {h} (i : h ∈ H.Hom Λ 1) (a : g • h ⫫ y) : h * g⁻¹ • ι ∈ H.S (both ε) := by
    simpa using H.smul_mem g⁻¹ (m _ a (by simpa [fix] using H.smul_hom g i))
  refine ⟨_, form i (prod_apart.1 ap).1, v.mul (u.map (MulSemiringAction.toRingHom _ _ g⁻¹)), ?_⟩
  rw [← mul_assoc, ← one_mul (s * h)]
  exact mul_span_mem_of mem 1 (g⁻¹ • ι) fun x a b m =>
    Submodule.mul_mem_mul (by rwa [one_mul]) (form (sB m) ((prod_apart.1 ap).2.apply ⟨b, m⟩))

theorem mult_of_fresh (l : H.IsLine L) (w : (H.width L).Pos) (a : L ⫫ z) (h : ∀ t ∈ H.Hom 1 L, t ⫫ z → q * t ∈ H.S Ψ) : H.Mult L Ψ q :=
  fun s m => H.closed fun ε p =>
    have ⟨_, k, g⟩ := H.exists_sections l w a p
    have ⟨e, i, u, g⟩ := g s m
    ⟨e, i, by simpa [norm_unit u] using p.le, by
      simpa [mul_assoc] using span_mul_mem_of (C := H.S (Ψ + both ε)) g q 1 fun x a y b =>
        (mul_one y).symm ▸ H.mul_mem (h x (k x a).1 (k x a).2) b⟩

variable {H}

theorem Mult.comp (h : H.Mult L Ψ q) (m : f ∈ H.Hom M L) : H.Mult M Ψ (q * f) := fun t i => (mul_assoc q f t).symm ▸ h _ (H.comp m i)

theorem Mult.move (h : H.Mult L Ψ q) (u : H.Move) : H.Mult (u.line L) Ψ (u.ring q) := fun _ i => by
  obtain ⟨t, j, rfl⟩ := u.hom_iff.1 (map_one u.line ▸ i)
  simpa using u.form (h t j)

theorem Mult.mul (h : H.Mult L Ψ q) (k : H.Mult E Φ x) (l : H.IsLine L) (l' : H.IsLine E) (w : (H.width L).Pos) (w' : (H.width E).Pos) (d : L ⫫ E)
    (a : L ⫫ x) : H.Mult (L * E) (Ψ + Φ) (q * x) := fun s m => by
  obtain ⟨t, i, gen⟩ := H.exists_generators l l' H.isLine_one d w (by simpa using w') a
  simpa using span_mul_mem_of (C := H.S (Ψ + Φ)) (gen m) (q * x) 1 fun y a c b => by
    simpa only [mul_one, mul_assoc, left_comm y x (i y a).2] using H.mul_mem (Θ := Ψ + Φ) (h y (i y a).1) (k c b)

theorem Good.exists_mult (g : H.Good (H.width L) Ψ) (l : H.IsLine L) (w : (H.width L).Pos) : ∃ q, IsUnit q ∧ H.Mult L Ψ q := by
  obtain ⟨Λ, l', e⟩ := H.exists_line' (-H.width L)
  obtain ⟨ι, u, y, _, m⟩ := Good.exists_right (Ψ := Ψ) (by simpa [e]) l' (by simpa [e])
  obtain ⟨M, lM, wM, d⟩ := H.exists_line (H.width L) (Λ, ι, y)
  split_apart
  obtain ⟨τ, t, ut, _⟩ := H.exists_unit (H.isLine_mul lM l' ‹_›) H.isLine_one (by simp [e, wM]) y
  obtain ⟨f, i, uf⟩ := H.exists_unit' l lM wM.ge
  refine ⟨τ * ι * f, (ut.mul u).mul uf, .comp (H.mult_of_fresh lM (wM ▸ w) (z := (Λ, ι, y)) (by apart) fun s j a => ?_) i⟩
  split_apart
  rw [mul_assoc, comm ι s, ← mul_assoc]
  exact m _ (by apart) (H.comp t (H.twist j l'))

end Host

end SteinbergForms.Cover
