import Gln.GaussianModel.SteinbergForms.HodgeMetric.TateLimit.ZeroOneMultipliers

noncomputable section

namespace SteinbergForms.Cover.Host

open GaussianFoundations GaussianFoundations.Laurent Filter Submodule Topology

variable {R : Type} [MeanField R] {α : Type*} [MulAction Laurent.Sym α] {z : α} (H : Host R) {L Λ : H.Line} {a h q : R} {Ψ Φ : Width} {ε : ℝ}

theorem hom_le : H.Hom 1 1 ≤ H.S 0 := fun a m => H.closed fun ε p => by
  obtain ⟨t, i, u⟩ := H.exists_unit' H.isLine_one H.isLine_one le_rfl
  simpa using (H.exists_thin 1 0 p).self_of_nhds 0 le_rfl 0 le_rfl (fun _ => a) fun _ =>
    ⟨1, H.isLine_one, H.width_one.le, t, i, u, by simpa using mul_mem_mul (H.comp i m) H.one_mem⟩

def limits : Filter H.Limit := .countableGenerate (Set.range fun a => {T | a ∈ T.fixed})

instance : CountableInterFilter H.limits := by unfold limits; infer_instance

theorem eventually_fixed (a : R) : ∀ᶠ T in H.limits, a ∈ T.fixed := CountableGenerateSets.basic ⟨a, rfl⟩

variable {H}

theorem HasLimits.neBot (h : H.HasLimits) : H.limits.NeBot := forall_mem_nonempty_iff_neBot.1 fun s m => by
  obtain ⟨Z, r, c, l⟩ := mem_countableGenerate_iff.1 m
  choose a e using fun z : Z => r z.2
  have := c.to_subtype
  obtain ⟨T, k⟩ := h _ (Set.countable_range a)
  exact ⟨T, l fun z m => (e ⟨z, m⟩).le (k ⟨_, rfl⟩)⟩

theorem Limit.smul_line (T : H.Limit) (g : Laurent.Sym) (L) : g • T.line L = T.line (g • L) := by simp [T.line_smul, T.perm_eq]

theorem Limit.apart_line (T : H.Limit) (h : L ⫫ z) : T.line L ⫫ z := h.of fun g e => by rw [T.smul_line, e]

theorem Limit.apart_ring (T : H.Limit) (h : a ⫫ z) : T.ring a ⫫ z := h.of fun g e => by simpa [T.perm_eq, e] using (T.ring_smul g a).symm

macro_rules | `(tactic| apart_step) => `(tactic| with_reducible first | apply Limit.apart_line | apply Limit.apart_ring)

theorem eventually_or (l : H.IsLine L) (l' : H.IsLine Λ) (w : H.width Λ = -H.width L) (mq : H.Mult L Ψ q) (mh : h ∈ H.Hom Λ 1)
    (d₁ : Λ ⫫ L) (d₂ : Λ ⫫ q) (d₃ : h ⫫ L) : ∀ᶠ T in H.limits, ∀ γ ∈ H.Hom 1 (T.line Λ * L), ∀ γ' ∈ H.Hom 1 (Λ * T.line L), ∀ Φ Φ',
      ∀ c ∈ H.S Φ, ∀ c' ∈ H.S Φ', γ * c ∈ T.integers → γ' * c' ∈ T.integers → ∀ i s t, s + t = -(Ψ i + Φ i + Φ' i) →
        h * (γ' * c') ∉ T.V i t → q * (γ * c) ∈ T.V i s := by
  suffices ∀ u ∈ H.shifts, ∀ᶠ T in H.limits, ∀ γ ∈ H.Hom 1 (T.line Λ * L), ∀ γ' ∈ H.Hom 1 (Λ * T.line L), ∀ Φ Φ',
      ∀ c ∈ H.S Φ, ∀ c' ∈ H.S Φ', γ * c ∈ T.integers → γ' * c' ∈ T.integers → ∀ i, ∃ g g' : Laurent.Sym,
        g • (q * (γ * c)) ⫫ g' • u.ring (h * (γ' * c')) ∧ g • (q * (γ * c)) * g' • u.ring (h * (γ' * c')) ∈ T.V i (-(Ψ i + Φ i + Φ' i)) by
    filter_upwards [(eventually_countable_ball H.countable).2 this] with T k γ m γ' m' Φ Φ' c f c' f' n n' i s t e no
    by_contra no'
    obtain ⟨u, mu, p⟩ := T.prime no' no
    obtain ⟨g, g', a, v⟩ := k u mu γ m γ' m' Φ Φ' c f c' f' n n' i
    exact p g g' a (e ▸ v)
  intro u mu
  obtain ⟨π, k⟩ := exists_apart_copy (u.line Λ, u.line L, u.ring h) (Λ, L, q)
  obtain ⟨v, hv⟩ : ∃ v, u.after π = v := ⟨_, rfl⟩
  simp only [Prod.smul_mk, ← u.after_ring, ← u.after_line, hv] at k
  have := apart_of_conj v.line_smul v.line_smul d₁
  have := apart_of_conj v.ring_smul v.line_smul d₃
  split_apart
  have l₁ := H.isLine_mul l' (v.isLine l) (by apart)
  have l₂ := H.isLine_mul (v.isLine l') l (by apart)
  obtain ⟨τ, mτ, uτ, _⟩ := H.exists_unit H.isLine_one l₁ (by simp [w]) (v.line Λ, v.ring h, L, q)
  obtain ⟨θ, mθ, uθ⟩ := H.exists_unit' H.isLine_one l₂ (by simp [w])
  have mF := mq _ (H.comp (H.twist (v.hom mh) l (by rw [map_one]; apart) rfl (by simp)) mθ)
  filter_upwards [H.eventually_fixed τ, H.eventually_fixed τ⁻¹, H.eventually_fixed θ⁻¹, H.eventually_fixed (q * (v.ring h * θ))]
    with T f₁ f₂ f₃ f₄ γ m γ' m' Φ Φ' c f c' f' n n' i
  obtain ⟨g, e, a⟩ := Apart.exists_copy (x := (Λ, L, q)) (z := (v.line Λ, v.line L, v.ring h)) (by apart) (γ, c)
  split_apart
  obtain ⟨g', e', a'⟩ := Apart.exists_copy (x := (v.line Λ, v.line L, v.ring h)) (z := (Λ, L, q, g • γ, g • c)) (by apart) (v.ring γ', v.ring c')
  simp only [Prod.smul_mk, Prod.mk.injEq] at e e'
  have vT : v.line (T.line L) = T.line (v.line L) := by simp [← hv, T.ring_comm mu, T.smul_line]
  have m₁ := H.smul_hom g m
  have m₂ := H.smul_hom g' (v.hom m')
  have n₁ := T.smul_integers g n
  have n₂ := T.smul_integers g' (T.smul_integers π (T.shift_integers mu n'))
  have s₁ := H.smul_mem g f
  have s₂ := H.smul_mem g' (v.form f')
  refine ⟨g, g' * π, ?_⟩
  rw [mul_smul]
  rw [← u.after_ring, hv] at n₂ ⊢
  simp only [map_mul, map_one, smul_one, smul_mul', vT, T.smul_line, e, e'] at m₁ m₂ n₁ n₂ ⊢
  split_apart
  generalize g • γ = x at *
  generalize g • c = y at *
  generalize g' • v.ring γ' = x' at *
  generalize g' • v.ring c' = y' at *
  refine ⟨by apart, ?_⟩
  have k₁ : x * x' ∈ H.Hom 1 (T.line (Λ * v.line L) * (v.line Λ * L)) :=
    H.comp (H.twist m₁ (H.isLine_mul (v.isLine l') (T.isLine (v.isLine l)) (by apart)) (by apart) (by simp) (by rw [map_mul]; ac_rfl)) m₂
  have k₂ := H.hom_le <| H.comp (H.inv_hom mθ uθ (by simp [w])) <|
    H.comp (H.twist (T.hom (H.inv_hom mτ uτ (by simp [w]))) l₂ (by apart) rfl (by simp)) k₁
  have k₃ := H.mul_mem (Θ := Φ + Φ') k₂ (H.mul_mem (Θ := Φ + Φ') s₁ s₂)
  have k₄ := Subring.mul_mem _ (T.fixed_mem f₃).1 (Subring.mul_mem _ (T.fixed_mem f₂).2.1 (Subring.mul_mem _ n₁ n₂))
  simp only [mul_assoc, left_comm x' y] at k₃ k₄
  have := T.mul_mem ((T.fixed_mem f₁).2.2 i) (T.mul_mem (T.form_mem mF (T.fixed_mem f₄).1 i) (T.form_mem k₃ k₄ i))
  simp only [mul_assoc, mul_inv_left uθ, left_comm (T.ring τ) q, left_comm (T.ring τ) (v.ring h), map_inv_of _ uτ, mul_inv_left (uτ.map _),
    left_comm (v.ring h) x, left_comm (v.ring h) y, Pi.add_apply] at this ⊢
  convert this using 2; ring

structure Triv (H : Host R) (L : H.Line) (Ψ : Width) (q : R) : Prop where
  unit : IsUnit q
  mult : H.Mult L Ψ q
  dvd {Θ : Width} {p : R} : H.Mult L Θ p → p * q⁻¹ ∈ H.S (Θ - Ψ)
  gen : ∀ ε > 0, ∃ s ∈ H.Hom 1 L * H.S (both ε), q * s ∈ H.S (both ε) ∧ 1 - ε ≤ ‖q * s‖

theorem exists_minimal (l : H.IsLine L) (p : (H.width L).Pos) :
    ∃ Ψ, H.Good (H.width L) Ψ ∧ ∀ i, ∀ o > 0, ¬ H.Good (H.width L) (Ψ - Pi.single i o) := by
  obtain ⟨C, -, g⟩ := H.exists_good
  have c : IsClosed {Ψ | H.Good (H.width L) Ψ} := isClosed_of_closure_subset fun Ψ m ε e => by
    obtain ⟨Φ, g, d⟩ := Metric.mem_closure_iff.1 m _ (half_pos e)
    obtain ⟨δ, ⟨a, b⟩, Λ, l, w, ι, m, ne⟩ := g _ (half_pos e)
    refine ⟨δ, ⟨a, by linarith⟩, Λ, l, w, ι, H.weak_mono m fun i => ?_, ne⟩
    have := (abs_lt.1 ((dist_le_pi_dist Ψ Φ i).trans_lt d)).1
    simp only [Pi.add_apply, both]; linarith
  obtain ⟨Ψ, g⟩ : ∃ Ψ, H.Good (H.width L) Ψ := ⟨_, g (‖H.width L‖ + 1) (by positivity) _ fun i => by
    linarith [(abs_le.1 (norm_le_pi_norm (H.width L) i)).2]⟩
  have nn {Φ} (g : H.Good (H.width L) Φ) : 0 ≤ Φ :=
    have ⟨q, u, m⟩ := g.exists_mult l p
    have ⟨t, i, v⟩ := H.exists_unit' H.isLine_one l fun i => by simpa using (p i).le
    H.nonneg (m t i) (u.mul v).ne_zero
  obtain ⟨Φ, ⟨b, g⟩, m⟩ := ((isCompact_Icc (a := 0) (b := Ψ)).inter_right c).exists_isMinOn ⟨Ψ, ⟨nn g, le_rfl⟩, g⟩ (f := fun Φ => ∑ i, Φ i)
    (by fun_prop)
  refine ⟨Φ, g, fun i o p k => p.not_ge ?_⟩
  simpa [-Fin.sum_univ_two] using m ⟨⟨nn k, (sub_le_self _ (Pi.single_nonneg.2 p.le)).trans b.2⟩, k⟩

theorem exists_poles (l : H.IsLine L) (l' : H.IsLine Λ) (w : H.width Λ = -H.width L) (uq : IsUnit q) (mq : H.Mult L Ψ q) (d : Λ ⫫ (L, q, a))
    {e' : Finset R} {p i o δ} (pos : 0 < δ) (mp : p ∈ e') (up : IsUnit p) (me' : ∀ h ∈ e', h ∈ H.Hom Λ 1 ∧ h ⫫ (L, q, a))
    (no : ∀ ι, (∀ h ∈ e', h * ι ∈ H.S (Ψ - Pi.single i o + both δ)) → ι = 0) :
    ∀ᶠ T in H.limits, ∃ h ∈ e', ∃ γ ∈ H.Hom 1 (Λ * T.line L), ∃ δ, ∃ c ∈ H.S (both δ), γ * c ∈ T.integers ∧ h * (γ * c) ∉ T.V i (-(Ψ i - o + δ)) := by
  filter_upwards [H.eventually_fixed 1, H.eventually_fixed q, H.eventually_fixed q⁻¹, H.eventually_fixed p⁻¹,
    eventually_all.2 fun h : e' => H.eventually_fixed (h * p⁻¹)] with T f₁ f₂ f₃ f₄ f₅
  simp only [apart_prod] at d me'
  obtain ⟨_, _, -⟩ := d
  obtain ⟨γ, mγ, uγ⟩ := H.exists_unit' H.isLine_one (H.isLine_mul l' (T.isLine l) (by apart)) (by simp [w])
  have form {h} (m : h ∈ e') : h * (T.ring q * γ) ∈ H.S Ψ := by
    obtain ⟨m, _, _, -⟩ := me' h m
    rw [left_comm h (T.ring q)]; exact mq.move _ _ (H.comp (H.twist m (T.isLine l) (by apart) rfl) mγ)
  by_contra! small
  obtain ⟨x, -, r, s⟩ := T.smith (⟨p, mp⟩ : e') (a := p * (T.ring q * γ)) (t := {1}) (Φ := Ψ) (δ := δ / 2) (o := fun _ => Ψ - Pi.single i o)
    (η := ‖Ψ - Pi.single i o‖ + 1) (by simpa) f₅ (mul_inv up) (up.mul ((uq.map _).mul uγ))
    (by simpa using mul_mem_mul (mem_span_singleton_self (R := ℤ) 1) (form mp))
    (fun h => ⟨Ψ, by simpa only [mul_assoc, inv_mul_left up] using form h.2⟩) (fun h c m n j => by
      obtain rfl | ne := eq_or_ne j i
      · obtain ⟨-, _, _, -⟩ := me' h h.2
        have := Subring.mul_mem _ (T.fixed_mem f₃).2.1 (Subring.mul_mem _ (T.fixed_mem f₄).1 n)
        simp only [mul_assoc, inv_mul_left up, map_inv_of _ uq, inv_mul_left (uq.map _)] at this
        simpa [mul_assoc, inv_mul_left up, left_comm h.1 (T.ring q)] using T.mul_mem ((T.fixed_mem f₂).2.2 j) (small h h.2 γ mγ _ c m this)
      · have := Subring.mul_mem _ (T.fixed_mem (f₅ h)).1 n
        have k := H.mul_mem (Θ := Ψ + both (δ / 2)) (form h.2) m
        simp only [mul_assoc, inv_mul_left up] at this k ⊢
        simpa [ne] using T.form_mem k this j) (half_pos pos) (by positivity)
    fun j => ((le_abs_self _).trans (norm_le_pi_norm (Ψ - Pi.single i o) j)).trans_lt (lt_add_one _)
  exact ne_zero_of_norm (r.trans_lt' (by positivity)) <| (isUnit_inv up).mul_right_eq_zero.1 <| no _ fun h m => by
    rw [← mul_assoc]; exact H.mono (s ⟨h, m⟩)

theorem HasLimits.exists_triv (lim : H.HasLimits) (l : H.IsLine L) (pos : (H.width L).Pos) : ∃ Ψ q, H.Triv L Ψ q := by
  classical
  have := lim.neBot
  obtain ⟨Ψ, g, min⟩ := exists_minimal l pos
  obtain ⟨q, uq, mq⟩ := g.exists_mult l pos
  suffices key : ∀ Θ q', H.Mult L Θ q' → ∀ ε > 0, ∃ s ∈ H.Hom 1 L * H.S (both ε), q * s ∈ H.S (both ε) ∧ 1 - ε ≤ ‖q * s‖ ∧
      q' * s ∈ H.S (Θ - Ψ + both ε) by
    refine ⟨Ψ, q, uq, mq, fun m => H.closed fun ε e => ?_, fun ε e => let ⟨s, a, b, c, _⟩ := key _ _ mq ε e; ⟨s, a, b, c⟩⟩
    obtain ⟨s, -, a, b, c⟩ := key _ _ m ε e
    exact ⟨_, a, b, by rwa [mul_assoc, inv_mul_left uq]⟩
  intro Θ q' mq' ε e
  obtain ⟨o, po, ro, lo⟩ := (((show ContinuousAt (fun o : ℝ => (ε / 4 / (ε / 4 + 3 * o)) ^ H.d) 0 by
    fun_prop (disch := positivity)).eventually_const_le (u := 1 - ε) (by simpa [e.ne'])).and (ge_mem_nhds (show 0 < ε / 4 by positivity))).exists_gt
  obtain ⟨Λ, l', w, d⟩ := H.exists_line (-H.width L) (L, q, q')
  replace min := (min · o po)
  simp only [Good] at min; push Not at min
  choose b pb no using min
  obtain ⟨δ, pδ, lδ⟩ := (eventually_all.2 fun i => eventually_le_nhds (pb i)).exists_gt
  obtain ⟨E, ⟨p, iE, up⟩, mE, test⟩ := H.exists_finset_mem_weak_of_forall_mul_mem l' (by simpa [w]) d pδ
  have big (i) := exists_poles l l' w uq mq d pδ iE up mE fun ι h => no i δ ⟨pδ.le, lδ i⟩ Λ l' w.le ι <|
    H.weak_mono (test (Ψ - Pi.single i o + both δ) ι h) fun _ => by simpa using lδ i
  obtain ⟨mp, dp⟩ := mE p iE
  obtain ⟨t, mt, gen⟩ := H.exists_sections l pos (z := (1 : R)) (by apart) po
  simp only [apart_prod] at d dp
  obtain ⟨d, d'⟩ := d
  obtain ⟨_, dp⟩ := dp
  have Q : ∀ k, H.Mult L (![Ψ, Θ] k) (![q, q'] k) ∧ Λ ⫫ ![q, q'] k ∧ p ⫫ ![q, q'] k := Fin.forall_fin_two.2 ⟨⟨mq, d'.1, dp.1⟩, mq', d'.2, dp.2⟩
  obtain ⟨T, big, alt, f₁, f₂, f₃, f₄, f₅⟩ := ((eventually_all.2 big).and <| (eventually_all.2 fun k =>
    E.eventually_all.2 fun h m => eventually_or l l' w (Q k).1 (mE h m).1 d (Q k).2.1 (apart_prod.1 (mE h m).2).1).and <| (H.eventually_fixed p).and <|
    (H.eventually_fixed p⁻¹).and <| (H.eventually_fixed q⁻¹).and <| ((t.image (q * ·)).eventually_all.2 fun x _ => H.eventually_fixed x).and <|
    eventually_all.2 fun k => H.eventually_fixed (![q, q'] k * q⁻¹)).exists
  obtain ⟨γ, mγ, uγ⟩ := H.exists_unit' H.isLine_one (H.isLine_mul (T.isLine l') l (by apart)) (by simp [w])
  have ms : T.ring p * γ ∈ H.Hom 1 L := H.comp (H.twist (T.hom mp) l (by apart) rfl (by simp)) mγ
  obtain ⟨y, my, uy, gen⟩ := gen _ ms
  obtain ⟨x, mx, r, s⟩ := T.smith 0 (a := q * (T.ring p * γ * y)) (Φ := both o) (o := fun k => ![Ψ, Θ] k - Ψ + both (2 * o)) (δ := ε / 4) (η := 3 * o)
    f₄ f₅ (mul_inv uq) (uq.mul (((up.map _).mul uγ).mul uy))
    (by simpa only [mul_one] using span_mul_mem_of gen q 1 fun x a _ b =>
      mul_mem_mul (subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem (q * ·) a))) (by rwa [mul_one]))
    (fun k => ⟨![Ψ, Θ] k + both o, by rw [mul_assoc, inv_mul_left uq, ← mul_assoc]; exact H.mul_mem ((Q k).1 _ ms) my⟩) (fun k c m n i => by
      obtain ⟨h, mh, γ', m', δ, c', mc, n', no⟩ := big i
      have := Subring.mul_mem _ (T.fixed_mem f₂).2.1 (Subring.mul_mem _ (T.fixed_mem f₃).1 n)
      simp only [mul_assoc, inv_mul_left uq, map_inv_of _ up, inv_mul_left (up.map _)] at this ⊢
      rw [left_comm _ _ (T.apart_ring (Q k).2.2).symm, ← zero_add (-_)]
      exact T.mul_mem ((T.fixed_mem f₁).2.2 i) (alt k h mh γ mγ γ' m' (both (o + ε / 4)) _ _ (H.mul_mem my m) c' mc this n' i _ _
        (by simp only [Pi.add_apply, Pi.sub_apply, both]; ring) no)) (by positivity) (by positivity) fun i => by simp [both]; linarith
  refine ⟨q⁻¹ * x, ?_, ?_, ?_, mul_assoc q' _ _ ▸ H.mono (Ψ := Θ - Ψ + _ + _) (s 1)⟩
  · rw [← mul_one (_ * x)]
    exact span_mul_mem_of mx _ _ (Finset.forall_mem_image.2 fun x a _ b =>
      mul_mem_mul (by rw [inv_mul_left uq]; exact (mt x a).1) (by rw [mul_one]; exact H.mono b))
  · rw [← mul_assoc]; exact H.mono (Ψ := Ψ - Ψ + _ + _) (s 0)
  · rw [mul_inv_left uq]; exact ro.trans r

end SteinbergForms.Cover.Host
