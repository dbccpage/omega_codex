import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.FiniteApproximation

noncomputable section

namespace SteinbergForms.Round
open CategoryTheory Cx Theory Filter Topology
open scoped NNReal

variable {σ : Type} {𝔅 : Bundles σ} {F G H : Cx 𝔅} {K K₁ K₂ K₃ : Theory 𝔅} {Φ : System 𝔅} {m w ε : ℝ} {n c : ℕ} {P Q R : MorphismProperty (Cx 𝔅)}

namespace Theory

theorem Mid.rank_comp (h : Mid K₁ K₂ K₃) (s : Sec 𝔅 w 1) (f : F ⟶ G) (g : G ⟶ H) :
    K₂.rank (f ≫ g) (s.mul s rfl (one_mul 1)) ≤ K₃.rank f s + (K₁.tw 0 w).rank g s := s.cancel <| s.cancel <| by
  have := h (f ⊡ s.x ⊡ 𝟙 s.A) (g ⊡ 𝟙 s.B ⊡ s.x)
  simp [ρ_source, ρ_sec, rank_tensor, tensor_target] at this
  simpa [Theory.rank_mul, mul_div_cancel₀, mul_add] using this

theorem remainder_rank (K : Theory 𝔅) {N} (s : Sec 𝔅 w N) (k : ℕ) (f : F ⟶ G) : (k + 1) * (K.cut s).rank f (s.pow k) ≤ (K.cut (s.pow (k + 1))).ρ f := by
  induction k generalizing F G with
  | zero => grw [s.pow_succ, ← remainder, ← rank_nonneg _ f s]; simp
  | succ k i =>
    grw [s.pow_succ (k + 1), ← remainder, rank.eq_1 _ f s, ← i, s.pow_succ, rank_mul_comm, Theory.rank_mul]; apply le_of_eq; push_cast; ring

def Faint (K : Theory 𝔅) (c : ℕ) (m : ℝ) : MorphismProperty (Cx 𝔅) := fun _ _ f => ∀ j : ℤ, j.natAbs ≤ c → ∀ t : ℝ, |t| ≤ c → (K.tw j t).ρ f ≤ m

end Theory

namespace System

def Has (Φ : System 𝔅) (P : MorphismProperty (Cx 𝔅)) : Prop := ∀ i, ∃ j f, Φ.Step i j f ∧ P f

theorem Has.mono (h : Φ.Has P) (l : ∀ {F G} (f : F ⟶ G), P f → Q f) : Φ.Has Q := fun i => have ⟨j, f, s, p⟩ := h i; ⟨j, f, s, l f p⟩

theorem Has.comp (h : Φ.Has P) (k : Φ.Has Q) (l : ∀ {F G H} (f : F ⟶ G) (g : G ⟶ H), P f → Q g → R (f ≫ g)) : Φ.Has R := fun i =>
  have ⟨j, f, s, p⟩ := h i; have ⟨_, g, t, q⟩ := k j; ⟨_, _, Φ.comp s t, l f g p q⟩

theorem has_all {T : Type} (S : Finset T) {K : T → Theory 𝔅} (h : ∀ t ∈ S, Φ.Bound (K t) m) (z : 0 < ε) : Φ.Has fun _ _ f => ∀ t ∈ S, (K t).ρ f ≤ m + ε := by
  induction S using Finset.cons_induction with
  | empty => exact fun i => ⟨i, _, Φ.id i, by simp⟩
  | cons t S _ i =>
    simp only [Finset.forall_mem_cons] at h ⊢
    exact (i h.2).comp (Q := fun _ _ f => (K t).ρ f ≤ m + ε) (h.1 · ε z) fun _ _ a b => ⟨(le_right ..).trans b, fun t k => (le_left ..).trans (a t k)⟩

theorem Has.ghost (h : Φ.Has P) (n : ℕ) : Φ.Has fun _ _ f => ∀ (K : Theory 𝔅) w N (s : Sec 𝔅 w N), N = 1 → Nil s n K → ∀ m ≥ 0,
    (∀ {F G} (g : F ⟶ G), P g → ∀ j : ℤ, j.natAbs ≤ n → ∀ k : ℕ, k + 2 ≤ 2 ^ n → (K.tw j (k * w)).rank g s ≤ m) → K.ρ f ≤ 3 ^ n * m := by
  induction n generalizing P with
  | zero => exact h.mono fun f _ K _ _ _ _ k m z _ => (K.le_source f).trans ((k _).trans (by simpa))
  | succ n i =>
    refine h.comp (i (h.comp h (R := fun _ _ k => ∃ (G : _) (f : _ ⟶ G) (g : _), P f ∧ P g ∧ f ≫ g = k) fun f g a b => ⟨_, f, g, a, b, rfl⟩))
      fun f g p i K w N s e o m z b => ?_
    subst e
    have a := i _ _ _ _ rfl ((Cuts.refl.mul rfl (one_mul 1)).nil ((Cuts.refl o).tw (-1) 0)) (2 * m) (by positivity) <| by
      rintro _ _ _ ⟨_, f, g, p, q, rfl⟩ j u k v
      have x := b f p j (by omega) (2 * k) (by omega)
      have y := b g q (j - 1) (by omega) (2 * k + 2) (by omega)
      grw [(((K.tri_cut s).trd.tw (-1) 0).tw j _).rank_comp, two_mul]
      refine add_le_add (le_of_eq_of_le ?_ x) (le_of_eq_of_le ?_ y) <;> simp <;> congr 2 <;> ring
    have x := b f p 0 (by simp) 0 (by grind [Nat.two_pow_pos])
    have : K.ρ (f ≫ g) ≤ K.rank f s + ((K.cut s).tw (-1) 0).ρ g := s.cancel <| by
      have := (K.tw (-1) 0).mid_of_exact f g (exact_snd s.x)
      grw [le_tensor_source _ g, ← tensor_ρ, ρ_shiftMap₂] at this
      simpa [ρ_sec, tensor_source, cut, mul_add] using this
    simp at x; rw [pow_succ]
    linarith [le_mul_of_one_le_left z (one_le_pow₀ (n := n) (a := (3 : ℝ)) (by simp))]

theorem newton {s : Sec 𝔅 1 1} (h : Nil s n K) (p : 0 ≤ m) (b : ∀ j : ℤ, j.natAbs ≤ n → ∀ k < n, Φ.Bound (K.tw j k) m) {k R : ℕ} (l : k ≤ R) :
    Φ.Bound (K.tw 0 k) ((2 * R + 1) ^ n * m) := by
  induction n generalizing K m k with
  | zero => exact .of_le fun _ => (h.tw 0 k _).trans (by simpa)
  | succ n i =>
    have a {k} := i (m := m + m) (K := K.cut s) (k := k) h (by positivity) fun j u k v => ((K.tri_cut s).trd.tw j k).bound
      (by simpa using b j (by omega) (1 + k) (by omega)) (by simpa using b (1 + j) (by omega) k (by omega))
    have : Φ.Bound (K.tw 0 k) (m + k * ((2 * R + 1) ^ n * (m + m))) := by
      induction k with
      | zero => simpa using b 0 (by simp) 0 (by simp)
      | succ k r => simpa [add_one_mul, add_assoc] using ((K.tw 0 k).tri_cut s).snd.bound ((r (by omega)).smul 1) ((K.tw_cut s 0 k).symm ▸ @a k (by omega))
    refine this.mono ?_
    grw [l, pow_succ]; linarith [le_mul_of_one_le_left p (one_le_pow₀ (n := n) (a := (2 * R + 1 : ℝ)) (by simp))]

theorem exists_faint (d : K.Passes n) (c : ℕ) (z : 0 < ε) :
    ∃ θ > 0, ∀ Φ : System 𝔅, (∀ j : ℤ, j.natAbs ≤ c + 2 * n → ∀ k < n, Φ.Bound (K.tw j (-n + k)) θ) → Φ.Has (K.Faint c ε) := by
  obtain ⟨R, e⟩ : ∃ R, R = n + c + 2 ^ n * (2 * c) := ⟨_, rfl⟩
  obtain ⟨θ, z, l⟩ := exists_pos_mul_lt z (3 ^ n * ((2 * R + 1) ^ n + 1) : ℝ)
  obtain ⟨o, one⟩ := d.dim.exists zero_le_one
  refine ⟨θ, z, fun Φ h => ((has_all (Finset.Icc (-(c + n) : ℤ) (c + n) ×ˢ .Iic R) (K := fun p => K.tw p.1 (-n + p.2)) (m := (2 * R + 1) ^ n * θ)
    (fun p m => ?_) z).ghost n).mono fun f k j u t v => ?_⟩
  · simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_Iic] at m
    simpa using Φ.newton (one.tw p.1 (-n)) z.le (fun j u k v => by simpa using h (p.1 + j) (by omega) k v) m.2
  rw [abs_le] at v
  obtain ⟨s, a, b⟩ := d (2 * c) (fun _ => c - t) fun _ => by constructor <;> linarith
  refine (k _ _ _ s rfl (a.tw j t) ((2 * R + 1) ^ n * θ + θ) (by positivity) fun g p i x k y => ?_).trans (by linarith)
  grw [b, ← p (j + i, n + c + k * (2 * c)) (by simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_Iic, e]; exact ⟨by omega, by gcongr; omega⟩), ← Theory.tw]
  apply le_of_eq; simp; congr 2; ring

variable [𝔅.Perfect]

theorem Has.D (h : Φ.Has (K.Faint (c + n + 2 ^ n + 3) m)) (d : K.Dim n) (z : 0 ≤ m) (a : ℝ≥0) : Φ.Has ((K.D a).Faint c ((a + 3 ^ n * 2) * m)) := by
  have := d.tame
  refine h.comp ((h.comp h (R := fun _ _ k => ∃ (G : _) (f : _ ⟶ G) (g : _), K.Faint (c + n + 2 ^ n + 3) m f ∧ K.Faint (c + n + 2 ^ n + 3) m g ∧ f ≫ g = k)
    fun f g a b => ⟨_, f, g, a, b, rfl⟩).ghost n) fun f g p q j u t v => ?_
  have pos := n.two_pow_pos
  suffices ((K.D 0).tw j t).ρ g ≤ 3 ^ n * 2 * m by
    grw [(K.tri_D (zero_le (a := a))).snd.tw j t f g, this, smul_tw, smul_ρ, p j (by omega) t (v.trans (by gcongr; omega))]; simp [add_mul]
  obtain ⟨s, beats, conv⟩ := conv_zero (𝔅 := 𝔅)
  rw [← tw_D]
  refine le_of_tendsto (conv _ g) ((eventually_stages (p := fun v => Nil (s v) n K) (.of_forall fun i =>
    have ⟨s, k⟩ := d.exists (η_pos i).le; s.eventually_generic_beats.mono fun x g => k.beats (beats ⟨i, x⟩ s g))).mono fun i o => ?_)
  have y := η_pos i.1; have one := mul_η i.1; have := η_le i.1
  rw [wide_ρ _ _ y, div_le_iff₀ y]
  refine (q _ _ _ _ (one_pow _) ((Cuts.pow (2 ^ i.1)).nil (((o.tw j t).cut _).tw _ _)) (2 * m * η i.1) (by positivity) ?_).trans_eq (by ring)
  rintro _ _ _ ⟨_, f, g, p, q, rfl⟩ r x k l
  have b (e : ℝ) (b : |e| ≤ 2) : |t + -η i.1 + k * ((2 ^ i.1 : ℕ) * η i.1) + e| ≤ (c + n + 2 ^ n + 3 : ℕ) := by
    grw [one, abs_add_le, abs_add_le, abs_add_le, v, abs_η, b, mul_one, Nat.abs_cast]; norm_cast; omega
  have := (K.tw (j + -1 + r) (t + -η i.1 + k * ((2 ^ i.1 : ℕ) * η i.1))).remainder_rank (s i) (2 ^ i.1) (f ≫ g)
  grw [(tri_cut _ ((s i).pow _)).trd f g, smul_tw, smul_ρ, tw_tw, tw_tw, p _ (by omega) _ (b 0 (by simp)),
    q _ (by omega) _ (b _ (by rw [Nat.cast_succ, add_one_mul, one, abs_le]; constructor <;> linarith))] at this
  simp only [tw_cut, tw_tw, one_pow, NNReal.coe_one] at this ⊢
  nlinarith [((K.cut (s i)).tw (j + -1 + r) (t + -η i.1 + k * ((2 ^ i.1 : ℕ) * η i.1))).rank_nonneg (f ≫ g) ((s i).pow (2 ^ i.1))]

theorem eventually_faint (d : K.Passes n) (γ : List ℝ≥0) (c : ℕ) (z : 0 < ε) : ∀ᶠ p : ℕ × ℝ in atTop ×ˢ 𝓝[>] 0,
    ∀ Φ : System 𝔅, (∀ j : ℤ, j.natAbs ≤ p.1 → ∀ k < n, Φ.Bound (K.tw j (-n + k)) p.2) → Φ.Has ((K.IteratedDerivative γ).Faint c ε) := by
  induction γ generalizing c ε with
  | nil =>
    obtain ⟨θ, z, h⟩ := exists_faint d c z
    exact ((eventually_ge_atTop (c + 2 * n)).prod_mk (Ioc_mem_nhdsGT z)).mono fun p l Φ b => h Φ fun j u k v => (b j (u.trans l.1) k v).mono l.2.2
  | cons a γ i =>
    obtain ⟨θ, z, l⟩ := exists_pos_mul_lt z (a + 3 ^ n * 2 : ℝ)
    exact (i (c + n + 2 ^ n + 3) z).mono fun p h Φ b => ((h Φ b).D (d.dim.dim_iteratedDerivative γ) z.le a).mono fun f k j u t v => (k j u t v).trans l.le

end System

theorem Theory.Cells.sharp [𝔅.Perfect] {L : Theory 𝔅} (h : L.Cells) (pass : L.Passes n) {j₀ t₀} (eq : L.tw j₀ t₀ = K) (E : Cx 𝔅) (W : Finset (List ℝ≥0)) (c : ℕ)
    (z : 0 < ε) : ∃ p : Part E, ∀ γ ∈ W, ∀ j : ℤ, j.natAbs ≤ c → ∀ t : ℝ, |t| ≤ c → ∀ m,
      ((system (K.lower n E)).Bound ((K.IteratedDerivative γ).tw j t) m → ((K.IteratedDerivative γ).tw j t).h p.X ≤ m + ε) ∧
        ((cones (K.lower n E)).Bound ((K.IteratedDerivative γ).tw j t) m → ((K.IteratedDerivative γ).tw j t).h (cone p.b) ≤ 2 * (m + ε)) := by
  have d : K.Passes n := eq ▸ pass.tensor _
  have := pass.dim.tame; have := d.dim.tame
  have move j (k : ℕ) : L.tw j (t₀ - k) = K.tw (j - j₀) (-k) := by rw [← eq, tw_tw, add_sub_cancel, sub_eq_add_neg]
  obtain ⟨⟨e, θ⟩, y, faint⟩ := ((eventually_mem_nhdsWithin.prod_inr _).and (W.eventually_all.2 fun γ _ => System.eventually_faint d γ (c + 1) z)).exists
  obtain ⟨κ, o, near⟩ := h.approximate pass.dim (j₀ + 2 * n) t₀ (2 * n + e + 1) n y
  have : Nonempty (K.lower n E) := ⟨_, (Closed.core (T := .univ) ⟨trivial, fun _ _ => trivial⟩).zero⟩
  simp only [move] at near
  obtain ⟨i, p, b, -⟩ := near (system (K.lower n E)) (fun j k => ⟨_, lower_le d.dim (eq ▸ h.spanned.tw j₀ t₀) k ((d.dim.tw _ 0).exists_small E _).choose_spec⟩)
    fun j l k _ => (lower_vanishes d.dim k (by omega)).mono o.le
  refine ⟨p.map i.1.b, fun γ w j u t v m => ?_⟩
  have k (j : ℤ) (u : j.natAbs ≤ c + 1) : ((system _).quot p).Bound ((K.IteratedDerivative γ).tw j t) ε := fun a δ z => by
    obtain ⟨_, f, s, l⟩ := faint γ w ((system _).quot p) (fun j u k v => by simpa [v.le, neg_add_eq_sub] using b (j + j₀) (by omega) (n - k) (by omega)) a
    exact ⟨_, f, s, by linarith [l j u t (v.trans (by simp))]⟩
  exact ⟨(System.Bound.finite (by simpa using k (j + -1) (by omega))).1,
    by simpa using (System.Bound.finite (K := (K.IteratedDerivative γ).tw (j + 1) t) (m := m) (by simpa using k j (by omega))).2⟩

end SteinbergForms.Round
