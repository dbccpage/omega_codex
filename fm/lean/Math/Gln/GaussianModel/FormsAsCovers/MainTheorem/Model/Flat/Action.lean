import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Flat.LimitRing
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Matrices

noncomputable section
namespace FormsAsCovers.Summit.Model
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology

local notation "I" => ℕ × ℕ × ℕ

section
variable {K α β γ : Type} [OpField K] [Fintype α] [Fintype β]

def limitMatrix (T : I → Matrix α β K) : Matrix α β (UltraPower (UltraPower (UltraPower K late) late) late) := .of fun i j => mk₃ (T · i j)

theorem tendsto_limitMatrix (T : I → Matrix α β K) : Tendsto (Mx.rk <| T ·) tripleUltrafilter (𝓝 (Mx.rk (limitMatrix T))) := tendsto_nhds.2 fun _ o m => eventually_threefoldUltrafilter.2 <|
  ((tendsto_rk_mk late fun i j n => mk₂ fun q => T (n, q) i j).eventually (o.mem_nhds m)).mono fun n m => eventually_pair_iff_eventually_eventually.2 <|
    ((tendsto_rk_mk late fun i j k => UltraPower.mk late fun l => T (n, k, l) i j).eventually (o.mem_nhds m)).mono fun k m =>
      (tendsto_rk_mk late fun i j l => T (n, k, l) i j).eventually (o.mem_nhds m)

omit [Fintype α] [Fintype β] in
theorem limitMatrix_add (T T' : I → Matrix α β K) : limitMatrix (T + T') = limitMatrix T + limitMatrix T' := Matrix.ext fun _ _ => map_add mk₃ ..

omit [Fintype α] in
theorem limitMatrix_mul₂ (T : I → Matrix α β K) (T' : I → Matrix β γ K) : limitMatrix (fun q => T q * T' q) = limitMatrix T * limitMatrix T' := Matrix.ext fun i j => by
  simp only [limitMatrix, Matrix.of_apply, Matrix.mul_apply, ← map_mul, ← map_sum, Finset.sum_fn, Pi.mul_apply]

theorem limitMatrix_eq {T T' : I → Matrix α β K} (h : Tendsto (fun q => Mx.rk (T q - T' q)) tripleUltrafilter (𝓝 0)) : limitMatrix T = limitMatrix T' := Matrix.ext fun i j =>
  mk₃_eq_iff.2 <| squeeze_zero (fun _ => norm_nonneg _) (fun q => by
    simpa [Mx.rk_unit] using Mx.rk_submatrix_le (T q - T' q) (fun _ : Unit => i) fun _ : Unit => j) h

end

namespace Over
variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {n : Deg H → ℕ} (R : I → Matrices Y.all Y.C n) {a b c c' e : Deg H}
  {τ β β' γ ρ : I → Y.Ring} {s t : Y.flat.Fn}

abbrev lower (c : Deg H) (θ : ℝ) : Deg H := c - θ • (convex P).polar H

theorem sub_lower (a c : Deg H) (θ : ℝ) : (a - lower c θ).1 = (a - c).1 + θ • H.1 := (sub_add ..).symm

def Inverts : Prop := ∀ a (δ : Tiny) (τ : I → Y.Ring), (∀ q, τ q ∈ Y.all.sec ↑(a - lower a (δ.1 q))) → IsUnit (Y.seq τ) → Tendsto (fun q =>
  letI c := lower a (δ.1 q); Mx.rk ((R q).act c c 1) + Mx.rk ((R q).act a a 1) - 2 * Mx.rk ((R q).act c a (τ q))) tripleUltrafilter (𝓝 0)

def Solves (T : I → Matrix (Fin (n b)) (Fin (n a)) Y.C) (c : Deg H) (τ β : I → Y.Ring) (δ : Tiny) : Prop :=
  (∀ q, τ q ∈ Y.all.sec ↑(a - lower c (δ.1 q))) ∧ (∀ q, β q ∈ Y.all.sec ↑(b - lower c (δ.1 q))) ∧
    Tendsto (fun q => Mx.rk (T q * (R q).act (lower c (δ.1 q)) a (τ q) - (R q).act (lower c (δ.1 q)) b (β q))) tripleUltrafilter (𝓝 0)

structure IsAction (s : Y.flat.Fn) (T : I → Matrix (Fin (n b)) (Fin (n a)) Y.C) : Prop where
  one (q) : T q * (R q).act a a 1 = T q
  fraction : ∃ τ β δ, Y.IsDen H τ ∧ s * Y.seq τ = Y.seq β ∧ Solves R T a τ β δ

variable {R} {T T' : I → Matrix (Fin (n b)) (Fin (n a)) Y.C} {U : I → Matrix (Fin (n e)) (Fin (n b)) Y.C} {δ : Tiny}

theorem Solves.add (h : Solves R T c τ β δ) (k : Solves R T' c τ β' δ) : Solves R (T + T') c τ (β + β') δ :=
  ⟨h.1, fun q => add_mem (h.2.1 q) (k.2.1 q), squeeze_zero (fun _ => Mx.rk_nonneg _) (fun q => by
    rw [Pi.add_apply, Pi.add_apply, (R q).add (h.2.1 q) (k.2.1 q), Matrix.add_mul, add_sub_add_comm]; exact Mx.rk_add_le ..) (add_zero (0 : ℝ) ▸ h.2.2.add k.2.2)⟩

theorem Solves.comp (h : Solves R T c τ β δ) (k : Solves R U c β γ δ) : Solves R (fun q => U q * T q) c τ γ δ :=
  ⟨h.1, k.2.1, squeeze_zero (fun _ => Mx.rk_nonneg _) (fun q => by
    grw [← Mx.rk_mul_le_right (U q) (T q * _ - _), ← Mx.rk_add_le, Matrix.mul_sub, sub_add_sub_cancel, Matrix.mul_assoc]) (add_zero (0 : ℝ) ▸ h.2.2.add k.2.2)⟩

variable (big : X.IsBig H)
include big

theorem fat_of_mem_sec_lower (h : ∀ q, τ q ∈ Y.all.sec ↑(a - lower c (δ.1 q))) : Y.NearSection₂ H ↑(a - c) τ := .of big δ fun q => sub_lower a c _ ▸ h q

theorem Solves.mul (h : Solves R T c τ β δ) (k : Y.NearSection₂ H ↑(c - c') ρ) : ∀ᶠ δ in atTop, Solves R T c' (τ * ρ) (β * ρ) δ := by
  obtain ⟨ε, k⟩ := Eventually.exists k
  filter_upwards [eventually_ge_atTop (δ.add ε)] with η l
  have m q : ρ q ∈ Y.all.sec ↑(lower c (δ.1 q) - lower c' (η.1 q)) := Y.sec_le (fun p => by
    change c.1 p - c'.1 p + ε.1 q * H.1 p ≤ c.1 p - δ.1 q * H.1 p - (c'.1 p - η.1 q * H.1 p)
    linarith [mul_le_mul_of_nonneg_right (show δ.1 q + ε.1 q ≤ η.1 q from l q) (show 0 ≤ H.1 p from big.nonneg p)]) (k q)
  refine ⟨fun q => Y.all.mul_mem_sub (m q) (h.1 q), fun q => Y.all.mul_mem_sub (m q) (h.2.1 q), squeeze_zero (fun _ => Mx.rk_nonneg _) (fun q => ?_) h.2.2⟩
  rw [Pi.mul_apply, Pi.mul_apply, ← (R q).mul (m q) (h.1 q), ← (R q).mul (m q) (h.2.1 q), ← Matrix.mul_assoc, ← Matrix.sub_mul]
  exact Mx.rk_mul_le_left ..

theorem Solves.den (h : Solves R T c τ β δ) (k : Y.IsDen H ρ) : ∀ᶠ δ in atTop, Solves R T c (τ * ρ) (β * ρ) δ := h.mul big (k.1.le (by simp))

theorem IsAction.solves (h : IsAction R s T) (m : Y.seq τ ∈ Y.wideSec ↑(a - c)) (f : Y.NearSection₂ H ↑(a - c) τ) (g : Y.NearSection₂ H ↑(b - c) β) (e : s * Y.seq τ = Y.seq β) :
    ∃ ρ, Y.IsDen H ρ ∧ ∀ᶠ δ in atTop, Solves R T c (τ * ρ) (β * ρ) δ := by
  obtain ⟨τ₀, β₀, δ, den, e₀, k⟩ := h.fraction
  obtain ⟨u, w, inv⟩ := den.exists_inv big
  obtain ⟨ρ, r, σ, fat, q⟩ := exists_den big (zero_add (a - c).1 ▸ mul_mem_wideSec w m)
  replace q : Y.seq τ₀ * Y.seq σ = Y.seq τ * Y.seq ρ := by simp only [← q, ← mul_assoc, inv, one_mul]
  obtain ⟨⟨V, v, l⟩, W, w, o⟩ := And.intro (exists_convex_ge (a - c)) (exists_convex_ge (b - c))
  obtain ⟨ρ₁, r₁, e₁⟩ := ((den.1.mul big fat).le ((zero_add _).trans_le l)).exists_eq big ((f.den big r).le l) v (by rwa [map_mul, map_mul])
  obtain ⟨ρ₂, r₂, e₂⟩ := ((((fat_of_mem_sec_lower big k.2.1).mul big fat).den big r₁).le (le_trans (by simp) o)).exists_eq big (((g.den big r).den big r₁).le o) w
    (by simp only [map_mul, ← e, ← e₀, mul_assoc s, q])
  refine ⟨_, (r.mul big r₁).mul big r₂, ?_⟩
  simpa only [← mul_assoc, e₁, e₂] using k.mul big ((fat.den big r₁).den big r₂)

theorem IsAction.common (h : IsAction R s T) (k : IsAction R t T') (m : t ∈ Y.wideSec ↑(b - a)) : ∃ τ β β' δ, Y.IsDen H τ ∧ s * Y.seq τ = Y.seq β ∧
    t * Y.seq τ = Y.seq β' ∧ Solves R T a τ β δ ∧ Solves R T' a τ β' δ := by
  obtain ⟨τ, β, δ, den, e, h⟩ := h.fraction
  obtain ⟨ρ, r, β', f, q⟩ := exists_den big (den.mul_mem big m)
  have x := den.mul big r
  obtain ⟨σ, y, k⟩ := k.solves big (c := a) (τ := τ * ρ) (by simpa using x.1.mem big (zero_mem (convex P).Convex)) (x.1.le (by simp)) f (by rw [map_mul, ← mul_assoc, q])
  obtain ⟨η, h, k⟩ := ((h.den big (r.mul big y)).and k).exists
  exact ⟨_, _, _, η, x.mul big y, by simp only [map_mul, ← mul_assoc, e], by simp only [map_mul, ← mul_assoc, q], mul_assoc τ ρ σ ▸ h, k⟩

theorem IsAction.add (h : IsAction R s T) (k : IsAction R t T') (m : t ∈ Y.wideSec ↑(b - a)) : IsAction R (s + t) (T + T') :=
  ⟨fun q => by simp [Matrix.add_mul, h.one, k.one], let ⟨_, _, _, _, den, e, f, h, k⟩ := h.common big k m; ⟨_, _, _, den, by rw [add_mul, e, f, map_add], h.add k⟩⟩

theorem IsAction.mul (h : IsAction R s T) (k : IsAction R t U) (m : s ∈ Y.wideSec ↑(b - a)) (o : t ∈ Y.wideSec ↑(e - b)) : IsAction R (t * s) fun q => U q * T q := by
  refine ⟨fun q => by rw [Matrix.mul_assoc, h.one], ?_⟩
  obtain ⟨τ, β, δ, den, x, h⟩ := h.fraction
  replace m := x ▸ den.mul_mem big m
  obtain ⟨ρ, r, γ, f, q⟩ := exists_den big (mul_mem_wideSec o m)
  obtain ⟨σ, y, k⟩ := k.solves big (τ := β * ρ) (map_mul Y.seq β ρ ▸ r.mul_mem big m) ((fat_of_mem_sec_lower big h.2.1).den big r) (f.le (by simp)) (by rw [map_mul, ← mul_assoc, q])
  obtain ⟨η, h, k⟩ := ((h.den big (r.mul big y)).and k).exists
  exact ⟨_, _, η, den.mul big (r.mul big y), by simp only [map_mul, ← q, ← x, mul_assoc], h.comp (mul_assoc β ρ σ ▸ k)⟩

theorem isAction_seq (m : ∀ q, β q ∈ Y.all.sec ↑(b - a)) : IsAction R (Y.seq β) fun q => (R q).act a b (β q) := by
  obtain ⟨δ⟩ : Nonempty Tiny := inferInstance
  have o q : 1 ∈ Y.all.sec ↑(a - lower a (δ.1 q)) := Y.all.one (by rw [sub_sub_cancel]; exact (big.smul (δ.2.1 q)).nonneg)
  exact ⟨fun q => (R q).mul_one (m q), 1, β * 1, δ, .one big, (map_mul ..).symm, o, fun q => Y.all.mul_mem_sub (o q) (m q),
    by simp [fun q => (R q).mul (o q) (m q)]⟩

variable (thick : Inverts R)
include thick

theorem IsAction.unique (h : IsAction R s T) (k : IsAction R s T') : limitMatrix T = limitMatrix T' := by
  obtain ⟨τ, β, δ, den, e, x⟩ := h.fraction
  obtain ⟨ρ, r, y⟩ := k.solves big (c := a) (by simpa using den.1.mem big (zero_mem (convex P).Convex)) (fat_of_mem_sec_lower big x.1) (fat_of_mem_sec_lower big x.2.1) e
  obtain ⟨η, x, y⟩ := ((x.den big r).and y).exists
  refine limitMatrix_eq (squeeze_zero (fun _ => Mx.rk_nonneg _) (fun q => ?_) (by simpa only [add_zero] using (x.2.2.add y.2.2).add (thick a η _ x.1 (den.mul big r).2)))
  have o := (R q).one_mul (x.1 q)
  have l := (R q).mul_one (x.1 q) ▸ Mx.rk_mul_le_right ((R q).act (lower a (η.1 q)) a ((τ * ρ) q)) ((R q).act (lower a (η.1 q)) _ 1)
  generalize (R q).act (lower a (η.1 q)) a ((τ * ρ) q) = A at o l ⊢
  generalize (R q).act (lower a (η.1 q)) b ((β * ρ) q) = B
  have f := rk_frobenius (T q - T' q) ((R q).act a a 1) A
  have g := Mx.rk_add_le (T q * A - B) (-(T' q * A - B))
  rw [Matrix.sub_mul, h.one, k.one, o, Matrix.sub_mul] at f
  rw [Mx.rk_neg, ← sub_eq_add_neg, sub_sub_sub_cancel_right] at g
  linarith

theorem exists_isAction (m : s ∈ Y.wideSec ↑(b - a)) : ∃ T : I → Matrix (Fin (n b)) (Fin (n a)) Y.C, IsAction R s T := by
  obtain ⟨τ, den, β, f, e⟩ := exists_den big m
  obtain ⟨δ, x, y⟩ := (Eventually.and (den.1.le (D' := ↑(a - a)) (by simp)) f).exists
  simp only [← sub_lower] at x y
  choose G inv _ using fun q => Mx.regular ((R q).act (lower a (δ.1 q)) a (τ q))
  refine ⟨fun q => (R q).act (lower a (δ.1 q)) b (β q) * G q * (R q).act a a 1, fun q => by rw [Matrix.mul_assoc, (R q).mul_one (Y.all.one_mem_sub a)], τ, β, δ, den, e, x, y,
    squeeze_zero (fun _ => Mx.rk_nonneg _) (fun q => ?_) (thick a δ τ x den.2)⟩
  have o := (R q).one_mul (x q); have p := (R q).mul_one (x q); have r := (R q).mul_one (y q); specialize inv q
  beta_reduce
  generalize (R q).act (lower a (δ.1 q)) a (τ q) = A at o p inv ⊢
  generalize (R q).act (lower a (δ.1 q)) b (β q) = B at r ⊢
  generalize (R q).act (lower a (δ.1 q)) (lower a (δ.1 q)) 1 = E at p r ⊢
  have f := rk_frobenius A E (G q * A - E)
  have g := Mx.rk_mul_le_right B (E * (G q * A - E))
  rw [p, Matrix.mul_sub A, ← Matrix.mul_assoc A, inv, p, sub_self, Mx.rk_zero] at f
  rw [← Matrix.mul_assoc, r, Matrix.mul_sub B, r, ← Matrix.mul_assoc] at g
  rw [Matrix.mul_assoc _ _ A, o]
  linarith [o ▸ Mx.rk_mul_le_left ((R q).act a a 1) A]

theorem exists_wide : ∃ L : Matrices Y.wide Y.flat.C n,
    ∀ {a b : Deg H} {β : I → Y.Ring}, (∀ q, β q ∈ Y.all.sec ↑(b - a)) → L.act a b (Y.seq β) = limitMatrix fun q => (R q).act a b (β q) := by
  have this (a b s) : ∃ L, ∀ T : I → Matrix (Fin (n b)) (Fin (n a)) Y.C, IsAction R s T → L = limitMatrix T :=
    ⟨limitMatrix (Classical.epsilon (IsAction R (a := a) (b := b) s)), fun T h => (Classical.epsilon_spec ⟨T, h⟩).unique big thick h⟩
  choose L e using this
  refine ⟨⟨L, fun m o => ?_, fun m o => ?_⟩, fun m => e _ _ _ _ (isAction_seq big m)⟩ <;>
    obtain ⟨⟨T, h⟩, U, k⟩ := And.intro (exists_isAction big thick m) (exists_isAction big thick o)
  · rw [e _ _ _ _ h, e _ _ _ _ k, e _ _ _ _ (h.add big k o), limitMatrix_add]
  · rw [e _ _ _ _ h, e _ _ _ _ k, e _ _ _ _ (h.mul big k m o), limitMatrix_mul₂]

end Over
end FormsAsCovers.Summit.Model
