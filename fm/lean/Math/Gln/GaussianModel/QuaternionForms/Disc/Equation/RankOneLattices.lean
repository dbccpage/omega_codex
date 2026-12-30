import Gln.GaussianModel.QuaternionForms.Disc.Equation.Defs

noncomputable section
namespace QuaternionForms.Equations
open GaussianFoundations.Laurent Set Function Filter Topology
open scoped ENNReal Pointwise

section
variable {A B Z κ : Type} [Ring A] [Ring B] [Ring Z] [Fintype κ] {C : B →+* Z} {I J : RIdeal Z} {q r : B} {a b : Z}

abbrev IsBlock (C : B →+* Z) (I : RIdeal Z) (q : B) (b : Z) : Prop := IsBasisMod C I (fun _ : Unit => q) fun _ => b

theorem block_span (h : IsBlock C I q b) (z : Z) : ∃ r, z - b * C r ∈ I := ⟨h.rem z (), by simpa using h.sub_rem z⟩
theorem block_free (h : IsBlock C I q b) (m : b * C r ∈ I) : q * r = 0 := h.free (fun _ => r) (by simpa using m) ()

def back (C : B →+* Z) (b : Z) (J : RIdeal Z) : RIdeal B := RIdeal.pull C (RIdeal.colon J b)

@[simp] theorem mem_back : r ∈ back C b J ↔ b * C r ∈ J := .rfl

theorem along_back (h : IsBlock C I q b) (l : I ≤ J) (G : Gauge Bᵐᵒᵖ) : G.along C ⊤ J = G ⊤ (back C b J) :=
  let f : B →ₛₗ[C.op] Z := ⟨⟨(b * C ·), by simp [mul_add]⟩, by simp [mul_assoc]⟩
  G.comap_apply f (by simp) fun z _ => (block_span h z).imp fun _ m => ⟨trivial, l m⟩

theorem along_along (G : Gauge Aᵐᵒᵖ) (φ : A →+* B) : (G.along φ).along C I J = G.along (C.comp φ) I J := rfl

theorem back_self (h : IsBlock C I q b) : back C b I = img (1 - q) :=
  le_antisymm (fun r m => mem_img.2 ⟨r, by simp [sub_mul, block_free h m]⟩) (by simp [mul_sub, h.mul ()])

theorem back_sup (h : IsBlock C I q b) (l : I ≤ J) (s : a ∈ RIdeal.stab I) (m : a * b - b * C r ∈ I) :
    back C b (J ⊔ img a) = back C b J ⊔ img r := by
  ext t
  simp only [sup_comm _ (img _), mem_back, mem_img_sup]
  refine ⟨fun ⟨z, k⟩ => (block_span h z).imp fun w n => ?_, fun ⟨w, k⟩ => ⟨b * C w, ?_⟩⟩
  · convert add_mem k (l (add_mem (s _ n) (RIdeal.mul_mem m (C w)))) using 1; simp [mul_sub, sub_mul, mul_assoc]
  · convert sub_mem k (l (RIdeal.mul_mem m (C w))) using 1; simp [mul_sub, sub_mul, mul_assoc]

theorem exists_basis_back (h : IsBlock C I q b) (l : I ≤ J) {φ : A →+* B} {e : κ → A} {ι : κ → Z} (k : IsBasisMod (C.comp φ) J e ι) :
    ∃ ι', IsBasisMod φ (back C b J) e ι' := by
  have m (r : κ → A) : ∑ i, ι i * C (φ (r i)) - b * C (∑ i, h.rem (ι i) () * φ (r i)) ∈ J := by
    rw [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact sum_mem fun i _ => l (by simpa [sub_mul, mul_assoc] using RIdeal.mul_mem (h.sub_rem (ι i)) (C (φ (r i))))
  refine ⟨fun i => h.rem (ι i) (), k.idem, fun i => ?_, fun t => (k.span (b * C t)).imp fun r n => ?_, fun r n => k.free r ?_⟩
  · rw [← h.rem_mul]; exact congrArg (h.rem · ()) (k.mul i)
  · simpa [mul_sub] using add_mem n (m r)
  · simpa using add_mem (m r) (mem_back.1 n)

theorem closed_of_basis {B : Type} [NRing B] [HasRank B] [Bezout B] {C : B →+* Z} {e : κ → B} {ι : κ → Z} (h : IsBasisMod C I e ι) :
    (Rk.along C).Closed I := fun J z => by
  let f : Gauge.Build.Down C.op Z →ₗ[Bᵐᵒᵖ] κ → B := ⟨h.rem.toAddHom, fun c x => funext (h.rem_mul x c.unop)⟩
  have e : I.comap (Gauge.Build.up C.op) = Submodule.comap f ⊥ := Submodule.ext fun _ => h.rem_eq_zero.symm
  have s : Saturated (I.comap (Gauge.Build.up C.op)) := e ▸ Gauge.Closed.comap saturated_bot_pi f
  exact fun x m => s z (x := x) m

theorem span_of_powers (h : IsBlock C I q b) {x f φ : Z} {n : ℕ} (e : ∀ z, ∃ r w, z = C r + x * w) (c : Commute f x)
    (k : ∀ m < n, ∃ r, f * x ^ m - φ * C r ∈ I) (s : x ∈ RIdeal.stab I) (l : ∃ r, x ^ n * b - φ * C r ∈ I) (z) : ∃ r, f * z - φ * C r ∈ I := by
  have key (m) (o : m ≤ n) : ∃ r w, f * z - f * x ^ m * w - φ * C r ∈ I := by
    induction m with
    | zero => exact ⟨0, z, by simp⟩
    | succ n i =>
      obtain ⟨r, w, m⟩ := i (by omega)
      obtain ⟨t, w, rfl⟩ := e w
      obtain ⟨u, k⟩ := k n o
      exact ⟨r + u * t, w, by convert add_mem m (RIdeal.mul_mem k (C t)) using 1; simp only [map_add, map_mul, pow_succ]; noncomm_ring⟩
  obtain ⟨r, w, m⟩ := key n le_rfl
  obtain ⟨t, d⟩ := block_span h (f * w)
  obtain ⟨u, l⟩ := l
  refine ⟨r + u * t, ?_⟩
  convert add_mem (add_mem m (pow_mem s n _ d)) (RIdeal.mul_mem l (C t)) using 1
  simp only [map_add, map_mul, (c.pow_right n).eq]; noncomm_ring

end

variable {k R : Type} [OpField k] [NRing R] (c : k →ᵣ R) {γ : Type*} [MulAction 𝔖 γ] [Nominal γ] {z : γ} {e q : k} {a b : R} {J : RIdeal R}

theorem gauge_copy [HasConst R] (G : Gauge Rᵐᵒᵖ) (g : 𝔖) (a b : R) : G ⊤ (img (g • a) ⊔ img (g • b)) = G ⊤ (img a ⊔ img b) := by
  have h (g : 𝔖) (a b : R) : G ⊤ (img (g • a) ⊔ img (g • b)) ≤ G ⊤ (img a ⊔ img b) := by
    obtain ⟨θ, u, -, e⟩ := HasConst.serves R g ∅ (fun n => if n = 0 then a else b) countable_empty (by simp)
    have := G.smul_le θ (img 1) (img a ⊔ img b)
    rwa [Submodule.smul_sup', smul_img, smul_img, smul_img, show θ * a = g • a * θ from e 0, show θ * b = g • b * θ from e 1, img_mul_unit u,
      img_mul_unit u, mul_one, img_unit u, img_one] at this
  exact (h g a b).antisymm (by simpa using h g⁻¹ (g • a) (g • b))

omit [Nominal γ] in
theorem exists_compression_apart (n : q ≠ 0) (h : q ⫫ z) : ∃ (N : ℕ) (p : (Fin N → k) × (Fin N → k)), ∑ i, p.1 i * q * p.2 i = 1 ∧ p ⫫ z := by
  obtain ⟨N, big⟩ := exists_nat_ge (1 / ‖q‖)
  obtain ⟨x, y, e⟩ := exists_compression ((div_le_iff₀ (norm_pos_iff.2 n)).1 big)
  exact ⟨N, h.exists_fresh ⟨(x, y), e⟩ fun g f p e => by simpa [Finset.smul_sum, f] using congrArg (g • ·) e⟩

theorem mem_of_const_mul (n : q ≠ 0) (h : q ⫫ a) (l : q ⫫ b) (m : c q * b ∈ img a) : b ∈ img a := by
  obtain ⟨N, ⟨x, y⟩, e, p⟩ := exists_compression_apart n (apart_prod.2 ⟨h, l⟩)
  rw [← one_mul b, ← map_one c, ← e, map_sum, Finset.sum_mul]
  refine sum_mem fun i _ => ?_
  have := (c.apart ((show x ⫫ a by apart!).apply i)).comm.mem_stab _ (RIdeal.mul_mem m (c (y i)))
  simpa [mul_assoc, (c.apart ((show y ⫫ b by apart!).apply i)).comm.eq] using this

theorem gauge_idem (G : Gauge Rᵐᵒᵖ) (s : ∀ x : k, x ⫫ z → c x ∈ RIdeal.stab J) (i : q * q = q) (n : q ≠ 0) (h : q ⫫ z) :
    G ⊤ (img (1 - c q) ⊔ J) = .ofReal ‖q‖ * G ⊤ J := by
  set φ := fun x : k => G (img (c x)) J with hφ
  have mono {x y : k} (p : x ⫫ z) (q : y ⫫ z) (l : ‖x‖ ≤ ‖y‖) : φ x ≤ φ y := by
    obtain ⟨a, ⟨b, rfl⟩, f⟩ := (p.prod q).exists_fresh (exists_factor l) fun g f a ⟨b, e⟩ => ⟨g • b, by
      simp only [Prod.smul_mk, Prod.mk.injEq] at f; simpa [f] using congrArg (g • ·) e⟩
    exact (G.mono (by simp) (RIdeal.smul_le.2 (s a f))).trans (G.smul_le (c a) _ J)
  have quot {e f : k} (i : f * f = f) (p : f ⫫ z) (o : f * e = 0) : G (img (c f)) (img (c e) ⊔ J) = φ f := by
    simp only [hφ, G.img_left]
    refine congrArg _ (le_antisymm (fun x m => ?_) fun x m => Submodule.mem_sup_right (T := J) m)
    obtain ⟨y, m⟩ := mem_img_sup.1 m
    simpa [mul_sub, ← mul_assoc, ← map_mul, i, o] using s f p _ m
  have add {e f : k} (i : e * e = e) (j : f * f = f) (p : e ⫫ z) (q : f ⫫ z) (l : f * e = e) (r : e * f = e) : φ f = φ e + φ (f - e) := by
    rw [← quot (e := e) (f := f - e) (by simp [mul_sub, sub_mul, i, j, l, r]) (by apart) (by simp [sub_mul, i, l]), ← G.sup_left]
    exact congrArg (G · J) (le_antisymm (img_le.2 (mem_img_sup_img.2 ⟨1, 1, by simp⟩))
      (sup_le (img_le_img.2 ⟨c e, by rw [← map_mul, l]⟩) (img_le_img.2 ⟨1 - c e, by simp [mul_sub, ← map_mul, l]⟩)))
  have part {f : k} (j : f * f = f) (q : f ⫫ z) {r : ℝ} (o : 0 ≤ r) (l : r ≤ ‖f‖) : ∃ e, (e * e = e ∧ f * e = e ∧ e * f = e ∧ ‖e‖ = r) ∧ e ⫫ z :=
    q.exists_fresh (exists_part j o l) fun g e a m => by rw [← e]; simp only [← smul_mul', m, rank_smul, and_self]
  have mul {d : k} (p : d ⫫ z) (m : ℕ) {f : k} (j : f * f = f) (q : f ⫫ z) (l : ‖f‖ = m * ‖d‖) : φ f = m * φ d := by
    induction m generalizing f with
    | zero => simp [hφ, show f = 0 by simpa using l]
    | succ m ih =>
      obtain ⟨e, ⟨i, a, b, r⟩, t⟩ := part j q (r := m * ‖d‖) (by positivity) (by simp [l, add_mul])
      have w : ‖f - e‖ = ‖d‖ := by simpa [sub_mul, b, l, r, add_mul] using rank_one_sub_mul i a
      rw [add i j t q a b, ih i t r, (mono (q.sub t) p w.le).antisymm (mono p (q.sub t) w.ge)]; simp [add_mul]
  have low {f : k} (j : f * f = f) (q : f ⫫ z) : .ofReal ‖f‖ * φ 1 ≤ φ f := by
    refine ENNReal.mul_le_of_forall_lt fun a l b w => ?_
    obtain ⟨r, o, l, u⟩ := ENNReal.lt_iff_exists_rat_btwn.1 l
    lift r to ℚ≥0 using o
    obtain ⟨d, ⟨-, -, -, rd⟩, p⟩ := part (one_mul 1) one_apart (r := (r.den : ℝ)⁻¹) (by positivity) (by simp [Nat.cast_inv_le_one])
    obtain ⟨e, ⟨i, -, -, re⟩, t⟩ := part j q (r := (r : ℚ)) (by positivity) (ENNReal.ofReal_lt_ofReal_iff'.1 u).1.le
    refine (mul_le_mul' l.le w.le).trans (le_trans (le_of_eq ?_) (mono t q (re ▸ (ENNReal.ofReal_lt_ofReal_iff'.1 u).1.le)))
    rw [mul p r.den (one_mul 1) one_apart (by simp [rd]), mul p r.num i t (by simp [re, rd, NNRat.cast_def, div_eq_mul_inv]), ← mul_assoc]
    congr 1
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal, ← ENNReal.ofReal_mul (by positivity)]
    simp [NNRat.cast_def]
  have one : φ 1 = G ⊤ J := by simp [hφ]
  have top : G ⊤ (img (1 - c q) ⊔ J) = φ q := by
    rw [← quot (e := 1 - q) i h (by simp [mul_sub, i]), ← G.sup_self (img (c q)), map_sub, map_one]
    exact congrArg (G · _) (RIdeal.eq_top_iff.2 (mem_img_sup.2 ⟨1, Submodule.mem_sup_left (by simp)⟩)).symm
  rw [top, ← one]
  refine le_antisymm ?_ (low i h)
  by_cases f : φ 1 = ∞
  · simp [f, n]
  refine ENNReal.le_of_add_le_add_right (a := .ofReal ‖1 - q‖ * φ 1) (by finiteness) ?_
  rw [← add_mul, ← ENNReal.ofReal_add (by simp) (by simp)]
  nth_rw 2 [rank_one_sub i]
  simpa using (add_le_add le_rfl (low (IsIdempotentElem.one_sub i) (by apart))).trans (add i (one_mul 1) h one_apart (one_mul _) (mul_one _)).ge

theorem exists_rescale (i : e * e = e) (n : e ≠ 0) (l : c e * a = a) (r : a * c e = a) :
    ∃ (f : R) (q u u' : k), q ⫫ f ∧ q * q = q ∧ ‖q‖ = ‖e‖ ∧ u * u' = q ∧ u' * u = e ∧ c q * f = c u * a * c u' := by
  let _ : MulSemiringAction 𝔖 (Polynomial ℤ) := .compHom _ (1 : 𝔖 →* RingAut (Polynomial ℤ))
  have : Nominal (Polynomial ℤ) := ⟨fun _ => .of_fixed fun _ => rfl⟩
  have m (p : Polynomial ℤ) : Commute (c e) (p.aeval a) :=
    Algebra.commute_of_mem_adjoin_singleton_of_commute (Polynomial.aeval_mem_adjoin_singleton ℤ a) (l.trans r.symm)
  let ρ : Act (Polynomial ℤ) R := .of (e, a) (fun p => c e * p.aeval a) (by simp [mul_add])
    (fun p q => by rw [(m p).symm.mul_mul_mul_comm, ← map_mul c, i, map_mul]) fun g f p => by
      simp only [Prod.smul_mk, Prod.mk.injEq] at f
      rw [smul_mul', ← map_smul c, f.1, ← Polynomial.aeval_smul, f.2]; rfl
  obtain ⟨τ, q, u, u', -, -, p, j, w, x, y, h⟩ := Act.exists_unital (z := ()) c ρ i n (by simp [ρ]) (by simp) (by simp)
  exact ⟨τ .X, q, u, u', (Act.apply_apart p.symm (.of_fixed fun _ => rfl)).symm, j, w, x, y, by simpa [ρ, l] using h .X (.of_fixed fun _ => rfl)⟩

theorem exists_orthogonal_ranks {m : ℕ} (p : Fin m → k) (l : ∑ i, ‖p i‖ ≤ 1) : ∃ e : Fin m → k, OrthogonalIdempotents e ∧ ∀ i, ‖e i‖ = ‖p i‖ := by
  suffices ∀ f : k, f * f = f → ∑ i, ‖p i‖ ≤ ‖f‖ → ∃ e : Fin m → k, OrthogonalIdempotents e ∧ ∀ i, ‖e i‖ = ‖p i‖ ∧ f * e i = e i ∧ e i * f = e i from
    (this 1 (one_mul 1) (by simpa)).imp fun _ h => ⟨h.1, fun i => (h.2 i).1⟩
  clear l
  induction m with
  | zero => exact fun _ _ _ => ⟨0, by simp [OrthogonalIdempotents.iff_mul_eq]⟩
  | succ m ih =>
    intro f j l
    rw [Fin.sum_univ_succ] at l
    obtain ⟨d, i, a, b, r⟩ := exists_part_rank (x := p 0) j ((le_add_of_nonneg_right (by positivity)).trans l)
    have w : ‖f - d‖ = ‖f‖ - ‖d‖ := by simpa [sub_mul, b] using rank_one_sub_mul i a
    obtain ⟨e, o, h⟩ := ih (fun i => p i.succ) (f - d) (by simp [mul_sub, sub_mul, i, j, a, b]) (by linarith)
    have x (n) : d * e n = 0 := by rw [← (h n).2.1, ← mul_assoc]; simp [mul_sub, i, b]
    have y (n) : e n * d = 0 := by rw [← (h n).2.2, mul_assoc]; simp [sub_mul, i, a]
    simp only [mul_sub, sub_mul, x, y, sub_zero] at h
    exact ⟨Fin.cons d e, by simp [OrthogonalIdempotents.iff_mul_eq, Fin.forall_fin_succ, i, x, y, o.mul_eq, (Fin.succ_ne_zero _).symm],
      by simp [Fin.forall_fin_succ, h, a, b, r]⟩

end QuaternionForms.Equations
