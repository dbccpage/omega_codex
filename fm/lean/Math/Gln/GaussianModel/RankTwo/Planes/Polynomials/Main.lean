import Gln.GaussianModel.RankTwo.Planes.Polynomials.Level
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Moebius

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations Maass Filter Topology Matrix
open GaussianFoundations.Motives (Qbar)
open scoped Kronecker
variable {τ : Scale} {Q Q' : Width τ} {L : Lin} [World L] {W : AllFields τ L}

def kroneckerWithIdentity (q c : ℕ) (a : ℕ → ℕ → Qbar) (u v : ℕ) : Qbar := if u < q * c ∧ v < q * c ∧ u % c = v % c then a (u / c) (v / c) else 0

theorem Entries.kroneckerWithIdentity {a : τ → ℕ → ℕ → Qbar} {q c n : τ → ℕ} (h : Entries Adm fun i => .of fun u v : Fin (q i) => a i u v) :
    Entries Adm fun i => .of fun u v : Fin (n i) => kroneckerWithIdentity (q i) (c i) (a i) u v := h.of_entries (.of_forall fun i u v => by
  simp only [of_apply, Planes.kroneckerWithIdentity]; split_ifs with h
  exacts [.inr ⟨Fin.divNat ⟨u, h.1⟩, Fin.divNat ⟨v, h.2.1⟩, rfl⟩, .inl rfl])

theorem Frame.exists_factor (F : Frame W Q') {c : τ → ℕ} (l : ∀ᶠ i in τ.𝒰, Q i * c i ≤ Q' i) (r : Q'.Ratio (fun i => Q i * c i) 1) :
    ∃ G : Frame W Q, G.sites = F.sites ∧ ∀ a : τ → ℕ → ℕ → Qbar, (Entries Adm fun i => .of fun u v : Fin (Q i) => a i u v) →
      (G.act fun i => .of fun u v => a i u v) = F.act fun i => .of fun u v => kroneckerWithIdentity (Q i) (c i) (a i) u v := by
  wlog all : ∀ i, Q i * c i ≤ Q' i generalizing c
  · obtain ⟨G, s, h⟩ := this (c := fun i => if Q i * c i ≤ Q' i then c i else 0) (l.mono (by simp +contextual))
      (Tendsto.congr' (l.mono (by simp +contextual)) r) fun i => by split_ifs <;> simp [*]
    exact ⟨G, s, fun a e => (h a e).trans (F.act_congr e.kroneckerWithIdentity (l.mono (by simp +contextual)))⟩
  let e i : Fin (Q i) × Fin (c i) ↪ Fin (Q' i) := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (all i))
  let A := (Space.block Q').comap (fun i => e i) (.of_forall fun i => (e i).injective)
  let ext {K : Type} [Field K] {i} (a : Matrix (Fin (Q i)) (Fin (Q i)) K) : Matrix (Fin (Q' i)) (Fin (Q' i)) K :=
    .of fun u v => ∑ q, ∑ p, if u = e i p ∧ v = e i q then (a ⊗ₖ (1 : Matrix _ _ K)) p q else 0
  have inside {K : Type} [Field K] {i} (a : Matrix _ _ K) (p q) : ext a (e i p) (e i q) = if p.2 = q.2 then a p.1 q.1 else 0 := by
    simp [ext, ite_and, one_apply]
  have outside {K : Type} [Field K] {i} (a : Matrix _ _ K) (u v) (h : ext a u v ≠ 0) : u ∈ Set.range (e i) ∧ v ∈ Set.range (e i) := by
    by_contra n
    exact h (Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun p _ => ite_eq_right fun h => n ⟨⟨p, h.1.symm⟩, q, h.2.symm⟩)
  have op (a : ∀ i, Matrix _ _ Qbar) : F.op A A (fun i => a i ⊗ₖ 1) = F.act fun i => ext (a i) := by
    rw [← F.op_block]; unfold Acts.op; congr 1; ext i ⟨_, u⟩ ⟨_, v⟩
    simp [mul_apply, Space.mat, A, ext, ite_and]
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
  have en {a : ∀ i, Matrix (Fin (Q i)) (Fin (Q i)) Qbar} (h : Entries Adm a) : Entries Adm fun i => a i ⊗ₖ (1 : Matrix (Fin (c i)) _ Qbar) :=
    h.kronecker (P' := Adm) .one fun _ _ => Adm.mul
  have top : F.sub A = ⊤ := eq_of_le_of_rk_le le_top (by simp [F.rk_sub A (by simpa only [Fintype.card_prod, Fintype.card_fin] using r)])
  refine ⟨⟨⟨fun a => F.op A A fun i => a i ⊗ₖ 1, Lin.Map.ext fun x => by simpa using (F.mem_sub A).1 (top.ge (x := x) trivial),
    fun h e => F.op_congr A A (en h) (e.mono fun _ e => by rw [e]), fun h h' => by simp only [add_kronecker, F.op_add A A (en h) (en h')],
    fun h h' => by simp only [Lin.Map.mul_eq_comp, F.op_comp A A A (en h) (en h'), ← mul_kronecker_mul, mul_one]⟩, (F.chart.comap e).fst, ?_⟩, rfl,
    fun a _ => (op _).trans (congrArg _ (funext fun i => Matrix.ext fun u v => ?_))⟩
  · intro K _ _ f a h
    refine (op _).trans (.trans (by congr 1; ext; simp [ext, apply_ite f, one_apply]) ((F.act_eq f (a := fun i => ext (a i))
      (h.of_entries (.of_forall fun i u v => or_iff_not_imp_left.2 fun n => ?_))).trans (congrArg _ ?_)))
    · obtain ⟨⟨p, rfl⟩, q, rfl⟩ := outside _ _ _ n
      rw [inside] at n ⊢; exact ⟨_, _, ite_eq_left (ite_ne_right_iff.1 n).1⟩
    rw [← Chart.kernel_eq (R' := F.chart.comap e) (fun i => e i) (fun _ _ _ _ _ => .rfl) (fun i => inside (a i)) fun i => outside (a i)]
    funext i x y
    by_cases h : ∃ u v, (F.chart.comap e).fst.Links (i := i) u v x y
    · obtain ⟨u, v, h⟩ := h
      obtain ⟨k, l⟩ := h.2
      exact (Chart.Links.kernel (R := F.chart.comap e) (u := (u, k.1)) (v := (v, k.1)) ⟨h.1, k.2, l⟩ _).trans ((ite_eq_left rfl).trans (h.kernel a).symm)
    rw [Chart.kernel_eq_zero (a := a) fun u v l => (h ⟨u, v, l⟩).elim]
    exact Chart.kernel_eq_zero fun ⟨u, r⟩ ⟨v, s⟩ ⟨o, k, l⟩ => ite_eq_right (by rintro (rfl : r = s); exact h ⟨u, v, o, (r, k), l⟩)
  have range (u : Fin _) : u ∈ Set.range (e i) ↔ u < Q i * c i :=
    ⟨fun ⟨p, h⟩ => h ▸ (finProdFinEquiv p).2, fun h => ⟨finProdFinEquiv.symm ⟨u, h⟩, Fin.ext (Nat.mod_add_div ..)⟩⟩
  by_cases h : u ∈ Set.range (e i) ∧ v ∈ Set.range (e i)
  · simp only [of_apply, kroneckerWithIdentity, ← range, h, true_and]
    obtain ⟨⟨p, rfl⟩, q, rfl⟩ := h
    rw [inside]; simp [e, Nat.mod_eq_of_lt, Nat.add_mul_div_left _ _ p.2.pos, Nat.div_eq_of_lt, Fin.ext_iff]
  · exact (not_not.1 (mt (outside _ u v) h)).trans (ite_eq_right (by simp only [← range]; tauto)).symm

theorem Frame.exists_coarser (F : Frame W Q') {n} (w : ∀ᶠ i in τ.𝒰, Q' i = n * Q i) : ∃ G : Frame W Q, G.sites = F.sites ∧ G.Coarser F.toActs n := by
  have w' := w.mono fun _ e => (e.trans (mul_comm ..)).symm
  obtain ⟨G, s, h⟩ := F.exists_factor (Q := Q) (c := fun _ => n) (w'.mono fun _ => le_of_eq)
    (tendsto_const_nhds.congr' (w'.mono fun i e => by simp [e, (Q'.pos i).ne']))
  exact ⟨G, s, w, fun a e => (h a e).trans (F.act_congr e.kroneckerWithIdentity (w'.mono fun i e => by simp [kroneckerWithIdentity, e]))⟩

variable (τ) in
theorem exists_rounding : ∃ ν : ℝ → τ → ℕ, ∀ l > 0, (∀ i, ν l i ≤ l * τ.N i) ∧ (Width.N τ).Ratio (ν l) l ∧ ∀ n : ℕ, 0 < n → ∀ᶠ i in τ.𝒰, ν (n * l) i = n * ν l i := by
  obtain ⟨s, slow, small⟩ := τ.exists_slow fun k => τ.tendsto_N.eventually_ge_atTop (k * k.factorial)
  let ρ (l : ℝ) := Classical.epsilon fun r => ∃ q : ℚ, 0 < q ∧ l = q * r
  refine ⟨fun l i => ⌊l / ρ l * (s i).factorial⌋₊ * ⌊ρ l * τ.N i / (s i).factorial⌋₊, fun l p => ?_⟩
  obtain ⟨q, z, e⟩ : ∃ q : ℚ, 0 < q ∧ l = q * ρ l := Classical.epsilon_spec (p := fun r => ∃ q : ℚ, 0 < q ∧ l = q * r) ⟨l, 1, by simp⟩
  have z' : (0 : ℝ) < q := mod_cast z
  have r : 0 < ρ l := pos_of_mul_pos_right (e ▸ p) z'.le
  have d : l / ρ l = q := (div_eq_iff r.ne').2 e
  have whole : ∀ᶠ i in τ.𝒰, ⌊(q : ℝ) * (s i).factorial⌋₊ = (q : ℝ) * (s i).factorial := (slow.eventually_ge_atTop q.den).mono fun i h => by
    obtain ⟨k, h⟩ := Nat.dvd_factorial q.pos h
    obtain ⟨a, e⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 z.le)
    rw [h, Nat.cast_mul, ← mul_assoc, show (q : ℝ) * q.den = a by rw [← Rat.cast_natCast, ← Rat.cast_mul, q.mul_den_eq_num, e]; simp, ← Nat.cast_mul, Nat.floor_natCast]
  have le i : (⌊(q : ℝ) * (s i).factorial⌋₊ * ⌊ρ l * τ.N i / (s i).factorial⌋₊ : ℕ) ≤ l * τ.N i := by
    rw [Nat.cast_mul]; grw [Nat.floor_le (by positivity), Nat.floor_le (by positivity)]
    conv_rhs => rw [e]
    exact le_of_eq (by field)
  have N i : (0 : ℝ) < τ.N i := mod_cast τ.N_pos i
  simp only [d]
  refine ⟨le, ?_, fun n k => whole.mono fun i h => ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun i => l - q / s i)
      (by simpa using ((tendsto_const_div_atTop_nhds_zero_nat (q : ℝ)).comp slow).const_sub l) tendsto_const_nhds ?_ (.of_forall fun i => (div_le_iff₀ (N i)).2 (le i))
    filter_upwards [whole, small, slow.eventually_gt_atTop 0] with i h small pos
    have a : (q : ℝ) * (s i).factorial ≤ q / s i * τ.N i := by grw [← small]; push_cast; exact le_of_eq (by field)
    have b := (div_lt_iff₀ (by positivity)).1 (Nat.lt_floor_add_one (ρ l * τ.N i / (s i).factorial))
    refine (le_div_iff₀ (N i)).2 ?_
    rw [Nat.cast_mul, h]; linear_combination a + mul_le_mul_of_nonneg_left b.le z'.le + τ.N i * e
  have : ρ (n * l) = ρ l := congrArg Classical.epsilon (funext fun r => propext
    ⟨fun ⟨q, z, e⟩ => ⟨q / n, by positivity, by push_cast; field_simp; linarith⟩, fun ⟨q, z, e⟩ => ⟨n * q, by positivity, by simp [e, mul_assoc]⟩⟩)
  rw [this, mul_div_assoc (n : ℝ), d, mul_assoc (n : ℝ), ← h, ← Nat.cast_mul, Nat.floor_natCast, Nat.floor_natCast, mul_assoc]

variable (W) in
theorem Levels.exists_fresh {S : Set Site} (c : S.Countable) : ∃ Λ : Levels W, Disjoint S Λ.sites := by
  obtain ⟨F, d⟩ := Frame.exists_fresh (W := W) (Q := .mul (.N τ) (.N τ)) c
  obtain ⟨ν, h⟩ := exists_rounding τ
  choose le ratio mul using h
  have N i : (0 : ℝ) < τ.N i := mod_cast τ.N_pos i
  have big l (p : 0 < l) : Tendsto (ν l) τ.𝒰 atTop :=
    tendsto_natCast_atTop_iff.1 ((Tendsto.pos_mul_atTop p (ratio l p) τ.tendsto_cast).congr fun i => div_mul_cancel₀ _ (N i).ne')
  have key l : ∃ (Q : Width τ) (G : Frame W Q), Q.Linear ∧ G.sites = F.sites ∧ (0 < l → (∀ᶠ i in τ.𝒰, Q i = ν l i) ∧
      ∀ a : τ → ℕ → ℕ → Qbar, (Entries Adm fun i => .of fun u v : Fin (Q i) => a i u v) →
        (G.act fun i => .of fun u v => a i u v) = F.act fun i => .of fun u v => kroneckerWithIdentity (Q i) (ν l⁻¹ i) (a i) u v) := by
    wlog p : 0 < l generalizing l
    · exact (this 1 one_pos).imp fun _ => .imp fun _ h => ⟨h.1, h.2.1, (absurd · p)⟩
    have p' := inv_pos.2 p
    have e := ((big l p).eventually_ge_atTop 1).mono fun _ => max_eq_left
    have s := (Short.of_ratio (ratio l p)).mono (e.mono fun _ => le_of_eq)
    let Q : Width τ := ⟨fun i => max (ν l i) 1, by simp, s.elim fun C => ((Scale.Poly.const C).mul .N).mono, tendsto_atTop_mono (by simp) (big l p)⟩
    replace e : ∀ᶠ i in τ.𝒰, Q i = ν l i := e
    obtain ⟨G, o, h⟩ := F.exists_factor (Q := Q) (c := ν l⁻¹)
      (e.mono fun i e => (Nat.cast_le (α := ℝ)).1 (by rw [e, Nat.cast_mul]; grw [le l p, le _ p']; apply le_of_eq; simp; field))
      (mul_inv_cancel₀ p.ne' ▸ (Tendsto.mul (ratio l p) (ratio _ p')).congr' (e.mono fun i e => by simp [e, div_mul_div_comm]))
    exact ⟨Q, G, ⟨s⟩, o, fun _ => ⟨e, h⟩⟩
  choose Q G lin sites e act using key
  refine ⟨⟨Q, G, F.sites, sites, fun {l} p => (Tendsto.congr' ((e l p).mono fun i e => by simp [e]) (ratio l p)).limUnder_eq, fun {l n} p k => ?_⟩, d⟩
  have p' : 0 < n * l := by positivity
  have w : ∀ᶠ i in τ.𝒰, Q (n * l) i = n * Q l i := by filter_upwards [e l p, e _ p', mul l p n k] with i a b c; rw [a, b, c]
  refine ⟨w, fun a h => (act l p a h).trans (.trans (F.act_congr h.kroneckerWithIdentity ?_) ((act _ p' (fun i => kroneckerWithIdentity (Q l i) n (a i)) h.kroneckerWithIdentity).symm.trans
    ((G _).act_congr h.kroneckerWithIdentity (w.mono fun i e => by simp [kroneckerWithIdentity, mul_comm _ n, ← e]))))⟩
  filter_upwards [w, mul _ (inv_pos.2 p') n k, (big _ (inv_pos.2 p')).eventually_gt_atTop 0] with i w e z
  rw [show n * (n * l)⁻¹ = l⁻¹ by field] at e
  ext ⟨u, _⟩ ⟨v, _⟩
  generalize ν (n * l)⁻¹ i = c at e z
  have m : u % (n * c) = v % (n * c) ↔ u % c = v % c ∧ u / c % n = v / c % n := by
    rw [Nat.ext_div_mod_iff c, Nat.mod_mul_left_div_self, Nat.mod_mul_left_div_self, Nat.mod_mul_left_mod, Nat.mod_mul_left_mod, and_comm]
  simp only [of_apply, kroneckerWithIdentity, w, e, m, Nat.div_lt_iff_lt_mul z, Nat.div_div_eq_div_mul, mul_comm c n, mul_comm n (Q l i), mul_assoc, ← ite_and]
  exact if_congr (by tauto) rfl rfl

end RankTwoForms.Planes
