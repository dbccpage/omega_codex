import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Skoda.ReesLatticeAction
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Skoda.CountableSpaces

noncomputable section
namespace FormsAsCovers.Blur.Skoda
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Place Grand.Volume Filter Topology Finset
open Grand.Variety (Consts)
open scoped Pointwise

variable {K F L I : Type} [OpField K] [OpField F] [Consts K F] [CField L] {𝒰 : Ultrafilter I} {𝓒 : Counter K F 𝒰} {d : ℕ} {𝓦 : Polar 𝓒 d}
  {A : ℕ → ℕ → Set (I → F)} {t N o : ℕ} {Λ : ℝ}

variable (𝓦 A t N o) in
structure Cycle where
  G : ZMod (N + 1) → ℕ → I → Finset F
  sub (m s) : 𝓒.Sub (G m s) (𝓦.W (s + o))
  top (m) : 𝓒.Sub (𝓦.W (t + o)) (G m t)
  up (m s) : 𝓒.Sub (G m s) (G (m + 1) (s + 2))
  down (m s) : 𝓒.Sub (G m s) (G (m + -1) (s + 2))
  secs {c a} : 𝓒.Sub (single c) (𝓦.W a) → ∀ m s, Takes 𝓒 c (G m s) (G m (s + a))
  gens (j a : ℕ) : ∀ c ∈ A j a, ∀ m s, Takes 𝓒 c (G m s) (G (m + j) (s + (j + a)))

variable (𝓦 A) in
def Follows (b : I → F) : Prop := ∀ δ > 0, ∃ T, ∀ t ≥ T, ∀ (N o : ℕ) (Λ : ℝ) (C : Cycle 𝓦 A t N o), 𝓦.vol * (t + o : ℕ) ^ d < Λ → ∃ l ≤ T, ∃ e : _ → ℕ → ℝ,
  (∀ m s, 0 ≤ e m s) ∧ (∀ m s, s + l ≤ t → Loses 𝓒 Λ b l (C.G m s) (C.G (m + l) (s + l)) (e m s)) ∧
    ∑ s ∈ range (t - l), ∑ m, e m s < l * δ * (𝓦.vol * (t + o : ℕ) ^ d * (N + 1))

variable [Countable I] (j : InPower K F L 𝒰)

def Polar.Sec (𝓦 : Polar 𝓒 d) (q : ℝ) (s : L) : Prop := ∃ (c : I → F) (k a a' : ℕ), UltraPower.mk 𝒰 c = j.hom s ∧ 𝓒.Sub (single c) (𝓦.W a') ∧ 0 < k ∧ a ≤ k * q ∧
  ∀ c', IsPower c k c' → 𝓒.Sub (single c') (𝓦.W a)

variable {j} in
theorem exists_powers {c : I → F} {s : L} (e : UltraPower.mk 𝒰 c = j.hom s) (k : ℕ) : ∃ c' s', IsPower c k c' ∧ IsPow s k s' ∧ UltraPower.mk 𝒰 c' = j.hom s' := by
  induction k with
  | zero => exact ⟨1, 1, fun _ => .zero, .zero, by simp⟩
  | succ k ih =>
    obtain ⟨c', s', p, q, f⟩ := ih
    obtain ⟨g, a⟩ := exists_apart_copy (c, s) (c', s')
    obtain ⟨a, b⟩ := prod_apart.1 a
    exact ⟨c' * g • c, _, fun i => (p i).succ g (((apart_prod.1 a).1.apply i).symm.apply i), q.succ g (apart_prod.1 b).2.symm, by
      rw [map_mul, map_mul, f, mk_copy, e, map_smul]⟩

variable [GaussianFoundations.Unbounded (𝒰 : Filter I)]

theorem Cycle.exists_grid (C : Cycle 𝓦 A t N o) (pos : 0 < t) (large : 𝓦.vol * (t + o : ℕ) ^ d < Λ) {T : Set (I → F)} (count : T.Countable) :
    ∃ G : Grid L t N, (∀ s ≤ t, ‖G.e s‖ = ((s + o : ℕ) / (t + o : ℕ)) ^ d) ∧ ∀ c ∈ T, ∀ b a (g : 𝔖), UltraPower.mk 𝒰 c = j.hom b → 𝓒.Sub (single c) (𝓦.W a) →
      g • b ⫫ G.frame → (∀ k : ℕ, (∀ m s, Takes 𝓒 c (C.G m s) (C.G (m + k) (s + a))) → ∃ μ, G.Moves k a (g • b) μ) ∧
      ∀ μ x, G.Rep a (g • b) μ → IsPower x a c → ∀ m s, s + a ≤ t →
        Loses 𝓒 Λ x a (C.G m s) (C.G (m + a) (s + a)) (‖(1 - G.f (m + a) (s + a)) * (μ * G.f m s)‖ * (𝓦.vol * (t + o : ℕ) ^ d)) := by
  have := (count.insert 1).to_subtype
  have V : 0 < 𝓦.vol * (t + o : ℕ) ^ d := by have := 𝓦.pos; positivity
  obtain ⟨M, M₀, M₁⟩ : ∃ M : Option (ZMod (N + 1)) × ℕ → I → Finset F, (∀ s, M (none, s) = 𝓦.W (min s t + o)) ∧ ∀ m s, M (some m, s) = C.G m (min s t) :=
    ⟨fun P => P.1.elim (𝓦.W (min P.2 t + o)) (C.G · (min P.2 t)), fun _ => rfl, fun _ _ => rfl⟩
  have le : ∀ P, 𝓒.Sub (M P) (M (none, t)) := by
    rintro ⟨_ | m, s⟩ <;> simp only [M₀, M₁]
    exacts [𝓦.mono (by omega), (C.sub _ _).trans (𝓦.mono (by omega))]
  choose γ apt sub using fun c : I → F => ((eventually_countable_forall.2 fun P => eventually_apt_single_smul c (M P)).and <| eventually_countable_forall.2 fun P =>
    eventually_countable_forall.2 fun R => eventually_imp_distrib_left.2 (id (α := Takes 𝓒 c (M P) (M R)))).exists
  obtain ⟨S, dim, maps⟩ := exists_window j (M := M) (H := (none, t)) 𝓦.zero (by rw [M₀, min_self]; exact 𝓦.mult _) V large (le · |>.le)
    fun c : ↥(insert 1 T) => γ c • c.1
  replace maps {c b P R'} (m : c ∈ insert 1 T) (e : UltraPower.mk 𝒰 c = j.hom b) (h : Takes 𝓒 c (M P) (M R')) (R) :
      S.Excess b P R (beyond 𝓒 Λ (single (γ c • c) * M P) (M R) / (𝓦.vol * (t + o : ℕ) ^ d)) := fun g => by
    simpa only [mul_smul, inv_smul_smul] using maps ⟨c, m⟩ (γ c • b) P R (by rw [mk_copy, e, map_smul]) (by simp [apt]) ((sub c _ _ h).trans (le _)).le (g * (γ c)⁻¹)
  have into {c b P R} {g : 𝔖} (m : c ∈ insert 1 T) (e : UltraPower.mk 𝒰 c = j.hom b) (h : Takes 𝓒 c (M P) (M R)) (p : g • b ⫫ S.frame) :
      ∃ y, S.Rel (g • b) (S.Γ P) y ∧ S.Γ R ∣ y := (maps m e h R g p).imp fun y k => ⟨k.1, y, by
    simpa [beyond_eq_zero (V.trans large) (sub c _ _ h).le, sub_mul, sub_eq_zero] using k.2⟩
  have dvd {P R} (h : 𝓒.Sub (M P) (M R)) : S.Γ R ∣ S.Γ P := by
    obtain ⟨y, r, k⟩ := into (b := 1) (g := 1) (.inl rfl) (by simp) (takes_one.2 h) (by simp)
    rwa [← S.eq (by simpa using S.right S.one (S.Γ P)) r] at k
  have step {m m' s s'} (l : s ≤ s') (h : 𝓒.Sub (C.G m s) (C.G m' s')) : S.Γ (some m', s') ∣ S.Γ (some m, s) := dvd <| by
    obtain k | k := le_total s' t
    · simpa [M₁, k, l.trans k] using h
    · exact (le _).trans (by simpa [M₀, M₁, k] using C.top m')
  have norm (s) (l : s ≤ t) : ‖S.Γ (none, s)‖ = ((s + o : ℕ) / (t + o : ℕ)) ^ d := by
    rw [dim, M₀, (𝓦.mult _).dim, min_eq_left l, mul_div_mul_left _ _ 𝓦.pos.ne', div_pow]
  have top : IsUnit (S.Γ (none, t)) := isUnit_iff_rank.2 (by rw [norm t le_rfl, div_self (by positivity), one_pow])
  let G : Grid L t N := ⟨⟨S.toStage, fun s => S.Γ (none, s), fun _ => S.idem _, ⟨fun s => dvd (by rw [M₀, M₀]; exact 𝓦.mono (by omega)), top⟩,
    fun f _ => (S.fixed f _).symm.dvd⟩, fun m s => S.Γ (some m, s), fun _ _ => S.idem _, fun m => ⟨fun s => step s.le_succ (takes_one.1 (C.secs (𝓦.one 1) m s)), by
      obtain ⟨y, e⟩ := dvd (P := (none, t)) (R := (some m, t)) (by simpa [M₀, M₁] using C.top m)
      exact isUnit_of_mul_isUnit_left (e ▸ top)⟩, fun m s => dvd (by rw [M₀, M₁]; exact C.sub _ _), fun m s => step (by simp) (C.up m s),
    fun m s => step (by simp) (C.down m s), fun f _ _ => S.fixed f _⟩
  refine ⟨G, norm, fun c i b a g e deg p => ⟨fun k h => ?_, fun μ x r q m s l => ?_⟩⟩
  · obtain ⟨μ, r⟩ := G.exists_rep (a := a) (b := g • b) fun s l => by
      obtain ⟨_, r, y, rfl⟩ := into (P := (none, s)) (R := (none, s + a)) (.inr i) e (by rw [M₀, M₀]; exact Graded.takes_W deg (.refl _) (by omega)) p
      exact ⟨y, r⟩
    exact ⟨μ, .of r fun m s l => into (.inr i) e (by simpa [M₁, l, show s ≤ t by omega] using h m s) p⟩
  have l' : s ≤ t := by omega
  obtain ⟨y, k, n⟩ := maps (P := (some m, s)) (R' := (some m, s + a)) (.inr i) e (by simpa [M₁, l, l'] using C.secs deg m s) (some (m + a), s + a) g p
  obtain rfl := S.eq k (r.rel' l (G.le m s))
  have w := Loses.of (𝓒 := 𝓒) (V.trans large) (c := γ c • c) (fun i => (q i).smul _) (separatedFamilies_sup_right.2 ⟨apt c (some m, s), apt c (some (m + a), s + a)⟩)
  rwa [← (eq_div_iff V.ne').1 n, M₁, M₁, min_eq_left l, min_eq_left l'] at w

theorem Rules.follows {b : I → F} {b' : L} (rules : Rules (𝓦.Sec j) (fun i a => {s | ∃ c ∈ A i a, UltraPower.mk 𝒰 c = j.hom s}) b') (dense : Fractions fun s => ∃ q, 𝓦.Sec j q s)
    (unit : ∃ σ, (∃ c ∈ A 1 0, UltraPower.mk 𝒰 c = j.hom σ) ∧ IsUnit σ) (u : IsUnit b') (same : UltraPower.mk 𝒰 b = j.hom b')
    (deg : 𝓒.Sub (single b) (𝓦.W 1)) (degs : ∀ i a, ∀ c ∈ A i a, 𝓒.Sub (single c) (𝓦.W (i + a))) : Follows 𝓦 A b := fun δ pos => by
  by_contra! bad
  choose t long N o Λ C large bad using fun n => bad (n + 1)
  obtain ⟨𝒱, _, _, late⟩ := exists_countableInterFilter_eventually_mem (I → F)
  choose G norm spec using fun (i : {s : Set (I → F) // s.Countable}) n => (C n).exists_grid j (n.succ_pos.trans_le (long n)) (large n) i.2
  have grow : Tendsto t atTop atTop := tendsto_atTop_mono (fun n => n.le_succ.trans (long n)) tendsto_id
  have moves' {c s a} {k : ℕ} (e : UltraPower.mk 𝒰 c = j.hom s) (l : 𝓒.Sub (single c) (𝓦.W a)) (h : ∀ n m s, Takes 𝓒 c ((C n).G m s) ((C n).G (m + k) (s + a))) :
      ∀ᶠ i in 𝒱, Moves (G i) k a s := (late c).mono fun i m g p n => (spec i n c m s a g e l (p.symm.apply n).symm).1 k (h n)
  have moves {c s a} (e : UltraPower.mk 𝒰 c = j.hom s) (l : 𝓒.Sub (single c) (𝓦.W a)) := moves' (k := 0) e l fun n => by simpa using (C n).secs l
  refine rules.false_of_grids dense unit u pos 𝒱 G grow (fun i a => ?_) (fun q s ⟨c, k, a, a', e, l, z, n, h⟩ => ?_)
    (fun i a s ⟨c, m, e⟩ => (moves e (degs i a c m)).and (moves' e (degs i a c m) fun n => (C n).gens i a c m)) (moves same deg)
    (eventually_countable_forall.2 fun l => ?_)
  · have k := (((tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => (t n).le_add_right (o n)) grow)).const_div_atTop (a : ℝ)).const_sub 1).pow d
    rw [sub_zero, one_pow] at k
    refine k.congr' ((grow.eventually_gt_atTop a).mono fun n l => ?_)
    dsimp only [Function.comp]
    rw [norm i n _ (Nat.sub_le ..), one_sub_div (Nat.cast_ne_zero.2 (by omega)), ← Nat.cast_sub (by omega), Nat.sub_add_comm l.le]
  · obtain ⟨c', s', p, q, f⟩ := exists_powers e k
    exact ⟨k, a, s', z, n, q, ((moves e l).mono fun _ h => ⟨a', h⟩).and (moves f (h c' p))⟩
  obtain ⟨c, s, p, q, e⟩ := exists_powers same l
  have sub := mul_one l ▸ Graded.sub_power deg p
  filter_upwards [moves e sub, late c] with i h m
  refine ⟨s, q, h, (eventually_ge_atTop l).mono fun n k g μ a r => ?_⟩
  have := bad n l (by omega) _ (fun _ _ => by have := 𝓦.pos; positivity) ((spec i n c m s l g e sub a).2 μ b r p)
  simp only [← sum_mul] at this
  rw [Grid.excess, ← sum_div, le_div_iff₀ (by positivity)]
  exact le_of_mul_le_mul_right (by linarith) (show 0 < 𝓦.vol * (t n + o n : ℕ) ^ d by have := 𝓦.pos; have := n.succ_pos.trans_le (long n); positivity)

end FormsAsCovers.Blur.Skoda
