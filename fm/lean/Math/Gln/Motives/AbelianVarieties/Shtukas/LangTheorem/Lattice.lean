import Gln.Motives.AbelianVarieties.Shtukas.LangTheorem.Vectors
open scoped FiniteCoverTheory.Flags

noncomputable section
set_option linter.unusedSectionVars false
namespace ShtukaTheory.Lang
open Filter Function Fibre Finset Module Topology

variable {I : Index} {S : I → System} {φ : Fibre I S} {R M Q κ : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M]
  [AddCommGroup Q] [Module R Q] [Fintype κ] {n n' b t : I → ℕ} {ε ν ν' T T' a : ℝ}
  {Y : ∀ i, (S i).Boxes R M} {g : I → M →ₗ[R] Q} {x : κ → I → M} {y : I → M}

variable (φ) in
def Internal : Prop := ∀ {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)]
  (Y : ∀ i, (S i).Flag (X i)) (Y' : ∀ i, (S i).Flag (X' i)),
  ∃ C : ℕ → ∀ i, (X i →+ X' i) → Prop, ∀ f, φ.Mor Y Y' f ↔ ∀ k, ∀ᶠ i in I.𝒰, C k i (f i)

variable [StateTheory] [ElementFunctorNoiseTheory] [Module.Free R M] [Module.Finite R M] [Module.Free R Q] [Module.Finite R Q]

variable (φ Y) in
def Near (n : I → ℕ) (y : I → M) (ε T : ℝ) : Prop :=
  ∀ c ∈ unitBall φ R ε, ∃ z ∈ φ.ball Y T, φ.proj n z = φ.proj n (times φ R y c)

theorem near_iff (l : φ.IsLattice Y) (hn : I.Modulus n) (lb : b ≤ n) (lt : t ≤ n) (hb : I.PowSize R b ε) (ht : I.PowSize R t T) :
    Near φ Y n y ε T ↔ φ.Mor (fun i => (S i).β R (n i) (b i)) (fun i => Y i (n i) (t i)) (ray R n y) := by
  rw [((isLattice_β R).state hn lb).mor_iff (l.state hn lt), ← l.balls.map_proj hn lt ht,
    ← (isLattice_β R).balls.map_proj hn lb hb]
  simp [Near, proj_act]

theorem proj_eq_zero_of_lt (hn : I.PowSize R n ν) (hn' : I.PowSize R n' ν') (lt : ν' < ν) {w : φ.Hat R M}
    (z : φ.proj n w = 0) : φ.proj n' w = 0 := by
  have m := hn.modulus.max hn'.modulus
  rw [← down_proj m fun i => le_max_left (n i) (n' i)] at z
  rw [← down_proj m fun i => le_max_right (n i) (n' i)]
  exact hom_eq_zero_of_ker ((hn'.lt hn lt).mono fun i h =>
    Res.ker_down_le (le_max_left ..) ((pow_lt_pow_iff_right₀ (Adic.one_lt_real R)).1 h).le) z

theorem Near.mono (h : Near φ Y n y ε T) (l : φ.IsLattice Y) (hn : I.PowSize R n ν) (hn' : I.PowSize R n' ν') (lt : ν' < ν)
    (le : T ≤ T') : Near φ Y n' y ε T' := fun c m => (h c m).imp fun z k => ⟨l.mem_of_le k.1 le, by
  rw [← sub_eq_zero, ← map_sub]
  exact proj_eq_zero_of_lt hn hn' lt (by rw [map_sub, k.2, sub_self])⟩

theorem exists_vectors (int : Internal φ) (l : φ.IsLattice Y) (hε : 0 < ε) (hT : 0 ≤ T) {P : I → (κ → M) → Prop}
    (h : ∀ ν₀, ∀ T' > T, ∃ (n : I → ℕ) (ν : ℝ) (x : κ → I → M), I.PowSize R n ν ∧ ν₀ < ν ∧ (∀ᶠ i in I.𝒰, P i (x · i)) ∧
      ∀ j, Near φ Y n (x j) ε T') :
    ∃ x : κ → I → M, (∀ᶠ i in I.𝒰, P i (x · i)) ∧ ∀ j, φ.Vec Y (x j) (T - ε) := by
  have (k : ℕ) : ∃ (n : I → ℕ) (C : ℕ → I → M → Prop), I.PowSize R n (k + (ε + (T + 1))) ∧
      ∀ y, Near φ Y n y ε (T + 1 / (k + 1)) ↔ ∀ k, ∀ᶠ i in I.𝒰, C k i (y i) := by
    have k0 := k.cast_nonneg (α := ℝ)
    have k1 : 1 / (k + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    obtain ⟨n, hn⟩ := I.exists_powSize R (ν := k + (ε + (T + 1))) (by positivity)
    obtain ⟨b, lb, hb⟩ := hn.exists_pow_le hε.le (by linarith)
    obtain ⟨t, lt, ht⟩ := hn.exists_pow_le (τ := T + 1 / (k + 1)) (by positivity) (by linarith)
    obtain ⟨C, hC⟩ := int (fun i => (S i).β R (n i) (b i)) fun i => Y i (n i) (t i)
    exact ⟨n, fun k i y => C k i (Res.map _ (.toSpanSingleton R M y)), hn,
      fun y => (near_iff l hn.modulus lb lt hb ht).trans (hC _)⟩
  choose n C hn hC using this
  obtain ⟨x, hx⟩ := I.saturated (P := fun k i (x : κ → M) => P i x ∧ ∀ j, ∀ a ∈ Iic k, ∀ b ∈ Iic k, C a b i (x j)) fun K => by
    obtain ⟨m, ν, x, hm, lt, p, nr⟩ := h (K + (ε + (T + 1))) (T + 1 / (K + 1)) (lt_add_of_pos_right _ (by positivity))
    refine ⟨fun i j => x j i, fun k le => p.and ?_⟩
    simp only [eventually_all, eventually_all_finset]
    intro j a ha b _
    have le := (mem_Iic.1 ha).trans le
    exact (hC a _).1 ((nr j).mono l hm (hn a) (lt.trans_le' (by gcongr)) (by gcongr)) b
  refine ⟨fun j i => x i j, (hx 0).mono fun _ h => h.1, fun j => .of_forall_gt (fun a lt => ?_) l⟩
  refine (isLattice_β R).bdd_of_ball l hε fun c hc => mem_ball.2 fun m t hm le ht => ?_
  obtain ⟨ν, hm⟩ := hm.exists_powSize R
  obtain ⟨k, k1, k2⟩ := ((tendsto_natCast_atTop_atTop.eventually_gt_atTop ν).and
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (sub_pos.2 lt))).exists
  have nr := (hC k (x · j)).2 fun b => (hx (max k b)).mono fun _ h => h.2 j k (by simp) b (by simp)
  obtain ⟨z, hz, e⟩ := nr.mono l (hn k) hm (by linarith) (T' := max (ε + a) 0) (le_max_of_le_left (by linarith)) c hc
  exact e ▸ proj_mem_N l hm.modulus le ht hz

theorem noRel_of_near {b' : I → ℕ} {ε' : ℝ} (l : φ.IsLattice Y) (hn : I.PowSize R n ν) (le : b ≤ n) (hb : I.PowSize R b ε)
    (fr : ∀ᶠ i in I.𝒰, NoRel R (n i) (b i) fun j => x j i) (nr : ∀ j, Near φ Y n (x j) ε T) (hn' : I.PowSize R n' ν')
    (hb' : I.PowSize R b' ε') (lT : T ≤ ν') (lν : ν' < ν) (lε : ε' < ε) :
    ∀ᶠ i in I.𝒰, NoRel R (n' i) (b' i) fun j => x j i := by
  simp only [NoRel, ← and_imp]
  refine I.uniform_on fun c hc => (eventually_all.2 fun j => ?_).mono fun _ => funext
  have s (j) := sizeLE_of_lt hb' (hc.mono fun _ h => h.1 j)
  by_contra ne
  obtain ⟨a, -, sj⟩ := (s j).exists_intSize (Ultrafilter.eventually_not.2 ne)
  have := hdim_unitBall_eq (φ := φ) (R := R) (sub_pos.2 lε).le
  rw [(AddSubgroup.eq_bot_iff_forall (unitBall φ R _)).2 fun w hw => ElementFunctorNoiseTheory.eq_zero sj ?_, hdim_bot_eq_zero] at this
  · linarith
  have m (j) : (c · j) • w ∈ unitBall φ R ε := by simpa using (isLattice_β R).smul_mem (s j) hw
  choose z hz e using fun j => nr j _ (m j)
  refine direct_of_noRel hn le hb fr m ?_ j
  have e : φ.proj n (∑ j, z j - ∑ j, times φ R (x j) ((c · j) • w)) = 0 := by simp only [map_sub, map_sum, e, sub_self]
  have e' := proj_eq_zero_of_lt hn hn' lν e
  rw [← times_sum (fun j i => c i j), map_sub, proj_act, hom_eq_zero (hc.mono fun i h =>
    Res.map_eq_zero.2 fun r => Submodule.smul_mem _ r h.2), sub_zero] at e'
  rwa [l.eq_zero hn' (sum_mem fun j _ => hz j) lT e', zero_sub, map_neg, neg_eq_zero] at e

variable (φ Y g) in
def Many (T : ℝ) : Prop := ∀ δ > 0, ∃ ε > 0, ∀ ν₀, ∃ (n b : I → ℕ) (ν : ℝ) (J : ℕ) (x : Fin J → I → M),
  I.PowSize R n ν ∧ ν₀ < ν ∧ b ≤ n ∧ I.PowSize R b ε ∧ (∀ j, ∀ᶠ i in I.𝒰, g i (x j i) = 0) ∧
  (∀ᶠ i in I.𝒰, NoRel R (n i) (b i) fun j => x j i) ∧ (∀ j, Near φ Y n (x j) ε T) ∧ φ.hdim (φ.part Y g T) - δ ≤ J * ε

theorem Many.growth (h : Many φ Y g T) (int : Internal φ) (l : φ.IsLattice Y) (cl : φ.Closed Y g) (hT : 0 ≤ T) (le : T' ≤ T)
    (dep : ∀ y, ∀ a < T, φ.Vec Y y a → (∀ᶠ i in I.𝒰, g i (y i) = 0) → Dep I R x y) :
    φ.hdim (φ.part Y g T) ≤ φ.hdim (φ.part Y g T') + Fintype.card κ * (T - T') := by
  refine le_of_forall_sub_le fun δ hδ => ?_
  obtain ⟨ε, hε, h⟩ := h δ hδ
  set J := ⌈(φ.hdim (φ.part Y g T) - δ) / ε⌉₊
  refine ((div_le_iff₀ hε).1 (Nat.le_ceil _)).trans (le_of_tendsto (f := fun e : ℝ => J * e) (x := 𝓝[<] ε)
    (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.const_mul _)) ?_)
  filter_upwards [Ioo_mem_nhdsLT hε] with ε' ⟨pos, lε⟩
  obtain ⟨n', b', ν', hn', hb', le', lt⟩ := exists_pows I R T pos.le
  obtain ⟨y, p, v⟩ := exists_vectors (P := fun i (y : Fin J → M) => (∀ j, g i (y j) = 0) ∧ NoRel R (n' i) (b' i) y) int l hε hT
    fun ν₀ T' lT => by
      obtain ⟨n, b, ν, J', y, hn, lν, lb, hb, z, fr, nr, big⟩ := h (max ν₀ ν')
      have lJ : J ≤ J' := Nat.ceil_le.2 ((div_le_iff₀ hε).2 big)
      rw [max_lt_iff] at lν
      exact ⟨n, ν, fun j => y (j.castLE lJ), hn, lν.1, (eventually_all.2 fun _ => z _).and
        ((noRel_of_near l hn lb hb fr nr hn' hb' (by linarith) lν.2 lε).mono fun _ h => h.comp (Fin.castLE_injective lJ)),
        fun j c m => (nr _ c m).imp fun _ k => ⟨l.mem_of_le k.1 lT.le, k.2⟩⟩
  have z (j) := p.mono fun _ h => h.1 j
  obtain ⟨k, lk, f, hf⟩ := exists_factor R x
  have := growth_list (T := T) ((l.inside T').inf_closed cl) f (sub_nonneg.2 le) (fun j => (v j).mono (by linarith)) z hn' le' hb'
    (p.mono fun _ h => h.2) (fun j => hf _ (dep _ _ (sub_lt_self _ hε) (v j) (z j))) (by rw [sub_sub_cancel])
  rw [Fintype.card_fin, finrank_fin_fun] at this
  exact this.trans (by gcongr)

theorem exists_least (int : Internal φ) (l : φ.IsLattice Y) {k : ℕ} {x : Fin k → I → M} (ind : I.Independent R x)
    (hT : 0 ≤ T) (v : ∀ j, φ.Vec Y (x j) T)
    (h : ∀ a > T, ∃ y, φ.Vec Y y a ∧ (∀ᶠ i in I.𝒰, g i (y i) = 0) ∧ ¬ Dep I R x y) :
    ∃ y, φ.Vec Y y T ∧ (∀ᶠ i in I.𝒰, g i (y i) = 0) ∧ ¬ Dep I R x y := by
  classical
  obtain ⟨n, b, ν, hn, hb, le, lt⟩ := exists_pows I R (T + 1) (ε := k * T + 1) (by positivity)
  obtain ⟨y, p, w⟩ := exists_vectors (T := T + 1) (P := fun i (y : Unit → M) => g i (y ()) = 0 ∧
      NoRel R (n i) (b i) (Fin.cons (y ()) (x · i) : Fin (k + 1) → M)) int l one_pos (by positivity) fun ν₀ T' lT => by
    obtain ⟨y, w, z, nd⟩ := h (min (T + 1) (T' - 1)) (lt_min (by linarith) (by linarith))
    obtain ⟨m, μ, hm, lμ⟩ := I.exists_large R (eventually_gt_atTop ν₀)
    refine ⟨m, μ, fun _ => y, hm, lμ, z.and ?_, fun _ c m =>
      ⟨_, by simpa using Bdd.mem (w.mono (min_le_right ..)) (isLattice_β R) l m, rfl⟩⟩
    refine (noRel_of_independent l (independent_cons ind nd)
      (Fin.cases (w.mono (min_le_left ..)) fun j => (v j).mono (by linarith)) hn hb lt).mono fun i h => ?_
    convert h using 1
    exact funext (Fin.cases rfl fun _ => rfl)
  have w : φ.Vec Y (y ()) T := by simpa using w ()
  refine ⟨y (), w, p.mono fun _ h => h.1, fun d => ?_⟩
  obtain ⟨k', lk, f, hf⟩ := exists_factor R x
  rw [Fintype.card_fin] at lk
  have := card_mul_le (x := (Fin.cons (y ()) x : Fin (k + 1) → I → M)) l f hT (Fin.cases w v) hn le hb
    (p.mono fun i h => by convert h.2 using 1; exact funext (Fin.cases rfl fun _ => rfl))
    (Fin.cases (hf _ d) fun j => hf (x j) ⟨_, _, fun j' _ => if j' = j then -1 else 0, Index.intSize_const one_ne_zero,
      by simpa using Index.Null.zero⟩)
    (by rw [finrank_fin_fun]; exact (lt_add_one _).trans_le' (by gcongr))
  simp only [Fintype.card_fin, finrank_fin_fun] at this
  omega

theorem exists_basis (int : Internal φ) (l : φ.IsLattice Y) (cl : φ.Closed Y g) (onto : ∀ᶠ i in I.𝒰, Surjective (g i))
    (hT : 0 < T) (many : ∀ t ∈ Set.Ioc 0 T, Many φ Y g t) :
    ∃ (k : ℕ) (x : Fin k → I → M) (τ : Fin k → ℝ), I.Independent R x ∧ (∀ j, φ.Vec Y (x j) (τ j)) ∧
      (∀ j, ∀ᶠ i in I.𝒰, g i (x j i) = 0) ∧ (∀ j, τ j ∈ Set.Ico 0 T) ∧ φ.hdim (φ.part Y g T) ≤ ∑ j, (T - τ j) := by
  by_contra no
  suffices ∀ k : ℕ, ∃ (x : Fin k → I → M) (τ : Fin k → ℝ), I.Independent R x ∧ (∀ j, φ.Vec Y (x j) (τ j)) ∧
      (∀ j, ∀ᶠ i in I.𝒰, g i (x j i) = 0) ∧ ∃ t ∈ Set.Ico 0 T, (∀ j, τ j ∈ Set.Icc 0 t) ∧
      φ.hdim (φ.part Y g t) ≤ ∑ j, (t - τ j) by
    obtain ⟨x, τ, ind, v, z, -⟩ := this (finrank R M + 1)
    have := card_le_rank l onto ind v z
    rw [Fintype.card_fin] at this
    omega
  intro k
  induction k with
  | zero => exact ⟨nofun, nofun, fun _ _ _ => nofun, nofun, nofun, 0, ⟨le_rfl, hT⟩, nofun, by simp [part, l.balls.nonpos le_rfl]⟩
  | succ k ih =>
    obtain ⟨x, τ, ind, v, z, t, ht, hτ, vol⟩ := ih
    let A := {a | t ≤ a ∧ (T ≤ a ∨ ∃ y, φ.Vec Y y a ∧ (∀ᶠ i in I.𝒰, g i (y i) = 0) ∧ ¬ Dep I R x y)}
    have TA : T ∈ A := ⟨ht.2.le, .inl le_rfl⟩
    have bd : BddBelow A := ⟨t, fun _ h => h.1⟩
    have lo : t ≤ sInf A := le_csInf ⟨T, TA⟩ fun _ h => h.1
    have hi := csInf_le bd TA
    have vol : φ.hdim (φ.part Y g (sInf A)) ≤ ∑ j, (sInf A - τ j) := by
      obtain e | lt := lo.eq_or_lt
      · exact e ▸ vol
      refine ((many _ ⟨ht.1.trans_lt lt, hi⟩).growth (x := x) int l cl (ht.1.trans lo) lo fun y a la w z => by_contra fun nd =>
        (max_lt lt la).not_ge (csInf_le bd ⟨le_max_left .., .inr ⟨y, w.mono (le_max_right ..), z, nd⟩⟩)).trans ?_
      simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at vol ⊢
      linarith
    have lt : sInf A < T := hi.lt_of_ne fun e => no ⟨k, x, τ, ind, v, z, fun j => ⟨(hτ j).1, (hτ j).2.trans_lt ht.2⟩, e ▸ vol⟩
    obtain ⟨y, w, zy, nd⟩ := exists_least (g := g) int l ind (ht.1.trans lo) (fun j => (v j).mono ((hτ j).2.trans lo)) fun a la => by
      obtain ⟨c, m, lc⟩ := exists_lt_of_csInf_lt ⟨T, TA⟩ (lt_min la lt)
      rw [lt_min_iff] at lc
      exact (m.2.resolve_left lc.2.not_ge).imp fun _ h => ⟨h.1.mono lc.1.le, h.2⟩
    exact ⟨Fin.cons y x, Fin.cons (sInf A) τ, independent_cons ind nd, Fin.cases w v, Fin.cases zy z, _, ⟨ht.1.trans lo, lt⟩,
      Fin.cases ⟨ht.1.trans lo, le_rfl⟩ fun j => ⟨(hτ j).1, (hτ j).2.trans lo⟩, by rw [Fin.sum_univ_succ]; simpa using vol⟩

end ShtukaTheory.Lang
