import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.FrameAction
import Gln.GaussianModel.RankTwo.Planes.Matrices.Rank

noncomputable section
namespace RankTwoForms.Points.Far
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology RankTwoForms.Integers.Orbits Matrix
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (F : Far W) [Countable F.I] {κ κ' : Type} [Finite κ] [Finite κ']
  {ι ι' : τ → Type} {a : ∀ i, Matrix (ι' i) (ι i) Qbar}

theorem entries_integral_snd (h : Entries Adm a) : Entries F.Integral fun i : F.scale => a i.2 := by
  classical
  obtain ⟨D, z, h⟩ := AllFields.exists_size (W := W) h
  have f : ∀ᶠ p in cofinite, some (Theta.ratPrimes p).1 ∉ D.support :=
    ((Option.some_injective _).comp (Subtype.val_injective.comp Theta.ratPrimes.injective)).tendsto_cofinite.eventually D.support.eventually_cofinite_notMem
  have t : Tendsto (fun i => (F.p i).rat) F.𝒰 cofinite := (tendsto_comap_iff.2 (Nat.cofinite_eq_atTop ▸ F.tendsto)).mono_right (comap_cofinite_le Subtype.val)
  refine entries_along.2 ((t.eventually f).mono fun i n => h.mono fun _ h => (h.integral (V := W.splitting.div (F.p i).rat) ?_).of_le_smul (W.primes.div_nonneg _) (primes_div_le (F.p i)))
  rw [show W.splitting.div (F.p i).rat = W.rat.divisor (.single (some (Theta.ratPrimes (F.p i).rat).1) 1) by simp]
  refine (W.rat.divisor_inf D (.single (some (Theta.ratPrimes (F.p i).rat).1) 1)).symm.trans (.trans (congrArg _ (Finsupp.ext fun v => ?_)) (map_zero _))
  rw [Finsupp.inf_apply, Finsupp.single_apply]; split
  · simp_all
  · simpa using z v

theorem entries_diagonal {μ : F.scale → Type} [∀ i, DecidableEq (μ i)] {d : ∀ i, μ i → ℕ} (B : F.I → ℕ) (h : ∀ᶠ i in F.scale.𝒰, ∀ j, d i j ≤ B i.1 ^ τ.N i.2) :
    Entries F.Integral fun i => diagonal fun j => (d i j : Qbar) :=
  Entries.diagonal_of (fun _ (k : ℕ) => (k : Qbar)) (fun (i : F.scale) k => k ≤ B i.1 ^ τ.N i.2) h fun k l => by
    simpa using F.integral_int (k := (k ·)) (B := B) (Width.Linear.short (Q := F.low)) (l.mono fun _ l => by rw [Int.abs_natCast]; exact_mod_cast l)

theorem exists_cofactor {q d b : ℕ} (p : q.Prime) (z : d ≠ 0) (l : d ≤ b) (n : ℕ) : ∃ u ≤ q ^ n, d * u ≡ q ^ q.log b [MOD q ^ n] := by
  obtain ⟨v, e, c, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd z q p.ne_one
  have k : v ≤ q.log b := Nat.le_log_of_pow_le p.one_lt ((Nat.le_of_dvd (Nat.pos_of_ne_zero z) (dvd_mul_right ..)).trans l)
  obtain ⟨u, s, h⟩ := Nat.exists_mul_mod_eq_of_coprime (q ^ (q.log b - v)) (((p.coprime_iff_not_dvd.2 c).pow_left n).symm) (pow_ne_zero _ p.ne_zero)
  exact ⟨u, s.le, by rw [mul_assoc, ← pow_mul_pow_sub q k]; exact .mul_left _ h⟩

variable {F} {Q : Width τ} {hQ : F.scale.Poly fun i => Q i.2}

def primeIndependentActs {K : Lin} (𝒜 : Acts (widthAlong F.𝒰 F.q (fun _ => Q) hQ) F.Integral K) : Acts Q Adm K where
  act a := 𝒜.act fun i => a i.2
  act_one := 𝒜.act_one
  act_congr h e := 𝒜.act_congr (F.entries_integral_snd h) (eventually_along.2 (.of_forall fun _ => e))
  act_add h k := 𝒜.act_add (F.entries_integral_snd h) (F.entries_integral_snd k)
  act_mul h k := 𝒜.act_mul (F.entries_integral_snd h) (F.entries_integral_snd k)

theorem primeIndependentActs_oper {K : Lin} (𝒜 : Acts (widthAlong F.𝒰 F.q (fun _ => Q) hQ) F.Integral K) (T) : (primeIndependentActs 𝒜).oper κ κ' T = 𝒜.oper κ κ' fun i => T i.2 := rfl

def old (𝒜 : Ordinary (widthAlong F.𝒰 F.q (fun _ => Q) hQ) F.Integral F.K) : Ordinary Q Adm F.K :=
  ⟨primeIndependentActs 𝒜.toActs, primeIndependentActs 𝒜.res, 𝒜.sites, 𝒜.countable, fun h => 𝒜.on_act (F.entries_integral_snd h), fun h => 𝒜.red_act (F.entries_integral_snd h)⟩

variable (hQ) in
def primeIndependentSpace (A : Space Q ι κ) : Space (widthAlong F.𝒰 F.q (fun _ => Q) hQ) (fun i => ι i.2) κ := ⟨fun i => A.emb i.2, eventually_along.2 (.of_forall fun _ => A.inj)⟩

namespace IsLimit
variable {Φ : Frame W Q} {𝒜 : Ordinary (widthAlong F.𝒰 F.q (fun _ => Q) hQ) F.Integral F.K} (h : F.IsLimit (fun _ => Φ) 𝒜)
  [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] (A : Space Q ι κ) (B : Space Q ι' κ')
include h

theorem graph_act_eq_lim_const {a} (e : Entries Adm a) : ((old 𝒜).act a).graph = F.limit.lim fun _ => (Φ.act a).graph := h.act (F.entries_integral_snd e)

theorem graph_op_eq_lim_graph_op (e : Entries Adm a) : ((old 𝒜).op A B a).graph = F.limit.lim fun _ => (Φ.op A B a).graph :=
  (spec_op (φ := (F.limit.point.comp (udiag F.𝒰 L).toPoint).toSpec) (𝒜 := Φ.toActs) (fun e => by rw [h.graph_act_eq_lim_const e]; simp [ValuedLimit.lim]) A B e).symm.trans (by simp [ValuedLimit.lim])

theorem rk_diagonal [∀ i, DecidableEq (ι i)] {d : ∀ i, ι i → ℕ} {b : ℕ} (z : b ≠ 0) (l : ∀ᶠ i in τ.𝒰, ∀ j, d i j ≠ 0 ∧ d i j ≤ b ^ τ.N i) :
    rk ((old 𝒜).res.sub A) ≤ rk ((old 𝒜).res.op A A fun i => diagonal fun j => (d i j : Qbar)).range := by
  let E := primeIndependentSpace hQ A
  let D (e : ∀ i : F.scale, ι i.2 → ℕ) := 𝒜.res.op E E fun i => diagonal fun j => (e i j : Qbar)
  replace l : ∀ᶠ i : F.scale in F.scale.𝒰, ∀ j, d i.2 j ≠ 0 ∧ d i.2 j ≤ b ^ τ.N i.2 := eventually_along.2 (.of_forall fun _ => l)
  have m {e} (B : F.I → ℕ) (k : ∀ᶠ i in F.scale.𝒰, ∀ j, e i j ≤ B i.1 ^ τ.N i.2) : D e = D fun i j => e i j % F.q i.1 ^ F.low.len 1 i := by
    have x := F.entries_diagonal (d := fun i j => e i j % F.q i.1 ^ F.low.len 1 i) B (k.mono fun _ k j => (Nat.mod_le ..).trans (k j))
    have y := F.entries_diagonal (d := fun i j => e i j / F.q i.1 ^ F.low.len 1 i) B (k.mono fun _ k j => (Nat.div_le_self ..).trans (k j))
    obtain ⟨i, o⟩ := h.kills one_pos
    refine ((𝒜.res.op_congr E E (F.entries_diagonal B k) (.of_forall fun i => ?_)).trans (𝒜.res.op_add E E x (y.smul i))).trans ?_
    · rw [← diagonal_smul, diagonal_add]; congr 1; ext j; simp only [Pi.smul_apply, smul_eq_mul]; exact_mod_cast (Nat.mod_add_div ..).symm
    · exact add_eq_left.2 (Lin.Map.ext fun v => funext fun k => by rw [𝒜.res.op_smul E E i y, o]; rfl)
  choose! u s e using fun (i : F.scale) j => exists_cofactor (d := d i.2 j) (b := b ^ τ.N i.2) (F.prime_q i.1)
  have s : ∀ᶠ i in F.scale.𝒰, ∀ j, u i j (F.low.len 1 i) ≤ (F.q i.1 : ℕ) ^ τ.N i.2 :=
    l.mono fun i l j => (s i j (l j).1 (l j).2 _).trans_eq (by simp [Width.len, widthAlong_val])
  have k (i : F.scale) := Nat.pow_log_le_self (F.q i.1) (pow_ne_zero (τ.N i.2) z)
  obtain ⟨i, o⟩ := h.invertible_res (k := fun i => (F.q i.1 : ℕ).log (b ^ τ.N i.2)) <| by
    refine squeeze_zero (fun _ => by positivity) (fun i => ?_) (((Real.tendsto_log_atTop.comp F.tendsto_q).const_div_atTop (Real.log b)).comp (tendsto_fst_uiter ..))
    have := Real.log_le_log (by simp) (Nat.cast_le.2 (k i))
    exact (div_le_div_iff₀ (F.low.cast_pos i) (Real.log_pos (Nat.one_lt_cast.2 (F.prime_q i.1).one_lt))).2 (by simpa [widthAlong_val, mul_comm] using this)
  have c : (D fun i => d i.2).comp (D fun i j => u i j (F.low.len 1 i)) = 𝒜.res.op E E fun i => ((F.q i.1 : ℕ) : Qbar) ^ (F.q i.1 : ℕ).log (b ^ τ.N i.2) • 1 := calc
    _ = D fun i j => d i.2 j * u i j (F.low.len 1 i) :=
      (𝒜.res.op_comp E E E (F.entries_diagonal (fun _ => b) (l.mono fun _ l j => (l j).2)) (F.entries_diagonal (F.q ·) s)).trans (by simp [D])
    _ = D fun i _ => (F.q i.1 : ℕ) ^ (F.q i.1 : ℕ).log (b ^ τ.N i.2) := by
      have t := (l.and s).mono fun i h j => (Nat.mul_le_mul (h.1 j).2 (h.2 j)).trans (mul_pow ..).ge
      rw [m (b * F.q ·) t, m (e := fun i _ => (F.q i.1 : ℕ) ^ _) (fun _ => b) (.of_forall fun i _ => k i)]
      exact 𝒜.res.op_congr E E (F.entries_diagonal (b * F.q ·) (t.mono fun _ t j => (Nat.mod_le ..).trans (t j)))
        (l.mono fun i l => congrArg _ (funext fun j => congrArg _ (e i j (l j).1 (l j).2 _)))
    _ = _ := by simp [D, smul_one_eq_diagonal]
  have j := (Lin.Map.injective_iff_surjective _ rfl).2 o
  refine ((Lin.Map.rk_exact ((D fun i => d i.2).comp (D fun i j => u i j (F.low.len 1 i))) (𝒜.res.sub E)).ge.trans ?_)
  rw [Lin.Map.image_comp]
  refine add_le_of_nonpos_of_le (rk_eq_zero.2 (le_bot_iff.1 fun x ⟨a, b⟩ => ?_)).le (rk_mono (Lin.Map.image_mono _ le_top))
  refine Lin.Sub.mem_bot.2 (funext fun t => congrFun (@j (fun _ => x t) 0 (funext fun _ => ?_)) ())
  have := congrFun (Lin.Sub.mem_bot.1 (Lin.Map.mem_preimage.1 b)) t
  rw [c, 𝒜.res.op_smul E E i .one, (𝒜.res.mem_sub E).1 a] at this
  exact this.trans (by simp)

theorem rk_injective (k : Entries Adm a) (inj : ∀ i x, a i *ᵥ x = 0 → x = 0) : rk ((old 𝒜).res.sub A) ≤ rk ((old 𝒜).res.op A B a).range := by
  classical
  let ℬ := (old 𝒜).res
  refine not_lt.1 fun l => ?_
  obtain ⟨m, l⟩ := exists_lt_nsmul (sub_pos.2 l) (rk (ℬ.op A B a).range)
  suffices m * rk (ℬ.sub A) ≤ (m + 1) * rk (ℬ.op A B a).range by rw [nsmul_eq_mul] at l; linarith
  obtain ⟨P, b, d, C, hb, e⟩ := Siegel.exists_diagonal (ι' := fun _ => Empty) .zero k A.poly (fun i x _ => inj i x) m
  let E := B.comap (fun i => ((↑) : P i → _)) (.of_forall fun _ => Subtype.val_injective)
  refine (Q.le_of_nearly m (ℬ.ratio_sub A) (ℬ.ratio_sub E) (e.mono fun _ h => by simpa using h.1)).trans ?_
  gcongr ?_ * ?_
  have hp : Entries Adm fun i => (1 : Matrix (ι' i) (ι' i) Qbar).submatrix ((↑) : P i → _) id := Entries.one.submatrix ..
  refine (h.rk_diagonal E (d := d) (b := ⌈C.exp⌉₊) (Nat.ceil_pos.2 C.exp_pos).ne' (e.mono fun _ h j => ⟨(h.2.1 j).1, Nat.cast_le.1 ((h.2.1 j).2.trans ?_)⟩)).trans ?_
  · rw [mul_comm, Real.exp_nat_mul, Nat.cast_pow]; gcongr; exact Nat.le_ceil _
  rw [← ℬ.op_congr E E ((hp.mul k B.poly).mul hb A.poly) (e.mono fun i h => by rw [← h.2.2.2]; congr 1; ext; simp [mul_apply, one_apply]),
    ← ℬ.op_comp E A E (hp.mul k B.poly) hb, ← ℬ.op_comp A B E hp k]
  simp only [Lin.Map.image_comp]
  exact (Lin.Map.rk_image_le ..).trans (rk_mono (Lin.Map.image_mono _ le_top))

theorem faithful : (old 𝒜).res.Faithful := .mk fun {ι _ _ _ _ _ _ _} A B a k => by
  classical
  choose f li _ using fun i => Siegel.exists_rows (a i)ᵀ
  let D := A.comap f (.of_forall fun i => .of_comp (f := (a i)ᵀ) (li i).injective)
  have r : Q.Ratio (fun i => (a i).rank) (rk ((old 𝒜).res.sub D)) := by simpa using (old 𝒜).res.ratio_sub D
  convert r using 1
  refine le_antisymm ?_ ((h.rk_injective D B (k.submatrix (fun _ => id) f) fun i x z => mulVec_injective_iff.2 (li i) (z.trans (mulVec_zero _).symm)).trans ?_)
  · rw [tendsto_nhds_unique r (Acts.Faithful.ratio_rank (𝒜 := Φ.toActs) A B k)]
    simp only [Lin.Map.range, Lin.Map.image, Lin.Sub.relImage_top]
    rw [← (old 𝒜).red_op A B k, h.graph_op_eq_lim_graph_op A B k]
    exact (rk_mono (Lax.map_le ..)).trans ((Spec.rk_eq ..).trans_le (F.limit.rk_map_lim_le (.of_forall fun _ => le_rfl)))
  · rw [show (fun i => (a i).submatrix id (f i)) = fun i => a i * (1 : Matrix (ι i) (ι i) Qbar).submatrix id (f i) by ext; simp [mul_apply, one_apply],
      ← Acts.op_comp _ D A B k (Entries.one.submatrix ..), Lin.Map.range, Lin.Map.image_comp]
    exact rk_mono (Lin.Map.image_mono _ le_top)

end IsLimit
end RankTwoForms.Points.Far
