import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.RankModuloPrime
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Main
import Gln.GaussianModel.RankTwo.Points.Grid.Action.KroneckerProduct

noncomputable section
namespace RankTwoForms.Points.Far
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology RankTwoForms.Integers.Orbits Polynomial
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {S : Set Site} {κ κ' α : Type} [Finite κ] [Finite κ']

theorem exists_frames (c : S.Countable) : ∃ Φ : Frame W (.N τ), Disjoint S Φ.sites ∧
    ∀ n : ℕ+, ∃ Ψ : Frame W ((Width.N τ).times n), Ψ.sites = Φ.sites ∧ Φ.Coarser Ψ.toActs n := by
  obtain ⟨F, d⟩ := Frame.exists_fresh (W := W) (Q := .mul (.N τ) (.N τ)) c
  obtain ⟨ν, h⟩ := exists_rounding τ
  choose le ratio mul using h
  have N i : (0 : ℝ) < τ.N i := mod_cast τ.N_pos i
  have key (Q : Width τ) {l : ℝ} (p : 0 < l) (e : ∀ i, Q i = l * τ.N i) := F.exists_factor (Q := Q) (c := ν l⁻¹)
    (.of_forall fun i => (Nat.cast_le (α := ℝ)).1 (by rw [Nat.cast_mul, e]; grw [le _ (inv_pos.2 p)]; apply le_of_eq; simp; field))
    (mul_inv_cancel₀ p.ne' ▸ (Tendsto.const_mul l (ratio _ (inv_pos.2 p))).congr fun i => by have := N i; simp [e]; field)
  obtain ⟨Φ, s, a⟩ := key (.N τ) one_pos (by simp)
  refine ⟨Φ, s ▸ d, fun n => ?_⟩
  have p : (0 : ℝ) < (n : ℕ) := by simp
  obtain ⟨Ψ, t, b⟩ := key ((Width.N τ).times n) p (by simp)
  refine ⟨Ψ, t.trans s.symm, .of_forall fun _ => rfl, fun x h => (a x h).trans (.trans (F.act_congr h.kroneckerWithIdentity ?_)
    ((b (fun i => kroneckerWithIdentity (τ.N i) n (x i)) h.kroneckerWithIdentity).symm.trans (Ψ.act_congr h.kroneckerWithIdentity (.of_forall fun i => ?_))))⟩
  · filter_upwards [mul _ (inv_pos.2 p) n n.2, (ratio _ (inv_pos.2 p)).eventually (lt_mem_nhds (inv_pos.2 p))] with i e z
    replace z := Nat.cast_pos.1 ((div_pos_iff_of_pos_right (N i)).1 z)
    rw [mul_inv_cancel₀ p.ne'] at e
    ext ⟨u, _⟩ ⟨v, _⟩
    generalize ν ((n : ℕ) : ℝ)⁻¹ i = c at e z
    have m : u % (n * c) = v % (n * c) ↔ u % c = v % c ∧ u / c % n = v / c % n := by
      rw [Nat.ext_div_mod_iff c, Nat.mod_mul_left_div_self, Nat.mod_mul_left_div_self, Nat.mod_mul_left_mod, Nat.mod_mul_left_mod, and_comm]
    simp only [Matrix.of_apply, kroneckerWithIdentity, inv_one, e, m, Nat.div_lt_iff_lt_mul z, Nat.div_div_eq_div_mul, mul_comm c n, mul_assoc, ← ite_and, Width.N_val, Width.times_val, mul_left_comm (n : ℕ) (τ.N i)]
    exact if_congr (by tauto) rfl rfl
  · ext u v; simp [kroneckerWithIdentity, mul_comm _ (n : ℕ), show u.1 < n * τ.N i from u.2, show v.1 < n * τ.N i from v.2]

variable {W} [Sheaves L] [Places L] (F : Far W) [Countable F.I]

omit [Countable F.I] in
variable (W) in
theorem exists_frame_polys (c : S.Countable) : ∃ Φ : Frame W (.N τ), Disjoint S Φ.sites ∧ ∀ (F : Far W) [Countable F.I], ∃ P : F.Polys, P.frame = Φ := by
  obtain ⟨Φ, d, h⟩ := exists_frames W c
  refine ⟨Φ, d, fun F _ => ?_⟩
  choose Ψ s k using fun i => h (F.q i)
  obtain ⟨𝒜 : Ordinary F.low _ _, a, x⟩ := F.exists_isLimit _ (fun _ => Φ) fun _ => rfl
  obtain ⟨ℬ : Ordinary F.high _ _, b, y⟩ := F.exists_isLimit _ Ψ s
  refine ⟨⟨Φ, Ψ, 𝒜, ℬ, x.symm, fun i => (s i).trans x.symm, y.trans x.symm, a.act, b.act, fun {κ κ' _ _ T U} t u e => ?_, fun p => ⟨a.kills p, b.kills p⟩⟩, rfl⟩
  suffices e : 𝒜.oper κ κ' T = ℬ.oper κ κ' U from ⟨e, Lin.Map.graph_injective (by rw [← 𝒜.red_oper t, ← ℬ.red_oper u, e])⟩
  rw [Acts.oper_eq_blocks, Acts.oper_eq_blocks, Acts.blocks, Acts.blocks]
  congr 3; funext m n
  have en (Q : Width F.scale) [Q.Linear] {T} (t : IsOper F.Integral T) :
      Entries F.Integral fun i => .of fun u v : Fin (Q i) => (T i (X ^ (v + Q i * Finite.equivFin κ n : ℕ))).coeff (u + Q i * Finite.equivFin κ' m) :=
    (t.block (Q := Q) (k := fun i => Nat.card κ' * Q i) (c := Nat.card κ)).submatrix (fun _ u => finProdFinEquiv (Finite.equivFin κ' m, u))
      fun _ v => finProdFinEquiv (Finite.equivFin κ n, v)
  refine Lin.Map.graph_injective ((a.act (en F.low t)).trans (.trans (F.limit.lim_congr ((entries_along.1 (en F.low t)).mono fun i h => congrArg _ ?_))
    (b.act (en F.high u)).symm))
  refine ((k i).act_eq (fun j u v => (T (i, j) (X ^ (v + τ.N j * Finite.equivFin κ n : ℕ))).coeff (u + τ.N j * Finite.equivFin κ' m)) h.adm).trans
    (congrArg _ (funext fun j => Matrix.ext fun u v => ?_))
  have r : v + F.high (i, j) * Finite.equivFin κ n = v % F.q i + F.q i * (v / F.q i + τ.N j * Finite.equivFin κ n) := by
    rw [mul_add, ← add_assoc, Nat.mod_add_div, ← mul_assoc]; rfl
  change ite _ _ _ = (U (i, j) (X ^ (v + F.high (i, j) * Finite.equivFin κ n : ℕ))).coeff (u + F.high (i, j) * Finite.equivFin κ' m)
  rw [r, e (i, j) _ _ (Nat.mod_lt _ (F.q i).pos), coeff_X_pow_mul_expand (Nat.mod_lt _ (F.q i).pos), show F.high (i, j) = F.q i * τ.N j from rfl, mul_assoc,
    Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (F.q i).pos]

theorem exists_polys (c : S.Countable) : ∃ P : F.Polys, Disjoint S P.low.sites :=
  have ⟨_, d, h⟩ := exists_frame_polys W c
  (h F).imp fun P e => by rwa [← P.sites_frame, e]

theorem unit_mem {K : Lin} {Q : Width F.scale} (𝒜 : Acts Q F.Integral K) {u : F.I → Qbar} (a : u ∈ F.integralSequences) (b : u⁻¹ ∈ F.integralSequences) (z : ∀ᶠ i in F.𝒰, u i ≠ 0) {n}
    (s : Short n) : (fun i : F.scale => u i.1 ^ n i) ∈ invertibles 𝒜 := by
  have e := (𝒜.act_congr .one (eventually_along.2 (z.mono fun i z => .of_forall fun j => by simp [smul_smul, z]))).trans
    (𝒜.act_mul (.scalar (F.integral_pow a s)) (.scalar (F.integral_pow b s)))
  exact ⟨F.integral_pow a s, fun y => ⟨_, congr($(e.symm.trans 𝒜.act_one) y)⟩⟩

namespace IsLimit
variable {F} {Q : F.I → Width τ} {hQ} {Φ : ∀ i, Frame W (Q i)} {𝒜 : Ordinary (widthAlong F.𝒰 F.q Q hQ) F.Integral F.K} (h : F.IsLimit Φ 𝒜) {θ : ℝ}

theorem _root_.RankTwoForms.Points.Far.act_gen_pow {K : Lin} {Q : Width F.scale} (𝒜 : Acts Q F.Integral K) {n} (s : Short n) : (𝒜.act fun i => intEmb (F.p i.1).gen ^ n i • 1) =
    (𝒜.act fun i => ((F.q i.1 : ℕ) : Qbar) ^ n i • 1) * 𝒜.act fun i => (intEmb (F.p i.1).gen / (F.q i.1 : ℕ)) ^ n i • 1 := by
  rw [← 𝒜.act_mul (.scalar (F.integral_q_pow s)) (.scalar (F.integral_pow F.gen_div_mem s))]
  congr 1; ext1 i; rw [smul_mul_smul_comm, mul_one, ← mul_pow, mul_div_cancel₀ _ (by simp)]

theorem _root_.RankTwoForms.Points.Far.gen_div_unit {K : Lin} {Q : Width F.scale} (𝒜 : Acts Q F.Integral K) {n} (s : Short n) :
    (fun i : F.scale => (intEmb (F.p i.1).gen / (F.q i.1 : ℕ)) ^ n i) ∈ invertibles 𝒜 :=
  F.unit_mem 𝒜 F.gen_div_mem (by simpa only [Pi.inv_def, inv_div] using F.div_gen_mem) (.of_forall fun _ => div_ne_zero (intEmb_gen_ne_zero _) (by simp)) s

include h

open ValuedField Grid.Action in
theorem image_ball_gen (z : 0 ≤ θ) : (sub.onMap (𝒜.act fun i => intEmb (F.p i.1).gen ^ F.low.len θ i • 1)).image (ball 0) = ball θ := by
  have s := F.low.short_len θ
  have e := fib_image_ball (𝒜.red_act (.scalar (F.integral_pow F.gen_div_mem s)))
  rw [(Lin.Map.surjective_iff _).1 (F.gen_div_unit 𝒜.res s).2, fib_eq_top] at e
  rw [F.act_gen_pow _ s, Hom.onMap_mul, Lin.Map.mul_eq_comp, Lin.Map.image_comp,
    (image_ball_le (𝒜.red_act (.scalar (F.integral_pow F.gen_div_mem s)))).antisymm e, h.image_ball z]

theorem kills_gen (p : 0 < θ) : 𝒜.res.Kills fun i => intEmb (F.p i.1).gen ^ F.low.len θ i :=
  ⟨F.integral_gen_pow (F.low.short_len θ), by rw [F.act_gen_pow _ (F.low.short_len θ), (h.kills p).2, zero_mul]⟩

theorem invertible_gen (z : 0 ≤ θ) : (fun i : F.scale => intEmb (F.p i.1).gen ^ F.low.len θ i) ∈ invertibles 𝒜.toActs :=
  ⟨F.integral_gen_pow (F.low.short_len θ), F.act_gen_pow 𝒜.toActs (F.low.short_len θ) ▸ (h.invertible z).2.comp (F.gen_div_unit _ (F.low.short_len θ)).2⟩

end IsLimit

namespace Polys
variable {F} (P : F.Polys)

theorem isLimit_low : F.IsLimit (fun _ => P.frame) P.low := ⟨fun _ => P.sites_frame, P.low_act⟩

theorem isLimit_high : F.IsLimit P.frames P.high := ⟨fun i => (P.sites_frames i).trans P.sites_high.symm, P.high_act⟩

@[simps] def rowOf (u : α → F.I → Qbar) (a : ∀ k, u k ∈ F.integralSequences) (d : Pairwise fun j k => (u j - u k)⁻¹ ∈ F.integralSequences ∧ ∀ᶠ i in F.𝒰, u j i ≠ u k i) : Row α P.low where
  pt k i := (F.q i.1 : ℕ) * u k i.1
  powers k _ := F.integral_pow (mul_mem (F.nat_mem (F.q ·)) (a k))
  small k θ p := by
    refine ⟨F.integral_pow (mul_mem (F.nat_mem (F.q ·)) (a k)) (F.low.short_len θ), ?_⟩
    have := P.low.res.act_mul (.scalar (P.kills p).1.1) (.scalar (F.integral_pow (a k) (F.low.short_len θ)))
    simpa only [(P.kills p).1.2, zero_mul, smul_mul_smul_comm, mul_one, mul_pow] using this
  apart j k n := (Lin.Map.injective_iff_surjective _ rfl).2 <| by
    have := (mul_mem (P.isLimit_low.invertible zero_le_one)
      (F.unit_mem P.low.toActs (sub_mem (a j) (a k)) (d n).1 ((d n).2.mono fun _ => sub_ne_zero.2) (F.low.short_len 1))).2
    simpa only [Pi.mul_apply, Pi.sub_apply, ← mul_pow, mul_sub, Width.len, one_mul, Nat.floor_natCast] using this

variable (c : F.I → ℤ) (h : ∀ᶠ i in F.𝒰, ¬((F.q i : ℕ) : ℤ) ∣ c i)

def rowAt (a : α → Qbar) (inj : a.Injective) : Row α P.low :=
  P.rowOf (fun k i => a k / c i * (intEmb (F.p i).gen / (F.q i : ℕ))) (fun k => mul_mem (mul_mem (F.const_mem _) (F.inv_mem h)) F.gen_div_mem) fun j k n =>
    ⟨by convert mul_mem F.div_gen_mem (mul_mem (F.int_mem c) (F.const_mem (a j - a k)⁻¹)) using 1; ext; simp [← sub_mul, ← sub_div, ← div_eq_mul_inv],
      h.mono fun i h e => n (inj ((div_left_inj' (Int.cast_ne_zero.2 fun z : c i = 0 => h (z ▸ dvd_zero _))).1 (mul_right_cancel₀ (div_ne_zero (intEmb_gen_ne_zero _) (by simp)) e)))⟩

theorem rowAt_pt (a : α → Qbar) (inj k i) : (P.rowAt c h a inj).pt k i = a k * intEmb (F.p i.1).gen / c i.1 := by
  have : ((F.q i.1 : ℕ) : Qbar) ≠ 0 := by simp
  change _ * (_ / _ * (_ / _)) = _; field_simp

def row : Row ℕ P.low := P.rowAt c h _ Nat.cast_injective

theorem row_pt (k i) : (P.row c h).pt k i = k * intEmb (F.p i.1).gen / c i.1 := P.rowAt_pt ..

end Polys
end RankTwoForms.Points.Far
