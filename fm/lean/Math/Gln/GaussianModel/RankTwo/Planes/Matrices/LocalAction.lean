import Gln.GaussianModel.RankTwo.Planes.Matrices.Rank

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations Maass Filter Matrix Topology NumberField IsDedekindDomain
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {Q : Width τ} {ι ι' ι'' : τ → Type} {κ κ' κ'' : Type} [Finite κ] [Finite κ'] [Finite κ''] {K : Type} [Field K] [NumberField K]
  {e : K →+* Qbar} {S : Finset (HeightOneSpectrum (𝓞 K))} {s t θ : ℝ} {x y : τ → Qbar} {a : ∀ i, Matrix (ι' i) (ι i) Qbar}

variable (e S t x) in
def LocalSize : Prop := ∀ c > t, ∀ᶠ i in τ.𝒰, ∃ y, e y = x i ∧ ∀ 𝔭 ∈ S, Spot.abs (some 𝔭) y ≤ Real.exp (c * τ.N i)

namespace LocalSize

theorem of_le {y : τ → K} (h : ∀ᶠ i in τ.𝒰, ∀ 𝔭 ∈ S, Spot.abs (some 𝔭) (y i) ≤ Real.exp (t * τ.N i)) : LocalSize e S t fun i => e (y i) :=
  fun _ l => h.mono fun _ h => ⟨_, rfl, fun 𝔭 m => (h 𝔭 m).trans (by gcongr)⟩

theorem mono (h : LocalSize e S s x) (l : s ≤ t) : LocalSize e S t x := fun c k => h c (l.trans_lt k)

theorem mul (h : LocalSize e S s x) (h' : LocalSize e S t y) : LocalSize e S (s + t) fun i => x i * y i := fun c l => by
  filter_upwards [h ((c + s - t) / 2) (by linarith), h' ((c + t - s) / 2) (by linarith)] with i ⟨u, p, h⟩ ⟨v, q, h'⟩
  exact ⟨u * v, by simp [p, q], fun 𝔭 m => (Adic.abs_mul_le_exp (h 𝔭 m) (h' 𝔭 m)).trans_eq (by ring_nf)⟩

instance : SumClosed (LocalSize (τ := τ) e S t) where
  congr h e c l := by filter_upwards [h c l, e] with i h e using e ▸ h
  neg h c l := (h c l).mono fun _ ⟨y, h⟩ => ⟨-y, by simpa using h⟩
  long_sum {ι s f} _ h c l := by
    let P (i : τ) x := ∃ y, e y = x ∧ ∀ 𝔭 ∈ S, Spot.abs (some 𝔭) y ≤ Real.exp (c * τ.N i)
    have : ∀ᶠ i in τ.𝒰, ∀ x, (∃ u ∈ s i, f i u = x) → P i x := by
      by_contra n
      obtain ⟨x, n⟩ := ((τ.𝒰.eventually_not.2 n).mono fun _ => not_forall₂.1).choice
      obtain ⟨i, a, b⟩ := (n.and (h x (n.mono fun _ h => h.1) c l)).exists
      exact a.2 b
    refine this.mono fun i h => Finset.sum_induction _ (P i) ?_ ⟨0, by simp [Real.exp_nonneg]⟩ fun u m => h _ ⟨u, m, rfl⟩
    rintro _ _ ⟨u, rfl, h⟩ ⟨v, rfl, h'⟩
    exact ⟨u + v, map_add .., fun 𝔭 m => (HeightOneSpectrum.adicAbv_add_le_max K 𝔭 u v).trans (max_le (h 𝔭 m) (h' 𝔭 m))⟩

instance : RingClosed (LocalSize (τ := τ) e S 0) where
  one := by simpa using of_le (τ := τ) (e := e) (S := S) (t := 0) (y := 1) (by simp)
  mul h h' := by simpa using h.mul h'

theorem entries {a : ∀ i, Matrix (ι' i) (ι i) K} (h : ∀ᶠ i in τ.𝒰, ∀ u v, ∀ 𝔭 ∈ S, Spot.abs (some 𝔭) (a i u v) ≤ Real.exp (t * τ.N i)) :
    Entries (LocalSize e S t) fun i => (a i).map e :=
  .of_fun (fun _ => e) (fun i y => ∀ 𝔭 ∈ S, Spot.abs (some 𝔭) y ≤ Real.exp (t * τ.N i)) (h.mono fun _ h u v => ⟨_, h u v, rfl⟩) fun _ => of_le

theorem exists_eq (h : LocalSize e S t x) :
    ∃ y : τ → K, (∀ᶠ i in τ.𝒰, e (y i) = x i) ∧ ∀ 𝔭 ∈ S, ∀ c > t, ∀ᶠ i in τ.𝒰, Spot.abs (some 𝔭) (y i) ≤ Real.exp (c * τ.N i) :=
  (h _ (lt_add_one t)).choice.imp fun _ k => ⟨k.mono fun _ h => h.1, fun 𝔭 m c l => by
    filter_upwards [k, h c l] with i k ⟨z, p, h⟩ using e.injective (p.trans k.1.symm) ▸ h 𝔭 m⟩

theorem exists_near {y : K} (h : ∀ 𝔭 ∈ S, Spot.abs (some 𝔭) y ≤ 1) {ε : ℝ} (p : 0 < ε) : ∃ z : 𝓞 K, ∀ 𝔭 ∈ S, Spot.abs (some 𝔭) (z - y) ≤ ε := by
  let I : Ideal (𝓞 K) := (1 : Submodule (𝓞 K) K).comap (.toSpanSingleton _ _ y)
  have : IsCoprime I (∏ 𝔭 ∈ S, 𝔭.asIdeal) := .prod_right fun 𝔭 m => by
    obtain ⟨n, d, eq⟩ := 𝔭.exists_primeCompl_mul_eq_of_integer y ((WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal 𝔭)).1 (h 𝔭 m))
    obtain ⟨c, u, m, k⟩ := 𝔭.isMaximal.exists_inv d.2
    exact Ideal.isCoprime_iff_exists.2 ⟨_, I.mul_mem_left c (Submodule.mem_one.2 ⟨n, by simp [← eq, Algebra.smul_def, mul_comm]⟩), u, m, k⟩
  obtain ⟨d, mem, u, m, k⟩ := this.exists
  obtain ⟨n, l⟩ := (S.eventually_all.2 fun 𝔭 k => (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
    ((FinitePlace.norm_lt_one_iff_mem K 𝔭 u).2 (Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ k) m))).eventually_le_const p).exists
  obtain ⟨z, eq⟩ := Submodule.mem_one.1 (I.mem_of_dvd (eq_sub_of_add_eq k ▸ one_sub_dvd_one_sub_pow u n) mem)
  refine ⟨z, fun 𝔭 m => ?_⟩
  rw [show (z - y : K) = -(u ^ n * y) by simp [RingOfIntegers.coe_eq_algebraMap, eq, Algebra.smul_def, sub_mul], Spot.abs_neg]
  exact (Spot.abs_mul_le ..).trans ((mul_le_of_le_one_right (Spot.abs_nonneg ..) (h 𝔭 m)).trans (by simpa [Spot.abs, FinitePlace.norm_embedding] using l 𝔭 m))

variable (τ e S) in
theorem exists_lift (t : ℝ) : ∃ f : τ → Qbar → Qbar, ∀ x : τ → Qbar, (Adm fun i => f i (x i)) ∧ (LocalSize e S 0 x → LocalSize e S t fun i => f i (x i) - x i) := by
  classical
  have denom (t : ℝ) : ∃ d : ℕ, d ≠ 0 ∧ ∀ n : ℕ, ∀ 𝔭 ∈ S, Spot.abs (some 𝔭) (d ^ n : K) ≤ Real.exp (n * t) :=
    (Siegel.exists_denom (∑ 𝔭 ∈ S, .single (some 𝔭) (-t))).imp fun d => .imp_right fun h n 𝔭 m => by
      rw [Real.exp_nat_mul, Spot.abs, map_pow]; gcongr; simpa [Finsupp.single_apply, m] using! h 𝔭
  obtain ⟨d, n, small⟩ := denom (-1)
  obtain ⟨C, big⟩ := (S.eventually_all.2 fun 𝔭 _ => Real.tendsto_exp_atTop.eventually_ge_atTop (Spot.abs (some 𝔭) (d : K)⁻¹)).exists
  obtain ⟨m, n', tiny⟩ := denom (t - C)
  choose! z near using fun (i : τ) y h => exists_near (S := S) (y := y) h (Real.exp_pos (τ.N i * (t - C)))
  let b := RingOfIntegers.basis K
  refine ⟨fun i x => (d : Qbar)⁻¹ ^ τ.N i * ∑ k, (b.repr (z i (d ^ τ.N i * Function.invFun e x)) k % m ^ τ.N i : ℤ) * e (b k), fun x => ⟨?_, fun h c l => ?_⟩⟩
  · refine (Adm.pow _ ⟨1, by simp⟩).mul (SumClosed.sum fun k _ => Adm.mul (.int (C := Real.log m) (.of_forall fun i => ?_)) (.const _))
    rw [mul_comm (Real.log _), Real.exp_nat_mul, Real.exp_log (by positivity), ← Int.cast_abs, abs_of_nonneg (Int.emod_nonneg _ (by positivity))]
    exact (Int.cast_le.2 (Int.emod_lt_of_pos _ (by positivity)).le).trans (by simp)
  filter_upwards [h 1 one_pos] with i ⟨y, eq, h⟩
  rw [← eq, Function.leftInverse_invFun e.injective]
  specialize near i (d ^ τ.N i * y) fun 𝔭 m => (Adic.abs_mul_le_exp (small _ 𝔭 m) (h 𝔭 m)).trans (by simp)
  generalize z i (d ^ τ.N i * y) = w at near
  let q : 𝓞 K := -∑ k, (b.repr w k / m ^ τ.N i) • b k
  have div : ∑ k, (b.repr w k % m ^ τ.N i) • b k = w + m ^ τ.N i * q := by
    simp only [Int.emod_def, sub_smul, Finset.sum_sub_distrib, b.sum_repr, mul_smul, ← Finset.smul_sum]; simp [q, sub_eq_add_neg]
  refine ⟨(d : K)⁻¹ ^ τ.N i * (w - d ^ τ.N i * y + m ^ τ.N i * q), ?_, fun 𝔭 k => ?_⟩
  · have := congrArg (fun x : 𝓞 K => e x) div
    simp only [map_sum, zsmul_eq_mul, map_mul, map_intCast] at this
    simp only [this]; simp; field
  refine (Adic.abs_mul_le_exp (r := τ.N i * C) (by rw [Real.exp_nat_mul, Spot.abs, map_pow]; gcongr; exact big 𝔭 k)
    ((HeightOneSpectrum.adicAbv_add_le_max K 𝔭 ..).trans (max_le (near 𝔭 k) ?_))).trans (by rw [← mul_add, add_sub_cancel, mul_comm]; gcongr)
  exact (Spot.abs_mul_le (some 𝔭) ..).trans ((mul_le_of_le_one_right (Spot.abs_nonneg ..) (Siegel.abs_le_one 𝔭 q)).trans (tiny _ 𝔭 k))

end LocalSize

theorem Entries.exists_lift (h : Entries (LocalSize e S 0) a) (t : ℝ) : ∃ b, Entries Adm b ∧ Entries (LocalSize e S t) fun i => b i - a i :=
  let ⟨f, k⟩ := LocalSize.exists_lift τ e S t
  ⟨fun i => (a i).map (f i), .of_fun f (fun _ _ => True) (.of_forall fun _ _ _ => ⟨_, trivial, rfl⟩) fun x _ => (k x).1,
    .of_fun (fun i x => f i x - x) (fun i x => ∃ u v, a i u v = x) (.of_forall fun _ u v => ⟨_, ⟨u, v, rfl⟩, rfl⟩) fun x m => (k x).2 (h m)⟩

variable {L : Lin} [World L] {W : AllFields τ L} {V : L.Div}

variable (W e S θ V) in
structure Under : Prop extends PosDiv V where
  le : V ≤ ∑ 𝔭 ∈ S, θ • (W.wide e).div (some 𝔭)

namespace Under
variable (u : Under e S θ W V)
include u

theorem depth_pos : 0 < θ := not_le.1 fun l => u.pos.ne' <| by
  rw [le_antisymm (u.le.trans (Finset.sum_nonpos fun 𝔭 _ z => mul_nonpos_of_nonpos_of_nonneg l ((W.wide e).div_nonneg _ z))) u.nonneg, map_zero]

theorem integral (a : Adm x) (h : LocalSize e S 0 x) : W.Integral V x :=
  let ⟨_, k, l⟩ := h.exists_eq; (W.integral_of_abs e (a.congr (k.mono fun _ => .symm)) u.nonneg u.le l).congr k

theorem vanishes (a : Adm x) (h : LocalSize e S (-θ) x) : W.Vanishes V x :=
  let ⟨_, k, l⟩ := h.exists_eq; (W.vanishes_of_abs e (a.congr (k.mono fun _ => .symm)) u.nonneg u.le l).congr k

theorem weak (h : Entries (LocalSize e S (-θ)) a) : Entries (LocalSize e S 0) a := h.mono fun _ h => h.mono (by simpa using u.depth_pos.le)

end Under

namespace Frame
variable [Reductions L] (F : Frame W Q) (u : Under e S θ W V)

include u in
private theorem exists_loc : ∃ 𝒜 : Acts Q (LocalSize e S 0) (Red V), ∀ a b, Entries (LocalSize e S 0) a → Entries Adm b →
    (Entries (LocalSize e S (-θ)) fun i => b i - a i) → 𝒜.act a = (F.mod V).act b := by
  let M := ∀ i, Matrix (Fin (Q i)) (Fin (Q i)) Qbar
  choose! f adm near using fun (a : M) (h : Entries (LocalSize e S 0) a) => h.exists_lift (-θ)
  have loc {a : M} (h : Entries (LocalSize e S 0) a) : Entries (LocalSize e S 0) (f a) := by simpa using (u.weak (near a h)).add h
  have int {a : M} (h : Entries (LocalSize e S 0) a) : Entries (W.Integral V) (f a) := fun _ k => u.integral (adm a h k) (loc h k)
  have key (a b : M) (h : Entries (LocalSize e S 0) a) (k : Entries Adm b) (l : Entries (LocalSize e S (-θ)) fun i => b i - a i) :
      (F.mod V).act (f a) = (F.mod V).act b := by
    simpa only [Acts.op_block] using F.mod_congr (.block Q) (.block Q) (a' := b) u.toPosDiv (int h) fun _ m =>
      u.vanishes ((adm a h).sub k m) ((near a h).sub l (by simpa using m))
  refine ⟨⟨fun a => (F.mod V).act (f a), (key _ _ .one .one (by simp)).trans (Acts.act_one _), fun {a b} h k => ?_, fun {a b} h k => ?_, fun {a b} h k => ?_⟩, key⟩
  · exact key _ _ h (adm b (h.congr k)) ((near b (h.congr k)).congr (k.mono fun _ k => by rw [k]))
  · rw [← Acts.act_add _ (int h) (int k)]
    exact key _ _ (h.add k) ((adm a h).add (adm b k)) (by simpa only [sub_add_sub_comm] using (near a h).add (near b k))
  · have p := (Space.block Q).poly
    rw [← Acts.act_mul _ (int h) (int k)]
    refine key _ _ (h.mul k p) ((adm a h).mul (adm b k) p) ((Entries.add ((near a h).mul_of (loc k) p fun _ _ h k => ?_)
      (h.mul_of (near b k) p fun _ _ h k => ?_)).congr (by simp [mul_sub, sub_mul])) <;> simpa using h.mul k

def loc : Acts Q (LocalSize e S 0) (Red V) := Classical.choose (p := fun 𝒜 : Acts Q (LocalSize e S 0) (Red V) => ∀ a b, Entries (LocalSize e S 0) a → Entries Adm b →
  (Entries (LocalSize e S (-θ)) fun i => b i - a i) → 𝒜.act a = (F.mod V).act b) (by exact exists_loc F u)

theorem loc_act {a b} (h : Entries (LocalSize e S 0) a) (k : Entries Adm b) (l : Entries (LocalSize e S (-θ)) fun i => b i - a i) :
    (F.loc u).act a = (F.mod V).act b := (exists_loc F u).choose_spec a b h k l

variable [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] [∀ i, Fintype (ι'' i)] (A : Space Q ι κ) (B : Space Q ι' κ') (C : Space Q ι'' κ'')

private theorem spread {P R} [SumClosed P] [RingClosed R] (m : ∀ x y, R x → P y → P fun i => x i * y i) (h : Entries P a) (k k') :
    Entries P fun i => (B.mat i * a i * (A.mat i)ᵀ).submatrix (k', ·) (k, ·) :=
  (((Entries.of_zero_one fun _ _ _ => by simp [Space.mat, em']).mul_of h B.poly m).mul_of (.of_zero_one fun _ _ _ => by simp [Space.mat, em']) A.poly
    fun x y h (k : R y) => by simpa only [mul_comm] using m y x k h).submatrix ..

theorem loc_op (h : Entries (LocalSize e S 0) a) (k : Entries Adm a) : (F.loc u).op A B a = (F.mod V).op A B a := by
  unfold Acts.op Acts.blocks; congr 3; funext j' j
  exact F.loc_act u (spread A B (fun _ _ => RingClosed.mul) h ..) (spread A B (fun _ _ => RingClosed.mul) k ..) (by simp)

@[simp] theorem loc_sub : (F.loc u).sub A = (F.mod V).sub A := by
  classical
  ext; rw [Acts.mem_sub, Acts.mem_sub, F.loc_op u A A .one .one]

theorem loc_eq_zero (h : Entries (LocalSize e S (-θ)) a) : (F.loc u).op A B a = 0 := by
  rw [← (F.mod V).op_zero A B]; unfold Acts.op Acts.blocks; congr 3; funext j' j
  have := spread A B (R := LocalSize e S 0) (fun _ _ h k => by simpa using h.mul k) h j j'
  exact F.loc_act u (u.weak this) (by simp) (by simpa using this.neg)

variable {b : ∀ i, Matrix (ι'' i) (ι' i) Qbar} {c : ∀ i, Matrix (ι'' i) (ι i) Qbar} (ha : Entries (LocalSize e S 0) a) (hb : Entries (LocalSize e S 0) b)
  (eq : Entries (LocalSize e S (-θ)) fun i => c i - b i * a i)
include u ha hb eq

theorem mod_eq_comp (k : Entries Adm c) : (F.mod V).op A C c = ((F.loc u).op B C b).comp ((F.loc u).op A B a) := by
  have hc : Entries (LocalSize e S 0) c := by simpa using (u.weak eq).add (hb.mul ha B.poly)
  rw [← F.loc_op u A C hc k, Acts.op_comp _ A B C hb ha, ← sub_eq_zero, ← Acts.op_sub _ A C hc (hb.mul ha B.poly), F.loc_eq_zero u A C eq]

theorem range_mod_le (h : Entries Adm b) (k : Entries Adm c) : ((F.mod V).op A C c).range ≤ ((F.mod V).op B C b).range := by
  rw [F.mod_eq_comp u A B C ha hb eq k, F.loc_op u B C hb h, Lin.Map.range, Lin.Map.image_comp]; exact Lin.Map.image_mono _ le_top

theorem ker_mod_le (h : Entries Adm a) (k : Entries Adm c) : ((F.mod V).op A B a).ker ≤ ((F.mod V).op A C c).ker := by
  rw [F.mod_eq_comp u A B C ha hb eq k, F.loc_op u A B ha h]; intro; simp +contextual

end Frame
end RankTwoForms.Planes
