import Gln.Motives.AbelianVarieties.Shtukas.FixedLattice.Existence
open scoped FiniteCoverTheory.Flags

noncomputable section
set_option linter.unusedSectionVars false
namespace ShtukaTheory.Speed
open Filter Module Fibre Shtuka Real

variable {I : Index} {R O Q κ : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [AddCommGroup Q] [Module R Q]
  [Fintype κ] [DecidableEq κ]

namespace Isometric
variable {G G' G'' : Matrix κ κ ℤ}

theorem refl (G : Matrix κ κ ℤ) : Isometric G G := ⟨1, by simp, by simp⟩

theorem trans : Isometric G G' → Isometric G' G'' → Isometric G G''
  | ⟨P, a, e⟩, ⟨P', a', e'⟩ => ⟨P * P', by simp [a, a'], by simp only [e, e', Matrix.transpose_mul, mul_assoc]⟩

theorem symm : Isometric G G' → Isometric G' G
  | ⟨P, a, e⟩ => ⟨P⁻¹, by simpa, by
    rw [e, ← mul_assoc, ← mul_assoc, mul_assoc, ← Matrix.transpose_mul, P.nonsing_inv_mul a.isUnit]; simp⟩

end Isometric

variable {tr : O →ₗ[R] R} {d : I → O →ₗ[R] O} {x y : κ → I → O} {G G' : I → Matrix κ κ ℤ}

def bil (tr : O →ₗ[R] R) (d : O →ₗ[R] O) : O →ₗ[R] O →ₗ[R] R := (LinearMap.mul R O).compr₂ tr ∘ₗ d

theorem IsGram.bil (h : IsGram tr d x G) (j k) : I.Null R fun i => bil tr (d i) (x j i) (x k i) - G i j k := h.null j k

variable (R) in
def Comb (x : κ → I → O) (y : I → O) : Prop := ∃ (m : I → ℤ) (u : κ → I → ℤ), I.IntSize m 0 ∧
  (∀ k, I.Moderate fun i => u k i) ∧ I.Null R fun i => m i • y i - ∑ k, u k i • x k i

theorem IsGram.isometric (h : IsGram tr d y G) (h' : IsGram tr d x G') (c : ∀ j, Comb R x (y j)) :
    ∀ᶠ i in I.𝒰, Isometric (G i) (G' i) := by
  choose m u hm hu e using c
  have key (j k) : ∀ᶠ i in I.𝒰, m k i * (m j i * G i j k) - ∑ q, u k q i * ∑ p, u j p i * G' i p q = 0 := by
    refine int_of_null (R := R) ?_ ?_
    · push_cast
      exact ((hm k).int_sizeLE.moderate.mul ((hm j).int_sizeLE.moderate.mul (h.moderate j k))).sub
        (.sum fun q _ => (hu k q).mul (.sum fun p _ => (hu j p).mul (h'.moderate p q)))
    refine (((((e j).map fun i => (Speed.bil tr (d i)).flip (m k i • y k i)).add
      ((e k).map fun i => Speed.bil tr (d i) (∑ p, u j p i • x p i))).add
      (.sum (s := .univ) fun q _ => (Index.Null.sum (s := .univ) fun p _ => (h'.bil p q).zsmul (u j p)).zsmul (u k q))).sub
      (((h.bil j k).zsmul (m j)).zsmul (m k))).of_eq fun i => ?_
    simp only [map_sub, LinearMap.flip_apply, LinearMap.sub_apply, sub_add_sub_cancel]
    simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, smul_sub, Finset.sum_sub_distrib]
    simp only [zsmul_eq_mul]; push_cast; ring
  filter_upwards [eventually_all.2 fun j => eventually_all.2 (key j), eventually_all.2 fun j => (hm j).int_ne, h.det]
    with i e ne det
  let P : Matrix κ κ ℚ := .of fun j p => u j p i / m j i
  have k : (G i).map (↑) = P * (G' i).map (↑) * P.transpose := Matrix.ext fun j k => by
    have a : (m j i : ℚ) ≠ 0 := by simpa using ne j
    have b : (m k i : ℚ) ≠ 0 := by simpa using ne k
    have := sub_eq_zero.1 (e j k)
    qify at this
    refine mul_left_cancel₀ a (mul_left_cancel₀ b (this.trans ?_))
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by simp [P]; field_simp
  exact ⟨P, fun z => det (Int.cast_eq_zero (α := ℚ).1 (by rw [Int.cast_det, k]; simp [z])), k⟩

theorem exists_primitive {G : Matrix κ κ ℤ} (h : G.det = 0) :
    ∃ w : (κ → ℤ) × (κ → ℤ), ∑ j, w.2 j * w.1 j = 1 ∧ ∀ k, ∑ j, w.1 j * G j k = 0 := by
  obtain ⟨v, ne, e⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  obtain ⟨j, hj⟩ := Function.ne_iff.1 ne
  obtain ⟨w, a, b⟩ := Finset.extract_gcd v ⟨j, Finset.mem_univ j⟩
  obtain ⟨u, c⟩ := Finset.gcd_eq_sum_mul .univ w
  generalize Finset.univ.gcd v = m at a
  replace a j := a j (Finset.mem_univ j)
  refine ⟨(w, u), by simp only [← b, c, mul_comm], fun k => mul_left_cancel₀ (left_ne_zero_of_mul (a j ▸ hj)) ?_⟩
  simpa [Matrix.vecMul, dotProduct, a, Finset.mul_sum, mul_assoc, -mul_eq_zero] using congrFun e k

variable [StateTheory] [ElementFunctorNoiseTheory] [HeightAverageLaws] {W : HeightedPlaceSystem} [W.HasShtukas]

theorem gram {V : I → GalRep R O} {v} {g : I → O →ₗ[R] Q} {τ} (h : IsForm W V v g tr d) (fx : Fixed W V v g x τ) :
    ∃ (m : I → ℤ) (G : I → Matrix κ κ ℤ), I.IntSize m 0 ∧ IsGram tr d (fun j i => m i • x j i) G ∧
      ∀ j k, I.SizeLE (fun i => G i j k) (τ j + τ k) := by
  have := h.small.free; have := h.small.finite
  have one : ∀ i, 0 < (1 : I → ℝ) i := fun _ => one_pos
  obtain ⟨ω, ⟨σ, an⟩, t⟩ := ((frequently_anchored W h.small h.good h.frob).and_eventually
    (Z_tfae W h.small one h.good (standard_self one))).exists
  have l := (HeightedPlaceSystem.HasShtukas.zFacts (W := W) h.small).lattice 1 one (anchored_good an)
  have B := fx.basis (Δ := 1) an (Index.SizeLE.const 1)
  have vec (p : κ × κ) : (W.fibre I ω 1).Vec (fun _ => W.β R) (fun i => bil tr (d i) (x p.1 i) (x p.2 i)) (τ p.1 + τ p.2) := by
    refine ((Bdd.vec ((t _ _ _ (.head _) _ (.tail _ (.tail _ (.tail _ (.head _))))).1 ((B.spans 0).vec p.2))
      (((W.generic_finer _).bdd h.bdd).vec ((B.spans 0).vec p.1) l l) l (isLattice_β R)).of_eq ?_).mono (by simp)
    filter_upwards [h.conj, an.mem] with i e m
    rw [formAt_apply, e _ m, ← (V i).conj_map_mul m, (V i).tr_conj h.small.toIsTrace m]; rfl
  choose e u _ he hu null using fun p => vec_β_iff.1 (vec p)
  let m i := ∏ p, e p i
  have hm : I.IntSize m 0 := intSize_prod he _
  let c (p i) := m i * ∏ q ∈ Finset.univ.erase p, e q i
  let G (i) : Matrix κ κ ℤ := fun j k => c (j, k) i * u (j, k) i
  have sz (j k) : I.SizeLE (fun i => G i j k) (τ j + τ k) :=
    ((hm.int_mul (intSize_prod he _)).int_sizeLE.mul (hu (j, k))).cast (fun _ => (Int.cast_mul _ _).symm) (by simp)
  have N (j k) : I.Null R fun i => bil tr (d i) (m i • x j i) (m i • x k i) - G i j k :=
    ((null (j, k)).zsmul (c (j, k))).of_eq fun i => by
      have : (c (j, k) i * e (j, k) i : ℤ) = m i * m i := by simp [c, m, mul_assoc, Finset.prod_erase_mul]
      replace := congrArg (Int.cast (R := R)) this
      simp only [map_zsmul, LinearMap.smul_apply, G]
      simp only [zsmul_eq_mul, Int.cast_mul] at this ⊢
      linear_combination bil tr (d i) (x j i) (x k i) * this
  refine ⟨m, G, hm, ⟨fun j k => (sz j k).moderate, Ultrafilter.eventually_not.2 fun z => ?_, N⟩, sz⟩
  obtain ⟨w, hw⟩ := I.skolem (α := fun _ => (κ → ℤ) × (κ → ℤ)) (z.mono fun _ => exists_primitive)
  obtain ⟨n, _, co, hn, -, ec⟩ := B.inverse
  let y i := ∑ j, (w i).1 j • m i • x j i
  have yx (k) : I.Null R fun i => bil tr (d i) (y i) (x k i) :=
    .of_zsmul ((Index.Null.sum (s := .univ) fun j _ => (N j k).zsmul fun i => (w i).1 j).congr (hw.mono fun i e => by
      have : ∑ j, (w i).1 j • (G i j k : R) = 0 := by simpa using congrArg (Int.cast (R := R)) (e.2 k)
      rw [← map_zsmul (bil tr (d i) (y i))]
      simp only [smul_sub, Finset.sum_sub_distrib, this, sub_zero, y, map_sum, LinearMap.sum_apply,
        map_zsmul (bil tr (d i)), LinearMap.smul_apply])) hm
  have ny := h.nondeg y (fun i => by simp only [y, map_sum, map_zsmul, fx.mem]; simp) fun z hz =>
    .of_zsmul ((Index.Null.sum (s := .univ) fun k _ => (yx k).smul fun i => co k i ((V i).conj (σ i) (z i))).congr (by
      filter_upwards [ec, hz, an.mem] with i e hz m
      have := congrArg (bil tr (d i) (y i) ∘ₗ (V i).conj (σ i)⁻¹) (e.1 ((V i).conj (σ i) (z i))
        (by rwa [LinearMap.comp_apply, (V i).conj_inv_conj m]))
      simpa only [map_sum, map_smul, map_zsmul, LinearMap.comp_apply, (V i).conj_inv_conj m] using! this)) hn
  have nw (j) : I.Null R fun i => ((w i).1 j : R) :=
    .of_zsmul ((ny.map fun i => co j i ∘ₗ (V i).conj (σ i)).congr (ec.mono fun i e => by
      simp only [y, map_sum, map_zsmul, LinearMap.comp_apply]
      rw [Fintype.sum_eq_single j fun k ne => by rw [(e.2 j).2 k ne]; simp, (e.2 j).1]
      simp only [zsmul_eq_mul, Int.cast_mul]; ring)) (hm.int_mul hn)
  exact not_null (R := R) (Index.intSize_const (I := I) one_ne_zero) ((Index.Null.sum (s := .univ) fun j _ =>
    (nw j).zsmul fun i => (w i).2 j).congr (hw.mono fun i e => by rw [← e.1]; simp))

theorem large_units {A : Type} (p : A → ℕ) {P : A → ℕ → Prop} (h : ∀ (I : Index) (a : I → A) (u : I → ℕ), (∀ i, I.U i = u i) →
    (∀ i, log (p (a i)) ≤ u i) → I.SizeLE (fun i => p (a i)) 1 → ∀ᶠ i in I.𝒰, P (a i) (u i)) :
    ∀ᶠ u : ℕ in atTop, ∀ a, log (p a) ≤ u → P a u := by
  rw [eventually_atTop]
  by_contra! k
  choose u le a lg np using fun n => k (n + 1)
  let I : Index := ⟨ℕ, .of atTop, fun n => u n, fun n => by exact_mod_cast le_add_self.trans (le n),
    (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono le (tendsto_add_atTop_nat 1))).mono_left (Ultrafilter.of_le _)⟩
  obtain ⟨n, k⟩ := (h I a u (fun _ => rfl) lg ((Index.SizeLE.exp 1).of_le (.of_forall fun n => by
    rw [Nat.abs_cast, one_mul]; exact (le_exp_log _).trans (exp_le_exp.2 (lg n))))).exists
  exact np n k

theorem exists_best {α : Type*} [Nonempty α] {P : ℕ → α → Prop} (h : ∀ x, Antitone (P · x)) (u : ℕ) :
    ∃ x, ∀ k ≤ u, (∃ y, P k y) → P k x := by
  induction u with
  | zero => exact ⟨Classical.epsilon (P 0), fun k le e => by obtain rfl := Nat.le_zero.1 le; exact Classical.epsilon_spec e⟩
  | succ u ih =>
    by_cases c : ∃ y, P (u + 1) y
    · exact c.imp fun y p k le _ => h y le p
    · exact ih.imp fun x p k le e => p k (Nat.le_of_lt_succ (le.lt_of_ne fun z => c (z ▸ e))) e

variable (W) in
def moves (Y : W.Boxes R O) (ω : W.Place) (z : O) (n t t' : ℕ) (Δ : ℝ) : ℝ :=
  dist ((W.red ω Δ).flag (W.move (shear (Res.map n (.toSpanSingleton R O z))) (W.oplus (W.β R n t) (Y n t'))))
    ((W.red ω Δ).flag (W.oplus (W.β R n t) (Y n t')))

theorem vec_iff {Y : I → W.Boxes R O} {ω : I → W.Place} {z : I → O} {a : ℝ} : (W.fibre I ω 0).Vec Y z a ↔
    ∀ n t t' : I → ℕ, I.Modulus n → t ≤ n → t' ≤ n → I.SizeLE (fun i => (Adic.L R : ℝ) ^ t i / (Adic.L R : ℝ) ^ t' i) (-a) →
      ∀ ε > 0, ∀ᶠ i in I.𝒰, moves W (Y i) (ω i) (z i) (n i) (t i) (t' i) 0 ≤ ε * √(I.U i) := by
  refine forall₃_congr fun n t t' => forall₄_congr fun _ _ _ _ => forall₂_congr fun ε _ => ?_
  change (∀ᶠ c in nhdsWithin (0 : ℝ) (.Ioi 0), ∀ᶠ i in I.𝒰, moves W (Y i) (ω i) (z i) (n i) (t i) (t' i) (c * 0) ≤ _) ↔ _
  simp only [mul_zero, eventually_const]

variable (W) in
def Almost (Y : W.Boxes R O) (ω : W.Place) (C U : ℝ) (k : ℕ) (z : O) : Prop := ∀ n t t' : ℕ, n ≤ k * U → t ≤ n → t' ≤ n →
  |(Adic.L R : ℝ) ^ t / (Adic.L R : ℝ) ^ t'| ≤ exp (-C * U) → moves W Y ω z n t t' 0 ≤ 1 / (k + 1) * √U

theorem almost_of_vec {Y : I → W.Boxes R O} {ω : I → W.Place} {z : I → O} {C : ℝ} (h : (W.fibre I ω 0).Vec Y z C) (k : ℕ) :
    ∀ᶠ i in I.𝒰, Almost W (Y i) (ω i) C (I.U i) k (z i) := by
  refine I.uniform (α := fun _ => ℕ) fun n => I.uniform (α := fun _ => ℕ) fun t => I.uniform (α := fun _ => ℕ) fun t' => ?_
  simp only [Ultrafilter.eventually_imp]
  intro a b c e
  filter_upwards [b, c, vec_iff.1 h n (t ⊓ n) (t' ⊓ n) ⟨k, a⟩ inf_le_right inf_le_right ((Index.SizeLE.exp _).of_le
    (by filter_upwards [b, c, e] with i b c e; simpa only [Pi.inf_apply, min_eq_left b, min_eq_left c] using e))
    (1 / (k + 1)) (by positivity)] with i b c e
  simpa only [Pi.inf_apply, min_eq_left b, min_eq_left c] using e

theorem vec_of_almost {Y : I → W.Boxes R O} {ω : I → W.Place} {z : I → O} {C : ℝ} {u : I → ℝ} (C0 : 0 ≤ C)
    (hu : ∀ᶠ i in I.𝒰, I.U i ≤ u i ∧ u i ≤ 4 * I.U i) (h : ∀ k, ∀ᶠ i in I.𝒰, Almost W (Y i) (ω i) C (u i) k (z i)) :
    (W.fibre I ω 0).Vec Y z (4 * C + 1) := vec_iff.2 fun n t t' ⟨c, a⟩ b b' e ε pos => by
  obtain ⟨k, kc, kε⟩ := ((tendsto_natCast_atTop_atTop.eventually_ge_atTop c).and
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const (half_pos pos))).exists
  filter_upwards [h k, hu, a, e (-(4 * C)) (by linarith)] with i h ⟨lo, hi⟩ a e
  have := I.U_pos i
  refine (h _ _ _ (a.trans (by gcongr)) (b i) (b' i) (e.trans (exp_le_exp.2 (by nlinarith)))).trans ?_
  calc _ ≤ ε / 2 * √(2 ^ 2 * I.U i) := by gcongr; linarith
    _ = _ := by rw [sqrt_mul (by norm_num), sqrt_sq two_pos.le]; ring

theorem form {A : Type} (V : A → GalRep R O) (v : A → AlgebraicPrime) (g : A → O →ₗ[R] Q) (tr : O →ₗ[R] R) (d : A → O →ₗ[R] O) (C : ℝ)
    (h : ∀ (I : Index) (a : I → A), I.SizeLE (fun i => (v (a i)).p) 1 → IsForm W (V ∘ a) (v ∘ a) (g ∘ a) tr (d ∘ a) ∧
      ∃ (x : κ → I → O) (τ : κ → ℝ), Fixed W (V ∘ a) (v ∘ a) (g ∘ a) x τ ∧ ∑ j, τ j ≤ C) :
    ∃ G₀ : A → Matrix κ κ ℤ, ∀ (I : Index) (a : I → A) (σ ω Δ) (y : κ → I → O) (G), I.SizeLE (fun i => (v (a i)).p) 1 →
      Anchored W (V ∘ a) (v ∘ a) σ ω → I.Negligible Δ → (∀ j, I.Null R fun i => g (a i) (y j i)) →
      (∀ j, ∃ b, (W.fibre I ω Δ).Vec (Z W (V ∘ a) 1) (fun i => (V (a i)).conj (σ i) (y j i)) b) →
      IsGram tr (d ∘ a) y G → ∀ᶠ i in I.𝒰, Isometric (G i) (G₀ (a i)) := by
  let Gram (I : Index) (a : I → A) (G : I → Matrix κ κ ℤ) := ∃ (σ ω Δ : _) (y : κ → I → O), Anchored W (V ∘ a) (v ∘ a) σ ω ∧
    I.Negligible Δ ∧ (∀ j, I.Null R fun i => g (a i) (y j i)) ∧
    (∀ j, ∃ b, (W.fibre I ω Δ).Vec (Z W (V ∘ a) 1) (fun i => (V (a i)).conj (σ i) (y j i)) b) ∧ IsGram tr (d ∘ a) y G
  have uniq {I : Index} {a : I → A} {G G'} (hp : I.SizeLE (fun i => (v (a i)).p) 1) (k : Gram I a G) (k' : Gram I a G') :
      ∀ᶠ i in I.𝒰, Isometric (G i) (G' i) := by
    obtain ⟨f, x, τ, fx, -⟩ := h I a hp
    obtain ⟨m, G₀, hm, gr, -⟩ := gram f fx
    suffices ∀ G, Gram I a G → ∀ᶠ i in I.𝒰, Isometric (G i) (G₀ i) from
      ((this _ k).and (this _ k')).mono fun _ e => e.1.trans e.2.symm
    rintro G ⟨σ, ω, Δ, y, an, hΔ, z, vec, gy⟩
    refine gy.isometric gr fun j => ?_
    obtain ⟨b, vec⟩ := vec j
    obtain ⟨e, u, -, he, hu, k⟩ := (fx.basis an hΔ).coords ((z j).congr (an.mem.mono fun i m =>
      congrArg (g (a i)) ((V (a i)).conj_inv_conj m _).symm)) vec
    refine ⟨_, u, add_zero (0 : ℝ) ▸ hm.int_mul he, fun k => (hu k).moderate,
      ((k.map fun i => (V (a i)).conj (σ i)⁻¹).zsmul m).congr (an.mem.mono fun i s => ?_)⟩
    simp only [map_sub, map_sum, map_zsmul, Function.comp, (V (a i)).conj_inv_conj s, smul_sub, Finset.smul_sum, smul_smul,
      mul_comm]
  have this (a) : ∃ σ ∈ (V a).G, ∃ ω, W.pri ω = σ • v a := by
    obtain ⟨u, k, le⟩ := ((large_units (fun a => (v a).p) (P := fun a _ => ∃ σ ∈ (V a).G, ∃ ω, W.pri ω = σ • v a)
      fun I a _ _ _ hp =>
        have f := (h I a hp).1
        let ⟨_, _, an⟩ := (frequently_anchored W f.small f.good f.frob).exists
        (an.mem.and an.pri).mono fun _ e => ⟨_, e.1, _, e.2⟩).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop (log (v a).p))).exists
    exact k a le
  choose σ hσ ω hω using this
  have an {I : Index} {a : I → A} (hp : I.SizeLE (fun i => (v (a i)).p) 1) : Anchored W (V ∘ a) (v ∘ a) (σ ∘ a) (ω ∘ a) :=
    ⟨(h I a hp).1.good, (h I a hp).1.frob, .of_forall fun _ => hσ _, .of_forall fun _ => hω _⟩
  let Cand (a : A) (U : ℝ) (k : ℕ) (c : (κ → O) × Matrix κ κ ℤ) := (∀ j, g a (c.1 j) = 0) ∧ c.2.det ≠ 0 ∧
    (∀ p q, |(c.2 p q : ℝ)| ≤ exp ((2 * |C| + 1) * U)) ∧
    (∀ p q (n : ℕ), n ≤ k * U → tr (d a (c.1 p) * c.1 q) - c.2 p q ∈ mults R R n) ∧
    ∀ j, Almost W ((V a).shtuka W 1) (ω a) |C| U k ((V a).conj (σ a) (c.1 j))
  choose best hb using fun a (u : ℕ) => exists_best (P := fun k c => ∀ j ≤ k, Cand a u j c)
    (fun _ _ _ le p j l => p j (l.trans le)) u
  have good (k) : ∀ᶠ u : ℕ in atTop, ∀ a, log (v a).p ≤ u → Cand a u k (best a u) := large_units _ fun I a u e _ hp => by
    obtain ⟨f, x, τ, fx, le⟩ := h I a hp
    obtain ⟨m, G, hm, gr, sz⟩ := gram f fx
    replace le (j) : τ j ≤ |C| :=
      ((Finset.single_le_sum (fun j _ => fx.nonneg j) (Finset.mem_univ j)).trans le).trans (le_abs_self _)
    have this (k) : ∀ᶠ i in I.𝒰, Cand (a i) (I.U i) k (fun j => m i • x j i, G i) := by
      have := f.small.free; have := f.small.finite
      refine .and (.of_forall fun i j => (map_zsmul ..).trans (smul_eq_zero_of_right _ (fx.mem j i))) (gr.det.and (.and ?_ (.and ?_ ?_)))
      · exact eventually_all.2 fun p => eventually_all.2 fun q => sz p q _ (by linarith [le p, le q])
      · exact eventually_all.2 fun p => eventually_all.2 fun q => I.uniform_on (α := fun _ => ℕ) fun n b => gr.null p q n ⟨k, b⟩
      · exact eventually_all.2 fun j => almost_of_vec (ω := ω ∘ a) (Y := Z W (V ∘ a) 1)
          (((((fx.basis (Δ := 0) (an hp) (Index.SizeLE.zero 0)).spans 0).vec j).zsmul
          ((HeightedPlaceSystem.HasShtukas.zFacts f.small).lattice 0 (fun _ => one_pos) (anchored_good (an hp))) hm.int_sizeLE).cast
          (fun _ => (map_zsmul ..).symm) (by simpa using le j)) k
    filter_upwards [(Set.finite_Iic k).eventually_all.2 fun j _ => this j, I.eventually_ge k] with i c le
    rw [e] at c le
    exact hb _ _ k (by exact_mod_cast le) ⟨_, c⟩ k le_rfl
  have key {I : Index} {a : I → A} (hp : I.SizeLE (fun i => (v (a i)).p) 1) (u : I → ℕ) (lg : ∀ i, log (v (a i)).p ≤ u i)
      (hu : ∀ᶠ i in I.𝒰, I.U i ≤ u i ∧ u i ≤ 4 * I.U i) : Gram I a fun i => (best (a i) (u i)).2 := by
    have c (k) : ∀ᶠ i in I.𝒰, Cand (a i) (u i) k (best (a i) (u i)) := ((tendsto_natCast_atTop_iff.1
      (tendsto_atTop_mono' _ (hu.mono fun _ => And.left) I.tendsto)).eventually (good k)).mono fun i e => e _ (lg i)
    refine ⟨_, _, 0, fun j i => (best (a i) (u i)).1 j, an hp, Index.SizeLE.zero 0,
      fun j => Index.Null.zero.congr ((c 0).mono fun _ e => (e.1 j).symm),
      fun j => ⟨_, vec_of_almost (abs_nonneg C) hu fun k => (c k).mono fun _ e => e.2.2.2.2 j⟩,
      fun p q => (Index.SizeLE.exp ((2 * |C| + 1) * 4)).moderate.of_le ?_, (c 0).mono fun _ e => e.2.1, fun p q n ⟨k, b⟩ => ?_⟩
    · filter_upwards [c 0, hu] with i c hu using (c.2.2.1 p q).trans (by rw [mul_assoc]; gcongr; exact hu.2)
    · filter_upwards [c ⌈k⌉₊, hu, b] with i c hu b
      exact c.2.2.2.1 p q _ (b.trans (mul_le_mul (Nat.le_ceil k) hu.1 (I.U_nonneg i) (by positivity)))
  obtain ⟨u₀, step⟩ := eventually_atTop.1 <| large_units (fun a => (v a).p)
    (P := fun a u => Isometric (best a (u + 1)).2 (best a u).2) fun I a u e lg hp => uniq hp
      (key hp (fun i => u i + 1) (fun i => (lg i).trans (by simp)) (.of_forall fun i => by
        push_cast; constructor <;> linarith [e i, I.one_le i]))
      (key hp u lg (.of_forall fun i => by constructor <;> linarith [e i, I.one_le i]))
  refine ⟨fun a => (best a (max u₀ ⌈log (v a).p⌉₊)).2, fun I a σ ω Δ y G hp an hΔ z vec gy => ?_⟩
  filter_upwards [I.eventually_ge u₀, uniq hp ⟨σ, ω, Δ, y, an, hΔ, z, vec, gy⟩
    (key hp (fun i => ⌈max (I.U i) (log (v (a i)).p)⌉₊) (fun _ => (le_max_right _ _).trans (Nat.le_ceil _))
    (((hp 2 one_lt_two).and an.prime).mono fun i e => ⟨(le_max_left _ _).trans (Nat.le_ceil _), by
      have := I.one_le i
      have l : log (v (a i)).p ≤ 2 * I.U i := (log_le_iff_le_exp (Nat.cast_pos.2 e.2.pos)).2 ((le_abs_self _).trans e.1)
      linarith [Nat.ceil_lt_add_one (le_max_of_le_left (c := log (v (a i)).p) (I.U_nonneg i)),
        max_le (show I.U i ≤ 2 * I.U i by linarith) l]⟩))] with i le e
  refine e.trans (Nat.le_induction (P := fun u _ => Isometric (best (a i) u).2 _) (.refl _)
    (fun u l ih => (step u (le_of_max_le_left l) _ (Nat.ceil_le.1 (le_of_max_le_right l))).trans ih) _
    (max_le (Nat.cast_le (α := ℝ).1 ((le_max_of_le_left le).trans (Nat.le_ceil _))) (Nat.ceil_mono (le_max_right _ _))))

end ShtukaTheory.Speed
