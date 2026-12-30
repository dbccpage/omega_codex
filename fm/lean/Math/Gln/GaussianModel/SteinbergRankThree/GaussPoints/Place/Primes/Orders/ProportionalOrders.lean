import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Primes.Orders.Comparison
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Twists.Sheaves

noncomputable section
namespace SteinbergRankThree.Gauss.Primes
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Sheaf Lin.Sub Maass Maass.Remote Topology MeasureTheory
open Constants.Twists (fibre_product on_image)
open Set (Ioi univ)

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {v v' : L.Place} {a b a' b' : ℝ} {I I' H H' : L.Sheaf Unit}

theorem tail_mul_mem (h : Sheaf.Apart I H) (v) (p : 0 ≤ a) (q : 0 ≤ b) :
    tail (I * H) v (a + b) ∈ Set.Icc (tail I v a + tail H v b - 1) (tail I v a + tail H v b) := by
  rw [tail.eq_1 (I * H), law_mul h, Measure.conv, map_measureReal_apply (by fun_prop) measurableSet_Ioi, ENNReal.ofReal_add p q]; constructor
  · refine le_trans ?_ (measureReal_mono (s₁ := Ioi (.ofReal a) ×ˢ Ioi (.ofReal b)) fun e m => by exact ENNReal.add_lt_add m.1 m.2)
    rw [measureReal_prod_prod]; change _ ≤ tail I v a * tail H v b
    nlinarith [show tail I v a ≤ 1 from measureReal_le_one, show tail H v b ≤ 1 from measureReal_le_one]
  · refine (measureReal_mono (s₂ := Ioi (.ofReal a) ×ˢ univ ∪ univ ×ˢ Ioi (.ofReal b)) fun e m => by simpa using lt_or_lt_of_add_lt_add m).trans ?_
    exact (measureReal_union_le ..).trans (by simp [tail])

variable (v v') in
structure Matched where
  F : SubField L
  σ : PartialFieldEmb F L
  σ' : PartialFieldEmb F L
  rk_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X} : F X → rk ((val v (σ X)).map f) = rk ((val v' (σ' X)).map f)

namespace Matched
variable (M : Matched v v')

abbrev symm : Matched v' v := ⟨M.F, M.σ', M.σ, fun f _ m => (M.rk_map f m).symm⟩

def Same (F F' : L.Sheaf ι) : Prop := ∃ (κ : Type) (_ : Finite κ) (X : L.Sub κ) (f : Mat κ ι),
  M.F X ∧ Bdl (M.σ X) ∧ Bdl (M.σ' X) ∧ (sheaf (M.σ X)).map f = F ∧ (sheaf (M.σ' X)).map f = F'

def Crosses (a b : ℝ) : Prop := 0 ≤ a ∧ 0 ≤ b ∧ ∀ ε > 0, ∃ I I' : L.Sheaf Unit, M.Same I I' ∧ 1 - ε ≤ tail I v a ∧ tail I' v' b ≤ ε

variable {M}

namespace Same
variable {F F' G G' : L.Sheaf ι}

protected theorem top : M.Same (⊤ : L.Sheaf ι) ⊤ := ⟨ι, ‹_›, ⊤, 1, M.F.top, by simp [Bdl.top]⟩

protected theorem map (g : Mat ι κ) : M.Same F F' → M.Same (F.map g) (F'.map g) :=
  fun ⟨_, _, X, f, m, b, b', e, e'⟩ => ⟨_, _, X, g.comp f, m, b, b', by rw [← e, Lin.Sub.map_map], by rw [← e', Lin.Sub.map_map]⟩

theorem fibre (g : Mat ι κ) {G G'} : M.Same F F' → M.Same G G' → M.Same (F ⊓ comap g G) (F' ⊓ comap g G') := by
  rintro ⟨_, _, X, f, m, x, x', rfl, rfl⟩ ⟨_, _, Y, f', n, y, y', rfl, rfl⟩
  have e (j : PartialFieldEmb M.F L) (k : Mat _ κ) : j (X.prod Y ⊓ ker k) = (j X).prod (j Y) ⊓ ker k := by
    rw [j.map_inf (by in_class) (by in_class), j.map_prod m n, j.map_comap _ M.F.bot, j.map_bot]
  refine ⟨_, inferInstance, X.prod Y ⊓ ker (f'.comp .snd - (g.comp f).comp .fst), f.comp .fst, by in_class, ?_⟩
  rw [e, e]; exact ⟨by in_class, by in_class, fibre_product x y .., fibre_product x' y' ..⟩

protected theorem inf (h : M.Same F F') (h' : M.Same G G') : M.Same (F ⊓ G) (F' ⊓ G') := by simpa using h.fibre 1 h'

protected theorem comap (g : Mat κ ι) (h : M.Same F F') : M.Same (F.comap g) (F'.comap g) := by simpa using Same.top.fibre g h

protected theorem sup (h : M.Same F F') (h' : M.Same G G') : M.Same (F ⊔ G) (F' ⊔ G') := by
  simp only [Lin.Sub.sup_eq_map]; exact ((h.comap _).inf (h'.comap _)).map _

theorem exists_mul : M.Same I I' → M.Same H H' → ∃ g, Sheaf.Apart I (move g H) ∧ Sheaf.Apart I' (move g H') ∧
    M.Same (move g H) (move g H') ∧ M.Same (I * move g H) (I' * move g H') := by
  rintro ⟨_, _, X, f, m, x, x', rfl, rfl⟩ ⟨_, _, Y, f', n, y, y', rfl, rfl⟩
  obtain ⟨g, i⟩ := exists_indep X Y
  have n' : M.F (perm g Y) := M.F.perm_mem g n
  replace y := M.σ.map_perm g n ▸ Invariant.bdl_perm g y
  replace y' := M.σ'.map_perm g n ▸ Invariant.bdl_perm g y'
  replace i (j : PartialFieldEmb M.F L) : Indep (j X) (j (perm g Y)) := i.imp fun _ => And.imp (on_image m) (on_image n')
  have a := apart_sheaf (i M.σ); have a' := apart_sheaf (i M.σ')
  use g
  rw [Hom.map_map, Hom.map_map, move_sheaf, move_sheaf, ← M.σ.map_perm g n, ← M.σ'.map_perm g n]
  refine ⟨by apart, by apart, ⟨_, _, _, _, n', y, y', rfl, rfl⟩, Same.comap _ ?_⟩
  rw [map_product_map f f' a, map_product_map f f' a', sheaf_product_sheaf (i _) x y, sheaf_product_sheaf (i _) x' y', ← M.σ.map_tens m n', ← M.σ'.map_tens m n']
  exact ⟨_, _, _, _, M.F.tens m n', M.σ.map_tens m n' ▸ Bdl.tens x y, M.σ'.map_tens m n' ▸ Bdl.tens x' y', rfl, rfl⟩

end Same

theorem exists_amplifier {x y ε : ℝ} (p : 0 ≤ y) (l : y < x) (u : x ≤ 1) (e : 0 < ε) : ∃ n m : ℕ, (1 - x ^ n) ^ m ≤ ε ∧ 1 - (1 - y ^ n) ^ m ≤ ε := by
  have q := p.trans_lt l
  obtain ⟨n, h⟩ := exists_pow_lt_of_lt_one (x := ε / (ε⁻¹ + 1)) (by positivity) ((div_lt_one q).2 l)
  have X : x ^ n ≤ 1 := pow_le_one₀ q.le u; have Y : y ^ n ≤ 1 := pow_le_one₀ p (l.le.trans u); have Q := pow_pos q n
  rw [div_pow, div_lt_div_iff₀ Q (by positivity)] at h
  have lo := (div_le_iff₀ Q).1 (Nat.le_ceil (ε⁻¹ / x ^ n))
  have hi := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (a := ε⁻¹ / x ^ n) (by positivity)) Q
  rw [add_mul, div_mul_cancel₀ _ Q.ne'] at hi
  generalize ⌈ε⁻¹ / x ^ n⌉₊ = m at lo hi; refine ⟨n, m, ?_, ?_⟩
  · calc _ ≤ Real.exp (-x ^ n) ^ m := pow_le_pow_left₀ (sub_nonneg.2 X) (Real.one_sub_le_exp_neg _) m
      _ ≤ ε := by rw [← Real.exp_nat_mul, mul_neg, Real.exp_neg]; exact inv_le_of_inv_le₀ e (by linarith [Real.add_one_le_exp (m * x ^ n)])
  · have : m * y ^ n ≤ ε := le_of_mul_le_mul_right (by nlinarith [pow_nonneg p n]) Q
    linarith [one_add_mul_sub_le_pow (a := 1 - y ^ n) (by linarith) m]

namespace Crosses

theorem of_lt (p : 0 ≤ a) (q : 0 ≤ b) {f : Mat ι Unit} {X} (m : M.F X) (x : Bdl (M.σ X)) (x' : Bdl (M.σ' X))
    (l : rkAt v a f (M.σ X) < rkAt v' b f (M.σ' X)) : M.Crosses a b := by
  let T (x y : ℝ) := ∃ I I' : L.Sheaf Unit, M.Same I I' ∧ tail I v a = x ∧ tail I' v' b = y
  have step {x y x' y'} : T x y → T x' y' → T (x * x') (y * y') ∧ T (1 - (1 - x) * (1 - x')) (1 - (1 - y) * (1 - y')) := by
    rintro ⟨I, I', h, rfl, rfl⟩ ⟨H, H', k, rfl, rfl⟩
    obtain ⟨g, i, i', k, -⟩ := h.exists_mul k
    exact ⟨⟨_, _, h.sup k, by simp [tail_sup i, tail_sup i']⟩, _, _, h.inf k, by simp [tail_inf i, tail_inf i']⟩
  have pow {x y} (h : T x y) (n : ℕ) : T (x ^ n) (y ^ n) ∧ T (1 - (1 - x) ^ n) (1 - (1 - y) ^ n) := by
    induction n with
    | zero => exact ⟨⟨_, _, Same.top.map (0 : Mat Unit Unit), by simp⟩, _, _, .top, by simp⟩
    | succ n ih => exact ⟨(step ih.1 h).1, by simpa [pow_succ] using (step ih.2 h).2⟩
  rw [rkAt_eq _ _ _ x, rkAt_eq _ _ _ x', sub_lt_sub_iff_left] at l
  refine ⟨p, q, fun ε e => ?_⟩
  obtain ⟨n, k, lo, hi⟩ := exists_amplifier measureReal_nonneg l measureReal_le_one e
  obtain ⟨I, I', h, s, t⟩ := (pow (pow ⟨_, _, ⟨_, _, X, f, m, x, x', rfl, rfl⟩, rfl, rfl⟩ n).1 k).2
  exact ⟨I, I', h, by linarith, t.trans_le hi⟩

theorem add (h : M.Crosses a b) (k : M.Crosses a' b') : M.Crosses (a + a') (b + b') := ⟨add_nonneg h.1 k.1, add_nonneg h.2.1 k.2.1, fun ε e => by
  obtain ⟨I, I', s, x, x'⟩ := h.2.2 _ (half_pos e); obtain ⟨H, H', t, y, y'⟩ := k.2.2 _ (half_pos e)
  obtain ⟨g, i, i', -, m⟩ := s.exists_mul t
  have z := (tail_mul_mem i v h.1 k.1).1; have z' := (tail_mul_mem i' v' h.2.1 k.2.1).2; rw [tail_move] at z z'
  exact ⟨_, _, m, by linarith, by linarith⟩⟩

theorem mono (h : M.Crosses a b) (p : 0 ≤ a') (l : a' ≤ a) (u : b ≤ b') : M.Crosses a' b' := ⟨p, h.2.1.trans u, fun ε e =>
  let ⟨I, I', s, x, x'⟩ := h.2.2 ε e; ⟨I, I', s, x.trans (antitone_tail _ _ l), (antitone_tail _ _ u).trans x'⟩⟩

theorem nsmul (h : M.Crosses a b) (n : ℕ) : M.Crosses ((n + 1) * a) ((n + 1) * b) := by
  induction n with
  | zero => simpa
  | succ n ih => simpa [add_mul] using ih.add h

theorem scale (h : M.Crosses a b) (p : 0 < a) (q : 0 ≤ a') : M.Crosses a' ((a' / a + 1) * b) :=
  (h.nsmul ⌊a' / a⌋₊).mono q ((div_le_iff₀ p).1 (Nat.lt_floor_add_one _).le) (by have := h.2.1; gcongr; exact Nat.floor_le (by positivity))

variable [HasCopies L]

theorem le (h : M.Crosses a b) (f : Mat ι κ) {X} (m : M.F X) : rkAt v a f (M.σ X) ≤ rkAt v' b f (M.σ' X) := by
  refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun ε => rkAt v' b f (M.σ' X) + 2 * Nat.card κ * ε)
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) (eventually_nhdsWithin_of_forall fun ε e => ?_)
  obtain ⟨_, _, ⟨μ, _, Y, g, n, y, y', rfl, rfl⟩, x, x'⟩ := h.2.2 ε e
  let k : Mat _ κ := (repeated κ g).comp .snd - f.comp .fst
  have G : M.F (X.prod (Y.right κ) ⊓ ker k) := by in_class
  have cmp (j : PartialFieldEmb M.F L) (v) {a} (p : 0 ≤ a) := rkAt_le_of_rel (v := v) (f := f) (g := repeated κ g) (X := j X) (Y := (j Y).right κ) p
    (j (X.prod (Y.right κ) ⊓ ker k)) (by
      rw [j.map_inf (by in_class) (by in_class), j.map_prod m (by in_class), j.map_comap _ M.F.bot, j.map_bot, j.map_right n]
      simp +contextual [Lin.Sub.Rel, k, sub_eq_zero])
  have s := (cmp M.σ v h.1).1; have t := (cmp M.σ' v' h.2.1).2
  rw [rkAt_repeated, rkAt_eq _ _ _ y, M.σ.rk_eq m] at s; rw [rkAt_repeated, rkAt_eq _ _ _ y', rk_right, M.σ'.rk_eq n, ← M.rk_map _ G] at t
  have r := rk_exact k (X.prod (Y.right κ)); rw [← M.σ.rk_eq G, ← (val v).rk_eq, rk_prod, rk_right] at r
  generalize val v (M.σ (X.prod (Y.right κ) ⊓ ker k)) = V at s t r
  have w := rk_mono (show V ≤ (V.map .fst).prod (V.map .snd) from le_inf (map_le_iff.1 le_rfl) (map_le_iff.1 le_rfl)); rw [rk_prod] at w
  simp only [Nat.card_unique, Nat.cast_one] at s t
  nlinarith [rk_le_card ((X.prod (Y.right κ)).map k), (Nat.card κ).cast_nonneg (α := ℝ)]

theorem mul_le (h : M.Crosses a b) (k : M.symm.Crosses b' a') : a * b' ≤ a' * b := le_of_not_gt fun l => by
  have z := (mul_nonneg k.2.1 h.2.1).trans_lt l
  have p := pos_of_mul_pos_left z k.1; have q := pos_of_mul_pos_right z h.1
  have ⟨_, _⟩ := And.intro k.2.1 h.2.1; have d := sub_pos.2 l
  obtain ⟨T, t, e⟩ : ∃ T ≥ 0, T * (a * b' - a' * b) = a * a' * (b + b') := ⟨_, by positivity, div_mul_cancel₀ _ d.ne'⟩
  replace h := h.scale p t
  replace k := (k.scale q h.2.1).mono (b' := T) h.2.1 le_rfl (by field_simp; linarith)
  obtain ⟨_, _, ⟨μ, _, Y, g, n, y, y', rfl, rfl⟩, x, x'⟩ := h.2.2 (1 / 3) (by norm_num)
  have := k.le g n; rw [rkAt_eq _ _ _ y, rkAt_eq _ _ _ y'] at this; linarith

end Crosses
end Matched
end SteinbergRankThree.Gauss.Primes
