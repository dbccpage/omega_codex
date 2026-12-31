import Gln.GaussianModel.SteinbergForms.Canonical.Forms.NearlyIntegralRing

noncomputable section
namespace SteinbergForms.Canonical.Forms
open GaussianFoundations RankTwoForms Filter Topology Filling Filling.FilledFibreForms
open ValuedField hiding Lies Apart vol
open GaussianFoundations.Laurent (Lies lies_pi)
open SteinbergRankThree (Bop)

variable {m : ℕ} {S : Set Site}

def tiny (n : ℕ) : ℝ := 1 / (n + 1)

theorem tiny_pos (n) : 0 < tiny n := Nat.one_div_pos_of_nat

theorem tendsto_tiny : Tendsto tiny 𝒰 (𝓝[>] 0) :=
  (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall tiny_pos⟩).mono_left Nat.hyperfilter_le_atTop

def slow : Filter (ℕ → ℕ) := countableGenerate {s | ∃ P : ℕ → ℕ → Prop, (∀ᶠ n in 𝒰, ∀ᶠ k in 𝒰, P n k) ∧ {n | ∀ᶠ k in 𝒰, P (n k) k} ⊆ s}
deriving CountableInterFilter

theorem slowly {P : ℕ → ℕ → Prop} (h : ∀ᶠ n in 𝒰, ∀ᶠ k in 𝒰, P n k) : ∀ᶠ n in slow, ∀ᶠ k in 𝒰, P (n k) k := CountableGenerateSets.basic ⟨P, h, le_rfl⟩

instance : slow.NeBot := forall_mem_nonempty_iff_neBot.1 fun _ h => by
  classical
  obtain ⟨S, sub, c, l⟩ := mem_countableGenerate_iff.1 h
  obtain rfl | n := S.eq_empty_or_nonempty; exact ⟨0, l (by simp)⟩
  obtain ⟨s, rfl⟩ := c.exists_eq_range n
  choose P p q using fun i => sub ⟨i, rfl⟩
  choose n h using fun j => ((Set.finite_Iic j).eventually_all.2 fun i _ => p i).exists
  refine ⟨fun k => n (k.findGreatest fun j => ∀ i ≤ j, P i (n j) k), l (Set.forall_mem_range.2 fun j => q j ?_)⟩
  filter_upwards [(Set.finite_Iic j).eventually_all.2 (h j), Nat.hyperfilter_le_atTop (eventually_ge_atTop j)] with k a b
  exact Nat.findGreatest_spec (P := fun j => ∀ i ≤ j, P i (n j) k) b a j (Nat.le_findGreatest b a)

theorem all_pos {Ω : Type} {l : Filter Ω} [CountableInterFilter l] {P : ℝ → Ω → Prop} (h : ∀ t > 0, ∀ᶠ n in l, P t n) (mono : ∀ {s t n}, s ≤ t → P s n → P t n) :
    ∀ᶠ n in l, ∀ t > 0, P t n :=
  (eventually_countable_forall.2 fun i => h _ (tiny_pos i)).mono fun _ h _ p => (exists_nat_one_div_lt p).elim fun i l => mono l.le (h i)

theorem tendsto_slow {u : ℕ → ℕ → ℝ} {a : ℕ → ℝ} {r} (h : ∀ n, Tendsto (u n) 𝒰 (𝓝 (a n))) (t : Tendsto a 𝒰 (𝓝 r)) : ∀ᶠ n in slow, Tendsto (fun k => u (n k) k) 𝒰 (𝓝 r) := by
  simp only [Metric.tendsto_nhds] at t ⊢
  exact all_pos (fun ε p => slowly ((t ε p).mono fun n => ((h n).dist tendsto_const_nhds).eventually_lt_const)) fun l h => h.mono fun _ => l.trans_lt'

theorem exists_room (c : S.Countable) : ∃ T : Set Site, T.Countable ∧ ∀ U : Set Site, U.Countable → ∃ g : Laurent.Sym, (∀ s ∈ S, g s = s) ∧ g '' U ⊆ T := by
  classical
  have e := (show Sᶜ.Infinite from fun h => Set.not_countable_univ (by simpa using c.union h.countable)).natEmbedding
  refine ⟨_, c.union (Set.countable_range (e · |>.1)), fun U d => ?_⟩
  obtain ⟨f, i⟩ := Set.countable_iff_exists_injOn.1 (c.union d)
  have := Subtype.val_injective.comp e.injective; have := (e · |>.2)
  obtain ⟨g, h⟩ := Site.exists_extend (c.union d) (f := fun s => if s ∈ S then s else e (f s)) fun a p b q => by have := i p q; grind [Function.Injective]
  exact ⟨g, by grind, by grind⟩

namespace ChartWithDepth
variable {τ} (C : ChartWithDepth m τ) {x y : ℝ → C.Fn}

open Classical in
def lim (n : ℕ → ℕ) (x : ℝ → C.Fn) : C.Fn := C.cls (Function.invFun Subtype.val fun k => (C.cls_surjective (x (tiny (n k)))).choose.1 k)

theorem exists_diagonal (f : ℕ → C.seq) : ∀ᶠ n in slow, ∃ d : C.seq, d.1 = fun k => (f (n k)).1 k :=
  (all_pos (fun t p => slowly (.of_forall fun n => eventually_curry_iff.1 ((f n).2.2 t p))) fun l h => h.mono fun _ h => h.mono fun _ h => h.mono (neg_le_neg l)).mono
    fun n h => ⟨⟨_, lies_pi.2 fun k => (f (n k)).2.1.apply k, h⟩, rfl⟩

theorem norm_diagonal (f : ℕ → C.seq) {r} (t : Tendsto (fun n => C.norm (C.cls (f n))) 𝒰 (𝓝 r)) :
    ∀ᶠ n in slow, ∀ d : C.seq, (d.1 = fun k => (f (n k)).1 k) → C.norm (C.cls d) = r :=
  (tendsto_slow (C.tendsto_norm <| f ·) (t.mul_const _)).mono fun _ h d e => mul_right_cancel₀ C.pos.ne' (tendsto_nhds_unique (C.tendsto_norm d) (e ▸ h))

theorem lim_cls (f : ℝ → C.seq) (h : ∀ᶠ ε in 𝓝[>] 0, C.cls (f ε) = x ε) : ∀ᶠ n in slow, ∃ d : C.seq, (d.1 = fun k => (f (tiny (n k))).1 k) ∧ C.lim n x = C.cls d := by
  let g n := (C.cls_surjective (x (tiny n))).choose
  filter_upwards [C.exists_diagonal g, C.exists_diagonal (f ∘ tiny), C.norm_diagonal (g - f ∘ tiny) (r := 0) (tendsto_const_nhds.congr' <|
    (tendsto_tiny.eventually h).mono fun n e => by simp [g, e, (C.cls_surjective _).choose_spec])] with n ⟨a, p⟩ ⟨b, q⟩ z
  refine ⟨b, q, ?_⟩
  rw [lim, ← p, Function.leftInverse_invFun Subtype.val_injective, cls_eq, ← norm_cls]
  exact (z _ (congrArg₂ (· - ·) p q)).le

theorem lim_ops (x y : ℝ → C.Fn) : ∀ᶠ n in slow, C.lim n (x + y) = C.lim n x + C.lim n y ∧ C.lim n (x * y) = C.lim n x * C.lim n y := by
  choose f e using C.cls_surjective
  filter_upwards [C.lim_cls (x := x) (f ∘ x) (by simp [e]), C.lim_cls (x := y) (f ∘ y) (by simp [e]), C.lim_cls (x := x + y) (f ∘ x + f ∘ y) (by simp [e]),
    C.lim_cls (x := x * y) (f ∘ x * f ∘ y) (by simp [e])] with n ⟨a, p⟩ ⟨b, q⟩ ⟨c, r⟩ ⟨d, s⟩
  simp only [p.2, q.2, r.2, s.2, ← C.cls.map_add, ← C.cls.map_mul]; constructor <;> congr 1 <;> ext1 <;> simp only [Subring.coe_add, Subring.coe_mul, p, q, r, s] <;> rfl

theorem lim_const {z} (h : ∀ᶠ ε in 𝓝[>] 0, x ε = z) : ∀ᶠ n in slow, C.lim n x = z := by
  obtain ⟨f, rfl⟩ := C.cls_surjective z
  exact (C.lim_cls (fun _ => f) (h.mono fun _ => .symm)).mono fun _ ⟨_, p, q⟩ => q.trans (congrArg _ (Subtype.ext p))

theorem lim_norm (x : ℝ → C.Fn) {r} (t : Tendsto (fun n => C.norm (x (tiny n))) 𝒰 (𝓝 r)) : ∀ᶠ n in slow, C.norm (C.lim n x) = r := by
  choose f e using C.cls_surjective
  filter_upwards [C.lim_cls (x := x) (f ∘ x) (by simp [e]), C.norm_diagonal (f ∘ x ∘ tiny) (r := r) (by simpa [e])] with n ⟨d, p, q⟩ h using q ▸ h d p

theorem lim_full (h : ∀ᶠ ε in 𝓝[>] 0, 1 - ε ≤ C.norm (x ε)) : ∀ᶠ n in slow, C.norm (C.lim n x) = 1 := C.lim_norm x <| Tendsto.comp (g := (C.norm <| x ·))
  (tendsto_of_tendsto_of_tendsto_of_le_of_le' ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) tendsto_const_nhds h
    (.of_forall fun _ => C.norm_le _)) tendsto_tiny

theorem lim_congr (h : ∀ᶠ ε in 𝓝[>] 0, C.norm (x ε - y ε) ≤ ε) : ∀ᶠ n in slow, C.lim n x = C.lim n y := by
  filter_upwards [C.lim_norm (x - y) ((squeeze_zero' (.of_forall fun _ => C.gauss.nonneg ..) h nhdsWithin_le_nhds).comp tendsto_tiny), C.lim_ops (x - y) y] with n a b
  simpa [C.eq_zero a.le] using b.1

theorem lim_lies (h : ∀ᶠ ε in 𝓝[>] 0, Lies S (x ε)) : ∀ᶠ n in slow, Lies S (C.lim n x) := by
  choose f e using C.cls_surjective
  obtain ⟨T, c, on⟩ := Laurent.exists_lies (f ∘ x ∘ tiny)
  obtain ⟨g, k⟩ := (h.mono fun _ l => C.exists_off (S := T \ S) (l.mono (by grind)) (c.mono (by grind))).choice
  have lies {U} {f : ℕ → C.seq} {n : ℕ → ℕ} {d : C.seq} (l : ∀ n, Lies U (f n)) (e : d.1 = fun k => (f (n k)).1 k) : Lies U (C.cls d) :=
    C.lies_cls (e ▸ lies_pi.2 fun k => (l (n k)).of fun _ e => congr($e.1 k))
  classical
  filter_upwards [C.lim_cls (x := x) (f ∘ x) (by simp [e]), C.lim_cls (x := x) (fun ε => if Lies (T \ S)ᶜ (g ε) then g ε else 0) (k.mono fun _ h => by simp only [h, ite_true])]
    with n ⟨a, p, q⟩ ⟨b, r, s⟩
  have i := lies on.apply p
  have j := fun l => lies (U := (T \ S)ᶜ) (f := fun n => if Lies (T \ S)ᶜ (g (tiny n)) then g (tiny n) else 0) l r
  rw [← q] at i; rw [← s] at j
  suffices Lies (T \ S)ᶜ (C.lim n x) from (i.inter this).mono fun _ h => by simpa [h.1] using h.2
  refine j fun _ => ?_
  split; exacts [‹_›, .of_fixed smul_zero]

theorem isUnit {x : C.Fn} (h : 1 ≤ C.norm x) : IsUnit x := by
  suffices ∀ x : C.Fn, 1 ≤ C.norm x → ∃ y, x * y = 1 by
    obtain ⟨y, e⟩ := this x h
    obtain ⟨z, k⟩ := this y (by simpa [e] using C.norm_mul x y 1)
    exact ⟨⟨x, y, e, left_inv_eq_right_inv e k ▸ k⟩, rfl⟩
  let := C.datum
  refine C.cls_surjective.forall.2 fun f h => ?_
  obtain ⟨S, -, c, on⟩ := f.2.1.exists_countable
  obtain ⟨T, d, room⟩ := exists_room c
  have pt t k y : ∃ b : Bop C.K, Lies T b ∧ Low (-t) b ∧ (1 - f.1 k y * b).rank = 1 - (f.1 k y).count t := by
    obtain ⟨b, deep, p, -, r, -⟩ := (f.1 k y).exists_right_inverse t
    obtain ⟨U, c, o⟩ := b.exists_on
    obtain ⟨g, fix, l⟩ := room U c
    refine ⟨g • b, lies_iff_on.2 ((o.perm g).mono l), ⟨Bop.deep_iff.1 (deep.perm g)⟩, ?_⟩
    rw [← r, ← Bop.rank_one_sub p.2, ← Bop.rank_perm g (1 - _ * b), smul_sub, smul_one, smul_mul', ((on.apply k).apply y).fixed fix]
  choose b lies low rank using pt
  have θ := C.pos
  have small : ∀ᶠ t in 𝓝[>] 0, ∀ᶠ k in 𝒰, C.size C.θ (1 - f.1 k * b t k) ≤ t := by
    filter_upwards [Ioo_mem_nhdsGT θ] with t ⟨p, l⟩
    obtain ⟨s, z, i, j⟩ := ((small (f := fun s => s) (g := fun _ => 1) one_pos).and (small (f := fun s => (C.θ + 1) * (2 * s)) (g := fun _ => t * t) (by simpa using p.ne'))).pos
    filter_upwards [eventually_curry_iff.1 (f.2.2 s z), (C.tendsto_norm f).eventually_const_lt (u := C.θ - s) (by nlinarith)] with k ae big
    have := C.mean.mono_ae (f := fun y => t * lenIn (-1) C.θ ((1 - f.1 k * b t k) y)) (g := fun y => (C.θ + 1) * (C.θ + s - lenIn (-1) C.θ (f.1 k y))) <| ae.mono fun y h => by
      have A : lenIn (-1) C.θ (1 - f.1 k y * b t k y) ≤ (C.θ + 1) * (1 - (f.1 k y).count t) := (len_inf_ball_le ..).trans (by
        rw [← rank, abs_of_pos (by linarith), Bop.span_lattice, sub_neg_eq_add]; rfl)
      have B := (Bop.deep_iff.2 h.1).len_le (t := t) (by linarith)
      have D := ((f.1 k y).len_sub_len_mem l.le).2
      have le t := ((f.1 k y).count_le_rank t).trans (Bop.rank_le_one _)
      have : t * (1 - (f.1 k y).count t) ≤ C.θ + s - (f.1 k y).len C.θ := by nlinarith [le t, le C.θ]
      rw [lenIn_eq (h.mono (s := -1)).1]; dsimp; grw [A, mul_left_comm, this]; rfl
    simp only [Weight.const_mul, Weight.map_sub, Weight.const, Weight.IsMean.mass_eq] at this
    unfold Chart.size at big ⊢; nlinarith
  obtain ⟨n, s, t⟩ := ((slowly (tendsto_tiny.eventually small)).and (tendsto_slow (fun _ => tendsto_const_nhds) (tendsto_tiny.mono_right nhdsWithin_le_nhds))).exists
  let g : C.seq := ⟨fun k => b (tiny (n k)) k, ⟨T, by simp, d, fun _ e => funext₂ fun _ _ => (lies ..).fixed e⟩,
    fun _ p => eventually_curry_iff.2 ((t.eventually_le_const p).mono fun _ l => .of_forall fun _ => (low ..).mono (neg_le_neg l))⟩
  exact ⟨C.cls g, .symm <| sub_eq_zero.1 (C.eq_zero (nonpos_of_mul_nonpos_left (le_of_tendsto_of_tendsto (C.tendsto_norm (1 - f * g)) t s) θ))⟩

end ChartWithDepth
end SteinbergForms.Canonical.Forms
