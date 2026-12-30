import Gln.GaussianModel.FormsAsCovers.NearClass.Diagonal.CellLimit

noncomputable section
namespace FormsAsCovers.Near.Diagonal
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Grand Grand.Variety
variable {K F G : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup G] [PartialOrder G] (C : Cells K F G)

abbrev pad (v : G) : C.ι → F := C.e * cs C (C.V v)

abbrev times (i : C.ι) : C.ι → F := fn C (C.g • C.e i) * C.e

def Into (η : ℝ) (u : F) (t v : G) : Prop := ∃ γ, Low C η (fn C u * pad C t - pad C v * cs C γ)

def Spans (n : ℕ) (η : ℝ) (Q : F → Prop) (v w : G) : Prop := ∃ (u : Fin n → F) (γ : Fin n → K), (∀ r, Lies C.Sᶜ (u r) ∧ Q (u r)) ∧
  Low C η (pad C (v + w) - ∑ r, fn C (u r) * pad C w * cs C (γ r))

def Movable (Q : F → Prop) : Prop := ∀ ⦃u⦄, Q u → ∀ ⦃g : 𝔖⦄, (∀ s ∈ C.S, g s = s) → Q (g • u)

structure Seed : Prop extends Even C where
  nonneg {v} : C.V v ≠ 0 → 0 ≤ v
  top : C.V C.top ≠ 0
  nested {v w} : v ≤ w → C.V w * C.V v = C.V v
  narrow {u η} : C.V u ≠ 0 → 0 < η → ∃ t w, t + w = u ∧ C.V t ≠ 0 ∧ 0 ≤ w ∧ ‖C.V u‖ ≤ ‖C.V w‖ + η
  base {t} : C.V t ≠ 0 → ∀ᶠ i in C.thin, C.V t * C.p i = C.p i
  count {v w η} : 0 ≤ v → v ≤ C.top → 0 ≤ w → w ≤ C.top → 0 < η → ∀ᶠ i in C.thin, ∃ q : K, (Lies (C.S ∪ C.g '' C.S) q ∧ ∃ a, C.g • q = a * q) ∧
    (∀ δ > 0, Low C δ (times C i - times C i * cs C q)) ∧ ‖q * C.pairs v w‖ ≤ (‖C.V (v + w)‖ + η) * ‖C.p i‖
  span {v w η} : C.V v ≠ 0 → v ≤ C.top → C.V w ≠ 0 → w ≤ C.top → 0 < η → ∃ n, ∀ ε > 0, ∃ t ≤ C.top, C.V t ≠ 0 ∧ ‖C.V (t + w)‖ ≤ ‖C.V w‖ + ε ∧
    ∀ δ > 0, Spans C n η (Into C δ · t v) v w

variable {C} {η δ : ℝ} {t v w : G} {T : Set Site} {n : ℕ} {u : F} {Q : F → Prop}

theorem smul_pad {g : 𝔖} (f : ∀ s ∈ C.S, g s = s) : g • pad C v = pad C v := Lies.fixed (S := C.S) (by sited) f

theorem Into.smul (h : Into C η u t v) {g : 𝔖} (f : ∀ s ∈ C.S, g s = s) : Into C η (g • u) t v :=
  let ⟨γ, k⟩ := h; ⟨g • γ, (k.smul g).of (by rw [smul_sub, smul_mul', smul_mul' g (pad C v), smul_pad f, smul_pad f, smul_fn, smul_cs])⟩

theorem Into.off (h : Into C η u t v) (c : T.Countable) (d : C.S ⊆ Tᶜ) (o : Lies Tᶜ u) : ∃ γ, Lies Tᶜ γ ∧ Low C η (fn C u * pad C t - pad C v * cs C γ) := by
  obtain ⟨γ, k⟩ := h
  obtain ⟨g, e, o⟩ := (lies_prod (S := Tᶜ) (x := fn C u * pad C t) (y := pad C v) |>.2 ⟨by sited, by sited⟩).exists_copy c (OpField.lies γ)
  obtain ⟨a, b⟩ := Prod.mk.inj e
  exact ⟨_, o, (k.smul g).of (by rw [smul_sub, a, smul_mul' g (pad C v), b, smul_cs])⟩

theorem movable_into : Movable C (Into C η · t v) := fun _ h _ => h.smul

theorem Spans.off (h : Spans C n η Q v w) (m : Movable C Q) (c : T.Countable) (d : Disjoint C.S T) : ∃ (u : Fin n → F) (γ : Fin n → K), (∀ r, Lies Tᶜ (u r)) ∧ (∀ r, Lies Tᶜ (γ r)) ∧
    (∀ r, Lies C.Sᶜ (u r) ∧ Q (u r)) ∧ Low C η (pad C (v + w) - ∑ r, fn C (u r) * pad C w * cs C (γ r)) := by
  obtain ⟨u, γ, a, k⟩ := h
  obtain ⟨g, f, o⟩ := exists_move C.countable c d (lies_prod.2 ⟨lies_pi.2 (OpField.lies <| u ·), lies_pi.2 (OpField.lies <| γ ·)⟩)
  obtain ⟨o, o'⟩ := lies_prod.1 o
  refine ⟨g • u, g • γ, o.apply, o'.apply, fun r => ⟨lies_smul (a r).1 f, m (a r).2 f⟩, (k.smul g).of ?_⟩
  rw [smul_sub, smul_pad f, Finset.smul_sum]
  congr! 2 with r
  rw [smul_mul', smul_mul' g (fn C _), smul_pad f, smul_fn, smul_cs]; rfl

theorem first_off : C.S ⊆ (C.g '' C.S)ᶜ := C.disjoint.subset_compl_right

theorem second_off {α : Type} [MulAction 𝔖 α] {a : α} (h : Lies (C.g '' C.S)ᶜ a) : Lies C.Sᶜ (C.g • a) :=
  (h.image _).mono <| by rintro _ ⟨s, m, rfl⟩ n; exact m ⟨_, n, congr($C.mul_self s)⟩

theorem times_pairs (i) {c : K} (o : Lies (C.g '' C.S)ᶜ c) : times C i * cs C (C.pairs v w) * cs C (C.g • c) = fn C (C.g • (C.e i * emb K F (C.V v * c))) * pad C w := by
  have := first_off (C := C)
  rw [smul_mul', ← map_smul, map_mul (fn C), fn_emb, mul_assoc _ _ (pad C w), ← comm (x := pad C w) (T := C.S) (by sited) (lies_cs (second_off (by sited))),
    Cells.pairs, ← (comm' (C.lies_V w) (second_off (lies_V this))).eq]
  simp only [smul_mul', map_mul, mul_assoc]

variable (C) in
abbrev free (i : C.ι) (w : G) : K := C.V w * C.g • C.p i

theorem rank_free (i) : ‖free C i w‖ = ‖C.V w‖ * ‖C.p i‖ := (Apart.rank_mul ⟨_, C.lies_V w, second_off (lies_p first_off)⟩).trans (by simp)

namespace Seed
variable (h : Seed C)
include h

theorem exchange (a : 0 ≤ v) (a' : v ≤ C.top) (b : 0 ≤ w) (b' : w ≤ C.top) (p : 0 < η) : ∀ᶠ i in C.thin, ∀ {c δ u},
    Low C (δ * ‖C.p i‖) (times C i * cs C (C.pairs v w) * cs C c - C.e * cs C (free C i u)) →
      ∃ b, Low C ((‖C.V (v + w)‖ - ‖C.V u‖ + 2 * δ + η) * ‖C.p i‖) (times C i * cs C (C.pairs v w) - C.e * cs C (free C i u * b)) := by
  filter_upwards [h.count a a' b b' (half_pos p)] with i ⟨q, _, k, r⟩ c δ u l
  have := h.pos i
  refine (h.toEven.exchange (y := times C i) (z := q * C.pairs v w) (((k (η / 4 * ‖C.p i‖) (by positivity)).right (C.pairs v w)).of ?_ le_rfl) l).imp fun b k => k.mono ?_
  · simp only [map_mul, sub_mul, mul_assoc]
  · rw [rank_free]; linarith

theorem keeps (n : C.V t ≠ 0) (a : t ≤ C.top) (b : 0 ≤ w) (b' : w ≤ C.top) (p : 0 < η) (l : ‖C.V (t + w)‖ ≤ ‖C.V w‖ + η) :
    ∀ᶠ i in C.thin, ∃ b, Low C (2 * η * ‖C.p i‖) (times C i * cs C (C.pairs t w) - C.e * cs C (free C i w * b)) := by
  filter_upwards [h.exchange (h.nonneg n) a b b' p, h.base n] with i k e
  refine (k (c := C.g • C.p i) (δ := 0) (u := w) (Low.zero.of ?_)).imp fun b k => k.mono (by gcongr; linarith)
  rw [times_pairs i (lies_p first_off), e, h.retract, ← map_smul, fn_emb, ← comm (x := pad C w) (T := C.S) (by sited) (lies_cs (second_off (lies_p first_off)))]
  simp [mul_assoc]

variable [Serves K F]

theorem monomial (n : C.V t ≠ 0) (a : t ≤ C.top) (b : 0 ≤ w) (b' : w ≤ C.top) (p : 0 < η) (l : ‖C.V (t + w)‖ ≤ ‖C.V w‖ + η) (o : Lies C.Sᶜ u)
    (o' : Lies (C.g '' C.S)ᶜ u) (k : Into C (η * ‖C.V t‖) u t v) :
    ∀ᶠ i in C.thin, ∃ c, Low C (9 * η * ‖C.p i‖) (times C i * cs C (C.pairs v w) * cs C c - fn C u * (C.e * cs C (free C i w))) := by
  have off := first_off (C := C); have t0 := norm_pos_iff.2 n
  obtain ⟨γ, oγ, k⟩ := k.off (C.countable.image _) off o'
  obtain ⟨z, oz, lz, k⟩ := k.off (C.countable.image C.g) (by sited)
  filter_upwards [h.keeps n a b b' p l, k, h.fair t _ (mul_pos p t0), h.tiny p, h.tiny one_half_pos] with i ⟨b, keep⟩ k fair tiny half
  have μ := h.pos i
  replace keep := keep.right (C.g • (1 - z))
  rw [sub_mul, times_pairs i (by sited), mul_assoc C.e, ← map_mul, mul_assoc (free C i w)] at keep
  generalize b * _ = b at keep
  specialize fair _ ⟨1 - z, rfl⟩
  rw [← map_mul, OpHom.rank_map] at fair
  replace k : ‖u * (C.e i * emb K F (C.V t * (1 - z))) - C.e i * emb K F (C.V v * (γ * (1 - z)))‖ ≤ η * ‖C.p i‖ := by
    refine le_trans (by simp only [Pi.sub_apply, Pi.mul_apply, fn_apply, cs_apply, sub_mul, map_mul, mul_assoc, le_rfl]) (k.trans ?_)
    gcongr; nlinarith [norm_nonneg z, rank_le_one (C.V t)]
  have os : Lies (C.g '' C.S)ᶜ (C.e i * emb K F (C.V t * (1 - z))) := by sited
  have up : ‖C.e i * emb K F (C.V t * (1 - z))‖ ≤ ‖C.p i‖ := (rank_mul_le_left ..).trans (h.rank_e i)
  generalize C.e i * emb K F (C.V t * (1 - z)) = s at *
  have lo : (1 - 2 * η) * ‖C.p i‖ ≤ ‖s‖ := by
    have e := norm_add_le (C.V t * (1 - z)) (C.V t * z)
    grw [← mul_add, sub_add_cancel, mul_one, rank_mul_le_right _ z, lz] at e
    refine le_of_mul_le_mul_left ?_ t0
    nlinarith [mul_le_mul_of_nonneg_left e μ.le, mul_le_mul_of_nonneg_left up (mul_pos p t0).le]
  have big := h.le_of_low_fn (second_off os) (C.lies_V w) ((keep.add (.const C.e (free C i w * b))).of (by simp) le_rfl)
  obtain ⟨d, fill⟩ := exists_fill (free C i w) b
  replace fill : ‖free C i w - free C i w * b * d‖ ≤ 6 * η * ‖C.p i‖ := by
    have w1 := rank_le_one (C.V w)
    have r : ‖free C i w * b‖ ≤ ‖C.p i‖ := by grw [rank_mul_le_left, rank_free, w1, one_mul]
    rw [rank_free] at fill; rw [rank_smul] at big
    nlinarith [mul_le_mul_of_nonneg_right lo (norm_nonneg (C.V w)), mul_le_mul_of_nonneg_left w1 (mul_pos p μ).le,
      mul_le_mul (up.trans tiny) r (norm_nonneg _) p.le, mul_le_mul_of_nonneg_right (up.trans half) (mul_pos p μ).le]
  have err := (h.low_fn (second_off (a := u * s - C.e i * emb K F (C.V v * (γ * (1 - z)))) (by sited))).right (C.V w * d)
  rw [rank_smul, smul_sub, smul_mul', (o.inter o').fixed fun s m => C.fix s (by simpa only [← Set.compl_union] using! m)] at err
  refine ⟨C.g • (γ * (1 - z)) * d, ((((keep.right d).sub (.const C.e (free C i w - free C i w * b * d))).left (fn C u)).sub err).of ?_⟩
  rw [map_mul, ← mul_assoc, times_pairs i (by sited)]
  generalize free C i w = f, C.g • (C.e i * _) = y
  simp only [map_mul, map_sub, pad]; noncomm_ring

theorem onto (a : C.V v ≠ 0) (a' : v ≤ C.top) (b : C.V w ≠ 0) (b' : w ≤ C.top) (p : 0 < η) :
    ∀ᶠ i in C.thin, ∃ c, Low C (η * ‖C.p i‖) (times C i * cs C (C.pairs v w) * cs C c - C.e * cs C (free C i (v + w))) := by
  have off := first_off (C := C)
  obtain ⟨n, k⟩ := h.span a a' b b' (half_pos p)
  obtain ⟨ε, q, small⟩ := exists_pos_mul_lt (half_pos p) (9 * n)
  obtain ⟨t, top, ne, l, k⟩ := k ε q
  obtain ⟨u, γ, ou, oγ, into, k⟩ := (k _ (mul_pos q (norm_pos_iff.2 ne))).off movable_into (C.countable.image _) C.disjoint
  filter_upwards [eventually_all.2 fun r => h.monomial ne top (h.nonneg b) b' q l (into r).1 (ou r) (into r).2] with i m
  choose c m using m
  replace k := k.scale (C.countable.image _) (by sited) ((C.lies_p i).image C.g) (by rw [← smul_mul', C.idem_p])
  refine ⟨∑ r, c r * γ r, ((Low.sum fun r => (m r).right (γ r)).sub k).of ?_ (by simp; nlinarith [h.pos i])⟩
  have e (r) := comm (C := C) (lies_cs ((C.lies_p i).image C.g)) (lies_cs (oγ r))
  simp only [map_sum, map_mul, Finset.mul_sum, sub_mul, Finset.sum_mul, Finset.sum_sub_distrib, mul_assoc, e]; abel

theorem degree (a : 0 ≤ v) (a' : v ≤ C.top) (b : 0 ≤ w) (b' : w ≤ C.top) (p : 0 < η) :
    ∀ᶠ i in C.thin, ∃ c, Low C (η * ‖C.p i‖) (times C i * cs C (C.pairs v w) - C.e * cs C (free C i (v + w) * c)) := by
  by_cases! z : C.V v = 0 ∨ C.V w = 0
  · exact .of_forall fun i => ⟨0, Low.zero.of (by obtain z | z := z <;> simp [Cells.pairs, z]) (by positivity)⟩
  have q : 0 < η / 3 := by positivity
  filter_upwards [h.exchange a a' b b' q, h.onto z.1 a' z.2 b' q] with i k ⟨c, l⟩
  exact (k l).imp fun _ k => k.mono (by linarith)

theorem exists_swap (p : 0 < η) : ∀ᶠ i in C.thin, ∃ m θ : K, C.g • C.p i * m = m ∧ ‖θ * m - C.g • m‖ ≤ 9 * η * ‖C.p i‖ ∧
    Low C (η * ‖C.p i‖) (times C i * cs C (C.pairs C.top C.top) - C.e * cs C m) := by
  have z := h.nonneg h.top
  filter_upwards [h.degree z le_rfl z le_rfl p, h.onto h.top le_rfl h.top le_rfl p, h.count z le_rfl z le_rfl p] with i ⟨b, k⟩ ⟨c, onto⟩ ⟨q, ⟨_, a, sym⟩, null, count⟩
  have target : C.g • C.p i * (free C i (C.top + C.top) * b) = free C i (C.top + C.top) * b := by
    rw [free, (comm' (C.lies_V _) (second_off (lies_p first_off))).eq]; simp only [← mul_assoc, ← smul_mul', C.idem_p]
  replace sym : C.g • (q * C.pairs C.top C.top) = a * (q * C.pairs C.top C.top) := by
    rw [smul_mul', sym, mul_assoc, Cells.pairs, smul_mul', smul_smul, C.mul_self, one_smul, (comm' (C.lies_V _) (second_off (lies_V first_off))).eq]
  replace null := (null _ (mul_pos p (h.pos i))).right (C.pairs C.top C.top)
  rw [sub_mul, mul_assoc _ (cs C q), ← map_mul] at null
  generalize q * C.pairs _ _ = q, times C i * cs C (C.pairs _ _) = X, free C i _ * b = m at *
  have big := h.le_of_low (a := free C i (C.top + C.top)) ((((k.right c).add ((Low.const C.e m).right c)).sub onto).of (by noncomm_ring) le_rfl)
  obtain ⟨y, -, ker⟩ := exists_kernel q
  have near := h.le_of_low (a := m - m * y * q) (((null.sub k).right (1 - y * q)).of (by
    rw [sub_sub_sub_cancel_left, sub_mul, mul_assoc (times C i), ← map_mul, ker]; simp [mul_sub, mul_assoc]) le_rfl)
  obtain ⟨d, fill⟩ := exists_fill_left (m * y) q
  refine ⟨m, C.g • (m * y) * a * d, target, ?_, k⟩
  rw [show C.g • (m * y) * a * d * m - C.g • m = C.g • (m * y) * a * (d * (m - m * y * q) - (q - d * (m * y * q))) - C.g • (m - m * y * q) by
    rw [smul_sub, smul_mul' _ _ q, sym]; noncomm_ring]
  grw [norm_sub_le, rank_smul, rank_mul_le_right, norm_sub_le (d * _), rank_mul_le_right d (_ - _)]
  rw [rank_free] at big
  linarith [norm_sub_norm_le m (m * y * q)]

theorem symmetric [IsOrderedAddMonoid G] : C.Symmetric where
  target := h.target
  pos := .of_forall h.pos
  nonneg := h.nonneg
  narrow := h.narrow
  faithful := h.faithful
  sample n p := (h.base n).mono fun i e => ⟨1, by rw [mul_one, e, h.retract, OpHom.rank_map]; nlinarith [h.pos i]⟩
  swaps D η d p := by
    have q : 0 < η / 9 := by positivity
    have l {x} (m : x ∈ D) : x.1 ≤ C.top ∧ x.2 ≤ C.top :=
      let ⟨a, b, c⟩ := d x m; ⟨(le_add_of_nonneg_right b).trans c, (le_add_of_nonneg_left a).trans c⟩
    filter_upwards [h.exists_swap q, (eventually_all_finset D).2 fun x m => h.degree (d x m).1 (l m).1 (d x m).2.1 (l m).2 q] with i ⟨m, θ, e, s, k⟩ deg
    refine ⟨m, θ, e, fun ⟨v, w⟩ mem => ?_⟩
    obtain ⟨c, deg⟩ := deg _ mem
    have μ := mul_pos p (h.pos i)
    have le : C.pairs C.top C.top * C.pairs v w = C.pairs v w := by
      rw [Cells.pairs, Cells.pairs, (comm' (C.lies_V _) (second_off (lies_V first_off))).mul_mul_mul_comm, ← smul_mul', h.nested (l mem).1, h.nested (l mem).2]
    replace k := k.right (C.pairs v w)
    rw [sub_mul, mul_assoc (times C i), ← map_mul, le] at k
    refine ⟨?_, (k.symm.of (by ext; simp [sub_mul])).small, (rank_mul_le_left ..).trans (by linarith)⟩
    have := h.le_of_low (a := m * C.pairs v w - free C i (v + w) * c) ((k.symm.trans deg).of (by simp [mul_sub, mul_assoc]) le_rfl)
    refine le_trans (le_of_eq ?_) (((rank_mul_le_right (1 - C.V (v + w)) _).trans this).trans (by linarith))
    rw [mul_sub]; simp [← mul_assoc, sub_mul, C.idem_V]

omit [Serves K F] in
theorem rich : C.ShareGeRelativeRank := fun t η p => (h.fair t η p).mono fun i k z => by
  specialize k _ ⟨z, rfl⟩
  rw [← map_mul, OpHom.rank_map] at k
  nlinarith [(rank_mul_le_left (C.e i) (emb K F (C.V t * z))).trans (h.rank_e i)]

end Seed
end FormsAsCovers.Near.Diagonal
