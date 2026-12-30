import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Exchange
import Gln.GaussianModel.FormsAsCovers.NearClass.Matrices.Swap

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Set
open GaussianFoundations.TestsBoundedBy (even odd)

local notation "I" => ℕ × ℕ × ℕ

variable {K F α : Type} [OpField K] [OpField F] [Consts K F] {T : Set Site} {v w : ℝ × ℝ} {ε : ℝ}

theorem exists_range (J : Site ↪ Site) (h : range J ⊆ T) : ∃ e : Site ↪ Site, range e = T := by
  obtain ⟨e⟩ := (J.codRestrict T fun t => h ⟨t, rfl⟩).antisymm (.subtype _)
  exact ⟨e.toEmbedding.trans (.subtype _), (e.surjective.range_comp _).trans Subtype.range_coe⟩

theorem exists_avoid (c : T.Countable) : ∃ J : Site ↪ Site, Disjoint (range J) T := by
  obtain ⟨g, e⟩ := Site.exists_extend c even.injective.injOn
  exact ⟨odd.trans g.symm.toEmbedding, disjoint_left.2 (by rintro _ ⟨t, rfl⟩ m; exact disjoint_halves.notMem_of_mem_right ⟨t, rfl⟩ ⟨_, (e _ m).symm.trans (by simp)⟩)⟩

theorem exists_halves (J : Site ↪ Site) : ∃ a b : Site ↪ Site, range a ⊆ range J ∧ range b ⊆ range J ∧ Disjoint (range a) (range b) :=
  ⟨even.trans J, odd.trans J, range_comp_subset_range even J, range_comp_subset_range odd J, by
    simpa only [← range_comp] using! (disjoint_image_iff J.injective).2 disjoint_halves⟩

theorem exists_involution {f g : α → Site} (i : f.Injective) (j : g.Injective) (d : ∀ a b, f a ≠ g b) :
    ∃ γ : 𝔖, γ * γ = 1 ∧ (∀ a, γ (f a) = g a ∧ γ (g a) = f a) ∧ ∀ t, (∀ a, f a ≠ t ∧ g a ≠ t) → γ t = t := by
  let e : α ⊕ α ↪ Site := ⟨_, i.sumElim j d⟩
  refine ⟨Equiv.Perm.viaEmbeddingHom e (.sumComm ..), ?_, fun a => ⟨Equiv.Perm.viaEmbedding_apply _ e (.inl a), Equiv.Perm.viaEmbedding_apply _ e (.inr a)⟩,
    fun t h => Equiv.Perm.viaEmbedding_apply_of_notMem _ e t (by rintro ⟨a | a, k⟩; exacts [(h a).1 k, (h a).2 k])⟩
  rw [← map_mul, ← map_one (Equiv.Perm.viaEmbeddingHom e)]; exact congrArg _ (Equiv.ext Sum.swap_swap)

theorem exists_packing_on [Fintype α] {e : K} (i : e * e = e) (l : Fintype.card α * ‖e‖ ≤ 1) (o : Lies T e) (J : Site ↪ Site) :
    ∃ P : Mx.Packing e α, Lies (T ∪ range J) (P.inj, P.proj) := by
  obtain ⟨P, -⟩ := Mx.exists_packing α i l
  obtain ⟨A, le, c, o⟩ := o.exists_countable
  obtain ⟨g, fix, k⟩ := Free.exists_into c (Nominal.lies (P.inj, P.proj)) J
  rw [← o.fixed fix]
  exact ⟨P.map (MulSemiringAction.toRingHom 𝔖 K g), k.mono (union_subset_union_left _ (inter_subset_left.trans le))⟩

abbrev withPad (C : FormsAsCovers.Near.Cells K F (ℝ × ℝ)) {e : C.ι → F} (o : ∀ i, Lies C.S (e i)) : FormsAsCovers.Near.Cells K F (ℝ × ℝ) := { C with e, lies_e := o }

variable (K F) in
structure Thin extends FormsAsCovers.Near.Cells K F (ℝ × ℝ) where
  seq : ℕ → ι
  tendsto : Tendsto seq late thin
  pad : ℕ → ι → F
  lies_pad (N : ℕ) (i : ι) : Lies S (pad N i)
  target (N : ℕ) (i : ι) : emb K F (p i) * pad N i = pad N i
  retract (N : ℕ) (i : ι) : pad N i * emb K F (p i) = emb K F (p i)
  pos (i : ι) : 0 < ‖p i‖
  tiny : Tendsto (‖p ·‖) thin (𝓝 0)
  nested {v w : ℝ × ℝ} : v ≤ w → V w * V v = V v
  rank {v : ℝ × ℝ} : v ≤ 1 → ‖V v‖ = area v
  nonneg {v : ℝ × ℝ} : V v ≠ 0 → 0 ≤ v
  base {v : ℝ × ℝ} : V v ≠ 0 → ∀ᶠ i in thin, V v * p i = p i
  rich (N : ℕ) : (withPad toCells (lies_pad N)).ShareGeRelativeRank
  swaps (N : ℕ) {v w : ℝ × ℝ} {η : ℝ} : 0 ≤ v → 0 ≤ w → v + w ≤ (1 / 2, 1 / 2) → 0 < η →
    ∀ᶠ i in thin, ∃ m θ, g • p i * m = m ∧ (withPad toCells (lies_pad N)).Swaps i η m θ v w ∧ (withPad toCells (lies_pad N)).Swaps i η m θ w v

def shrink (N : ℕ) (v : ℝ × ℝ) : ℝ × ℝ := (N + 1 : ℝ)⁻¹ • v

theorem shrink_mono (N) : Monotone (shrink N) := fun _ _ l => smul_le_smul_of_nonneg_left l (by positivity)
theorem shrink_nonneg (N) (p : 0 ≤ v) : 0 ≤ shrink N v := smul_nonneg (by positivity) p
theorem shrink_add (N v w) : shrink N (v + w) = shrink N v + shrink N w := smul_add ..

theorem eventually_shrink (v) : ∀ᶠ N in late, shrink N v ≤ (1 / 2, 1 / 2) := by
  have t := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop).smul_const v
  simp only [one_div, zero_smul] at t
  exact (t.fst_nhds.eventually_le_const one_half_pos).and (t.snd_nhds.eventually_le_const one_half_pos)

theorem area_shrink (N v) : area (shrink N v) = area v / (N + 1) ^ 2 := by
  have (x : ℝ) : max ((N + 1 : ℝ)⁻¹ * x) 0 = (N + 1 : ℝ)⁻¹ * max x 0 := by rw [mul_max_of_nonneg _ _ (by positivity), mul_zero]
  simp only [area, shrink, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, this]; field_simp

namespace Thin
variable (C : Thin K F)

theorem eventually {p : I → Prop} (h : ∀ᶠ N in late, ∀ᶠ i in C.thin, ∀ᶠ k in C.thin, ∀ q : I, q.1 = N → C.seq q.2.1 = i → C.seq q.2.2 = k → p q) : ∀ᶠ q in tripleUltrafilter, p q :=
  eventually_threefoldUltrafilter.2 (h.mono fun _ h => eventually_pair_iff_eventually_eventually.2 ((C.tendsto.eventually h).mono fun _ h => (C.tendsto.eventually h).mono fun _ h => h _ rfl rfl rfl))

theorem eventually_rank (v) : ∀ᶠ N in late, ‖C.V (shrink N v)‖ = area v / (N + 1) ^ 2 :=
  (eventually_shrink v).mono fun _ l => (C.rank (l.trans (by constructor <;> norm_num))).trans (area_shrink ..)

theorem eventually_tiny (N : ℕ) (p : 0 < ε) : ∀ᶠ i in C.thin, (N + 1) ^ 2 * ‖C.p i‖ ≤ ε := (C.tiny.const_mul _).eventually_le_const (by simpa)

def κ (q : I) : ℕ := ⌈((q.1 + 1) ^ 2 * ‖C.p (C.seq q.2.2)‖)⁻¹⌉₊
def n (q : I) : ℕ := ⌊‖C.p (C.seq q.2.2)‖⁻¹⌋₊
def m (q : I) : ℕ := ⌊‖C.p (C.seq q.2.1)‖⁻¹⌋₊ * C.κ q / C.n q

theorem κ_pos (q) : (0 : ℝ) < C.κ q := by have := C.pos (C.seq q.2.2); unfold κ; positivity
theorem n_pos (q) : (0 : ℝ) < C.n q := Nat.cast_pos.2 (Nat.floor_pos.2 ((one_le_inv₀ (C.pos _)).2 (rank_le_one _)))

theorem floor_mul {x : ℝ} (p : 0 < x) : ⌊x⁻¹⌋₊ * x ∈ Icc (1 - x) 1 := by
  constructor <;> nlinarith [Nat.lt_floor_add_one x⁻¹, Nat.floor_le (inv_pos.2 p).le, inv_mul_cancel₀ p.ne']

theorem n_mul (q) : C.n q * ‖C.p (C.seq q.2.2)‖ ∈ Icc (1 - ‖C.p (C.seq q.2.2)‖) 1 := floor_mul (C.pos _)

theorem m_mul (q) : C.m q * (C.n q * (‖C.p (C.seq q.2.1)‖ / C.κ q)) ∈ Icc (1 - ‖C.p (C.seq q.2.1)‖ - C.n q * (‖C.p (C.seq q.2.1)‖ / C.κ q)) 1 := by
  have a : (C.m q * C.n q : ℝ) ≤ ⌊‖C.p (C.seq q.2.1)‖⁻¹⌋₊ * C.κ q := mod_cast Nat.div_mul_le_self ..
  have b : (⌊‖C.p (C.seq q.2.1)‖⁻¹⌋₊ * C.κ q : ℝ) < C.m q * C.n q + C.n q := mod_cast Nat.lt_div_mul_add (mod_cast C.n_pos q)
  have k := floor_mul (C.pos (C.seq q.2.1))
  have p := div_pos (C.pos (C.seq q.2.1)) (C.κ_pos q)
  have e := congrArg ((⌊‖C.p (C.seq q.2.1)‖⁻¹⌋₊ : ℝ) * ·) (mul_div_cancel₀ ‖C.p (C.seq q.2.1)‖ (C.κ_pos q).ne')
  constructor <;> linarith [k.1, k.2, mul_le_mul_of_nonneg_right a p.le, mul_lt_mul_of_pos_right b p]

theorem κ_mul (q : I) : letI x : ℝ := (q.1 + 1) ^ 2 * ‖C.p (C.seq q.2.2)‖; (C.κ q : ℝ) * x ∈ Icc 1 (1 + x) := by
  have p : 0 < (q.1 + 1 : ℝ) ^ 2 * ‖C.p (C.seq q.2.2)‖ := mul_pos (by positivity) (C.pos _)
  unfold κ; generalize _ * ‖C.p _‖ = x at p
  constructor <;> nlinarith [Nat.le_ceil x⁻¹, Nat.ceil_lt_add_one (inv_pos.2 p).le, inv_mul_cancel₀ p.ne']

theorem n_le (q : I) : (C.n q / C.κ q : ℝ) ≤ (q.1 + 1) ^ 2 :=
  (div_le_iff₀ (C.κ_pos q)).2 (le_of_mul_le_mul_right (by linarith [(C.n_mul q).2, (C.κ_mul q).1]) (C.pos (C.seq q.2.2)))

theorem tendsto_p : Tendsto (fun q : I => (q.1 + 1) ^ 2 * ‖C.p (C.seq q.2.1)‖) tripleUltrafilter (𝓝 0) ∧ Tendsto (fun q : I => (q.1 + 1) ^ 2 * ‖C.p (C.seq q.2.2)‖) tripleUltrafilter (𝓝 0) := by
  constructor <;> refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => C.eventually (.of_forall fun N => ?_)
  exacts [(C.eventually_tiny N p).mono fun i l => .of_forall (by rintro _ q rfl rfl -; simpa), .of_forall fun _ => (C.eventually_tiny N p).mono (by rintro _ l q rfl - rfl; simpa)]

structure Layout where
  (A B : Set Site)
  γ : 𝔖
  (second spare free : Site ↪ Site) 
  countable : A.Countable
  disjoint : Disjoint A B
  left : C.S ⊆ A
  right : C.g '' C.S ⊆ B
  range_second : range second = B
  off_spare : Disjoint (range spare) (A ∪ B)
  off_free : Disjoint (range free) (A ∪ B ∪ range spare)
  mul_self : γ * γ = 1
  agrees : ∀ t ∈ C.S ∪ C.g '' C.S ∪ (A ∪ B)ᶜ, γ (even t) = even (C.g t)
  moves : γ '' (even '' B)ᶜ ⊆ even '' Aᶜ
  c : ℕ → K
  lies_c (n : ℕ) : Lies (B \ C.g '' C.S) (c n)
  smul_c (n : ℕ) : γ • od (corner K n) = ev (c n)
  u (q : I) : Mx.Packing (C.p (C.seq q.2.2)) (Fin (C.n q))
  W (q : I) : Mx.Packing (C.g • C.p (C.seq q.2.1) * c (C.κ q)) (Fin (C.m q) × Fin (C.n q))
  lies_u (q : I) (l) : Lies A ((u q).inj l)
  lies_W (q : I) (l) : Lies B ((W q).inj l) ∧ Lies B ((W q).proj l)

theorem corner_of {γ : 𝔖} {n} {c : K} (e : γ • od (corner K n) = ev c) : c * c = c ∧ ‖c‖ = (n : ℝ)⁻¹ :=
  ⟨move_injective even (show ev _ = ev _ by rw [map_mul, ← e, ← smul_mul', ← map_mul, corner_spec.1]), by rw [← norm_ev, ← e, rank_smul, norm_auxMap, corner_spec.2]⟩

instance : Nonempty C.Layout := by
  obtain ⟨J₀, far⟩ := exists_avoid (C.countable.union (C.countable.image C.g))
  obtain ⟨J₁, J₂, l₁, l₂, d₀⟩ := exists_halves J₀
  obtain ⟨⟨X, J, lX, lJ, d₁⟩, spare, free, ls, lf, d₂⟩ := And.intro (exists_halves J₁) (exists_halves J₂)
  choose u on using fun q : I => exists_packing_on (α := Fin (C.n q)) (C.idem_p (C.seq q.2.2)) (by simpa using (C.n_mul q).2) (C.lies_p _) X
  obtain ⟨R, sub, count, on⟩ := (lies_pi.2 fun q => (lies_prod.1 (on q)).1 |>.of (y := fun n : ℕ => if h : n < C.n q then (u q).inj ⟨n, h⟩ else 0)
    fun g e => funext fun n => by dsimp; split_ifs; exacts [congrFun e _, smul_zero _]).exists_countable
  have d := C.disjoint
  have ne (s t) : odd s ≠ even t := fun e => disjoint_halves.notMem_of_mem_right ⟨s, e⟩ ⟨t, rfl⟩
  let Z := range odd ∪ even '' (R \ C.S)
  have z (t) : even t ∈ Z ↔ t ∈ R ∧ t ∉ C.S := by simp [Z, ne]
  have j (t) : J t ∈ range J := ⟨t, rfl⟩
  have gS (s : C.S) : C.g s ∈ C.g '' C.S := ⟨s, s.2, rfl⟩
  have dJ : Disjoint (range J) (C.S ∪ C.g '' C.S) := far.mono_left (lJ.trans l₁)
  have dA : Disjoint (C.S ∪ R) (C.g '' C.S ∪ range J) := ((d.union_right (dJ.mono_right subset_union_left).symm).union_left
    ((far.mono (lX.trans l₁) subset_union_right).union_right d₁)).mono_left (union_subset subset_union_left sub)
  have d₃ : Disjoint (range J₂) (C.S ∪ R ∪ (C.g '' C.S ∪ range J)) := ((far.mono_left l₂).union_right d₀.symm).mono_right (by grw [sub, lX, lJ]; grind only [= subset_def, = mem_union])
  obtain ⟨γ, sq, val, fix⟩ := exists_involution (f := Sum.elim (fun s : C.S => even s) fun z : Z => z) (g := even ∘ Sum.elim (fun s : C.S => C.g s) fun z : Z => J z)
    ((even.injective.comp Subtype.val_injective).sumElim Subtype.val_injective fun s t e => ((z s).1 (mem_of_eq_of_mem e t.2)).2 s.2)
    (even.injective.comp ((C.g.injective.comp Subtype.val_injective).sumElim (J.injective.comp Subtype.val_injective) fun s t => (dJ.ne_of_mem (j t) (.inr (gS s))).symm)) <| by
      rintro (s | t) b e <;> have m : Sum.elim (fun s : C.S => C.g s) (fun z : Z => J z) b ∈ C.g '' C.S ∪ range J := b.rec (.inl <| gS ·) (.inr <| j ·)
      exacts [dA.ne_of_mem (.inl s.2) m (even.injective e), dA.notMem_of_mem_right m (.inr ((z _).1 (mem_of_eq_of_mem e.symm t.2)).1)]
  replace fix (t) (n : t ∉ C.S ∪ R ∪ (C.g '' C.S ∪ range J)) : γ (even t) = even t := fix _ <| by
    rintro (s | s) <;> constructor <;> refine fun e => n ?_
    exacts [.inl (.inl (even.injective e ▸ s.2)), .inr (.inl (even.injective e ▸ gS s)), .inl (.inr ((z t).1 (mem_of_eq_of_mem e.symm s.2)).1), .inr (.inr ⟨_, even.injective e⟩)]
  choose c lies e using fun n => exists_moved (J := even) (T := range J) (((lies_range_odd_oddEmbedding (corner K n)).image γ).mono
    (image_subset_iff.2 fun t m => ⟨_, j t, (val (.inr ⟨t, .inl m⟩)).1.symm⟩))
  have ap (i n) : C.g • C.p i ⫫ c n := ((C.lies_p i).image _).apart (lies n) (dJ.mono_right subset_union_right).symm
  choose W high using fun q : I => exists_packing_on (α := Fin (C.m q) × Fin (C.n q)) (T := C.g '' C.S ∪ range J) (e := C.g • C.p (C.seq q.2.1) * c (C.κ q))
    (by rw [(ap ..).commute.symm.mul_mul_mul_comm, ← smul_mul', C.idem_p, (corner_of (e _).symm).1])
    (by simpa [(ap ..).rank_mul, (corner_of (e _).symm).2, mul_assoc, div_eq_mul_inv] using (C.m_mul q).2)
    ((lying K _).mul_mem (((C.lies_p _).image _).mono subset_union_left) ((lies _).mono subset_union_right)) J
  obtain ⟨second, onto⟩ := exists_range J (subset_union_right (s := C.g '' C.S))
  simp only [union_assoc, union_self, lies_prod] at high
  refine ⟨_, _, γ, second, spare, free, C.countable.union count, dA, subset_union_left, subset_union_left, onto, d₃.mono_left ls, (d₃.mono_left lf).union_right d₂.symm, sq, ?_,
    image_subset_iff.2 fun t n => ?_, c, fun n => (lies n).mono fun t m => ⟨.inr m, fun k => dJ.notMem_of_mem_left m (.inr k)⟩, (e · |>.symm), u, W,
    fun q l => Lies.mono (by simpa using (on.apply q).apply l) subset_union_right, fun q l => ⟨(high q).1.apply l, (high q).2.apply l⟩⟩
  · rintro t ((m | ⟨t, m, rfl⟩) | n)
    exacts [(val (.inl ⟨t, m⟩)).1, (val (.inl ⟨t, m⟩)).2.trans (congrArg even (C.smul_smul t).symm), by rw [fix t n, C.fix t (n <| ·.imp .inl .inl)]]
  by_cases m : t ∈ Z
  · exact ⟨_, dA.notMem_of_mem_right (.inr (j t)), (val (.inr ⟨t, m⟩)).1.symm⟩
  obtain ⟨t, rfl⟩ : t ∈ range even := by obtain ⟨t | t, rfl⟩ := TestsBoundedBy.halves.surjective t; exacts [⟨t, rfl⟩, (m (.inl ⟨t, rfl⟩)).elim]
  by_cases k : t ∈ C.S
  · exact ⟨_, dA.notMem_of_mem_right (.inl (gS ⟨t, k⟩)), (val (.inl ⟨t, k⟩)).1.symm⟩
  have a : t ∉ C.S ∪ R := (·.elim k fun r => m ((z t).2 ⟨r, k⟩))
  exact ⟨t, a, (fix t (·.elim a fun b => n ⟨t, b, rfl⟩)).symm⟩

namespace Layout
variable {C} (L : C.Layout)

theorem rich (v) (p : 0 < ε) : ∀ᶠ q in tripleUltrafilter, ∀ y, Rk (fixed _ (C.V (shrink q.1 v)) ⊓ (ideal K y).comap (comb K fun l => emb K F ((L.u q).inj l) * C.pad q.1 (C.seq q.2.2))) ⊥ ≤
    .ofReal (C.κ q * (‖y‖ * area v + ε)) := by
  refine C.eventually ((C.eventually_rank v).mono fun N rank => .of_forall fun _ => (C.rich N (shrink N v) (ε / (N + 1) ^ 2) (by positivity)).mono ?_)
  rintro _ rich q rfl - rfl y
  generalize C.V _ = V at *
  have sat : Saturated (fixed (Fin (C.n q)) V) := by
    convert saturated_bot_pi.comap (Mx.lin (Matrix.diagonal fun _ : Fin (C.n q) => V - 1))
    exact SetLike.ext fun c => .trans (b := ∀ l, V * c l = c l) .rfl (by simp only [Submodule.mem_comap, Submodule.mem_bot, Mx.lin_apply, funext_iff, Matrix.mulVec_diagonal, sub_one_mul, Pi.zero_apply, sub_eq_zero])
  obtain ⟨P, -, e⟩ := Mx.saturated_iff_img.1 (sat.inf ((Free.saturated_ideal y).comap (comb K fun l => emb K F ((L.u q).inj l) * C.pad q.1 (C.seq q.2.2))))
  have col (b) := e.ge (show (P · b) ∈ _ from ⟨Pi.single b 1, by rw [Mx.lin_apply, Matrix.mulVec_single_one]; rfl⟩)
  choose t dvd using fun b => (col b).2
  have : Nonempty (Fin (C.n q)) := ⟨0, mod_cast C.n_pos q⟩
  obtain ⟨r, W, -, size, -, ap, off⟩ := Mx.exists_full (k := K) (ι := Fin (C.n q)) (P, C.pad q.1 (C.seq q.2.2) • P.map (emb K F), V, C.pad q.1 (C.seq q.2.2))
  simp only [apart_prod] at ap off
  specialize rich (Mx.pack W W P)
  rw [show V * Mx.pack W W P = Mx.pack W W P by simp only [Mx.pack, Finset.mul_sum, ← mul_assoc _ _ (W.proj _), (off _).1.2.2.1.commute.symm.left_comm, (col _).1 _],
    show C.pad q.1 (C.seq q.2.2) * emb K F (Mx.pack W W P) = Mx.pack (W.map (emb K F)) (W.map (emb K F)) (C.pad q.1 (C.seq q.2.2) • P.map (emb K F)) by
      simp only [Mx.pack, map_sum, map_mul, Finset.mul_sum, ← mul_assoc _ _ (emb K F (W.proj _)), ((emb K F).apart (off _).1.2.2.2).commute.symm.left_comm]; rfl,
    ← rkOf_field (Mx.pack ..), ← rkOf_field (Mx.pack ..), Mx.rk_pack _ _ ap.1, Mx.rk_pack _ _ ((emb K F).apart ap.2.1), rkOf_field, rkOf_field, OpHom.rank_map, size, rank] at rich
  have small : Mx.rk (C.pad q.1 (C.seq q.2.2) • P.map (emb K F)) ≤ ‖y‖ := by
    refine le_trans (le_of_eq (congrArg _ (Matrix.ext fun l b => ?_))) ((Mx.rk_mul_le_right (.of fun l (_ : Unit) => emb K F ((L.u q).proj l)) _).trans
      ((Mx.rk_mul_le_left _ (.of fun (_ : Unit) => t)).trans (Mx.rk_unit (.of fun _ _ => y)).le))
    simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_unique, ← dvd]
    simp only [comb_eq, Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Fintype.sum_eq_single l fun a n => by simp [(L.u q).proj_inj_of_ne n.symm], (L.u q).proj_inj, C.target]; rfl
  have a := C.n_pos q; have b := C.pos (C.seq q.2.2); have A := area_nonneg v
  grw [small] at rich
  rw [e, Mx.Rk_img]
  refine ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_right ?_ (show 0 < (q.1 + 1 : ℝ) ^ 2 * ‖C.p (C.seq q.2.2)‖ by positivity))
  rw [Fintype.card_fin] at rich; field_simp at rich
  nlinarith [mul_le_mul_of_nonneg_left (C.κ_mul q).1 (show 0 ≤ ‖y‖ * area v + ε by positivity), mul_le_mul_of_nonneg_left (C.n_mul q).2 p.le]

abbrev pads : Pads K F where
  κ := C.κ
  n := C.n
  pos q := mod_cast C.κ_pos q
  top := tendsto_nat_ceil_atTop.comp (tendsto_nhdsWithin_iff.2 ⟨C.tendsto_p.2, .of_forall fun _ => mul_pos (by positivity) (C.pos _)⟩).inv_tendsto_nhdsGT_zero
  V q v := C.V (shrink q.1 v)
  E q l := emb K F ((L.u q).inj l) * C.pad q.1 (C.seq q.2.2)
  nested _ _ _ l := C.nested (shrink_mono _ l)
  size v := by
    have κ : Tendsto (fun q : I => C.κ q * ((q.1 + 1) ^ 2 * ‖C.p (C.seq q.2.2)‖)) tripleUltrafilter (𝓝 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using C.tendsto_p.2.const_add 1) (C.κ_mul · |>.1) (C.κ_mul · |>.2)
    have n : Tendsto (fun q : I => C.n q * ‖C.p (C.seq q.2.2)‖) tripleUltrafilter (𝓝 1) := tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using C.tendsto_p.2.const_sub 1) tendsto_const_nhds
      (fun q => (sub_le_sub_left (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (n := 2) (le_add_of_nonneg_left q.1.cast_nonneg))) 1).trans (C.n_mul q).1) (C.n_mul · |>.2)
    have t := (n.div κ one_ne_zero).mul_const (area v)
    rw [div_one, one_mul] at t
    refine t.congr' ((tendsto_stage.eventually (C.eventually_rank v)).mono fun q e => ?_)
    have := C.pos (C.seq q.2.2); have := C.κ_pos q
    simp only [e, Pi.div_apply]; field_simp
  rich v _ := L.rich v

end FormsAsCovers.Summit.Prime.Yoneda.Thin.Layout
