import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.IdealSeparation
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.EquivariantFibres

noncomputable section

namespace SteinbergForms.Cover.Points

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open Matrix.SpecialLinearGroup (transvection)

variable {Ω K : Lin} [Tensor Ω] [Tensor K] [ValuedField K] {k : SubField K} {x z : SitedFieldEmbedding Ω K} {l l' l'' m m' : Filter (SitedFieldEmbedding Ω K)} {ε : ℝ}

theorem IsIdeal.comp {S} {I : SitedFieldEmbedding Ω K → K.Mod Unit} (h : IsIdeal k S I) (τ : SitedFieldEmbedding Ω Ω) : IsIdeal k S fun y => I (y.comp τ) := by
  induction h with
  | term m a e => exact .term m a (τ.on e)
  | sup _ _ a b => exact a.sup b
  | inf _ _ a b => exact a.inf b

theorem exists_law (r : IsRational k x) (d : ¬Same z x) :
    ∃ f, IsLaw k f ∧ (∀ t > 0, Tendsto (f · t) (𝓝 x) (𝓝 0)) ∧ ∃ s > 0, ∃ δ > 0, ∀ᶠ y in 𝓝 z, δ ≤ f y s := by
  obtain ⟨E, n⟩ := not_forall.1 (mt same_iff.2 d)
  obtain ⟨a, i, e⟩ := r E
  obtain ⟨S, c, o⟩ := a.exists_on
  obtain ⟨T, c', o'⟩ := exists_on E
  have w (X) : rk (span ((Bop.val a).act (lat X))) = 0 ↔ X ≤ x E := by
    rw [rk_eq_zero, span_act, span_lat, ← e, ← le_bot_iff, Lin.Map.image_le_iff]
  have p := (rk_nonneg _).lt_of_ne' (mt (w _).1 n)
  obtain ⟨s, l, q⟩ := (((tendsto_rkMod_atTop _).eventually_const_lt (half_lt_self p)).and (eventually_gt_atTop 0)).exists
  refine ⟨_, (IsIdeal.term i (o.mono Set.subset_union_left) (On.mono o' Set.subset_union_right)).isLaw (c.union c'), fun t p => ?_, s, q, _, half_pos p,
    (((continuous_rkMod i E q).tendsto z).eventually_const_le l).mono fun y h => h.trans (rkMod_le_rk_lead _)⟩
  refine squeeze_zero (fun _ => rk_nonneg _) (fun y => ?_) (((continuous_rkMod i E (θ := 2 * t) (by positivity)).const_mul 2).tendsto' x 0 ?_)
  · nlinarith [mul_rk_lead_le_rkMod ((Bop.val a).act (lat (y E))) (t := t) (θ := 2 * t) (by linarith)]
  exact mul_eq_zero_of_right _ (le_antisymm ((rkMod_le_rk_span _).trans_eq ((w _).2 le_rfl)) (rkMod_nonneg _))

variable (k) in
def Separates (ε : ℝ) (l m : Filter (SitedFieldEmbedding Ω K)) : Prop :=
  ∃ U ∈ l, ∃ V ∈ m, ∀ η > 0, ∀ᶠ θ in atTop, ∃ f, IsLaw k f ∧ (∀ y ∈ U, 1 - η ≤ f y (ε * θ)) ∧ ∀ y ∈ V, f y θ ≤ η

namespace Separates

theorem mono (h : Separates k ε l m) (a : l' ≤ l) (b : m' ≤ m) : Separates k ε l' m' := let ⟨U, u, V, v, h⟩ := h; ⟨U, a u, V, b v, h⟩

theorem comp (h : Separates k ε l m) {τ : SitedFieldEmbedding Ω Ω} (a : Tendsto (·.comp τ) l' l) (b : Tendsto (·.comp τ) m' m) : Separates k ε l' m' :=
  let ⟨_, u, _, v, h⟩ := h
  ⟨_, a u, _, b v, fun η p => (h η p).mono fun _ ⟨f, i, u, v⟩ => ⟨fun y => f (y.comp τ), fun T c => by
    obtain ⟨S, I, c, d, j, rfl⟩ := i T c
    exact ⟨S, _, c, d, j.comp τ, rfl⟩, fun _ => u _, fun _ => v _⟩⟩

theorem bot_left : Separates k ε ⊥ m :=
  ⟨∅, trivial, _, univ_mem, fun η p => .of_forall fun θ => ⟨_, IsIdeal.bot.isLaw Set.countable_empty, by simp, by simp [p.le]⟩⟩

theorem bot_right (e : 0 ≤ ε) : Separates k ε l ⊥ := ⟨_, univ_mem, ∅, trivial, fun η p =>
  (eventually_ge_atTop 0).mono fun θ q => ⟨_, IsIdeal.one.isLaw Set.countable_empty, by simp [mul_nonneg e q, p.le], by simp⟩⟩

theorem sup_right : Separates k ε l m → Separates k ε l m' → Separates k ε l (m ⊔ m') := by
  rintro ⟨U, u, V, v, h⟩ ⟨U', u', V', v', h'⟩
  refine ⟨_, inter_mem u u', _, union_mem_sup v v', fun η p => ?_⟩
  filter_upwards [h _ (half_pos p), h' _ (half_pos p)] with θ ⟨f, l, a, b⟩ ⟨g, l', a', b'⟩
  refine ⟨_, (l.join l').1, fun y m => ?_, fun y m => m.elim (fun m => ?_) fun m => ?_⟩
  · nlinarith [a y m.1, a' y m.2, l.le_one y (ε * θ), l'.le_one y (ε * θ)]
  · nlinarith [b y m, l.nonneg y θ, l'.le_one y θ]
  · nlinarith [b' y m, l'.nonneg y θ, l.le_one y θ]

theorem sup_left : Separates k ε l m → Separates k ε l' m → Separates k ε (l ⊔ l') m := by
  rintro ⟨U, u, V, v, h⟩ ⟨U', u', V', v', h'⟩
  refine ⟨_, union_mem_sup u u', _, inter_mem v v', fun η p => ?_⟩
  filter_upwards [h _ (half_pos p), h' _ (half_pos p)] with θ ⟨f, l, a, b⟩ ⟨g, l', a', b'⟩
  refine ⟨_, (l.join l').2.1, fun y m => m.elim (fun m => ?_) fun m => ?_, fun y m => ?_⟩
  · nlinarith [a y m, l.le_one y (ε * θ), l'.nonneg y (ε * θ)]
  · nlinarith [a' y m, l'.le_one y (ε * θ), l.nonneg y (ε * θ)]
  · nlinarith [b y m.1, b' y m.2, l.nonneg y θ, l'.nonneg y θ]

theorem nhds (r : IsRational k x) (d : ¬Same z x) (e : 0 < ε) : Separates k ε (𝓝 z) (𝓝 x) := by
  obtain ⟨f, l, z, s, p, δ, q, u⟩ := exists_law r d
  have q : 0 < min δ 1 := by positivity
  let L := 2 * s / ε
  obtain ⟨t, h, w⟩ := ((((Real.tendsto_exp_neg_atTop_nhds_zero.add_const 0).mul_const (Real.exp L)).eventually_lt_const
    (u := min δ 1 / 2) (by simpa using q)).and (eventually_gt_atTop 0)).exists
  refine ⟨_, u, _, (((z t w).const_add _).mul_const _).eventually_le_const h, fun η e' => ?_⟩
  have w : 0 < L := by positivity
  filter_upwards [(tendsto_nat_ceil_atTop.comp (tendsto_id.atTop_div_const w)).eventually (l.correct q (min_le_right ..) e' s t L),
    eventually_ge_atTop L] with θ ⟨g, i, j⟩ b
  refine ⟨g, i, fun y m => ((j y).1 ((min_le_left ..).trans m)).trans (i.mono y ?_),
    fun y m => (i.mono y ((div_le_iff₀ w).1 (Nat.le_ceil _))).trans ((j y).2 m)⟩
  have := w.trans_le b
  grw [Function.comp, id, Nat.ceil_lt_add_one (by positivity), (one_le_div w).2 b]
  simp only [L]; field_simp; norm_num

theorem not_same (h : Separates k ε (pure z) (pure x)) (e : ε ≤ 1) : ¬Same z x := fun s => by
  obtain ⟨U, u, V, v, h⟩ := h
  obtain ⟨θ, ⟨f, i, a, b⟩, p⟩ := ((h (1 / 3) (by simp)).and (eventually_ge_atTop 0)).exists
  linarith [i.congr s ▸ a z u, b x v, i.mono x (mul_le_of_le_one_left p e)]

end Separates

variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {p : ℕ} [Fact p.Prime] {P : SplitPrime B p}

variable (Ω P k) in
structure Germs where
  near : Pos P → Filter (SitedFieldEmbedding Ω K)
  act : Pos P → SitedFieldEmbedding Ω Ω
  eventually_mem {z U} : U ∈ near z → ∀ᶠ w in 𝓝 z, U ∈ near w
  left (γ z) : near z ≤ near (P.diag γ * z)
  right (g z) : Tendsto (·.comp (act (g, 1))) (near z) (near (z * (g, 1)))
  levi {i j : Fin n} (h : i ≠ j) (t z) : i ≠ 0 → j ≠ 0 → Tendsto (·.comp (act (1, transvection h t))) (near z) (near (z * (1, transvection h t)))
  limit : ∀ᵐ z, ∃ x, pure x ≤ near z ∧ near z ≤ 𝓝 x ∧ IsRational k x
  moves : ∃ g, ∃ E : Ω.Sub Unit, act (g, 1) E ≠ E

namespace Germs

variable (N : Germs Ω k P) {C C' : Set (Pos P)}

theorem fibres (p : 0 < ε) (e : ε ≤ 1) : Fibres P {q | ¬Separates k ε (N.near q.1) (N.near q.2)} where
  trans := ⟨_, N.limit, fun _ ⟨x, a, b, _⟩ _ ⟨y, _, b', r⟩ _ ⟨z, a'', b'', r'⟩ u v h => (h.mono a a'').not_same e fun E =>
    ((by_contra fun d => u ((Separates.nhds r d p).mono b b') : Same x y) E).trans ((by_contra fun d => v ((Separates.nhds r' d p).mono b' b'') : Same y z) E)⟩
  left _ _ _ _ := mt fun h => h.mono (N.left ..) (N.left ..)
  right _ _ _ := mt fun h => h.comp (N.right ..) (N.right ..)
  levi d t _ _ u v := mt fun h => h.comp (N.levi d t _ u v) (N.levi d t _ u v)
  closed := IsOpen.isClosed_compl <| isOpen_iff_mem_nhds.2 fun _ ⟨U, u, V, v, h⟩ =>
    ((N.eventually_mem u).prod_nhds (N.eventually_mem v)).mono fun _ m => ⟨U, m.1, V, m.2, h⟩
  ne h := by
    obtain ⟨g, E, d⟩ := N.moves
    obtain ⟨z, ⟨x, a, b, -⟩, y, -, b', r⟩ := (N.limit.and ((MeasureTheory.measurePreserving_mul_right _ ((g, 1) : Pos P)).quasiMeasurePreserving.ae N.limit)).exists
    have s := isClosed_same.mem_of_tendsto
      ((tendsto_pure_nhds (SitedFieldEmbedding.comp · (N.act (g, 1))) x).prodMk_nhds (((N.right g z).mono_left a).mono_right b')) (.of_forall fun _ _ => rfl)
    exact h.ge (Set.mem_univ (z, z * (g, 1))) ((Separates.nhds r (fun t => d (x.toEmb.eq_iff.1 ((s E).trans (t E).symm))) p).mono b b')

theorem separates (c : IsCompact C) (c' : IsCompact C') (d : ∀ z ∈ C, ∀ w ∈ C', ¬Twin P z w) (p : 0 < ε) (e : ε ≤ 1) :
    Separates k ε (⨆ z ∈ C, N.near z) (⨆ z ∈ C', N.near z) := by
  refine c.induction_on (p := fun C => Separates k ε (⨆ z ∈ C, N.near z) _) (by simpa using .bot_left) (fun _ _ l h => h.mono (biSup_mono l) le_rfl)
    (fun _ _ a b => (a.sup_left b).mono iSup_union.le le_rfl) fun z m => ?_
  obtain ⟨U, u, h⟩ : Separates k ε (N.near z) (⨆ z ∈ C', N.near z) := by
    refine c'.induction_on (p := fun C => Separates k ε _ (⨆ z ∈ C, N.near z)) (by simpa using .bot_right p.le) (fun _ _ l h => h.mono le_rfl (biSup_mono l))
      (fun _ _ a b => (a.sup_right b).mono le_rfl iSup_union.le) fun w m' => ?_
    obtain ⟨U, u, V, v, h⟩ := not_not.1 (mt (N.fibres p e).twin (d z m w m'))
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (N.eventually_mem v), U, u, V, by simp, h⟩
  exact ⟨_, mem_nhdsWithin_of_mem_nhds (N.eventually_mem u), U, by simp, h⟩

end Germs

end SteinbergForms.Cover.Points
