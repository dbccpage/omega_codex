import Gln.GaussianModel.Foundations.Moduli.Tripod.SameLimit
import Gln.GaussianModel.Foundations.Moduli.Regular.Limit
import Gln.GaussianModel.Foundations.Moduli.Regular.Tame
import Gln.GaussianModel.Foundations.Statement.Moduli

noncomputable section
namespace GaussianFoundations.Moduli.Tripod
open Lin.Sub Filter Topology Galois Set GaussianFoundations.Flow SmoothCurve
open Lines (Flags)
variable {L L' L'' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] [World L''] [Sheaves L''] [Places L'']
  {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {c : SmoothCurve L} {c' : SmoothCurve L'} {c'' : SmoothCurve L''}
  {x : c.Valued Ω} {x' : c'.Valued Ω} {x'' : c''.Valued Ω} {q r ℓ t : ℝ} {p n : ℕ}

theorem hasPackings (x : c.Valued Ω) : (⊤ : SubField Ω).HasPackings := fun ι _ _ => by
  obtain ⟨Φ, h, m⟩ := c.C.ample.packing ι
  have k {κ : Type} [Finite κ] (f : Mat _ κ) (e : Φ ⊓ ker f = ⊥) : x Φ ⊓ ker f = ⊥ := by
    rw [← x.map_bot, ← e, x.map_inf m (by in_class), x.map_comap _ (by in_class), x.map_bot]
  refine ⟨x Φ, ⟨⟨x (packBase Φ), ?_⟩, by rw [← x.map_map _ m, h.target, x.map_top], k _ h.functional, k _ h.injective⟩, trivial⟩
  rw [← x.map_map _ m, h.packs.map_fst, x.map_pow (x.le (Class.packBase _ m))]

theorem tripod_extend (j : SitedFieldEmbedding Ω Ω') (s) (x : c.Valued Ω) : c.tripod s (c.extend j x) = (c.tripod s x).map (j ·) := by simp [tripod, Rough.map]

theorem extend_shift (j : SitedFieldEmbedding Ω Ω') (ξ) (x : c.Valued Ω) : c.extend j (c.shift ξ x) = c.shift ξ (c.extend j x) := rfl

variable (Ω) in
theorem exists_complete : ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω'), Nonempty (SitedFieldEmbedding Ω Ω') :=
  let ⟨Ω', _, _, Λ, _⟩ := Nullstellensatz.exists_fUltra (hyperfilter ℕ) fun _ => Ω; ⟨Ω', _, ‹_›, ⟨Λ.diagonal⟩⟩

variable (c) in
structure Moved (x : c.Valued Ω) : Prop where
  regular : c.IsRegular x
  exists_free : ∃ ℓ > 0, c.Free ℓ x

namespace Moved

theorem of_hasLength (r : c.IsRegular x) (h : line.HasLength (c.periods x) ℓ) : Moved c x := by
  refine ⟨r, _, half_pos h.pos, fun ξ ⟨a, b⟩ m => ?_⟩
  obtain ⟨n, rfl : ξ = _⟩ := h.dvd _ m
  have : (1 : ℝ) ≤ n := Int.cast_one_le_of_pos (Int.cast_pos.1 (pos_of_mul_pos_left a h.pos.le))
  nlinarith [h.pos]

theorem of_ne_top (r : c.IsRegular x) (h : c.periods x ≠ ⊤) : Moved c x := by
  refine ⟨r, by_contra fun n => h (eq_top_iff.2 fun u _ ι _ B b => ?_)⟩
  let H : AddSubgroup ℝ := Subgroup.toAddSubgroup' (c.periods x)
  have d : Dense (H : Set ℝ) := H.dense_of_not_isolated_zero fun ε p => by_contra fun k =>
    n ⟨_, half_pos p, fun ξ m e => k ⟨ξ, e, m.1, by linarith [m.2]⟩⟩
  exact congrFun (Continuous.ext_on d (g := fun _ => x B) (x.continuous (fun _ => c.alg_tr _ b) ((c.continuous_tr B).comp line.continuous_real))
    continuous_const fun ξ (m : line.real ξ ∈ c.periods x) => m B b) (line.pos u)

theorem shift (m : Moved c x) (ξ) : Moved c (c.shift ξ x) := ⟨m.1.shift ξ, m.2.imp fun _ h => ⟨h.1, h.2.shift ξ⟩⟩
theorem extend (m : Moved c x) (j : SitedFieldEmbedding Ω Ω') : Moved c (c.extend j x) := ⟨m.1.extend j, m.2.imp fun _ h => ⟨h.1, h.2.extend j⟩⟩
theorem embed (σ : PartialFieldEmb c.field Ω) : Moved c (c.embed σ) := ⟨c.isRegular_embed σ, 1, one_pos, c.free_embed σ 1⟩

end Moved

theorem prime_eq {p' n' : ℕ} (h : p.Prime) (h' : p'.Prime) (l : 1 < (p : ℝ) ^ n) (e : (p : ℝ) ^ n = p' ^ n') : p = p' :=
  Nat.prime_eq_prime_of_dvd_pow h h' ((mod_cast e : p ^ n = p' ^ n') ▸ dvd_pow_self p (by rintro rfl; simp at l))

section
variable [Complete Ω] [Complete Ω'] {A A' : Flags Ω}

theorem sameTangent_iff_same : c.SameTangent c' q x x' ↔ Same c.stages c'.stages (c.tripod · x) fun s => (c'.tripod s x').rescale q := .rfl

theorem _root_.GaussianFoundations.Moduli.SmoothCurve.SameTangent.symm (h : c.SameTangent c' q x x') (p : 0 < q) : c'.SameTangent c q⁻¹ x' x := by
  simpa [sameTangent_iff_same, p.ne'] using (sameTangent_iff_same.1 h).symm.rescale (inv_pos.2 p)

theorem sameTangent_extend [ByRanks] (j : SitedFieldEmbedding Ω Ω') : c.SameTangent c' q (c.extend j x) (c'.extend j x') ↔ c.SameTangent c' q x x' := by
  simp only [sameTangent_iff_same, tripod_extend, ← Rough.map_rescale, Same.map_iff]

theorem _root_.GaussianFoundations.Moduli.SmoothCurve.IsTangent.map [Theory] (h : c.IsTangent x A) (j : SitedFieldEmbedding Ω Ω') : c.IsTangent (c.extend j x) (A.map j) :=
  ⟨((Lines.Theory.out Ω).isLine_map j).2 h.1, fun ε p => (h.2 ε p).mono fun F h => h.mono fun s h => by
    rw [tripod_extend, Truncations.map j A F]; exact h.map j⟩

variable [Converges]

theorem Moved.sameTangent_shift (m : Moved c x) (ξ) : c.SameTangent c (Real.exp ξ) x (c.shift ξ x) := fun _ p =>
  let ⟨_, l, f⟩ := m.2; (Converges.out c ξ l p).mono fun _ h => h _ x m.1 f

theorem Moved.refl (m : Moved c x) : c.SameTangent c 1 x x := by
  have e (s) : c.tripod s (c.shift 0 x) = c.tripod s x := by simp only [tripod, shift_apply, flow, real_zero, c.tr_one]
  simpa only [SameTangent, e, Real.exp_zero] using m.sameTangent_shift 0

theorem Moved.cauchy (m : Moved c x) : Same c.stages c.stages (c.tripod · x) (c.tripod · x) := by
  simpa using sameTangent_iff_same.1 m.refl

variable [Theory]

theorem _root_.GaussianFoundations.Moduli.SmoothCurve.SameTangent.trans (h : c.SameTangent c' q x x') (h' : c'.SameTangent c'' r x' x'')
    (m : Moved c x) (m' : Moved c' x') (m'' : Moved c'' x'') (p : 0 < q) (p' : 0 < r) : c.SameTangent c'' (r * q) x x'' :=
  Same.trans (hasPackings x) m.cauchy (m'.cauchy.rescale p) (m''.cauchy.rescale (mul_pos p' p)) h
    (by simpa using (sameTangent_iff_same.1 h').rescale p)

theorem Moved.isTangent_iff (m : Moved c x) : c.IsTangent x A ↔ A.IsLine ∧ Same c.stages atTop (c.tripod · x) (truncate A) := by
  refine ⟨fun ⟨a, h⟩ => ⟨a, .symm (.of_frequently (hasPackings x) (cauchy_truncate A) m.cauchy fun ε p k => ?_)⟩,
    fun h => ⟨h.1, fun ε p => (h.2.symm ε p).curry.mono fun _ h => h.mono fun _ => .symm⟩⟩
  obtain ⟨F, h, k⟩ := ((h ε p).and k.curry).exists; obtain ⟨s, h, k⟩ := (h.and k).exists; exact k h.symm

theorem sameTangent_iff (m : Moved c x) (m' : Moved c' x') (h : c.IsTangent x A) (h' : c'.IsTangent x' A') (p : 0 < q) :
    c.SameTangent c' q x x' ↔ A.HasGraph (A'.rescale q) := by
  obtain ⟨_, a⟩ := m.isTangent_iff.1 h; obtain ⟨_, b⟩ := m'.isTangent_iff.1 h'
  have k := hasPackings x; have u := m.cauchy; have v := m'.cauchy.rescale p; have s := cauchy_truncate A; have t := (cauchy_truncate A').rescale p
  rw [hasGraph_rescale_iff p]
  exact ⟨fun h => .trans k s u t a.symm (.trans k u v t h (b.rescale p)), fun h => Same.trans k u s v a (.trans k s t v h (b.rescale p).symm)⟩

theorem Moved.exists_tangent (m : Moved c x) : ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (j : SitedFieldEmbedding Ω Ω') (A : Flags Ω'),
    c.IsTangent (c.extend j x) A ∧ MadeOver Ω A :=
  let ⟨Ω', _, _, j, A, a, i, h⟩ := HasLimits.out c.stages (c.tripod · x) (hasPackings x) m.cauchy
  ⟨Ω', _, _, j, A, ⟨a, by simpa only [tripod_extend]⟩, i⟩

theorem Moved.period (m : Moved c x) (h : c.SameTangent c q x x) (l : 1 < q) : ∃ p n : ℕ, p.Prime ∧ q = p ^ n ∧ c.SameTangent c p x x := by
  obtain ⟨Ω', _, _, j, A, a, -⟩ := m.exists_tangent
  have := a.1; have e {q} (p : 0 < q) := (sameTangent_extend j).symm.trans (sameTangent_iff (m.extend j) (m.extend j) a a p)
  obtain ⟨p, n, k, f⟩ := (Lines.Theory.out Ω').period l ((e (by linarith)).1 h)
  exact ⟨p, n, k.1, f, (e (mod_cast k.1.pos)).2 k.2⟩

theorem Moved.char_unique {p' : ℕ} (m : Moved c x) (k : p.Prime) (k' : p'.Prime) (h : c.SameTangent c p x x) (h' : c.SameTangent c p' x x) :
    p = p' := by
  obtain ⟨Ω', _, _, j, A, a, -⟩ := m.exists_tangent
  have := a.1; have e {q} (p : 0 < q) := (sameTangent_extend j).symm.trans (sameTangent_iff (m.extend j) (m.extend j) a a p)
  exact (Lines.Theory.out Ω').char_unique ⟨k, (e (mod_cast k.pos)).1 h⟩ ⟨k', (e (mod_cast k'.pos)).1 h'⟩

theorem Moved.exists_shift (m : Moved c x) (m' : Moved c' x') (k : p.Prime) (h : c.SameTangent c p x x) (h' : c'.SameTangent c' p x' x') :
    ∃ ξ, c.SameTangent c' 1 x (c'.shift ξ x') := by
  obtain ⟨Ω₁, _, _, j, A, a, -⟩ := m.exists_tangent; obtain ⟨Ω₂, _, _, j', A', b, -⟩ := (m'.extend j).exists_tangent
  replace a := a.map j'; have := a.1; have := b.1; have u := (m.extend j).extend j'; have v := (m'.extend j).extend j'
  rw [← sameTangent_extend j, ← sameTangent_extend j'] at h h'
  obtain ⟨q, p, g⟩ := (Lines.Theory.out Ω₂).same ⟨k, (sameTangent_iff u u a a (mod_cast k.pos)).1 h⟩
    ⟨k, (sameTangent_iff v v b b (mod_cast k.pos)).1 h'⟩
  rw [← sameTangent_iff u v a b p, sameTangent_extend, sameTangent_extend] at g
  exact ⟨-q.log, by simpa [Real.exp_neg, Real.exp_log p, p.ne'] using g.trans (m'.sameTangent_shift (-q.log)) m m' (m'.shift _) p (Real.exp_pos _)⟩

theorem Moved.of_period (m : Moved c x) (h : line.real t ∈ c.periods x) : c.SameTangent c (Real.exp t) x x := by
  have k (n φ) : c.Alg (c.kernel n φ) := c.alg_K _ _
  have g (s a) : c.Alg (c.germ s a) := k _ _
  have g' (s a) : c.Alg (perm c.second (c.germ s a)) := c.alg_perm.2 (g s a)
  have o (s w) : c.Alg (c.order s w) := (c.closed_alg _).mem_of_tendsto (Flag.tendsto_lub _) <| .of_forall fun _ =>
    Class.finsetSup _ fun _ _ => Class.tens _ (g _ _) (g' _ _)
  have d (s a) : c.Alg (c.diagonal s a) := c.alg_of_const (c.σ.const_Γ _ _)
  have e (s) : c.tripod s (c.shift t x) = c.tripod s x := by
    simp only [tripod, shift_apply, flow, h _ (o _ _), h _ (d _ _), h _ (Class.bot _), h _ (Class.left _ (g _ _)), h _ (Class.right _ (g' _ _))]
  simpa only [SameTangent, e] using m.sameTangent_shift t

theorem Moved.of_pow (m : Moved c x) (k : p.Prime) (l : 0 < Real.log (p ^ n)) (h : line.real (Real.log (p ^ n)) ∈ c.periods x) :
    c.SameTangent c p x x := by
  have l := (Real.log_pos_iff (by positivity)).1 l
  obtain ⟨p', n', k', e, s⟩ := m.period (Real.exp_log (one_pos.trans l) ▸ m.of_period h) l
  rwa [prime_eq k k' l e]

theorem hasChar_of_hasLength (r : c.IsRegular x) (a : c.IsTangent x A) (k : p.Prime) (h : line.HasLength (c.periods x) (Real.log (p ^ n))) :
    A.HasChar p :=
  have m := Moved.of_hasLength r h; let ⟨_, u, e⟩ := h.mem
  ⟨k, (sameTangent_iff m m a a (mod_cast k.pos)).1 (m.of_pow k h.pos (e ▸ u))⟩

theorem Moved.exists_shift_of_period (m : Moved c x) (m' : Moved c' x') (l : 0 < t) (h : line.real t ∈ c.periods x)
    (h' : line.real t ∈ c'.periods x') : ∃ ξ, c.SameTangent c' 1 x (c'.shift ξ x') := by
  obtain ⟨p, n, k, e, s⟩ := m.period (m.of_period h) (by simpa)
  rw [← Real.log_exp t, e] at l h'; exact m.exists_shift m' k s (m'.of_pow k l h')

end

variable [Converges] [Theory]

theorem Moved.exists_pow (m : Moved c x) (l : 0 < t) (h : line.real t ∈ c.periods x) : ∃ p n : ℕ, p.Prime ∧ t = Real.log (p ^ n) := by
  obtain ⟨Ω', _, _, ⟨j⟩⟩ := exists_complete Ω
  obtain ⟨p, n, k, e, -⟩ := (m.extend j).period ((m.extend j).of_period ((c.sameType_extend j x).periods ▸ h)) (by simpa)
  exact ⟨p, n, k, by rw [← e, Real.log_exp]⟩

theorem Moved.free (m : Moved c x) (l : ℓ < Real.log 2) : c.Free ℓ x := fun t ⟨a, b⟩ h => by
  obtain ⟨p, n, -, rfl⟩ := m.exists_pow a h
  have : 1 < p ^ n := mod_cast (Real.log_pos_iff (by positivity)).1 a
  exact (b.trans_lt l).not_ge (Real.log_le_log two_pos (mod_cast this))

instance primePowers : PrimePowers := ⟨fun _ _ _ _ _ r h => let ⟨_, u, e⟩ := h.mem; (Moved.of_hasLength r h).exists_pow h.pos (e ▸ u)⟩

theorem Moved.isTangent_shift [Complete Ω] {A A' : Flags Ω} (m : Moved c x) (a : c.IsTangent x A) (ξ) :
    c.IsTangent (c.shift ξ x) A' ↔ A'.IsLine ∧ A.HasGraph (A'.rescale (Real.exp ξ)) := by
  have m' := m.shift ξ; have p := Real.exp_pos ξ
  refine ⟨fun b => ⟨b.1, (sameTangent_iff m m' a b p).1 (m.sameTangent_shift ξ)⟩, fun ⟨b, g⟩ => m'.isTangent_iff.2 ⟨b, ?_⟩⟩
  obtain ⟨_, a⟩ := m.isTangent_iff.1 a; have k := hasPackings x; have t := (cauchy_truncate A').rescale p
  simpa using (Same.trans k (m'.cauchy.rescale p) m.cauchy t (sameTangent_iff_same.1 (m.sameTangent_shift ξ)).symm
    (.trans k m.cauchy (cauchy_truncate A) t a ((hasGraph_rescale_iff p).1 g))).rescale (inv_pos.2 p)

end GaussianFoundations.Moduli.Tripod
