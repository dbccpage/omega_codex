import Gln.GaussianModel.SteinbergForms.Theta.Adic.Sections

noncomputable section
namespace SteinbergForms.Theta
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Abelian Matrix MvPowerSeries
open SteinbergRankThree (AdicAction Ordinary ordRank)
open SteinbergRankThree.Half (Cl)
open Fintype (card)
open scoped ComplexOrder

variable {V ι α J : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Finite α] {A : Torus V ι} {σ : Scale} {κ μ : σ → Type} {K K' : Lin} [Tensor K] [Complete K]
  [Tensor K'] [Complete K'] {L : Matrix ι ι ℂ} {H : σ → Matrix ι ι ℂ} {p v w ν ν' : ℝ}

structure Config.Inside (c c' : Config K (Option α)) (p : ℝ) : Prop where
  le (Y) : (c'.comap some).count Y ≤ p * (c.comap some).count Y + (1 - p)
  ge (Y) : c.ker none = ⊥ → p * (c.comap some).count Y ≤ (c'.comap some).count Y
  span (Y) : c.span Y ≤ c'.span Y

namespace Config.Inside
variable {c c' d : Config K (Option α)}

theorem congr (h : c.Inside c' p) (e : c'.Equiv d) : c.Inside d p := ⟨fun Y => e some Y ▸ h.le Y, fun Y => e some Y ▸ h.ge Y, fun Y => e.span_eq Y ▸ h.span Y⟩

theorem of_map (j : SitedFieldEmbedding K K') (h : (c.map j).Inside (c'.map j) p) : c.Inside c' p :=
  ⟨fun Y => by simpa [← map_comap] using h.le fun a => j (Y a), fun Y z => by simpa [← map_comap, z] using h.ge fun a => j (Y a),
    fun Y => by
      have k (c : Config K (Option α)) Z : ((c.map j).span fun a => j (Y a)) ≤ j Z ↔ c.span Y ≤ Z := by rw [span_le, span_le, ← j.map_top, countIn_map, countIn_map]
      exact (k ..).1 ((h.span _).trans ((k ..).2 le_rfl))⟩

theorem squeeze {T : Type} {l : Filter T} [l.NeBot] {p q : T → ℝ} {a b : ℝ} (s : Tendsto p l (𝓝 a)) (t : Tendsto q l (𝓝 b))
    (h : ∀ᶠ x in l, ∃ d, c.Inside d (p x) ∧ c'.Inside d (q x)) (z : c.ker none = ⊥) (Y) : a * (c.comap some).count Y ≤ b * (c'.comap some).count Y + (1 - b) :=
  le_of_tendsto_of_tendsto (s.mul_const _) ((t.mul_const _).add (t.const_sub 1)) (h.mono fun _ ⟨_, u, v⟩ => (u.ge Y z).trans (v.le Y))

end Config.Inside

theorem card_mul_prod_le {ω : ι → ℝ} (p : ∀ i, 0 < ω i) {W Z δ : ℝ} (w : ∀ i, ω i ≤ W) (z : 0 ≤ Z) (d0 : 0 ≤ δ) (S : Finset (ι →₀ ℕ)) (k : ι) (φ : (ι →₀ ℕ) → ℝ)
    (h : ∀ d ∈ S, Finsupp.weight ω d ≤ Z ∧ 0 ≤ φ d ∧ φ d ≤ δ) (e : ∀ d e : ι →₀ ℕ, (∀ j ≠ k, d j = e j) → φ d + e k * ω k = φ e + d k * ω k) :
    S.card * ∏ i, ω i ≤ (δ + W) * (Z + W) ^ (card ι - 1) := by
  classical
  have key := Finset.card_le_card_of_injOn (s := S) (t := Fintype.piFinset fun j => .range (⌊(if j = k then δ else Z) / ω j⌋₊ + 1))
    (fun d j => if j = k then ⌊φ d / ω j⌋₊ else d j) (fun d m => Fintype.mem_piFinset.2 fun j => Finset.mem_range_succ_iff.2 <| by
      have := p j
      dsimp only; split; exacts [by grw [(h d m).2.2], Nat.le_floor ((le_div_iff₀ this).2 ((le_weight p d j).trans (h d m).1))]) fun d m d' m' eq => by
    have o j (n : j ≠ k) : d j = d' j := by simpa [n] using congr($eq j)
    have a : ⌊φ d / ω k⌋₊ = ⌊φ d' / ω k⌋₊ := by simpa using congr($eq k)
    have b := congr(⌊$(e d d' o) / ω k⌋₊)
    simp only [add_div, mul_div_cancel_right₀ _ (p k).ne', Nat.floor_add_natCast (div_nonneg (h _ m).2.1 (p k).le), Nat.floor_add_natCast (div_nonneg (h _ m').2.1 (p k).le)] at b
    ext j; obtain rfl | n := eq_or_ne j k; exacts [by omega, o j n]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 key) (Finset.prod_nonneg fun i _ => (p i).le)).trans ?_
  rw [Fintype.card_piFinset, Nat.cast_prod, ← Finset.prod_mul_distrib]
  refine le_of_le_of_eq (b := ∏ j, if j = k then δ + W else Z + W) ?_ (by rw [Finset.prod_ite, Finset.filter_eq' _ k]; simp [Finset.filter_ne'])
  gcongr with j
  · exact fun j _ => mul_nonneg (by positivity) (p j).le
  have := p j
  split <;> grw [Finset.card_range, Nat.cast_succ, Nat.floor_le (by positivity), ← w j] <;> exact le_of_eq (by field)

namespace Polarised
variable (y : Polarised A) [∀ i, Fintype (κ i)] [∀ i, Fintype (μ i)]

theorem sub_le_of_tendsto [Nonempty ι] {F : ∀ i, κ i → V → MvPowerSeries ι Qbar} (s : Sized κ (card ι) v) {a : V} {r : ℝ → ℝ} (z : 0 ≤ ν) (l : ν ≤ ν')
    (t : ∀ ν, Tendsto (fun i => (Module.finrank Qbar (y.vanishingCombinations F (a, ν) i) / card (κ i) : ℝ)) σ.𝒰 (𝓝 (r ν))) :
    r ν - r ν' ≤ (ν' - ν) * ν' ^ (card ι - 1) / (v * ∏ i, y.weight i) := by
  classical
  obtain ⟨W, w⟩ := Finite.exists_le y.weight
  have u := σ.tendsto_cast.const_div_atTop W
  have P : 0 < ∏ i, y.weight i := Finset.prod_pos fun i _ => y.weight_pos i
  rw [le_div_iff₀ (mul_pos s.1 P)]
  refine (le_of_tendsto_of_tendsto (((t ν).sub (t ν')).mul (s.2.mul_const _)) ((u.const_add (ν' - ν)).mul ((u.const_add ν').pow (card ι - 1))) ?_).trans (by simp)
  filter_upwards [s.nonempty] with i _
  have N : (0 : ℝ) < σ.N i := mod_cast σ.N_pos i
  let S := {d ∈ (finite_weight_lt y.weight_pos (ν' * σ.N i)).toFinset | ν * σ.N i ≤ Finsupp.weight y.weight d}
  have c := card_mul_prod_le y.weight_pos w (mul_nonneg (z.trans l) N.le) (mul_nonneg (sub_nonneg.2 l) N.le) S (Classical.arbitrary ι)
    (Finsupp.weight y.weight · - ν * σ.N i) (fun d m => by simp [S] at m; exact ⟨m.1.le, by linarith, by linarith⟩) fun d e h => by
      have := Fintype.sum_eq_single (f := fun j => d j * y.weight j - e j * y.weight j) _ fun j n => by rw [h j n, sub_self]
      rw [Finset.sum_sub_distrib] at this; simp only [weight_eq]; linarith
  let T : y.vanishingCombinations F (a, ν) i →ₗ[Qbar] S → Qbar := .pi fun d => coeff d.1 ∘ₗ y.pull.toLinearMap ∘ₗ Fintype.linearCombination Qbar (F i · a) ∘ₗ Submodule.subtype _
  have k : (LinearMap.ker T).map (Submodule.subtype _) ≤ y.vanishingCombinations F (a, ν') i := by
    rintro _ ⟨x, h, rfl⟩
    exact y.mem_ideal.2 fun d l => (lt_or_ge _ _).elim (y.mem_ideal.1 x.2 d) fun k => congrFun h ⟨d, by simpa [S] using ⟨l, k⟩⟩
  have k := add_le_add (LinearMap.range T).finrank_le (Submodule.finrank_mono k)
  rw [Submodule.finrank_map_subtype_eq, T.finrank_range_add_finrank_ker, Module.finrank_pi, Fintype.card_coe, ← Nat.cast_le (α := ℝ), Nat.cast_add] at k
  grw [← sub_div, ← mul_assoc, div_mul_div_cancel₀ (by positivity), k, add_sub_cancel_right, div_mul_eq_mul_div, c, ← mul_pow_sub_one Fintype.card_ne_zero,
    mul_div_mul_comm, ← div_pow]
  simp [add_div, N.ne']

theorem tendsto_div_vol (h : 0 < w) (v) : Tendsto (fun t : ℝ => v / A.vol y.Λ (t • y.pol)) (𝓝[>] w) (𝓝 (v / A.vol y.Λ (w • y.pol))) :=
  tendsto_const_nhds.div (by simp only [Torus.vol_smul]; exact (Continuous.tendsto (by fun_prop) w).mono_left nhdsWithin_le_nhds) (A.vol_pos (y.posDef.smul h)).ne'

end Polarised

variable [SteinbergRankThree.Datum] [AdicAction σ K] [∀ i, Fintype (κ i)] [∀ i, Fintype (μ i)] [∀ i, DecidableEq (κ i)] [∀ i, DecidableEq (μ i)] {R : Chart κ}

variable (K) in
theorem Sized.exists_full {g} (h : Sized κ g v) : ∃ R : Chart κ, Full K R := (Theta.exists_full K h.poly h.nonempty Set.countable_empty).imp fun _ => And.right

theorem Full.inside {R' : Chart μ} (f : Full K R) (f' : Full K R') {T : ∀ i, Matrix (μ i) (κ i) Cl} (t : Ordinary T) {g} (s : Sized κ g v) (s' : Sized μ g w)
    {P : Option α → ∀ i, Matrix J (κ i) Cl} {Q : Option α → ∀ i, Matrix J (μ i) Cl} (h : ∀ a, IsRows (P a)) (h' : ∀ a, IsRows (Q a))
    (c : ∀ a, Controls (P a) fun i => Q a i * T i) (d : ∀ a, Controls (fun i => Q a i * T i) (P a)) : (Config.ofRows K R P).Inside (.ofRows K R' Q) (v / w) := by
  refine ⟨f.le_count f' t (s.ratio s') (fun _ => h _) (fun _ => h' _) fun _ => d _, fun Y z => ?_, f.span_le f' t (s.ratio s') (div_pos s.1 s'.1) h h' (fun _ => c _) (d _)⟩
  refine (f.count_le f' t (s.ratio s') (fun a => h (some a)) (fun a => h' (some a)) (fun _ => c _) Y).trans
    (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (div_pos s.1 s'.1).le ?_))
  rw [← rk_eq_zero.2 z, Config.ofRows_ker, f.rk_rowKer (h _)]
  exact sub_le_sub_left (sub_le_sub_left (Adic.share_mono fun x _ k => (d none).kills (by simpa [Adic.Kills] using (h' none).1.1.null k)) _) _

namespace Polarised
variable [A.Algebraic] {y : Polarised A} {num : Qbar →+* Cl} {f : ∀ i, κ i → V → MvPowerSeries ι Qbar}

namespace Basis
variable (b : y.Basis σ w) (h : 0 < w) {Q : Chart fun i => Fin (b.dim i)} (q : Full K Q)
include h q

theorem exists_rowKer_eq_bot (num a) : ∃ ν, rowKer (y.rows num (y.framed b.sec) (a, ν)) K Q = ⊥ :=
  let ⟨ν, e⟩ := b.exists_bot h a
  ⟨ν, rk_eq_zero.1 (tendsto_nhds_unique_of_eventuallyEq (b.monomials.tendsto_rk y num q _) tendsto_const_nhds (e.mono fun _ e => by simp [e]))⟩

omit [∀ i, DecidableEq (κ i)] in
theorem exists_larger (s : y.Sections num b.cls f) : ∃ (r : σ → ℕ) (g : ∀ i, Fin (r i) → _) (T : ∀ i, Matrix (Fin (r i)) (κ i) Qbar), y.Sections num b.cls g ∧
    Sized (fun i => Fin (r i)) (card ι) (A.vol y.Λ (w • y.pol)) ∧ (Ordinary fun i => (T i).map num) ∧ (∀ i a v, f i v a = ∑ u, T i u v • g i u a) ∧
    ∀ R, Full K R → (Config.ofRows K R (y.rows num g)).Equiv (.ofRows K Q (y.rows num (y.framed b.sec))) := by
  have S := s.elim (b.sections num)
  obtain ⟨r, e, T, indep, o, t⟩ := S.exists_basis
  have rel i a v := congr($(t i v) a).trans (Finset.sum_apply ..)
  have size : Sized (fun i => Fin (r i)) (card ι) (A.vol y.Λ (w • y.pol)) := by
    refine ⟨(b.sized h).1, tendsto_of_tendsto_of_tendsto_of_le_of_le' (b.sized h).2 ((b.classes h).tendsto_finrank (y.posDef.smul h)) ?_ ?_⟩
    · filter_upwards [b.indep] with i k
      obtain ⟨Q, -, inv⟩ := y.exists_inverse
      gcongr
      refine (LinearIndependent.fintype_card_le_finrank (R := Qbar) (b := fun v u => T i u (.inr v))
        (.of_comp ((Germ.ofMatrix Q).pull.toLinearMap.compLeft V ∘ₗ Fintype.linearCombination Qbar (Sum.elim (f i) (y.framed b.sec i) ∘ e i)) ?_)).trans (by simp)
      convert k; ext v a : 2; exact (congr((Germ.ofMatrix Q).pull ($(t i (.inr v)) a))).symm.trans (inv _)
    filter_upwards [S.1, (b.classes h).ample (y.posDef.smul h)] with i m a
    have := A.finite_Θ a.1 a.even
    have : Module.Finite Qbar (y.Sec (b.cls i)) := .map ..
    gcongr
    exact (finrank_span_eq_card (indep i)).ge.trans ((Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun _ => m _))).trans (Submodule.finrank_map_le ..))
  refine ⟨r, _, fun i => (T i).submatrix id .inl, S.comp e, size, o.submatrix (fun _ => id) fun _ => .inl, fun i a v => rel i a (.inl v), fun R k α _ p Y => ?_⟩
  obtain ⟨ν, z⟩ := b.exists_rowKer_eq_bot h q num 0
  generalize ((0 : V), ν) = a at z
  have eq a : y.rows num (y.framed b.sec) a = fun i => y.rows num (fun i v => Sum.elim (f i) (y.framed b.sec i) (e i v)) a i * ((T i).map num).submatrix id .inr :=
    funext fun i => jetRows_mul (f := fun i v => Sum.elim (f i) (y.framed b.sec i) (e i v) a.1) (g := (y.framed b.sec · · a.1)) (T := (T i).submatrix id Sum.inr)
      fun v => rel i a.1 (.inr v)
  have := q.inside k (o.submatrix (fun _ => id) fun _ => .inr) (b.sized h) size (P := fun u : Option α => y.rows num _ (u.elim a p)) (Q := fun u => y.rows num _ (u.elim a p))
    (fun _ => ((b.sections num).2 _).isRows y.weight_pos _) (fun _ => ((S.comp e).2 _).isRows y.weight_pos _) (fun _ => by rw [eq]) fun _ => by rw [eq]
  rw [div_self size.1.ne'] at this
  exact le_antisymm ((this.le Y).trans_eq (by rw [one_mul, sub_self, add_zero]; rfl)) ((one_mul _).ge.trans (this.ge Y z))

theorem inside (s : y.Sections num H f) (c : Classes A y.Λ L H) (l : (w • y.pol - L).PosDef) (size : Sized κ (card ι) v) (full : Full K R) (p : Option α → V × ℝ) :
    ((Config.ofRows K R (y.rows num f)).comap p).Inside ((Config.ofRows K Q (y.rows num (y.framed b.sec))).comap p) (v / A.vol y.Λ (w • y.pol)) := by
  obtain ⟨u, U, inv⟩ := ((b.classes h).sub c).exists_invertible l num (Set.finite_range fun a => (p a).1)
  have S := (U.comp fun _ _ => ()).mul s
  simp only [sub_add_cancel] at S
  obtain ⟨r, g, T, G, n, o, t, e⟩ := b.exists_larger h q S
  obtain ⟨R', k⟩ := n.exists_full K
  have eq a : y.rows num (fun i v => u i * f i v) a = fun i => y.rows num g a i * (T i).map num := funext fun i => jetRows_mul (t i _)
  refine (full.inside k o size n (P := fun a => y.rows num f (p a)) (Q := fun a => y.rows num g (p a)) (fun _ => (s.2 _).isRows y.weight_pos _)
    (fun _ => (G.2 _).isRows y.weight_pos _) (fun a => ?_) fun a => ?_).congr ((e R' k).comap p) <;> rw [← eq]
  · exact ((leads_self₂ ..).mul y.weight_pos (U.2 _)).controls
  obtain ⟨v, m, e⟩ := inv _ ⟨a, rfl⟩
  exact (((leads_self₂ ..).mul y.weight_pos m).congr (e.mono fun i e _ _ => by simp only [Pi.mul_apply, ← mul_assoc, e, one_mul])).controls

end Basis

open Classical in
variable (y num K) in
@[irreducible] def adic : Family K V := fun w =>
  if h : ∃ (b : y.Basis σ w) (R : Chart fun i => Fin (b.dim i)), Full K R then .ofRows K h.choose_spec.choose (y.rows num (y.framed h.choose.sec))
  else ⟨∅, Set.countable_empty, fun _ => ⊤, fun _ => Class.top _⟩

variable (y num K) in
theorem exists_adic_eq (h : 0 < w) : ∃ (b : y.Basis σ w) (R : Chart _), Full K R ∧ y.adic K num w = .ofRows K R (y.rows num (y.framed b.sec)) :=
  have e : ∃ (b : y.Basis σ w) (R : Chart fun i => Fin (b.dim i)), Full K R := let ⟨b⟩ := y.nonempty_basis σ h; ⟨b, (b.sized h).exists_full K⟩
  ⟨_, _, e.choose_spec.choose_spec, by rw [adic, dite_eq_left e]⟩

theorem Basis.adic_equiv (b : y.Basis σ w) (h : 0 < w) {Q : Chart _} (q : Full K Q) (num) : (Config.ofRows K Q (y.rows num (y.framed b.sec))).Equiv (y.adic K num w) := by
  intro α _ p Y
  have key (b b' : y.Basis σ w) {Q Q'} (q : Full K Q) (q' : Full K Q') :
      ((Config.ofRows K Q (y.rows num (y.framed b.sec))).comap p).count Y ≤ ((Config.ofRows K Q' (y.rows num (y.framed b'.sec))).comap p).count Y := by
    obtain ⟨ν, z⟩ := b.exists_rowKer_eq_bot h q num 0
    generalize ((0 : V), ν) = a at z
    have t := y.tendsto_div_vol h (A.vol y.Λ (w • y.pol))
    simpa [(b.sized h).1.ne'] using Config.Inside.squeeze t t (c := (Config.ofRows K Q (y.rows num (y.framed b.sec))).comap (·.elim a p))
      (c' := (Config.ofRows K Q' (y.rows num (y.framed b'.sec))).comap (·.elim a p)) (eventually_nhdsWithin_of_forall fun t (l : w < t) =>
      have ⟨B, R, f, _⟩ := y.exists_adic_eq K num (h.trans l)
      have d := sub_smul t w y.pol ▸ y.posDef.smul (sub_pos.2 l)
      ⟨_, B.inside (h.trans l) f (b.sections num) (b.classes h) d (b.sized h) q _, B.inside (h.trans l) f (b'.sections num) (b'.classes h) d (b'.sized h) q' _⟩) z Y
  obtain ⟨b', Q', q', e⟩ := y.exists_adic_eq K num h
  exact e ▸ (key b b' q q').antisymm (key b' b q' q)

variable (y num K) in
theorem excess_adic_ker_le [Nonempty ι] (h : 0 < w) (a) (z : 0 ≤ ν) (l : ν ≤ ν') :
    exc ((y.adic K num w).ker (a, ν)) ((y.adic K num w).ker (a, ν')) ≤ (ν' - ν) * ν' ^ (card ι - 1) / (w ^ card ι * y.size) := by
  obtain ⟨b, Q, q, e⟩ := y.exists_adic_eq K num h
  rw [e, excess_of_ge₂ (by exact ((leads_self₂ ..).mono l).controls.rowKer_le), size, ← mul_assoc, ← Torus.vol_smul]
  exact y.sub_le_of_tendsto (b.sized h) z l fun ν => b.monomials.tendsto_rk y num q (a, ν)

end SteinbergForms.Theta.Polarised
