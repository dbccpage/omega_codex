import Gln.GaussianModel.Ramanujan.FormalSchemes.Germs
import Gln.GaussianModel.Ramanujan.FormalSchemes.Charts.Gluing
import Gln.GaussianModel.Ramanujan.FormalSchemes.Charts.Families

namespace RamanujanBound.Formal.Count
open TopologicalSpace Filter Topology Space
open MvPowerSeries (constantCoeff)
variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed k] {𝔛 : Space k p}

variable (𝔛) in
abbrev Fn := 𝔛.Z → 𝔛.Series

variable {𝔞 𝔟 : 𝔛.Z → Ideal 𝔛.Series} {e l n : ℤ} {x : 𝔛.Z} {f g : Fn 𝔛} {N : ℕ} {U : Opens 𝔛.Z} {φ ψ : 𝔛.Series}

def mod (𝔞 : 𝔛.Z → Ideal 𝔛.Series) (x : 𝔛.Z) (n : ℤ) : Submodule k (Fn 𝔛) where
  carrier := {f | ∃ g, 𝔛.IsGerm n x g ∧ ∀ᶠ y in 𝓝 x, g y - f y ∈ 𝔞 y}
  zero_mem' := ⟨_, .zero, by simp⟩
  add_mem' := fun ⟨_, a, e⟩ ⟨_, b, e'⟩ => ⟨_, a.add b, (e.and e').mono fun _ h => by simpa [add_sub_add_comm] using add_mem h.1 h.2⟩
  smul_mem' c _ := fun ⟨_, a, e⟩ => ⟨_, zero_add n ▸ (IsGerm.const c).mul a, e.mono fun y h => by
    simpa [Algebra.smul_def, mul_sub] using (𝔞 y).mul_mem_left (algebraMap k _ c) h⟩

def sec (𝔞 : 𝔛.Z → Ideal 𝔛.Series) (n : ℤ) : Submodule k (Fn 𝔛) := (⨅ x, mod 𝔞 x n).copy {f | ∀ x, f ∈ mod 𝔞 x n} (by ext; simp)

theorem mod_germ (h : 𝔛.IsGerm n x f) : f ∈ mod 𝔞 x n := ⟨f, h, by simp⟩

theorem mod_mono (h : 𝔞 ≤ 𝔟) : f ∈ mod 𝔞 x n → f ∈ mod 𝔟 x n := fun ⟨g, a, e⟩ => ⟨g, a, e.mono fun y m => h y m⟩

theorem mod_mul (a : f ∈ mod 𝔞 x e) (b : g ∈ mod 𝔞 x n) (h : e + n = l := by first | rfl | (push_cast; ring)) : f * g ∈ mod 𝔞 x l :=
  let ⟨_, a, e⟩ := a; let ⟨_, b, e'⟩ := b; ⟨_, h ▸ a.mul b, (e.and e').mono fun _ h => Ideal.mul_sub_mul_mem _ h.1 h.2⟩

instance : SetLike.GradedMonoid (mod 𝔞 x) where
  one_mem := ⟨_, .const 1, by simp⟩
  mul_mem _ _ _ _ a b := mod_mul a b

theorem sec_mul (a : f ∈ sec 𝔞 e) (b : g ∈ sec 𝔞 n) (h : e + n = l := by first | rfl | (push_cast; ring)) : f * g ∈ sec 𝔞 l :=
  fun x => mod_mul (a x) (b x) h

theorem sec_pow (a : f ∈ sec 𝔞 e) (m : ℕ) (h : m * e = l := by first | rfl | (push_cast; ring)) : f ^ m ∈ sec 𝔞 l :=
  fun x => h ▸ SetLike.pow_mem_graded m (a x)

theorem idealAt_pow_le (h : N ≠ 0) : 𝔛.idealAt ^ N ≤ 𝔛.idealAt := fun _ => Ideal.pow_le_self h

theorem constantCoeff_eq (h : φ - ψ ∈ 𝔛.idealAt x) : φ.constantCoeff = ψ.constantCoeff :=
  (RingHom.sub_mem_ker_iff _).1 <| Ideal.span_le.2 (Set.range_subset_iff.2 fun j =>
    (𝔛.constantCoeff_series ..).trans (𝔛.ev_eq_zero (𝔛.isChart_chart x) _ (Ideal.subset_span ⟨j, rfl⟩))) h

theorem isUnit_iff : IsUnit φ ↔ φ.constantCoeff ≠ 0 := MvPowerSeries.isUnit_iff_constantCoeff.trans isUnit_iff_ne_zero

theorem isUnit_iff_ev {h : x ∈ U} {a : 𝔛.O U} (m : 𝔛.series h a - φ ∈ 𝔛.idealAt x) : IsUnit φ ↔ 𝔛.ev h a ≠ 0 := by
  rw [isUnit_iff, ← constantCoeff_eq m, constantCoeff_series]

open Classical in
noncomputable def spread (a : 𝔛.O U) : Fn 𝔛 := fun y => if h : y ∈ U then 𝔛.series h a else 0

theorem spread_eq (h : x ∈ U) (a : 𝔛.O U) : spread a x = 𝔛.series h a := by simp [spread, h]

theorem isGerm_spread (h : x ∈ U) {a : 𝔛.O U} (m : a ∈ 𝔛.deg U n) : 𝔛.IsGerm n x (spread a) := ⟨U, h, a, m, fun _ h => (spread_eq h a).symm⟩

theorem exists_section (h : f ∈ mod 𝔞 x n) {P : 𝔛.Z → Prop} (v : ∀ᶠ y in 𝓝 x, P y) :
    ∃ U, 𝔛.IsChart U ∧ x ∈ U ∧ (∀ y ∈ U, P y) ∧ ∃ a ∈ 𝔛.deg U n, ∀ y (h : y ∈ U), 𝔛.series h a - f y ∈ 𝔞 y := by
  obtain ⟨g, ⟨V, i, a, m, s⟩, e⟩ := h
  obtain ⟨W, e, o, j⟩ := eventually_nhds_iff.1 (e.and v)
  obtain ⟨U, l, c, i⟩ := 𝔛.exists_chart (U := V ⊓ ⟨W, o⟩) ⟨i, j⟩
  exact ⟨U, c, i, fun y h => (e y (l h).2).2, _, 𝔛.res_mem (l.trans inf_le_left) m, fun y h => by simpa [s] using (e y (l h).2).1⟩

theorem eventually_isUnit (h : f ∈ mod 𝔛.idealAt x n) (u : IsUnit (f x)) : ∀ᶠ y in 𝓝 x, IsUnit (f y) := by
  obtain ⟨U, -, i, -, a, m, s⟩ := exists_section h (eventually_true _)
  exact ((𝔛.basic a).2.eventually_mem ((𝔛.mem_basic m).2 ⟨i, (isUnit_iff_ev (s x i)).1 u⟩)).mono fun y h =>
    let ⟨j, z⟩ := (𝔛.mem_basic m).1 h; (isUnit_iff_ev (s y j)).2 z

theorem mod_vanish (z : N ≠ 0) (hg : g ∈ mod (𝔛.idealAt ^ N) x e) (hf : f ∈ mod (𝔛.idealAt ^ N) x n)
    (h : ∀ y, IsUnit (g y) → f y ∈ 𝔛.idealAt y ^ N) : ∀ᶠ z : ℕ × _ in atTop ×ˢ 𝓝 x, g z.2 ^ z.1 * f z.2 ∈ 𝔛.idealAt z.2 ^ N := by
  obtain ⟨V, -, i, -, a, ma, sa⟩ := exists_section hf (eventually_true _)
  obtain ⟨U, c, i, l, b, mb, sb⟩ := exists_section hg (V.2.eventually_mem i)
  have ma := 𝔛.res_mem (V := U) l ma
  have := 𝔛.eventually_kernel c (𝔛.basic_le b) mb (𝔛.isBasic_basic mb) ma (N := N) <|
    (𝔛.mem_ideal_pow (𝔛.isChart_basic c mb) (𝔛.res_mem _ ma)).2 fun y j => by
      obtain ⟨j, u⟩ := (𝔛.mem_basic mb).1 j
      simpa using add_mem (sa y (l y j)) (h y ((isUnit_iff_ev (idealAt_pow_le z y (sb y j))).2 u))
  filter_upwards [this.prod_mk (U.2.eventually_mem i)] with ⟨m, y⟩ ⟨v, j⟩
  have v := Ideal.mem_map_of_mem (𝔛.series j) v
  rw [Ideal.map_pow, 𝔛.map_ideal_series c, map_mul, map_pow, series_res] at v
  exact SModEq.zero.1 ((((SModEq.sub_mem.2 (sb y j)).pow m).mul (SModEq.sub_mem.2 (sa y (l y j)))).symm.trans (SModEq.zero.2 v))

theorem mod_extend (z : N ≠ 0) (hg : g ∈ mod (𝔛.idealAt ^ N) x e) (hf : ∀ᶠ y in 𝓝 x, IsUnit (g y) → f ∈ mod (𝔛.idealAt ^ N) y n) :
    ∀ᶠ m : ℕ in atTop, ∃ h ∈ mod (𝔛.idealAt ^ N) x (m * e + n), ∀ y, IsUnit (g y) → h y = g y ^ m * f y := by
  classical
  obtain ⟨U, c, i, l, b, mb, sb⟩ := exists_section hg hf
  have un (y j) := isUnit_iff_ev (idealAt_pow_le z y (sb y j))
  have c' := 𝔛.isChart_basic c mb
  obtain ⟨a, ma, sa⟩ := 𝔛.exists_of_isGermMod c' (N := N) (n := n) (F := f) fun y j => let ⟨j, u⟩ := (𝔛.mem_basic mb).1 j; l y j ((un y j).2 u)
  filter_upwards [𝔛.eventually_fraction c (𝔛.basic_le b) mb (𝔛.isBasic_basic mb) ma N] with m ⟨h, mh, v⟩
  refine ⟨fun y => if IsUnit (g y) then g y ^ m * f y else spread h y, ⟨_, isGerm_spread i mh, ?_⟩, by simp +contextual⟩
  filter_upwards [U.2.eventually_mem i] with y j
  split_ifs with u
  · have j' := (𝔛.mem_basic mb).2 ⟨j, (un y j).1 u⟩
    have v := Ideal.mem_map_of_mem (𝔛.series j') v
    simp only [Ideal.map_pow, 𝔛.map_ideal_series c', map_sub, map_mul, map_pow, series_res] at v
    rw [spread_eq j]
    exact SModEq.sub_mem.1 ((SModEq.sub_mem.2 v).symm.trans (((SModEq.sub_mem.2 (sb y j)).pow m).mul (SModEq.sub_mem.2 (sa y j'))))
  · simp

theorem eventually_vanish (hg : g ∈ sec 𝔛.idealAt e) (hf : f ∈ sec 𝔛.idealAt n) (h : ∀ y, IsUnit (g y) → f y ∈ 𝔛.idealAt y) :
    ∀ᶠ m : ℕ in atTop, ∀ y, g y ^ m * f y ∈ 𝔛.idealAt y := by
  rw [← pow_one 𝔛.idealAt] at hg hf
  simpa using Eventually.curry (isCompact_univ.mem_prod_nhdsSet_of_forall fun x _ => mod_vanish one_ne_zero (hg x) (hf x) (by simpa))

theorem eventually_pow_mem (h : f ∈ sec 𝔛.idealAt n) (z : ∀ y, (f y).constantCoeff = 0) : ∀ᶠ m : ℕ in atTop, ∀ y, f y ^ m ∈ 𝔛.idealAt y := by
  simpa using eventually_vanish (f := 1) h (fun _ => SetLike.GradedOne.one_mem) (by simp [isUnit_iff, z])

variable (𝔞) in
def IsCoherent : Prop := ∀ x, 𝔞 x ≤ .span {φ | ∃ n g, 𝔛.IsGerm n x g ∧ (∀ᶠ y in 𝓝 x, g y ∈ 𝔞 y) ∧ g x = φ}

theorem isCoherent_idealAt : IsCoherent 𝔛.idealAt := fun x => Ideal.span_mono <| Set.range_subset_iff.2 fun j =>
  have c := 𝔛.isChart_chart x
  ⟨_, _, isGerm_spread (𝔛.mem_chart x) (𝔛.t_mem j c), ((𝔛.chart x).2.eventually_mem (𝔛.mem_chart x)).mono fun y h => by
    rw [spread_eq h, ← 𝔛.map_ideal_series c h]; exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j, rfl⟩), spread_eq ..⟩

theorem IsCoherent.div (c : IsCoherent 𝔞) (hg : g ∈ mod 𝔞 x e) (r : ∀ᶠ y in 𝓝 x, ∀ φ, g y * φ ∈ 𝔞 y → φ ∈ 𝔟 y) (h : g * f ∈ mod 𝔞 x (e + n)) :
    f ∈ mod 𝔟 x n := by
  obtain ⟨⟨s, hs, es⟩, t, ht, et⟩ := And.intro hg h
  obtain ⟨m, a, v, eq⟩ := Submodule.mem_span_set'.1 (c x (sub_mem et.self_of_nhds ((𝔞 x).mul_mem_right (f x) es.self_of_nhds)))
  choose d G hG mG eG using fun i => (v i).2
  obtain ⟨H, hH, eH⟩ := 𝔛.exists_germs (G := Fin.cons s G) (e := Fin.cons e d) ht (Fin.cases hs hG) <|
    Ideal.mem_span_range_iff_exists_fun.2 ⟨Fin.cons (f x) a, by simp_all [Fin.sum_univ_succ]; ring⟩
  refine ⟨H 0, by simpa using hH 0, ?_⟩
  filter_upwards [r, es, et, eH, eventually_all.2 mG] with y r es et eH mG
  refine r _ ?_
  convert sub_mem (sub_mem et ((𝔞 y).mul_mem_left (H 0 y) es)) (sum_mem (t := .univ) fun i _ => (𝔞 y).mul_mem_left (H i.succ y) (mG i)) using 1
  simp [eH, Fin.sum_univ_succ]; ring

variable (𝔛) in
noncomputable def taylorSeriesFamily : (∀ U, 𝔛.O U) →ₐ[k] Fn 𝔛 := .pi fun x => (𝔛.series (𝔛.mem_chart x)).comp (Pi.evalAlgHom k _ _)

variable {b : ∀ U, 𝔛.O U}

@[simp] theorem constantCoeff_taylorSeriesFamily : (taylorSeriesFamily 𝔛 b x).constantCoeff = 𝔛.value x b := 𝔛.constantCoeff_series ..

theorem series_sub_taylorSeriesFamily (h : 𝔛.IsFamily n b) (c : 𝔛.IsChart U) (i : x ∈ U) : 𝔛.series i (b U) - taylorSeriesFamily 𝔛 b x ∈ 𝔛.idealAt x := by
  obtain ⟨V, l, v, j⟩ := 𝔛.exists_chart (U := U ⊓ 𝔛.chart x) ⟨i, 𝔛.mem_chart x⟩
  simpa [𝔛.map_ideal_series v, taylorSeriesFamily] using Ideal.mem_map_of_mem (𝔛.series j)
    (sub_mem (h.res (l.trans inf_le_left) c v) (h.res (l.trans inf_le_right) (𝔛.isChart_chart x) v))

theorem taylorSeriesFamily_mem (h : 𝔛.IsFamily n b) : taylorSeriesFamily 𝔛 b ∈ sec 𝔛.idealAt n := fun x =>
  have c := 𝔛.isChart_chart x
  ⟨_, isGerm_spread (𝔛.mem_chart x) (h.mem c), ((𝔛.chart x).2.eventually_mem (𝔛.mem_chart x)).mono fun _ i =>
    spread_eq i _ ▸ series_sub_taylorSeriesFamily h c i⟩

theorem isUnit_taylorSeriesFamily (h : 𝔛.IsFamily n b) : IsUnit (taylorSeriesFamily 𝔛 b x) ↔ x ∈ 𝔛.support b := by simp [isUnit_iff, h.mem_support]

theorem sec_frobenius (h : f ∈ sec 𝔛.idealAt n) (N : ℕ) : f ^ p ^ N ∈ sec (𝔛.idealAt ^ N) ((p ^ N : ℕ) * n) := fun x => by
  obtain ⟨g, a, e⟩ := h x
  obtain ⟨t, a, e'⟩ := SetLike.pow_mem_graded (p ^ N) (mod_germ (𝔞 := 𝔛.idealAt ^ N) a)
  refine ⟨t, a, (e.and e').mono fun y h => ?_⟩
  simpa [sub_pow_char_pow] using add_mem h.2 (Ideal.pow_le_pow_right (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le (Ideal.pow_mem_pow h.1 (p ^ N)))

variable (𝔞) in
structure IsCover {m : ℕ} (e : ℕ) (f : Fin m → Fn 𝔛) : Prop where
  pos : 0 < e
  mem (a : Fin m) : f a ∈ sec 𝔞 e
  unit (x : 𝔛.Z) : ∃ a, IsUnit (f a x)

theorem IsCover.pow {m e : ℕ} {f : Fin m → Fn 𝔛} (h : IsCover 𝔞 e f) (z : 0 < N) : IsCover 𝔞 (N * e) (f · ^ N) :=
  ⟨mul_pos z h.pos, fun a => sec_pow (h.mem a) N, fun x => (h.unit x).imp fun _ => .pow N⟩

theorem IsCover.exists_partition {m e : ℕ} {f : Fin m → Fn 𝔛} (c : IsCover 𝔞 e f) : ∃ h : Fin m → Fn 𝔛, ∑ a, h a * f a = 1 := by
  choose a u using c.unit
  exact ⟨fun b y => if b = a y then (u y).unit⁻¹.val else 0, funext fun y => by simp⟩

theorem exists_cover (N : ℕ) {P : 𝔛.Z → 𝔛.Z → Prop} (h : ∀ x, ∀ᶠ y in 𝓝 x, P x y) :
    ∃ (m e : ℕ) (f : Fin m → Fn 𝔛), IsCover (𝔛.idealAt ^ N) e f ∧ ∀ a, ∃ x, ∀ y, IsUnit (f a y) → P x y := by
  obtain ⟨e, m, b, pos, f, -, s, c⟩ := 𝔛.exists_cover (P := fun U => ∃ x, ∀ y ∈ U, P x y) fun x =>
    let ⟨V, e, o, i⟩ := eventually_nhds_iff.1 (h x); ⟨⟨V, o⟩, i, x, e⟩
  have q := pow_pos (Fact.out : p.Prime).pos N
  refine ⟨m, p ^ N * e, (taylorSeriesFamily 𝔛 <| b ·) ^ p ^ N, ⟨mul_pos q pos, fun a => sec_frobenius (taylorSeriesFamily_mem (f a)) N,
    fun x => (c x).imp fun a i => ((isUnit_taylorSeriesFamily (f a)).2 i).pow _⟩, fun a => ?_⟩
  obtain ⟨U, ⟨x, h⟩, l⟩ := s a
  exact ⟨x, fun y u => h y (l ((isUnit_taylorSeriesFamily (f a)).1 ((isUnit_pow_iff q.ne').1 u)))⟩

theorem regular_of_mem {n : ℕ} (h : f ∈ sec 𝔛.idealAt n) : 𝔛.Regular n fun x => (f x).constantCoeff := fun x =>
  let ⟨U, _, i, _, a, m, s⟩ := exists_section (h x) (eventually_true _); ⟨U, i, a, m, fun y j => by simpa using constantCoeff_eq (s y j)⟩

theorem IsCover.eventually_sum {m e w : ℕ} {f : Fin m → Fn 𝔛} (c : IsCover 𝔛.idealAt e f) (pos : 0 < w) (hg : g ∈ sec 𝔛.idealAt w) :
    ∀ᶠ M : ℕ in atTop, ∃ h : Fin m → Fn 𝔛, (∀ a, h a ∈ sec 𝔛.idealAt (M * w - e)) ∧ ∀ y, (g ^ M - ∑ a, h a * f a) y ∈ 𝔛.idealAt y := by
  obtain ⟨M, l, h, d, r, eq⟩ := 𝔛.proper pos c.pos (regular_of_mem hg) (fun a => regular_of_mem (c.mem a)) (by simpa [isUnit_iff] using c.unit)
  obtain ⟨j, r⟩ := (eventually_all.2 fun a => 𝔛.eventually_family (r a)).exists
  choose b fam val using r
  zify at d
  have := eventually_pow_mem (n := p ^ j * (l + e)) (f := (g ^ M) ^ p ^ j - ∑ a, taylorSeriesFamily 𝔛 (b a) * f a ^ p ^ j)
    (sub_mem (sec_pow (sec_pow hg M d.symm) _) (sum_mem fun a _ => sec_mul (taylorSeriesFamily_mem (fam a)) (sec_pow (c.mem a) _))) fun y => by
      have := congrFun eq y
      simp only [Pi.pow_apply] at this
      simp [this, val, sum_pow_char_pow, mul_pow]
  have one := (Fact.out : p.Prime).one_lt
  obtain ⟨i, z⟩ := ((tendsto_pow_atTop_atTop_of_one_lt one).eventually this).exists
  obtain ⟨Q, q⟩ := Nat.exists_eq_add_one.2 (by positivity : 0 < p ^ j * p ^ i)
  filter_upwards [eventually_ge_atTop (M * (Q + 1))] with K le
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le le
  refine ⟨fun a => g ^ K * (taylorSeriesFamily 𝔛 (b a) ^ p ^ i * f a ^ Q), fun a => sec_mul (sec_pow hg K) (sec_mul (sec_pow (taylorSeriesFamily_mem (fam a)) _)
    (sec_pow (c.mem a) Q)) (by zify at q; push_cast; linear_combination l * q + (Q + 1) * d), fun y => ?_⟩
  convert Ideal.mul_mem_left _ (g y ^ K) (z y) using 1
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, sub_pow_char_pow, sum_pow_char_pow, mul_pow, ← pow_mul _ (p ^ j), q, mul_sub,
    Finset.mul_sum]
  exact congrArg₂ _ (by ring) (Finset.sum_congr rfl fun _ _ => by ring)

end RamanujanBound.Formal.Count
