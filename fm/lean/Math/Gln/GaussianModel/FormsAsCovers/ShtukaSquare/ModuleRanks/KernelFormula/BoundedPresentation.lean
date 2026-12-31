import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.LabelledRingModule
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Flatness.Generators

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Formula
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology Submodule
open scoped ENNReal
variable {R 𝔾 ℒ : Type} [Sections R] [Group 𝔾] [MulSemiringAction 𝔾 R] {A B X : Set (ℝ × R)} {a w t T T' D τ C : ℝ} {u v v' m e e' k s : R} {E : Fin 2 → Fin 2 → R}

section
variable (Y : Space R)

abbrev exc (B : Set (ℝ × R)) (w : ℝ) (v : R) (t : ℝ) : ℝ≥0∞ := Y.G (Y.im v t) (Y.ideal B (w + t))

def tri (E : Fin 2 → Fin 2 → R) (v v' m : R) : R := E 0 0 * v + E 1 1 * v' + E 0 1 * m

variable (𝔾) in
def Partners (A B : Set (ℝ × R)) (w : ℝ) : Prop := ∀ (g : 𝔾) ⦃u X t⦄, u ∈ secs Y A w → IsGens X → Takes Y w u X B → t ∈ rationalSubring →
  ∃ u' ∈ secs Y A w, Takes Y w u' (mv g X) B ∧ exc Y B w u t ≤ exc Y B w u' t

variable {Y}

theorem coker_le_iff (x : v ∈ sec R w) (y : v' ∈ sec R w) :
    Y.G (Y.Γ (w + t)) (Y.im v' t ⊔ Y.ideal B (w + t)) ≤ Y.G (Y.Γ (w + t)) (Y.im v t ⊔ Y.ideal B (w + t)) ↔ exc Y B w v t ≤ exc Y B w v' t := by
  rw [← ENNReal.add_le_add_iff_right (Y.ne_top (X' := Y.ideal B (w + t)) (Y.im_le x t)), coker_add _ (Y.im_le x t), ← coker_add _ (Y.im_le y t) (Y.ideal B (w + t)),
    ENNReal.add_le_add_iff_left (Y.ne_top le_rfl)]

theorem tri_mem (pair : IsPair E) (gens : IsGens B) (pass : ∀ p ∈ B, Passes E p.2) (x : v ∈ secs Y B w) (y : v' ∈ secs Y B w) (z : m ∈ secs Y B w) :
    tri E v v' m ∈ secs Y B w :=
  have this (i j) := Takes.of_commute (Y := Y) gens (const_mem (pair.const i j)) fun p m => (pass p m i j).symm
  add_mem (add_mem ((this ..).secs x) ((this ..).secs y)) ((this ..).secs z)

theorem tri_sec (pair : IsPair E) (x : v ∈ sec R w) (y : v' ∈ sec R w) (z : m ∈ sec R w) : tri E v v' m ∈ sec R w :=
  add_mem (add_mem (const_mul_mem (pair.const ..) x) (const_mul_mem (pair.const ..) y)) (const_mul_mem (pair.const ..) z)

theorem tri_mul : tri E v v' m * k = tri E (v * k) (v' * k) (m * k) := by simp only [tri, add_mul, mul_assoc]

theorem tri_tri {u'} (pair : IsPair E) (a : Passes E u) (b : Passes E u') : tri E u u' 0 * tri E v v' m = tri E (u * v) (u' * v') (u * m) := by
  have left {s} (a : Passes E s) (i j x) : s * (E i j * x) = E i j * (s * x) := Commute.left_comm (a i j) x
  simp [tri, add_mul, mul_add, mul_assoc, left a, left b, pair.mul']

theorem exc_tri (pair : IsPair E) (gens : IsGens B) (pass : ∀ p ∈ B, Passes E p.2) (a : Passes E v) (b : Passes E v') (c : Passes E m) {K} (le : K ≤ Y.Γ T)
    (ker : ∀ ξ ∈ K, v' • ξ ∈ cl Y B (w + T)) :
    exc Y B w v T + Y.G (Y.times m K) (Y.im v T ⊔ Y.ideal B (w + T)) + exc Y B w v' T ≤ 2 * exc Y B w (tri E v v' m) T := by
  have kept : Y.Kept E (cl Y B (w + T)) := fun i j => Y.times_le.2 fun ξ x => by
    simpa using (Takes.of_commute (Y := Y) gens (const_mem (pair.const i j)) fun p m => (pass p m i j).symm).smul x
  have fin : Y.G (cl Y B (w + T)) ⊥ ≠ ∞ := (Y.G.closure_left ..).trans_ne gens.ne_top
  have less : Y.G (Y.times m K) (Y.im v T ⊔ Y.ideal B (w + T)) ≤ Y.G (Y.times m (Y.Γ T ⊓ (cl Y B (w + T)).comap (Y.act v'))) (cl Y B (w + T) ⊔ Y.im v T) := by
    refine (Y.G.triangle _ (Y.im v T ⊔ cl Y B (w + T)) _).trans ((add_le_add (Y.G.mono (Y.times_mono (le_inf le (show K ≤ (cl Y B (w + T)).comap (Y.act v') from ker))) (sup_comm ..).le) (Y.G.sup_sup ..)).trans ?_)
    rw [Y.G.self, cl, Y.G.closure_self, add_zero, add_zero]
  grw [less]; simp only [exc, ← G_cl]; clear less ker
  generalize cl Y B (w + T) = Z at kept fin
  have mem (i j) {ξ} (x : ξ ∈ Y.Γ T) : (tri E v v' m * E i j) • ξ ∈ Z ⊔ Y.im (tri E v v' m) T :=
    mem_sup_right (Y.im_mul_const_le _ (pair.const i j) T ⟨ξ, x, rfl⟩)
  have := Y.triangular (W := Z ⊔ Y.im (tri E v v' m) T) pair ((kept.sup ((Y.kept_Γ pair T).times a)).sup (((Y.kept_Γ pair T).inf (kept.comap b)).times c))
    (kept.sup ((Y.kept_Γ pair T).times b)) ?_ ?_
  · simp only [Y.G.sup_left, sup_bot_eq] at this
    exact (ENNReal.add_le_add_iff_left (ENNReal.add_ne_top.2 ⟨fin, fin⟩)).1 (by convert this using 1 <;> ring)
  all_goals
    have rel (i j) : Y.times (E i j) Z ≤ Z ⊔ Y.im (tri E v v' m) T := le_sup_of_le_left (kept i j)
    generalize Z ⊔ Y.im (tri E v v' m) T = W at mem rel
    simp only [tri, add_mul, mul_assoc, a _ _, b _ _, c _ _, pair.mul'] at mem
    simp only [Space.times_sup, sup_le_iff, ← Space.times_mul]
  · refine ⟨⟨rel 0 0, Y.times_le.2 fun ξ x => by simpa using mem 0 0 x⟩, Y.times_le.2 fun ξ x => ?_⟩
    simpa [add_smul, mul_smul] using sub_mem (mem 1 0 x.1) (rel 1 0 ⟨_, x.2, rfl⟩)
  · exact ⟨by simpa [← Space.times_mul, pair.mul] using Y.times_mono (s := E 1 1) (rel 1 1), Y.times_le.2 fun ξ x =>
      ⟨_, mem 1 1 x, by simp [← mul_smul, mul_add, pair.mul']⟩⟩

theorem gain_eq_zero {x y z g : ℝ≥0∞} (h : x + g + y ≤ 2 * z) (fin : x ≠ ∞) (a : x ≤ y) (b : z ≤ x) : g = 0 := by
  grw [← a, b, two_mul, ENNReal.add_le_add_iff_right fin] at h
  exact nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_left fin).1 (h.trans (add_zero _).ge))

theorem exists_pair' (gens : IsGens B) (l : List R) : ∃ E, IsPair E ∧ (∀ p ∈ B, Passes E p.2) ∧ l.Forall (Passes E) :=
  (exists_pair ((gens.count.image Prod.snd).union l.finite_toSet.countable)).imp fun _ h =>
    ⟨h.1, fun p m => h.2 _ (.inl ⟨p, m, rfl⟩), List.forall_iff_forall_mem.2 fun _ m => h.2 _ (.inr m)⟩

theorem Takes.pair {k'} (mem : u ∈ sec R w) (x : u * k ∈ Formula.secs Y B (w + a)) (y : u * k' ∈ Formula.secs Y B w) : Takes Y w u {(a, k), (0, k')} B :=
  .of_gens mem (by simp [x, y])

theorem Takes.apply (h : Takes Y w u X B) (m : (a, k) ∈ X) (mem : k ∈ sec R a) (e : w + a = D := by linarith) : u * k ∈ Formula.secs Y B D :=
  h.secs (mem_ideal_sections m mem)

theorem mv_pair {k'} (g : 𝔾) : mv g {(a, k), (w, k')} = {(a, g • k), (w, g • k')} := Set.image_pair ..

end

namespace Nice
variable {Y : Geometry R} (h : Nice 𝔾 Y C)
include h

theorem exists_best {P : Type} [Nonempty P] (gens : IsGens B) (v : P → R) (mem : ∀ p, v p ∈ sec R w) (closed : ∀ x : ℕ → P, ∀ᶠ L in Y.limits, ∃ p, v p = L (v <| x ·)) (T) :
    ∃ p, ∀ q, exc Y.toSpace B w (v q) T ≤ exc Y.toSpace B w (v p) T := by
  obtain ⟨f, -, lim, range⟩ := exists_seq_tendsto_sInf (Set.range_nonempty fun p => Y.G (Y.Γ (w + T)) (Y.im (v p) T ⊔ Y.ideal B (w + T))) (OrderBot.bddBelow _)
  choose x eq using range
  obtain ⟨L, ⟨p, e⟩, le⟩ := ((closed x).and (h.lim_coker gens lim (eq · |>.le))).exists
  exact ⟨p, fun q => (coker_le_iff (mem q) (mem p)).1 (e ▸ le.trans (sInf_le ⟨q, rfl⟩))⟩

theorem generates (gens : IsGens B) (mem : v ∈ sec R w) (const : e ∈ consts R) (idem : e * e = e) (pos : 0 < τ) (le : C * τ ≤ T)
    (count : exc Y.toSpace B w v τ < Y.G (Y.im e τ) ⊥) {W}
    (each : ∀ σ ∈ sec R τ, v * σ ∈ secs Y.toSpace B (w + τ) → ∀ g : 𝔾, ∀ γ ∈ consts R, Y.G (Y.times (m * γ * e) (Y.im (g • σ) (T - τ))) W = 0) :
    Y.G (Y.im m T) W = 0 := by
  have sub := Y.im_le (mul_const_mem mem const) τ
  obtain ⟨S, near⟩ := exists_finset_near Y.G (Y.ne_top sub) ((Y.G.mono_left (Y.im_mul_const_le v const τ)).trans_lt count)
  obtain ⟨σ, sσ, b, sb, eq, big⟩ := exists_preimage h.strong const v (fun p : S => p.1.1.2) (fun p => w + τ - p.1.1.1) τ
  have rank := pos_of_mul_pos_left ((sub_pos.2 (ENNReal.toReal_strict_mono (Y.ne_top (Y.im_le (const_mem const) τ)) near)).trans_le big) (Y.len_nonneg _)
  replace each := each _ (const_mul_mem const sσ) (eq ▸ sum_mem fun p _ => ideal_sections_mul (gens.secs p.1.2) (sb p))
  refine nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun ε p _ => ?_)
  obtain ⟨N, gen⟩ := h.hom (t := T - τ) pos (by linarith) (lt_min rank (NNReal.coe_pos.2 p))
  obtain ⟨g, γ, gen⟩ := gen _ (const_mul_mem const sσ) (min_le_left ..)
  rw [add_sub_cancel] at gen
  refine (Y.G.triangle ..).trans ((add_le_add ((Y.G.map_le (Y.act m) ..).trans (gen.trans (by simp))) (le_of_eq ?_)).trans (add_comm _ _).le)
  rw [Submodule.map_iSup, Y.G.iSup_eq_zero]; intro i
  have fix : e * g i • (e * σ) = g i • (e * σ) := by rw [smul_mul', h.sym.const _ const, ← mul_assoc, idem]
  have := each (g i) _ (γ i).2
  rw [← Space.times]; simpa only [← Space.times_mul, mul_assoc, fix] using this

theorem exists_generator (hom : Partners 𝔾 Y.toSpace A B w) (gA : IsGens A) (gB : IsGens B) (const : e ∈ consts R) (idem : e * e = e) (pos : 0 < τ) (le : C * τ ≤ T)
    (rτ : τ ∈ rationalSubring) (rT : T ∈ rationalSubring) (count : Y.G (Y.ideal A (w + τ)) (Y.ideal B (w + τ)) < Y.G (Y.im e τ) ⊥) :
    ∃ u ∈ secs Y.toSpace A w, u * (1 - e) ∈ secs Y.toSpace B w ∧ ∀ m ∈ secs Y.toSpace A w, Y.G (Y.im m T) (Y.im u T ⊔ Y.ideal B (w + T)) = 0 := by
  let P := {u // u ∈ secs Y.toSpace A w ∧ u * (1 - e) ∈ secs Y.toSpace B w}
  have : Nonempty P := ⟨0, by simp⟩
  have ce := sub_mem (one_mem _) const
  obtain ⟨⟨u, mu, source⟩, best⟩ := h.exists_best (P := P) gB (·.1) (·.2.1.1) (fun x => by
    filter_upwards [h.closed gA (x · |>.2.1), h.closed gB (x · |>.2.2), lim_mul_const Y (x · |>.1) (1 - e)] with L a b c using ⟨⟨_, a, c ▸ b⟩, rfl⟩) T
  refine ⟨u, mu, source, fun m mm => h.generates gB mu.1 const idem pos le
    (((Y.G.mono_left (Y.times_le.2 (mu.2 (t := τ)))).trans (Y.G.closure_left ..).le).trans_lt count) fun σ sσ ker g γ cγ => ?_⟩
  obtain ⟨u', mu', takes, long⟩ := hom g mu ((IsGens.single (const_mem ce) (zero_mem _)).insert sσ rτ) (.pair mu.1 ker source) rT
  rw [mv_pair, h.sym.const g ce] at takes
  obtain ⟨E, pair, pass, a, b, c⟩ := exists_pair' (gA.union gB) [u, u', m * γ * e]
  refine gain_eq_zero (exc_tri pair gB (pass · <| .inr ·) a b c (by simpa using Y.im_le (h.sym.sec g sσ) (T - τ)) ?_) (Y.ne_top (Y.im_le mu.1 T)) long <|
    best ⟨_, tri_mem pair gA (pass · <| .inl ·) mu mu' (ideal_sections_mul (ideal_sections_mul mm (const_mem cγ) rfl) (const_mem const)), ?_⟩
  · rintro _ ⟨ξ, x, rfl⟩
    exact mul_smul u' (g • σ) ξ ▸ idealSections_smul (takes.apply (.inl rfl) (h.sym.sec g sσ) rfl) x
  · rw [tri_mul]
    exact tri_mem pair gB (pass · <| .inr ·) source (takes.apply (.inr rfl) (const_mem ce)) (by simp [mul_assoc, mul_sub, idem])

theorem exists_general (const : e ∈ consts R) (idem : e * e = e) (ne : e ≠ 0) : ∃ θ > 0, ∀ a > 0, a ∈ rationalSubring → ∃ s ∈ sec R a, ∃ c ∈ consts R,
    ∀ t, a ≤ θ * t → Y.Γ t ≤ cl Y.toSpace {(a, s), (0, c * e)} t := by
  obtain ⟨v, pv, d, vol⟩ := h.ample.volume
  obtain ⟨θ, pθ, one, small⟩ : ∃ θ > (0 : ℝ), θ < 1 ∧ 1 - (1 - θ) ^ d < ‖e‖ :=
    ((eventually_lt_nhds one_pos).and ((Continuous.tendsto (by fun_prop) 0).eventually_lt_const (by simpa))).exists_gt
  have pC := h.pos
  refine ⟨θ / C, by positivity, fun a pa ra => ?_⟩
  obtain ⟨τ, pτ, rfl⟩ : ∃ τ > 0, θ * τ = a := ⟨a / θ, by positivity, by field_simp⟩
  obtain ⟨σ, sσ, unit⟩ := h.ample.unit pa.le
  have mem (i : Option Unit) : i.elim 1 (fun _ => σ) ∈ sec R (i.elim 0 fun _ => θ * τ) := i.rec (const_mem (one_mem _)) fun _ => sσ
  have key (n : ℕ) : ∃ s ∈ sec R (θ * τ), ∃ c ∈ consts R, Y.G (Y.Γ (C * τ)) (Y.im s (C * τ - θ * τ) ⊔ Y.im (c * e) (C * τ)) ≤ .ofReal (1 / (n + 1)) := by
    obtain ⟨q, mix, c, k, l⟩ := exists_mixture h.sym h.strong h.hom mem const idem pτ (S := {C * τ}) (by simp) (by
      simp only [Space.rels, Option.elim, ciSup_const, zero_add, Space.im, Y.times_one]
      rw [Y.len_quot (by simpa using Y.im_le sσ (τ - θ * τ)), Y.len_times unit, Y.len_const const, vol τ pτ, vol _ (by nlinarith), ← one_sub_mul, mul_pow]
      nlinarith [mul_pos pv (pow_pos pτ d)]) (Nat.one_div_pos_of_nat (n := n))
    have : q none = 1 := by
      clear l; induction mix with
      | base => simp
      | mix _ _ pair _ _ a b => simpa [a, b] using pair.sum
    exact ⟨_, mix.mem h.sym mem (some ()), c, k, by simpa [Space.reach, Space.rels, this] using l⟩
  choose s ms c mc key using key
  obtain ⟨L, a, b, mul, unit, le⟩ := ((Y.lim_sec ms).and <| (Y.lim_consts mc).and <| (lim_mul_const Y c e).and <| (Y.lim_const 1).and <|
    h.loose.lim_le (x := fun _ => 1) (y := fun j => cond j s (c · * e)) (t := C * τ) (t' := fun j => cond j (C * τ - θ * τ) (C * τ)) le_rfl fun ε p =>
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p).mono fun n l => by
        simpa [iSup_bool_eq] using (key n).trans (ENNReal.ofReal_le_ofReal l)).exists
  refine ⟨_, a, _, b, fun t l => ?_⟩
  simpa using h.raise (m := 1) (w := 0) (t := t) ((IsGens.single (const_mem (mul_mem b const)) (zero_mem _)).insert a ra) (mul_pos pC pτ)
    (by field_simp at l; linarith) (le_cl.2 (by simpa [ideal_eq, iSup_or, iSup_sup_eq, iSup_bool_eq, mul, unit] using le))

end Nice
end FormsAsCovers.Blur.ModuleRanks.Formula
