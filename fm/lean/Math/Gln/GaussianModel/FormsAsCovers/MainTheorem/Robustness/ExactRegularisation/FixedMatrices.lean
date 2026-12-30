import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.ProductAtLevel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.PolytopeMonomials
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.Defs

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Exact
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety RamanujanBound Tests.Filtration Finset Filter Topology Transport Compare
open Grand.Limit (Divisors IsConvex majorant)
open Products.Lat (Divides conv sec_of unit)

variable {P P₀ ι : Type} [Divisors P] [Divisors P₀] {d d₀ : ℕ} [NeZero d] {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {pull : (P₀ → ℝ) → P → ℝ} (f : X₀.Hom X pull) {U : P → ℝ}
  (l : Filter ι) (L : ι → Compare.Level X pull U) {Y : ι → X.Over}

def IsEvenly (w : ℝ) (M : ∀ i, Bool → (Y i).Mod (L i).H) (R : ∀ i, Rel (M i)) : Prop := ∀ ⦃e μ : ℝ⦄, 0 ≤ e → 0 < μ → ∀ δ > 0, ∃ θ > 0,
  ∀ᶠ s in (X.self.nearby (e • U)).comap X.self.embed, ∀ᶠ i in l, ∀ ⦃a b : ℝ × ℝ⦄, (-w, -w) ≤ a → b ≤ (w, w) → a.1 + e + μ ≤ b.1 → a.2 + μ ≤ b.2 →
    Covers.Respects (N := Covers.total (M i)) (L i).p (R i) θ δ ((L i).row a) ((L i).row b) s

def HasVertices (L : Compare.Level X pull U) : Prop := 0 ≤ L.Z.1 ∧ IsConvex L.Z.1 ∧ ∀ ε > 0, ∃ (n : ℕ) (s : Finset (X₀.E n)), s.Nonempty ∧ (∀ ψ ∈ s, ∀ p, X₀.val n p ψ ≤ L.z.1 p) ∧
  ∀ p, ∃ ψ ∈ s, L.Z.1 p - X.val n p (f.exp n ψ) ≤ ε * X.weak p

theorem pull_le (h : IsPull pull) {u v} (l : u ≤ v) : pull u ≤ pull v := fun p => by obtain ⟨q, e⟩ | e := h.apply p <;> rw [e, e]; exact l q

theorem hasVertices_of (L : Compare.Level X pull U) (ins : X₀.NearlyContainsPolytopes) (large : ∃ c > (0 : ℝ), majorant ≤ c • L.z.1) : HasVertices f L := by
  obtain ⟨⟨b, inner⟩, ⟨c, c0, large⟩, C, -, weak⟩ := And.intro (exists_inner ins L.z.2 large) (And.intro large f.weak)
  rw [HasVertices, L.base]
  refine ⟨f.isPull.linear.map_zero.ge.trans (pull_le f.isPull fun p => nonneg_of_mul_nonneg_right ((Divisors.majorant_pos p).le.trans (large p)) c0), f.isPull.convex L.z.2, fun ε pos => ?_⟩
  obtain ⟨k, small⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (|b| * C)).eventually_le_const (u := ε) (by simpa)).exists
  obtain ⟨n, _, ⟨s, ne, rfl⟩, le, near⟩ := inner k
  refine ⟨n, s, ne, fun ψ m p => (le_sup' (X₀.val n p) m).trans (le p), fun p => ?_⟩
  have w := (Divisors.majorant_pos p).le.trans (X.le_weak p)
  specialize weak p
  obtain ⟨q, e⟩ | e := f.isPull.apply p <;> simp only [fun ψ => congrFun (f.val n ψ) p, e] at weak ⊢; swap
  · exact ne.imp fun _ m => ⟨m, by rw [sub_self]; positivity⟩
  have w := (Divisors.majorant_pos q).le.trans (X₀.le_weak q)
  obtain ⟨ψ, m, top⟩ := s.exists_mem_eq_sup' ne (X₀.val n q)
  exact ⟨ψ, m, top ▸ (near q).trans (by grw [← small]; nth_grw 1 [le_abs_self b]; grw [weak]; linarith only)⟩

variable {f} in
theorem HasVertices.exists_close {L : Compare.Level X pull U} (h : HasVertices f L) (I : Finset ℝ) {N : ℝ → P → ℝ} (big : ∀ t ∈ I, 0 < t ∧ IsConvex (N t) ∧ 0 < X.vol (N t)) :
    ∃ (n : ℕ) (s : Finset (X₀.E n)) (B : P → ℝ), s.Nonempty ∧ IsConvex B ∧ B ≤ L.Z.1 ∧ (∀ ψ ∈ s, ∀ p, X₀.val n p ψ ≤ L.z.1 p) ∧
      (∀ p, IsGreatest (.range fun ψ : s => X.val n p (f.exp n ψ)) (B p)) ∧ ∀ t ∈ I, Hodge.AreClose X (N t) (t • B) (t • L.Z.1) := by
  choose t0 cv vol using big
  choose! δ z near using fun t i => X.vol_near (Divisors.add_mem (Divisors.smul_mem (t0 t i).le h.2.1) (cv t i)) (X.vol (N t) / (4 * (d + 1))) (div_pos (vol t i) (by positivity))
  obtain ⟨ε, pos, small⟩ := (I.eventually_all.2 fun t i => eventually_le_nhds (div_pos (z t i) (t0 t i))).exists_gt
  obtain ⟨n, s, ne, under, full⟩ := h.2.2 ε pos
  obtain ⟨B, c, top⟩ : ∃ B, IsConvex B ∧ ∀ p, IsGreatest (.range fun ψ : s => X.val n p (f.exp n ψ)) (B p) :=
    ⟨s.sup' ne fun ψ p => X.val n p (f.exp n ψ), sup'_induction _ _ (fun _ a _ => Divisors.sup_mem a) fun _ _ => Divisors.unit_mem (X.unit ..), fun p => by
      rw [Finset.sup'_apply]
      exact ⟨let ⟨j, i, e⟩ := s.exists_mem_eq_sup' ne (X.val n p <| f.exp n ·); ⟨⟨j, i⟩, e.symm⟩, Set.forall_mem_range.2 fun j => le_sup' (X.val n p <| f.exp n ·) j.2⟩⟩
  have le : B ≤ L.Z.1 := fun p => let ⟨j, e⟩ := (top p).1; e.ge.trans (((f.val n j).trans_le ((pull_le f.isPull (under j j.2)).trans L.base.ge)) p)
  refine ⟨n, s, B, ne, c, le, under, top, fun t i => ?_⟩
  have p := t0 t i
  refine ⟨cv t i, Divisors.smul_mem p.le c, Divisors.smul_mem p.le h.2.1, smul_le_smul_of_nonneg_left le p.le, vol t i, ?_⟩
  have k := (abs_sub_le_iff.1 (near t i _ (Divisors.add_mem (Divisors.smul_mem p.le c) (cv t i)) fun x => by
    obtain ⟨j, m, l⟩ := full x
    have w := (Divisors.majorant_pos x).le.trans (X.le_weak x)
    dsimp; grw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_pos p, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (le x)), ← (top x).2 ⟨⟨j, m⟩, rfl⟩, l, ← mul_assoc,
      (le_div_iff₀' p).1 (small t i)])).2
  rw [le_div_iff₀ (by positivity)] at k; linarith only [k, vol t i]

omit [NeZero d] in
theorem of_nearby {D n φ} {good : X.F → Prop} (h : ∀ᶠ s in (X.self.nearby D).comap X.self.embed, good s) (le : ∀ p, X.val n p φ ≤ D p) : good ((X.chart n).x φ) := by
  refine h.filter_mono (f₁ := pure _) (map_le_iff_le_comap.1 (le_iInf₂ fun ε z => le_principal_iff.2 ?_))
  have k : 0 ≤ ε • X.first := smul_nonneg (le_of_lt z) X.first_nonneg
  exact ⟨1, X.self.all.one k, _, X.self.sec_le (le_add_of_nonneg_right k) (Products.Lat.unit_mem X.self le), by simpa using le_of_lt z, by
    rw [map_one, mul_one]; exact (norm_eq_zero.2 (sub_self _)).trans_le (le_of_lt z)⟩

omit [NeZero d] in
theorem nef_level (L : Compare.Level X pull U) : IsConvex L.p.1 := L.ample.nef

omit [NeZero d] in
theorem ample_level (L : Compare.Level X pull U) (Y : X.Over) : IsAmple (Y.all.rich L.H) L.p := let ⟨δ, p, (c : IsConvex (L.p - δ • (convex P).polar L.H).1)⟩ := L.ample; ⟨δ, p, c⟩

variable {f l L}

set_option maxHeartbeats 1000000 in
theorem eventually_letters (p : Plan) (ins : X.NearlyContainsPolytopes) (big : X.IsBig U) (large : ∃ c > (0 : ℝ), majorant ≤ c • U) (base : ∀ᶠ i in l, HasVertices f (L i))
    {M : ∀ i, Bool → (Y i).Mod (L i).H} {R η ζ y} (akin : Akin f l L 1 η M R) (even : IsEvenly l L 1 M R) (pos : 0 < η) (m : y ∈ Set.Ioc (1 : ℝ) 2) (inv : (1 - ζ) * y = 1) :
    ∀ᶠ i in l, ∃ (κ : Type) (_ : Fintype κ) (τ : _) (w : ℝ → κ → _), p.Letters (y • (L i).p) ((Y i).all.rich (L i).H) ζ τ w ∧ ∀ t ∈ p.steps, 
      ((∃ σ ∈ (Y i).all.sec ↑(t • ζ • y • (L i).p), IsUnit σ ∧ (Y i).all.of (t • ζ • y • (L i).p) σ = τ t) ∧ ∀ k, w t k ∈ Subring.center _) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) (3 / 4), ∀ c : κ → (sites (Y i) (L i).H).consts, defect (M := M i) (R i) (x • (L i).p) (x • (L i).p + t • y • (L i).p) (∑ k, c k * w t k) ≤ .ofReal η := by
  choose! r lo hi using fun t (i : t ∈ p.steps) => exists_rat_btwn (lt_mul_of_one_lt_right (p.steps_mem t i).1 m.1)
  have r0 t i := (p.steps_mem t i).1.trans (lo t i)
  obtain ⟨n, Q, ⟨s, ne, eq⟩, convex, le, close⟩ := exists_inscribed ins big large p.steps (t := id) (u := fun t => (r t - t) / 2) fun t i => ⟨(p.steps_mem t i).1, half_pos (sub_pos.2 (lo t i))⟩
  have := ne.to_subtype
  have top x : IsGreatest (.range fun j : s => X.val n x j) (Q (X.val n x)) := eq ▸
    ⟨let ⟨j, i, e⟩ := s.exists_mem_eq_sup' ne (X.val n x); ⟨⟨j, i⟩, e.symm⟩, Set.forall_mem_range.2 fun j => le_sup' _ j.2⟩
  obtain ⟨J, _, words⟩ := exists_words (.id _) convex top
  choose! φ inside divides using fun t i => words (r t) (mod_cast r0 t i)
  replace inside t i j x : X.val n x (φ t j) ≤ ((r t : ℝ) • U) x := inside t i _ _ (fun k => ((top x).2 ⟨k, rfl⟩).trans (le x)) j
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt pos (Fintype.card J)
  choose! θ θ0 even using fun t i => even (r0 t i).le (half_pos (sub_pos.2 (hi t i))) δ δ0
  filter_upwards [base, akin.const, akin.base, p.steps.eventually_all.2 fun t i => eventually_all.2 fun j => of_nearby (even t i) (inside t i j)]
    with i has keeps base fibre
  obtain ⟨n', s', B, ne', cz, inner, under, top', close'⟩ := has.exists_close p.steps fun t j => ⟨(p.steps_mem t j).1, (close t j).1, (close t j).5⟩
  have Z0 := has.1; choose! q rat using p.rational
  replace keeps := (keeps_iff (M := M i) (T := R i)).2 keeps; have := ne'.to_subtype
  obtain ⟨K, _, words⟩ := exists_words (f.exp n') cz top'
  choose! ψ within divides' using fun t i => words (q t) (Rat.cast_pos.1 ((p.steps_mem t i).1.trans_eq (rat t i).symm))
  simp +contextual only [rat] at within divides'
  have both t (j : t ∈ p.steps) : ∃ τ ∈ (Y i).all.sec ((r t - t) • Q ∘ X.val n), IsUnit τ ∧ ∀ s ∈ (Y i).all.sec ↑(t • (1 - ζ) • y • (L i).p),
      s * τ ∈ (Y i).all.sec ((r t : ℝ) • Q ∘ X.val n + t • B) := by
    obtain ⟨⟨u, a, b, c⟩, v, a', b', c'⟩ := And.intro ((close t j).denominator (Y i)) ((close' t j).denominator (Y i))
    refine ⟨u * v, sec_of ((Y i).all.mul a a') (by module), b.mul b', fun s m => ?_⟩
    rw [← mul_assoc]
    exact c' _ (Divisors.add_mem (Divisors.smul_mem (r0 t j).le convex) (close' t j).2) (((r t + t) / 2) • Q ∘ X.val n + t • (L i).Z.1) (le_of_eq (by module)) _
      (c _ (Divisors.add_mem (Divisors.smul_mem (half_pos (add_pos (r0 t j) (p.steps_mem t j).1)).le convex) (close' t j).3) _
        (le_of_eq (by rw [smul_smul (1 - ζ), inv]; push_cast; rw [(L i).fixed, id]; module)) s m)
  choose! τ narrow isUnit clears using both
  have le' {u v w} (a : u ∈ Set.Icc 0 w) (b : v ≤ w) : u • Q ∘ X.val n + v • (L i).Z.1 ≤ ((w : ℝ) • (L i).p).1 := fun x => by
    have := mul_le_mul_of_nonneg_left (le x) a.1
    simp [(L i).fixed] at this ⊢; linarith [mul_le_mul_of_nonneg_right a.2 (big.nonneg x), mul_le_mul_of_nonneg_right b (Z0 x)]
  refine ⟨J × K, inferInstance, fun t => (Y i).all.of (t • ζ • y • (L i).p) (τ t), fun t k => (Y i).all.of (t • y • (L i).p) (unit (Y i) (φ t k.1) * unit (Y i) (f.exp n' (ψ t k.2))),
    ⟨fun _ _ => of_mem .., fun t j => ?_⟩, fun t j => ?_⟩ <;> have mem : τ t ∈ (Y i).all.sec ↑(t • ζ • y • (L i).p) := (Y i).sec_le (by
      simpa only [zero_smul, add_zero, smul_smul] using le' (u := r t - t) (v := 0) (w := t * (ζ * y)) ⟨(sub_pos.2 (lo t j)).le, by linear_combination hi t j + t * inv⟩
        (by linear_combination hi t j + lo t j + t * inv)) (narrow t j)
  · have c := Divisors.smul_mem (r0 t j).le convex; have z := (close' t j).2; have k := (inv_pos.2 (d.cast_add_one_pos (α := ℝ))).le
    have nef := ((ample_level (L i) (Y i)).smul (one_pos.trans m.1)).smul (p.steps_mem t j).1
    refine ⟨_, (Dom.of_abs (A := (Y i).all.rich (L i).H) (y := 1) nef.nef ((abs_of_nonneg k).trans_le (inv_le_one_of_one_le₀ (by simp)))).congr (one_smul ..) rfl,
      (generates (((divides t j (Y i)).mono (conv (Divisors.smul_mem k z) (by module))).mul ((divides' t j (Y i)).mono (conv (Divisors.smul_mem k c) (by module))) z)
        (Divisors.add_mem c z) ((add_le_add le_rfl (close' t j).4).trans (mul_smul t y (L i).p ▸ le' ⟨(r0 t j).le, (hi t j).le⟩ ((lo t j).trans (hi t j)).le))).mono ?_⟩
    rintro _ ⟨_, ⟨central, deg⟩, rfl⟩
    obtain ⟨s, n, rfl⟩ := exists_of deg
    exact ⟨_, clears t j s n,
      (of_mul n mem (by module)).trans (central.comm _)⟩
  refine ⟨⟨⟨_, mem, isUnit t j, rfl⟩, fun k => ((Y i).all.cen _ (unit (Y i) (φ t k.1) * unit (Y i) (f.exp n' (ψ t k.2)))).2⟩, fun x ⟨x₀, x₁⟩ c => ?_⟩
  obtain ⟨μ, e⟩ : ∃ μ, μ = (t * y - r t) / 2 := ⟨_, rfl⟩
  have := r0 t j; have := hi t j; have := mul_le_mul_of_nonneg_left m.2 (p.steps_mem t j).1.le; have := (p.steps_mem t j).2; have := p.le
  have μ0 : 0 < μ := by linarith
  rw [show x • (L i).p + t • y • (L i).p = (L i).row (x + t * y, x + t * y) by module, show x • (L i).p = (L i).row (x, x) from smul_add ..]
  have u k : (unit (Y i) (φ t k)).1 ∈ (Y i).all.sec ↑((L i).row (x + r t + μ, x + μ) - (L i).row (x, x)) := Products.Lat.unit_mem _ fun a => (inside t j k a).trans (by
    simp [(L i).fixed]; linarith [mul_nonneg μ0.le (big.nonneg a), mul_nonneg μ0.le (Z0 a)])
  have v k : (unit (Y i) (f.exp n' (ψ t k))).1 ∈ (Y i).all.sec ↑((L i).row (x + t * y, x + t * y) - (L i).row (x + r t + μ, x + μ)) := (Y i).sec_le (fun a => by
    rw [show t * y = r t + 2 * μ by linarith]; simp [(L i).fixed]; linarith [mul_nonneg μ0.le (big.nonneg a), mul_nonneg μ0.le (Z0 a),
      mul_le_mul_of_nonneg_left (inner a) (p.steps_mem t j).1.le, mul_le_mul_of_nonneg_right (lo t j).le (Z0 a)]) ((divides' t j (Y i)).mem k)
  have zero k : defect (M := M i) (R i) ((L i).row (x + r t + μ, x + μ)) ((L i).row (x + t * y, x + t * y))
      ((Y i).all.of ((L i).row (x + t * y, x + t * y) - (L i).row (x + r t + μ, x + μ)) (unit (Y i) (f.exp n' (ψ t k)))) ≤ 0 :=
    ENNReal.le_of_forall_pos_le_add fun δ z _ => by
      obtain ⟨θ, z, h⟩ := base (a := (x + r t + μ, x + μ)) (b := (x + t * y, x + t * y)) ⟨by dsimp; linarith, by dsimp; linarith⟩ ⟨by dsimp; linarith, by dsimp; linarith⟩ (p.steps_mem t j).1.le
        (by dsimp; linarith) (by dsimp; linarith [lo t j]) δ z
      replace h := of_nearby h fun a => within t j _ _ (fun k => under k k.2 a) k
      rw [(f.maps n').x] at h
      exact le_of_le_of_eq (defect_le h (nef_level _) z.le (v k)) (by rw [zero_add, ENNReal.ofReal_coe_nnreal])
  refine (keeps.product (x := .ofReal δ) (u := fun k => (Y i).all.of ((L i).row (x + r t + μ, x + μ) - (L i).row (x, x)) (unit (Y i) (φ t k)))
    (fun k => ⟨of_mem .., ?_⟩) (fun k => ⟨of_mem .., zero k⟩) (fun k => ?_) c).trans (by grw [← small.le]; simp [ENNReal.ofReal_mul])
  · exact defect_le (fibre t j k (a := (x, x)) (b := (x + r t + μ, x + μ)) ⟨x₀, x₀⟩ ⟨by dsimp; linarith, by dsimp; linarith⟩ (by simp [e]) (by simp [e])) (nef_level _) (θ0 t j).le (u k)
  · dsimp only; rw [← Subring.mem_center_iff.1 (unit (Y i) (φ t k.1)).2]; exact of_mul (v k.2) (u k.1) (by module)

end FormsAsCovers.Summit.Robustness.Exact
