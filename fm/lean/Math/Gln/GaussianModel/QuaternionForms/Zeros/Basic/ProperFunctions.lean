import Gln.GaussianModel.QuaternionForms.Zeros.Basic.Depth

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

variable {E B B' R R' ι ι' κ J : Type} [VField E] [NRing B] [NRing B'] [NRing R] [NRing R'] [Fintype ι] [Fintype ι'] [Fintype κ]
  {y : Pt B} {K : Set (Pt B)} {U V : Set (Pt R)} {t u f h ψ ψ' : Pt R → ℝ≥0∞} {n m c ε : ℝ≥0} {r : ℝ} {x : Pt R}

theorem isProper_min_add (p : 0 < n) (q : 0 < ε) (h : IsPot U u) : IsProper U t n fun x => min (n * t x) (ε + u x) := ⟨p, ε, q, u, h, fun _ _ => rfl⟩
theorem isProper_min_const (p : 0 < n) (q : 0 < ε) : IsProper U t n fun x => min (n * t x) ε := ⟨p, ε, q, _, .const 0, by simp⟩
theorem isProper_min (q : 0 < ε) : IsProper U t 1 fun x => min (t x) ε := ⟨one_pos, ε, q, _, .const 0, by simp⟩
theorem isProper_mul (p : 0 < n) : IsProper U t n fun x => n * t x := ⟨p, 1, one_pos, _, .const ∞, by simp⟩

namespace IsProper

theorem congr (h : IsProper U t n ψ) (e : EqOn ψ ψ' U) : IsProper U t n ψ' :=
  let ⟨p, ε, q, u, k, r⟩ := h; ⟨p, ε, q, u, k, fun x m => e m ▸ r x m⟩

theorem mono (h : IsProper U t n ψ) (l : V ⊆ U) : IsProper V t n ψ := let ⟨p, ε, q, u, k, r⟩ := h; ⟨p, ε, q, u, k.mono l, fun x m => r x (l m)⟩
theorem le (h : IsProper U t n ψ) (m : x ∈ U) : ψ x ≤ n * t x := let ⟨_, _, _, _, _, r⟩ := h; r x m ▸ min_le_left ..

theorem exists_le (h : IsProper U t n ψ) : ∃ ε > (0 : ℝ≥0), ∀ x ∈ U, n * min (t x) ε ≤ ψ x := by
  obtain ⟨p, ε, q, u, k, r⟩ := h
  refine ⟨ε / n, by positivity, fun x m => ?_⟩
  rw [r x m, mul_min, ← ENNReal.coe_mul, mul_div_cancel₀ _ p.ne']
  exact min_le_min le_rfl le_self_add

theorem const_mul (h : IsProper U t n ψ) (p : 0 < c) : IsProper U t (c * n) fun x => c * ψ x :=
  let ⟨_, ε, _, _, k, r⟩ := h
  ⟨by positivity, c * ε, by positivity, _, k.const_mul (ENNReal.coe_ne_top (r := c)), fun x m => by simp [r x m, mul_min, mul_add, mul_assoc]⟩

theorem eventually (h : IsProper U t n ψ) : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, ∃ u, IsPot U u ∧ ∀ x ∈ U, ψ x = min (n * t x) (ε + u x) := by
  obtain ⟨-, ε, q, u, k, r⟩ := h
  filter_upwards [Ioc_mem_nhdsGT q] with δ l
  obtain ⟨d, rfl⟩ := exists_add_of_le l.2
  exact ⟨_, (IsPot.const d).add k, by simpa [add_assoc] using r⟩

theorem comap (h : IsProper U t n ψ) (φ : R →ᵣ R') {U' : Set (Pt R')} {t' : Pt R' → ℝ≥0∞} (m : MapsTo (Pt.comap φ) U' U)
    (e : ∀ x, t' x = t (x.comap φ)) : IsProper U' t' n fun x => ψ (x.comap φ) :=
  let ⟨p, ε, q, _, k, r⟩ := h; ⟨p, ε, q, _, k.comap φ m, fun x s => e x ▸ r _ (m s)⟩

theorem inf (h : IsProper U t n ψ) (k : IsProper U t m ψ') : IsProper U t (min n m) fun x => min (ψ x) (ψ' x) := by
  obtain ⟨ε, q, ⟨u, a, e⟩, w, b, f⟩ := (eventually_mem_nhdsWithin.and (h.eventually.and k.eventually)).exists
  refine ⟨lt_min h.pos k.pos, ε, q, _, a.min b, fun x s => ?_⟩
  rw [e x s, f x s, ENNReal.coe_min, min_mul, add_min, min_min_min_comm]

theorem min_add (h : IsProper U t n ψ) (q : 0 < ε) (k : IsPot U u) : IsProper U t n fun x => min (ψ x) (ε + u x) :=
  min_self n ▸ (h.inf (isProper_min_add h.pos q k)).congr fun x m => by simp only [← min_assoc, min_eq_left (h.le m)]

variable {Z : Variety B R ι} {i : ι}

theorem isPot (h : IsProper U (Z.depth i) n ψ) : IsPot U ψ :=
  let ⟨_, _, _, _, k, r⟩ := h; (((Z.isPot_depth i).const_mul ENNReal.coe_ne_top).min ((IsPot.const _).add k)).congr fun x m => (r x m).symm

theorem add (h : IsProper U (Z.depth i) n ψ) (k : IsProper U (Z.depth i) m ψ') : IsProper U (Z.depth i) (n + m) fun x => ψ x + ψ' x := by
  obtain ⟨ε, q, ⟨u, a, e⟩, w, b, f⟩ := (eventually_mem_nhdsWithin.and (h.eventually.and k.eventually)).exists
  refine ⟨add_pos h.pos k.pos, ε, q, _, (((Z.isPot_depth i).const_mul (ENNReal.coe_ne_top (r := n))).add b).min (a.add k.isPot), fun x s => ?_⟩
  rw [e x s, _root_.min_add, add_min, ← min_assoc, add_assoc]
  congr 1
  rw [f x s, add_min, add_left_comm, ENNReal.coe_add, add_mul]

protected theorem min (h : IsProper U (Z.depth i) n ψ) (k : IsProper U (Z.depth i) m ψ') :
    IsProper U (Z.depth i) (min n m) fun x => min (ψ x) (ψ' x) := h.inf k

theorem scale (h : Z.Proper y i n ψ) (p : 0 < c) : Z.Proper (y.scale c) i n fun x => c * ψ (x.scale c⁻¹) := by
  obtain ⟨o, ε, q, u, k, r⟩ := h
  have w : 0 < (c : ℝ)⁻¹ := by positivity
  refine ⟨o, c * ε, by positivity, _, (k.scale w (Z.mapsTo_scale y p)).const_mul (ENNReal.coe_ne_top (r := c)), fun x m => ?_⟩
  rw [r _ (Z.mapsTo_scale y p m), mul_min, mul_left_comm]
  simp [Z.depth_scale i w, ENNReal.ofReal_inv_of_pos (x := c) p, ENNReal.mul_inv_cancel_left, p.ne', mul_add]

end IsProper

namespace Variety

variable {Z : Variety B R ι} {i : ι}

theorem depth_eq_of_len {x : Pt R} {d : ℝ≥0∞} (h : ∀ n ξ, Z.Param i n ξ → x.len ξ = n * d) : Z.depth i x = d :=
  let ⟨_, _, _, k⟩ := Z.exists_params i
  (ENNReal.mul_right_inj (by simpa using (k 0).1.pos.ne') ENNReal.coe_ne_top).1 (((k 0).1.len_eq x).symm.trans (h _ _ (k 0).1))

namespace Hom

variable {P : Variety B' R' ι'} (π : Z.Hom P) {y' : Pt B'} {x : Pt R'}

theorem depth_eq (i) (x : Pt R') : P.depth (π.line i) x = Z.depth i (x.comap π.ring) :=
  (depth_eq_of_len fun _ ξ h => (π.param.2 ⟨ξ, h, rfl⟩).len_eq x).symm

theorem mapsTo (e : y'.comap π.base = y) : MapsTo (Pt.comap π.ring) (P.space y') (Z.space y) := fun x m =>
  mem_space.2 ⟨by rw [← e, ← (mem_space.1 m).1]; ext; simp only [Pt.lenTo_comap, π.ring_alg], fun i => π.depth_eq i x ▸ m.2 _⟩

theorem proper (e : y'.comap π.base = y) (k : Z.Proper y i n ψ) : P.Proper y' (π.line i) n fun x => ψ (x.comap π.ring) :=
  k.comap _ (π.mapsTo e) (π.depth_eq i)

theorem coord (e : y'.comap π.base = y) (k : Z.Coord y h) : P.Coord y' fun x => h (x.comap π.ring) := by
  induction k with
  | @divisor b d =>
    exact .divisor (b := fun n => π.ring (b n)) ⟨fun n => π.divides (e ▸ d.divides n), fun n x m s => by simpa using d.precedes n _ (π.mapsTo e m) s⟩
  | add _ _ a b => exact a.add b
  | const_mul _ d a => exact a.const_mul d
  | congr _ q a => exact a.congr fun x m => q (π.mapsTo e m)

theorem monic (e : y'.comap π.base = y) {a} (k : Z.Monic {y} i n a) : P.Monic {y'} (π.line i) n (π.ring a) := by
  obtain ⟨ξ, ϖ, c, p, l, rfl⟩ := k
  subst e
  exact ⟨_, π.base ϖ, π.ring c, π.param.2 ⟨ξ, p, rfl⟩, by simpa using l, by simp [π.ring_alg]⟩

end Hom

variable {W : Variety R R' κ} {P : Variety B R' ι'} {e : κ ⊕ ι ≃ ι'}

theorem IsTower.depth_inl (t : Z.IsTower W P e) (j) (x : Pt R') : P.depth (e (.inl j)) x = W.depth j x :=
  (depth_eq_of_len fun _ _ h => (t.param_inl h).len_eq x).symm

theorem IsTower.depth_inr (t : Z.IsTower W P e) (i) (x : Pt R') : P.depth (e (.inr i)) x = Z.depth i (x.comap W.alg) :=
  (depth_eq_of_len fun _ _ h => (t.param_inr h).len_eq x).symm

theorem IsTower.space_eq (t : Z.IsTower W P e) (y) : P.space y = W.spaces (Z.space y) := by
  have : P.alg = W.alg.comp Z.alg := NHom.ext t.alg
  ext x
  simp only [mem_space, spaces, mem_ofPred_eq, e.surjective.forall, Sum.forall, t.depth_inl, t.depth_inr, Pt.comap_comap, this]
  tauto

theorem IsPower.depth_eq {k A : Type} [OpField k] [NRing A] {T : Line k A} {c x} (h : Z.IsPower T c x) (i) (p : Pt R) :
    Z.depth i p = T.depth (p.comap (x i)) := depth_eq_of_len fun _ _ q => let ⟨_, w, e⟩ := h.param.1 q; e ▸ w.len (p.comap (x i))

end Variety
end QuaternionForms
