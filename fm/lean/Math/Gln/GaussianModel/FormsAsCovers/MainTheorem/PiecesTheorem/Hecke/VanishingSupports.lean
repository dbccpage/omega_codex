import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.ThickSheafBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.SmallCone

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Hecke
open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Set Transport Grand.GradedComplexes
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests.Space (polar)
variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {Y : X.Over} {t : ℕ → Test H} {h B G G' W : Deg H} {ω : ℝ → ℝ} {r b x : ℝ}
  {E : Y.Cx H} {N : ℕ}

abbrev Killed (G : Deg H) (E : Y.Cx H) : Prop := Kills ((Y.all.cox H).form G) (𝟙 E.obj)

theorem killed_iff (p : 0 ≤ G.1) : Killed G E ↔ Shear.sec (Y.all.cen G 1) G E = 0 := by
  rw [Killed, kills_id, show ((Y.all.cox H).form G).cen = Y.all.cen G 1 from Subtype.ext (ite_eq_left p)]
  exact ⟨fun e => ObjectProperty.hom_ext _ e, congrArg InducedCategory.Hom.hom⟩

theorem Killed.mono (k : Killed G E) (p : 0 ≤ G.1) (l : G.1 ≤ G'.1) : Killed G' E := k.of_dvd ⟨_, ((Y.all.cox H).form_sub p l).symm⟩

theorem exists_supportFrameCostConst (d : ℕ) [NeZero d] : ∃ c, HasFrames d 2 c ∧ ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {H : (convex P).Convex} {Y : X.Over} {h G : Deg H}
    {E : Y.Cx H}, IsAmple (Y.all.rich H) h → 0 ≤ G.1 → Dom (Y.all.rich H) (c⁻¹ • h) G → IsFine {G.1} h E → Killed G E := by
  obtain ⟨C, z, one, -, all⟩ := Frame.exists_sharp d
  obtain ⟨c, f, l⟩ := ((Frame.exists_rounds d 2).and (tendsto_inv_atTop_zero.eventually_le_const (Frame.tiny_spec (d := d) one).1)).exists
  exact ⟨c, f, fun {P _ X H Y h G E} am p dom fine => (killed_iff p).2 <|
    (all ⟨Y.all.rich H, ⟨Y.Cᵐᵒᵖ⟩⟩ h am).choose_spec.kills (D := {G.1}) (by rintro _ rfl; exact ⟨p, G, rfl, dom.of_le am.nef l⟩) fine rfl⟩

variable (d) in
irreducible_def supportFrameCostConst : ℝ := (exists_supportFrameCostConst d).choose

theorem frames : HasFrames d 2 (supportFrameCostConst d) := by rw [supportFrameCostConst]; exact (exists_supportFrameCostConst d).choose_spec.1

variable (d) in
theorem one_le_supportFrameCostConst : 1 ≤ supportFrameCostConst d := frames.1

variable (X) in
abbrev Small (h G : Deg H) : Prop := IsSmall h (supportFrameCostConst d) (X.self.all.rich H) G

theorem Small.dom (s : Small X h G) (n : IsConvex h.1) : Dom (X.self.all.rich H) ((supportFrameCostConst d)⁻¹ • h) G :=
  have := one_le_supportFrameCostConst d; Dom.of_le n s (by gcongr; linarith)

theorem Small.killed (s : Small X h G) (am : IsAmple (X.self.all.rich H) h) (p : 0 ≤ G.1) (f : IsFine {G.1} h E) : Killed G E :=
  (exists_supportFrameCostConst d).choose_spec.2 am p (supportFrameCostConst_def d ▸ s.dom am.nef) f

theorem fine_empty {D} (f : IsFine D h E) : IsFine ∅ h E := ⟨f.1, f.2, f.3.1, nofun⟩

variable (H) in
abbrev nefs : PointedCone ℝ (Deg H) := (convex P).Convex.comap (Deg H).subtype

structure Above (B : Deg H) (r : ℝ) (N : ℕ) (h : Deg H) : Prop where
  out : h - r • (polar H + N • B) ∈ nefs H

theorem Above.mono (a : Above B r N h) (n : B ∈ nefs H) (l : x ≤ r) : Above B x N h :=
  ⟨by convert add_mem a.1 ((nefs H).smul_mem (sub_nonneg.2 l) ((nefs H).add_mem (x := polar H) H.2 (nsmul_mem n N))) using 1; module⟩

theorem Above.of_le {n : ℕ} (a : Above B r N h) (nef : B ∈ nefs H) (p : 0 < r) (l : n ≤ N) : Above B r n h :=
  ⟨by convert add_mem a.1 ((nefs H).smul_mem (mul_nonneg p.le (sub_nonneg.2 (Nat.cast_le.2 l))) nef) using 1; module⟩

theorem Above.polar (a : Above B r N h) (n : B ∈ nefs H) (p : 0 < r) : h - r • polar H ∈ nefs H := by
  convert add_mem a.1 ((nefs H).smul_mem p.le (nsmul_mem n N)) using 1; module

theorem Above.ample (a : Above B r N h) (n : B ∈ nefs H) (p : 0 < r) : IsAmple (Y.all.rich H) h := ⟨r, p, a.polar n p⟩

theorem Above.dom (a : Above B r N h) (p : 0 < r) (q : 0 ≤ x) (k : Dom (Y.all.rich H) (x • B) G) : Dom (Y.all.rich H) ((x / r) • h) (N • G) :=
  ((k.smul N.cast_nonneg).add (.zero ((nefs H).add_mem ((nefs H).smul_mem (div_nonneg q p.le) a.1) ((nefs H).smul_mem (x := Tests.Space.polar H) q H.2)))).congr
    (by match_scalars <;> field)

variable (X t B G W r b) in
def Holds : Prop := ∀ ⦃ω : ℝ → ℝ⦄, Tendsto ω (𝓝[>] 0) (𝓝 0) → ∀ ε > 0, ∀ᶠ N in atTop, ∀ ⦃h⦄, Above B r N h → Small X h (N • G) → ∀ θ ∈ Ioc (0 : ℝ) 1,
  Dom (X.self.all.rich H) (θ • h) (N • W) → ∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx H⦄ ⦃m⦄, IsFine {(N • G).1} h E → HasModulus h ω m E →
    |value (t N) E| ≤ ε * m + b * (along h (N • W) E + θ * size h E)

variable (X t B G) in
def Vanishes : Prop := ∀ r > 0, Holds X t B G 0 r 0

variable (X B r) in
def Always (Φ : ℕ → Deg H → ∀ ⦃Y : X.Over⦄, Stability (Y.Cx H) → Y.Cx H → ℝ → Prop) : Prop :=
  ∀ ⦃ω : ℝ → ℝ⦄, Tendsto ω (𝓝[>] 0) (𝓝 0) → ∀ ε > 0, ∀ᶠ N in atTop, ∀ ⦃h⦄, Above B r N h → ∀ ⦃Y : X.Over⦄ ⦃σ⦄ ⦃E : Y.Cx H⦄ ⦃m⦄, Rounds h 2 (supportFrameCostConst d) σ →
    IsFine ∅ h E → HasModulus h ω m E → Φ N h σ E (ε * m)

variable (d) in
def vanishingSupportConstCost : ℝ := 3 * cost d 2 * supportFrameCostConst d

theorem vanishingSupportConstCost_pos : 0 < vanishingSupportConstCost d := by have := one_le_supportFrameCostConst d; have := cost_twist_constant_pos d 2; unfold vanishingSupportConstCost; positivity

variable (nef : B ∈ nefs H) (pG : 0 ≤ G.1)
include nef pG

theorem Holds.parts (k : Holds X t B G W (2 * r) b) (pW : 0 ≤ W.1) (r0 : 0 < r) (b0 : 0 ≤ b) {c : ℝ} (c0 : 0 < c) : Always X B r fun N h Y σ E ε =>
    Small X h (N • G) → ∀ θ ∈ Ioc (0 : ℝ) 1, Dom (X.self.all.rich H) (θ • h) (N • W) → ∀ ⦃A⦄, IsShare σ E A h (supportFrameCostConst d) c (Y.all.rich H) → Killed (N • G) A →
      |value (t N) A| ≤ ε + vanishingSupportConstCost d * b * (along h (N • W) A + θ * size h A) := fun ω lim ε p => by
  have := vanishingSupportConstCost_pos (d := d); have := one_le_supportFrameCostConst d
  obtain ⟨ω', lim, splits⟩ := exists_splits (X := X) (H := H) (tendsto_modulus lim)
  filter_upwards [k lim (ε / (vanishingSupportConstCost d * c)) (by positivity)] with N k h a Y σ E m f fine mod s θ o dom A sh z
  have am := a.ample (Y := X.self) nef r0
  have two {x : ℝ} {g} (e : Dom (X.self.all.rich H) (x • h) g) : Dom (X.self.all.rich H) (x • (2 : ℝ) • h) g := (e.add (.zero e.nef)).congr
  have pN := nsmul_nonneg pG N
  have am' := a.ample (Y := Y) nef r0
  have parts : Splits {(N • G).1} h 2 (supportFrameCostConst d) A := insert_empty_eq (β := Set (P → ℝ)) (N • G).1 ▸ f.part (Z := N • G)
    (by rintro _ (rfl | ⟨⟨⟩⟩); exact ⟨pN, _, rfl, s.dom am.nef⟩) fine sh.part ((killed_iff pN).1 z) (share_thick sh c0.le am' fine.thick)
  refine (splits (Y := Y) (A := A) (t := t N) (W := N • W) (a := ε / (vanishingSupportConstCost d * c)) am.nef (by positivity) (by positivity) b0 o (nsmul_nonneg pW N) dom parts
    (share_modulus sh c0.le am'.nef mod) (k (h := (2 : ℝ) • h) ⟨by convert add_mem a.1 a.1 using 1; module⟩ (two s) θ o (two dom))).trans_eq ?_
  rw [← vanishingSupportConstCost]; field

theorem Holds.half (k : Holds X t B G W (2 * r) b) (big : X.IsBig H) (pW : 0 ≤ W.1) (r0 : 0 < r) (b0 : 0 ≤ b) : Holds X t B G W r (vanishingSupportConstCost d * b) := fun ω lim ε p => by
  filter_upwards [k.parts nef pG pW r0 b0 one_pos lim ε p] with N k h a s θ o dom Y E m fine mod
  obtain ⟨σ, f⟩ := frames.2 big (a.ample nef r0) Y
  have := Real.two_le_pi
  exact k a f (fine_empty fine) mod s θ o dom ⟨⟨.base, (f.narrow fine.regular).mono⟩, (one_mul _).ge,
    fun _ p _ _ => by simpa using mul_nonneg p (size_nonneg h E), fun _ => id⟩ (s.killed (a.ample nef r0) (nsmul_nonneg pG N) fine)

theorem Holds.down (big : X.IsBig H) (pW : 0 ≤ W.1) (b0 : 0 ≤ b) (n : ℕ) (r0 : 0 < r) (k : Holds X t B G W (2 ^ n * r) b) : Holds X t B G W r (vanishingSupportConstCost d ^ n * b) := by
  have := vanishingSupportConstCost_pos (d := d)
  induction n generalizing r with
  | zero => simpa using k
  | succ n ih => rw [pow_succ', mul_assoc]; exact (ih (by positivity) (by rwa [← mul_assoc])).half nef pG big pW r0 (by positivity)

theorem Vanishes.parts (k : Vanishes X t B G) (r0 : 0 < r) {c : ℝ} (c0 : 0 < c) : Always X B r fun N h Y σ E ε =>
    Small X h (N • G) → ∀ ⦃A⦄, IsShare σ E A h (supportFrameCostConst d) c (Y.all.rich H) → Killed (N • G) A → |value (t N) A| ≤ ε := fun _ lim ε p =>
  ((k _ (by positivity)).parts nef pG le_rfl r0 le_rfl c0 lim ε p).mono fun _ k _ a _ _ _ _ f fine mod s _ sh z => by
    simpa using k a f fine mod s 1 (by simp) (Dom.zero (a.ample (Y := X.self) nef r0).nef).congr sh z

theorem Vanishes.of_large (big : X.IsBig H) (k : ∀ᶠ r in atTop, Always X B r fun N _ _ _ E ε => Killed (N • G) E → |value (t N) E| ≤ ε) : Vanishes X t B G := fun r r0 => by
  obtain ⟨n, k⟩ := (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const r0).eventually k).exists
  refine mul_zero (vanishingSupportConstCost d ^ n) ▸ Holds.down nef pG big le_rfl le_rfl n r0 fun ω lim ε p => (k lim ε p).mono fun N k h a s _ _ _ Y E m fine mod => ?_
  have am := a.ample (Y := X.self) nef (by positivity)
  simpa using k a (frames.2 big am Y).choose_spec (fine_empty fine) mod (s.killed am (nsmul_nonneg pG N) fine)

omit pG in
theorem Above.small (a : Above B r N h) (p : 0 < x) (k : Dom (X.self.all.rich H) (x • B) G) (l : x * (20 * supportFrameCostConst d) ≤ r) : Small X h (N • G) := by
  have := one_le_supportFrameCostConst d
  have r0 : 0 < r := lt_of_lt_of_le (by positivity) l
  exact (a.dom r0 p.le k).of_le (a.ample nef r0).nef (by grw [← l, div_mul_cancel_left₀ p.ne'])

omit nef pG in
variable (X B G) in
def Absorbs : Prop := ∃ x > (0 : ℝ), Dom (X.self.all.rich H) (x • B) G

omit pG in
theorem Absorbs.small (k : Absorbs X B G) : ∀ᶠ r in atTop, ∀ ⦃N h⦄, Above B r N h → Small X h (N • G) :=
  let ⟨_, p, k⟩ := k; (eventually_ge_atTop _).mono fun _ l _ _ a => a.small nef p k l

omit pG in
theorem Absorbs.small_mul (k : Absorbs X B G) (r0 : 0 < r) : ∀ᶠ j : ℕ in atTop, ∀ ⦃N h⦄, Above B r (j * N) h → Small X h (N • G) := by
  obtain ⟨x, p, k⟩ := k
  have := one_le_supportFrameCostConst d
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (x / r)).eventually_le_const (show 0 < (20 * supportFrameCostConst d)⁻¹ by positivity), eventually_gt_atTop 0] with j l j0 N h a
  exact Dom.of_le (a.ample nef r0).nef (((a.dom (Y := X.self) r0 p.le k).smul (x := (j : ℝ)⁻¹) (by positivity)).congr (by module) (by match_scalars; field)) l

theorem Vanishes.add (big : X.IsBig H) (k : Vanishes X t B W) (k' : Vanishes X t B G') (p : 0 ≤ W.1) (p' : 0 ≤ G'.1) (a : Absorbs X B W) (a' : Absorbs X B G')
    (l : G.1 ≤ W.1 + G'.1) : Vanishes X t B G := .of_large nef pG big <| by
  have c : 0 < 145 * supportFrameCostConst d ^ 2 := by have := one_le_supportFrameCostConst d; positivity
  filter_upwards [a.small nef, a'.small nef, eventually_gt_atTop 0] with r s s' r0 ω lim ε e
  filter_upwards [k.parts nef p r0 c lim _ (half_pos e), k'.parts nef p' r0 c lim _ (half_pos e)] with N k k' h a Y σ E m f fine mod z
  have b := f.narrow fine.regular; have := Real.two_le_pi
  obtain ⟨I, Q, K, u, v, c, kQ, kI⟩ := f.exists_image (y := (Y.all.cox H).form (N • W)) (s a) b.above ((f.gentle (s a).neg).below b.below).mono
  obtain ⟨sI, sQ⟩ := f.pieces b.mono u (v.below₂ ((f.gentle (s a).neg).below b.below).mono c.below.mono) c.above
  grw [additive_value _ u, abs_add_le, k a f fine mod (s a) sQ kQ, k' a f fine mod (s' a) sI (kI _ (s' a) ?_)]
  · linarith
  rw [← (Y.all.cox H).form_add (nsmul_nonneg p N) (nsmul_nonneg p' N), ← nsmul_add]
  exact z.mono (nsmul_nonneg pG N) (nsmul_le_nsmul_right l N)

omit nef pG in
theorem loss_form (p : 0 ≤ W.1) : loss h ((Y.all.cox H).form W).g ((Y.all.cox H).form W).x E = along h W E := congrArg (loss h W · E) (ite_eq_left p)

set_option maxHeartbeats 800000 in
theorem Vanishes.holds (big : X.IsBig H) (k : Vanishes X t B G') (p : 0 ≤ W.1) (p' : 0 ≤ G'.1) (l : G.1 ≤ W.1 + G'.1) (r0 : 0 < r) (b0 : 0 ≤ b)
    (s : ∀ ⦃N h⦄, Above B r N h → Small X h (N • W) ∧ Small X h (N • G') ∧ ∀ ⦃Y : X.Over⦄ (E : Y.Cx H), |value (t N) E| ≤ b * size h E) :
    Holds X t B G W r (b * supportFrameCostConst d ^ 2 * cost d 1) := fun ω lim ε e => by
  have := one_le_supportFrameCostConst d; have := cost_twist_constant_pos d 1; have := Real.two_le_pi
  filter_upwards [k.parts nef p' r0 (c := 145 * supportFrameCostConst d ^ 2) (by positivity) lim _ e] with N k h a sG θ ⟨_, _⟩ _ Y E m fine mod
  have am := a.ample (Y := Y) nef r0
  obtain ⟨⟨σ, f⟩, s, s', norm⟩ := And.intro (frames.2 big am Y) (s a)
  have n := f.narrow fine.regular
  obtain ⟨I, Q, K, u, v, c, -, kI⟩ := f.exists_image (y := (Y.all.cox H).form (N • W)) s n.above ((f.gentle s.neg).below n.below).mono
  have : size h Q ≤ supportFrameCostConst d * (supportFrameCostConst d * (cost d 1 * along h (N • W) E)) := by
    grw [f.le_mass, le_add_of_nonneg_left (σ.mass_nonneg K) (a := σ.mass Q), ← σ.mass_iso c.hiIso, ← σ.mass_iso c.loIso, σ.mass_lo_add_hi, f.mass_le, size_res,
      loss_form (nsmul_nonneg p N)]
    gcongr; exact loss_tw am.nef (dom_of_small f.1 am.nef s.neg) ..
  grw [additive_value _ u, abs_add_le, norm Q, this, k a f (fine_empty fine) mod s'
    (f.pieces n.mono u (v.below₂ ((f.gentle s.neg).below n.below).mono c.below.mono) c.above).1 (kI _ s' ?_), ← size_nonneg h E]
  · linarith
  rw [← (Y.all.cox H).form_add (nsmul_nonneg p N) (nsmul_nonneg p' N), ← nsmul_add]
  exact (sG.killed am (nsmul_nonneg pG N) fine).mono (nsmul_nonneg pG N) (nsmul_le_nsmul_right l N)

set_option maxHeartbeats 1600000 in
theorem Vanishes.limit (big : X.IsBig H) (pW : 0 ≤ W.1) (aW : Absorbs X B W) (aG : Absorbs X B G)
    (norm : ∃ a > 0, ∀ ⦃N h⦄, Above B 1 N h → ∀ ⦃Y : X.Over⦄ (E : Y.Cx H), |value (t N) E| ≤ a * size h E)
    (near : ∀ K : ℝ, ∀ η > (0 : ℝ), ∃ (n k : ℕ) (G' : Deg H), K ^ n ≤ η * k ∧ Vanishes X t B G' ∧ 0 ≤ G'.1 ∧ Dom (X.self.all.rich H) ((2 ^ n : ℝ) • B) G' ∧
      G.1 ≤ (η / k) • W.1 + G'.1) : Vanishes X t B G := .of_large nef pG big <| by
  have one := one_le_supportFrameCostConst d; have := vanishingSupportConstCost_pos (d := d); have := cost_twist_constant_pos d 1; have := coneSizeConstCost_nonneg d (supportFrameCostConst d)
  have c : 0 < 145 * supportFrameCostConst d ^ 2 := by positivity
  obtain ⟨a, a0, norm⟩ := norm
  filter_upwards [aW.small nef, aG.small nef, eventually_ge_atTop (20 * supportFrameCostConst d)] with r sW sG large ω lim ε e
  have r1 : 1 ≤ r := by linarith
  obtain ⟨θ, thin, θ0, θ1⟩ := ((((tendsto_modulus lim).const_mul (a * cost d 1 * (1 + cost d 1) * (145 * supportFrameCostConst d ^ 2))).eventually_le_const
    (show _ < ε / 3 by simpa)).and (Ioc_mem_nhdsGT one_half_pos)).exists
  obtain ⟨η, tiny, η0, η1⟩ := ((((show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul (vanishingSupportConstCost d * (a * supportFrameCostConst d ^ 2 * cost d 1) *
    (coneSizeConstCost d (supportFrameCostConst d) + 145 * supportFrameCostConst d ^ 2))).eventually_le_const (show _ * 0 < ε / 3 by simpa)).and (Ioc_mem_nhdsGT θ0)).exists
  obtain ⟨n, k, G', le, van, p', dom, sum⟩ := near (vanishingSupportConstCost d) η η0
  have k0 : (0 : ℝ) < k := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) le) η0.le
  have k1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (Nat.cast_pos.1 k0)
  have pW' : 0 ≤ ((θ / k) • W).1 := smul_nonneg (by positivity) pW
  have small {N h} (a : Above B r N h) (j) (l : j ≤ k) : Small X h (j • N • (θ / k) • W) :=
    (((sW a).smul (x := j * θ / k) (by positivity)).of_le (sW a).nef (y := 1) (by rw [div_le_one k0]; grw [l, θ1]; linarith)).congr
  have holds := Holds.down nef pG big pW' (by positivity) n (r := 2 * r) (by positivity) <|
    van.holds nef pG big pW' p' (sum.trans (add_le_add_left (smul_le_smul_of_nonneg_right (by gcongr) pW) _)) (by positivity) a0.le fun N h ab =>
      have b := ab.mono nef (x := r) (by nlinarith [one_le_pow₀ (M₀ := ℝ) one_le_two (n := n)])
      ⟨one_nsmul (N • (θ / k) • W) ▸ small b 1 (Nat.cast_pos.1 k0), ab.small nef (by positivity) dom (by gcongr 2 ^ n * ?_; linarith), norm (b.mono nef r1)⟩
  filter_upwards [holds.parts nef pG pW' (by positivity) (by positivity) c lim (ε / 3) (by positivity)] with N holds h ab Y σ E m f fine mod z
  have am := ab.ample (Y := Y) nef (by positivity)
  have m0 := (size_nonneg h E).trans mod.size
  have narrow {x : ℝ} (p : 0 < x) : Dom (Y.all.rich H) (x • h) (N • x • W) := ((dom_of_small f.1 am.nef (sW ab)).smul p.le).congr
  obtain ⟨I, T, u, ⟨sI, sT⟩, kT, quiet⟩ := exists_cone_size_le_div f.1 am.nef (y := (Y.all.cox H).form (N • (θ / k) • W)) (small ab) (Nat.cast_pos.1 k0) (f.narrow fine.regular)
  rw [loss_form (nsmul_nonneg pW' N)] at quiet
  rw [← (Y.all.cox H).form_smul (nsmul_nonneg pW' N), show (k : ℝ) • N • (θ / k) • W = N • θ • W by match_scalars; field] at kT
  have pT : 0 ≤ (N • θ • W).1 := nsmul_nonneg (smul_nonneg θ0.le pW) N
  replace kT := size_le_loss f.1 am.nef (Dom.congr (small ab k le_rfl) rfl (show _ = N • θ • W by match_scalars; field)) kT
  grw [loss_form pT, along_le_thinAt am.nef pT (narrow θ0) θ1, (share_modulus sT c.le am.nef mod).thin θ ⟨θ0, by linarith⟩] at kT
  grw [additive_value _ u, abs_add_le, norm (ab.mono nef r1) T, kT, holds ab f fine mod (sG ab) (θ / k) ⟨by positivity, by rw [div_le_one k0]; linarith⟩
    (narrow (by positivity)) sI (sI.kills (sG ab) z), quiet, sI.size_le, mod.size, show θ / k ≤ 1 / k by gcongr; linarith]
  grw [← (div_le_iff₀ k0).2 le] at tiny
  linear_combination m * (thin + tiny)

end FormsAsCovers.Summit.Hecke
