import Gln.GaussianModel.Varieties.CycleClasses.Tests
import Gln.GaussianModel.Varieties.CycleClasses.BoundedFamilies
import Gln.GaussianModel.Varieties.CycleClasses.OperationLaws

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GaussianVarieties.Class
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Function CategoryTheory Family
open Fintype (card)

variable {F R : Type} {J : Type*} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {X Y : Variety Qbar} {S T : Blocks} [e : Embedded X S] [e' : Embedded Y T]
  {γ : Germs F R} {μ : ℕ → X.Rep R → ℝ} {A B C M : Family X R ℕ} {w N : ℕ → ℝ} {g : ℤ}

omit e in
theorem twist_nil (M : X.Rep R) (d : X.G) : M.twist ((0 : ℤ) • d) = M := by
  have : M.toMod.twist ((0 : ℤ) • d) = M.toMod := by obtain ⟨⟨⟩⟩ := M; unfold Mod.twist; congr 1; simp
  exact (Variety.Rep.mk.injEq ..).mpr ⟨this, .rfl⟩

variable (γ) in
structure Mild (Φ : ℕ → X.Rep R ⥤ Y.Rep R) (N : ℕ → ℝ) : Prop where
  pos (i) : 0 < N i
  additive (i) : (Φ i).Additive
  spaced (i) (M : X.Rep R) [Spaced M] : Spaced ((Φ i).obj M)
  seq (i) {A B C : X.Rep R} : Seq A B C → Seq ((Φ i).obj A) ((Φ i).obj B) ((Φ i).obj C)
  small (o : Order (Case R X)) : SmallFrom o 0 (axesAt X γ Case.stage) ⟨Case.B⟩ →
    ∀ j ≥ (0 : ℤ), o fun c => dim ((Φ c.stage).obj c.B) (j • (axesAt Y γ Case.stage c).deg) / N c.stage
  regular (o b : Order (Case R X)) : Absorbs γ o b Case.stage → RegularFrom o 0 (axesAt X γ Case.stage) ⟨Case.B⟩ → SmallFrom b 0 (axesAt X γ Case.stage) ⟨Case.B⟩ →
    ∀ j ≥ (0 : ℤ), o fun c => defect ((Φ c.stage).obj c.B) (axesAt Y γ Case.stage c).form (j • (axesAt Y γ Case.stage c).deg) / N c.stage

namespace Mild
variable {Φ : ℕ → X.Rep R ⥤ Y.Rep R} (t : Mild γ Φ N) {o b : Order J} {f : J → ℕ} {M : Family X R J}

variable (f M) in
def obj : Family Y R J := { obj x := (Φ (f x)).obj (M x), spaced _ := t.spaced .. }

private abbrev case (f : J → ℕ) (M : Family X R J) (x : J) : Case R X := ⟨f x, _, M x, _, seq_ker (𝟙 _) surjective_id, .of Unit⟩

theorem smallFrom (s : M.SmallFrom o 0 (axesAt X γ f)) : (t.obj f M).SmallFrom (o.times (N ∘ f)) 0 (axesAt Y γ f) := fun j l =>
  (o.times_iff fun _ => t.pos _).2 (t.small (o.along (case f M)) s j l)

theorem regularFrom (k : Absorbs γ o b f) (r : M.RegularFrom o 0 (axesAt X γ f)) (s : M.SmallFrom b 0 (axesAt X γ f)) :
    (t.obj f M).RegularFrom (o.times (N ∘ f)) 0 (axesAt Y γ f) := fun j l =>
  (o.times_iff fun _ => t.pos _).2 (t.regular (o.along (case f M)) (b.along (case f M)) (fun _ _ p q r => k p q r) r s j l)

include t in
theorem gauge {μ : ℕ → Y.Rep R → ℝ} (h : Gauge γ μ) : Gauge γ fun i M => μ i ((Φ i).obj M) / N i := by
  have div {o : Order (Case R X)} {u v : _ → ℝ} (a : o.times (N ∘ Case.stage) (|u ·|)) (e : ∀ c, v c = u c / N c.stage) : o (|v ·|) :=
    o.le ((o.times_iff fun _ => t.pos _).1 a) fun c => by rw [e, abs_div, abs_of_pos (t.pos _)]
  refine ⟨fun o s => div (h.small (t.smallFrom s)) (by simp only [twist_nil, obj, implies_true]), fun o b k a c s => ?_⟩
  have r : RegularFrom o 0 (axesAt X γ Case.stage) ⟨Case.B⟩ := fun j l => o.le (o.add (c j l) (a j l)) fun x => (x.seq.defect ..).2.1
  refine ⟨div (h.add k.times (fun c => t.seq _ c.seq)
    (t.regularFrom k a fun j l => b.le (s j l) fun c => (le_add_of_nonneg_right (dim_nonneg ..)).trans (c.seq.dim _).ge)
    (t.regularFrom k c fun j l => b.le (s j l) fun c => (le_add_of_nonneg_left (dim_nonneg ..)).trans (c.seq.dim _).ge) (t.smallFrom s))
    fun _ => by simp only [twist_nil, obj]; ring, ?_⟩
  have := Order.le _ (Order.add _ (h.pow k.times (t.regularFrom k r s) (t.smallFrom s) Case.ι)
    (h.sub (g := 0) (A := t.obj Case.stage (Family.pow ⟨Case.B⟩ Case.ι)) (B := (t.obj Case.stage ⟨Case.B⟩).pow Case.ι) k.times.times
      (fills_of (fun c => have := t.additive c.stage; ⟨_, (bijective_pow (Φ c.stage) c.ι c.B).1⟩) fun j _ => Order.le _ (Order.zero _) fun c =>
        have := t.additive c.stage; sub_nonpos.2 (dim_congr (Rep.isoOfBijective _ (bijective_pow (Φ c.stage) c.ι c.B)) _).ge)
      (fun j l => ⟨_, t.regularFrom k r s j l, fun _ => defect_pow ..⟩) fun j l => ⟨_, t.smallFrom s j l, fun _ => (dim_pi ..).trans_le (by simp)⟩)) fun _ => abs_sub ..
  rw [Order.times_times _ fun _ => Nat.cast_nonneg _, mul_comm, ← Order.times_times (N := N ∘ Case.stage) _ fun _ => (t.pos _).le] at this
  exact div this fun _ => by simp only [twist_nil, obj]; ring

end Mild

variable [IsHard (lin R)] [AlgClosed R] {L : Λ X γ →ₗ[ℝ] ℝ} {x y z : Λ X γ}

variable (X γ) in
abbrev ray (g : ℤ) : Λ X γ := Λ.line X γ fun _ => g

theorem limCl_ray {c : ℕ → ClassSpace X R} (h : γ.LimCl c x) (g : ℤ) : γ.LimCl (fun i => ClassSpace.twist (g • (axesAt X γ id i).deg) (c i)) (ray X γ g * x) :=
  ((γ.limCl_twist (g := fun i => g • fun k => ((S.units (γ.n i) k : ℕ) : ℤ)) fun k => tendsto_const_nhds.congr fun i => by
    simp [-Blocks.cast_units, ← Blocks.cast_units (N := ℝ), (S.units_pos (γ.pos i) k).ne']).mul h).congr fun i => by rw [← ClassSpace.twist_eq_mul, map_zsmul]; rfl

theorem ray_ray (g h : ℤ) (x : Λ X γ) : ray X γ g * (ray X γ h * x) = ray X γ (g + h) * x :=
  (limCl_ray (limCl_ray x.lim h) g).unique (limCl_ray x.lim _) (by simp [add_smul])

@[simp] theorem ray_zero : ray X γ 0 = 1 := (mul_one _).symm.trans ((limCl_ray .one 0).unique .one (by simp))

variable (X γ) in
@[irreducible] def ρ : ℕ → X.Rep R → ClassSpace X R := (exists_round X γ).choose

theorem ρ_eq (i) (M : X.Rep R) [Spaced M] : (∀ j ≥ (0 : ℤ), M.Good (j • (axesAt X γ id i).deg)) → ρ X γ i M = M.cl := by rw [ρ]; exact (exists_round X γ).choose_spec.1 i M

variable (L) in
def coord (i : ℕ) (M : X.Rep R) : ℝ := S.volAt (γ.n i) * L (Λ.frame X γ (γ.n i) (ρ X γ i M))

theorem coord_div (i M) (w : ℝ) : coord L i M / w / S.volAt (γ.n i) = L (Λ.frame X γ (γ.n i) (w⁻¹ • ρ X γ i M)) := by simp [coord, mul_div_assoc, inv_mul_eq_div]

variable (μ L) in
structure Computes : Prop where
  gauge : Gauge γ μ
  tendsto (E : Family X R ℕ) (w : ℕ → ℝ) (x : Λ X γ) : (∀ i, 0 < w i) → (∀ i, ∀ j ≥ (0 : ℤ), (E i).Good (j • (axesAt X γ id i).deg)) →
    E.SmallFrom ((bdd S γ).times w) 0 (axesAt X γ id) → γ.LimCl (fun i => (w i)⁻¹ • (E i).cl) x → Tendsto (fun i => μ i (E i) / w i / S.volAt (γ.n i)) γ.filter (𝓝 (L x))

variable (L) in
theorem computes_coord : Computes (coord L) L := by
  refine ⟨?_, fun E w x _ g _ l => ((L.continuous_of_finiteDimensional.tendsto _).comp l).congr fun i => by rw [coord_div, ρ_eq i _ (g i)]; rfl⟩
  unfold coord ρ
  refine (exists_round X γ).choose_spec.2 (fun i => S.volAt (γ.n i) • L ∘ₗ (Λ.frame X γ (γ.n i)).1) _ (norm_nonneg L.toContinuousLinearMap) fun i x => ?_
  grw [← (Λ.norm_frame γ (γ.pos i) x).1, ← mul_assoc]
  exact le_of_eq_of_le (by simp [abs_of_pos (γ.volAt_pos S i), mul_comm]) (mul_le_mul_of_nonneg_right (L.toContinuousLinearMap.le_opNorm _) (γ.volAt_pos S i).le)

variable (M w x) in
structure Has : Prop where
  pos (i) : 0 < w i
  regular : M.RegularFrom ((nullVolumeOrder S γ).times w) 0 (axesAt X γ id)
  small : M.SmallFrom ((bdd S γ).times w) 0 (axesAt X γ id)
  tendsto {μ : ℕ → X.Rep R → ℝ} {L : Λ X γ →ₗ[ℝ] ℝ} : Computes μ L → Tendsto (fun i => μ i (M i) / w i / S.volAt (γ.n i)) γ.filter (𝓝 (L x))

theorem has_of_good (p : ∀ i, 0 < w i) (g : ∀ i, ∀ j ≥ (0 : ℤ), (M i).Good (j • (axesAt X γ id i).deg)) (s : M.SmallFrom ((bdd S γ).times w) 0 (axesAt X γ id))
    (l : γ.LimCl (fun i => (w i)⁻¹ • (M i).cl) x) : Has M w x :=
  ⟨p, fun j _ => Order.le _ (Order.zero _) fun i => (defect_of_good _ fun n => by simpa [add_smul] using g i (j + n) (by omega)).le, s, (·.tendsto M w x p g s l)⟩

theorem nul_times_abs_iff_tendsto (p : ∀ i, 0 < w i) {h : ℕ → ℝ} : (nullVolumeOrder S γ).times w (|h ·|) ↔ Tendsto (fun i => h i / w i / S.volAt (γ.n i)) γ.filter (𝓝 0) := by
  simp only [Order.times_iff _ p, ← nul_abs_iff_tendsto, abs_div, abs_of_pos (p _)]

namespace Has
variable (h : Has M w x)
include h

theorem unique (k : Has M w y) : x = y := (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun L =>
  tendsto_nhds_unique (h.tendsto (computes_coord L.1)) (k.tendsto (computes_coord L.1))

theorem map {Φ : ℕ → X.Rep R ⥤ Y.Rep R} (t : Mild γ Φ N) {c : ℕ → ℝ} (hc : ∀ i, c i * T.volAt (γ.n i) = N i * S.volAt (γ.n i)) (f : Λ X γ →ₗ[ℝ] Λ Y γ)
    (H : ∀ (E : Family X R ℕ) w x, (∀ i, ∀ j ≥ (0 : ℤ), (E i).Good (j • (axesAt X γ id i).deg)) → Has E w x → γ.LimCl (fun i => (w i)⁻¹ • (E i).cl) x →
      (t.obj id E).SmallFrom ((bdd T γ).times (c * w)) 0 (axesAt Y γ id) → Has (t.obj id E) (c * w) (f x)) : Has (t.obj id M) (c * w) (f x) := by
  have pos (i) : 0 < c i := pos_of_mul_pos_left ((mul_pos (t.pos i) (γ.volAt_pos S i)).trans_eq (hc i).symm) (γ.volAt_pos T i).le
  have k (o : Order ℕ) {w : ℕ → ℝ} (p : ∀ i, 0 < w i) : ((o.times fun i => S.volAt (γ.n i)).times w).times (N ∘ id) = (o.times fun i => T.volAt (γ.n i)).times (c * w) := by
    rw [o.times_times fun i => (p i).le, o.times_times (N := N ∘ id) fun i => (t.pos _).le, o.times_times (N := c * w) fun i => (mul_pos (pos i) (p i)).le]
    exact congrArg _ (funext fun i => by dsimp; linear_combination -w i * hc i)
  have d (a : ℝ) (w : ℕ → ℝ) (i) : a / (c * w) i / T.volAt (γ.n i) = a / N i / w i / S.volAt (γ.n i) := by simp only [div_div, Pi.mul_apply, mul_right_comm _ (w i), hc]
  refine ⟨fun i => mul_pos (pos i) (h.pos i), ?_, ?_, fun {μ L} m => (h.tendsto (L := L ∘ₗ f) ⟨t.gauge m.gauge, fun E w x p g s l =>
    ((H E w x g (has_of_good p g s l) l ?_).tendsto m).congr fun _ => d ..⟩).congr fun _ => (d ..).symm⟩
  · rw [nullVolumeOrder, ← k _ h.pos]; exact t.regularFrom absorbs.times h.regular h.small
  · rw [bdd, ← k _ h.pos]; exact t.smallFrom h.small
  · rw [bdd, ← k _ p]; exact t.smallFrom s

theorem twist (l : 0 ≤ g) : Has (M.twist (axesAt X γ id) g) w (ray X γ g * x) := by
  have s {M : Family X R ℕ} {o} (h : M.SmallFrom o 0 (axesAt X γ id)) : (M.twist (axesAt X γ id) g).SmallFrom o 0 (axesAt X γ id) := fun j _ => by
    simpa [add_smul] using h (j + g) (by omega)
  exact ⟨h.pos, fun j _ => by simpa [add_smul] using h.regular (j + g) (by omega), s h.small, fun {μ L} m => h.tendsto (L := L ∘ₗ .mulLeft ℝ _) ⟨m.gauge.twist l,
    fun E w x p G b t => m.tendsto (E.twist (axesAt X γ id) g) w _ p (fun i j _ => Mod.good_twist.2 (by simpa [add_smul] using G i (j + g) (by omega))) (s b)
      ((limCl_ray t g).congr (by simp))⟩⟩

theorem pow (ι : ℕ → Jets.Idx) (p : ∀ i, (0 : ℝ) < card (ι i)) : Has (M.pow ι) ((fun i => (card (ι i) : ℝ)) * w) x := by
  have q (i) := mul_pos (p i) (h.pos i)
  refine ⟨q, ?_, ?_, fun m => ?_⟩
  · rw [← Order.times_times _ fun i => (p i).le]; exact fun j l => ⟨_, h.regular j l, fun _ => defect_pow ..⟩
  · rw [← Order.times_times _ fun i => (p i).le]; exact fun j l => ⟨_, h.small j l, fun _ => (dim_pi ..).trans_le (by simp)⟩
  have := m.gauge.pow absorbs.times h.regular h.small ι
  rw [Order.times_times _ fun i => (p i).le] at this
  exact (zero_add (M := ℝ) _ ▸ ((nul_times_abs_iff_tendsto q).1 this).add (h.tendsto m)).congr fun i => by have := p i; simp only [twist_nil, id, Pi.mul_apply]; field

end Has

variable (M w x) in
def HasClass : Prop := ∀ᶠ g in atTop, Has (M.twist (axesAt X γ id) g) w (ray X γ g * x)

theorem Has.mono (h : Has (M.twist (axesAt X γ id) g) w (ray X γ g * x)) {j} (l : g ≤ j) : Has (M.twist (axesAt X γ id) j) w (ray X γ j * x) := by
  simpa only [Family.twist_twist, ray_ray, sub_add_cancel] using h.twist (sub_nonneg.2 l)

theorem Has.hasClass (h : Has M w x) : HasClass M w x := (eventually_ge_atTop 0).mono fun _ => h.twist

namespace HasClass
variable (h : HasClass M w x)
include h

theorem pos : ∀ i, 0 < w i := h.exists.choose_spec.pos

theorem unique (k : HasClass M w y) : x = y := have ⟨g, a, b⟩ := (h.and k).exists; by simpa [ray_ray] using congrArg (ray X γ (-g) * ·) (a.unique b)

theorem regular : M.Regular ((nullVolumeOrder S γ).times w) (axesAt X γ id) := h.mono fun _ h => by simpa using h.regular 0 le_rfl

theorem small : M.Small ((bdd S γ).times w) (axesAt X γ id) := h.mono fun _ h => by simpa using h.small 0 le_rfl

theorem pow (ι : ℕ → Jets.Idx) (p : ∀ i, (0 : ℝ) < card (ι i)) : HasClass (M.pow ι) ((fun i => (card (ι i) : ℝ)) * w) x := h.mono fun _ h => h.pow ι p

end HasClass

theorem hasClass_iff (p : ∀ i, 0 < w i) (r : M.Regular ((nullVolumeOrder S γ).times w) (axesAt X γ id)) (s : M.Small ((bdd S γ).times w) (axesAt X γ id)) : HasClass M w x ↔
    ∀ᶠ g in atTop, ∀ μ L, Computes μ L → Tendsto (fun i => μ i (M.twist (axesAt X γ id) g i) / w i / S.volAt (γ.n i)) γ.filter (𝓝 (L (ray X γ g * x))) :=
  eventually_congr <| (eventually_forall_ge_atTop.2 (r.and s)).mono fun g h => ⟨fun h _ _ => h.tendsto, fun t =>
    ⟨p, fun j _ => by simpa [add_smul] using (h (j + g) (by omega)).1, fun j _ => by simpa [add_smul] using (h (j + g) (by omega)).2, t _ _⟩⟩

omit [IsHard (lin R)] [AlgClosed R] in
theorem bdd_times_of_nul_times (f) : (nullVolumeOrder S γ).times w f → (bdd S γ).times w f := fun ⟨_, ⟨_, ⟨_, t, k⟩, a⟩, l⟩ =>
  ⟨_, ⟨_, ⟨1, (t.eventually_le_const one_pos).mono fun i => (k i).trans⟩, a⟩, l⟩

theorem hasClass_zero (p : ∀ i, 0 < w i) (s : M.Small ((nullVolumeOrder S γ).times w) (axesAt X γ id)) : HasClass M w (0 : Λ X γ) :=
  (hasClass_iff p s.regular (s.mono fun _ => bdd_times_of_nul_times _)).2 <| (eventually_forall_ge_atTop.2 s).mono fun _ s _ _ m => by simpa using (nul_times_abs_iff_tendsto p).1 (m.gauge.small s)

theorem hasClass_seq (t : ∀ i, Seq (A i) (B i) (C i)) : (HasClass A w x → HasClass C w y → HasClass B w (x + y)) ∧
    (HasClass A w x → HasClass B w (x + y) → HasClass C w y) ∧ (HasClass B w (x + y) → HasClass C w y → HasClass A w x) := by
  have key (p : ∀ i, 0 < w i) (a : A.Regular ((nullVolumeOrder S γ).times w) (axesAt X γ id)) (c : C.Regular ((nullVolumeOrder S γ).times w) (axesAt X γ id))
      (s : B.Small ((bdd S γ).times w) (axesAt X γ id)) := (eventually_forall_ge_atTop.2 (a.and (c.and s))).mono fun g h μ (m : Gauge γ μ) =>
    (nul_times_abs_iff_tendsto p).1 (m.add absorbs.times t (fun j l => (h j l).1) (fun j l => (h j l).2.1) fun j l => (h j l).2.2)
  refine ⟨fun a c => ?_, fun a b => ?_, fun b c => ?_⟩
  · have s := a.small.of_le_add c.small fun i g => ((t i).dim g).le
    refine (hasClass_iff a.pos (.middle t a.regular c.regular) s).2 (((key a.pos a.regular c.regular s).and (a.and c)).mono fun g ⟨k, a, c⟩ μ L m => ?_)
    convert (k μ m.gauge).add ((a.tendsto m).add (c.tendsto m)) using 2 <;> simp only [id, mul_add, map_add] <;> ring
  · have r := Regular.right t a.regular b.regular
    refine (hasClass_iff a.pos r (b.small.of_le fun i g => by linarith [(t i).dim g, dim_nonneg (A i) g])).2
      (((key a.pos a.regular r b.small).and (a.and b)).mono fun g ⟨k, a, b⟩ μ L m => ?_)
    convert ((b.tendsto m).sub (a.tendsto m)).sub (k μ m.gauge) using 2 <;> simp only [id, mul_add, map_add] <;> ring
  · have r := Regular.left t b.regular c.regular
    refine (hasClass_iff b.pos r (b.small.of_le fun i g => by linarith [(t i).dim g, dim_nonneg (C i) g])).2
      (((key b.pos r c.regular b.small).and (b.and c)).mono fun g ⟨k, b, c⟩ μ L m => ?_)
    convert ((b.tendsto m).sub (c.tendsto m)).sub (k μ m.gauge) using 2 <;> simp only [id, mul_add, map_add] <;> ring

theorem HasClass.near (h : HasClass M w x) (n : Near ((nullVolumeOrder S γ).times w) (axesAt X γ id) M A) : HasClass A w x :=
  (n.iff (P := (HasClass · w x)) fun _ _ _ t => ⟨fun s => have k := hasClass_seq (w := w) (x := 0) (y := x) t
      ⟨fun b => k.2.1 (hasClass_zero h.pos s) (by rwa [zero_add]), fun c => zero_add x ▸ k.1 (hasClass_zero h.pos s) c⟩,
    fun s => have k := hasClass_seq (w := w) (x := x) (y := 0) t
      ⟨fun a => add_zero x ▸ k.1 a (hasClass_zero h.pos s), fun b => k.2.2 (by rwa [add_zero]) (hasClass_zero h.pos s)⟩⟩).1 h

end GaussianVarieties.Class
