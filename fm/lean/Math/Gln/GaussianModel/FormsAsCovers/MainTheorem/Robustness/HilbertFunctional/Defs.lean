import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Interior.Defs

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.ExactTestTheory
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology Hodge
open Grand.Limit (Divisors IsConvex)

variable {P I : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {a b Δ ε : ℝ}

section
variable {Y : X.Over} {H : (convex P).Convex} {R : Type} [Ring R] [BigLength R] {E : (Y.all.axes H).Mod R} {h h' : Deg H} {Z : Set (P → ℝ)}

variable (Y H) in
def forms (Z : Set (P → ℝ)) : Set (Form (Y.all.deg H)) := (Y.all.cox H).form '' {g | g.1 ∈ Z}

abbrev Belongs (Z : Set (P → ℝ)) (E : (Y.all.axes H).Mod R) : Prop := (Robustness.Inner.kind (forms Y H Z)).Has ((convex P).polar H) E

def IsAlong (E : (Y.all.axes H).Mod R) : Prop :=
  ∀ ⦃h g : Deg H⦄, IsConvex h.1 → 0 ≤ g.1 → Tendsto (fun δ : ℝ => loss h (δ • g) (Y.all.of (δ • g) 1) E) (𝓝[>] 0) (𝓝 0)

open Classical in
def relabel (ρ : P → P) (g : Deg H) : Deg H := if m : g.1 ∘ ρ ∈ Deg H then ⟨_, m⟩ else 0

def moved (ρ : P → P) (t : Test H) : Test H := t ∘ₗ .funLeft ℝ ℝ (relabel ρ)

theorem ample_polar : IsAmple (Y.all.rich H) ((convex P).polar H) := ⟨1, one_pos, by rw [one_smul]; exact (sub_self ((convex P).polar H)).symm ▸ zero_mem _⟩

theorem tendsto_thin {g : Deg H} (am : IsAmple (Y.all.rich H) h) (n : h' ∈ (Y.all.rich H).nef) (t : Tendsto (thinOf h · E) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun θ : ℝ => thin (injective Y H) h' (θ • g) E) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K, z, x, y⟩ := ((eventually_gt_atTop 0).and ((eventually_dominates am n).and (am.eventually g))).exists
  have lim : Tendsto (K * ·) (𝓝[>] 0) (𝓝[>] 0) := by simpa using Filter.TendstoNhdsWithinIoi.const_mul z (tendsto_id (x := 𝓝[>] 0))
  exact squeeze_zero' (.of_forall fun _ => thin_nonneg ..) (((lim.eventually (Ioc_mem_nhdsGT one_half_pos)).and eventually_mem_nhdsWithin).mono fun θ m =>
    (thin_le am.nef x ..).trans (mul_le_mul_of_nonneg_left (thin_le_thinOf (θ := K * θ) am.nef (y.smul (le_of_lt m.2)).congr m.1.2 E) (cost_twist_constant_pos ..).le))
    (by simpa only [mul_zero] using! ((t.comp lim).const_mul (1 + cost d 1)).const_mul (cost d K))

theorem has_iff (am : IsAmple (Y.all.rich H) h) : (Robustness.Inner.kind (forms Y H Z)).Has h E ↔ Belongs Z E :=
  ⟨fun k => ⟨tendsto_thin am ample_polar.nef k.1, k.2, k.3⟩, fun k => ⟨tendsto_thin ample_polar am.nef k.1, k.2, k.3⟩⟩

theorem belongs_iff : Belongs Z E ↔ Tendsto (thinOf ((convex P).polar H) · E) (𝓝[>] 0) (𝓝 0) ∧ ∀ g : Deg H, g.1 ∈ Z → Grand.GradedComplexes.Kills ((Y.all.cox H).form g) (𝟙 E.obj) :=
  ⟨fun k => ⟨k.1, fun g m => Grand.GradedComplexes.kills_id.2 (congrArg (·.hom) (k.kill _ ⟨g, m, rfl⟩))⟩,
    fun k => ⟨k.1, Set.forall_mem_image.2 fun g m => ObjectProperty.hom_ext _ (Grand.GradedComplexes.kills_id.1 (k.2 g m)), nofun⟩⟩

theorem Belongs.along (k : Belongs Z E) : IsAlong E := fun _ _ n pos => squeeze_zero' (.of_forall fun _ => loss_nonneg ..)
  (eventually_nhdsWithin_of_forall fun _ z => loss_le_thin (U := injective Y H) ⟨_, 1, Y.all.one (smul_nonneg (le_of_lt z) pos), isUnit_one, rfl⟩ (Tests.Filtration.of_mem ..))
  (tendsto_thin ample_polar n k.1)

end

variable (X) (l : Filter I) {H : I → (convex P).Convex} (p : ∀ i, Deg (H i)) (Z : I → Set (P → ℝ)) (t : ∀ i, Test (H i))

def HasFull (a : ℝ) : Prop := ∀ᶠ i in l, ∀ ⦃R : Type⦄ [Ring R] [Algebra ℚ R] [BigLength R] ⦃E : (X.self.all.axes (H i)).Mod R⦄, IsAlong E →
  |t i E.obj.chi| ≤ a * size (p i) E

def HasDeep (a : ℝ) : Prop := ∀ ⦃ι : Type⦄ ⦃𝒰 : Filter ι⦄ ⦃s : ι → I⦄, Tendsto s 𝒰 l → ∀ (R : ι → Type) [∀ i, Ring (R i)] [∀ i, Algebra ℚ (R i)] [∀ i, BigLength (R i)],
  HasNorm (Y := fun _ => X.self) (R := R) 𝒰 (fun i => p (s i)) (fun i => Belongs (Z (s i))) (fun i E => t (s i) E.obj.chi) a

structure IsGood (𝓦 : Set (P → ℝ)) (β : Set (P → P)) (a Δ ε : ℝ) : Prop where
  full : HasFull X l p t a
  boundary : ∀ W ∈ 𝓦, HasDeep X l p (fun i => insert W (Z i)) t Δ
  steady : ∀ ρ ∈ β, HasDeep X l (fun i => p i + relabel ρ (p i)) Z (fun i => t i - moved ρ (t i)) ε

variable {X l p Z t}

theorem HasFull.deep (h : HasFull X l p t a) (Z) : HasDeep X l p Z t a := fun _ _ _ lim _ _ _ _ _ _ mem _ z =>
  ((lim.eventually h).and mem).mono fun _ k => le_add_of_le_of_nonneg (k.1 k.2.along) z.le

theorem HasDeep.on {W} (h : HasDeep X l p (fun i => insert W (Z i)) t Δ) {ι : Type} {𝒰 : Filter ι} {s : ι → I} (lim : Tendsto s 𝒰 l) (R : ι → Type) [∀ i, Ring (R i)]
    [∀ i, Algebra ℚ (R i)] [∀ i, BigLength (R i)] :
    HasNorm (Y := fun _ => X.self) (R := R) 𝒰 (fun i => p (s i)) (KilledByDivisor (fun i => Belongs (Z (s i))) W) (fun i E => t (s i) E.obj.chi) Δ := fun _ deep mem =>
  h lim R deep (mem.mono fun _ ⟨k, _, e, z⟩ => belongs_iff.2 ⟨k.1, fun g => Or.rec (fun m => (Subtype.ext (e.trans m.symm) : _ = g) ▸ z) ((belongs_iff.1 k).2 g)⟩)

end FormsAsCovers.Summit.Robustness.ExactTestTheory
