import Gln.GaussianModel.RankTwo.Descent.Modules.LatticeReduction
import Gln.GaussianModel.RankTwo.Descent.Modules.Hall
import Gln.GaussianModel.RankTwo.Descent.Modules.Ultralimits
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Ultrapower

noncomputable section
namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField Equiv
variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [Complete k] [IsRich k] (S : GenericSurface Ω) (f : SitedFieldEmbedding S.const.lin k) {I : Type}
  (𝒰 : Ultrafilter I) (K : I → Lin) [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {P : I → Type} (w : ∀ i, Weight (P i)) {ι κ : Type} [Finite ι] [Finite κ]
set_option linter.unusedSectionVars false

def depths (d : Filter ℝ) (θ : I → ℝ) : Filter (ℝ × I) := (d.curry 𝒰).map fun j => (j.1 * θ j.2, j.2)

structure Valued where
  l : Filter (ℝ × I)
  [neBot : l.NeBot]
  index : Tendsto Prod.snd l 𝒰
  pos : ∀ᶠ j in l, 0 < j.1
  point : Galois.Point (FieldUltraproduct 𝒰 K) k
  surjective {ι : Type} [Finite ι] (Y : k.Sub ι) : ∃ X, point X = Y
  test {ι κ : Type} [Finite ι] [Finite κ] (m : Mat ι κ) (X : ∀ i, (K i).Sub ι) [HasLim X] :
    Tendsto (fun j => test j.1 m (X j.2)) l (𝓝 (rk ((point (ulim 𝒰 X)).map m)))
  value (i) : P i → Member → (K i).Sub Unit
  on_value (i z m) : On S.sites (value i z m)
  rk_value (i z m) : rk (value i z m) = 1 / 2
  generic {α : Type} [Finite α] (p : α → Perm Site) (g) (C : ∀ i, (K i).Sub _) [HasLim C] :
    Tendsto (fun j => w j.2 fun z => |excMod j.1 (C j.2) (blockOf (value j.2 z) p g) -
      exc (Fun.const k (point (ulim 𝒰 C))) (blockOf (fun m => Fun.map f (S.toFun (S.member m))) p g)|) l (𝓝 0)

attribute [instance] Valued.neBot

variable {S f 𝒰 K w}

section
variable {d : Filter ℝ} {θ : I → ℝ}

theorem eventually_depths {p : ℝ × I → Prop} : (∀ᶠ j in depths 𝒰 d θ, p j) ↔ ∀ᶠ t in d, ∀ᶠ i in 𝒰, p (t * θ i, i) := .rfl

instance [d.NeBot] : (depths 𝒰 d θ).NeBot := (frequently_true_iff_neBot _).1 fun h => (eventually_depths.1 h).exists.elim fun _ h => h.exists.elim (by simp)

theorem tendsto_snd_depths : Tendsto Prod.snd (depths 𝒰 d θ) 𝒰 := fun s m => (eventually_depths (p := (·.2 ∈ s))).2 (.of_forall fun _ => m)

theorem depths_pos (h : ∀ᶠ t in d, 0 < t) (p : ∀ᶠ i in 𝒰, 0 < θ i) : ∀ᶠ j in depths 𝒰 d θ, 0 < j.1 :=
  eventually_depths.2 (h.mono fun _ t => p.mono fun _ => mul_pos t)

theorem tendsto_depths {u : ℝ × I → ℝ} {v : ℝ → ℝ} {c} (h : ∀ᶠ t in d, Tendsto (fun i => u (t * θ i, i)) 𝒰 (𝓝 (v t))) (t : Tendsto v d (𝓝 c)) :
    Tendsto u (depths 𝒰 d θ) (𝓝 c) :=
  fun s m => (eventually_depths (p := (u · ∈ s))).2 ((h.and (t.eventually (eventually_mem_nhds_iff.2 m))).mono fun _ h => h.1 h.2)

variable (V : ValuedProd 𝒰 K θ) (m : Mat ι κ) (X : ∀ i, (K i).Sub ι) [HasLim X]

theorem tendsto_deep : Tendsto (fun j => test j.1 m (X j.2)) (depths 𝒰 atTop θ) (𝓝 (rk ((V.point (ulim 𝒰 X)).map m))) :=
  tendsto_depths ((eventually_gt_atTop 0).mono fun _ => ValuedLimit.tendsto_test V m X) (tendsto_test_atTop ..)

theorem tendsto_shallow : Tendsto (fun j => test j.1 m (X j.2)) (depths 𝒰 (𝓝[>] 0) θ) (𝓝 (rk ((V.redPoint (ulim 𝒰 X)).map m))) :=
  tendsto_depths (eventually_mem_nhdsWithin.mono fun _ => ValuedLimit.tendsto_test V m X) (tendsto_test_zero ..)

end

@[simps] def Target.reduce {T} (τ : Target K P T) : Target (fun j : ℝ × I => (K j.2).Red j.1) (P ·.2) T where
  N j := redMod j.1 (τ.N j.2)
  ker j z := redMod j.1 (τ.ker j.2 z)
  r j := τ.r j.2
  pos _ := τ.pos _
  le _ _ := Lax.mono _ (τ.le ..)
  rank j z := by simpa using τ.rank j.2 z
  flat _ := flat_redMod _ _
  flat_ker _ _ := flat_redMod _ _
  countable := τ.countable
  on _ := Galois.Point.on _ (τ.on _)
  on_ker _ _ := Galois.Point.on _ (τ.on_ker ..)

namespace Valued
variable [Unbounded (𝒰 : Filter I)] (𝒱 : Valued S f 𝒰 K w)

instance : Unbounded 𝒱.l := .of_tendsto 𝒱.index

abbrev lim (X : ∀ i, (K i).Sub ι) : k.Sub ι := 𝒱.point (ulim 𝒰 X)

theorem exists_stages : ∃ 𝒮 : Stages S f 𝒱.l (fun j => (K j.2).Red j.1) (w ·.2),
    (∀ {ι : Type} [Finite ι] (X : ∀ i, (K i).Sub ι) [HasLim X], 𝒮.const.Rep (𝒱.lim X) fun j => redMod j.1 (X j.2)) ∧ 𝒮.Generic ∧
      ∀ m, 𝒮.value.Rep (S.member m) fun x => redMod x.1.1 (𝒱.value x.1.2 x.2 m) := by
  obtain ⟨V, r⟩ := exists_limit_rep_ultralimit (l := 𝒱.l) Prod.snd (fun j => redMod j.1) 𝒱.point 𝒱.surjective fun m X _ =>
    (𝒱.test m X).congr' (𝒱.pos.mono fun _ p => test_eq_rk _ _ p)
  have (m : Member) : HasLim fun x : Σ j : ℝ × I, P j.2 => redMod x.1.1 (𝒱.value x.1.2 x.2 m) := .of_on S.countable fun _ => Galois.Point.on _ (𝒱.on_value ..)
  obtain ⟨𝒮, rfl, h⟩ := exists_generic_stages_of_tendsto S f (w := (w ·.2)) V (fun x m => redMod x.1.1 (𝒱.value x.1.2 x.2 m)) fun α _ p g C => by
    obtain ⟨C, rfl⟩ := 𝒱.surjective C
    obtain ⟨C, _, rfl⟩ := exists_ultralimit_eq C
    exact ⟨_, r C, (𝒱.generic p g C).congr' (𝒱.pos.mono fun j p => by simp [excMod_eq_excess _ _ p, blockOf])⟩
  exact ⟨𝒮, r, h⟩

@[irreducible] def stages : Stages S f 𝒱.l (fun j => (K j.2).Red j.1) (w ·.2) := 𝒱.exists_stages.choose

theorem rep (X : ∀ i, (K i).Sub ι) [HasLim X] : 𝒱.stages.const.Rep (𝒱.lim X) fun j => redMod j.1 (X j.2) := by
  unfold stages; exact 𝒱.exists_stages.choose_spec.1 X

theorem generic_stages : 𝒱.stages.Generic := by unfold stages; exact 𝒱.exists_stages.choose_spec.2.1

abbrev Values (A : Ω.Sub ι) (a : ∀ i, P i → (K i).Sub ι) : Prop := 𝒱.stages.value.Rep A fun x => redMod x.1.1 (a x.1.2 x.2)

theorem values_member (g m) : 𝒱.Values (perm g (S.member m)) fun i z => perm g (𝒱.value i z m) := by
  simp only [Values, Galois.Point.map_perm]; unfold stages; exact Prelimit.perm _ g (𝒱.exists_stages.choose_spec.2.2 m)

theorem values_block {α : Type} [Finite α] (p : α → Perm Site) (m) : 𝒱.Values (blockOf S.member p m) fun i z => blockOf (𝒱.value i z) p m := by
  simp only [Values, Lax.map_sigma]; exact Prelimit.inter _ fun _ => Prelimit.comap _ _ (𝒱.values_member ..)

theorem exists_lim {X : k.Sub ι} {T : Set Site} (c : T.Countable) (o : On Tᶜ X) : ∃ x, HasLim x ∧ 𝒱.lim x = X ∧ ∀ i, On Tᶜ (x i) := by
  obtain ⟨X, rfl⟩ := 𝒱.surjective X
  obtain ⟨x, _, rfl⟩ := exists_ultralimit_eq X
  obtain ⟨g, R, e, -, d, o⟩ := exists_perm_seq c o x
  exact ⟨fun i => perm g (x i), inferInstance, by simpa [lim] using e, fun i => On.compl (o i) d⟩

variable {𝒱} {s : Multiset Member} {T R : Set Site} {A : Ω.Sub Unit} {a : ∀ i, P i → (K i).Sub Unit}

theorem _root_.RankTwoForms.Descent.IsCopy.values (h : IsCopy S 𝒱.value s R A a) : 𝒱.Values A a := by
  induction h with
  | zero => simpa [Values] using 𝒱.stages.value.bot
  | member g m => exact 𝒱.values_member g m
  | add h h' d r r' =>
    exact 𝒱.stages.value.congr (𝒱.stages.value.sup r r') (tendsto_const_nhds.congr' ((tendsto_fst_inMean.eventually 𝒱.pos).mono fun x p => by
      simp [(redMod_indep p (h.on_value 𝒱.on_value _ x.2) (On.compl (h'.on_value 𝒱.on_value _ x.2) d)).2]))

variable (𝒱) [∀ i, (w i).IsMean] (τ : Target K P T) {Λ m δ μ ν η e : ℝ}

theorem takes {J : ∀ i, (K i).Sub Unit} [HasLim J] {A a} (v : 𝒱.Values A a) (o : On Tᶜ A) (o' : ∀ i z, On Tᶜ (a i z)) (le : ∀ i, J i ≤ τ.N i)
    (h : ∀ ε > 0, ∀ᶠ j in 𝒱.l, (w j.2 fun z => excMod j.1 (J j.2) (τ.ker j.2 z ⊔ a j.2 z)) ≤ (δ + ε) * τ.r j.2) :
    𝒱.stages.Takes τ.reduce (𝒱.lim J) A δ := by
  refine .intro o (𝒱.rep J) (fun j => by simpa using (redMod j.1).mono (le j.2)) v (fun _ => Galois.Point.on _ (o' ..)) fun ε e => ?_
  filter_upwards [h ε e, 𝒱.pos] with j h p
  simpa [Target.share, div_le_iff₀ (τ.pos _), excMod_eq_excess _ _ p, (redMod_indep p (τ.on_ker _ _) (o' _ _)).2] using h

def Above (s : Multiset Member) (Λ m : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ j in 𝒱.l, m ≤ (τ.targetSample j.2 * plain (𝒱.value j.2) s).hullAt (w j.2) j.1 (Λ / τ.r j.2) + ε

def HasLaterFrame (s : Multiset Member) (Λ μ η e : ℝ) : Prop := ∀ᶠ j in 𝒱.l, ∃ C : Samp (K j.2) (P j.2), ∃ κ > 0, ∃ ρ > 0, (∀ z, C.rank z = ρ) ∧
  (τ.targetSample j.2 * C).hullAt (w j.2) j.1 (2 * μ * κ) ≤ (τ.targetSample j.2 * C).hullAt (w j.2) j.1 (μ * κ) + κ * ρ * (e * τ.r j.2) ∧
  (1 - η) * (Λ * κ * (ρ * (S.prod s).rank)) ≤ (C * plain (𝒱.value j.2) s).hullAt (w j.2) j.1 (Λ * κ)

variable {𝒱 τ}

theorem Above.holds (h : 𝒱.Above τ s Λ m) (c : IsCopy S 𝒱.value s R A a) (d : Disjoint T R) (p : 0 ≤ Λ) : 𝒱.stages.Holds τ.reduce (𝒱.lim τ.N) A Λ m := by
  have o i z := On.compl (c.on_value 𝒱.on_value i z) d
  refine .intro p (𝒱.rep τ.N) c.values (fun _ => Galois.Point.on _ (o ..)) fun ε e => ?_
  filter_upwards [h ε e, 𝒱.pos] with j h q
  have := HasLim.of_on c.countable (c.on_value 𝒱.on_value j.2)
  rw [← c.sample_top_eq_plain 𝒱.on_value, hullAt_product q _ (τ.on _) (τ.on_ker _) (Class.top _) (o _) (τ.le _) (fun _ => rankModulo_red_of_le le_top) (div_nonneg p (τ.pos _).le)] at h
  simpa [Target.hull, add_comm] using h

theorem HasLaterFrame.stages (h : 𝒱.HasLaterFrame τ s Λ μ η e) (c : IsCopy S 𝒱.value s R A a) (d : Disjoint T R) (p : 0 ≤ Λ) (q : 0 ≤ μ) :
    𝒱.stages.HasLaterFrame τ.reduce (𝒱.lim τ.N) A Λ μ η e := by
  have o := c.on_value 𝒱.on_value
  have r := c.rk_value 𝒱.on_value 𝒱.rk_value
  refine ⟨_, _, R, 𝒱.rep τ.N, c.values, c.countable, d, fun j => ⟨le_rfl, Galois.Point.on _ (On.compl (τ.on _) d.symm)⟩,
    fun _ => ⟨flat_redMod .., Galois.Point.on _ (o ..), by simp [r]⟩, ?_⟩
  filter_upwards [h, 𝒱.pos] with j ⟨C, κ, κ0, ρ, ρ0, hρ, up, low⟩ pos
  rw [← c.sample_top_eq_plain 𝒱.on_value, c.rank] at low
  exact redMod_frame_bound_of_samp pos _ C τ.countable c.countable d (τ.on _) (τ.on_ker _) (o _) (τ.le _) (fun z => (excess_of_ge₂ (τ.le ..)).trans_le (τ.rank ..))
    (fun z => by rw [r]) hρ (τ.pos _).le κ0 ρ0 q p up low

variable {Y : Presented k S} (p : 𝒱.stages.Presents τ.reduce Y) (source : Y.source = 𝒱.lim τ.N)
include source

theorem presents (sites : Y.sites = T) (rel : ∀ n, Y.rel n ≤ Y.source ∧ 𝒱.stages.Takes τ.reduce (Y.rel n) (Y.kernel n) (Y.err n)) :
    𝒱.stages.Presents τ.reduce Y := ⟨sites, ⟨_, source ▸ 𝒱.rep τ.N, fun _ => le_rfl⟩, rel⟩

theorem generates (h : ∀ ε > 0, ∃ᶠ z in atTop, ∃ s, IsBox S z ε (S.prod s) ∧ 𝒱.Above τ s (Y.unit * z ^ 2) (Y.unit * ((1 - ε) * z ^ 2) * (S.prod s).rank)) :
    p.meaning.Generates := p.generates 𝒱.generic_stages fun ε e => (h ε e).mono fun z ⟨s, b, h⟩ => by
  obtain ⟨R, A, a, c, d⟩ := exists_isCopy S 𝒱.value s τ.countable
  exact ⟨s, A, b, On.compl c.on d, c.sys, by rw [source, ← c.rank]; exact h.holds c d (mul_nonneg Y.pos.le (sq_nonneg z))⟩

theorem hasHull {γ : ℝ} (μ0 : 0 < μ) (dim : 𝒱.Above τ 0 (Y.unit * μ) (Y.unit * ν))
    (h : ∀ ε > 0, ∃ᶠ z in atTop, ∃ s A J, IsBox S z ε (S.prod s) ∧ sys ⊤ A = S.prod s ∧ p.meaning.Takes J A ((S.prod s).rank * ε) ∧
      exc Y.source J ≤ Y.unit * ((1 + ε) * z ^ 2) * (S.prod s).rank ∧
      𝒱.Above τ s (Y.unit * z ^ 2) (Y.unit * ((1 - γ - ε) * z ^ 2) * (S.prod s).rank) ∧ 𝒱.HasLaterFrame τ s (z ^ 2) μ ε (e + ε)) :
    p.meaning.HasHull μ (ν - e - μ * γ) := by
  refine p.hasHull 𝒱.generic_stages μ0 (source ▸ dim.holds .zero (by simp) (mul_pos Y.pos μ0).le)
    (fun ε e => (h ε e).mono fun z ⟨s, B, J, b, eB, t, up, low, later⟩ => ?_)
  obtain ⟨R, A, a, c, d⟩ := exists_isCopy S 𝒱.value s τ.countable
  obtain ⟨g, fix, rfl⟩ := exists_perm_of_sys τ.countable t.2.off (On.compl c.on d) (eB.trans c.sys.symm)
  rw [← (perm g).excess_hom_eq, On.fixed (p.sites ▸ Y.on_source) fix] at up
  rw [c.rank, source] at *
  exact ⟨s, _, _, b, c.sys, low.holds c d (mul_nonneg Y.pos.le (sq_nonneg z)), t.2.perm fix, up, later.stages c d (sq_nonneg z) μ0.le⟩

end Valued
end RankTwoForms.Descent
