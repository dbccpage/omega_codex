import Gln.GaussianModel.RankTwo.Lift.BoundedHeight.ScalarCancellation
import Gln.GaussianModel.RankTwo.Lift.Basic.LengthsAndDimensions
import Gln.GaussianModel.RankTwo.Heights.Frames.LatticesAtLeg
import Gln.GaussianModel.RankTwo.Heights.Sections.Basic

noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations hiding Apart
open GaussianFoundations.Galois Maass Lin.Sub ValuedField Heights

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}
  {F G : Form 𝓛} {T V : Set Site} {N M : E.Sub Unit} {A : (Fun E).Sub Unit}

theorem lat_emb (n : 𝓛.neutral N) (u) : lat (𝓛.emb u N) = neutralLat 𝓛 N := by rw [𝓛.emb_neutral u n]

namespace Form

@[simp] theorem form_ambient_mul (F G : Form 𝓛) (u) : (F * G).amb u = F.amb u * G.amb u := rfl

variable (𝓛) in
@[simps] def const (T : Set Site) (N : E.Sub Unit) : Form 𝓛 := ⟨T, N, ⊥, neutralLat 𝓛 N, fun _ _ => ⊥, 1, rk (span (neutralLat 𝓛 N)), fun _ => 0, 0, 0⟩

theorem amb_const_eq_const_neutralLat (u) : (const 𝓛 T N).amb u = .const T (neutralLat 𝓛 N) := rfl

theorem avoids_emb {L L' : Lin} [Sited L] [Sited L'] {ι : Type} [Finite ι] {u} {X : L.Sub ι} (σ : SitedFieldEmbedding L L') : Sites.Avoids u X → Sites.Avoids u (σ X) :=
  fun ⟨S, s, h⟩ => ⟨S, s, σ.on h⟩
grind_pattern avoids_emb => Sites.Avoids u (σ X)

macro_rules | `(tactic| sites) => `(tactic| sites using [usr Lies.misses_smul, usr Lies.misses_mul, usr Lies.misses_one, usr Lies.misses_summands,
  usr Lies.summands, usr Auto.basic, usr Auto.plain, usr Auto.late, usr Auto.frame, usr Auto.source, usr Auto.kernel, usr Auto.zero, usr avoids_emb,
  = Amb.mul_sites, = Amb.mul_source, = Amb.mul_kernel, = Amb.const_sites, = Amb.const_source, = Amb.one_sites, = Amb.one_source, = Form.mul_sites,
  = Form.const_sites, = Form.amb_sites, = Form.amb_source])

theorem _root_.RankTwoForms.Lift.neutralLat_inf (i : Indep N M := by sites) : neutralLat 𝓛 (N ⊓ M) = neutralLat 𝓛 N * neutralLat 𝓛 M := by
  obtain ⟨_, _, _⟩ := i
  rw [lat_mul_lat, neutralLat, Hom.map_inf]

namespace Valid

protected theorem const (t : T.Countable) (n : 𝓛.neutral N) (o : On T N) (p : 0 < rk N) : (const 𝓛 T N).Valid :=
  ⟨fun _ => Amb.Valid.const (S := T) (Γ := neutralLat 𝓛 N) t (by sites) inf_le_right (by simpa), n, Class.bot _, o, Class.bot _, rfl, fun _ => .bot, N, n, by simp⟩

variable (f : F.Valid)
include f

theorem countable : F.sites.Countable := (f.amb 0).countable

theorem lies : Lies F.sites F.L := (f.amb 0).lies

theorem values_on (u z) : On F.sites (F.B u z) := (f.amb u).kernel_on z

theorem integral : F.L ≤ ball 0 := (f.amb 0).integral

theorem rank_pos : 0 < F.rank := (f.amb 0).rank_pos

theorem rank_eq : exc (Fun.const E F.N) F.A = F.rank := by
  have this (z) : exc (𝓛.emb 0 F.N) (F.B 0 z) = F.rank := by simpa [f.lat] using (f.amb 0).rank_eq z
  simp [← (f.values 0).share_emb Huge.w_mem, Weight.share, this]

protected theorem mul (g : G.Valid) (d : Disjoint F.sites G.sites) : (F * G).Valid := by
  have := f.source_on; have := g.source_on; have := f.kernel_on; have := g.kernel_on
  refine ⟨fun u => (f.amb u).mul (g.amb u) d, 𝓛.neutral.inf f.neutral g.neutral, Class.sup _ f.field g.field, by dsimp; sites, by dsimp; sites,
    by rw [mul_N, neutralLat_inf, mul_L, f.lat, g.lat], fun u => (f.values u).sup (g.values u), ?_⟩
  obtain ⟨⟨Γ, n, e⟩, Γ', n', e'⟩ := And.intro f.sys g.sys
  obtain ⟨T, t, o⟩ := exists_on Γ
  obtain ⟨σ, U, -, -, -, a, o'⟩ := exists_perm_fresh Set.countable_empty t Γ'
  refine ⟨Γ ⊓ perm σ Γ', 𝓛.neutral.inf n (𝓛.neutral.perm_mem σ n'), ?_⟩
  rw [mul_N, mul_A, Hom.map_inf, ← sys_mul_of_disjoint d (by sites) ‹_› (by sites) ‹_›, e, e', mul_mul_mul_comm, ← sys_perm σ (Fun.const E Γ'),
    ← SitedFieldEmbedding.map_perm, sys_mul_of_disjoint a (by sites) (by sites) (by sites) (by simp)]
  simp

end Valid

theorem exists_values (deg : Bool → ℝ) (g : ℕ) (n : 𝓛.neutral N) (a : (surface S j).field A) (p : 0 < exc (Fun.const E N) A) (v : V.Countable) (oN : On Vᶜ N)
    (oA : On Vᶜ A) (l : 0 ≤ deg) : ∃ F : Form 𝓛, F.Valid ∧ Disjoint V F.sites ∧ F.N = N ∧ F.A = A ∧ F.sys = Maass.sys (Fun.const E N) A ∧ F.deg = deg ∧ F.gen = g ∧ F.count = 1 := by
  obtain ⟨T, d, t, oN, oA⟩ : ∃ T, Disjoint V T ∧ T.Countable ∧ On T N ∧ On T A := by
    obtain ⟨⟨T, t, o⟩, U, u, o'⟩ := And.intro (exists_on N) (exists_on A)
    exact ⟨(T ∪ U) \ V, by sites, (t.union u).mono Set.sdiff_subset, by sites, by sites⟩
  obtain ⟨R, r, i, e⟩ := exists_infinite (v.union t)
  have this (u) : ∃ B, 𝓛.Values u A B ∧ ∀ z, On (T ∪ R) (B z) ∧ exc (𝓛.emb 0 N) (B z) = exc (Fun.const E N) A := by
    have x : (Maass.sys (Fun.const E N) A).Over (surface S j).const (surface S j).field := Sys.over_sys.2 ⟨by simp, a, p⟩
    obtain ⟨X, k, -, h⟩ := 𝓛.exists_holds u x v
    obtain ⟨B, b, e'⟩ := Huge.reduces_iff.1 h
    replace k := congrFun (k.rank_eq ▸ e' ▸ k.valid.rank_toSample)
    have l := b.hasLim
    obtain ⟨U, c, o⟩ := id l
    obtain ⟨σ, f, m⟩ := exists_perm_image t c i (by sites)
    refine ⟨_, On.fixed oA f ▸ b.perm σ, fun z => ⟨On.mono (On.image (o z) σ) (by grind), ?_⟩⟩
    rw [← 𝓛.emb_neutral u n]; nth_rw 1 [← On.fixed oN f]; simpa using k z
  choose B b o using this
  exact ⟨⟨T ∪ R, N, A, neutralLat 𝓛 N, B, _, exc (Fun.const E N) A, deg, g, 1⟩,
    ⟨fun u => ⟨t.union r, show Lies (T ∪ R) (neutralLat 𝓛 N) by sites, fun z => (o u z).1, inf_le_right, fun z => by simpa using (o u z).2, p, l⟩, n, a, On.inl oN, On.inl oA, rfl, b, ⊤,
      Class.top _, by rw [Lax.map_top]; exact (mul_one _).symm⟩, by dsimp; sites, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem exists_factor {X : Sys (Fun E)} (x : X.Over (𝓛.neutral.image (Fun.const E)) (surface S j).field) (deg g) (v : V.Countable) (l : 0 ≤ deg) :
    ∃ F : Form 𝓛, F.Valid ∧ Disjoint V F.sites ∧ F.sys = X ∧ F.deg = deg ∧ F.gen = g ∧ F.count = 1 ∧
      ∀ u, ∃ N : Space 𝓛.K 𝓛.Q.P, N.Valid ∧ 𝓛.Reduces u X N.toSample₂ ∧ factor N deg g = F.amb u := by
  obtain ⟨N, A, T, -, d, o, o', rfl⟩ := X.exists_off v
  obtain ⟨⟨N, n, rfl⟩, a, p⟩ := Sys.over_sys.1 x
  obtain ⟨F, f, d, rfl, rfl, e, rfl, rfl, c⟩ := exists_values (𝓛 := 𝓛) deg g n a p v (On.mono (by simpa using o) d.subset_compl_left) (by sites) l
  refine ⟨F, f, d, e, rfl, rfl, c, fun u => ⟨⟨F.sites, 𝓛.emb u F.N, F.B u, F.rank⟩, ⟨f.countable, by simpa using f.source_on, f.values_on u, fun z => ?_, f.rank_pos⟩,
    (f.values u).reduces _, by simp [factor, amb, c, f.lat, lat_emb n]⟩⟩
  simpa [f.lat, 𝓛.emb_neutral u n] using (f.amb u).rank_eq z

end Form
end RankTwoForms.Lift
