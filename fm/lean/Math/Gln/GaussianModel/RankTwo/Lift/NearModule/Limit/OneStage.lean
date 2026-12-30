import Gln.GaussianModel.RankTwo.Lift.NearModule.Limit.Place
import Gln.GaussianModel.RankTwo.Lift.NearModule.Limit.SlowGrowthDiagonals
import Gln.GaussianModel.RankTwo.Lift.NearModule.Series.ModerateSequences
import Gln.GaussianModel.RankTwo.Lift.NearModule.Series.NeutralSubspaces

noncomputable section
namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Planes Square Filter Topology ValuedField Heights Real

variable {τ : Scale} {L Ω E : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {W : AllFields τ L} {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings]
  [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {Y : Coordinate W} {R : S.Realises Y} {j : SitedFieldEmbedding S.const.lin E}
  {𝒢 : Heights.Ground Q R j} {𝓛 : Legs S j} {ι κ : Type} [Finite ι] [Finite κ] {T : Set Site} {t : ℕ → ℝ} {c ε : ℝ}
set_option linter.unusedSectionVars false

abbrev own : Set Site := zone 0 ∪ zone 6

theorem countable_auxSet : own.Countable := (countable_zone 0).union (countable_zone 6)

theorem disjoint_stage_sites_reserved : Disjoint own reserved := by simp (disch := decide) [disjoint_zone]

theorem exists_ofReal_le {η} (e : 0 < ε) (p : 0 < η) : ∃ ζ > 0, ζ ≤ ε ∧ ENNReal.ofReal ζ ≤ η :=
  let ⟨r, _, a, b⟩ := ENNReal.lt_iff_exists_real_btwn.1 p
  ⟨min ε r, by simpa [e] using a, by simp, (ENNReal.ofReal_le_ofReal (by simp)).trans b.le⟩

theorem window_mono {s} {A B : Set (PrimePlace L)} (h : ∀ x : PrimePlace L, s ≤ log x.1 → x ∈ A → x ∈ B) :
    window Θ.primes 1 s A ≤ window Θ.primes 1 s B := by
  simp only [window_apply]
  exact Finset.sum_le_sum fun p m => mul_le_mul_right (MeasureTheory.measure_mono fun v => h (p, v) (mem_primesIn.1 m).1) _

theorem Stands.genericExcess_eq {A} {X : E.Sub ι} (h : Stands 𝒢 A X) (k : Concrete 𝒢 𝓛 c) [Q.Taylor] {B Z} (h' : Stands 𝒢 B Z) : genericExcess A B = exc X Z := by
  refine tendsto_nhds_unique (Taylor.deep 0 h.1.toTop h'.1.toTop) ((𝓛.emb 0).excess_hom_eq X Z ▸
    ((tendsto_excMod_atTop _ _).comp (tendsto_id.atTop_mul_const k.pos)).congr' ((eventually_gt_atTop 0).mono fun θ p => ?_))
  simpa only [map_zero, Function.comp, id, h.2, h'.2, mirror_mirror h.1.mem, mirror_mirror h'.1.mem] using k.excMod_emb 0 h.1.mirror h'.1.mirror p

variable (𝒢 t) in
structure Reads (A : ℕ → Posn → L.Sub ι) (X : ℕ → E.Sub ι) : Prop where
  rational : Q.Rational Θ.field atTop t A
  stands : ∀ᶠ n in atTop, Stands 𝒢 (A n) (X n)

variable [H : Q.Rationals] [Q.Taylor]

theorem Stands.reads {A} {X : E.Sub ι} (h : Stands 𝒢 A X) (l : Tendsto t atTop atTop) : Reads 𝒢 t (fun _ => A) fun _ => X :=
  ⟨(H.out le_rfl l).fixed le_rfl le_rfl h.1.toIsFn, .of_forall fun _ => h⟩

namespace Reads
variable {A B : ℕ → Posn → L.Sub ι} {X Z : ℕ → E.Sub ι} (h : Reads 𝒢 t A X)
include h

theorem laws : Q.RationalLaws Θ.field atTop t := H.out le_rfl h.rational.tendsto

protected theorem inf (k : Reads 𝒢 t B Z) : Reads 𝒢 t (fun n σ => A n σ ⊓ B n σ) fun n => X n ⊓ Z n :=
  ⟨h.laws.inf h.1 k.1, k.2.mp (h.2.mono fun _ h => h.inf)⟩

protected theorem map (m : Mat ι κ) : Reads 𝒢 t (fun n σ => (A n σ).map m) fun n => (X n).map m := ⟨h.laws.map m h.1, h.2.mono fun _ h => h.map m⟩

protected theorem comap (m : Mat κ ι) : Reads 𝒢 t (fun n σ => (A n σ).comap m) fun n => (X n).comap m := ⟨h.laws.comap m h.1, h.2.mono fun _ h => h.comap m⟩

protected theorem sup (k : Reads 𝒢 t B Z) : Reads 𝒢 t (fun n σ => A n σ ⊔ B n σ) fun n => X n ⊔ Z n := by
  simp only [Lin.Sub.sup_eq_map]; exact ((h.comap _).inf (k.comap _)).map _

protected theorem top : Reads 𝒢 t (fun _ _ => (⊤ : L.Sub κ)) fun _ => ⊤ := by convert h.comap (0 : Mat κ ι) <;> ext <;> simp

theorem exists_on (c : T.Countable) (d : Disjoint (zone 6) T) (o : ∀ᶠ n in atTop, On T (X n)) :
    ∃ B, Reads 𝒢 t B X ∧ ∀ᶠ n in atTop, ∀ σ, On (T ∪ zone 6) (B n σ) := by
  obtain ⟨g, k⟩ := skolem.1 <| show ∀ᶠ n in atTop, ∃ g, Stands 𝒢 (fun σ => perm g (A n σ)) (X n) ∧ ∀ σ, On (T ∪ zone 6) (perm g (A n σ)) by
    filter_upwards [h.2, o] with n h o
    obtain ⟨V, v, a⟩ := h.1.sites
    obtain ⟨g, f, l⟩ := exists_perm_zone 6 c v d
    exact ⟨g, On.fixed o f ▸ h.copy g, fun σ => On.mono (On.image (a σ) g) l⟩
  exact ⟨_, ⟨h.laws.copy g h.1, k.mono fun _ => And.left⟩, k.mono fun _ => And.right⟩

variable (k : Reads 𝒢 t B Z) (con : Concrete 𝒢 𝓛 c) (e : 0 < ε)
include k con e

theorem eventually_excess_frob_le : ∀ᶠ y in usual Θ t, exc (A y.1 y.2.1.frob) (B y.1 y.2.1.frob) ≤ exc (X y.1) (Z y.1) + ε := by
  filter_upwards [usual_le_log, tendsto_fst_usual.eventually (h.2.and (k.2.and (h.laws.generic h.1 k.1 ε e)))] with y l ⟨a, b, d⟩
  linarith [(abs_le.1 (d y.2.1.frob l)).2, a.genericExcess_eq con b]

theorem usual_reductionRankModulo {θ : ℕ → ℝ} (m : ∀ δ > 0, ∀ᶠ n in atTop, 0 < θ n ∧ |log (θ n)| ≤ δ * t n) : ∀ᶠ y in usual Θ t,
    |Q.reductionRankModulo y.2 (θ y.1) (A y.1 y.2.1.frob) (B y.1 y.2.1.frob) - excMod (θ y.1 * c) (𝓛.emb 0 (X y.1)) (𝓛.emb 0 (Z y.1))| ≤ ε := by
  intro η p
  obtain ⟨ζ, z, l, l'⟩ := exists_ofReal_le e p
  obtain ⟨δ, d, u⟩ := h.laws.reduced h.1 k.1 ζ z
  filter_upwards [u, h.2, k.2, m δ d, h.1.tendsto.eventually_ge_atTop 0] with n u a b ⟨p, m⟩ o s i
  refine (window_mono fun x i' => mt fun u => ?_).trans ((u s (by linarith)).trans l')
  rw [← a.2, ← b.2, con.excMod_emb 0 a.1.mirror b.1.mirror p, map_zero, mirror_mirror a.1.mem, mirror_mirror b.1.mem]
  simpa using (u x.1.frob (i.le.trans i') _ p (by simpa using (abs_nonneg _).trans m) m).trans l

end Reads

theorem Reads.kernels {α : Type} [Fintype α] [Nonempty α] {A : α → ℕ → Posn → L.Sub ι} {X : α → ℕ → E.Sub ι} (h : ∀ k, Reads 𝒢 t (A k) (X k)) :
    Reads 𝒢 t (fun n σ => kernels (A · n σ)) fun n => kernels (X · n) := by
  have e {L : Lin} (A : α → L.Sub ι) : RankTwoForms.kernels A = Finset.univ.inf fun k => (A k).comap (.pull (·, k)) := by ext; simp [RankTwoForms.kernels]
  simp only [e]
  induction (Finset.univ : Finset α) using Finset.cons_induction with
  | empty => exact (h (Classical.arbitrary _)).top
  | cons k s _ i => simpa only [Finset.inf_cons] using ((h k).comap _).inf i

theorem Concrete.tendsto_dist (con : Concrete 𝒢 𝓛 c) {A B} {X Z : E.Sub ι} (a : Stands 𝒢 A X) (b : Stands 𝒢 B Z) :
    Tendsto (fun σ => dist (A σ) (B σ)) Posn.atTop (𝓝 (dist X Z)) := by
  rw [dist_eq_excess_add_excess, ← a.genericExcess_eq con b, ← b.genericExcess_eq con a]; exact (a.1.tendsto_dist b.1.toIsFn).mono_left Posn.atTop_le_cocompact

theorem Concrete.exists_const (con : Concrete 𝒢 𝓛 c) (X : E.Sub ι) (T) : ∃ Z, On T Z ∧ (𝓛.neutral X → On T X → Stands 𝒢 (fun _ => Z) X ∧ rk Z = rk X) := by
  by_cases h : 𝓛.neutral X ∧ On T X; swap; exact ⟨⊤, Class.top _, by tauto⟩
  obtain ⟨Z, n, rfl⟩ := 𝒢.neutral_iff.1 (con.sizes ▸ h.1)
  have f : Q.IsFn₂ fun _ => Z := .const (Θ.neutral_mem n)
  have s : Stands 𝒢 (fun _ => Z) (𝒢.germ fun _ => Z) := ⟨f, congrArg _ (funext fun t => Θ.tr_neutral t n)⟩
  obtain ⟨V, l, c, o⟩ := h.2
  exact ⟨Z, ⟨V, l, c, fun g f => by simpa [o g f] using con.tendsto_dist (s.copy g) s⟩, fun _ _ => ⟨s, by simpa using 𝒢.tendsto_rk f⟩⟩

variable (L Ω) in
structure Stage (α : Type) where
  r : ℝ
  pos : 0 < r
  ker : α → L.Sub Unit
  on_ker (k) : On own (ker k)
  rank (k) : 1 - rk (ker k) ≤ r
  (Γ Γ' : SubspacePairCondition Ω → L.Sub Unit)
  on_fst (q) : On (zone 1 ∪ zone 2) (Γ q)
  on_snd (q) : On (zone 3 ∪ zone 4) (Γ' q)

instance {α} : Nonempty (Stage L Ω α) := ⟨1, one_pos, fun _ => ⊤, fun _ => Class.top _, by simp, _, _, fun _ => Class.top _, fun _ => Class.top _⟩

variable {α : Type} [Fintype α] [Nonempty α] (g : α → Lattices.G)

variable (W Q) in
structure Stage.Meets (P : Stage L Ω α) (x : PrimePlace L) (q : SubspacePairCondition Ω) (a : α → L.Sub Unit) (θ ε : ℝ) : Prop where
  rk_fst : rk (P.Γ q) ≤ q.ρ * (1 - rk q.A)
  rk_snd : rk (P.Γ' q) ≤ q.ρ' * (1 - rk q.A')
  hull {s} : 0 < unitAt W x Q → θ * unitAt W x Q ≤ s → q.rank * q.m / 2 - ε * q.Λ ≤
    ((Weight.uniform α).restrict {k | ↑(g k) ∈ q.U}).hull (q.Λ / 2 / P.r) (redMod s (toPlace W x (P.Γ q ⊓ P.Γ' q))) fun k => redMod s (toPlace W x (P.ker k ⊔ a k))

theorem Concrete.usual_stage (con : Concrete 𝒢 𝓛 c) {s z θ} {a : Ω.Sub Unit → α → E.Sub Unit} {ker : ℕ → α → E.Sub Unit} {rel : ℕ → Pad S → E.Sub Unit}
    {d : ℕ → ℝ} {𝒞 : Chart 𝓛 s α} {b : Ω.Sub Unit → α → Posn → L.Sub Unit} {N : Pad S → Posn → L.Sub Unit}
    (l : Tendsto t atTop atTop) (m : ∀ δ > 0, ∀ᶠ n in atTop, 0 < d n ∧ |log (d n)| ≤ δ * t n) (e : 0 < ε) (p : 0 < θ)
    (ha : ∀ A k, Stands 𝒢 (b A k) (a A k)) (off : ∀ A, On (zone 1 ∪ zone 3) A → ∀ k σ, On (zone 5)ᶜ (b A k σ)) (hN : ∀ Z, Stands 𝒢 (N Z) (j Z.N))
    (mk : ∀ k, Moderate 𝒢 t (ker · k)) (mr : ∀ Z ∈ z, Moderate 𝒢 t (rel · Z)) (h : ∀ᶠ n in atTop, 𝒞.IsStage z g a ε (θ * c) (d n * c) (ker n) (rel n)) :
    ∃ J : Pad S → ℕ → Posn → L.Sub Unit, (∀ Z ∈ z, Q.Rational Θ.field atTop t (J Z) ∧ ∀ᶠ n in atTop, ∀ σ, On (zone 0 ∪ reserved ∪ zone 6) (J Z n σ)) ∧
      ∀ᶠ y in usual Θ t, letI σ := y.2.1.frob; ∃ P : Stage L Ω α, (∀ q ∈ s, P.Meets W Q g y.2 q (b (q.A ⊔ q.A') · σ) θ ε) ∧ ∀ Z ∈ z,
        exc (N Z σ) (J Z y.1 σ) ≤ Z.rank * Z.v / 2 + 2 * ε ∧
          (Weight.uniform α fun k => Q.reductionRankModulo y.2 (d y.1) (J Z y.1 σ) (P.ker k ⊔ b Z.A k σ)) ≤ P.r * (Z.err + 2 * ε) := by
  classical
  choose K hK oK using fun k => (mk k).elim fun A m => (Reads.mk m.1 m.2).exists_on (countable_zone 0) (disjoint_zone 6 0) (h.mono fun _ h => h.on_ker k)
  choose! J hJ oJ using fun Z u => (mr Z u).elim fun A m => (Reads.mk m.1 m.2).exists_on ((countable_zone 0).union countable_reserved)
    (by simp (disch := decide) [disjoint_zone]) (h.mono fun _ h => h.on_rel Z u)
  choose Γ oΓ hΓ using fun q => con.exists_const (𝒞.Γ q) (zone 1 ∪ zone 2)
  choose Γ' oΓ' hΓ' using fun q => con.exists_const (𝒞.Γ' q) (zone 3 ∪ zone 4)
  choose M oM hM using fun q => con.exists_const (𝒞.M q) (zone 5)
  replace hΓ q u := hΓ q (𝒞.fits q u).neutral_fst (𝒞.fits q u).on_fst
  replace hΓ' q u := hΓ' q (𝒞.fits q u).neutral_snd (𝒞.fits q u).on_snd
  have r0 := 𝒞.pos
  have n0 : (0 : ℝ) < Fintype.card α := by simp [Fintype.card_pos]
  obtain ⟨η, o, small, small'⟩ : ∃ η > 0, (∀ q ∈ s, Fintype.card α * (𝒞.r + η) * (q.rank * q.m / q.Λ - 2 * ε) + η <
      Fintype.card α * 𝒞.r * (q.rank * q.m / q.Λ - ε)) ∧ ∀ Z ∈ z, 𝒞.r * (Z.err + ε) + η < (𝒞.r + η) * (Z.err + 2 * ε) := by
    refine Eventually.exists_gt (.and (s.eventually_all.2 fun _ _ => ?_) (z.eventually_all.2 fun _ _ => ?_)) <;>
      exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp only [add_zero]; gcongr; linarith)
  have const (δ) (p' : 0 < δ) : ∀ᶠ n in atTop, 0 < θ ∧ |log θ| ≤ δ * t n := ((l.const_mul_atTop p').eventually_ge_atTop _).mono fun _ => .intro p
  have source q (u : q ∈ s) : Stands 𝒢 (fun _ => (Γ q ⊓ Γ' q).tens (M q)) ((𝒞.Γ q ⊓ 𝒞.Γ' q).tens (𝒞.M q)) := by
    have e {L : Lin} (X : L.Sub Unit) : X.left α = (X.right α).comap (.pull Prod.swap) := by ext; simp
    simp only [tens, e]
    exact ((((hΓ q u).1.inf (hΓ' q u).1).right α).comap _).inf ((hM q (𝒞.neutral q) (𝒞.on_M q)).1.right _)
  have target (q : SubspacePairCondition Ω) := Reads.kernels (𝒢 := 𝒢) (t := t) (A := fun k n σ => if ↑(g k) ∈ q.U then K k n σ ⊔ b (q.A ⊔ q.A') k σ else ⊤)
    (X := fun k n => if ↑(g k) ∈ q.U then ker n k ⊔ a (q.A ⊔ q.A') k else ⊤) fun k => by split_ifs; exacts [(hK k).sup ((ha _ k).reads l), (hK k).top]
  refine ⟨J, fun Z u => ⟨(hJ Z u).1, oJ Z u⟩, ?_⟩
  filter_upwards [tendsto_fst_usual.eventually (h.and (eventually_all.2 oK)), eventually_all.2 fun k => (hK k).top.eventually_excess_frob_le (hK k) con o,
    s.eventually_all.2 fun q u => ((source q u).reads l).usual_reductionRankModulo (target q) con o const,
    z.eventually_all.2 fun Z u => (((hN Z).reads l).eventually_excess_frob_le (hJ Z u) con e).and <|
      eventually_all.2 fun k => (hJ Z u).usual_reductionRankModulo ((hK k).sup ((ha Z.A k).reads l)) con o m] with ⟨n, x⟩ ⟨h, oK⟩ rank fills pads
  refine ⟨⟨𝒞.r + η, by positivity, (K · n x.1.frob), fun k => oK .., fun k => ?_, Γ, Γ', oΓ, oΓ'⟩,
    fun q u => ⟨(hΓ q u).2.trans_le (𝒞.fits q u).rk_fst, (hΓ' q u).2.trans_le (𝒞.fits q u).rk_snd, fun {s} pos le => ?_⟩,
    fun Z u => ⟨by linarith [(pads Z u).1, h.excessLeHalfAdd Z u], ?_⟩⟩
  · have := rank k; simp [excess_of_ge₂ le_top] at this; linarith [h.rank k]
  · have q0 := q.pos; have s0 := mul_pos p pos
    have := disjoint_stage_sites_reserved; have : Disjoint (zone 1 ∪ zone 2 ∪ (zone 3 ∪ zone 4)) (zone 5) := by simp (disch := decide) [disjoint_zone]
    refine le_trans ?_ (excMod_le_hull _ (countable_zone 5) (Galois.Point.on _ (by sites [oΓ q, oΓ' q]))
      (fun k => Galois.Point.on _ (Class.sup _ (by sites [oK k x.1.frob]) (off _ (Class.sup _ (On.inl q.on_A) (On.inr q.on_A')) ..)))
      ((toPlace W x).on (oM q)) (s0.trans_le le) (by positivity) ?_)
    · have low := (h.fills q u).trans (sub_le_iff_le_add.1 (abs_sub_le_iff.1 (fills q u)).2)
      rw [← excMod_toPlace pos p, map_kernels, Galois.Point.map_tens _ (by sites [oΓ q, oΓ' q, oM q])] at low
      simp only [apply_ite, Lax.map_top] at low
      grw [← excMod_mono _ _ le s0, ← sub_le_iff_le_add'.2 ((small q u).le.trans low)]
      apply le_of_eq; dsimp only; field
    · rw [Spec.rk_eq, (hM q (𝒞.neutral q) (𝒞.on_M q)).2, div_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith [𝒞.rk_M q, mul_pos n0 o]
  · grw [Weight.mono _ (fun k => sub_le_iff_le_add.1 (abs_le.1 ((pads Z u).2 k)).2) (.of_finite _) (.of_finite _), Weight.map_add, Weight.const,
      Weight.IsMean.mass_eq, Weight.uniform_apply, h.share Z u, ← small' Z u]
    apply le_of_eq; field

end RankTwoForms.Lift.Near
