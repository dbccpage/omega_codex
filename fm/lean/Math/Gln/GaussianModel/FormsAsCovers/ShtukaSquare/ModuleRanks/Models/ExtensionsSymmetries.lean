import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Models.FrameRepresentations
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.StableIdeals.SubsequenceDiagonals

namespace FormsAsCovers.Blur.ModuleRanks.Models
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Set Filter Topology Grand Grand.Variety FormsAsCovers.Blur.True
open GaussianFoundations.TestsBoundedBy (even odd)
variable {K F E F' 𝔻 : Type} [OpField K] [OpField F] [OpField E] [OpField F'] [Consts K F] [AddCommGroup 𝔻] {ν r : ℝ} {d : ℕ} {ω : ℕ → ℝ} {τ : ℚ}
  {X : Tower K F late Unit d} {B : Base K F E F'} {p : 𝔻 → ℚ} {𝔞 𝔟 : Set (𝔻 × UltraPower F' late)}
  {𝓢 𝓢' : Graded 𝔻 (UltraPower F' late)} {Φ Φ' : 𝔻 → 𝔻 → UltraPower F' late → UltraPower E late}

theorem exists_const_hom {γ : F →ₒ F} (h : IsAuto K γ) : ∃ χ : K →ₒ K, ∀ a, γ (emb K F a) = emb K F (χ a) :=
  let ⟨χ, e⟩ := h.const; ⟨⟨χ, fun g a => (emb K F).injective (by simp only [← e, map_smul]), fun a => by simpa using congrArg norm (e a).symm⟩, e⟩

theorem eventually_comp {P : ℝ → ℕ → Prop} (h : ∀ ε > 0, ∀ᶠ n in late, P ε n) (mono : ∀ ε δ n, 0 < ε → ε ≤ δ → P ε n → P δ n) :
    ∀ᶠ j in Steady.fast, ∀ ε > 0, ∀ᶠ m in late, P ε (j m) :=
  eventually_errors (fun ε z => Steady.eventually_fast (.of_forall fun _ => h ε z)) fun _ _ _ z l h => h.mono fun _ => mono _ _ _ z l

theorem rank_comp (c : ℕ → E) : ∀ᶠ j in Steady.fast, ‖UltraPower.mk late (c <| j ·)‖ = ‖UltraPower.mk late c‖ :=
  (eventually_comp (Metric.tendsto_nhds.1 (UltraPower.tendsto_rank late c)) fun _ _ _ _ l h => h.trans_le l).mono fun _ h =>
    tendsto_nhds_unique (UltraPower.tendsto_rank ..) (Metric.tendsto_nhds.2 h)

theorem Near.comp {A A' : ℕ → Set F} (h : Near K ω r A A') : ∀ᶠ j in Steady.fast, Near K (ω <| j ·) r (A <| j ·) (A' <| j ·) :=
  eventually_comp h fun _ _ _ z l h => h.weaken (mul_le_mul_of_nonneg_right l (nonneg_of_mul_nonneg_right h.nonneg z)) (by linarith)

theorem IsFrame.comp {A P} {e : ℕ → K} (h : IsFrame (F₁ := F) ω r A P e) : ∀ᶠ j in Steady.fast, IsFrame (ω <| j ·) r (A <| j ·) (P <| j ·) (e <| j ·) := by
  filter_upwards [rank_comp e, Steady.eventually_fast (.of_forall fun _ => h.share), h.le.comp, h.ge.comp] with j a b c d
  exact ⟨fun _ => h.idem _, fun _ => h.fix _, a.trans h.rank, b, c, d⟩

theorem Carries.comp {x : E →ₒ F'} {P P' e f ζ} (h : Carries x ω P P' e f ζ) :
    ∀ᶠ j in Steady.fast, Carries x (ω <| j ·) (P <| j ·) (P' <| j ·) (e <| j ·) (Steady.fastSubsequence j f) (Steady.fastSubsequence j ζ) := by
  obtain ⟨fix, z, c, rfl, rfl, h⟩ := h
  filter_upwards [Steady.jump_mk fun _ => z, Steady.jump_mk fun _ => c, rank_comp fun m => od (e m) * c m - c m, eventually_comp h fun _ _ _ z l h =>
    Small.weaken h (mul_le_mul_of_nonneg_right l (nonneg_of_mul_nonneg_right ((norm_nonneg _).trans h.choose_spec.2) z)) l] with j a b n k
  refine ⟨?_, _, _, a.symm, b.symm, k⟩
  rw [Steady.fastSubsequence, b]; simpa only [mk_sub, mk_mul, ← oddEmbedding_mk, fix, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] using n

variable [Serves K F] [NeZero d]

variable (X B) in
theorem exists_trivial (add : ∀ a b, p (a + b) = p a + p b) (pν : 0 < ν) (pτ : 0 ≤ τ) (small : ν * τ ^ d < 1) : ∃ Φ, Comes X B p ν τ (.closure ∅) Φ :=
  let ⟨_, good, _, _, h⟩ := ((eventually_good X B pν).and (eventually_frames X pν pτ small)).exists
  (good.exists_comes h add (by simp) (by simp)).imp fun _ => And.left

namespace Comes
variable (h : Comes X B p ν τ 𝓢 Φ)
include h

theorem extend (add : ∀ a b, p (a + b) = p a + p b) (neg : ∀ q ∈ 𝓢.all ∪ 𝔞, p q.1 < 0 → q.2 = 0) (count : 𝔞.Countable)
    (keeps : ∀ q ∈ 𝔞, ∀ t, Keeps X B q.2 t (p q.1 + t)) (free : ∀ q ∈ 𝔟, p q.1 = 0 ∧ q.2 ∈ range (UltraPower.map late B.x)) :
    ∃ Φ', Comes X B p ν τ (.closure (𝓢.all ∪ 𝔞 ∪ 𝔟)) Φ' ∧ ∀ a b, ∀ f ∈ 𝓢.sec (b - a), Φ' a b f = Φ a b f := by
  obtain ⟨j, ⟨good, P, e, x, g⟩, k⟩ := (((eventually_good X B h.pos).and h.frames).and
    ((eventually_countable_ball count).2 fun q m => eventually_countable_forall.2 fun t => (keeps q m t).eventually h.pos)).exists
  refine (good.exists_comes (𝔞 := 𝓢.all ∪ 𝔞 ∪ 𝔟) x add (fun q m => m.elim (neg q) fun m l => (l.ne (free q m).1).elim) fun a b f m la lb => ?_).imp
    fun Φ' ⟨h', g'⟩ => ⟨h', fun a b f m => ?_⟩
  swap
  · by_cases! l : τ < p a ∨ τ < p b
    · rw [h.zero m l, h'.zero (Graded.subset_closure (a := (_, f)) (.inl (.inl m))) l]
    · exact good.unique x (g' (Graded.subset_closure (.inl (.inl m))) l.1 l.2) (g m l.1 l.2) l.1 l.2
  have eq : p b = p (b - a) + p a := by rw [← add, sub_add_cancel]
  obtain (m | m) | m := m
  · exact ⟨_, g m la lb⟩
  · rw [eq] at lb ⊢; exact k _ m _ x la lb
  · obtain ⟨z, ζ, rfl⟩ := free _ m
    rw [eq, z, zero_add]; exact ⟨_, .other (good.embeds x la) ζ⟩

theorem map {γ : ℕ → F →ₒ F} {auto : ∀ n, IsAuto K (γ n)} {c : ℚ} {pos : 0 < c} (above : ∀ n, X.Above (X.map (auto n) pos)) {φ : ℕ → F' →ₒ F'} {ψ : ℕ → E →ₒ E}
    (y : ∀ m s, φ m (B.y s) = B.y (γ m s)) (x : ∀ m s, φ m (B.x s) = B.x (ψ m s)) (eq : ∀ a b, ∀ f' ∈ 𝓢'.sec (b - a), ∃ a₀ b₀, ∃ f ∈ 𝓢.sec (b₀ - a₀),
      p a₀ = c * p a ∧ p b₀ = c * p b ∧ termwise φ f = f' ∧ termwise ψ (Φ a₀ b₀ f) = Φ' a b f') : Comes X B p (ν * c ^ d) (τ / c) 𝓢' Φ' := by
  have pν : 0 < ν * c ^ d := mul_pos h.pos (by positivity)
  choose χ const using fun n => exists_const_hom (auto n)
  obtain ⟨T, count, lies⟩ := h.lies
  obtain ⟨j, ⟨fine, P, e, frames, g⟩, late⟩ := (((eventually_fine X h.pos).and h.frames).and (eventually_of_tower_sequence above pν)).exists
  refine ⟨pν, fun {a b f'} m l => ?_, EventuallyExtends.comesOn (𝔞 := 𝓢'.all) (P := fun t m => γ m (P (c * t) m)) (e := fun t m => χ m (e (c * t) m))
    (late (level X ν j) (fun m => χ m (constantOfNorm K (level X ν j m))) (fun m => ?_) (by simpa using fine.rank)) pν (fun t l => ?_) (fun a b f' m la lb => ?_) count fun a b f' m _ _ => ?_⟩
  · obtain ⟨a₀, b₀, f, m, ea, eb, -, e⟩ := eq a b f' m
    rw [← e, h.zero m (by simpa only [ea, eb, div_lt_iff₀' pos] using l), map_zero]
  · simp only [level, Tower.map, Fintype.card_unique, mul_one]; field_simp
  · have k := frames _ ((le_div_iff₀' pos).1 l)
    refine ⟨fun m => by rw [← map_mul, k.idem], fun m => by rw [← const, ← map_mul, k.fix], ?_, by simpa using k.share,
      k.le.imp fun m _ _ h => ?_, k.ge.imp fun m _ _ h => ?_⟩
    · rw [← termwise_mk, OpHom.rank_map, k.rank, mul_assoc, ← mul_pow, mul_max_of_nonneg _ _ (by positivity)]; simp
    all_goals simpa only [cut, image_tens, image_singleton, const] using! h.map (auto m)
  · obtain ⟨a₀, b₀, f, m₀, ea, eb, rfl, e⟩ := eq a b f' m
    replace g := g m₀; rw [ea, eb] at g
    have k (m a) : ψ m (B.k a) = B.k (χ m a) := B.x.injective (by rw [← x, ← B.comm, y, const, B.comm])
    simpa only [y, k, e] using (g ((le_div_iff₀' pos).1 la) ((le_div_iff₀' pos).1 lb)).map φ ψ x (termwise_mk φ) (termwise_mk ψ)
  · obtain ⟨a₀, b₀, f, m, -, -, -, e⟩ := eq a b f' m
    exact e ▸ (OpHom.lies_iff _).2 (lies m (Nominal.lies _))

theorem fastSubsequence [Countable 𝔻] (sub : 𝔞 ⊆ 𝓢.all) (count : 𝔞.Countable) : ∀ᶠ j in Steady.fast, ∀ 𝓢' Φ', Comes X B p ν τ 𝓢' Φ' →
    Prod.map id (Steady.fastSubsequence j) '' 𝔞 ⊆ 𝓢'.all → ∃ k : ℚ → (UltraPower K late)ˣ,
      ∀ ⦃a b f⦄, (b - a, f) ∈ 𝔞 → B.odd (k (p b)) * Steady.fastSubsequence j (Φ a b f) = Φ' a b (Steady.fastSubsequence j f) * B.odd (k (p a)) := by
  have := count.to_subtype
  obtain ⟨j₀, P, e, good, x, g⟩ := h.exists_good
  filter_upwards [eventually_countable_forall.2 fun T => eventually_comp (good.isLate T) fun _ _ _ _ l k => k.mono h.pos l,
    eventually_countable_forall.2 fun t => eventually_imp_distrib_left.2 fun l => (x t l).comp, Steady.jump_mk (F := E) 0,
    eventually_countable_forall.2 fun a => eventually_countable_forall.2 fun b => (eventually_countable_ball (count.preimage (Prod.mk_right_injective (b - a)))).2 fun f m =>
      eventually_imp_distrib_left.2 fun l : p a ≤ τ ∧ p b ≤ τ => (g (sub m) l.1 l.2).comp] with j late frames zero gives 𝓢' Φ' h' mem
  obtain ⟨T, c, lies⟩ := exists_lies fun a b (q : 𝔞) => Steady.fastSubsequence j (Φ a b q.1.2)
  obtain ⟨i, ⟨⟨good, self⟩, P', e', x', g'⟩, u, θ, off, apart, l, k⟩ := ((((eventually_good X B h.pos).and (eventually_good X (.self K F) h.pos)).and h'.frames).and
    (EventuallyExtends.transfer late h.pos frames (c.preimage odd.injective))).exists
  refine (good.change k self x').imp fun k c a b f m => ?_
  have m' : Steady.fastSubsequence j f ∈ 𝓢'.sec (b - a) := mem ⟨_, m, rfl⟩
  by_cases! le : τ < p a ∨ τ < p b
  · replace zero : Steady.fastSubsequence j (0 : UltraPower E Variety.late) = 0 := by simpa using zero
    rw [h.zero (sub m) le, h'.zero m' le, zero]; simp
  rw [good.unique x' (g' m' le.1 le.2) (c le.1 le.2 (B.tensor (P := fun t m => P t (j m)) (e := fun t m => e t (j m)) (gives a b f m le) (frames _ le.1).share apart
    ((((lies.apply a).apply b).apply ⟨_, m⟩).mono fun s i => ?_) off l)) le.1 le.2, mul_assoc, ← map_mul]
  · simp
  obtain ⟨s | s, rfl⟩ := GaussianFoundations.TestsBoundedBy.halves.surjective s
  exacts [.inl ⟨s, trivial, rfl⟩, .inr ⟨s, i, rfl⟩]

theorem corner : ∃ T : Set Site, T.Countable ∧ ∀ q, q * q = q → q ≠ 0 → Lies Tᶜ q →
    Comes X B p (‖q‖ * ν) τ 𝓢 (fun a b f => B.odd q * Φ a b f) ∧ ∀ a b, ∀ f ∈ 𝓢.sec (b - a), Commute (B.odd q) (Φ a b f) := by
  obtain ⟨T, count, lies⟩ := h.lies
  have comm {q} (o : Lies Tᶜ q) (a b f) (m : f ∈ 𝓢.sec (b - a)) : Commute (B.odd q) (Φ a b f) :=
    (apart_of_lies (lies m (Nominal.lies _)) ((UltraPower.map late B.k).lies_iff.2 o)).symm.commute
  refine ⟨T, count, fun q idem ne off => ⟨?_, comm off⟩⟩
  have pν := mul_pos (norm_pos_iff.2 ne) h.pos
  obtain ⟨j, ⟨fine, P, e, x, gives⟩, good⟩ := (((eventually_fine X h.pos).and h.frames).and (eventually_good X B pν)).exists
  obtain ⟨S, count', on⟩ := exists_lies (P, e)
  obtain ⟨g, hg⟩ := exists_even (count.union count')
  obtain ⟨w, i, rank⟩ := exists_idempotent K (norm_nonneg q) (rank_le_one q)
  have lev (m) : level X (‖q‖ * ν) j m = level X ν j m * ‖q‖ := by unfold level; ring
  have near : Near K (fun _ => ‖q‖) 0 (fun _ => {emb K F w}) fun _ => {emb K F w} := fun _ _ => .of_forall fun _ => (Close.refl _).weaken (by positivity) (by linarith)
  have one : IsFrame (fun _ => ‖q‖) ‖q‖ (fun _ => {emb K F w}) (fun _ => emb K F w) fun _ => w :=
    ⟨fun _ => i, fun _ => by rw [← map_mul, i], by simpa, by simp [rank], near, near⟩
  obtain ⟨onP, one'⟩ := lies_prod.1 (on.mono (subset_union_right (s := T)))
  have fin (t m) := X.finite (fun _ => t) (j m)
  obtain ⟨θ, frames⟩ := IsFrame.like (S := Iic τ) (B := fun t m => cut K (level X (‖q‖ * ν) j m) (X.pad (fun _ => t) (j m)))
    (fun t l => ((x t l).tens one ((x t l).slim_cut_of_isFrame fine) one.isDimensionOne_singleton).copy g) <| (fine.rank (K := K)).mp <| (good.fine.rank (K := K)).mono fun m a b => by
      obtain ⟨σ, eq⟩ := exists_assoc
      have f (t) := finite_tens (finite_tens (fin t m) (finite_singleton (emb K F (constantOfNorm K (level X ν j m))))) (finite_singleton (emb K F w))
      refine (((Like.copy f g fun _ => rfl).symm.trans (.copy f σ fun t => ?_)).trans (.of_rank (q := ev (constantOfNorm K (level X ν j m)) * od w)
        (by rw [norm_even_mul_odd, a, b, rank, lev]) _)).weaken (by simp) (by simp)
      simp only [tens_eq, image2_singleton_right, image_image, map_mul, smul_mul', map_ev, map_oddEmbedding, (eq _).1, (eq _).2.1, (eq _).2.2, mul_assoc]
  have apart (t m) : P t m ⫫ emb K F (g • od w) := ⟨_, (onP.apply t).apply m, (OpHom.lies_iff _).2 (hg w).2⟩
  replace frames : Frames X (‖q‖ * ν) τ j (fun t m => θ m * (emb K F (g • od w) * P t m)) fun t m => g • od w * e t m := fun t l => by
    convert frames t l using 1
    · exact funext lev
    · ring
    · ext m; beta_reduce; rw [smul_mul', (hg _).1 ((onP.apply t).apply m), ← (apart t m).commute, map_smul, map_oddEmbedding]
    · ext m; rw [commute_evenEmbedding_oddEmbedding, smul_mul', (hg _).1 ((one'.apply t).apply m)]
  have fresh : Lies Tᶜ (g • od w) := (hg w).2.mono (by simp)
  replace i : g • od w * g • od w = g • od w := by rw [← smul_mul', ← map_mul, i]
  rw [← norm_hom od, ← rank_smul g] at rank
  generalize g • od w = u at *
  replace gives : B.Gives (level X (‖q‖ * ν) j) p τ 𝓢.all (fun a b f => B.odd (UltraPower.diag late u) * Φ a b f) (fun t m => θ m * (emb K F u * P t m)) fun t m => u * e t m :=
    fun a b f m la lb => by
      obtain ⟨fix, z, c, rfl, eq, null⟩ := B.tensor (θ := (θ · |>.1)) (ω' := level X (‖q‖ * ν) j) (gives m la lb) (x _ la).share apart (lies m (Nominal.lies _))
        (lies_pi.2 fun _ => (OpHom.lies_iff _).2 fresh) (.of_forall fun m => by rw [lev, OpHom.rank_map, rank, mul_comm])
      have := Carries.of_null (good.embeds frames lb).idem (good.embeds frames lb).fix null
      rwa [← B.odd_mk, mk_mul, map_mul, mul_assoc, B.odd_mk (e _), eq, fix] at this
  obtain ⟨T', c', -, lies'⟩ := good.lies frames
  obtain ⟨v, unit, eq⟩ := exists_conjugate idem (f := UltraPower.diag late u) (by rw [← map_mul, i]) (by simp [rank])
  obtain ⟨σ, fix, o⟩ := (lies_prod.2 ⟨off, (UltraPower.diag late).lies_iff.2 fresh⟩).exists_copy count (Nominal.lies v)
  replace eq := congrArg (σ • ·) eq
  simp only [Prod.smul_mk, Prod.mk.injEq] at fix; simp only [smul_mul', fix] at eq
  refine conj (Φ := fun a b f => B.odd (UltraPower.diag late u) * Φ a b f) ⟨pν, fun m l => by simp [h.zero m l],
    good.isLate.comesOn pν frames gives c' fun _ _ _ m la lb => lies' (gives m la lb) la lb (Nominal.lies _)⟩ (fun _ => (show IsUnit (σ • v) from unit.map (MulSemiringAction.toRingHom 𝔖 _ σ)).unit) fun a b f m => ?_
  rw [IsUnit.unit_spec, mul_assoc, ← (comm o a b f m).eq, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, eq]

end Comes
end FormsAsCovers.Blur.ModuleRanks.Models
