import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.AbsorbingSystems.SmallEntropy
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.AbsorbingSystems.IrrationalConstants
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.AbsorbingSystems.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Flags.Basic
import Gln.GaussianModel.SteinbergRankThree.Frames.LeftFractions.Entropy.Main
import Gln.GaussianModel.SteinbergRankThree.Frames.PolynomialGrowth.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.Conjugates

namespace SteinbergRankThree.Pads
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass MeasureTheory Real

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {X M : Sys Ω} {ε δ q r Λ : ℝ} {A B : Ω.Sub Unit} {U : Set Site}
  {Φ : Type} [Group Φ] [TopologicalSpace Φ]

theorem over_of_full (x : X ∈ fullSystems F) (k) : X.Over k F := by obtain ⟨A, a, p, rfl⟩ := x; exact Sys.over_sys.2 ⟨k.top, a, p⟩

theorem Mimics.act (h : Mimics k U δ q A B) (σ : PAction Φ F) (l : k ≤ F) (c : ∀ φ {Y : Ω.Sub Unit}, k Y → k (σ φ Y)) (a : F A) (b : F B) (φ) :
    Mimics k U δ q (σ φ A) (σ φ B) := by
  obtain ⟨e, t, h⟩ := h
  have x {Y A : Ω.Sub Unit} (y : k Y) (a : F A) : exc Y (σ φ A) = exc (σ φ⁻¹ Y) A := by
    rw [← (σ φ⁻¹).exc_apply_apply (l y) (σ.mem φ a)]; exact congrArg _ (σ.inv_apply_apply φ a)
  refine ⟨fun Y => e (σ φ⁻¹ Y), by simpa [x k.top a] using t, fun Y Y' y y' o o' m => ?_⟩
  rw [x y a, x y b, x y' a, x y' b]
  exact h _ _ (c _ y) (c _ y') ((σ _).on (l y) o) ((σ _).on (l y') o') ((σ _).mono (l y') (l y) m)

variable [Complete Ω]

theorem Weight.ent_mul_le_hull (W : Weight k F) (x : X ∈ fullSystems F) (m : M ∈ fullSystems F) (p : 1 ≤ Λ) (h : X.hull k Λ ≤ ε * Λ) :
    W.ent (X * M) ≤ W.ent M + (log Λ + 1 + ε * log X.rank⁻¹) := by
  have r := X.rank_le_size.trans X.size_le_one
  obtain ⟨A, a, q, rfl⟩ := x
  rw [Sys.rank_sys] at r ⊢
  have p0 := one_pos.trans_le p
  obtain ⟨Z, z⟩ : ∃ Z, IsMinimiser k Λ ⊤ A Z := ⟨_, isMinimiser k.top p0.le A⟩
  rw [Sys.hull_sys, div_le_iff₀ q] at h
  have s : exc Z A ≤ ε * exc ⊤ A := le_of_mul_le_mul_left (by linarith [z.mul_share_le]) p0
  have n := log_nonneg ((one_le_inv₀ q).2 r)
  grw [W.ent_mul_le a (W.const_le z.mem) q m p (le_div_self p0.le q r), W.const z.mem a, div_div_cancel_left' p0.ne', s, z.corank_le_unnormalisedHull,
    unnormalisedHull_le_mul k.top p0.le, one_div_div, div_le_self q.le p]
  exact le_of_eq (by field_simp; ring)

variable [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} (R : v.Setting Φ)

theorem exists_global : ∃ W : Weight R.const R.field, ∀ X ∈ fullSystems R.field, W.ent X = ent R.const X := by
  let W : Weight R.const R.field := ⟨R.const, le_rfl, R.le, exc,
    fun {Y Z A B} _ _ _ _ => by linarith [excess_triangle₄ Y Z A, excess_triangle₄ Z B A], fun _ _ _ _ => Hulls.excess_submodular₄ .., fun _ _ => rfl,
    fun _ _ _ => by simp, fun _ _ _ _ => excess_inf_sup_of_on_compl₂⟩
  refine ⟨W, ?_⟩
  rintro _ ⟨A, a, -, rfl⟩
  simp only [W.ent_sys a, ent, Sys.hull_sys, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  exact congrArg (· / _) <| setIntegral_congr_fun measurableSet_Ioc fun τ t => le_antisymm
    (le_rawHull fun K m => (W.hull_le a m t.1).trans_eq (by rw [div_eq_inv_mul]))
    ((rawHull_le (inv_pos.2 t.1).le (W.mem_flag a τ)).trans_eq (by rw [Weight.hull, div_eq_inv_mul]))

theorem ent_le_mul (W : Weight R.const R.field) (x : X ∈ fullSystems R.field) (m : M ∈ fullSystems R.field) : W.ent M ≤ W.ent (X * M) :=
  W.ent_le_mul R.rich (le_baseConstants_of_swaps R.swaps) x m

theorem excess_top_act (a : R.field A) (φ) : exc ⊤ (R.act φ A) = exc ⊤ A := by simpa using (R.act φ).exc_apply_apply R.field.top a

theorem conj_full (x : X ∈ fullSystems R.field) (φ) : R.conj φ X ∈ fullSystems R.field := by
  obtain ⟨A, a, p, rfl⟩ := x
  exact ⟨_, R.act.mem φ a, by rwa [excess_top_act R a], by simp [R.conj_sys φ R.const.top a]⟩

theorem hull_conj (x : X ∈ fullSystems R.field) (φ Λ) : (R.conj φ X).hull R.const Λ = X.hull R.const Λ :=
  Sys.hull_map (σ := R.act φ) R.le (fun _ => ⟨fun c => ⟨_, R.act_const φ⁻¹ c, R.act.apply_inv_apply φ (R.le c)⟩,
    fun ⟨_, c, e⟩ => e ▸ R.act_const φ c⟩) (over_of_full x _) Λ

theorem exists_ent_pow_le (x : X ∈ fullSystems R.field) (p : v.Polynomial X) : ∃ C > 0, ∀ (W : Weight R.const R.field) (φ) (m : ℕ),
    ∀ M ∈ fullSystems R.field, W.ent (R.conj φ X ^ m * M) ≤ W.ent M + C * √m := by
  obtain ⟨C, h⟩ := p 1
  obtain ⟨n, h⟩ := Filter.eventually_atTop.1 h
  have o := over_of_full x R.const
  have l := log_nonneg ((one_le_inv₀ o.pos).2 (X.rank_le_size.trans X.size_le_one))
  refine ⟨2 * (C + 1) + (1 + (n + 1) * log X.rank⁻¹), by positivity, fun W φ m M f => ?_⟩
  obtain rfl | m0 := m.eq_zero_or_pos
  · simp
  have m1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 m0
  have y := pow_mem x m
  have b : (R.conj φ X ^ m).hull R.const (m ^ (C + 1)) ≤ (n + 1) / m * m ^ (C + 1) := by
    rw [← R.conj_pow φ o, hull_conj R y]
    obtain c | c := le_total n m
    · rw [Sys.hull, ← R.rawHull_eq R.values (R.le (o.pow m).1) (o.pow m).2 (by positivity)]
      exact (h m c).trans (by rw [pow_succ]; field_simp; simp)
    · exact ((o.pow m).hull_le (by positivity)).trans (le_mul_of_one_le_left (by positivity) ((one_le_div (by positivity)).2 (by norm_cast; omega)))
  have s := log_le_self (sqrt_nonneg m)
  rw [log_sqrt m.cast_nonneg] at s
  grw [W.ent_mul_le_hull (pow_mem (conj_full R x φ) m) f (one_le_pow₀ m1) b]
  rw [Sys.rank_pow, show (R.conj φ X).rank = X.rank from Sys.rank_map (σ := R.act φ) R.le o, ← inv_pow, log_pow, log_pow, ← mul_assoc,
    div_mul_cancel₀ _ (by positivity)]
  push_cast
  linarith [mul_le_mul_of_nonneg_left s (by positivity : (0 : ℝ) ≤ C + 1),
    le_mul_of_one_le_right (by positivity : 0 ≤ 1 + (n + 1) * log X.rank⁻¹) (one_le_sqrt.2 m1)]

theorem exists_ent_mul_le (p : 0 < r) (e : 0 < ε) : ∃ δ > 0, ∀ (W : Weight R.const R.field) {A}, W.field A → r ≤ exc ⊤ A → W A A ≤ δ →
    ∀ M ∈ fullSystems R.field, W.ent (sys ⊤ A * M) ≤ W.ent M + ε := by
  obtain ⟨n, l⟩ := exists_nat_one_div_lt (half_pos (mul_pos e p))
  refine ⟨ε * r / 2 / (n + 1), by positivity, fun W A a b c M m => ?_⟩
  have q := p.trans_le b
  have n1 : (1 : ℝ) ≤ n + 1 := by simp
  have h := mul_le_mul c (log_le_self (zero_le_one.trans n1)) (log_nonneg n1) (by positivity)
  rw [div_mul_cancel₀ _ (by positivity)] at h
  grw [W.ent_mul_le (W.le a) a q m le_rfl n1, div_one, div_one, h, l, b, log_one]
  exact le_of_eq (by field_simp; ring)

variable {R} {s : Finset Φ} {ψ : Profile G} {C : Ω.Sub Unit} {T : Set Site}

noncomputable def localWeight (e : R.Cells s ψ) : Weight R.const R.field :=
  ⟨R.field, R.le, le_rfl, R.weight s ψ, fun y z a b => e.weight_le_add a b y z, fun y z a b => e.weight_sup_add_inf a b y z,
    fun y a => e.weight_const_left a y, fun g y a => e.weight_perm a y g, fun y a => e.weight_mul a y⟩

theorem exists_stacks (e : R.Cells s ψ) (c : R.field C) (o : On U C) (n : (U ∪ T).Countable) (d : Disjoint U T) :
    ∃ (V : Set Site) (f : Ω.Sub Unit → Ω.Sub Unit), V.Countable ∧ Disjoint V T ∧ On V C ∧ ∀ {A}, R.field A → On Vᶜ A → R.field (f A) ∧
      (∀ φ Y, On Vᶜ Y → exc Y (R.act φ (f A)) = ∫ τ in 0..1, exc Y (R.act φ (R.shade s ψ τ (C ⊔ A)))) ∧
        (∀ {T}, On T A → On (V ∪ T) (f A)) ∧ ∀ {B}, R.field B → On Vᶜ B → B ≤ A → f B ≤ f A := by
  obtain ⟨u, V, w, k, cV, dV, oV⟩ := R.rich.1.exists_isUniform n
  rw [Set.disjoint_union_left] at dV
  have k : u.In R.field.toClass := fun _ => R.le (k _)
  have m {B} (b : R.field B) : R.field (C ⊔ B) := Class.sup _ c b
  have i {B} (b : R.field B) (h : On (U ∪ V)ᶜ B) := u.hasIntegral_of_monotone (e.monotone_shade (m b)) fun τ =>
    oV.off_of_disjoint disjoint_compl_left (e.on_shade (m b) (Class.sup _ (On.mono o dV.1.subset_compl_right) (On.mono h (by simp))) τ)
  refine ⟨U ∪ V, fun B => u.integral (R.shade s ψ · (C ⊔ B)), (n.mono Set.subset_union_left).union cV, d.union_left dV.2.symm, On.inl o, fun a h =>
    ⟨(i a h).mem R.field.closed k (e.field_shade (m a)), fun φ Y y => ?_, fun t => ?_,
      fun b g l => w.le (i b g) (i a h) fun τ _ => e.shade_mono (m b) (m a) (sup_le_sup_left l C) le_rfl⟩⟩
  · have o : (u.value (.ofPEmb (R.act φ).toPartialRankEmbedding le_rfl (R.act φ).map_perm) k).In (On (U ∪ V)) := fun _ => On.inr ((R.act φ).on (k _) (oV _))
    exact (w.value _ k).exc_eq_intervalIntegral (Label.hasIntegral_const (o.off_of_disjoint disjoint_compl_left y))
      ((i a h).value _ R.field.closed k (e.field_shade (m a)))
  · exact (i a h).mem (On.closed _) (fun _ => On.inl (On.inr (oV _))) (e.on_shade (m a) (Class.sup _ (On.inl (On.inl o)) (On.inr t)))

variable (R)

theorem exists_local (e : 0 < ε) : ∃ δ > 0, ∀ {s ψ}, s.Nonempty → (∀ φ ∈ s, S.IsCell ((R.scaling φ).app ψ)) →
    ∃ W : Weight R.const R.field, W.field = R.field ∧ ⇑W = R.weight s ψ ∧
      ∀ {A C V U}, U.Countable → R.field A → R.field C → On Uᶜ A → On U C → 0 < exc ⊤ A → 0 < exc ⊤ C → V ∈ fullSystems R.field →
        ent R.const (V * sys ⊤ A) ≤ ent R.const V + δ → W.ent (V * sys ⊤ A * sys ⊤ C) ≤ W.ent (sys ⊤ C) + δ →
          ∀ φ ∈ s, v.KeepsShares ε U (R.act φ A) (R.act φ C) fun τ => R.act φ (R.shade s ψ τ (A ⊔ C)) := by
  obtain ⟨δ, d, shares⟩ := R.exists_shares e
  obtain ⟨η, p, l⟩ := exists_between (lt_min one_pos (div_pos d four_pos))
  rw [lt_min_iff] at l
  have small : η ^ 2 ≤ δ := by nlinarith
  refine ⟨η ^ 2, by positivity, fun {s ψ} n c => ?_⟩
  have e : R.Cells s ψ := ⟨n, c⟩
  refine ⟨localWeight e, rfl, rfl, fun {A C X U₀} c₁ a c oA oC pA pC x glob loc φ _ Y y oY => ?_⟩
  obtain ⟨T₀, c₀, d₀, oA, oY⟩ : ∃ T : Set Site, T.Countable ∧ Disjoint U₀ T ∧ On T A ∧ On T Y :=
    have ⟨T, l, c, h⟩ := oA
    have ⟨T', l', c', h'⟩ := oY
    ⟨_, c.union c', Set.subset_compl_iff_disjoint_left.1 (Set.union_subset l l'), ⟨T, by simp, c, h⟩, ⟨T', by simp, c', h'⟩⟩
  obtain ⟨U, f, cU, dU, oC, h⟩ := exists_stacks e c oC (c₁.union c₀) d₀
  obtain ⟨V, T, cT, dT, b, oV, pV, rfl⟩ := exists_off x (cU.union c₀)
  have ⟨d₁, d₂⟩ := Set.disjoint_union_left.1 dT
  have mim {B} (b : R.field B) (o : On Uᶜ B) (pB : 0 < exc ⊤ B)
      (g : (localWeight e).ent (sys ⊤ B * sys ⊤ C) ≤ (localWeight e).ent (sys ⊤ C) + η ^ 2) : Mimics R.const U δ (exc ⊤ C) (R.act φ B) (R.act φ (f B)) :=
    have ⟨m, i, _⟩ := h b o
    have ⟨g, t, h⟩ := (localWeight e).mimics_of_ent (B := f B) R.rich (le_baseConstants_of_swaps R.swaps) cU c b oC o p l.1 (fun Y y => by
      have := i 1 Y y
      simp only [R.act.one_apply m, R.act.one_apply (e.field_shade (Class.sup _ c b) _)] at this
      rwa [show R.shade s ψ = (localWeight e).flag by unfold Surface.Var.Symmetries.shade; rfl] at this) pB pC g
    Mimics.act ⟨g, t.trans (mul_le_mul_of_nonneg_right (by linarith only [l.2]) (mul_pos pB pC).le), h⟩ R.act R.le (R.act_const ·) b m φ
  have oA' := On.mono oA dU.subset_compl_left
  have oV' := On.mono oV d₁.subset_compl_left
  have ⟨mA, iA, sA, _⟩ := h a oA'
  have ⟨mV, _, sV, _⟩ := h b oV'
  have ⟨mM, _, _, le⟩ := h (Class.sup _ a b) (Class.sup _ oA' oV')
  have sub := (dU.union_left d₂.symm).subset_compl_left
  have xA : sys ⊤ A ∈ fullSystems R.field := ⟨A, a, pA, rfl⟩
  have t := sys_top_mul oV (On.mono oA d₂.subset_compl_right)
  rw [excess_top_act R c, sup_comm, ← iA φ Y (On.mono oY dU.subset_compl_left)]
  refine shares cU cT d₁ (R.act.mem φ a) (R.act.mem φ b) (R.act.mem φ mV) (R.act.mem φ mM) y ((R.act φ).on a (On.mono oA sub)) (On.mono oY sub)
    ((R.act φ).on b oV) ((R.act φ).on mA (On.mono (sA oA) dT.subset_compl_right)) ((R.act φ).on mV (sV oV)) pC
    (pA.trans_eq (excess_top_act R a φ).symm) (pV.trans_eq (excess_top_act R b φ).symm)
    (sup_le ((R.act φ).mono mA mM (le a oA' le_sup_left)) ((R.act φ).mono mV mM (le b oV' le_sup_right))) ?_ (mim b oV' pV ?_) ?_ ?_
  · rw [iA φ ⊤ (Class.top _)]
    simp only [excess_top_act R a, excess_top_act R (e.field_shade (Class.sup _ c a) _)]
    rw [e.integral_excess_top_shade₂ (Class.sup _ c a), excess_top_sup_mul_of_compl oC oA', mul_comm]
  · exact (ent_le_mul R _ xA (mul_mem x ⟨C, c, pC, rfl⟩)).trans (by rwa [mul_left_comm, ← mul_assoc])
  · rw [← (R.act φ).map_sup a b]
    exact mim (Class.sup _ a b) (Class.sup _ oA' oV') (by simpa [t, sup_comm] using (over_of_full (mul_mem x xA) ⊤).pos) (by rwa [sup_comm, ← t])
  · have t {B} (b : R.field B) : sys ⊤ (R.act φ B) = R.conj φ (sys ⊤ B) := by simp [R.conj_sys φ R.const.top b]
    grw [t a, t b, ← R.conj_mul φ (over_of_full x _) (over_of_full xA _), ← small]
    simpa only [ent, hull_conj R x, hull_conj R (mul_mem x xA)] using glob

end SteinbergRankThree.Pads
