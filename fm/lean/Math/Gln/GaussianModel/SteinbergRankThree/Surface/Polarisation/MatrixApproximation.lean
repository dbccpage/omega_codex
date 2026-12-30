import Gln.GaussianModel.SteinbergRankThree.Surface.Polarisation.LayerGrowth
import Gln.GaussianModel.MaassForms.RichFields.LimitsOfTypes
import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Main
noncomputable section
namespace SteinbergRankThree.Stars
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Lin.Sub Maass Hulls Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {κ α V : Type} [Finite κ] {θ : ℝ} {S Z : Set Site}

namespace Layer
variable (l : Layer k θ) (c : Cancel l.sites l.bot l.top) (r : k.Rich)

structure Mimics (Y A : Ω.Sub Unit) : Prop where
  mem : k Y
  off : On c.newᶜ Y
  apart : On (l.sites ∪ c.new)ᶜ A
  le : l.bot ≤ Y
  cost : exc l.top Y + l.price / θ * exc Y (l.ker ⊔ A) ≤ (1 + 2 * θ) * l.price * exc l.top l.ker * (1 - rk A)

variable {l c} in
theorem Mimics.perm {Y A} (m : l.Mimics c Y A) {g : Equiv.Perm Site} (f : ∀ s ∈ l.sites ∪ c.new, g s = s) : l.Mimics c (perm g Y) (perm g A) := by
  have o {R} {X : Ω.Sub Unit} (s : R ⊆ l.sites ∪ c.new) (x : On Rᶜ X) : On Rᶜ (GaussianFoundations.perm g X) := by
    simpa only [Set.image_compl_eq g.bijective, Site.image_of_fix fun a m => f a (s m)] using On.image x g
  have e {X : Ω.Sub Unit} (x : On l.sites X) := On.fixed (On.inl x) f
  refine ⟨k.perm_mem g m.mem, o Set.subset_union_right m.off, o le_rfl m.apart, ?_, ?_⟩
  · rw [← e l.on_bot]; simpa using m.le
  · conv_lhs => rw [← e l.on_top, ← e l.on_ker, ← Hom.map_sup]
    simpa only [Emb.excess_hom_eq, Emb.rk_eq] using m.cost

theorem loose : l.price * exc l.top l.ker ≤ exc l.top l.bot := by
  simpa [l.full, excess_eq_zero₂.2 l.le_ker] using rawHull_le (N := l.top) (A := l.ker) l.layerConstantPricePos.le l.bot_mem

theorem corank_down {Y : Ω.Sub κ} (o : On c.newᶜ Y) :
    (Nat.card κ - rk (c.down Y)) * exc l.top l.bot = exc (l.top.pow κ) (Y ⊔ l.bot.pow κ) := by
  have := c.excess_down_right_eq_div (Class.top _) o
  rwa [eq_div_iff c.pos.ne', ← excess_of_ge₂ l.le_top, excess_of_ge₂ _root_.le_top, rk_top, top_inf_eq] at this

include r

theorem mul_excess_ker_sup_le {Y : Ω.Sub κ} (y : k Y) : l.price * exc (l.top.pow κ) (l.ker.pow κ ⊔ Y) ≤ exc (l.top.pow κ) Y := by
  cases isEmpty_or_nonempty κ
  · rw [excess_eq_zero₂.2 (le_sup_of_le_left (by intro x; simp)), mul_zero]; exact exc_nonneg ..
  obtain ⟨Φ, h, m⟩ := r.packings κ
  obtain ⟨S, s, o⟩ := exists_on Y
  obtain ⟨g, f⟩ := exists_on_compl (s.union l.countable) Φ
  have a := On.indep_compl (On.inr l.on_top) f
  have b := On.indep_compl (On.inr l.on_ker) f
  have i := On.indep_compl (On.inl o) f
  replace h := h.perm g
  have e := (isMinimiser_self l.top_mem l.layerConstantPricePos.le l.full.ge).mul_exc_sup_le_exc (k.pack (k.perm_mem g m) y)
  generalize GaussianFoundations.perm g Φ = Ψ at a b i h e
  have u := h.excess_pack_eq_div_card (X := l.top.pow κ) (X' := Y) (by indep) i
  have w := h.excess_pack_eq_div_card (X := l.top.pow κ) (X' := l.ker.pow κ ⊔ Y) (by indep) (by indep)
  have le : l.ker ⊔ pack Ψ Y ≤ pack Ψ (l.ker.pow κ ⊔ Y) :=
    sup_le (le_of_eq_of_le (by rw [h.packs.pack_pow b.symm, pow_unit]) (pack_mono le_sup_left)) (pack_mono le_sup_right)
  rw [h.packs.pack_pow a.symm, pow_unit] at u w
  rw [← div_le_div_iff_of_pos_right (Nat.cast_pos.2 (Nat.card_pos (α := κ))), mul_div_assoc, ← u, ← w]
  exact (mul_le_mul_of_nonneg_left (excess_mono₃ le_rfl le) l.layerConstantPricePos.le).trans e

theorem rk_down_le (p : 0 < θ) {Y X : Ω.Sub κ} {δ : ℝ} (y : k Y) (o : On c.newᶜ Y) (x : On l.sitesᶜ X)
    (h : exc Y (X ⊔ l.ker.pow κ) ≤ δ * exc l.top l.ker) : rk (c.down Y) ≤ rk X + θ * Nat.card κ + δ := by
  have t := l.layerConstantPricePos
  have a := l.mul_excess_ker_sup_le r (Class.sup _ y (k.pow l.bot_mem))
  have n : rk (c.down Y) ≤ Nat.card κ := (rk_mono _root_.le_top).trans_eq rk_top
  have b : exc (l.top.pow κ) (X ⊔ l.ker.pow κ) = (Nat.card κ - rk X) * exc l.top l.ker := by
    have i := (On.indep_compl l.on_top x).symm
    have j := (On.indep_compl l.on_ker x).symm
    rw [exc, exc, sup_left_comm, ← pow_sup, rk_sup_pow j, rk_sup_pow (i.sup_right j)]; ring
  have e := excess_triangle₄ (l.top.pow κ) (l.ker.pow κ ⊔ Y) (X ⊔ l.ker.pow κ)
  grw [excess_sup_le₂, excess_eq_zero₂.2 (le_sup_right (a := X)), h, b] at e
  rw [← l.corank_down c o, sup_comm Y, ← sup_assoc, sup_eq_left.2 (show l.bot.pow κ ≤ l.ker.pow κ from Lin.Sub.pow_mono l.le_ker)] at a
  replace a := a.trans (mul_le_mul_of_nonneg_left l.tight (sub_nonneg.2 n))
  have : Nat.card κ - rk X - δ ≤ (Nat.card κ - rk (c.down Y)) * (1 + θ) :=
    le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left e t.le]) (mul_pos t l.pos)
  nlinarith [rk_nonneg (c.down Y)]

theorem abs_le [Fintype α] (p : 0 < θ) (p1 : θ ≤ 1) {Y A : α → Ω.Sub Unit} (m : ∀ a, l.Mimics c (Y a) (A a)) {K} (h : k K)
    (o : On (l.sites ∪ c.new)ᶜ K) : |rk (Lin.Sub.sigma (fun a => c.down (Y a)) ⊓ K) - rk (Lin.Sub.sigma A ⊓ K)| ≤ 6 * θ * Nat.card α := by
  have t := l.layerConstantPricePos; have z := l.pos
  have pw (Q : Ω.Sub Unit) : Q.pow (Σ _ : α, Unit) = .sigma fun _ => Q := by ext; simp [Sigma.forall, Unique.forall_iff]
  have le : l.bot.pow _ ≤ .sigma Y := pw _ ▸ Lin.Sub.sigma_mono fun a => (m a).le
  have dn : Lin.Sub.sigma (fun a => c.down (Y a)) = c.down (.sigma Y) := by
    ext; simp only [Lin.Sub.mem_sigma, c.mem_down, sup_eq_left.2 le, pow_unit, fun a => sup_eq_left.2 (m a).le]; exact forall_comm
  have near : exc (.sigma Y) (.sigma A ⊔ l.ker.pow _) ≤ Nat.card α * (3 * θ) * exc l.top l.ker := by
    simp only [pw, exc, ← sigma_sup, rk_sigma, ← sum_sub_distrib]
    refine (sum_le_card_nsmul _ _ (3 * θ * exc l.top l.ker) fun a _ => ?_).trans_eq (by simp [exc, mul_assoc])
    rw [← exc, sup_comm]
    refine le_of_mul_le_mul_left ((le_add_of_nonneg_left (exc_nonneg ..)).trans ((m a).cost.trans ?_)) (div_pos t p)
    calc _ ≤ (1 + 2 * 1) * l.price * exc l.top l.ker * (1 - 0) := by have := sub_nonneg.2 (rk_le_one (A a)); gcongr; exact rk_nonneg _
      _ = _ := by field_simp; ring
  have big : rk (Lin.Sub.sigma A) - rk (c.down (.sigma Y)) ≤ Nat.card α * (2 * θ) := by
    simp only [← dn, rk_sigma, ← sum_sub_distrib]
    refine (sum_le_card_nsmul _ _ (2 * θ) fun a _ => ?_).trans_eq (by simp)
    have e := l.corank_down c (m a).off
    simp only [pow_unit, sup_eq_left.2 (m a).le, Nat.card_unique, Nat.cast_one] at e
    have n := sub_nonneg.2 (rk_le_one (A a))
    have : 1 - rk (c.down (Y a)) ≤ (1 + 2 * θ) * (1 - rk (A a)) := le_of_mul_le_mul_right (by
      linarith [(m a).cost, mul_nonneg (div_pos t p).le (exc_nonneg (Y a) (l.ker ⊔ A a)),
        mul_le_mul_of_nonneg_left l.loose (show 0 ≤ (1 + 2 * θ) * (1 - rk (A a)) by positivity)]) ((mul_pos t z).trans_le l.loose)
    nlinarith [rk_nonneg (A a)]
  have y : k (.sigma Y) := Class.sigma _ fun a => (m a).mem
  have oy : On c.newᶜ (.sigma Y) := Class.sigma _ fun a => (m a).off
  have oa : On l.sitesᶜ (.sigma A) := Class.sigma _ fun a => On.mono (m a).apart (by simp)
  have ok : On l.sitesᶜ K := On.mono o (by simp)
  have on : On c.newᶜ K := On.mono o (by simp)
  have h₁ := l.rk_down_le c r p (k.inf y h) (Class.inf _ oy on) (Class.inf _ oa ok) (le_trans (by
    rw [inf_sup_pow (On.indep_compl l.on_ker oa).symm (On.indep_compl l.on_ker ok).symm]
    exact (excess_mono₃ (inf_le_inf_left _ le_sup_left) le_rfl).trans (excess_inf_right_le ..)) near)
  have h₂ := l.rk_down_le c r p (Class.sup _ y h) (Class.sup _ oy on) (Class.sup _ oa ok)
    (le_trans (by rw [sup_right_comm]; exact excess_sup_right_le ..) near)
  have h₃ := rk_mono (sup_le (c.down_mono le_sup_left) (c.down_mono le_sup_right) : c.down (.sigma Y) ⊔ c.down K ≤ _)
  rw [c.down_inf_off o le] at h₁
  rw [c.down_off o] at h₃
  rw [show Nat.card (Σ _ : α, Unit) = Nat.card α by simp] at h₁ h₂
  have : 0 ≤ θ * Nat.card α := by positivity
  rw [dn, _root_.abs_le]
  constructor <;> linarith [rk_sup_add_inf (c.down (.sigma Y)) K, rk_sup_add_inf (Lin.Sub.sigma A) K]

end Layer

theorem tendsto_typeOver {I : Type} {l : Filter I} {E : Lin} [Sited E] {E' : Lin} [Sited E'] {j : SitedFieldEmbedding Ω E'} {i : SitedFieldEmbedding k.lin E} {σ : SitedFieldEmbedding E E'}
    {A : V → Ω.Sub Unit} {B : I → V → E.Sub Unit} (t : TendsToType l (fun _ => j.toPartialFieldEmb k) (fun t a => σ (B t a)) A)
    {W : ℕ → Type} (g : ∀ n, W n → V) (e : ∀ n, W n → Unit ≃ Fin n) {n} (w : Term _ n)
    (c : ∀ n (X : k.lin.Sub (Fin n)), σ (i X) = j (k.incl X) := by simp) :
    Tendsto (fun t => typeOver i (fun n a => (B t (g n a)).reindex (e n a)) ⟨n, w⟩) l
      (𝓝 (typeOver k.incl (fun n a => (A (g n a)).reindex (e n a)) ⟨n, w⟩)) := by
  have const {n} {X : Ω.Sub (Fin n)} (m : k X) : Tracks l (fun _ => j.toPartialFieldEmb k) (fun t a => σ (B t a)) A (fun _ => j X) X := .const m
  have gen a : Tracks l (fun _ => j.toPartialFieldEmb k) (fun t a => σ (B t a)) A (fun t => σ (B t a)) (A a) := .gen a
  simp only [← typeOver_image σ i]
  refine t.tendsto_rk ?_
  induction w with
  | var a =>
    cases a with
    | inl X => simpa [c] using const (k.incl_mem X)
    | inr a => simpa [Lin.Sub.reindex] using (gen (g _ a)).comap (.pull (e _ a))
  | top => simpa using const (Class.top _)
  | inf _ _ a b => exact a.inf b
  | map f _ a => exact a.map f
  | comap f _ a => exact a.comap f
  | copy g _ a => exact a.copy g

variable [Complete Ω] (r : k.Rich) {N A : V → Ω.Sub Unit} (x : ∀ a, (sys (N a) (A a)).Over k ⊤) (le : ∀ a, A a ≤ N a)
  (few : ∀ s : Finset V, ∀ q > (1 : ℝ), ∃ C, ∀ (m : ℕ), ∀ Λ ≥ 0, ((∏ a ∈ s, sys (N a) (A a)) ^ m).hull k Λ ≤ C * q ^ m)
include r x le few

theorem exists_mimics (s : Finset V) (p : 0 < θ) (z : Z.Countable) : ∃ (l : Layer k θ) (c : _) (Y : V → Ω.Sub Unit), Cancel.In c k.toClass ∧
    Disjoint Z (l.sites ∪ c.new) ∧ (∀ a, k (Y a)) ∧ (∀ a S, On S (A a) → On (S ∪ l.sites) (Y a)) ∧ ∀ a ∈ s, l.Mimics c (Y a) (A a) := by
  classical
  obtain ⟨S, cs, sub, o⟩ := Site.exists_large ((Site.eventually_subset z).and
    (s.eventually_all.2 fun a _ => (eventually_on (N a)).and (eventually_on (A a))))
  obtain ⟨l, d, h⟩ := exists_layer r (.prod fun a _ => x a) p cs (few s)
  have t := l.layerConstantPricePos
  have n := (div_pos t p).le
  obtain ⟨c, i, e⟩ := r.exists_cancel (r.swaps_iff_le_exchangeable.1 r.swaps l.bot_mem) l.top_mem (lt_of_le_not_ge l.le_top fun h => l.pos.ne' (excess_eq_zero₂.2 (h.trans l.le_ker)))
    l.countable l.on_bot l.on_top cs
  have m a := isMinimiser l.top_mem n (l.ker ⊔ A a)
  refine ⟨l, c, _, i, (d.union_right e.symm).mono_left sub, fun a => (m a).mem, ?on, fun a u => ⟨(m a).mem,
    On.compl (?on a S (o a u).2) (e.union_right c.disjoint.symm), On.compl (o a u).2 (d.symm.union_left e),
    le_minimiser_of_le l.bot_mem l.top_mem n l.le_top (le_sup_of_le_left l.le_ker), ?_⟩⟩
  · exact fun a S o => on_minimiser n (On.inr l.on_top) (Class.sup _ (On.inr l.on_ker) (On.inl o))
  have y : (sys l.top l.ker).Over k ⊤ := Sys.over_sys.2 ⟨l.top_mem, trivial, l.pos⟩
  have on := On.compl (o a u).1 d.symm
  rw [← mul_prod_erase s _ u, ← mul_assoc] at h
  replace h := (Sys.hull_le_mul r (y.mul (x a)).1 (.prod fun a _ => x a) n).trans h
  rw [Sys.hull_eq_div, div_le_iff₀ (y.mul (x a)).pos, Sys.rank_mul, sys_mul l.on_top l.on_ker on (On.compl (o a u).2 d.symm), Sys.raw_sys_eq_unnormalisedHull,
    Sys.rank_sys, Sys.rank_sys, excess_of_ge₂ (le a)] at h
  have a₁ := rawHull_le_add_excess (k := k) n l.top (l.top ⊓ N a ⊔ l.bot) (l.ker ⊔ A a)
  have a₂ := rk_sup_inf_pow (On.indep_compl l.on_top on) (On.indep_compl l.on_bot on) l.le_top
  rw [pow_unit, sup_comm] at a₂
  rw [unnormalisedHull_sup_of_le l.bot_mem n (le_sup_of_le_left l.le_ker), excess_of_ge₂ (sup_le inf_le_left l.le_top), a₂, (m a).eq] at a₁
  have a₃ : rk l.top - rk l.bot ≤ (1 + 2 * θ) * l.price * exc l.top l.ker := by
    linarith [excess_of_ge₂ l.le_top, l.tight, mul_pos p (mul_pos t l.pos)]
  linarith [mul_le_mul_of_nonneg_left a₃ (sub_nonneg.2 (rk_le_one (N a)))]

theorem exists_matrices (s : Finset V) (p : θ ∈ Set.Ioc 0 1) (z : Z.Countable) : ∃ B : V → (MatrixExtension k.lin).Sub Unit,
    (∀ a S, On S (A a) → On S (B a)) ∧ ∀ (α : Type) [Finite α] (p : α → Equiv.Perm Site) (g : α → V) (K), k K → On Z K →
      (∀ a, g a ∈ s ∧ On Z (perm (p a) (A (g a)))) →
        |rk (blockOf (fun a => MatrixExtension.map k.incl (B a)) p g ⊓ MatrixExtension.scalar Ω K) - rk (blockOf A p g ⊓ K)| ≤ 6 * θ * Nat.card α := by
  obtain ⟨l, c, Y, i, d, y, o, m⟩ := exists_mimics r x le few s p.1 z
  choose B e using fun a => k.exists_incl (i.down l.bot_mem (y a))
  have on a S (h : On S (A a)) : On S (MatrixExtension.toMatrixOnSites (l.sites ∪ c.new) (c.down (Y a))) :=
    On.mono (MatrixExtension.on_diff_bury (c.on_down (o a S h))) (by intro; simp; tauto)
  have eq a : MatrixExtension.map k.incl (MatrixExtension.toMatrixOnSites (l.sites ∪ c.new) (B a)) = MatrixExtension.toMatrixOnSites (l.sites ∪ c.new) (c.down (Y a)) := by
    simp [MatrixExtension.map_apply, MatrixExtension.toMatrixOnSites, e]
  refine ⟨fun a => MatrixExtension.toMatrixOnSites (l.sites ∪ c.new) (B a), fun a S h => (MatrixExtension.map k.incl).on_iff.1 (eq a ▸ on a S h), fun α _ q g K h ok u => ?_⟩
  have := Fintype.ofFinite α
  have copy a : ∃ X, l.Mimics c X (perm (q a) (A (g a))) ∧
      perm (q a) (MatrixExtension.toMatrixOnSites (l.sites ∪ c.new) (c.down (Y (g a)))) = MatrixExtension.toMatrixOnSites (l.sites ∪ c.new) (c.down X) := by
    obtain ⟨S, sub, cs, oa⟩ := On.exists_countable (GaussianFoundations.On.inter (on_perm.1 (u a).2) (m _ (u a).1).apart)
    obtain ⟨f, same, fix⟩ := Site.exists_glue₂ cs (l.countable.union c.countable) (q a) 1 (Set.disjoint_left.2 fun _ h => (sub h).2)
      (by simpa only [Equiv.Perm.coe_one, Set.image_id] using d.mono_left (Set.image_subset_iff.2 fun _ h => (sub h).1))
    exact ⟨_, On.congr oa same ▸ (m _ (u a).1).perm fix, by rw [← On.congr (on _ S oa) same, ← MatrixExtension.bury_perm_comm fix, c.perm_down fix]⟩
  choose X mx ex using copy
  convert l.abs_le c r p.1 p.2 mx h (On.compl ok d.symm) using 3
  rw [← (MatrixExtension.toMatrixOnSites (l.sites ∪ c.new)).rk_eq (_ ⊓ K)]
  simp [blockOf, eq, ex, MatrixExtension.bury_eq_scalar_of_on_compl (On.compl ok d.symm)]

theorem flatExt_of_le_adjoin {F : SubField Ω} (h : k ≤ F) (gen : F ≤ k.adjoin A) : FlatExt (SubField.inclusion h) := by
  choose! B o near using fun s θ Z => exists_matrices (θ := θ) (Z := Z) r x le few s
  let l : Filter (Finset V × ℝ × Set Site) := atTop ×ˢ 𝓝[>] 0 ×ˢ Site.large
  have : Site.large.NeBot := ⟨fun h => (Site.exists_large (eventually_false_iff_eq_bot.2 h)).choose_spec.2⟩
  have good : ∀ᶠ t in l, t.2.1 ∈ Set.Ioc 0 1 ∧ t.2.2.Countable :=
    (Eventually.prod_mk (lb := Site.large) (pb := Set.Countable) (Ioc_mem_nhdsGT one_pos) ⟨∅, by simp, fun _ _ h => h⟩).prod_inr _
  have t : TendsToType l (fun _ => (MatrixExtension.scalar Ω).toPartialFieldEmb k) (fun t a => MatrixExtension.map k.incl (B t.1 t.2.1 t.2.2 a)) A := fun α _ p g K c => by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
      (((Continuous.tendsto' (f := fun θ : ℝ => 6 * θ * Nat.card α) (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds).comp
        (tendsto_fst.comp tendsto_snd)))
    filter_upwards [good, (eventually_all.2 fun a => eventually_ge_atTop {g a}).prod_mk
      (((eventually_on K).and (eventually_all.2 fun a => eventually_on (perm (p a) (A (g a))))).prod_inr _)] with t ⟨θ, z⟩ ⟨s, ok, oa⟩
    exact near _ _ _ θ z α p g K c ok fun a => ⟨singleton_subset_iff.1 (s a), oa a⟩
  have e : F.incl.comp (SubField.inclusion h) = k.incl := by ext : 1; simp
  refine Flat.generated (σ := F.incl) (V := fun n => V × (Unit ≃ Fin n)) (B := fun _ a => (A a.1).reindex a.2) (fun S _ => ?_) fun n X => ?_
  · rw [e, MatrixExtension.matrixTypes_eq]
    refine mem_closure_of_tendsto (b := l) (f := fun t => typeOver (MatrixExtension.scalar k.lin) fun _ a => (B t.1 t.2.1 t.2.2 a.1.1).reindex a.1.2)
      (tendsto_pi_nhds.2 fun ⟨n, w⟩ => ?_) (good.mono fun t g => ⟨_, fun _ a => Class.comap _ (o _ _ _ g.1 g.2 _ S (by simpa using a.2)), rfl⟩)
    exact tendsto_typeOver t _ _ w
  · rw [e, k.range_incl]
    refine gen.trans (SubField.adjoin_le.2 ⟨le_sup_left, fun a => SubField.sup_right ?_⟩) (F.incl_mem X)
    simpa using Family.mem_field (V := fun n => V × (Unit ≃ Fin n)) (B := fun _ a => (A a.1).reindex a.2) 1 (a, .ofUnique ..)

end SteinbergRankThree.Stars
