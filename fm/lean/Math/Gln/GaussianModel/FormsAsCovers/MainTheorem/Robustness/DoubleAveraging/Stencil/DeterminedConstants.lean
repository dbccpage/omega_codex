import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.Stencil.LinearConditions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.ThickModules
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FixedSections.ApproximateCommutation

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Second.Stencils

open GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply unshared moveConsts)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od late norm_hom)
open scoped ENNReal NNReal

set_option maxHeartbeats 800000

variable {R Λ V ι κ : Type} [Sections R] [Ring Λ] [AddCommGroup V] [Module Λ V] {G : Gauge Λ} {ζ ζ' : Site ↪ Site} {δ ε : ℝ}

theorem move_move {R : Type} [OpField R] (J J' : Site ↪ Site) (s : R) : moveHom J' (moveHom J s) = moveHom (J.trans J') s := Grand.Variety.move_move' ..

theorem moveC_moveC (J J' : Site ↪ Site) (c : consts R) : moveConsts J' (moveConsts J c) = moveConsts (J.trans J') c := Subtype.ext (move_move ..)

theorem off_move {R : Type} [OpField R] {s : R} (l : Lies (range ζ)ᶜ s) (J : Site ↪ Site) : Lies (range (ζ.trans J))ᶜ (moveHom J s) :=
  (QuaternionForms.lies_move J l).mono (by rintro _ ⟨x, m, rfl⟩ ⟨y, e⟩; exact m ⟨y, J.injective e⟩)

structure IsRig (G : Gauge Λ) (ζ : Site ↪ Site) (ℒ : Finset (consts R)) (act : consts R →+* Module.End Λ V) (U L B Rel : Submodule Λ V) (δ : ℝ≥0∞) : Prop where
  top (c : consts R) : U ≤ U.comap (act c)
  axis (c : consts R) : L ≤ L.comap (act c)
  bot (c : consts R) : B ≤ B.comap (act c)
  rel (c : consts R) : Lies (range ζ)ᶜ c.1 → Rel ≤ Rel.comap (act c)
  le : Rel ≤ U ∧ B ≤ Rel ∧ B ≤ L
  finite : G U B ≠ ∞
  total : G U (Rel ⊔ L) ≤ δ
  single : G (Rel ⊓ L) B ≤ δ
  letters : ∀ l ∈ ℒ, G (Rel.map (act (moveConsts ζ l))) Rel ≤ δ

def Decided (ζ : Site ↪ Site) (z : consts R) (ε : ℝ) : Prop := 0 ≤ ε ∧ ∃ N : ℕ, ∀ᶠ ℒ in atTop, ∀ ⦃Λ V : Type⦄ [Ring Λ] [AddCommGroup V] [Module Λ V] ⦃G act δ⦄
  ⦃U L B Rel : Submodule Λ V⦄, IsRig G ζ ℒ act U L B Rel δ → G (Rel.map (act z)) Rel ≤ .ofReal ε * G U B + N * δ

namespace Decided

variable {z z' : consts R}

theorem mono (l : δ ≤ ε) : Decided ζ z δ → Decided ζ z ε
  | ⟨p, N, h⟩ => ⟨p.trans l, N, h.mono fun _ h _ _ _ _ _ _ _ _ _ _ _ _ r => (h r).trans (by gcongr)⟩

theorem off (l : Lies (range ζ)ᶜ z.1) : Decided ζ z 0 :=
  ⟨le_rfl, 0, .of_forall fun _ _ _ _ _ _ G _ _ _ _ _ _ r => (G.eq_zero (Submodule.map_le_iff_le_comap.2 (r.rel z l))).trans_le bot_le⟩

theorem zero (p : 0 ≤ ε) : Decided ζ (0 : consts R) ε := ⟨p, 0, .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by simp⟩

theorem letter (z : consts R) : Decided ζ (moveConsts ζ z) 0 :=
  ⟨le_rfl, 1, (eventually_ge_atTop {z}).mono fun _ l _ _ _ _ _ _ _ _ _ _ _ _ r => by simpa using r.letters z (l (by simp))⟩

theorem both (h : Decided ζ z δ) (k : Decided ζ z' ε) : Decided ζ (z + z') (δ + ε) ∧ Decided ζ (z * z') (δ + ε) := by
  obtain ⟨⟨p, N, h⟩, q, N', k⟩ := And.intro h k
  constructor <;> refine ⟨add_nonneg p q, N + N', (h.and k).mono fun _ h _ _ _ _ _ G act _ _ _ _ Rel r => le_trans ?_ ((add_le_add (h.1 r) (h.2 r)).trans_eq (by
    rw [ENNReal.ofReal_add p q, Nat.cast_add]; ring))⟩
  · rw [map_add]; exact (G.mono_left (Rel.map_add_le ..)).trans ((G.sup_left ..).trans_le (add_le_add le_rfl (G.anti_right le_sup_right)))
  rw [map_mul, Module.End.mul_eq_comp, Submodule.map_comp, add_comm]
  exact (G.triangle ..).trans (add_le_add (G.map_le ..) le_rfl)

theorem move (J : Site ↪ Site) (e : ζ.trans J = ζ') : Decided ζ z ε → Decided ζ' (moveConsts J z) ε
  | ⟨p, N, h⟩ => ⟨p, N, h.mono fun _ h _ _ _ _ _ _ act _ _ _ _ _ r => h (act := act.comp (moveConsts J)) ⟨fun _ => r.top _, fun _ => r.axis _, fun _ => r.bot _,
    fun _ l => r.rel _ (e ▸ off_move l J), r.le, r.finite, r.total, r.single, by simpa only [RingHom.comp_apply, moveC_moveC, e] using r.letters⟩⟩

end Decided

variable {K : Type} [OpField K] {d : ℕ} [NeZero d] {X : Polarised K Unit d} (μ : ScaledLengthModel X) {a b t : ℚ} {s : X.Lim}

def bulk (t : ℚ) : ℝ := μ.ν * max (t : ℝ) 0 ^ d

omit [NeZero d] in
theorem bulk_nonneg (t) : 0 ≤ bulk μ t := mul_nonneg μ.is.comes.pos.le (by positivity)

omit [NeZero d] in
theorem bulk_mono (l : a ≤ b) : bulk μ a ≤ bulk μ b := by have := μ.is.comes.pos; unfold bulk; gcongr

theorem bulk_le_one (l : t ≤ μ.τ) : bulk μ t ≤ 1 := (μ.is.rank l).ge.trans (rank_le_one _)

omit [NeZero d] in
theorem bulk_eq (t : ℚ) : bulk μ t = μ.ν / X.tower.v * X.tower.len fun _ => t := by
  have := X.tower.v_pos
  simp only [bulk, Tower.len, Finset.univ_unique, Finset.prod_singleton]; field_simp

theorem model_sum [Fintype ι] {f : ι → X.Lim} (m : ∀ i, f i ∈ μ.𝓡.sec (t - a)) (x : ι → consts X.Lim) :
    ∑ i, f i * x i ∈ μ.𝓡.sec (t - a) ∧ μ.π a t (∑ i, f i * x i) = ∑ i, μ.π a t (f i) * moveConsts even (x i) := by
  have k (i) : (x i).1 ∈ μ.𝓡.sec (a - a) := sub_self a ▸ μ.full _ (x i).2
  refine ⟨sum_mem fun i _ => Graded.mul_mem' (m i) (k i), (μ.is.isRep.map_sum .univ fun i => Graded.mul_mem' (m i) (k i)).trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  obtain ⟨e, -, one⟩ := μ.is.one_eq a
  rw [μ.is.isRep.mul (m i) (k i), show μ.π a a (x i) = μ.π a a 1 * moveConsts even (x i) from Subtype.ext ((μ.is.const (x i).2 (μ.full _ (x i).2) a).trans
    (by rw [Subring.coe_mul, one]; exact Grand.Variety.commute_evenEmbedding_oddEmbedding ..)), ← mul_assoc, μ.is.isRep.mul_one (m i)]

theorem model_off (m : s ∈ μ.𝓡.sec (b - a)) (l : Lies (range ζ)ᶜ s) : Lies (range (ζ.trans even))ᶜ (μ.π a b s).1 :=
  have ⟨_, _, h⟩ := μ.is.lies; (h m l).mono (by rintro _ (⟨x, m, rfl⟩ | ⟨x, -, rfl⟩) ⟨y, e⟩; exacts [m ⟨y, even.injective e⟩, by simp at e])

section
variable (act : consts X.Lim →+* Module.End Λ V) {U B : Submodule Λ V} (top : ∀ c, U ≤ U.comap (act c)) (bot : ∀ c, B ≤ B.comap (act c)) (fin : G U B ≠ ∞) (le : t ≤ μ.τ)
  {f : ι → X.Lim} (m : ∀ i, f i ∈ μ.𝓡.sec (t - a))
include top bot fin le

include m in
theorem model_below {g : κ → X.Lim} (k : ∀ i, g i ∈ μ.𝓡.sec (t - b))
    (h : ⨆ i, X.geometry.im (f i) a ≤ X.geometry.Γ t → μ.ν / X.tower.v * (X.geometry.G (⨆ i, X.geometry.im (f i) a) (⨆ i, X.geometry.im (g i) b)).toReal ≤ ε) :
    G (⨆ i, U.map (act (μ.π a t (f i)))) ((⨆ i, U.map (act (μ.π b t (g i)))) ⊔ B) ≤ .ofReal ε * G U B := by
  classical
  let 𝓡 : Graded ℚ X.Lim := ⟨fun _ => (consts _).toAddSubgroup, (consts _).one_mem, (consts _).mul_mem⟩
  obtain ⟨φ, e⟩ : ∃ φ : X.Lim → Module.End Λ V, ∀ c : consts X.Lim, φ c = act c := ⟨_, Subtype.val_injective.extend_apply act 0⟩
  let N : SubquotientModule₂ ℚ X.Lim Λ := ⟨V, fun _ _ => φ, fun _ => U, fun _ => B⟩
  have o : N.Over 𝓡 := ⟨⟨fun x y => (e (⟨_, x⟩ + ⟨_, y⟩)).trans (by rw [map_add, ← e, ← e]), fun x y => (e (⟨_, x⟩ * ⟨_, y⟩)).trans (by rw [map_mul, ← e, ← e])⟩,
    fun _ _ s m => by have := top ⟨s, m⟩; rwa [← e] at this, fun _ _ s m => by have := bot ⟨s, m⟩; rwa [← e] at this⟩
  have len : N.len G 0 = G U B := congrArg (G · B) ((congrArg (U.map ·) ((e 1).trans (map_one act))).trans U.map_id)
  have key := μ.is.below o (fun _ => id) (len ▸ fin) le m k
  have sub : ⨆ i, X.geometry.im (f i) a ≤ X.geometry.Γ t := iSup_le fun i => (X.geometry.im_le (Graded.mem_of_le μ.is.le (m i)) _).trans_eq (congrArg _ (by simp))
  rw [len, mul_right_comm, ← ENNReal.ofReal_toReal (X.geometry.ne_top sub), ← ENNReal.ofReal_mul' ENNReal.toReal_nonneg] at key
  simp only [← e]
  exact key.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (h sub)) _)

include m in
theorem model_faint (h : Faint δ f) : G (⨆ i, U.map (act (μ.π a t (f i)))) B ≤ .ofReal (δ * bulk μ t) * G U B := by
  obtain ⟨y, l, dvd⟩ := h
  refine le_trans (by simp) (model_below μ act top bot fin le m (g := Empty.elim) (b := a) nofun fun sub => ?_)
  have := (X.geometry.len_le_rank sub (iSup_le fun i => X.geometry.im_le_of_dvd (dvd i))).trans (mul_le_mul_of_nonneg_right l ENNReal.toReal_nonneg)
  rw [X.len_eq] at this
  rw [bulk_eq, mul_left_comm, iSup_of_empty (ι := Empty)]
  exact mul_le_mul_of_nonneg_left this (div_pos μ.pos X.tower.v_pos).le

theorem model_onto (m : s ∈ μ.𝓡.sec (t - a)) : G (U.map (act (μ.π t t 1))) (U.map (act (μ.π a t s)) ⊔ B) ≤ .ofReal (bulk μ t - ‖s‖ * bulk μ a) * G U B := by
  have k := Graded.mem_of_le μ.is.le m
  refine le_trans (by simp) (model_below μ act top bot fin le (fun _ : Unit => μ.𝓡.one_mem' t) (fun _ : Unit => m) fun _ => ?_)
  have := X.geometry.le_len_im k a
  rw [iSup_const, iSup_const, Space.im, Space.times_one, X.geometry.len_quot ((X.geometry.im_le k a).trans_eq (congrArg _ (show _ = (t : ℝ) by simp))), bulk_eq, bulk_eq]
  simp only [X.len_eq, ← Function.const_def] at this ⊢
  linarith [mul_le_mul_of_nonneg_left this (div_pos μ.pos X.tower.v_pos).le]

end

variable [Fintype ι] [Fintype κ]

variable (ι κ) in
def cost : ℕ := (Fintype.card ι + 1) * (Fintype.card κ + 1)

theorem IsKnot.decided {α β : ι → X.Lim} {E : κ → ι → consts X.Lim} (h : IsKnot (consts X.Lim).subtype δ s α β E) (pε : 0 ≤ ε) (letters : ∀ k i, Decided ζ (E k i) ε)
    (ms : s ∈ μ.𝓡.sec (t - b)) (mα : ∀ i, α i ∈ μ.𝓡.sec (b - a)) (mβ : ∀ i, β i ∈ μ.𝓡.sec (t - a)) (off : ∀ i, Lies (range ζ)ᶜ (α i) ∧ Lies (range ζ)ᶜ (β i))
    (la : a ≤ b) (lb : b ≤ μ.τ) (lt : t ≤ μ.τ) : Decided (ζ.trans even) (μ.π b t s) (bulk μ b - (1 - δ) * bulk μ a + δ * bulk μ t + cost ι κ * ε) := by
  classical
  have pδ := h.nonneg
  have p : 0 ≤ bulk μ b - (1 - δ) * bulk μ a := by nlinarith [bulk_mono μ la, bulk_nonneg μ a]
  have q := mul_nonneg pδ (bulk_nonneg μ t)
  obtain ⟨⟨H, small⟩, x, zero, large⟩ := h
  choose N all using fun p : κ × ι => ((letters p.1 p.2).move even rfl).2
  refine ⟨by positivity, cost ι κ * (Finset.univ.sup N + 1), (eventually_all.2 all).mono fun ℒ all Λ V _ _ _ G act η U L B Rel r => ?_⟩
  have same := inf_eq_left.2 r.le.1
  have one := r.rel _ (model_off μ (μ.𝓡.one_mem' b) (.of_fixed smul_one))
  have weak : η ≤ .ofReal ε * G U B + (Finset.univ.sup N + 1 : ℕ) * η := le_add_left (le_mul_of_one_le_left' (by simp))
  have key := Fixed.knot_le (G := G) (X := U) (A := Rel.map (act (μ.π b b 1))) (z := act (μ.π b t s)) (α := fun i => act (μ.π a b (α i))) (β := fun i => act (μ.π a t (β i)))
    (E := fun k i => act (moveConsts even (E k i))) ((Submodule.map_le_iff_le_comap.2 one).trans same.ge) r.le.2.1 r.le.2.2 (r.bot _)
    (fun i => ⟨same.symm ▸ r.rel _ (model_off μ (mα i) (off i).1), r.axis _⟩) (fun i => same.le.trans (r.rel _ (model_off μ (mβ i) (off i).2)))
    (fun k i => ⟨r.top _, r.axis _, by rw [same]; refine (all (k, i) r).trans ?_; gcongr; exact (Finset.le_sup (by simp)).trans (Nat.le_succ _)⟩)
    (le_trans (same.symm ▸ r.total) weak) (le_trans (same.symm ▸ r.single) weak)
  rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← map_mul, μ.is.isRep.mul_one ms] at key
  rw [ENNReal.ofReal_add (add_nonneg p q) (by positivity), ENNReal.ofReal_add p q, ENNReal.ofReal_mul' pε, ENNReal.ofReal_natCast]
  have mV (i) := sub_mem (Graded.mul_mem' ms (mα i)) (mβ i)
  refine key.trans ((add_le_add_left (add_le_add (le_trans (G.mono (Submodule.map_mono r.le.1) (sup_le_sup_right ?_ _))
    ((model_onto μ act r.top r.bot r.finite lb (model_sum μ mα x).1).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (sub_le_sub_left (mul_le_mul_of_nonneg_right large (bulk_nonneg μ a)) _)) _)))
    ((Fixed.le_of_sup G ?_).trans (model_faint μ act r.top r.bot r.finite lt (fun l => sub_mem (mV l) (model_sum μ mV fun i => ∑ k, H i k * E k l).1) small))) _).trans_eq
      (by rw [cost]; push_cast; ring))
  · rintro _ ⟨ξ, m, rfl⟩
    refine ⟨fun i => act (moveConsts even (x i)) ξ, ⟨fun _ _ => r.top _ m, fun k _ => mem_of_eq_of_mem ?_ B.zero_mem⟩, by simp [(model_sum μ mα x).2]⟩
    simpa using congrArg (fun z => act (moveConsts even z) ξ) (zero k)
  rintro _ ⟨ξ, ⟨m, ker⟩, rfl⟩
  refine mem_of_eq_of_mem ?_ (Submodule.add_mem_sup (Submodule.sum_mem_iSup fun l => Submodule.mem_map_of_mem (m l trivial))
    (B.sum_mem (t := .univ) fun i _ => B.sum_mem (t := .univ) fun k _ => r.bot (μ.π a t (s * α i - β i) * moveConsts even (H i k)) (ker k trivial)))
  have e (i) : act (μ.π b t s) (act (μ.π a b (α i)) (ξ i)) - act (μ.π a t (β i)) (ξ i) = act (μ.π a t (s * α i - β i)) (ξ i) := by
    simp [μ.is.isRep.map_sub (Graded.mul_mem' ms (mα i)) (mβ i), μ.is.isRep.mul ms (mα i)]
  simp only [fun l => μ.is.isRep.map_sub (mV l) (model_sum μ mV fun i => ∑ k, H i k * E k l).1, fun x => (model_sum μ mV x).2]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, Fixed.rowOf_apply, LinearMap.pi_apply, map_sum, map_sub act, map_mul act, map_mul (moveConsts even), LinearMap.sum_apply, Module.End.mul_apply]
  rw [← Finset.sum_sub_distrib]; simp only [e]
  rw [Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_congr rfl fun _ _ => Finset.sum_comm (α := κ), sub_add_cancel]

end FormsAsCovers.Summit.Robustness.Second.Stencils
