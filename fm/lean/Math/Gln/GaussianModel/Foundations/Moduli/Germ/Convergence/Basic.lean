import Gln.GaussianModel.Foundations.Moduli.Regular.Tame
import Gln.GaussianModel.Foundations.Moduli.Tripod.Basic

noncomputable section
namespace GaussianFoundations.Moduli.SmoothCurve
open Lin.Sub Filter Topology Galois Set GaussianFoundations.Flow Sheaf MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] (c : SmoothCurve L) (s : Stage) (x : c.Valued Ω)

structure ValidStage : Prop where
  tame : c.Tame s.χ
  one : s.χ 0 = 1
  w : 0 ≤ s.w
  δ : 0 < s.δ
  n : 0 < s.n
  h : 0 < s.h
  k : 0 < s.k

theorem eventually_stages {P : Stage → Prop} {r : ℝ} (p : 0 < r) (j : ℕ) (h : ∀ χ, c.Tame χ → χ 0 = 1 → Function.support χ ⊆ Icc (-r) r →
    ∀ (w δ : ℝ) (n : ℕ), j ≤ w → 0 < δ → j * δ ≤ 1 → 1 ≤ n * δ → ∀ᶠ h in 𝓝[>] 0, ∀ᶠ k in atTop, P ⟨χ, w, δ, n, h, k⟩) : ∀ᶠ s in c.stages, P s :=
  eventually_bind.2 <| mem_iInf_of_mem r <| mem_iInf_of_mem p fun χ m => eventually_bind.2 <| mem_iInf_of_mem j fun ⟨w, δ, n⟩ k =>
    (eventually_bind (f := 𝓝[>] (0 : ℝ)) (m := fun h => atTop.map fun k => Stage.mk χ w δ n h k) (p := P)).2 (h χ m.1 m.2.1 m.2.2 w δ n k.1 k.2.1 k.2.2.1 k.2.2.2)

theorem eventually_validStage : ∀ᶠ s in c.stages, c.ValidStage s := c.eventually_stages one_pos 0 fun χ t o _ w δ n l p _ k =>
  eventually_mem_nhdsWithin.mono fun _ h => (eventually_gt_atTop 0).mono fun _ q =>
    ⟨t, o, by simpa using l, p, Nat.pos_of_ne_zero fun (e : n = 0) => by norm_num [e] at k, h, q⟩

def twoSites : Set Site := c.σ.sites ∪ c.second '' c.σ.sites

theorem countable_twoSites : c.twoSites.Countable := c.σ.countable.union (c.σ.countable.image _)

theorem disjoint_second : Disjoint c.σ.sites (c.second '' c.σ.sites) :=
  let ⟨g, h⟩ := Site.exists_disjoint c.σ.countable c.σ.countable
  (Classical.epsilon_spec (p := fun g : Equiv.Perm Site => Disjoint (g '' c.σ.sites) c.σ.sites) ⟨g, h.symm⟩).symm

def OnLegs : Class L := c.Alg ⊓ On c.twoSites

theorem onLegs_K (k φ) : c.OnLegs (c.K k φ) := ⟨c.alg_K _ _, On.inl (c.on_K ..)⟩
theorem onLegs_second (k φ) : c.OnLegs (perm c.second (c.K k φ)) := ⟨c.alg_perm.2 (c.alg_K _ _), On.inr (On.image (c.on_K ..) _)⟩

theorem onLegs_order (w) : c.OnLegs (c.order s w) :=
  (Flag.isLat_class _).lub ((c.closed_alg _).inter (On.closed _ _)) fun _ => Class.tens _ (c.onLegs_K ..) (c.onLegs_second ..)

theorem const_diagonal (a) : c.C (c.diagonal s a) := c.σ.const_Γ ..

theorem onLegs_diagonal (a) : c.OnLegs (c.diagonal s a) :=
  ⟨c.alg_of_const (c.const_diagonal s a), c.σ.on_Γ (lies_sheaf (On.image (c.on_K ..) _))⟩

theorem _root_.GaussianFoundations.Moduli.isProfile_exp (a b : ℝ) : IsProfile (onLine ((Icc a b).indicator fun ξ => Real.exp (-ξ))) :=
  isProfile_onLine.2 ⟨indicator_nonneg fun _ _ => (Real.exp_pos _).le,
    (integrable_indicator_iff measurableSet_Icc).2 (Continuous.integrableOn_Icc (by fun_prop)), .intro isCompact_Icc fun _ m => indicator_of_notMem m _⟩

theorem antitone_K {φ : line → ℝ} (p : IsProfile φ) (k) : Antitone fun a : ℝ => c.K k (max a 0 • φ) := fun _ _ l =>
  c.K_anti (p.smul (le_max_right ..)) (p.smul (le_max_right ..)) (smul_le_smul_of_nonneg_right (max_le_max_right 0 l) p.1) _

theorem antitone_germ : Antitone (c.germ s) := c.antitone_K (isProfile_exp 0 s.h) _

theorem germ_of_nonpos {a : ℝ} (l : a ≤ 0) : c.germ s a = ⊤ := by simp [germ, l, kernel_onLine]

theorem tens_le_order {a b : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) : (c.germ s a).tens (perm c.second (c.germ s b)) ≤ c.order s (a + b) :=
  le_trans (by simp) (Flag.le_lub _ ⟨a, p, le_add_of_nonneg_right q⟩)

theorem order_le_sup (a b : ℝ) : c.order s (a + b) ≤ (c.germ s a).left _ ⊔ (perm c.second (c.germ s b)).right _ := Flag.lub_le fun t => by
  obtain l | l := le_total a t
  · exact le_sup_of_le_left (inf_le_left.trans (left_mono (c.antitone_germ s l)))
  · exact le_sup_of_le_right (inf_le_right.trans (right_mono (Lax.mono _ (c.antitone_germ s (by linarith)))))

theorem order_anti {v w : ℝ} (p : 0 ≤ v) (l : v ≤ w) : c.order s w ≤ c.order s v := Flag.lub_le fun a =>
  le_trans' (Flag.le_lub (ι := Icc 0 v) _ ⟨min a v, le_min a.2.1 p, min_le_right ..⟩)
    (tens_mono (c.antitone_germ s (min_le_left a.1 v)) (Lax.mono _ (c.antitone_germ s (by have := a.2.2; grind))))

theorem antitone_diagonal (t : c.Tame s.χ) : Antitone (c.diagonal s) := fun _ _ l =>
  have dom φ := c.σ.dom_sheaf (c.reg_of_alg (c.onLegs_second s.k φ).1) (On.compl (On.image (c.on_K ..) _) c.disjoint_second)
  c.σ.Γ_mono (dom _) (dom _) (sheaf_mono (Invariant.bdl_perm _ ((t.smul (le_max_right ..)).bdl _)) (Lax.mono _ (c.antitone_K t.profile _ l)))

theorem diagonal_zero : c.diagonal s 0 = ⊤ := by simp [diagonal, kernel_onLine]

def upper : L.Sub (Fin s.n × Fin s.k × Fin s.k) := .pi fun i => c.order s (s.w + i * s.δ)
def lower : L.Sub (Fin s.n × Fin s.k × Fin s.k) := .pi fun i => c.order s (s.w + i * s.δ + s.δ)

def raw : Rough L (Fin s.n × Fin s.k × Fin s.k) where
  zero := ⊥
  unit := s.n * s.δ * (1 - Real.exp (-s.h)) ^ 2
  A t := .pi fun i => (perm c.second (c.germ s (s.w + i * s.δ - t))).right _
  x a := .pi fun _ => (c.germ s a).left _
  m a := .pi fun _ => c.diagonal s a

theorem onLegs_upper : c.OnLegs (c.upper s) := Class.pi _ fun _ => c.onLegs_order ..
theorem onLegs_lower : c.OnLegs (c.lower s) := Class.pi _ fun _ => c.onLegs_order ..

theorem raw_in_onLegs : (c.raw s).In c.OnLegs := ⟨Class.bot _, fun _ => ⟨Class.pi _ fun _ => Class.right _ (c.onLegs_second ..),
  Class.pi _ fun _ => Class.left _ (c.onLegs_K ..), Class.pi _ fun _ => c.onLegs_diagonal ..⟩⟩

theorem tripod_eq : c.tripod s x = (c.raw s).map fun X => (x X ⊔ x (c.lower s)) ⊓ x (c.upper s) := by
  have e {Y : Fin s.n → L.Sub _} (h : ∀ i, c.OnLegs (Y i)) : (Lin.Sub.pi fun i : Fin s.n =>
      (x (Y i) ⊔ x (c.order s (s.w + i * s.δ + s.δ))) ⊓ x (c.order s (s.w + i * s.δ))) = (x (.pi Y) ⊔ x (c.lower s)) ⊓ x (c.upper s) := by
    rw [pi_inf, pi_sup, lower, upper, x.map_pi fun i => (h i).1, x.map_pi fun _ => (c.onLegs_order ..).1, x.map_pi fun _ => (c.onLegs_order ..).1]
  refine (Rough.mk.injEq ..).mpr ⟨(e fun _ => Class.bot _).trans (by simp [raw]), rfl, ?_, ?_, ?_⟩ <;> refine funext fun t => e fun i => ?_
  exacts [Class.right _ (c.onLegs_second ..), Class.left _ (c.onLegs_K ..), c.onLegs_diagonal ..]

variable {c s x} in
theorem in_tripod {P : Class Ω} (h : ∀ X : L.Sub (Fin s.n × Fin s.k × Fin s.k), c.OnLegs X → P (x X)) : (c.tripod s x).In P :=
  c.tripod_eq s x ▸ (c.raw_in_onLegs s).map fun X m => P.inf (P.sup (h X m) (h _ (c.onLegs_lower s))) (h _ (c.onLegs_upper s))

theorem on_tripod : (c.tripod s x).In (On c.twoSites) := in_tripod fun _ h => x.on h.1 h.2

theorem alg_tripod : (c.tripod s c.self).In c.Alg := in_tripod fun _ h => h.1

theorem tripod_extend (j : SitedFieldEmbedding Ω Ω') : c.tripod s (c.extend j x) = (c.tripod s x).map (j ·) := by simp [tripod_eq]

theorem tripod_eq_map_tripod_self (σ : PartialRankEmbedding c.Alg Ω) (e : ∀ X : L.Sub (Fin s.n × Fin s.k × Fin s.k), c.Alg X → x X = σ X) :
    c.tripod s x = (c.tripod s c.self).map (σ ·) := by
  have := (c.onLegs_lower s).1; have := (c.onLegs_upper s).1
  rw [tripod_eq, tripod_eq, Rough.map_map]
  exact (c.raw_in_onLegs s).map_congr fun X ⟨h, _⟩ => by simp (disch := in_class) [e]

theorem tripod_embed (σ : PartialFieldEmb c.field Ω) : c.tripod s (c.embed σ) = (c.tripod s c.self).map (σ ·) :=
  c.tripod_eq_map_tripod_self s _ σ.toPartialRankEmbedding fun _ _ => rfl

variable {c s} in
theorem ValidStage.valid (v : c.ValidStage s) : (c.tripod s x).Valid := by
  have m {X Y} (h : c.OnLegs X) (h' : c.OnLegs Y) (l : X ≤ Y) : (x X ⊔ x (c.lower s)) ⊓ x (c.upper s) ≤ (x Y ⊔ x (c.lower s)) ⊓ x (c.upper s) :=
    inf_le_inf_right _ (sup_le_sup_right (x.mono h.1 h'.1 l) _)
  obtain ⟨z, o⟩ := c.raw_in_onLegs s
  rw [tripod_eq]
  refine ⟨mul_pos (mul_pos (Nat.cast_pos.2 v.n) v.δ) (pow_pos (by simpa using v.h) 2),
    fun a b l => m (o a).1 (o b).1 (Lin.Sub.pi_mono fun _ => right_mono (Lax.mono _ (c.antitone_germ s (by linarith)))),
    fun a b l => m (o b).2.1 (o a).2.1 (Lin.Sub.pi_mono fun _ => left_mono (c.antitone_germ s l)),
    fun a b l => m (o b).2.2 (o a).2.2 (Lin.Sub.pi_mono fun _ => c.antitone_diagonal s v.tame l),
    fun t => le_inf (le_inf (m z (o t).1 bot_le) (m z (o t).2.1 bot_le)) (m z (o t).2.2 bot_le),
    fun t => le_inf (m (o t).1 (o 0).2.1 ?_) (m (o t).1 (o 0).2.2 ?_)⟩
  · simp [raw, c.germ_of_nonpos s le_rfl]
  · simp [raw, diagonal_zero]

end GaussianFoundations.Moduli.SmoothCurve
