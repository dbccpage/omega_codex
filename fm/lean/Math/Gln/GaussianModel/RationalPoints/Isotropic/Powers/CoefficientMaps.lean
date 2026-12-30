import Gln.GaussianModel.RationalPoints.Isotropic.StageHeights
import Gln.GaussianModel.RationalPoints.Isotropic.ChartProduct

noncomputable section
namespace GaussianFoundations.Points.Isotropic.Chart
open Lin.Sub Finset
variable {L : Lin} [World L] {J α : Type} {τ : Chart L J} {W : Pieces L J} {C K : Class L} {ε : ℝ}

theorem pull_option [Fintype α] (τ : Option α → Chart L J) (d) {X : (Option α → J) → L.Sub Unit} (o : ∀ j, On (pi τ d).auxᶜ (X j)) :
    (pi τ d).pull X = (pi (τ ∘ some) (d.comp_of_injective (Option.some_injective α))).pull fun j => (τ none).pull fun l => X (·.elim l j) := by
  set σ := pi (τ ∘ some) (d.comp_of_injective (Option.some_injective α))
  have f (p : ∀ a, (τ a).P) : (pi τ d).f p = (τ none).f (p none) * σ.f fun a => p (some a) :=
    (noncommProd_cons (univ.map .some) none (fun a => (τ a).f (p a)) (by simp) fun a _ b _ n =>
      Lin.Map.commute_of_indep (On.indep ((τ a).on_f _) ((τ b).on_f _) (d n))).trans (by simp [σ, op, noncommProd])
  have l (p : ∀ a, (τ a).P) : (pi τ d).lo p = (τ none).lo (p none) ⊔ σ.lo fun a => p (some a) := (sup_cons (s := univ.map .some) (by simp)).trans (by rw [sup_map]; rfl)
  have j (p : ∀ a, (τ a).P) : (pi τ d).piece p = (·.elim ((τ none).piece (p none)) (σ.piece fun a => p (some a))) := funext (Option.rec rfl fun _ => rfl)
  have a : Disjoint σ.aux (τ none).sites := Set.disjoint_iUnion_left.2 fun a => (d (Option.some_ne_none a)).mono_left (τ _).subset
  have b : (pi τ d).auxᶜ ⊆ σ.auxᶜ := Set.compl_subset_compl.2 (Set.iUnion_subset fun a => Set.subset_iUnion_of_subset (some a) le_rfl)
  have e {J} (τ : Chart L J) (X : J → L.Sub Unit) x : x ∈ τ.pull X ↔ ∀ p, τ.f p x ∈ X (τ.piece p) ⊔ τ.lo p := by simp [pull]
  ext x; rw [e, e]
  refine ⟨fun h p => ?_, fun h p => ?_⟩
  · simpa [pull] using mem_inter_sup (S := σ.auxᶜ) (K := σ.lo p) (x := σ.f p x) (fun q => On.compl ((τ none).on_f q) a)
      (fun q => (On _).sup (On.mono (o (·.elim ((τ none).piece q) (σ.piece p))) b) (On.compl ((τ none).in_on le_rfl q).2.1 a))
      (by rw [compl_compl]; exact σ.on_lo p) fun q => by have := h (Option.rec q p); rwa [f, l, j, ← sup_assoc] at this
  obtain ⟨u, m, v, n, q⟩ := Lin.Sub.mem_sup.1 (h fun a => p (some a))
  rw [f, l, j, ← sup_assoc, Lin.Map.mul_apply, ← q, map_add]
  exact Lin.Sub.mem_sup.2 ⟨_, (e ..).1 m _, _, by simpa using le_preimage_along (On.indep ((τ none).on_f (p none)) (σ.on_lo _) a.symm) n, rfl⟩

variable (τ W) in
def absorb (D Y Y' : L.Sub Unit) (X : J → L.Sub Unit) : L.Sub Unit := τ.pull (X ⊔ W.lo) ⊓ (Y' ⊓ D) ⊔ Y

theorem inf_le_pull {Y : L.Sub Unit} {X : J → L.Sub Unit} (o : On τ.sitesᶜ Y) (x : ∀ j, On τ.auxᶜ (X j)) : Y ⊓ τ.pull X ≤ τ.pull fun j => Y ⊓ X j :=
  (τ.pull_inf (fun _ => On.mono o (by simpa using τ.subset)) x).ge.trans' <| inf_le_inf_right _ fun _ m => mem_inter.2 fun p =>
    Lin.Map.preimage_mono _ le_sup_left (le_preimage_along (On.indep_compl (τ.on_f p) o) m)

variable [Fintype J]

theorem Fits.exists_absorb (h : τ.Fits K W ε) (c : τ.ChartInClasses C C) (w : W.StageInClass C) (n : C ≤ Neutral) (z : W.shift = 0) :
    ∃ D, C D ∧ On τ.sites D ∧ exc ⊤ D ≤ ε ∧ ∀ {Y Y' X} (t), IsSubbundlePair Y Y' → On τ.sitesᶜ Y → On τ.sitesᶜ Y' → (∀ j, Bdl (X j) ∧ On τ.auxᶜ (X j)) →
      (∀ j, Y ⊓ W.hi j ⊔ Y' ⊓ W.lo j ≤ X j ∧ X j ≤ Y' ⊓ W.hi j) → let A := τ.absorb W D Y Y' X
        A ⊓ D ≤ τ.pull X ∧ ht A - ht Y - t * (rk A - rk Y) ≤ W.h0 X (Y' ⊓ W.hi ·) t + ε * (W.size * (rk Y' - rk Y)) + h1 Y Y' t := by
  replace h : τ.Fits (C ⊓ On τ.sites) W ε := by
    obtain ⟨D, -, -, r, l, k⟩ := h.dom
    have c : τ.ChartInClasses (C ⊓ On τ.sites) (C ⊓ On τ.sites) := fun p => have o := τ.in_on le_rfl p; ⟨⟨(c p).1, o.1⟩, ⟨(c p).2.1, o.2.1⟩, (c p).2.2, o.2.2⟩
    have m := Class.inf _ (τ.pull_mem c fun j => ⟨(w j).2, On.mono (h.on j).2 Set.sdiff_subset⟩) <| Class.inter _ fun p =>
      (c p).1.preimage (Class.sup _ ⟨(w (τ.piece p)).1, On.mono (h.on _).1 Set.sdiff_subset⟩ (c p).2.2)
    exact { h with dom := ⟨_, ⟨m, (n m.1).1⟩, (n m.1).2.trans_le h.nonneg, (excess_mono₃ le_rfl (le_inf l (Finset.le_inf fun p _ => k p))).trans r, inf_le_left,
      fun p _ m => mem_inter.1 m.2 p⟩ }
  obtain ⟨D, ⟨⟨c, o⟩, b⟩, -, r, u, k⟩ := h.exists_dom Unit
  refine ⟨D, c, o, by simpa using r, fun {Y Y' X} t s y y' x l => ?_⟩
  rw [show W.top = W.hi from funext fun _ => pow_unit _] at u
  have ol j := On.mono (h.on j).1 Set.sdiff_subset; have oh j := On.mono (h.on j).2 Set.sdiff_subset
  have al j : On τ.auxᶜ (W.lo j) := On.mono (h.on j).1 fun _ m => m.2; have ah j : On τ.auxᶜ (W.hi j) := On.mono (h.on j).2 fun _ m => m.2
  have q j : IsSubbundlePair (X j) (Y' ⊓ W.hi j) := ⟨(x j).1, Bdl.inf s.2 (W.subq j).2, (l j).2⟩
  obtain ⟨v, k⟩ := (k (X := X ⊔ W.lo) (Y := (Y' ⊓ W.hi ·) ⊔ W.lo) (fun j => (On _).sup (x j).2 (al j))
    (fun j => (On _).sup ((On _).inf (On.mono y' (by simpa using τ.subset)) (ah j)) (al j)) (fun j => by simp [Pieces.bot]) (sup_le_sup_right (fun j => (l j).2) _)).2
    t (Bdl.inf s.2 b) inf_le_right fun j => ⟨Bdl.sup (q j).1 (W.subq j).1, Bdl.sup (q j).2 (W.subq j).1, sup_le_sup_right (l j).2 _⟩
  rw [inf_eq_right.2 ((inf_le_inf_left Y' u).trans ((inf_le_pull y' ah).trans (τ.pull_mono le_sup_left)))] at v k
  have low : Y ⊓ D ≤ τ.pull X := (inf_le_inf_left Y u).trans ((inf_le_pull y ah).trans (τ.pull_mono fun j => le_sup_left.trans (l j).1))
  refine ⟨(sup_inf_assoc_of_le _ (inf_le_right.trans inf_le_right)).trans_le (sup_le ?_ low), ?_⟩
  · grw [u, inf_le_pull y' ah, ← τ.pull_inf (X := X ⊔ W.lo) (fun j => (On _).sup (x j).2 (al j)) fun j => (On _).inf (On.mono y' (by simpa using τ.subset)) (ah j)]
    exact τ.pull_mono fun j => (sup_inf_assoc_of_le _ (l j).2).trans_le (by have := (l j).1; clear * - this; order)
  replace low := low.trans (τ.pull_mono (le_sup_left (b := W.lo)))
  have k₁ : W.h0 (X ⊔ W.lo) ((Y' ⊓ W.hi ·) ⊔ W.lo) t ≤ W.h0 X (Y' ⊓ W.hi ·) t := W.sum_le fun j => by
    have a := (adds_stair (isSubbundlePair_bot s.2) (W.subq j) (On.indep_compl ((On _).prod (ol j) (oh j)) ((On _).prod (Class.bot _) y')).symm).ht_eq
    have a' := (adds_inf (isSubbundlePair_bot s.2) (W.subq j) (On.indep_compl ((On _).prod (ol j) (oh j)) ((On _).prod (Class.bot _) y')).symm).ht_eq
    have e : X j ⊓ W.lo j = Y' ⊓ W.lo j := le_antisymm (inf_le_inf_right _ ((l j).2.trans inf_le_left)) (le_inf (le_sup_right.trans (l j).1) inf_le_right)
    have e' : Y' ⊓ W.hi j ⊓ W.lo j = Y' ⊓ W.lo j := by rw [inf_assoc, inf_eq_right.2 (W.subq j).3]
    simp only [pow_unit, bot_sup_eq, bot_inf_eq, sup_comm (W.lo j)] at a a'
    simp only [Pi.sup_apply]
    linear_combination h1_sup_le (q j) (W.subq j).1 (W.shift j + t) + h0_sub_h1 (X j ⊔ W.lo j) (Y' ⊓ W.hi j ⊔ W.lo j) (W.shift j + t) -
      h0_sub_h1 (X j) (Y' ⊓ W.hi j) (W.shift j + t) + ht_sup_add_inf (x j).1 (W.subq j).1 - congrArg ht e + a - a' +
      (W.shift j + t) * (rk_sup_add_inf (Y' ⊓ W.hi j) (W.lo j) - congrArg rk e' - rk_sup_add_inf (X j) (W.lo j) + congrArg rk e)
  have k₂ : W.exc ((Y' ⊓ W.hi ·) ⊔ W.lo) (X ⊔ W.lo) ≤ W.size * (rk Y' - rk Y) := by
    simp only [Pieces.size, Pieces.exc, sum_mul, mul_assoc]
    refine W.sum_le fun j => (excess_sup_right_le ..).trans ((excess_mono₃ le_rfl (l j).1).trans_eq ?_)
    have a := adds_inf s (W.subq j) (On.indep_compl ((On _).prod (ol j) (oh j)) ((On _).prod y y')).symm
    rw [excess_of_ge₂ a.isSubbundlePair_tensor.3, a.rk_eq, excess_of_ge₂ (W.subq j).3, mul_comm]
  unfold absorb
  generalize τ.pull (X ⊔ W.lo) = B at v k low
  have e : B ⊓ (Y' ⊓ D) ⊓ Y = Y ⊓ D := by have := s.3; clear * - this low; order
  have a := alike_inf_pow s (n c) (On.indep_compl o ((On _).prod y y')).symm
  rw [pow_unit] at a
  linear_combination k + k₁ + mul_le_mul_of_nonneg_left k₂ h.nonneg + le_h0 v v.2 v.3 le_rfl t + ht_sup_add_inf v.1 s.1 - congrArg ht e -
    t * (rk_sup_add_inf (B ⊓ (Y' ⊓ D)) Y - congrArg rk e) +
    le_h1 a.target a.target.1 le_rfl a.target.3 t + a.h1_eq t + mul_le_of_le_one_left (h1_nonneg s t) (rk_le_one D)

end GaussianFoundations.Points.Isotropic.Chart
