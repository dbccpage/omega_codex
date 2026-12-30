import Gln.GaussianModel.Varieties.Relation.Transport
import Gln.GaussianModel.Varieties.Germ.Ultrapower

namespace GaussianVarieties.Return
open GaussianCohomology Filter Topology GaussianFoundations.Laurent Marked Omega Germs
open RamanujanBound (IsHard)

variable {F J : Type} [OpField F] {f g κ w : Option J → F} {s t : Finset J} {ε η r : ℝ}

noncomputable def best (f g : Option J → F) (s : Finset J) (w : Option J → F) : ℝ :=
  sSup {r | ∃ (α : Type) (_ : Fintype α) (P : Conds J F α) (o : α → F), P.Finite ∧ gain (ofTuple f) (ofTuple g) s w P o = r}

theorem best_le : best f g s w ≤ r ↔ ∀ (α : Type) [Fintype α] (P : Conds J F α) o, P.Finite → gain (ofTuple f) (ofTuple g) s w P o ≤ r := by
  refine (csSup_le_iff ⟨1, ?_⟩ ?_).trans ⟨fun h α _ P o f => h _ ⟨α, _, P, o, f, rfl⟩, fun h _ ⟨α, _, P, o, f, e⟩ => e ▸ h α P o f⟩
  · rintro _ ⟨_, _, _, _, _, rfl⟩; exact (sub_le_self _ (realModuleDim_nonneg ..)).trans (rdim_leftIdeal_le_one _)
  · exact ⟨_, Unit, inferInstance, ∅, 0, Set.finite_empty, rfl⟩

theorem exists_extend (l : t ⊆ s) (w : Option J → F) : ∃ v, (∀ f, pair t w f = pair s v f) ∧ ∀ f g, best f g t w = best f g s v := by
  classical exact ⟨fun j => if j ∈ t.insertNone then w j else 0, fun _ => by rw [pair, pair, solve_extend _ l], fun _ _ => by
    unfold best gain; rw [solve_extend _ l, solve_extend _ l]⟩

def Low (f g : Option J → F) (θ : Finset J → (Option J → F) → ℝ) : Prop :=
  ∀ s, ∀ ε > 0, ∃ t, ∃ η > 0, ∀ ψ, Carries t η f g ψ → ∀ w, θ s w ≤ pair s w (kernel f ψ) + ε

variable (V : Ultrafilter ℕ)

noncomputable abbrev germ (f : ℕ → Option J → F) (j : Option J) := UltraPower.mk V (f · j)

theorem germ_surjective : Function.Surjective (germ (F := F) (J := J) V) :=
  (isFieldProd_ultraPower (F := F) V).surjective.comp_left.comp Function.swap_bijective.2

theorem tendsto_kernel (s) (w f : ℕ → Option J → F) (ψ : ℕ → F) :
    Tendsto (fun i => pair s (w i) (kernel (f i) (ψ i))) V (𝓝 (pair s (germ V w) (kernel (germ V f) (UltraPower.mk V ψ)))) := by
  simp only [pair_kernel_eq]
  convert Marked.tendsto_pair (F := F) V (s.disjSum {none}) _ _ using 2
  congr 1 <;> funext j <;> rcases j with _ | _ | _ <;> simp [← Pi.one_def]

theorem carries_germ {f g : ℕ → Option J → F} {ψ : ℕ → F} (h : ∀ᶠ i in V, Carries s η (f i) (g i) (ψ i)) : Carries s η (germ V f) (germ V g) (UltraPower.mk V ψ) := fun j m => by
  obtain ⟨c, h⟩ := (h.mono fun _ h => h j m).choice
  obtain ⟨d, h⟩ := h.choice
  refine ⟨UltraPower.mk V c, UltraPower.mk V d, ?_⟩
  simp only [← map_mul, ← map_sub]
  exact le_of_tendsto ((isFieldProd_ultraPower V).tendsto _) h

def side (b : Bool) (k : ℕ) : ℕ := bif b then k.unpair.1 else k.unpair.2

theorem tendsto_side (b) : Tendsto (side b) (iterated V V) V := fun s m => (eventually_iterated (p := (side b · ∈ s))).2 (by cases b <;> simpa [side])

variable [IsHard (lin F)] [Countable J]

theorem exists_generic (f g : Option J → F) (s t) (p : 0 < ε) (q : 0 < η) : ∃ ψ, Carries t η f g ψ ∧ ∀ w, pair s w (kernel f ψ) ≤ best f g s w + ε := by
  classical
  obtain ⟨ψ, c, h⟩ := hall (s ∪ t) f g (lt_min p q)
  refine ⟨ψ, c.mono (by simp) (by simp), fun w => ?_⟩
  obtain ⟨v, a, b⟩ := exists_extend (s.subset_union_left (s₂ := t)) w
  grw [a, b, h v _ fun α _ P o u => best_le.1 le_rfl α P o u.1, min_le_left]

section
variable {V} {f g : ℕ → Option J → F} (self : Low (germ V f) (germ V g) (best (germ V f) (germ V g)))
  (cross : letI G b (f : ℕ → Option J → F) := germ (iterated V V) (f <| side b ·); ∀ b, Low (G b f) (G b g) (best (G (!b) f) (G (!b) g)))
include self cross

theorem exists_near (s) (pos : 0 < ε) : ∃ κ : Option J → F, ∀ w, |pair s w (germ V fun _ => κ) - best (germ V f) (germ V g) s w| ≤ ε := by
  classical
  obtain ⟨ε, pos, lt⟩ := exists_pos_mul_lt pos 7
  obtain ⟨t, η, p, self⟩ := self s ε pos
  choose t' η' p' cross using (cross · s ε pos)
  obtain ⟨δ, q, l, l'⟩ := ((eventually_le_nhds p).and (eventually_all.2 (eventually_lt_nhds <| p' ·))).exists_gt
  obtain ⟨ψ, car, gen⟩ := (isFieldProd_ultraPower V).surjective.exists.1 (exists_generic (germ V f) (germ V g) s (t ∪ (t' true ∪ t' false)) pos q)
  have least : ∀ᶠ j in V, ∀ χ w, Carries t η (f j) (g j) χ → pair s w (kernel (f j) (ψ j)) < pair s w (kernel (f j) χ) + 3 * ε :=
    eventually_forall_of_seq fun χ => eventually_forall_of_seq fun w => V.eventually_imp.2 fun h => (tendsto_kernel V s w f ψ).eventually_lt
      ((tendsto_kernel V s w f χ).add_const _) (by linarith [gen (germ V w), self _ (carries_germ V h) (germ V w)])
  have this (b) : ∀ᶠ k in iterated V V, ∀ w, pair s w (kernel (f (side (!b) k)) (ψ (side (!b) k))) ≤ pair s w (kernel (f (side b k)) (ψ (side b k))) + 6 * ε := by
    obtain ⟨χ, c, gen⟩ := (isFieldProd_ultraPower _).surjective.exists.1 (exists_generic (germ (iterated V V) (f <| side (!b) ·)) (germ _ (g <| side (!b) ·)) s t pos (half_pos p))
    have low := cross b _ (carries_germ _ ((tendsto_side V b).eventually ((car.mono (by cases b <;> grind) le_rfl).eventually V (l' b))))
    refine eventually_forall_of_seq fun w => ?_
    filter_upwards [(tendsto_side V (!b)).eventually least, c.eventually _ (half_lt_self p), (tendsto_kernel _ s w (f <| side (!b) ·) χ).eventually_lt
      ((tendsto_kernel (iterated V V) s w (f <| side b ·) (ψ <| side b ·)).add_const (3 * ε)) (by linarith [gen (germ _ w), low (germ _ w)])] with k a c lt
    linarith [a _ (w k) c]
  obtain ⟨j, h⟩ := (eventually_iterated.1 ((this true).and (this false))).exists
  simp only [side, Nat.unpair_pair, Bool.not, _root_.cond] at h
  refine ⟨kernel (f j) (ψ j), (germ_surjective V).forall.2 fun w => ?_⟩
  have := abs_le.1 <| le_of_tendsto (b := 6 * ε) ((Marked.tendsto_pair V s w fun _ => kernel (f j) (ψ j)).sub (tendsto_kernel V s w f ψ)).abs <|
    h.mono fun i h => abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 (h.2 _), sub_le_iff_le_add'.2 (h.1 _)⟩
  exact abs_le.2 (by constructor <;> linarith [gen (germ V w), self _ (car.mono (by simp) l) (germ V w)])

theorem exists_rational : ∃ κ : Option J → F, ∀ s w, pair s w (germ V fun _ => κ) = best (germ V f) (germ V g) s w := by
  have const (s) (w κ : Option J → F) : pair s w κ = pair s (germ V fun _ => w) (germ V fun _ => κ) := tendsto_const_nhds_iff.1 (Marked.tendsto_pair V s (fun _ => w) fun _ => κ)
  obtain ⟨κ, h⟩ := exists_type (F := F) (θ := fun s w => best (germ V f) (germ V g) s (germ V fun _ => w)) fun s _ pos => by
    obtain ⟨κ, h⟩ := exists_near self cross s pos
    refine ⟨κ, fun t l w => ?_⟩
    obtain ⟨v, a, b⟩ := exists_extend l (germ V fun _ => w)
    rw [const, a, b]; exact h v
  refine ⟨κ, fun s => (germ_surjective V).forall.2 fun w => eq_of_forall_dist_le fun ε pos => ?_⟩
  obtain ⟨k, near⟩ := exists_near self cross s (half_pos pos)
  exact (abs_sub_le ..).trans ((add_le_add (le_of_tendsto' ((Marked.tendsto_pair V s w fun _ => κ).sub (Marked.tendsto_pair V s w fun _ => k)).abs
    fun i => by rw [h, const, abs_sub_comm]; exact near _) (near _)).trans_eq (add_halves ε))

end

variable {S : Blocks} {R : Type} [Algebra Qbar F] [OpField R] [Algebra Qbar R] {γ : Germs F R} [γ.HasSections] {μ : ∀ ⦃α : Type⦄ [Fintype α], Problem S F α → ℝ} {b₀ : ℕ} [NeZero b₀]

theorem of_best {m : J → S.Mark} (t : γ.Test b₀ μ) (r : γ.RegularFrom b₀ (tuple m f)) (r' : γ.RegularFrom b₀ (tuple m g)) (low : Low f g (best f g))
    (onto : ∀ a : S.ι → ℝ, (∀ k, b₀ ≤ a k) → ∃ c G, γ.Models m a c G ∧ ∀ ε > 0, ∀ᶠ s in atTop, best f g s G ≤ pair s G f - pair s G g + ε)
    (eq : ∀ s w, pair s w κ = best f g s w) : γ.RegularFrom b₀ (tuple m κ) ∧ μ (tuple m f) - μ (tuple m g) = μ (tuple m κ) := by
  classical
  have (i : Finset J × ℝ) (p : 0 < i.2) : ∃ ψ, Carries i.1 i.2 f g ψ ∧ (∀ w, pair i.1 w (kernel f ψ) ≤ best f g i.1 w + i.2) ∧
      ∃ u v : Fˣ, Carries i.1 i.2 (kernel f ψ) κ u ∧ Carries i.1 i.2 κ (kernel f ψ) v := by
    obtain ⟨δ, d, mod⟩ := exists_modulus F i.1 p
    obtain ⟨s, η, e, low⟩ := low i.1 δ d
    obtain ⟨ψ, c, h⟩ := exists_generic f g i.1 (i.1 ∪ s) (lt_min p d) (lt_min p e)
    have this (w) : |pair i.1 w (kernel f ψ) - pair i.1 w κ| ≤ δ := by have := low ψ (c.mono (by simp) (by simp)) w; have := h w; rw [eq]; grind
    exact ⟨ψ, c.mono (by simp) (by simp), fun w => (h w).trans (by simp), _, _, (mod _ _ this).choose_spec, (mod _ _ fun w => (abs_sub_comm ..).trans_le (this w)).choose_spec⟩
  choose! ψ car gen u v conj using this
  obtain ⟨l, _, top, pos, tiny⟩ := exists_fine J
  have x := t.tendsto_piece r top
  have y := t.tendsto_piece r' top
  have k := t.kernels tiny (pos.mono car) x.1 y.1 fun a high ε p => by
    obtain ⟨c, G, mod, h⟩ := onto a high
    obtain ⟨δ, d, lt⟩ := exists_pos_mul_lt (half_pos p) c
    filter_upwards [top.eventually (h δ d), pos, tiny.eventually_le_const d] with i h p le
    have : i.2 ≤ δ := (le_mul_of_one_le_left p.le (by simp)).trans le
    simp only [mod.dim_piece, Pi.one_apply]; nlinarith [gen i p G, mod.1]
  have c := t.conjugate (g := fun _ => κ) tiny (pos.mono fun i p => ⟨_, _, conj i p⟩) k.1
  have reg : γ.RegularFrom b₀ (tuple m κ) := ⟨countable_tuple, fun a k => γ.defect_nonneg.antisymm' (le_of_forall_gt_imp_ge_of_dense fun ε p =>
    le_of_tendsto ((γ.tendsto_defect_of_subset piece_subset eventually_piece a).comp top) (by simpa using c.1 a k ε p))⟩
  exact ⟨reg, by simpa using tendsto_nhds_unique ((((x.2.sub y.2).sub k.2).sub c.2).congr fun _ => by ring) (t.tendsto_piece reg top).2⟩

end GaussianVarieties.Return
