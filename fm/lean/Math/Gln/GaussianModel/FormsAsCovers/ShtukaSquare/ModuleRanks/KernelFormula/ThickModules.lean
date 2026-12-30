import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.IdealSections
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.LargeSubrings
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Modules

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Formula
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology Submodule
open scoped ENNReal NNReal
variable {R ι : Type} [Sections R] {I J B : Set (ℝ × R)} {w w' : ℝ} {a b c : ℚ} {f s : R}

structure ThickModuleData (Y : Space R) where
  {𝓡 : Graded ℚ R}
  {Λ : Type}
  [ring : Ring Λ]
  {G : Gauge Λ}
  {M : SubquotientModule₂ ℚ R Λ}
  {𝒢 : Finset ℚ}
  {m : ℝ≥0}
  thick : M.Thick 𝓡 G Y 𝒢 m

attribute [instance] ThickModuleData.ring

abbrev largeRingFilter (Y : Space R) : Filter (ThickModuleData Y) := (sections R).large.comap ThickModuleData.𝓡

def rational (I : Set (ℝ × R)) : Set (ℚ × R) := {p | ((p.1 : ℝ), p.2) ∈ I}

theorem IsGens.iSup_rational {α : Type} [CompleteLattice α] (h : IsGens I) (F : ℝ × R → α) : ⨆ p ∈ rational I, F (p.1, p.2) = ⨆ p ∈ I, F p := by
  refine le_antisymm (iSup₂_mono' fun _ m => ⟨_, m, le_rfl⟩) (iSup₂_mono' fun ⟨w, f⟩ m => ?_)
  obtain ⟨q, rfl⟩ : ∃ q : ℚ, q = w := h.rat _ m
  exact ⟨(q, f), m, le_rfl⟩

namespace ThickModuleData
variable {Y : Space R} (N : ThickModuleData Y)

def Has (w : ℝ) (s : R) : Prop := ∀ ⦃a : ℚ⦄, a = w → s ∈ N.𝓡.sec a

structure Knows (I : Set (ℝ × R)) : Prop extends IsGens I where
  sub : rational I ⊆ N.𝓡.all

abbrev im (f : R) (a b : ℚ) : Submodule N.Λ N.M.V := (N.M.top a).map (N.M.act a b f)

def cl (I : Set (ℝ × R)) (b : ℚ) : Submodule N.Λ N.M.V := N.G.closure (N.M.ideal (rational I) N.M.top b ⊔ N.M.bot b)

def quo (I : Set (ℝ × R)) (b : ℚ) : ℝ≥0∞ := N.G (N.M.part b) (N.cl I b)

theorem has (m : s ∈ sec R w) : ∀ᶠ N : ThickModuleData Y in largeRingFilter Y, N.Has w s :=
  eventually_countable_forall.2 fun a => eventually_imp_distrib_left.2 fun e => (Graded.eventually_mem (𝓐 := sections R) (a := a) (show s ∈ sec R a from e ▸ m)).comap _

theorem knows (h : IsGens I) : ∀ᶠ N : ThickModuleData Y in largeRingFilter Y, N.Knows I :=
  ((eventually_countable_ball h.count).2 fun p m => has (h.mem p m)).mono fun _ k => ⟨h, fun _ m => k _ m rfl⟩

variable {N} {ξ : N.M.V}

theorem Has.mem (h : N.Has w s) (e : a + w = b := by push_cast; linarith) : s ∈ N.𝓡.sec (b - a) := h (by push_cast; linarith)

theorem quo_empty : N.quo ∅ b = N.M.len N.G b := by simp [quo, cl, SubquotientModule₂.ideal, rational, SubquotientModule₂.len]

theorem bot_le_cl : N.M.bot b ≤ N.cl I b := le_sup_right.trans (N.G.le_closure _)

theorem cl_mono (h : I ⊆ J) : N.cl I b ≤ N.cl J b := N.G.closure_mono (sup_le_sup_right (SubquotientModule₂.ideal_mono (𝔞 := rational I) (𝔟 := rational J) (fun _ m => h m) le_rfl) _)

theorem im_le (m : (w, f) ∈ I) (e : a + w = b := by push_cast; linarith) : N.im f a b ≤ N.cl I b := by
  rintro _ ⟨ξ, x, rfl⟩
  exact N.G.le_closure _ (mem_sup_left (SubquotientModule₂.mem_ideal (p := (b - a, f)) (by simpa [rational, ← e]) (sub_sub_cancel ..) x))

theorem cl_le {W} (bot : N.M.bot b ≤ W) (h : ∀ (a : ℚ) {w f}, (w, f) ∈ I → a + w = b → N.G (N.im f a b) W = 0) : N.G (N.cl I b) W = 0 := by
  rw [cl, N.G.closure_left, ← N.G.le_closure_iff]
  exact sup_le (iSup₂_le fun p m => N.G.le_closure_iff.2 (h _ m (by simp))) (bot.trans (N.G.le_closure _))

theorem cl_insert (e : a + w = b := by push_cast; linarith) : N.G (N.cl (insert (w, f) I) b) (N.im f a b ⊔ N.cl I b) = 0 := by
  refine cl_le (le_sup_of_le_right bot_le_cl) fun a' _ _ m e' => N.G.eq_zero (m.elim ?_ fun m => le_sup_of_le_right (im_le m e'))
  rintro ⟨⟩; obtain rfl : a' = a := by simpa [← e] using e'
  exact le_sup_left

theorem excess_insert {W} (e : a + w = b := by push_cast; linarith) : N.G (N.cl (insert (w, f) I) b) W ≤ N.G (N.im f a b) W + N.G (N.cl I b) W :=
  (N.G.triangle ..).trans ((add_le_add (cl_insert e).le (N.G.sup_le_add ..)).trans (zero_add _).le)

theorem act_act (h : N.Has w s) (k : N.Has w' f) (ξ) (e : b + w = c := by push_cast; linarith) (e' : a + w' = b := by push_cast; linarith) :
    N.M.act b c s (N.M.act a b f ξ) = N.M.act a c (s * f) ξ := N.thick.act_act (h.mem e) (k.mem e') ξ

theorem map_im (h : s ∈ N.𝓡.sec (c - b)) (k : f ∈ N.𝓡.sec (b - a)) : (N.im f a b).map (N.M.act b c s) = N.im (s * f) a c := by
  rw [← map_comp, im, N.thick.mul h k]; rfl

theorem map_part (h : s ∈ N.𝓡.sec (b - a)) : (N.M.part a).map (N.M.act a b s) = N.im s a b := (map_im h (N.𝓡.one_mem' a)).trans (by rw [mul_one])

theorem columns [Fintype ι] {I J : ι → Set (ℝ × R)} {p : ι → R} (i : ∀ c, N.Knows (I c)) (j : ∀ c, N.Knows (J c)) (mem : ∀ c, p c ∈ N.𝓡.sec (b - a)) :
    N.G (.pi .univ fun c => N.cl (I c) b) ((N.M.top a).map (.pi fun c => N.M.act a b (p c)) ⊔ .pi .univ fun c => N.cl (J c) b) ≤ N.m * ∑ g ∈ N.𝒢,
      Y.G (.pi .univ fun c => Y.ideal (I c) (b - g)) ((Y.Γ (a - g)).map (column _ _ p) ⊔ .pi .univ fun c => Formula.cl Y (J c) (b - g)) := by
  classical
  let F (I : ι → Set (ℝ × R)) : Set (ℚ × (ι → R)) := ⋃ c, (fun q => (q.1, Pi.single c q.2)) '' rational (I c)
  have ring {I} (i : ∀ c, N.Knows (I c)) : ∀ q ∈ F I, ∀ ω, q.2 ω ∈ N.𝓡.sec q.1 := fun q m ω => by
    obtain ⟨c, q, k, rfl⟩ := Set.mem_iUnion.1 m
    simp only [Pi.single_apply]; split; exacts [(i c).sub k, zero_mem _]
  have up (I) : N.M.span (F I) b = .pi .univ fun c => N.M.ideal (rational (I c)) N.M.top b := by
    simp only [← iSup_map_single, SubquotientModule₂.span, F, iSup_iUnion, iSup_image, SubquotientModule₂.ideal, Submodule.map_iSup, ← map_comp]
    refine iSup_congr fun c => biSup_congr fun q _ => congrArg (Submodule.map · _) (LinearMap.ext fun ξ => funext fun ω => ?_)
    obtain rfl | ne := eq_or_ne ω c <;> simp [*, N.thick.zero]
  have down {I : ι → _} (i : ∀ c, N.Knows (I c)) (t) : spanOf (fun t : ℚ => Y.Γ t) (F I) t = .pi .univ fun c => Y.ideal (I c) t := by
    simp only [← iSup_map_single, spanOf, F, iSup_iUnion, iSup_image, ideal_eq, ← (i _).iSup_rational, Submodule.map_iSup, Space.times, ← map_comp, Rat.cast_sub]
    refine iSup_congr fun c => biSup_congr fun q _ => congrArg (Submodule.map · _) (LinearMap.ext fun ξ => funext fun ω => ?_)
    obtain rfl | ne := eq_or_ne ω c <;> simp [*]
  have := N.thick.le (Gen := F I) (Rel := insert (b - a, p) (F J)) b fun q => Or.rec (ring i q) (Or.rec (· ▸ mem) (ring j q))
  simp only [SubquotientModule₂.span, spanOf, iSup_insert] at this up down
  simp only [up, down i, down j] at this
  simp only [sub_sub_cancel, sub_sub_sub_cancel_left, Rat.cast_sub] at this
  refine le_trans ?_ (this.trans (mul_le_mul_right (Finset.sum_le_sum fun g _ => ?_) _))
  · refine (N.G.triangle _ ((Submodule.pi .univ fun c => N.M.ideal (rational (I c)) N.M.top b) ⊔ .pi .univ fun _ => N.M.bot b) _).trans ?_
    have e (X X' : ι → Submodule N.Λ N.M.V) : Submodule.pi .univ X ⊔ .pi .univ X' = .pi .univ fun c => X c ⊔ X' c := by
      simp only [← iSup_map_single, Submodule.map_sup, iSup_sup_eq]
    have bot : (Submodule.pi .univ fun _ : ι => N.M.bot b) ≤ .pi .univ fun c => N.cl (J c) b := pi_mono fun _ _ => bot_le_cl
    grw [N.G.sup_le_add, N.G.eq_zero (le_sup_of_le_right bot), add_zero, e, N.G.pi, Finset.sum_eq_zero fun _ _ => by exact N.G.closure_self _, zero_add, sup_assoc]
    exact N.G.anti_right (sup_le_sup_left (sup_le (Submodule.pi_mono fun _ _ => le_sup_left.trans (N.G.le_closure _)) bot) _)
  · exact (Y.G.triangle ..).trans ((add_le_add le_rfl ((Y.G.sup_sup ..).trans (by simp [Formula.cl]))).trans (add_zero _).le)

theorem excess_le_mul_sum (i : N.Knows I) (j : N.Knows J) : N.G (N.cl I b) (N.cl J b) ≤ N.m * ∑ g ∈ N.𝒢, Y.G (Y.ideal I (b - g)) (Y.ideal J (b - g)) := by
  have zero : column Y.Λ Y.Amb (fun _ : Unit => (0 : R)) = 0 := by ext; simp
  simpa [N.thick.zero, zero, LinearMap.pi_zero] using columns (a := b) (b := b) (fun _ : Unit => i) (fun _ => j) fun _ => zero_mem _

theorem near (j : IsGens J) (m : f ∈ sec R w) (e : a + w = b := by push_cast; linarith) :
    ∀ᶠ N : ThickModuleData Y in largeRingFilter Y, N.G (N.im f a b) (N.cl J b) ≤ N.m * ∑ g ∈ N.𝒢, Y.G (Y.im f (a - g)) (Y.ideal J (b - g)) := by
  filter_upwards [knows j, knows (.single m ⟨b - a, by simp [← e]⟩)] with N j i
  refine (N.G.mono_left (im_le (I := {(w, f)}) rfl e)).trans ((excess_le_mul_sum i j).trans ?_)
  simp only [ideal_eq (I := {(w, f)}), iSup_singleton, sub_right_comm _ _ w, ← eq_sub_of_add_eq e, le_rfl]

theorem inside (j : IsGens J) (m : f ∈ sec R w) (e : a + w = b := by push_cast; linarith) :
    ∀ᶠ N : ThickModuleData Y in largeRingFilter Y, (∀ g ∈ N.𝒢, Y.im f (a - g) ≤ Formula.cl Y J (b - g)) → N.im f a b ≤ N.cl J b :=
  (near j m e).mono fun N l h => N.G.closed_closure _ (show N.G _ (N.cl J b) = 0 by simpa [Finset.sum_eq_zero fun g m => le_cl.1 (h g m)] using l)

theorem takes_at (i : IsGens I) (j : IsGens J) (m : s ∈ sec R w) (e : a + w = b := by push_cast; linarith) : ∀ᶠ N : ThickModuleData Y in largeRingFilter Y,
    (∀ g ∈ N.𝒢, ∀ p ∈ I, Y.im (s * p.2) (a - g - p.1) ≤ Formula.cl Y J (b - g)) → N.cl I a ≤ (N.cl J b).comap (N.M.act a b s) := by
  filter_upwards [has m, knows i, (eventually_countable_ball i.count).2 fun p k => eventually_countable_forall.2 fun c : ℚ => eventually_imp_distrib_left.2
    fun _ : c + p.1 = a => inside (Y := Y) (a := c) (b := b) j (mul_mem_sec m (i.mem p k))] with N ms ki each h
  refine (N.G.closed_closure _).comap _ (cl_le (fun ξ x => bot_le_cl (N.thick.bot (ms.mem e) ξ x)) fun c w f k e' => N.G.eq_zero ?_)
  rw [← Submodule.map_le_iff_le_comap, map_im (ms.mem e) (ki.sub (a := (a - c, f)) (by simpa [rational, ← e']))]
  exact each _ k c e' fun g n => by convert h g n _ k using 2; linarith

theorem takes (h : Takes Y w s I J) (i : IsGens I) (j : IsGens J) (e : a + w = b := by push_cast; linarith) :
    ∀ᶠ N : ThickModuleData Y in largeRingFilter Y, N.cl I a ≤ (N.cl J b).comap (N.M.act a b s) :=
  (takes_at i j h.mem e).mono fun _ k => k fun _ _ _ m => Y.times_le.2 fun _ x => idealSections_smul (h.secs (i.secs m) rfl) x

theorem im_le_quo (m : s ∈ N.𝓡.sec (b - a)) (h : N.cl I a ≤ (N.cl J b).comap (N.M.act a b s)) : N.G (N.im s a b) (N.cl J b) ≤ N.quo I a := by
  rw [← map_part m, N.G.map_left]; exact N.G.anti_right h

theorem quo_ne_top : N.quo I b ≠ ∞ := by
  have one := IsGens.single (const_mem (one_mem (consts R))) (zero_mem _)
  refine ne_top_of_le_ne_top ?_ ((N.G.mono (im_le (I := {(0, 1)}) rfl (add_zero _)) (cl_mono I.empty_subset)).trans (excess_le_mul_sum ⟨one, ?_⟩ ⟨.empty, nofun⟩))
  · exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.sum_ne_top.2 fun _ _ => one.ne_top)
  · rintro ⟨w, f⟩ m; obtain ⟨rfl, rfl⟩ : w = 0 ∧ f = 1 := by simpa [rational] using m
    exact N.𝓡.one_mem

end ThickModuleData
end FormsAsCovers.Blur.ModuleRanks.Formula
