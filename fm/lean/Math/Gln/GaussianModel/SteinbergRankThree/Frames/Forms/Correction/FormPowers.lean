import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Correction.NarrowSections

noncomputable section

namespace SteinbergRankThree.Correction.Chain
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Lin.Map Maass Including
open Surface.Var (steps)

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} (c : Chain k) {ι : Type}

structure Fills (S : Set Site) (d : ℕ) (δ : ℝ) (V N A : Ω.Sub Unit) (F : ℕ → Ω.Map Unit Unit) : Prop where
  form : c.Form S d ⊤ N F
  countable : S.Countable
  sites : Disjoint c.R S ∧ On S V ∧ On S N ∧ On S A
  const_source : k V
  const_target : k N
  rank : rk V = exc N A
  onto {i} : i + d ≤ c.n → (1 - δ) * (c.ρ * exc N A) ≤ exc ((F i).image (c.T i ⊓ V)) (c.K (i + d) ⊔ A)

def Divisible (S : Set Site) (a : ℕ) (U N E : Ω.Sub Unit) (F x : ℕ → Ω.Map Unit Unit) : Prop := ∃ M, c.Form S 1 U N M ∧
  ∀ i, i + a < c.n → (F (i + a) * x i - steps c.q (i + 1) a * M i).image (c.T i ⊓ U) ≤ c.K (i + a + 1) ⊔ E

variable {c} {S S' : Set Site} {a d e : ℕ} {δ δ' : ℝ} {U V V' N N' A A' E : Ω.Sub Unit} {F Θ x : ℕ → Ω.Map Unit Unit} {g : Equiv.Perm Site}
  {ξ : ι → ℕ → Ω.Map Unit Unit} {W : ℕ → Ω.Sub Unit}

theorem Divisible.copy (h : c.Divisible S a U N E F x) (s : c.Scalar a x) (r : ∀ s ∈ c.R, g s = s) :
    c.Divisible (g '' S) a (perm g U) (perm g N) (perm g E) (fun i => (perm g).onMap (F i)) x := by
  obtain ⟨M, m, h⟩ := h
  have fix {f : Ω.Map Unit Unit} (o : On (c.R ∪ ∅) f.graph) : (perm g).onMap f = f :=
    graph_injective (by simpa only [Hom.map_graph] using On.fixed o (g := g) (by simpa))
  refine ⟨_, m.copy r, fun i l => ?_⟩
  simpa only [Hom.map_image, Hom.map_inf, Hom.map_sup, On.fixed (c.on_T _) r, On.fixed (c.on_K _) r, Hom.onMap_sub, Hom.onMap_mul,
    fix (On.inl (c.on_sites s i)), fix ((c.form_steps ∅ (Class.top _) a).on_sites (i + 1))] using (perm g).le_iff.2 (h i l)

namespace Fills

theorem one : c.Fills ∅ 0 0 ⊤ ⊤ ⊥ fun _ => 1 :=
  ⟨c.form_steps ∅ (by sites) 0, by simp, by simp, by simp, by simp, by simp, fun l => by simp [c.rank (i := _) (show _ + 0 ≤ _ from l), ← c.rank l]⟩

theorem copy (h : c.Fills S d δ V N A F) (r : ∀ s ∈ c.R, g s = s) :
    c.Fills (g '' S) d δ (perm g V) (perm g N) (perm g A) fun i => (perm g).onMap (F i) where
  form := by simpa using h.form.copy r
  countable := h.countable.image g
  sites := by rw [← Site.image_of_fix r]; simpa [Set.disjoint_image_iff g.injective] using h.sites
  const_source := k.perm_mem g h.const_source
  const_target := k.perm_mem g h.const_target
  rank := by simpa using h.rank
  onto l := by
    rw [Emb.excess_hom_eq]
    simpa only [Hom.map_image, Hom.map_inf, Hom.map_sup, On.fixed (c.on_T _) r, On.fixed (c.on_K _) r] using (h.onto l).trans ((perm g).excess_hom_eq _ _).ge

theorem mul (h : c.Fills S d δ V N A Θ) (h' : c.Fills S' e δ' V' N' A' F) (s : Disjoint S S') :
    c.Fills (S ∪ S') (d + e) (δ + δ') (V ⊓ V') (N ⊓ N') (A ⊔ A') fun i => F (i + d) * Θ i := by
  have ⟨_, _, n, a⟩ := h.sites; have ⟨_, _, _, _⟩ := h'.sites
  have ν : exc (N ⊓ N') (A ⊔ A') = exc N A * exc N' A' := excess_inf_sup_of_on_compl₂ n a (by sites) (by sites)
  refine ⟨(h.form.mono Set.subset_union_left le_rfl le_rfl).comp ((h'.form.times (Q := N) (by sites)).mono Set.subset_union_right (by simp) (by simp)),
    h.countable.union h'.countable, ⟨by sites, by sites, by sites, by sites⟩, k.inf h.const_source h'.const_source,
    k.inf h.const_target h'.const_target, by rw [ν, Indep.rk_inf (by sites), h.rank, h'.rank], fun {i} l => ?_⟩
  rw [← add_assoc] at l ⊢
  have := h.form.on_sites i; have := h'.form.on_sites (i + d); have := c.on_T i; have := c.on_T (i + d); have := c.on_K (i + d)
  have := c.on_K (i + d + e)
  rw [mul_eq_comp, image_comp, ← inf_assoc (c.T i), image_inf (f := Θ i) (by sites) (by sites), ν]
  have p := h.onto (i := i) (by omega)
  have le := (image_mono _ (inf_le_inf_left _ (le_top (a := V)))).trans (h.form.image_le (i := i) (by omega) le_rfl)
  have o : On (c.R ∪ S) ((Θ i).image (c.T i ⊓ V)) := by sites
  generalize (Θ i).image (c.T i ⊓ V) = I at *
  have t := excess_triangle₄ ((F (i + d)).image (c.T (i + d) ⊓ N ⊓ V')) ((F (i + d)).image ((I ⊔ (c.K (i + d) ⊔ A)) ⊓ V')) (c.K (i + d + e) ⊔ (A ⊔ A'))
  have u := excess_image_le₄ (F (i + d)) (c.T (i + d) ⊓ N ⊓ V') ((I ⊔ (c.K (i + d) ⊔ A)) ⊓ V')
  rw [isProduct_inf.excess_tensor_eq (by sites) (by sites), excess_sup_eq_sub_of_le le, c.excess_chain_eq_mul (by omega) (by sites) (by sites), h'.rank] at u
  have v : (F (i + d)).image ((I ⊔ (c.K (i + d) ⊔ A)) ⊓ V') ≤ (F (i + d)).image (I ⊓ V') ⊔ (c.K (i + d + e) ⊔ (A ⊔ A')) := by
    rw [Indep.sup_inf (by sites) (by sites), image_sup]
    exact sup_le_sup_left ((h'.form.image_sup_le l (A := A) (by sites) inf_le_left).trans (sup_le_sup_left le_sup_left _)) _
  conv_lhs at t =>
    rw [inf_right_comm, image_inf (by sites) (by sites), sup_comm A, ← sup_assoc, excess_inf_sup_of_on_compl₂ (S := c.R ∪ S') (by sites) (by sites) (by sites) (by sites)]
  linarith [excess_le_of_le_sup₂ v, mul_le_mul_of_nonneg_right p (exc_nonneg N' A'), mul_le_mul_of_nonneg_right (h'.onto l) (exc_nonneg N A)]

end Fills

theorem words_le {j : ℕ} (w : ∀ m, On S (W m)) (n : On S N) (o : On S A) (n' : On Sᶜ N') (o' : On Sᶜ A') (e : On Sᶜ E)
    (bound : ∀ m, 4 ^ m * exc (W m) A ≤ 8 ^ j * exc N A) (small : 4 ^ a * exc E A' ≤ exc N' A') (m) :
    4 ^ m * exc (W (m - 1) ⊓ N' ⊔ W (m - (a + 1)) ⊓ E) (A ⊔ A') ≤ 8 ^ (j + 1) * exc (N ⊓ N') (A ⊔ A') := by
  have b d : 4 ^ m * exc (W (m - d)) A ≤ 4 ^ d * (8 ^ j * exc N A) := by
    grw [← bound (m - d), ← mul_assoc, ← pow_add]; gcongr; exacts [exc_nonneg .., by norm_num, by omega]
  grw [excess_sup_le₂, excess_inf_sup_of_on_compl₂ (w _) o n' o', excess_inf_sup_of_on_compl₂ (w _) o e o', excess_inf_sup_of_on_compl₂ n o n' o']
  have := exc_nonneg N' A'; have := exc_nonneg N A; have := exc_nonneg E A'
  linear_combination exc N' A' * b 1 + exc E A' * b (a + 1) + (4 * 8 ^ j * exc N A) * small

variable [Complete Ω] (scalar : ∀ b, c.Scalar a (ξ b)) (spans : ∀ {i}, i + a ≤ c.n → c.T (i + a) ≤ ⨆ b, (ξ b i).image (c.T i))
include scalar spans

theorem narrow_succ {i} (h : c.Form S d ⊤ N Θ) (f : c.Form S' 1 ⊤ N' F) (div : ∀ b, c.Divisible S' a ⊤ N' E F (ξ b)) (s : Disjoint c.R S')
    (n : On (c.R ∪ S')ᶜ N) (w : ∀ m, On (c.R ∪ S')ᶜ (W m)) (n' : On S' N') (o : On S' E) (l : i + a + d < c.n)
    (ih : (Θ i).image (c.T i) ≤ c.narrow N W (i + d)) :
    (F (i + a + d) * Θ (i + a)).image (c.T (i + a)) ≤ c.narrow (N ⊓ N') (fun m => W (m - 1) ⊓ N' ⊔ W (m - (a + 1)) ⊓ E) (i + a + d + 1) := by
  refine image_le_iff.2 ((spans (by omega)).trans (iSup_le fun b => image_le_iff.1 ?_))
  obtain ⟨M, m, div⟩ := div b
  rw [mul_eq_comp, image_comp, h.image_comm (scalar b) l.le le_rfl le_top, ← image_comp, add_right_comm i,
    ← sub_add_cancel (Lin.Map.comp (F _) _) (steps c.q (i + d + 1) a * M (i + d))]
  grw [ih, image_add_le]
  refine sup_le ?_ ?_
  · have e := ((c.form_scalar (scalar b) (by sites)).comp f).sub (add_comm 1 a ▸ m.comp (c.form_steps S' (by sites) a))
    exact e.image_narrow s n w o (fun i l => by simpa [add_assoc] using div i l) (fun _ => le_sup_right) (i := i + d) (by omega)
  rw [mul_eq_comp, image_comp, add_right_comm _ a]
  refine (image_mono _ (m.image_narrow s n w n' (fun i l => le_sup_of_le_right ?_) (fun _ => le_sup_left) (by omega))).trans (steps_narrow a)
  simpa using (m.image_le l le_rfl).trans inf_le_right

variable (h : c.Fills S 1 δ V N A F) (div : ∀ b, c.Divisible S a ⊤ N E F (ξ b)) (o : On S E) (small : 4 ^ a * exc E A ≤ exc N A)
include h div o small

theorem exists_word (j : ℕ) (l : a * j + j ≤ c.n) : ∃ (S' V' N' A' Θ : _) (W : ℕ → Ω.Sub Unit), c.Fills S' j (j * δ) V' N' A' Θ ∧ sys N' A' = sys N A ^ j ∧
    (∀ m, On S' (W m)) ∧ (∀ m, 4 ^ m * exc (W m) A' ≤ 8 ^ j * exc N' A') ∧ (Θ (a * j)).image (c.T (a * j)) ≤ c.narrow N' W (a * j + j) := by
  induction j with
  | zero =>
    refine ⟨∅, ⊤, ⊤, ⊥, fun _ => 1, fun m => if m = 0 then ⊤ else ⊥, by simpa using Fills.one, rfl, fun m => by cases m <;> simp,
      fun m => by cases m <;> simp, ?_⟩
    rw [image_one]; exact le_core (c.const_T _) (by simp)
  | succ j ih =>
  obtain ⟨S', V', N', A', Θ, W, f, e, w, bound, nar⟩ := ih (by grind)
  obtain ⟨g, r, d⟩ := exists_copy c.countable h.countable f.countable h.sites.1
  have h' := h.copy r; have o' := On.image o g
  have ⟨_, _, n, oa⟩ := f.sites; have ⟨s, _, n', oa'⟩ := h'.sites
  refine ⟨_, _, _, _, _, fun m => W (m - 1) ⊓ perm g N ⊔ W (m - (a + 1)) ⊓ perm g E, (show j * δ + δ = (j + 1 : ℕ) * δ by simp [add_mul]) ▸ f.mul h' d,
    ?_, fun m => by sites [w (m - 1), w (m - (a + 1))], fun m => ?_, ?_⟩
  · rw [← sys_mul_of_disjoint d n oa n' oa', sys_perm, e, pow_succ]
  · exact words_le w n oa (On.compl n' d) (On.compl oa' d) (On.compl o' d) bound (by simpa only [Emb.excess_hom_eq] using small) m
  · have := narrow_succ scalar spans (i := a * j) f.form h'.form (fun b => by simpa using (div b).copy (scalar b) r) s (by sites)
      (fun m => by sites [w m]) n' o' (by linarith) nar
    simpa only [mul_add_one, ← add_assoc] using this

theorem into_pow_of_letter (z : 0 < exc N A) (a0 : 0 < a) (j : ℕ) (l : a * j + j ≤ c.n) :
    Into k (2 * (j * δ + 2⁻¹ ^ j)) (sys (c.T (a * j)) (c.K (a * j))) (sys (c.T (2 * j)) (c.K (2 * j)) * sys N A ^ j) := by
  obtain ⟨S', V', N', A', Θ, W, f, e, w, bound, nar⟩ := exists_word scalar spans h div o small j l
  have ⟨s, _, n, oa⟩ := f.sites; have := w (2 * j); have := c.on_T (2 * j); have := c.on_K (2 * j)
  obtain ⟨d, hd⟩ : ∃ d, a * j + j = 2 * j + d := Nat.exists_eq_add_of_le (by nlinarith)
  have p : 0 < exc N' A' := by rw [← Sys.rank_sys, e, Sys.rank_pow, Sys.rank_sys]; positivity
  have e₁ : exc (c.T (a * j) ⊓ V') (c.K (a * j)) = c.ρ * exc N' A' := by
    simpa [f.rank] using c.excess_chain_eq_mul (i := a * j) (N := V') (A := ⊥) (by omega) (by sites) (by sites)
  have e₂ := c.excess_chain_eq_mul (i := 2 * j) (N := N') (A := A') (by omega) (by sites) (by sites)
  rw [← into_mul_const_left f.const_source (fun b => by simp [← f.rank, b, rk_bot] at p), ← sys_inf (c.on_T _) (c.on_K _) (by sites), ← e,
    sys_mul_of_disjoint s (c.on_T _) (c.on_K _) n oa]
  have st := c.form_steps ∅ (Class.top _) d
  refine into_of_lift (Z := c.K (2 * j + d) ⊔ A' ⊔ W (2 * j)) c.rich (f.form.const (a * j)) (st.const (2 * j)) const_core
    (k.inf (c.const_T _) f.const_target) (e₂ ▸ mul_pos c.pos p) (e₁.trans e₂.symm)
    ((image_mono _ inf_le_left).trans (nar.trans (hd ▸ narrow_le_sup (On.compl n s) (On.compl (w (2 * j)) s) (d := d) (by omega))))
    (core_le.trans (sup_le_sup_right le_sup_left _)) ?_ (le_sup_of_le_left (st.image_sup_le (by omega) (by sites) inf_le_right)) ?_
  · exact le_sup_of_le_left (le_sup_of_le_left (image_le_iff.2 fun _ m => mem_preimage.2 (hd ▸ f.form.mem_K l m.2 trivial)))
  have big := f.onto l
  have le := ((image_mono _ (inf_le_inf_left _ (le_top (a := V')))).trans (f.form.image_le l le_rfl)).trans inf_le_left
  rw [excess_eq_add_excess_inf₂ (le_sup_left (a := _ ⊔ A') (b := W (2 * j)))] at big
  have := c.on_T (a * j + j); have := c.on_K (a * j + j)
  have lost : (Θ (a * j)).image (c.T (a * j) ⊓ V') ⊓ (c.K (a * j + j) ⊔ A' ⊔ W (2 * j)) ≤ c.T (a * j + j) ⊓ W (2 * j) ⊔ (c.K (a * j + j) ⊔ A') := by
    grw [le, inf_comm, sup_assoc, sup_inf_assoc_of_le _ (c.le _), Indep.sup_inf (by sites) (by sites), inf_comm (W _), ← sup_assoc, sup_comm, inf_le_left (a := A')]
  replace lost := (excess_le_of_le_sup₂ lost).trans_eq (c.excess_chain_eq_mul l (by sites) (by sites))
  have : exc (W (2 * j)) A' ≤ 2⁻¹ ^ j * exc N' A' := by
    refine le_of_mul_le_mul_left ((bound _).trans_eq ?_) (by positivity)
    rw [← mul_assoc, pow_mul, ← mul_pow]; norm_num
  rw [e₁, ← hd]; linarith [mul_le_mul_of_nonneg_left this c.pos.le]

end SteinbergRankThree.Correction.Chain
