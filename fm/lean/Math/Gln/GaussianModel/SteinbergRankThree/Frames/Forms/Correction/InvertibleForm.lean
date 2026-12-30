import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Correction.FormPowers
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Correction.HallCondition
import Gln.GaussianModel.MaassForms.RichFields.Hall

noncomputable section

namespace SteinbergRankThree.Correction.Chain
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Lin.Map Maass Including
open Surface.Var (steps)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} (c : Chain k) {S : Set Site} {U U' L L' N A J G H : Ω.Sub Unit}
  {Λ : ℕ → Ω.Map Unit Unit} {f : Ω.Map Unit Unit} {i t : ℕ} {r δ η : ℝ}

variable {c} in
theorem Form.excess_image_zero_le_excess_image (h : c.Form S 1 ⊤ N Λ) (u : On c.Rᶜ U) (n : On c.Rᶜ N) (a : On c.Rᶜ A) (l : i < c.n) :
    exc ((Λ 0).image (c.T 0 ⊓ U)) (c.K 1 ⊔ A) ≤ exc ((Λ i).image (c.T i ⊓ U)) (c.K (i + 1) ⊔ A) := by
  have e {i} (l : i < c.n) := excess_sup_eq_sub_of_le ((image_mono _ (inf_le_inf_left _ (le_top (a := U)))).trans (h.image_le l le_rfl)) (c.K (i + 1) ⊔ A)
  induction i with
  | zero => rfl
  | succ i ih =>
  have l' : i < c.n := by omega
  suffices exc (c.T (i + 1 + 1) ⊓ N) ((Λ (i + 1)).image (c.T (i + 1) ⊓ U) ⊔ (c.K (i + 1 + 1) ⊔ A)) ≤
      exc (c.T (i + 1) ⊓ N) ((Λ i).image (c.T i ⊓ U) ⊔ (c.K (i + 1) ⊔ A)) by linarith [ih l', e l, e l', c.excess_chain_eq_mul l n a, c.excess_chain_eq_mul l' n a]
  have := c.on_T (i + 1); have := c.on_K (i + 1 + 1); have := c.on_sites c.scalar_q (i + 1)
  refine (excess_le_of_le_sup₂ ?_).trans ((excess_mono₃ le_rfl ?_).trans (excess_image_le₄ (c.q (i + 1)) ..))
  · grw [c.onto l, Indep.sup_inf (by sites) (by sites), image_inf (Q := N) (by sites) (by sites)]; order
  rw [image_sup, ← h.image_comm c.scalar_q l inf_le_left le_top]
  exact sup_le_sup (image_mono _ ((c.form_scalar (S := ∅) c.scalar_q u).image_le l' le_rfl))
    ((c.form_scalar (S := ∅) c.scalar_q (by sites)).image_sup_le l (by sites) le_rfl)

theorem exists_section (l : i ≤ c.n) (n : k N) (o : On c.Rᶜ N) (j : old k J) (lo : 0 ≤ r) (hi : r ≤ rk N) (p : 0 < η)
    (h : ∀ X ≤ c.T i, On c.R X → r * exc X (c.K i) ≤ exc (X ⊓ N) J + δ) :
    ∃ G ≤ N, k G ∧ On c.Rᶜ G ∧ rk G = r ∧ r * c.ρ ≤ exc (c.T i ⊓ G) J + δ + η := by
  obtain ⟨S₁, d₁, c₁, o₁⟩ := On.exists_countable o
  obtain ⟨S₂, c₂, d₂, o₂⟩ := exists_on_union c.R J
  obtain ⟨Q, G, P, g, rfl, d, hall, near⟩ := exists_isHall (J := fun _ : Unit => J) (ε := η / 2) c.rich (c₁.union c₂) c.countable n (On.inl o₁) lo hi
    (by positivity) fun _ => j
  obtain ⟨-, J', m, near⟩ := near ()
  refine ⟨G, hall.le, g, by sites [hall.on_sites], rfl, ?_⟩
  have a := hall.near (X := c.T i) (by sites [c.on_T i]) m J
  have b := h _ hallSub_le (hallSub_on (r := rk G) (J := J) hall.on_base (c.on_T i) (by sites))
  have e := excess_triangle₄ (c.T i) (hallSub (S₁ ∪ S₂) N (rk G) (c.T i) J) (c.K i)
  rw [c.rank l, excess_of_ge₂ hallSub_le] at e
  simp only [hallRank, pow_unit] at a
  have one : rk (c.T i) ≤ 1 := by simpa using rk_mono (le_top (a := c.T i))
  linarith [mul_le_mul_of_nonneg_left e lo, mul_le_mul_of_nonneg_left one p.le]

theorem exists_sum (g : k G) (h : k H) (og : On c.Rᶜ G) (oh : On c.Rᶜ H) (l : rk G + rk H ≤ 1) :
    ∃ (V : Ω.Sub Unit) (σ : Ω.Map Unit (Unit ⊕ Unit)), k V ∧ k σ.graph ∧ On c.Rᶜ V ∧ On c.Rᶜ σ.graph ∧ rk V = rk G + rk H ∧
      σ.range = G.prod H ∧ σ.image V = G.prod H := by
  obtain ⟨E, e, -, r, -⟩ := c.rich.exists_general (Y := fun _ : Unit => (⊥ : Ω.Sub Unit)) (N := ⊤) (t := 1 - (rk G + rk H)) (by simp) (by simp) (by linarith)
    (by simp [add_nonneg])
  obtain ⟨σ, s, -, im⟩ := c.rich.exists_map e (k.toClass.prod g h) (by simp [r])
  obtain ⟨π, fix, o⟩ := exists_perm_off c.countable (X := G.prod H) (by sites) σ.graph
  replace s := k.perm_mem π s
  replace im := (congrArg (perm π ·) im).trans fix
  simp only [Hom.map_graph, Hom.map_image, show perm π (⊤ : Ω.Sub Unit) = ⊤ by simp] at s o im
  generalize (perm π).onMap σ = σ at *
  obtain ⟨V, v, ov, i⟩ := c.rich.exists_isCompl_off (X := σ.preimage ⊥) (le_baseConstantPart (Class.HasMap.preimage s (by simp))) c.countable (by sites)
  have e : σ.image V = G.prod H := by rw [← im, ← i.sup_eq_top, image_sup, image_preimage]; simp
  refine ⟨V, σ, v, s, ov, o, ?_, im, e⟩
  simpa [e, i.symm.inf_eq_bot, rk_bot] using (σ.rk_exact V).symm

namespace Invertible
variable {c} (h : c.Invertible S U U' L L' Λ) (m : c.Commutes S U Λ) (u : k U) (n : k N) (l' : old k L') (a : old k A) (cf : k f.graph)
  (o : On S N ∧ On S A ∧ On S f.graph) (le : f.image L ≤ N) (onto : N ≤ f.image L ⊔ A) (rank : exc L L' = exc N A) (z : 0 < exc N A)
  (t0 : 0 < t) (long : t ^ 2 < c.n)
include h m u n l' a cf o le onto rank z t0 long

theorem exists_columns : ∃ G ≤ U, ∃ H ≤ N, k G ∧ k H ∧ On c.Rᶜ G ∧ On c.Rᶜ H ∧ rk G + rk H = exc N A ∧ rk H = exc (f.image L') A ∧
    (1 - 5 / t) * (c.ρ * exc N A) ≤ exc (f.image ((Λ 0).image (c.T 0 ⊓ G)) ⊔ c.T 1 ⊓ H) (c.K 1 ⊔ A) := by
  have ⟨_, _, _, _, _⟩ := h.sites; have ⟨_, _, _⟩ := o; have := c.on_K 1
  have p : 0 < c.ρ * exc N A / t := by have := c.pos; positivity
  have small := (f.image_mono h.le_target).trans le
  have e : exc L (f.preimage (f.image L' ⊔ A)) = exc N A - exc (f.image L') A := by
    rw [← Including.excess_image_eq_excess_preimage₄, ← excess_sup_eq_sub_of_le small]
    exact (excess_mono₃ le le_rfl).antisymm (excess_le_of_le_sup₂ (onto.trans (sup_le_sup_left le_sup_right _)))
  have cΛ : (old k).HasMap (Λ 0) := le_baseConstantPart (h.form.const 0)
  have cf' : (old k).HasMap f := le_baseConstantPart cf
  obtain ⟨G, lg, g, og, rg, big⟩ := c.exists_section (i := 0) (by simp) u (by sites)
    (cΛ.preimage (Class.sup _ (c.kernelCondition₂ 1) (cf'.preimage (Class.sup _ (cf'.image l') a)))) (exc_nonneg L (f.preimage (f.image L' ⊔ A)))
    ((excess_mono₃ le_rfl (image_le_iff.1 le_sup_left)).trans (h.rank.ge.trans (excess_le_rk₂ ..))) p (δ := c.ρ * exc N A / t) fun X x _ => by
      rw [← Including.excess_image_eq_excess_preimage₄ (Λ 0), ← rank]; exact h.hall_condition_le_excess m (by sites) (image_le_iff.1 le_sup_left) (rank ▸ z) t0 long x (by sites)
  rw [← Including.excess_image_eq_excess_preimage₄ (Λ 0), e, sup_comm, ← preimage_sup (by sites) (by sites), ← Including.excess_image_eq_excess_preimage₄] at big
  have ci : k (f.image ((Λ 0).image (c.T 0 ⊓ G))) := Class.HasMap.image cf (Class.HasMap.image (h.form.const 0) (k.inf (c.const_T 0) g))
  have up : exc (f.image ((Λ 0).image (c.T 0 ⊓ G))) (c.K 1 ⊔ A) ≤ c.ρ * rk G := by
    rw [← c.rank (Nat.zero_le _), ← isProduct_inf.excess_tensor_eq (by sites [c.on_T 0]) (by sites [c.on_K 0]), Including.excess_image_eq_excess_preimage₄, Including.excess_image_eq_excess_preimage₄]
    exact excess_mono₃ le_rfl fun _ m => by
      simpa using (le_sup_left : c.K 1 ≤ _ ⊔ A) (apply_mem (f := f) (by sites) (h.form.mem_K (i := 0) (by omega) m.1 (lg m.2)))
  refine ⟨G, lg, ?_⟩
  generalize f.image ((Λ 0).image (c.T 0 ⊓ G)) = I at *
  rw [e] at rg; rw [rg] at up
  obtain ⟨H, lh, ch, oh, rh, fill⟩ := c.exists_section (i := 1) (by omega) n (by sites) (Class.sup _ (le_baseConstantPart ci) (Class.sup _ (c.kernelCondition₂ 1) a))
    (exc_nonneg (f.image L') A) ((excess_le_rk₂ ..).trans (rk_mono small)) p (δ := 2 * (c.ρ * exc N A / t)) fun X _ x => by
      have e := excess_sup_eq_add₇ I (X ⊓ f.image L') (c.K 1 ⊔ A)
      rw [sup_comm, excess_sup_eq_add₇, excess_inf_sup_of_on_compl₂ x (c.on_K 1) (by sites) (by sites)] at e
      have : exc I (f.image L' ⊔ A ⊔ c.K 1) ≤ exc I (X ⊓ f.image L' ⊔ (c.K 1 ⊔ A)) := excess_mono₃ le_rfl (by order)
      linarith [excess_mono₃ (inf_le_inf_left X small) (le_refl (I ⊔ (c.K 1 ⊔ A)))]
  refine ⟨H, lh, g, ch, og, oh, by linarith, rh, ?_⟩
  have : exc I (f.image L' ⊔ A ⊔ c.K 1) ≤ exc I (c.K 1 ⊔ A) := excess_mono₃ le_rfl (by order)
  rw [excess_sup_eq_add₇]; linear_combination big + fill + this

theorem exists_letter : ∃ S' V E F, c.Fills S' 1 (5 / t) V N A F ∧ On S' E ∧ exc E A ≤ 2 * exc (f.image L') A ∧
    ∀ {a x}, c.Scalar a x → c.Divisible S a U L L' Λ x → c.Divisible S' a ⊤ N E F x := by
  obtain ⟨G, lg, H, lh, g, ch, og, oh, r, rh, big⟩ := h.exists_columns m u n l' a cf o le onto rank z t0 long
  obtain ⟨V, σ, v, s, ov, os, rv, ran, im⟩ := c.exists_sum g ch og oh (r ▸ (excess_le_rk₂ ..).trans (by simpa using rk_mono (le_top (a := N))))
  obtain ⟨σ₁, σ₂, s₁, s₂, o₁, o₂, e⟩ : ∃ σ₁ σ₂ : Ω.Map Unit Unit, k σ₁.graph ∧ k σ₂.graph ∧ On c.Rᶜ σ₁.graph ∧ On c.Rᶜ σ₂.graph ∧ σ = σ₁.pair σ₂ :=
    ⟨(ofMat .fst).comp σ, (ofMat .snd).comp σ, Class.HasMap.comp (.ofMat _) s, Class.HasMap.comp (.ofMat _) s, Class.HasMap.comp (.ofMat _) os,
      Class.HasMap.comp (.ofMat _) os, by ext _ (_ | _) <;> simp⟩
  have mem y : σ₁ y ∈ G ∧ σ₂ y ∈ H := by simpa [e] using ran.le (mem_image.2 ⟨y, trivial, rfl⟩)
  have lift {x y} (p : x ∈ G) (q : y ∈ H) : ∃ z ∈ V, σ₁ z = x ∧ σ₂ z = y := by
    simpa [e, Sum.elim_eq_iff] using im.ge (x := Sum.elim x y) (by simp [p, q])
  have ⟨_, _, _, _, _⟩ := h.sites; have ⟨_, _, _⟩ := o
  obtain ⟨S₁, _, c₁, w⟩ := On.exists_countable_family (S := c.Rᶜ) (X := ![V, H]) (by simp [Fin.forall_fin_succ, ov, oh])
  obtain ⟨S₂, _, c₂, w'⟩ := On.exists_countable_family (S := c.Rᶜ) (X := ![σ₁.graph, σ₂.graph]) (by simp [Fin.forall_fin_succ, o₁, o₂])
  have : On S₁ V := w 0; have : On S₁ H := w 1; have : On S₂ σ₁.graph := w' 0; have : On S₂ σ₂.graph := w' 1
  clear w w'
  have f₁ := c.form_const (S := S ∪ S₁ ∪ S₂) (U := ⊤) (N := U) s₁ (by sites) (by sites) (image_le_iff.2 fun y _ => mem_preimage.2 (lg (mem y).1))
  have f₂ := c.form_const (S := S ∪ S₁ ∪ S₂) (U := ⊤) (N := N) s₂ (by sites) (by sites) (image_le_iff.2 fun y _ => mem_preimage.2 (lh (mem y).2))
  have conj {M} (m : c.Form S 1 U L M) : c.Form (S ∪ S₁ ∪ S₂) 1 ⊤ N fun i => f * (M i * σ₁) :=
    (f₁.comp (m.mono (by sites) le_rfl le_rfl)).comp (c.form_const cf (by sites) (by sites) le)
  let F i := f * (Λ i * σ₁) + c.q i * σ₂
  have form : c.Form (S ∪ S₁ ∪ S₂) 1 ⊤ N F := (conj h.form).add (f₂.comp (c.form_scalar c.scalar_q (by sites)))
  refine ⟨_, V, f.image L' ⊔ H, F, ⟨form, (h.countable.union c₁).union c₂, ⟨by sites, by sites, by sites, by sites⟩, v, n, rv.trans r,
    fun {i} l => le_trans ?_ (form.excess_image_zero_le_excess_image ov (by sites) (by sites) l)⟩, by sites, by linarith [excess_sup_le₂ (f.image L') H A, excess_le_rk₂ H A],
    fun {a x} s ⟨M, m, div⟩ => ⟨_, conj m, fun i l => image_le_iff.2 fun y ⟨p, _⟩ => mem_preimage.2 ?_⟩⟩
  · have key {τ τ' : Ω.Map Unit Unit} {B} (_ : On c.Rᶜ τ.graph) (_ : On c.Rᶜ τ'.graph) (l : ∀ y ∈ B, ∃ z ∈ V, τ z = y ∧ τ' z = 0) {φ : Ω.Map Unit Unit}
        (e : ∀ z, τ' z = 0 → F 0 z = φ (τ z)) : φ.image (c.T 0 ⊓ B) ≤ (F 0).image (c.T 0 ⊓ V) := image_le_iff.2 fun y m => by
      have := c.on_T 0
      obtain ⟨z, p, q, r⟩ := l y m.2
      obtain ⟨z, n, rfl⟩ := mem_image.1 ((image_inf (f := τ) (X := V ⊓ τ'.preimage ⊥) (Q := c.T 0) (by sites) (by sites)).ge
        ⟨mem_image.2 ⟨z, by simp [p, r], q⟩, m.1⟩)
      exact mem_preimage.2 (mem_image.2 ⟨z, ⟨n.2, n.1.1⟩, e z (by simpa using n.1.2)⟩)
    refine big.trans (excess_le_of_le_sup₂ (sup_le (le_sup_of_le_left ?_) ?_))
    · rw [← image_comp]; exact key o₁ o₂ (fun _ m => lift m (zero_mem _)) fun z e => by simp [F, e]
    have := c.on_T 0; have := c.on_K 1; have := c.on_sites c.scalar_q 0
    grw [c.onto (i := 0) (by omega), Indep.sup_inf (by sites) (by sites), ← image_inf (by sites) (by sites)]
    exact sup_le_sup (key o₂ o₁ (fun _ m => by simpa only [and_comm (b := σ₁ _ = 0)] using lift (zero_mem _) m) fun z e => by simp [F, e])
      (inf_le_left.trans le_sup_left)
  have d := mem_preimage.1 (image_le_iff.1 (div i l) (x := σ₁ y) ⟨f₁.mem_T (i := i) (by omega) p trivial, lg (mem y).1⟩)
  have l : c.K (i + a + 1) ⊔ L' ≤ f.preimage (c.K (i + a + 1) ⊔ f.image L') := by
    rw [← image_le_iff, image_sup]; exact sup_le_sup_right (image_le_iff.2 (le_preimage (by sites [c.on_K (i + a + 1)]))) _
  rw [← sup_assoc]
  refine Lin.Sub.mem_sup.2 ⟨_, mem_preimage.1 (l d), _, apply_mem (On.indep_compl (c.on_sites c.scalar_q (i + a)) oh) (mem (x i y)).2, ?_⟩
  have : Indep f.graph (steps c.q (i + 1) a).graph := by sites [(c.form_steps ∅ (Class.top _) a).on_sites (i + 1)]
  simp [F, f₁.comm s (by omega) p trivial, sub_add_eq_add_sub, apply_comm this]

end Invertible
end SteinbergRankThree.Correction.Chain
