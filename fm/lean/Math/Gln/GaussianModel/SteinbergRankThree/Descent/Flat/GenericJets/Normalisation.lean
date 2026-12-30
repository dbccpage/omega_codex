import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Sheaves.ClassRelations
import Gln.GaussianModel.MaassForms.RichFields.Cancellation
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.RiemannTheorem.MapsFromRoofs

namespace SteinbergRankThree.Descent.Flat

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub
open Varieties.Printed.Sheaves (image_inf image_le_self)

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {M N J Q Y Z : Ω.Sub Unit} {f : Ω.Map Unit Unit} {ε Λ : ℝ} {ι κ : Type} [Finite ι] [Finite κ]

theorem hull_image_mul (c : k f.graph) (n : k N) (l : 0 ≤ Λ) {X : Sys Ω} (x : X.Over k ⊤) (Y) :
    (sys (f.image N) Y * X).hull k Λ = (sys N (f.preimage Y) * X).hull k Λ := by
  obtain ⟨S, P, B, ⟨g, w, y⟩, p, b, rfl⟩ := Cut.exists_apart X fun S => On S f.graph ∧ On S N ∧ On S Y
  have ex := Hodge.Riemann.excess_preimage₆ f
  have w' := Class.HasMap.image g w; have y' := Class.HasMap.preimage g y
  have im : f.image (N ⊓ P) = f.image N ⊓ P := (image_inf (On.indep_compl g p) (On.indep_compl w p)).antisymm' <|
    le_inf (by gcongr; simp) (le_trans (by gcongr; simp) (image_le_self (On.indep_compl g p)))
  have le : f.preimage Y ⊔ B ≤ f.preimage (Y ⊔ B) :=
    sup_le (by gcongr; simp) (Lin.Map.image_le_iff.1 ((image_le_self (On.indep_compl g b)).trans le_sup_right))
  have r : exc (N ⊓ P) (f.preimage (Y ⊔ B)) = exc (N ⊓ P) (f.preimage Y ⊔ B) := by
    rw [ex, im, excess_inf_sup_of_on_compl₂ w' y p b, excess_inf_sup_of_on_compl₂ w y' p b, ex]
  rw [sys_mul w' y p b, sys_mul w y' p b, Sys.hull_sys, Sys.hull_sys, ← r, ex, ← im,
    unnormalisedHull_congr (A := f.preimage Y ⊔ B) (A' := f.preimage (Y ⊔ B)) (k.inf n (Sys.over_sys.1 x).1) l
      (eq_of_le_of_rk_le (by gcongr) (by simp only [excess_eq_rank_sub_rank_inf₂] at r; linarith))]
  congr 1
  refine le_antisymm (le_rawHull fun K m => ?_) (le_rawHull fun K m => ?_)
  · grw [rawHull_le l (Class.HasMap.image c m), f.excess_image_le₄, ex]
  · grw [rawHull_le l (Class.HasMap.preimage c m), ex, ex, Lin.Map.image_le_iff.2 le_rfl]

theorem covers_of_relations (m : k M) (n : k N) (j : k J) (lo : M ≤ N) (hi : N ≤ M ⊔ J) (p : 0 < exc N Y) (h : exc J Y ≤ ε * exc N Y) :
    Sys.Covers k ε (sys M Y) (sys N Y) ∧ Sys.Covers k ε (sys N Y) (sys M Y) := by
  simp only [Sys.Covers, ← forall_and]
  intro X x Λ l
  have a : exc M Y * (sys M Y * X).hull k Λ ≤ exc N Y * (sys N Y * X).hull k Λ := by
    have := x.pos
    rw [Sys.excess_mul_hull_mul m x l, Sys.excess_mul_hull_mul n x l]; grw [Sys.unnormalizedHull_mul_mono l lo le_rfl]
  have b : exc N Y * (sys N Y * X).hull k Λ ≤ exc M Y * (sys M Y * X).hull k Λ + Λ * exc J Y := by
    rw [Sys.excess_mul_hull_mul m x l, Sys.excess_mul_hull_mul n x l, div_add' _ _ _ x.pos.ne', div_le_div_iff_of_pos_right x.pos]
    grw [Sys.unnormalizedHull_mul_mono l hi le_rfl]
    obtain ⟨S, P, B, ⟨w, o, y⟩, p, b, rfl⟩ := Cut.exists_apart X fun S => On S M ∧ On S J ∧ On S Y
    rw [sys_mul (Class.sup _ w o) y p b, sys_mul w y p b, Sys.raw_sys_eq_unnormalisedHull, Sys.raw_sys_eq_unnormalisedHull, Indep.sup_inf (On.indep_compl w p) (On.indep_compl o p)]
    grw [unnormalisedHull_sup_le l, unnormalisedHull_le_mul (k.inf j (Sys.over_sys.1 x).1) l, excess_inf_sup_of_on_compl₂ o y p b, Sys.rank_sys, mul_assoc]
  have r : exc N Y ≤ exc M Y + exc J Y := by grw [hi, excess_sup_le₂]
  have le := Sys.hull_le (X := sys M Y * X) (Sys.source_mem_mul (by simpa) x.source) l
  constructor <;> refine le_of_mul_le_mul_left ?_ p <;>
    nlinarith [excess_mono₃ lo (le_refl Y), Sys.hull_nonneg (X := sys M Y * X) (k := k) l]

theorem image_pow_le {f : Ω.Map ι κ} (i : Indep f.graph M) : f.image (M.pow ι) ≤ M.pow κ := by
  refine Lin.Map.image_le_iff.2 fun x m => ?_
  obtain ⟨z, ⟨g, p⟩, rfl⟩ := (map_inf_pow (f := .fst) i).ge ⟨⟨Sum.elim x (f x), Lin.Map.mem_graph.2 rfl, by simp⟩, m⟩
  have := fun j => mem_pow.1 p (.inr j)
  have g := Lin.Map.mem_graph.1 g
  simp_all [Function.comp_def, mem_pow]

variable [Complete Ω] (r : k.Rich)

variable (k) in
structure Normal (M Y Z Q : Ω.Sub Unit) (φ : Ω.Map Unit Unit) : Prop where
  const : k Q
  map : k φ.graph
  indep : Indep Z Q
  rk_eq : rk Q = rk M
  image : φ.image Q = M
  kernel : Z ⊓ Q = φ.preimage Y ⊓ Q

omit [Complete Ω] in
theorem rk_inf_preimage (e : rk Q = rk M) (i : f.image Q = M) (X) : rk (Q ⊓ f.preimage X) = rk (M ⊓ X) := by
  simpa [excess_eq_rank_sub_rank_inf₂, e, i] using Hodge.Riemann.excess_preimage₆ f Q X

include r

theorem Normal.hull_eq (h : Normal k M Y Z Q f) (ne : Q ≠ ⊥) (l : 0 ≤ Λ) {X : Sys Ω} (x : X.Over k ⊤) :
    (sys ⊤ Z * X).hull k Λ = (sys M Y * X).hull k Λ := by
  obtain ⟨S, z, q⟩ := h.indep
  have e : sys ⊤ Z * sys Q ⊥ = sys Q Z := by simpa using sys_mul (Class.top _) z q (Class.bot _)
  rw [← h.image, hull_image_mul h.map h.const l x, Sys.hull_mul_congr (A' := Z) h.const x.source l (by rw [inf_comm, ← h.kernel, inf_comm]), ← e,
    mul_right_comm, Sys.hull_mul_const (Y := sys Q ⊥) r (Sys.source_mem_mul (by simp) x.source) (by simpa [h.const] using rk_strictMono ne.bot_lt) l]

theorem exists_normal (le : k ≤ F) (m : k M) (y : F Y) :
    ∃ Z, F Z ∧ ∀ A : Set Site, A.Countable → ∃ Q φ, On Aᶜ Q ∧ Normal k M Y Z Q φ := by
  obtain rfl | ne := eq_bot_or_bot_lt M
  · exact ⟨⊥, by simp, fun A _ => ⟨⊥, 0, by simp, by simp, Class.HasMap.zero, by simp, rfl, by simp, by simp⟩⟩
  obtain ⟨S, s, om, oy⟩ := Sys.exists_sites M Y
  obtain ⟨c, kc, -⟩ := r.exists_cancel (by simp) m ne s (by simp) om s
  refine ⟨c.down Y, (kc.mono le).down (by simp) y, fun A a => ?_⟩
  have all := a.union (s.union c.countable)
  obtain ⟨P, scale, kp, T, t, d, p⟩ := r.ample.exists_scale all
  have rq : rk (P (rk M)) = rk M := scale.rk_eq (rk_nonneg _) (by simpa using rk_mono (le_top (a := M)))
  replace p := p (rk M); replace kp := kp (rk M)
  generalize P (rk M) = Q at rq p kp
  have oq := c.on_Q; have oψ := c.on_ψ; have dc := c.disjoint; have oz := c.on_down oy
  obtain ⟨χ, kχ, -, inj⟩ := r.exists_general_map (κ := Unit) (Y := fun _ : Unit => (c.Q ⊓ Q).pow (Fin c.n))
    (fun _ => le_baseConstantPart (k.pow (k.inf kc.2 kp))) k.top
  obtain ⟨g, fix, off⟩ := exists_perm_off s (X := (c.Q ⊓ Q).pow (Fin c.n)) (by sites) χ.graph
  have one : rk ((c.Q ⊓ Q).pow (Fin c.n)) = 1 := by
    simpa [Indep.rk_inf (show Indep c.Q Q by sites), rq, mul_assoc] using c.scale
  obtain ⟨χ, kχ, oχ, inj⟩ : ∃ χ : Ω.Map (Fin c.n) Unit, k χ.graph ∧ On Sᶜ χ.graph ∧ (c.Q ⊓ Q).pow (Fin c.n) ⊓ χ.ker = ⊥ := by
    have graph : perm g χ.graph = ((perm g).onMap χ).graph := .symm (PHom.graph_onMap _ trivial)
    refine ⟨(perm g).onMap χ, by rw [← graph]; apply k.perm_mem; exact kχ, graph ▸ off, ?_⟩
    have : rk (perm g (χ.image ((c.Q ⊓ Q).pow (Fin c.n)))) = 1 := by rw [(perm g).rk_eq, inj (), one]; simp
    rw [(perm g).map_image, fix, Lin.Map.rk_image, excess_eq_rank_sub_rank_inf₂, one] at this
    simpa using this
  have range : c.ψ.range = (M ⊓ c.Q).pow _ := by simpa using c.range
  have mem (x) : c.ψ x ∈ M.pow _ ⊓ c.Q.pow _ := by rw [← pow_inf, ← range]; simp
  have ker : Q ⊓ (χ.comp c.ψ).ker = ⊥ := le_bot_iff.1 fun x ⟨q, z⟩ => c.injective.le <| by
    simpa using inj.le ⟨by rw [pow_inf]; exact ⟨(mem x).2, image_pow_le (f := c.ψ) (M := Q) (by sites) (by simpa using ⟨x, q, rfl⟩)⟩,
      show c.ψ x ∈ χ.ker by simpa using z⟩
  have im : (χ.comp c.ψ).image Q = M := eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 fun x _ => by
    simpa using image_pow_le (f := χ) (M := M) (by sites) (Lin.Map.mem_image.2 ⟨_, (mem x).1, rfl⟩)) 
    (by rw [Lin.Map.rk_image, excess_eq_rank_sub_rank_inf₂, ker, rq]; simp)
  have i : Indep (c.down Y) Q := by sites
  refine ⟨Q, χ.comp c.ψ, by sites, kp, Class.HasMap.comp kχ kc.1, i, rq, im, eq_of_le_of_rk_le (inf_le_inf_right _ fun x z => ?_) ?_⟩
  · simpa using image_pow_le (f := χ) (M := Y) (by sites) (Lin.Map.mem_image.2 ⟨c.ψ x, mem_pow.2 (by simpa using c.mem_down.1 z), rfl⟩)
  · rw [inf_comm, rk_inf_preimage rq im, i.rk_inf, c.rk_down (c.off_new oy), rq]
    simp [ne.ne', inf_comm]

end SteinbergRankThree.Descent.Flat
