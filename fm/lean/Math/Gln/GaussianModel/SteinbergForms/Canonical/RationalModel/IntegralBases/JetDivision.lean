import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.IntegralBases.RowKernel
import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.IntegralBases.BalancedLatticePurity
import Gln.GaussianModel.SteinbergRankThree.Adic.Douglas

noncomputable section
namespace SteinbergForms.Canonical.PairedFactors
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling
open Cover.Lengths (value)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)

variable {K : Lin} [Tensor K] [ValuedField K] {ι α : Type} [Fintype ι] [Fintype α] {U V : Set Site} {θ η ε μ : ℝ} {v w : Width}

theorem exists_onto (X : K.Sub ι) {M : K.Mod α} (i : M ≤ ball 0) (r : rk (span M) ≤ rk X) : ∃ f : K.Map ι α, f.act (lat X) = M ∧ f.act (ball 0) = M := by
  obtain ⟨a, -, m⟩ := exists_act_lat (A := span M) (M := M) (core_eq_bot i.within) rfl
  obtain ⟨e, i, k, l⟩ := exists_projector (span M)
  obtain ⟨f, j, rfl, s⟩ := exists_projector X
  obtain ⟨u, d, h⟩ := Filling.Limit.exists_retract i j (l.trans_le (lat_le_ball _)) (s.trans_le (lat_le_ball _)) (by rwa [k])
  have y : (a.comp d).act (ball 0) ≤ M := by rw [← h.left_down, act_comp, act_comp]; grw [h.down_le, l, m]
  have x : M ≤ (a.comp d).act (lat f.range) := by rw [← m, ← l, ← h.down_up, ← h.left_up, ← s]; simp only [act_comp]; grw [h.up_le]
  have z := act_mono (a.comp d) (lat_le_ball f.range)
  exact ⟨_, (z.trans y).antisymm x, y.antisymm (x.trans z)⟩

theorem exists_onto_off {X : K.Sub ι} {M : K.Mod α} (i : M ≤ ball 0) (r : rk (span M) ≤ rk X) (u : U.Countable) (a : On Uᶜ X := by sites) (b : Lies Uᶜ M := by sites) :
    ∃ f : K.Map ι α, On Uᶜ f.graph ∧ f.act (lat X) = M ∧ f.act (ball 0) ≤ ball 0 := by
  obtain ⟨f, x, y⟩ := exists_onto X i r
  obtain ⟨S, lS, cS, a⟩ := On.exists_countable a
  obtain ⟨T, lT, cT, b⟩ := Lies.exists_countable b
  obtain ⟨R, cR, o⟩ := exists_on f.graph
  obtain ⟨g, fix, d⟩ := exists_perm_disjoint (cS.union cT) cR u (by sites)
  exact ⟨(perm g).onMap f, by rw [← Hom.map_graph]; exact On.compl (On.image o g) d,
    by simpa [move_act, On.fixed (On.inl a) fix, Lies.fixed (Lies.inr b) fix] using congr(move g $x), by simpa [move_act] using (move g).mono (y.trans_le i)⟩

theorem exists_exact {f : K.Map ι α} {M N} (i : f.act (ball 0) ≤ ball 0) (j : M ≤ ball 0) (l : f.act (ball 0) ≤ M ⊔ N) :
    ∃ g : K.Map ι α, g.act (ball 0) ≤ M ∧ (f - g).act (ball 0) ≤ N := by
  obtain ⟨a, -, x⟩ := exists_onto (⊤ : K.Sub α) j (rk_mono le_top)
  obtain ⟨b, -, y⟩ := exists_onto (⊤ : K.Sub α) (inf_le_right (a := N)) (rk_mono le_top)
  obtain ⟨c, k, rfl⟩ := SteinbergRankThree.exists_comp_of_act_le (a := f) (b := a.copair b) <| by
    have k (m : Mat α _) : ((a.copair b).comp (.ofMat m)).act (ball 0) ≤ (a.copair b).act (ball 0) := by grw [act_comp, act_ofMat, map_ball_le]
    refine (le_inf l i).trans ?_
    rw [sup_inf_assoc_of_le _ j, ← x, ← y]; exact sup_le (by convert k .inl; ext; simp) (by convert k .inr; ext; simp)
  refine ⟨a.comp ((Lin.Map.ofMat .fst).comp c), by grw [act_comp, act_comp, k]; simp [x], ?_⟩
  grw [show _ - _ = b.comp ((Lin.Map.ofMat .snd).comp c) by ext; simp, act_comp, act_comp, k]; simp [y]

theorem exists_near (θ₀ : 0 < θ) (ε₀ : 0 < ε) : ∃ e > 0, ∀ {f : K.Map Unit ι} {M N}, f.act (ball 0) ≤ ball 0 → M ≤ ball 0 → dep θ (f.act (ball 0)) (M ⊔ N) ≤ e →
    ∀ {U : Set Site}, U.Countable → On Uᶜ f.graph → Lies Uᶜ M → Lies Uᶜ N →
      ∃ j : K.Map Unit ι, On Uᶜ j.graph ∧ j.act (ball 0) ≤ M ∧ dep θ ((f.comp (scalarMap ε) - j).act (ball 0)) N ≤ ε := by
  refine ⟨ε * ε / θ, by positivity, fun {f M N} i iM l U u of oM oN => ?_⟩
  obtain ⟨X, le, r⟩ := exists_summand (θ := θ) (f.submodulePreimage (ball θ ⊔ (M ⊔ N))) ε₀.le
  rw [← dep_act i le_rfl] at r
  rw [sup_eq_right.2 (act_le_iff.1 (le_sup_of_le_left (act_ball_le i θ))), ← act_le_iff, sup_left_comm] at le
  obtain ⟨π, idem, rfl, e⟩ := exists_projector X
  have s : (f.comp (scalarMap ε)).act (ball 0) ≤ ball 0 := by grw [act_comp, act_scalarMap, twist_le _ ε₀.le, i]
  have t : ((f.comp (scalarMap ε)).comp π).act (ball 0) ≤ ball 0 := by grw [act_comp, e, lat_le_ball, s]
  obtain ⟨j, a, b⟩ := exists_exact (N := ball θ ⊔ N) t iM (by rwa [act_comp, act_comp, e, act_scalarMap])
  have c : dep θ ((f.comp (scalarMap ε) - j).act (ball 0)) N ≤ ε := by
    have k : (1 - π).act (ball 0) ≤ ball 0 := (act_sub_le ..).trans (by simp [e])
    rw [show f.comp (scalarMap ε) - j = (f.comp (scalarMap ε)).comp (1 - π) + ((f.comp (scalarMap ε)).comp π - j) by simp [Lin.Map.comp_sub]]
    grw [dep_le_of_le ((act_add_le ..).trans (sup_le_sup_left b _)) (by grw [act_comp, k, s]), act_comp, dep_act_le (N := ⊥) s k (by simp), dep_le_rk θ₀.le k]
    have x : rk (span ((1 - π).act (ball 0))) ≤ rk π.ker := rk_mono (by simpa using Lin.Map.image_le_iff.2 fun x _ => by simpa [sub_eq_zero] using congr($idem.symm x))
    rw [excess_of_ge₂ le_top, rk_top, ← π.rk_ker_add_range, add_sub_cancel_right] at r
    grw [← x, l, le_div_iff₀ θ₀] at r; exact le_of_mul_le_mul_left (by linarith) ε₀
  obtain ⟨S, lS, cS, of⟩ := On.exists_countable (Class.HasMap.comp (P := On _) of (show On Uᶜ (scalarMap ε : K.Map Unit Unit).graph by simp))
  obtain ⟨T, lT, cT, oM⟩ := Lies.exists_countable oM
  obtain ⟨T', lT', cT', oN⟩ := Lies.exists_countable oN
  obtain ⟨R, cR, o⟩ := exists_on j.graph
  obtain ⟨g, fix, d⟩ := exists_perm_disjoint (cS.union (cT.union cT')) cR u (by sites)
  generalize f.comp (scalarMap ε) = f at of c ⊢
  have e : (perm g).onMap f = f := Lin.Map.graph_injective (by rw [← Hom.map_graph, On.fixed (On.inl of) fix])
  rw [← dep_move g, Lies.fixed (Lies.inr (Lies.inr oN)) fix] at c
  exact ⟨(perm g).onMap j, by rw [← Hom.map_graph]; exact On.compl (On.image o g) d,
    by simpa [move_act, Lies.fixed (Lies.inr (Lies.inl oM)) fix] using (move g).mono a, by simpa [move_act, e] using c⟩

theorem wide_pow (f : K.Map Unit ι) (M : K.Mod Unit) : (wide α f).act (M.pow α) = (f.act M).right α := by
  rw [wide, act_comp, ← act_right]; congr 1
  ext x; simp only [mem_act, mem_pow, mem_right]; exact ⟨by rintro ⟨v, h, rfl⟩; simpa using h, fun h => ⟨fun a => x (a, ()), h, by simp⟩⟩

theorem scalar_apply (x : α → K.M) (a) : scalarMap (K := K) ε (fun _ : Unit => x a) = fun _ => scalarMap (K := K) ε x a := by
  have h := Lin.Map.rel_graph.2 (Eq.refl (scalarMap (K := K) ε x))
  rw [← Lin.Map.rel_graph]; simp [scalarRel, Lin.Sub.Rel] at h ⊢; intro _; convert h a using 1; ext (_ | _) <;> rfl

theorem scalar_comm (f : K.Map ι α) (x) : f (scalarMap (K := K) ε x) = scalarMap (K := K) ε (f x) := by
  have := Lin.Map.mem_graph.1 ((image_scalarMap ε f.graph).le (Lin.Map.mem_image.2 ⟨Sum.elim x (f x), Lin.Map.mem_graph.2 rfl, rfl⟩))
  have e {α} [Fintype α] (x : α → K.M) a := (congrFun (scalar_apply (ε := ε) x a) ()).symm
  convert this using 2 <;> (try ext) <;> rw [e, e (Sum.elim x (f x))] <;> rfl

theorem near_wide {f j : K.Map Unit ι} {N} {M : K.Mod α} (θ₀ : 0 ≤ θ) (ε₀ : 0 ≤ ε) (i : f.act (ball 0) ≤ ball 0) (i' : j.act (ball 0) ≤ ball 0) (m : M ≤ ball 0)
    (h : dep θ ((f.comp (scalarMap ε) - j).act (ball 0)) N ≤ ε) : dep θ ((wide α j).act M) ((wide α f).act M ⊔ N.right α) ≤ Nat.card α * ε ∧
      dep θ ((wide α f).act M) ((wide α j).act M ⊔ N.right α) ≤ 2 * Nat.card α * ε := by
  have b : (wide α f).act (ball 0) ≤ ball 0 := by grw [wide_ball, i, ball_right]
  have e : wide α (f.comp (scalarMap ε) - j) = (wide α f).comp (scalarMap ε) - wide α j := by
    ext; simp [wide, scalar_apply]
  have k : dep θ ((wide α (f.comp (scalarMap ε) - j)).act M) (N.right α) ≤ Nat.card α * ε := by grw [m, wide_ball, dep_right, h]
  have x := act_sub_le ((wide α f).comp (scalarMap ε)) (wide α (f.comp (scalarMap ε) - j)) M
  have y := act_add_le (wide α j) (wide α (f.comp (scalarMap ε) - j)) M
  nth_rw 1 [e] at x y
  rw [sub_sub_cancel] at x; rw [add_sub_cancel] at y
  have up {P E : K.Mod (α × ι)} (i : P ≤ ball 0) : dep θ (P ⊔ E) (P ⊔ N.right α) ≤ dep θ E (N.right α) := by
    grw [dep_sup_le i, dep_zero le_sup_left, zero_add, ← le_sup_right]
  rw [act_comp, act_scalarMap] at x y
  refine ⟨by grw [x, twist_le M ε₀, up ((act_mono _ m).trans b), k], ?_⟩
  grw [dep_triangle θ₀ _ ((wide α f).act (twist ε M)), dep_act_le b m le_rfl, y, up (by grw [m, wide_ball, i', ball_right]), k, dep_eq m,
    len_le_mul_card ε₀ le_sup_right]
  linarith

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {X : Target Y} {σ : Scales} {t : Y.Pt → K.Map α Unit} {H : Y.Pt → K.Mod α} {M N : K.Mod α}
  {A : Y.Pt → K.Sub Unit} {W : K.Mod Unit}

namespace Reader
variable (r : Reader X) (p : 0 < θ)
include p

theorem dep_product (h : Weighs Y H N) (i : M ≤ ball 0) (a : ∀ y, Lies r.R.sitesᶜ (H y) := by sites) (o : Lies r.R.sitesᶜ M := by sites) :
    dep θ (M ⊡ lat r.J) (N.left _) = r.size * Y.gauss.mean fun y => dep θ M (H y) := by
  have q := r.on_Q; have := r.on_J; have := r.subset
  have : On Y.sites (Y.gauss.jets r.E) := (FilledFibreForms.Rep.jets Y.gauss r.E).on_space
  have e : M ⊡ lat r.J = (M ⊓ (sub r.pack.Q).pow α) ⊡ lat (Y.gauss.jets r.E) := by rw [product_lat, product_lat]; ext; simp [J, forall_and]; tauto
  rw [e, h.dep_const p _ (inf_le_of_left_le i) (by sites), Y.gauss.mean.congr fun y => dep_inf_pow q, Weight.const_mul, size]; ring

variable (h : Kernel σ U θ η v w t H N) (a : Fam Y V A) (cV : V.Countable) (d : Disjoint (r.R.sites ∪ U) V) (d' : Disjoint r.R.sites U) (rA : ∀ y, exc ⊤ (A y) = μ)
  (iW : W ≤ ball 0) (oW : Lies (r.R.sites ∪ U)ᶜ W) (rW : frk W ≤ μ) (gen : (Y.gauss.mean fun y => dep θ (ball 0) (W ⊔ sub (A y))) ≤ ε)
include h a cV d d' rA iW oW rW gen

theorem le_dep_smul {P} (i : P ≤ (lat r.J).right α) (o : Lies (r.R.sites ∪ U) P) :
    μ * dep θ P (N.left _) ≤ dep θ (W • P) ((N ⊔ (sub (value Y A)).pow α).left _) + r.size * (ε + μ * η) := by
  have := a.on; have := h.lies; have := h.lies'; have := r.on_J; have := r.subset
  have k := h.weighs.sup (a.reads.pow (ι := α)).weighs
  have j : W.pow α ≤ ball 0 := by grw [iW, ball_pow]
  have b : (lat r.J).right α ≤ ball 0 := by grw [lat_le_ball, ball_right]
  have μ₀ : 0 ≤ μ := rA Y.gauss.mean.nonempty.some ▸ exc_nonneg ..
  have x := r.dep_product p k j
  have y := r.dep_product p h.weighs le_rfl
  have z : (Y.gauss.mean fun y => μ * dep θ (ball 0) (H y)) ≤ Y.gauss.mean fun y => dep θ (W.pow α) (H y ⊔ (sub (A y)).pow α) +
      (dep θ (ball 0) (W ⊔ sub (A y)) + μ * PairedFactors.gap θ (H y) ((t y).submodulePreimage (ball θ))) := Y.gauss.mean.mono fun y => by
    grw [← rA y, ← dep_sup_pow p.le (a.on y), dep_split j j (_ ⊔ _), dep_row p.le (t y) (h.on y), rA, PairedFactors.gap]
    linear_combination μ * dep_nonneg θ (H y) ((t y).submodulePreimage (ball θ))
  simp (disch := fun_prop) only [Weight.map_add, Weight.const_mul] at z
  rw [ball_product, twist_zero, dep_split i (i.trans b) (N.left _)] at y
  rw [show W.pow α ⊡ lat r.J = W • (lat r.J).right α by rw [← lat_right, smul_lat, product_lat]; ext; simp; tauto] at x
  simp only [Lax.map_pow] at x
  replace x := x.ge.trans <| (dep_triangle p.le _ _ _).trans <| add_le_add (dep_smul_le (N := P ⊔ N.left _) iW b rW) <|
    dep_le_of_le (M' := W • P) (by rw [smul_sup_eq]; exact sup_le_sup_left ((smul_le_self iW).trans (le_sup_of_le_right (by gcongr; simp))) _)
      ((smul_le_self iW).trans (i.trans b))
  have := r.size_nonneg
  linear_combination x + μ * y + r.size * (z + gen + μ * h.near)

theorem dep_le_basis {P P'} (i : P ≤ W • (lat r.J).right α) (j : P' ≤ W • (lat r.J).right α) :
    dep θ P (P' ⊔ N.left _) ≤ dep θ P (P' ⊔ (N ⊔ (sub (value Y A)).pow α).left _) + r.size * (ε + μ * η) := by
  have := h.lies'; have := r.on_J; have := r.subset
  have b : (lat r.J).right α ≤ ball 0 := by grw [lat_le_ball, ball_right]
  have c := (smul_le_self iW).trans b
  have x := r.le_dep_smul p h a cV d d' rA iW oW rW gen le_rfl (by sites)
  have y := (dep_mono le_rfl (smul_le_self iW)).trans (dep_smul_le (θ := θ) (N := N.left _) iW b rW)
  have l : N.left (Fin (Y.dim r.E)) ≤ (N ⊔ (sub (value Y A)).pow α).left _ := by gcongr; simp
  have z := len_le_add_lost (sup_le i j) (sup_le_sup_left l (ball θ))
  have e Z : dep θ P (P' ⊔ Z) = dep θ (P ⊔ P') Z - dep θ P' Z := by
    rw [dep_split le_sup_right (j.trans c) Z, add_sub_cancel_right, dep_eq (i.trans c), dep_eq ((sup_le i j).trans c), len_sup_of_le (by order)]
  rw [← dep_eq c, ← dep_eq c, ← dep_eq ((sup_le i j).trans c), ← dep_eq ((sup_le i j).trans c)] at z
  rw [e, e]; linarith [dep_mono (θ := θ) (le_refl P') l]

end Reader
end SteinbergForms.Canonical.PairedFactors
