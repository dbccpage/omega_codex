import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.Defs
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Generators
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology
open scoped ENNReal

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {θ : ℝ}

section
variable {W X Y Z : K.Mod ι}

def fullLen (Y Z : K.Mod ι) : ℝ≥0∞ := ⨆ θ > 0, .ofReal (len Y (Z ⊔ twist θ Y))

theorem le_fullLen (Y Z : K.Mod ι) (h : 0 < θ) : .ofReal (len Y (Z ⊔ twist θ Y)) ≤ fullLen Y Z := le_iSup₂_of_le θ h le_rfl

theorem fullLen_anti (Y : K.Mod ι) (l : Z ≤ W) : fullLen Y W ≤ fullLen Y Z :=
  iSup₂_mono fun _ _ => ENNReal.ofReal_le_ofReal (len_mono_right _ (sup_le_sup_right l _))

theorem fullLen_mono (Z : K.Mod ι) (l : X ≤ Y) (b : Y ≤ ball 0) : fullLen X Z ≤ fullLen Y Z :=
  iSup₂_mono fun _ p => ENNReal.ofReal_le_ofReal (len_sup_twist_mono l le_rfl p.le)

theorem fullLen_sup (Y Z : K.Mod ι) : fullLen (Y ⊔ Z) Z = fullLen Y Z := biSup_congr fun _ p => by rw [len_sup_sup_twist _ _ p.le]

theorem fullLen_inf (Y Z : K.Mod ι) : fullLen Y (Z ⊓ Y) = fullLen Y Z := biSup_congr fun _ p => by rw [len_inf_sup_twist _ _ p.le]

theorem fullLen_map (f : Mat ι κ) (Y : K.Mod ι) (Z : K.Mod κ) : fullLen (Y.map f) Z = fullLen Y (Z.comap f) := by
  simp only [fullLen, len_map_sup_twist]

theorem fullLen_triangle (Z : K.Mod ι) (l : X ≤ Y) : fullLen Y Z ≤ fullLen Y X + fullLen X Z := iSup₂_le fun θ p => by
  refine le_trans (le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le) (add_le_add (le_fullLen Y X p) (le_fullLen X Z p))
  rw [len_eq_of_le_left l (Z ⊔ twist θ Y)]
  exact add_le_add (len_mono_right _ (sup_le_sup_left le_sup_right _)) (len_mono_right _ (by gcongr))

theorem fullLen_add (l : Z ≤ X) (l' : X ≤ Y) (b : Y ≤ ball 0) : fullLen Y X + fullLen X Z = fullLen Y Z := by
  refine (fullLen_triangle Z l').antisymm' (ENNReal.biSup_add_biSup_le' ⟨1, one_pos⟩ ⟨1, one_pos⟩ fun s p t q => ?_)
  have m : X ⊔ twist s Y ≤ Y := sup_le l' (twist_le _ p.le)
  have := m.trans b
  refine le_trans ?_ (le_fullLen Y Z (add_pos q p))
  rw [← ENNReal.ofReal_add (len_nonneg ..) (len_nonneg ..)]; refine ENNReal.ofReal_le_ofReal ?_
  have k : Z ⊔ twist (t + s) Y ≤ Z ⊔ twist t (X ⊔ twist s Y) := by rw [← twist_twist]; gcongr; exact le_sup_right
  have a := len_add (sup_le (l.trans le_sup_left) (twist_le _ q.le)) m ⟨t + s, le_sup_right.trans k⟩
  have c := len_sup_twist_mono (le_sup_left : X ≤ X ⊔ twist s Y) (le_refl Z) q.le ⟨0, by rw [twist_zero]; exact this.trans le_sup_right⟩
  linarith [len_mono_right Y k]

theorem le_of_fullLen (h : fullLen Y Z = 0) (b : Y ≤ ball 0) : Y ≤ Z :=
  nakayama (t := 1) (le_of_len (by within) (by simpa [h] using le_fullLen Y Z one_pos)) one_pos

end

theorem fullLen_lat {f : Mat ι κ} {X : K.Sub ι} {B : K.Sub κ} (l : X.map f ≤ B) :
    fullLen (lat B) ((lat X).map f) = ⨆ θ > 0, .ofReal (θ * (rk B - test θ f X)) := biSup_congr fun θ p => by
  have m := (lat_map_le f X).trans (lat_mono l)
  have := len_eq_of_le_left m (twist θ (lat B))
  rw [len_twist_self _ p.le, span_lat] at this
  rw [mul_sub, mul_test f X p, this, ← lat_inf_ball B p.le, inf_comm, len_inf_of_le m, add_sub_cancel_right]

def lossLen (f : Mat ι κ) (X : K.Sub ι) : ℝ≥0∞ := ⨆ θ > 0, .ofReal (θ * (rk (X.map f) - test θ f X))

variable {X : K.Sub (ι ⊕ κ)}

theorem poleLen_eq_fullLen (X : K.Sub (ι ⊕ κ)) : poleLen X = fullLen (ball 0) ((lat X).map .fst) := by
  rw [← lat_top, fullLen_lat le_top, rk_top, poleLen]

theorem lossLen_fst (h : X.map .fst = ⊤) : lossLen .fst X = poleLen X := by rw [lossLen, h, rk_top, poleLen]

theorem le_poleLen (X : K.Sub (ι ⊕ κ)) (p : 0 < θ) : .ofReal (θ * (Nat.card ι - test θ .fst X)) ≤ poleLen X := le_iSup₂_of_le θ p le_rfl

@[simp] theorem poleLen_perm (g) (X : K.Sub (ι ⊕ κ)) : poleLen (perm g X) = poleLen X := by simp [poleLen]

@[simp] theorem poleLen_onMap_perm (g) (a : K.Map ι κ) : poleLen ((perm g).onMap a).graph = poleLen a.graph := by
  rw [← Hom.map_graph, poleLen_perm]

theorem poleLen_eq_zero : poleLen X = 0 ↔ (red X).map .fst = ⊤ := by
  rw [← fib_lat_map, fib_eq_top, poleLen_eq_fullLen]
  exact ⟨fun h => le_of_fullLen h le_rfl, fun h => by simp [fullLen, len_of_le (le_sup_of_le_left h)]⟩

theorem map_fst_of_poleLen (h : poleLen X ≠ ∞) : X.map .fst = ⊤ := by
  refine eq_of_le_of_rk_le le_top (not_lt.1 fun l => ?_)
  rw [rk_top, ← sub_pos] at l
  obtain ⟨θ, p, k⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.atTop_mul_const l).eventually_gt_atTop (poleLen X).toReal)).exists
  have := (ENNReal.ofReal_le_iff_le_toReal h).1 (le_poleLen X p)
  dsimp at k; nlinarith [test_le_rk_map .fst X p]

theorem _root_.RankTwoForms.exists_graph_of_rk {L : Lin} [Ranked L] {X : L.Sub (ι ⊕ κ)} (t : X.map .fst = ⊤) (r : rk X ≤ Nat.card ι) :
    ∃ a : L.Map ι κ, a.graph = X := by
  refine ⟨.ofGraph X t (bot_unique fun x m => ?_), by simp⟩
  have e := rk_exact .fst X
  rw [t, rk_top] at e
  have : X ⊓ Lin.Sub.ker .fst = ⊥ := (eq_of_le_of_rk_le bot_le (by rw [rk_bot]; linarith)).symm
  simpa [funext_iff] using this.le (x := Sum.elim 0 x) ⟨by simpa using m, by simp [funext_iff]⟩

theorem exists_graph_of_poleLen (h : poleLen X ≠ ∞) (r : rk X ≤ Nat.card ι) : ∃ a : K.Map ι κ, a.graph = X :=
  exists_graph_of_rk (map_fst_of_poleLen h) r

theorem mem_lat_graph {a : K.Map ι κ} {v} : v ∈ lat a.graph ↔ (sub.onMap a fun i => v (.inl i)) = (fun k => v (.inr k)) ∧
    (fun i => v (.inl i)) ∈ (ball 0 : K.Mod ι) ∧ (fun k => v (.inr k)) ∈ (ball 0 : K.Mod κ) := by
  rw [lat, Lin.Sub.mem_inf, Hom.map_graph, Lin.Map.mem_graph, ← ball_prod, Lin.Sub.mem_prod]

theorem mem_lat_graph_fst {a : K.Map ι κ} {x} : x ∈ (lat a.graph).map .fst ↔ x ∈ (ball 0 : K.Mod ι) ∧ sub.onMap a x ∈ (ball 0 : K.Mod κ) := by
  simp only [Lin.Sub.mem_map, mem_lat_graph]
  exact ⟨by rintro ⟨v, ⟨e, m⟩, rfl⟩; simpa [e] using m, fun h => ⟨Sum.elim x (sub.onMap a x), ⟨rfl, h⟩, by simp⟩⟩

private theorem fullLen_domain (X : K.Sub (ι ⊕ κ)) (f : Mat (ι ⊕ κ) μ) (Z : K.Mod μ) {D : K.Mod ι} (h : Z.comap f ⊓ lat X ≤ D.comap .fst) :
    fullLen (ball 0) D ≤ poleLen X + fullLen (ball 0) Z := by
  refine (fullLen_triangle D (map_le_ball .fst (lat_le_ball X))).trans (add_le_add (poleLen_eq_fullLen X).ge ?_)
  rw [fullLen_map]; refine (fullLen_anti _ h).trans ?_
  rw [fullLen_inf, ← fullLen_map]; exact fullLen_mono _ (map_le_ball _ (lat_le_ball X)) le_rfl

theorem poleLen_comp (b : K.Map κ μ) (a : K.Map ι κ) : poleLen (b.comp a).graph ≤ poleLen b.graph + poleLen a.graph := by
  rw [add_comm, poleLen_eq_fullLen b.graph, poleLen_eq_fullLen]
  refine fullLen_domain _ .snd _ fun v m => ?_
  simp only [Lin.Sub.mem_inf, Lin.Sub.mem_comap, mem_lat_graph_fst, mem_lat_graph] at m ⊢
  simp_all

theorem poleLen_pair (a : K.Map ι κ) (b : K.Map ι μ) : poleLen (a.pair b).graph ≤ poleLen a.graph + poleLen b.graph := by
  rw [poleLen_eq_fullLen b.graph, poleLen_eq_fullLen]
  refine fullLen_domain _ .fst _ fun v m => ?_
  simp only [Lin.Sub.mem_inf, Lin.Sub.mem_comap, mem_lat_graph_fst, mem_lat_graph, ← ball_prod, Lin.Sub.mem_prod] at m ⊢
  simp_all

@[simp] theorem poleLen_ofMat (f : Mat ι κ) : poleLen (Lin.Map.ofMat f : K.Map ι κ).graph = 0 :=
  poleLen_eq_zero.2 (by rw [Lin.Map.graph_ofMat, red.map_relOfMat, ← Lin.Map.graph_ofMat, Lin.Map.graph_total])

theorem poleLen_le_of_ball {a : K.Map ι κ} {t : ℝ} (p : 0 ≤ t) (h : ∀ x ∈ (ball t : K.Mod ι), sub.onMap a x ∈ (ball 0 : K.Mod κ)) :
    poleLen a.graph ≤ .ofReal (t * Nat.card ι) := by
  rw [poleLen_eq_fullLen]
  refine iSup₂_le fun θ _ => ENNReal.ofReal_le_ofReal (len_le_mul_card p (le_sup_of_le_left fun x m => ?_))
  rw [twist_ball, add_zero] at m
  exact mem_lat_graph_fst.2 ⟨ball_le_ball p m, h x m⟩

theorem sub_scalarMap_apply (t : ℝ) (x) : sub.onMap (scalarMap t : K.Map ι ι) x = fun i => scalar t (x i) := by
  rw [← Lin.Map.rel_graph, ← Hom.map_graph, graph_scalarMap, rel_scalarRel]

theorem poleLen_scalarMap (t : ℝ) : poleLen (scalarMap t : K.Map ι ι).graph ≠ ∞ := by
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (poleLen_le_of_ball (abs_nonneg t) fun x m => ?_)
  rw [← mem_twist (t := t), twist_ball] at m
  rw [sub_scalarMap_apply]; exact ball_le_ball (by linarith [neg_abs_le t]) m

theorem poleLen_cut {a : K.Map ι κ} {E : K.Sub ι} {E' : K.Sub κ} (h : E ≤ a.preimage E') :
    lossLen .fst (a.graph ⊓ E.prod E') + lossLen .fst (a.graph ⊔ E.prod E') ≤ poleLen a.graph ∧ (poleLen a.graph ≠ ∞ →
      poleLen a.graph ≤ lossLen .fst (a.graph ⊓ E.prod E') + lossLen .fst (a.graph ⊔ E.prod E') →
        red (a.graph ⊔ E.prod E') ≤ red a.graph ⊔ red (E.prod E')) := by
  have inv {x} (m : x ∈ sub E) : sub.onMap a x ∈ sub E' := by simpa using sub.mono h m
  set D := (lat a.graph).map (.fst : Mat (ι ⊕ κ) ι)
  set D' := (lat (a.graph ⊔ E.prod E')).map (.fst : Mat (ι ⊕ κ) ι)
  have b : D' ≤ ball 0 := map_le_ball _ (lat_le_ball _)
  have l : lat E ⊔ D ≤ D' := sup_le (by rw [← map_fst_prod (lat E) (lat E'), ← lat_prod]; exact map_mono _ (lat_mono le_sup_right))
    (map_mono _ (lat_mono le_sup_left))
  have e₁ : lossLen .fst (a.graph ⊓ E.prod E') ≤ fullLen (lat E ⊔ D) D := by
    have k : (a.graph ⊓ E.prod E').map .fst ≤ E := (Lin.Sub.map_mono _ inf_le_right).trans (map_fst_prod E E').le
    rw [lossLen, ← fullLen_lat le_rfl, fullLen_sup, ← fullLen_inf (lat E)]
    refine (fullLen_mono _ (lat_mono k) (lat_le_ball _)).trans (fullLen_anti _ ?_)
    rintro _ ⟨⟨v, m, rfl⟩, n, -⟩
    refine ⟨v, ?_, rfl⟩
    show v ∈ lat _
    rw [← lat_inf_sub, Lax.map_prod]
    exact ⟨m, Lin.Sub.mem_prod.2 ⟨by simpa using n, (mem_lat_graph.1 m).1 ▸ inv (by simpa using n)⟩⟩
  have e₂ : lossLen .fst (a.graph ⊔ E.prod E') = fullLen (ball 0) D' := by rw [lossLen_fst (by simp [Lin.Sub.map_sup]), poleLen_eq_fullLen]
  have key : lossLen .fst (a.graph ⊓ E.prod E') + lossLen .fst (a.graph ⊔ E.prod E') + fullLen D' (lat E ⊔ D) ≤ poleLen a.graph := by
    rw [e₂, add_assoc, fullLen_add l b le_rfl, poleLen_eq_fullLen, ← fullLen_add le_sup_right (l.trans b) le_rfl, add_comm]; gcongr
  refine ⟨le_self_add.trans key, fun f k => ?_⟩
  have z : D' ≤ lat E ⊔ D := le_of_fullLen (le_zero_iff.1 (ENNReal.le_of_add_le_add_left f (by rw [add_zero]; exact le_trans (by gcongr) key))) b
  rw [← fib_lat, ← fib_lat, ← fib_lat, ← fib_sup (lat_le_ball _)]
  refine fib.mono fun v m => ?_
  obtain ⟨e, he, _, ⟨w, hw, rfl⟩, s⟩ := Lin.Sub.mem_sup.1 (z ⟨v, m, rfl⟩)
  have d : v - w ∈ lat (a.graph ⊔ E.prod E') := sub_mem m (lat_mono le_sup_left hw)
  refine Lin.Sub.mem_sup.2 ⟨w, hw, v - w, ⟨?_, d.2⟩, by simp⟩
  have u : (a.graph ⊔ E.prod E') ⊓ E.comap .fst ≤ E.prod E' := by
    rw [sup_comm, sup_inf_assoc_of_le _ (show E.prod E' ≤ _ from inf_le_left)]
    refine sup_le le_rfl fun x n => Lin.Sub.mem_prod.2 ?_
    have : (fun i => x (.inl i)) ∈ E := by simpa using n.2
    exact ⟨this, Lin.Map.mem_graph.1 n.1 ▸ Lin.Map.mem_preimage.1 (h this)⟩
  refine sub.mono u ?_
  rw [Hom.map_inf, Hom.map_comap]
  exact ⟨d.1, Lin.Sub.mem_comap.2 (by rw [map_sub, ← s, add_sub_cancel_right]; exact he.1)⟩

end RankTwoForms.ValuedField
