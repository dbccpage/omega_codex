import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Eigenvalues.IndexPoleLength
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Eigenvalues.CommutingProjections
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Extension

noncomputable section
namespace SteinbergRankThree.Gauss.MatrixValuedPoint
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField RankTwoForms.Eigen
open scoped ENNReal

variable {F E : Lin} [Tensor F] [Tensor E] [ValuedField E] {k : SubField F} {e : Maass.PPoint k E} {R : Set Site} {N A : F.Sub Unit}
  {I K : E.Sub Unit} {θ ε : ℝ}

theorem Stable.exists_proj {x : MatrixValuedPoint e R} {M} (s : x.Stable 0 N A M) (c : R.Countable) {T : E.Sub Unit} (o : On Rᶜ T) (a : x A ≤ T)
    (r : exc N A + rk (x A) = rk T) (l : M ≤ lat T) (w : lat T ≲ M) :
    ∃ (C : _) (i : IsCompl (x A) C), On Rᶜ C ∧ poleLen (projAlong i).graph ≠ ∞ ∧ (projAlong i).act M ≤ M := by
  obtain ⟨C, q, small, g⟩ := s
  have b := within_ball (l.trans (lat_le_ball _)) 0
  replace g := le_of_gens g
  obtain ⟨D, i, d, -, t, -⟩ := MatrixValuedPoint.exists_proj c o
  replace g : M ≤ M ⊓ sub (C ⊔ D) ⊔ sub (x A) := g.trans (by simp only [sub.map_sup]; order)
  have top : x A ⊔ (C ⊔ D) = ⊤ := by
    have : T ≤ C ⊔ D ⊔ x A := lat_le_sub_iff.1 (within_sub_iff.1 (w.trans (within_sub_iff.2 (by rw [sub.map_sup]; order))))
    rw [eq_top_iff, ← i.sup_eq_top]; order
  have j : IsCompl (x A) (C ⊔ D) := .of_eq (eq_of_le_of_rk_le bot_le (by
    have := rk_sup_add_inf (x A) (C ⊔ D)
    rw [top, rk_top] at this; rw [rk_bot]; linarith [rk_sup_le C D, rk_add_of_isCompl i])).symm top
  have m : (projAlong j).act M ≤ M := (act_projAlong j (by
    rw [sup_comm, inf_comm M (sub (x A)), ← sup_inf_assoc_of_le _ inf_le_left, inf_eq_right.2 g])).le.trans inf_le_left
  refine ⟨_, j, Class.sup _ q d, poleLen_of_within ?_, m⟩
  have z : (projAlong j).act (lat D) = ⊥ := bot_unique (by
    grw [lat_le_sub, act_sub, image_projAlong, sup_eq_right.2 le_sup_right, inf_comm, j.inf_eq_bot, sub.map_bot])
  rw [← t, act_sup, z, sup_bot_eq, t]
  exact (w.act _).trans (within_ball ((m.trans l).trans (lat_le_ball _)) 0)

theorem exists_values (x : MatrixValuedPoint e R) (c : R.Countable) (inf : R.Infinite)
    (pk : ∀ (ι : Type) [Finite ι] [Nonempty ι], ∃ Φ : F.Sub (ι ⊕ Unit), IsPacking Φ ∧ k Φ ∧ IsPacking (e Φ) ∧ IsPacking (red (e Φ)))
    (exact : ∀ {ι : Type} [Finite ι] {X : F.Sub ι}, On Rᶜ X → rk (x X) = rk X)
    (stable : ∀ X : F.Sub Unit, On Rᶜ X → x.Stable 0 ⊤ X (ball 0))
    (n : k N) (a : A ≤ N) (i : I ≤ K) (l : K ≤ e N) (oN : On Rᶜ N) (oA : On Rᶜ A) (oI : On Rᶜ I) (oK : On Rᶜ K) (p : 0 < θ) (e0 : 0 < ε)
    (sK : x.Stable 0 N A (cutLat θ (e N) K))
    {J : Type} [Countable J] {ι : J → Type} [∀ j, Finite (ι j)] (X : ∀ j, F.Sub (ι j)) (o : ∀ j, On Rᶜ (X j)) :
    ∃ (V : ValuedExt E) (y : MatrixValuedPoint (e.push V.emb) R), (∀ {ι : Type} [Finite ι] {X : F.Sub ι} {S}, On Rᶜ X → On S X → On S (y X)) ∧
      (∀ j, rk (y (X j)) = rk (X j)) ∧
        excMod θ K (x A) - excMod θ I (x A) ≤ excMod θ (V.emb K) (y A) - excMod θ (V.emb I) (y A) + ε := by
  have xa : x A ≤ e N := x.apply_const exact oN n ▸ x.apply_mono oA oN a
  have same : exc N A = exc (e N) (x A) := by simp [exc, a, xa, exact oA, e.rk_eq n]
  have rank {ι : Type} [Finite ι] {X : F.Sub ι} (o : On Rᶜ X) : ∃ a : E.Map Unit Unit, (x.ring c).Mem a ∧ poleLen a.graph ≠ ∞ ∧
      ∀ (z : Eigenvalue E R) b, z.hom.Rel a b → rk (push z.hom (x X)) = rk X := by
    obtain _ | _ := isEmpty_or_nonempty ι
    · have h {L : Lin} [Ranked L] (X : L.Sub ι) : rk X = 0 := le_antisymm (by simpa using rk_mono (le_top (a := X))) (rk_nonneg _)
      exact ⟨.ofMat 1, OpRing.ofMat .., by rw [poleLen_ofMat]; simp, fun _ _ _ => by rw [h, h]⟩
    obtain ⟨S, -, cS, s⟩ := On.exists_countable o
    obtain ⟨Φ, t, p, m, q, r⟩ : ∃ Φ : F.Sub (ι ⊕ Unit), On (R ∪ S)ᶜ Φ ∧ IsPacking Φ ∧ k Φ ∧ IsPacking (e Φ) ∧ IsPacking (red (e Φ)) := by
      obtain ⟨Φ, p, m, q, r⟩ := pk ι
      obtain ⟨g, -, t⟩ := exists_perm_off (c.union cS) (Class.top (ι := Unit) _) Φ
      exact ⟨_, t, p.perm g, k.perm_mem g m, by simpa [e.map_perm g m] using q.perm g, by simpa [e.map_perm g m] using r.perm g⟩
    have y : On Rᶜ (pack Φ X) := Class.pack _ (On.mono t (by grind)) o
    obtain ⟨C, i, oC, f, -⟩ := (stable _ y).exists_proj c (Class.top _) le_top (by simp [exact y, exc]) lat_top.ge (by within)
    refine ⟨_, x.projAlong_mem_ring c y oC i, f, fun z b h => ?_⟩
    have u := x.on_apply o s c
    have h := rk_push z c oC i h
    rw [exact y, x.apply_pack exact c m p q o s t, push_pack z (c.union cS) Set.subset_union_left q r u (e.on m t),
      p.rk_pack (On.indep s t (by grind)), (q.hom _).rk_pack (On.indep (on_push z c u) (z.emb.on (e.on m t)) (by grind))] at h
    exact (div_left_inj' (Nat.cast_ne_zero.2 Nat.card_pos.ne')).1 h
  choose b ring fin rank using fun j => rank (o j)
  obtain ⟨C, j, oC, f, m⟩ := sK.exists_proj c (e.on n oN) xa (by simp [exact oA, e.rk_eq n, exc, a]) (cut_le p l) ⟨θ, le_cut⟩
  obtain ⟨u, v, ou, ov, fu, fv, hu, hv⟩ := exists_bases c p (i.trans l) l (e.on n oN) oI oK
  let q := v.comp ((1 - projAlong j).comp u)
  have pole : poleLen q.graph ≤ .ofReal (θ * (exc N A - (excMod θ K (x A) - excMod θ I (x A)))) := by
    rw [same, ← len_cut p xa (i.trans l) l, ← hu,
      ← fullLen_preact u (hu ▸ cut_within p (i.trans l)), poleLen_eq]
    refine fullLen_anti _ (act_le_iff.1 ?_)
    have z : (1 - projAlong j).image (x A) = ⊥ := bot_unique (Lin.Map.image_le_iff.2 fun v m => by simp [(projAlong_eq_self j).2 m])
    rw [act_comp, act_comp, act_le_iff]
    grw [act_le_iff.2 le_rfl, act_sup, act_sub, z, act_twist, act_sub_le, m]
    simpa using hv.ge.trans inf_le_left
  let t (s : Option (Option J)) := s.elim q (·.elim (projAlong j) b)
  have mem (s) : (x.ring c).Mem (t s) :=
    have h : (x.ring c).Mem (projAlong j) := x.projAlong_mem_ring c oA oC j
    s.rec (OpRing.comp _ (x.mem_ring c ov) (OpRing.comp _ (OpRing.sub _ (OpRing.one _) h) (x.mem_ring c ou))) (·.rec h ring)
  obtain ⟨z, t', r, h⟩ := Eigenvalues.out t (·.elim 1 0) 0 (ε := .ofReal (θ * ε)) c inf (by simp [p, e0])
    (·.rec (ne_top_of_le_ne_top ENNReal.ofReal_ne_top pole) (·.rec f fin)) fun i j => by
      simpa using (Commuting.iff_eventually c).1 (x.commutes_ring exact c (mem i) (mem j))
  refine ⟨z.toValuedExt, ⟨fun X => push z.hom (x X),
    fun o o' l _ m => mem_comap.2 (apply_mem_push (z.hom.ofMat _) (fun _ m => mem_comap.1 (x.le_comap o o' l m)) m),
    fun o f => by rw [x.map_perm o f, push_perm z f], fun o m => (push_const z c (e.on m o)).ge.trans (push_mono (x.const o m))⟩,
    fun o s => on_push z c (x.on_apply o s c), fun j => rank j z _ (r (some (some j))), ?_⟩
  have ya : push z.hom (x A) ≤ z.emb (e N) := push_const z c (e.on n oN) ▸ push_mono xa
  have l' := z.emb.le_iff.2 l
  have i' := z.emb.le_iff.2 (i.trans l)
  have lower : .ofReal (θ * (exc N A - (excMod θ (z.emb K) (push z.hom (x A)) - excMod θ (z.emb I) (push z.hom (x A))))) ≤ poleLen (t' none).graph := by
    have comm (u : E.Map Unit Unit) : z.isScalingEmbedding₂.mod.onMap (sub.onMap u) = sub.onMap (z.emb.onMap u) :=
      Lin.Map.graph_injective (by simp only [← Hom.map_graph, IsScalingEmbedding.mod_sub])
    replace hu : (z.emb.onMap u).act (ball 0) = cutLat θ (z.emb (e N)) (z.emb I) := by
      simpa [act_eq_relImage, cutLat, comm] using congrArg (z.isScalingEmbedding₂.mod ·) hu
    replace hv : (z.emb.onMap v).submodulePreimage (ball 0) ⊓ sub (z.emb (e N)) = twist θ (cutLat θ (z.emb (e N)) (z.emb K)) := by
      simpa [preact_eq_relPreimage, cutLat, comm] using congrArg (z.isScalingEmbedding₂.mod ·) hv
    rw [show exc N A = exc (z.emb (e N)) (push z.hom (x A)) by simp [exc, a, ya, rk_push z c oC j (r (some none)), exact oA, e.rk_eq n],
      ← len_cut p ya i' l', ← hu, ← fullLen_preact _ (hu ▸ cut_within p i'), poleLen_eq, ← fullLen_inf _ ((t' none).submodulePreimage _), ← hv,
      z.hom.unique (r none) (z.hom.comp (z.off ov fv) (z.hom.comp (OpHom.Rel.one.sub (r (some none))) (z.off ou fu)))]
    refine fullLen_anti _ fun w m => ?_
    have s := (hu.le.trans ((cut_le p i').trans (lat_le_sub _))) ((mem_act _).2 ⟨w, (mem_inf.1 m).2, rfl⟩)
    have y (w) : sub.onMap (t' (some none)) w ∈ sub (push z.hom (x A)) :=
      sub.mono (show (t' (some none)).range ≤ push z.hom (x A) from le_sSup ⟨Unit, _, _, _, r (some none), projAlong_mem j, rfl⟩) (by simp)
    exact (mem_preact _).2 <| mem_sup.2 ⟨_, mem_inf.2 ⟨by simpa [mem_preact] using (mem_inf.1 m).1, sub_mem s (sub.mono ya (y (sub.onMap (z.emb.onMap u) w)))⟩,
      _, y _, sub_add_cancel ..⟩
  rw [tsum_eq_single none (by rintro (_ | _) <;> simp), tsum_eq_single none (by rintro (_ | _) <;> simp)] at h
  replace h : poleLen (t' none).graph ≤ poleLen q.graph + .ofReal (θ * ε) := by simpa [t] using h
  have pos : 0 ≤ θ * (exc N A - (excMod θ K (x A) - excMod θ I (x A))) := by rw [same, ← len_cut p xa (i.trans l) l]; exact len_nonneg ..
  grw [← lower, pole] at h
  rw [← ENNReal.ofReal_add pos (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  exact le_of_mul_le_mul_left (by dsimp only; linarith) p

end SteinbergRankThree.Gauss.MatrixValuedPoint
