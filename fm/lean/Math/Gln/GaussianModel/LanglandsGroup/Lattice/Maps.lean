import Gln.GaussianModel.LanglandsGroup.Lattice.SheafApproximation
import Gln.GaussianModel.Foundations.LargeExtensions.TiltedSlopes
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Twists.Sheaves

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Sheaf Lin.Sub Filter Topology Finset Lattices
open GaussianFoundations.Probe (Separate)

variable {L L' : Lin} [World L] [World L'] {ι κ α : Type} [Finite ι] [Finite κ] [Fintype α] {X X' : L.Sub ι} {Y : α → L.Sub ι} {J : α → L.Div}
  {F₀ F : SubField L}

theorem step_ext (φ : Ext L L') (k : φ.KeepsSlopes) (q : IsSubbundlePair X' X) (a : ℝ) : step (φ X') (φ X) a = φ (step X' X a) := by
  have q' := φ.isSubbundlePair_map q
  have e (w) : (hn 0).h0 (φ X') (φ X) w = (hn 0).h0 X' X w := 
    (congrArg (fun D => (hn D).h0 _ _ w) (funext fun _ => φ.div.map_zero.symm)).trans (Ext.keepsSlopes_iff.1 k 0 q w)
  have z := (hn 0).step_mem q a
  refine (eq_of_le_of_rk_le ((hn 0).le_step_of_max q' (φ.bdl_iff.2 z) (φ.mono ((hn 0).le_step q a)) (φ.mono ((hn 0).step_le q a)) ?_) ?_).symm
  · rw [e, (hn 0).h0_step q]; simp only [deg_zero, φ.ht_eq z, φ.ht_eq q.left, φ.rk_eq, le_rfl]
  · have law := (hn 0).law_eq q' (HarderNarasimhanLattice.saturated _ _ _) ((hn 0).integrable_law q (HarderNarasimhanLattice.saturated _ _ _))
      fun w => (e w).trans ((hn 0).h0_eq_integral q (HarderNarasimhanLattice.saturated _ _ _) w)
    have := (hn 0).law_Ici q' a
    rw [law, (hn 0).law_Ici q, φ.rk_eq, sub_left_inj] at this; exact this.ge.trans (φ.rk_eq _).ge

theorem StepsIn.ext (h : StepsIn F₀ F) (φ : Ext L L') (k : φ.KeepsSlopes) : StepsIn (F₀.image φ.toFieldEmbedding) (F.image φ.toFieldEmbedding) := by
  rintro ι _ _ _ ⟨X', m', rfl⟩ ⟨X, m, rfl⟩ q a
  have q : IsSubbundlePair X' X := ⟨φ.bdl_iff.1 q.left, φ.bdl_iff.1 q.right, φ.le_iff.1 q.le⟩
  exact ⟨_, h m' m q a, (step_ext φ k q a).symm⟩

namespace Lattices

noncomputable def lift (Y : α → L.Sub ι) (X : L.Sub ι) : L.Sub (ι ⊕ α × ι) :=
  X.comap .fst ⊓ inter fun k => (Y k).comap (.fst - .pull fun i => .inr (k, i))

theorem deg_lift (y : ∀ k, Bdl (Y k)) (s : Separate J) (x : Bdl X) :
    deg (fun i => -Sum.elim (fun _ => 0) (J ·.1) i) (lift Y X) = latDeg Y J X + deg (fun i => -Sum.elim (fun _ => 0) (J ·.1) i) (lift Y ⊥) := by
  let p : Pres L ι := ⟨ι ⊕ α × ι, Sum.elim (fun _ => 0) (J ·.1), lift Y X, .fst, Sum.rec (fun _ => le_rfl) (s.nonneg ·.1), by unfold lift; in_class⟩
  have k : p.K = lift Y ⊥ := by rw [Pres.K, inf_comm]; exact (inf_assoc ..).symm.trans (congrArg (· ⊓ _) (inf_eq_left.2 (comap_mono _ bot_le)))
  have v : p.val = sheaf X ⊓ latSheaf Y J := by
    simp only [Pres.val, p, lift]
    rw [sheaf_inf (by in_class) (by in_class), sheaf_inter fun _ => by in_class]
    ext z
    simp only [sheaf_comap _ x, sheaf_comap _ (y _), Lin.Sub.mem_map, Lin.Sub.mem_inf, Lin.Sub.mem_inter, Lin.Sub.mem_comap, mem_ideals, latSheaf, mem_finsetInf,
      Lin.Sub.mem_sup, Lin.Sub.mem_pow, Mat.sub_app, Mat.pull_app, mem_univ, true_imp_iff]
    refine ⟨?_, fun ⟨m, h⟩ => ?_⟩
    · rintro ⟨w, ⟨⟨m, h⟩, i⟩, rfl⟩; exact ⟨m, fun k => ⟨_, h k, _, fun _ => i (.inr (k, _)), sub_add_cancel ..⟩⟩
    · choose u a w b e using h
      exact ⟨Sum.elim z fun i => w i.1 i.2, ⟨⟨m, fun k => show z - w k ∈ _ by rw [← e k, add_sub_cancel_right]; exact a k⟩,
        Sum.rec (by simp) fun _ => b ..⟩, rfl⟩
  rw [latDeg_eq y s x, ← v, p.height_val, k]; ring

theorem rk_lift (Y : α → L.Sub ι) (X : L.Sub ι) : rk (lift Y X) = rk X + rk (lift Y ⊥) := by
  rw [← rk_exact .fst (lift Y X), add_comm]; congr 2
  · exact le_antisymm (Lin.Sub.map_le_iff.2 inf_le_left) fun z m => ⟨Sum.elim z (z ·.2), by simpa [lift], by simp⟩
  · rw [inf_comm]; exact (inf_assoc ..).symm.trans (congrArg (· ⊓ _) (inf_eq_left.2 (comap_mono _ bot_le)))

theorem lift_map {S} (l : lift Y ⊥ ≤ S) (l' : S ≤ lift Y ⊤) : lift Y (S.map .fst) = S := by
  rw [lift, Lin.Sub.comap_map, sup_inf_assoc_of_le _ (l'.trans inf_le_right)]; exact sup_eq_left.2 l

end Lattices

theorem latStep_ext (φ : Ext L L') (k : φ.KeepsSlopes) (y : ∀ k, Bdl (Y k)) (s : Separate J) (a : ℝ) :
    latStep (fun k => φ (Y k)) (fun k => φ.div (J k)) a = φ (latStep Y J a) := by
  have y' k := φ.bdl_iff.2 (y k)
  have s' := separate_ext s φ
  refine ((eq_latStep (X := fun b => φ (latStep Y J b)) y s y' s' one_pos (fun b => ?_) (by simp)).trans (by rw [one_mul])).symm
  obtain ⟨z, best⟩ := latBest_latStep y s b
  refine ⟨φ.bdl_iff.2 z, fun X x => ?_⟩
  have bdl {X} (x : Bdl X) : Bdl (Lattices.lift Y X) := by unfold Lattices.lift; in_class
  have e (X) : φ (Lattices.lift Y X) = Lattices.lift (fun k => φ (Y k)) (φ X) := by simp [Lattices.lift]
  have d (i : ι ⊕ α × ι) : φ.div (-Sum.elim (fun _ => 0) (J ·.1) i) = -Sum.elim (fun _ => 0) (fun i => φ.div (J i.1)) i := by cases i <;> simp
  have h := k (D := fun i => -Sum.elim (fun _ => 0) (J ·.1) i) (w := -b)
    (m := latDeg Y J (latStep Y J b) - b * rk (latStep Y J b) + (deg (fun i => -Sum.elim (fun _ => 0) (J ·.1) i) (Lattices.lift Y ⊥) - b * rk (Lattices.lift Y ⊥)))
    (bdl Bdl.bot) (bdl Bdl.top) (inf_le_inf_right _ le_top) (fun S m l l' => by
      rw [← lift_map l l', deg_lift y s (Bdl.map m), rk_lift]; linarith [best _ (Bdl.map (f := .fst) m)])
    (Lattices.lift (fun k => φ (Y k)) X) (by unfold Lattices.lift; in_class) (e _ ▸ inf_le_inf_right _ (comap_mono _ (by simp))) (e _ ▸ inf_le_inf_right _ (by simp))
  rw [← φ.deg_eq _ (bdl Bdl.bot), ← φ.rk_eq (Lattices.lift Y ⊥), e, φ.map_bot, funext d, deg_lift y' s' x, rk_lift] at h
  rw [latDeg_ext φ z, φ.rk_eq]; linarith

namespace Lattices
variable {σ : PartialFieldEmb F L'} {G H : L.Sheaf ι} {G' H' : L'.Sheaf ι}

def Alike (σ : PartialFieldEmb F L') (G : L.Sheaf ι) (G' : L'.Sheaf ι) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (B : L.Sub κ) (f : Mat κ ι), F B ∧ Bdl B ∧ Bdl (σ B) ∧ (sheaf B).map f = G ∧ (sheaf (σ B)).map f = G'

namespace Alike

protected theorem sheaf (m : F X) (b : Bdl X) (b' : Bdl (σ X)) : Alike σ (sheaf X) (sheaf (σ X)) := ⟨_, _, X, 1, m, b, b', by simp⟩

protected theorem top : Alike σ (⊤ : L.Sheaf ι) ⊤ := ⟨ι, ‹_›, ⊤, 1, by simp⟩

theorem fibre (g : Mat ι κ) {H H'} : Alike σ G G' → Alike σ H H' → Alike σ (G ⊓ Lin.Sub.comap g H) (G' ⊓ Lin.Sub.comap g H') := by
  rintro ⟨_, _, X, f, m, b, b', rfl, rfl⟩ ⟨_, _, Y, f', n, c, c', rfl, rfl⟩
  have e : σ (X.prod Y ⊓ ker (f'.comp .snd - (g.comp f).comp .fst)) = (σ X).prod (σ Y) ⊓ ker (f'.comp .snd - (g.comp f).comp .fst) := by
    rw [σ.map_inf (by in_class) (by in_class), σ.map_prod m n, σ.map_comap _ F.bot, σ.map_bot]
  exact ⟨_, _, _, _, by in_class, by in_class, by rw [e]; in_class, SteinbergRankThree.Constants.Twists.fibre_product b c f f' g,
    e ▸ SteinbergRankThree.Constants.Twists.fibre_product b' c' f f' g⟩

protected theorem finsetInf {β : Type*} {G : β → L.Sheaf ι} {G' : β → L'.Sheaf ι} (h : ∀ k, Alike σ (G k) (G' k)) (t : Finset β) :
    Alike σ (t.inf G) (t.inf G') := by
  induction t using Finset.cons_induction with
  | empty => exact .top
  | cons a t _ ih => simpa using (h a).fibre 1 ih

protected theorem sup : Alike σ G G' → Alike σ H H' → Alike σ (G ⊔ H) (G' ⊔ H') := by
  rintro ⟨_, _, X, f, m, b, b', rfl, rfl⟩ ⟨_, _, Y, f', n, c, c', rfl, rfl⟩
  refine ⟨_, inferInstance, X.prod Y, f.copair f', F.prod m n, Bdl.prod b c, ?_⟩
  rw [σ.map_prod m n, sheaf_prod b c, sheaf_prod b' c']; exact ⟨Bdl.prod b' c', by simp only [map_copair_prod, and_self]⟩

protected theorem pow {I : L.Sheaf Unit} {I'} (h : Alike σ I I') : Alike σ (I.pow ι) (I'.pow ι) :=
  .finsetInf (fun _ => by simpa using Alike.top.fibre _ h) _

end Alike
end Lattices

theorem latDeg_map {σ : PartialFieldEmb F L'} {J' : α → L'.Div} {c : ℝ}
    (scale : ∀ ⦃κ : Type⦄ [Finite κ] ⦃B : L.Sub κ⦄, F B → Bdl B → Bdl (σ B) ∧ ht (σ B) = c * ht B) (mem : ∀ k, F (Y k)) (y : ∀ k, Neutral (Y k))
    (s : Separate J) (s' : Separate J') (h : ∀ k, DivMap σ (J k) (J' k)) (m : F X) (x : Bdl X) :
    latDeg (fun k => σ (Y k)) J' (σ X) = c * latDeg Y J X := by
  have y' k : Neutral (σ (Y k)) := (scale (mem k) (y k).1).imp_right fun e => by rw [e, (y k).2, mul_zero]
  have x' := (scale m x).1
  refine eq_of_forall_dist_le fun r p => ?_
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt p (2 + 2 * |c|)
  obtain ⟨η, u, u', p⟩ := ((eventually_abs_height (fun k => (y k).1) s x d).and
    ((eventually_abs_height (fun k => (y' k).1) s' x' d).and eventually_mem_nhdsWithin)).exists
  obtain ⟨ε, v, v', e⟩ := ((eventually_approx y s p).and ((eventually_approx y' s' p).and eventually_mem_nhdsWithin)).exists
  choose κ _ f B i n n' using fun k => h k ε e
  obtain ⟨_, _, A, g, a, b, b', eq, eq'⟩ := Alike.finsetInf (fun k => (Alike.sheaf (mem k) (y k).1 (y' k).1).sup
    (.pow ⟨_, _, B k, f k, i k, (n k).bdl, (n' k).bdl, rfl, rfl⟩)) univ
  replace u := u _ (v _ fun k => (nearIdeal_iff (s.nonneg k) (n k).bdl).1 (n k))
  replace u' := u' _ (v' _ fun k => (nearIdeal_iff (s'.nonneg k) (n' k).bdl).1 (n' k))
  have key {X} (m : F X) (x : Bdl X) : ht (σ A ⊓ (σ X).comap g) = c * ht (A ⊓ X.comap g) := by
    rw [← σ.map_comap g m, ← σ.map_inf a (F.comap m)]; exact (scale (by in_class) (by in_class)).2
  rw [← eq, height_inf_map x b] at u
  rw [← eq', height_inf_map x' b', Lin.Sub.ker, ← σ.map_bot, key m x, key F.bot Bdl.bot] at u'
  have w := mul_le_mul_of_nonneg_left u (abs_nonneg c)
  rw [← abs_mul, abs_le] at w; rw [abs_le] at u'; rw [Real.dist_eq, abs_le]; constructor <;> linarith [w.1, w.2, u'.1, u'.2]

end LanglandsGroupTheory
