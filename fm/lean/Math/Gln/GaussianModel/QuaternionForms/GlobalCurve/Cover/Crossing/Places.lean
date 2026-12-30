import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.Crossing.SheafLengths
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.RiemannRochTheorems
import Gln.GaussianModel.QuaternionForms.Specialisation.Points.Results

noncomputable section
namespace QuaternionForms.Global.Export.Crossing
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Integers Lin.Sub Places Filter
open GaussianFoundations.Sheaf (sheaf sat)
open scoped Classical GaussianFoundations.Sheaf
variable {Λ : Lin} [World Λ] {Θ : Theta Λ} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z} {ι μ : Type} [Finite ι] [Finite μ]
  {L : Type} [CField L] {φ : OpsIn L Λ} {α : Translations L Z} {v : Λ.Place}

variable (φ v) in
def HasType (z : RankType (Entire L)) : Prop := ∀ a : Entire L, ∃ b, HasValue (val v) (φ a) b ∧ ‖b‖ = z.rank a

variable (v) in
theorem exists_type (p : φ.PresentsCover N α) : ∃ z, HasType φ v z := by
  obtain ⟨E, _, z, ψ, h, -⟩ := Special.exists_of_point φ ⟨val v, val_perm v⟩ fun c m => HasValue.exists_iff.2 <| by
    change (val v _).comap _ = _
    rw [← val_comap v _ (p.mem_consts.1 m)]; simp
  exact ⟨z.tp, fun a => ⟨_, (h _ _).2 ⟨by simp, rfl⟩, by simp⟩⟩

theorem HasType.share_eq {z} (h : HasType φ v z) {a : Entire L} (b : Bdl (φ a).graph) : Places.share ((sheaf (φ a).graph).map .snd) v = 1 - z.rank a := by
  obtain ⟨x, e, r⟩ := h a
  rw [share_map _ _ b, e, ← r, ← Op.rk_range, Op.range]; simp

theorem HasType.rank_ideal [Large Λ] (M : Model N) (p : φ.PresentsCover N α) {z} (h : HasType φ v z) {P}
    (l : ∀ β Q j, Profile.FitsInside β P Q → val v (M.K j Q) ≤ val v (M.K j β)) (f) (m : f ∈ (M.kernels p).ideal P) :
    z.rank ((Var.id L).pair (.id L) f) = 0 := by
  obtain ⟨E, _, y, rfl⟩ := z.exists_eq_type
  choose x val' rank using h
  have := map_mem_hull m (y.comp ((Var.id L).pair (.id L))) (c' := y.comp (entire L).ofConst) (by simp) (J' := ⊥) fun a m => le_hull <| by
    refine (Submodule.span_le (p := RIdeal.pull (y.comp ((Var.id L).pair (.id L))) ⊥)).2 ?_ m
    rintro _ ⟨β, Q, r, g, fit, _, ⟨w, j, u, k, ⟨m, n⟩, rfl⟩, rfl⟩
    suffices y (∑ i : Fin w, j i * u i) = 0 by simp_all [Finset.sum_range]
    have kill : M.K w β ≤ Op.null fun (_ : Unit) (i : Fin w) => φ (j i) := (p.onto.le_iff (M.field_K ..)).1 fun t m a => by
      let s : Poly L := ∑ i : Fin w, .single i (t i)
      have e (i : Fin w) : s i = t i := by simp [s, Finsupp.single_apply, Fin.val_inj]
      have n : s ∈ width L w := sum_mem fun i _ => Finsupp.single_mem_supported _ _ i.2
      simpa [Finset.sum_range, e] using congrArg (φ · a) (k s ((M.mem_K p n).2 (by simpa only [e])) n)
    have e : HasValue (val v) (φ (∑ i : Fin w, j i * u i : Entire L)) (∑ i : Fin w, x (j i) * x (u i)) :=
      Finset.sum_hom_rel (r := fun (a : Entire L) b => HasValue (val v) (φ a) b) (by simpa using .zero) fun i _ _ h => by
        simpa using ((val' (j i)).mul (val' (u i))).add h
    rw [← norm_eq_zero, ← RankType.rank_type_hom, ← rank, (val' _).unique e, ← Op.rk_range, rk_eq_zero, ← Op.range_zero]
    congr 1; ext a
    have := HasValue.matrix (X := ⊤) (Y := M.K w Q) (fun (i : Fin w) (_ : Unit) => val' (u i))
      (fun t _ => by simpa using (M.mem_K p n).1 m (t ())) (fun _ => a) (by simp)
    simpa [funext_iff] using HasValue.matrix (Y := ⊥) (fun (_ : Unit) (i : Fin w) => val' (j i)) (fun t m => by simpa [funext_iff] using kill m) _ (l β Q w fit this)
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε e => ?_) (by simp)
  obtain ⟨_, rfl, q, a, b, l, e⟩ := this ε e
  simp only [sub_zero, NHom.comp_apply] at e
  grw [RankType.rank_type_hom, e, rank_mul_le_left, rank_mul_le_right, ← l]
  exact y.tp.rank_le _

theorem mem_entireVectors {X : Λ.Sub ι} {x} : x ∈ evecs φ X ↔ ∀ m, (fun i => φ (x i) m) ∈ X := .rfl

theorem app_apply (f : Mat ι μ) (x : ι → Entire L) (m k) : f.app (fun i => φ (x i) m) k = φ (f.app x k : Entire L) m :=
  f.app_natural (.mk' (fun a : Entire L => φ a m) (by simp)) x k

variable (φ) in
def lifts (F : Λ.Sheaf ι) : Submodule (Entire L)ᵐᵒᵖ (ι → Entire L) where
  carrier := {u | ∃ (κ : Type) (_ : Finite κ) (X : Λ.Sub κ) (f : Mat κ ι), Bdl X ∧ (sheaf X).map f ≤ F ∧ ∃ x ∈ evecs φ X, f.app x = u}
  zero_mem' := ⟨ι, inferInstance, ⊥, 1, by simp⟩
  add_mem' := by
    rintro _ _ ⟨κ, _, X, f, b, l, x, m, rfl⟩ ⟨μ, _, Y, g, c, k, y, n, rfl⟩
    refine ⟨_, inferInstance, X.prod Y, f.copair g, Bdl.prod b c, ?_, Sum.elim x y, fun a => mem_prod.2 ⟨m a, n a⟩, by simp⟩
    rw [Sheaf.sheaf_prod b c, map_le_iff]
    exact fun t h => by simpa using add_mem (l ⟨_, (mem_prod.1 h).1, rfl⟩) (k ⟨_, (mem_prod.1 h).2, rfl⟩)
  smul_mem' := by
    rintro a _ ⟨κ, _, X, f, b, l, x, m, rfl⟩
    exact ⟨κ, _, X, f, b, l, _, Submodule.smul_mem _ a m, funext (f.app_natural (.mulRight a.unop) x)⟩

variable {F G : Λ.Sheaf ι} {I J : Λ.Sheaf Unit} {u : ι → Entire L} {b c : Entire L}

theorem lifts_mono (l : F ≤ G) : lifts φ F ≤ lifts φ G := fun _ ⟨κ, _, X, f, b, k, h⟩ => ⟨κ, _, X, f, b, k.trans l, h⟩
theorem entireVectors_le_lifts {X : Λ.Sub ι} (b : Bdl X) : evecs φ X ≤ lifts φ (sheaf X) := fun u m => ⟨ι, inferInstance, X, 1, b, by simp, u, m, by simp⟩

theorem app_mem_lifts (f : Mat ι μ) : u ∈ lifts φ F → f.app u ∈ lifts φ (F.map f) := by
  rintro ⟨κ, _, X, g, b, l, x, m, rfl⟩
  exact ⟨κ, _, X, f.comp g, b, by grw [← l, Lin.Sub.map_map], x, m, by simp⟩

theorem smul_mem_lifts (g : 𝔖) : u ∈ lifts φ F → g • u ∈ lifts φ (Sheaf.move g F) := by
  rintro ⟨κ, _, X, f, b, l, x, m, rfl⟩
  exact ⟨κ, _, perm g X, f, by simpa, by grw [← l, Hom.map_map, Sheaf.move_sheaf], g • x, smul_mem_vecs.2 m,
    funext (f.app_natural (DistribSMul.toAddMonoidHom _ g) x)⟩

theorem single_mem_lifts [DecidableEq ι] (h : (fun _ => c) ∈ lifts φ I) (i : ι) : Pi.single i c ∈ lifts φ (I.pow ι) := by
  refine lifts_mono ?_ ((congrArg (· ∈ lifts φ _) ?_).mp (app_mem_lifts (.ofEntries fun j _ => if j = i then 1 else 0) h))
  · refine map_le_iff.2 fun x m => Lin.Sub.mem_pow.2 fun j => ?_
    by_cases e : j = i <;> simp [e]; exact m
  · ext1; simp [Pi.single_apply]

theorem exists_lifts_pow (t : Bdl (φ b).graph) {n} (h : IsPow b n c) {f : Laurent.Frame} (d : c ⫫ f) :
    ∃ J, (fun _ => c) ∈ lifts φ J ∧ Sheaf.Lies (Set.range f)ᶜ J ∧ laplace J = laplace ((sheaf (φ b).graph).map .snd) ^ n := by
  have key n : ∃ c J, IsPow b n c ∧ (fun _ => c) ∈ lifts φ J ∧ laplace J = laplace ((sheaf (φ b).graph).map .snd) ^ n := by
    induction n with
    | zero =>
      refine ⟨1, sheaf ⊤, .zero, entireVectors_le_lifts (by simp) (by simp [mem_entireVectors]), funext fun v => ?_⟩
      rw [laplace, law_sheaf (by simp)]; simp
    | succ n i =>
      obtain ⟨c, J, h, ⟨κ, _, X, f, x, l, u, m, e⟩, k⟩ := i
      obtain ⟨S, n, oX, oJ, oc⟩ := Site.exists_large ((eventually_on X).and ((Sheaf.eventually_lies J).and
        (eventually_all.2 fun i : Option κ => eventually_on (φ (i.elim c u : Entire L)).graph)))
      obtain ⟨g, o⟩ := exists_on_compl n (φ b).graph
      have ap i : φ (Option.elim i c u : Entire L) ⫫ g • φ b := Op.apart_iff.2 (by simpa using On.indep_compl (oc i) o)
      have t' := (subbundle_perm_iff g).2 t; have i := On.indep_compl oX o
      have d := Sheaf.Lies.apart_compl oJ (Class.map _ (f := .snd) (Sheaf.lies_sheaf o))
      refine ⟨_, J * (sheaf (perm g (φ b).graph)).map .snd, h.succ g ?_, ⟨_, inferInstance, X.tens (perm g (φ b).graph), (Mat.pull fun _ => ((), ())).comp (f.tens .snd),
        Bdl.tens x t', ?_, fun q => u q.1 * q.2.elim (fun _ => 1) fun _ => g • b, fun a => mem_tens.2 ⟨fun _ => by simpa using m _, fun i => ?_⟩, ?_⟩, ?_⟩
      · let ψ : Entire L →ᵣ Op Λ := ⟨φ.toRingHom.comp (entire L).incl.toRingHom, by simp⟩
        have : Function.Injective ψ := (injective_iff_map_eq_zero ψ).2 fun a (e : φ a = 0) => CSubring.Ty.ext (norm_eq_zero.1 (by rw [← φ.rank_map, e, ← map_zero φ, φ.rank_map, norm_zero]))
        exact ((NHom.apart_iff this).1 ((NHom.apart_iff this).1 (show ψ c ⫫ ψ (g • b) from (map_smul ψ g b).symm ▸ ap none)).symm).symm
      · grw [← Lin.Sub.map_map, ← Sheaf.sheaf_product_sheaf i x t', ← Sheaf.map_product_map _ _ (Sheaf.apart_sheaf i), Sheaf.product_mono_left d l,
          Sheaf.mul_def, Sheaf.smul_def, reindex_eq_map]
      · rw [← Op.graph_smul]
        convert (Op.rel_graph (x := g • φ b) (v := fun _ => φ (u i) a) (w := fun _ => φ (u i) ((g • φ b) a))).2 (DFunLike.congr_fun (Op.tensor (ap (some i))).1 a).symm using 0
        exact iff_of_eq (congrArg (· ∈ _) (by ext (_ | _) <;> simp))
      · ext1 ⟨⟩; simpa [e] using f.app_natural (.mulRight (g • b)) u ()
      · ext v; rw [laplace_mul d, k, ← Sheaf.move_sheaf, ← Hom.map_map, laplace_move, pow_succ]; rfl
  obtain ⟨c', J, h', m, e⟩ := key n
  obtain ⟨g, rfl⟩ := h'.exists_smul h
  obtain ⟨S, n, l⟩ := Sheaf.exists_lies (Sheaf.move g J)
  obtain ⟨T, s, t, fix⟩ := apart_frame_iff.1 d
  obtain ⟨k, e', d⟩ := GaussianFoundations.exists_copy t (n.mono (Set.sdiff_subset (t := T))) (Set.countable_range f) Set.disjoint_sdiff_right
  refine ⟨Sheaf.move k (Sheaf.move g J), fix k e' ▸ smul_mem_lifts k (smul_mem_lifts g m), ?_, by simpa⟩
  exact Sheaf.Lies.mono (Sheaf.Lies.copy (T := S \ T) (Sheaf.Lies.mono l (by simp)) e') (Set.union_subset s d.subset_compl_left)

def eqns [DecidableEq ι] (u : μ → ι → Entire L) (r : ι) : ι ⊕ μ → L := Sum.elim (fun i => if r = i then 1 else 0) fun j => -u j r

theorem almost_graph [DecidableEq ι] [Fintype ι] [Fintype μ] (p : φ.PresentsCover N α) {u : μ → ι → Entire L} (h : ∀ j, u j ∈ lifts φ F)
    (b : Bdl (Op.null fun r i => φ (eqns u r i))) : Almost ((sheaf (Op.null fun r i => φ (eqns u r i))).map .fst) F := by
  have mem t : t ∈ Op.null (fun r i => φ (eqns u r i)) ↔ ∀ r, t (.inl r) = ∑ j, φ (u j r) (t (.inr j)) := by
    simp [eqns, apply_ite φ, DFunLike.ite_apply, add_neg_eq_zero]
  generalize Op.null (fun r i => φ (eqns u r i)) = G at *
  choose κ _ X f x l y m e using h
  have := fun j => Fintype.ofFinite (κ j)
  let pr : Mat ((Σ j, κ j) ⊕ μ) (ι ⊕ μ) := .prod (∑ j, (f j).comp (.pull (⟨j, ·⟩))) 1
  have bX : Bdl (Lin.Sub.sigma X) := Bdl.sigma x
  refine .of_onto (Y := (Lin.Sub.sigma X).comap .fst ⊓ G.comap pr) (f := pr) b (Bdl.inf (Bdl.comap bX) (Bdl.comap b)) (map_le_iff.2 inf_le_right) (fun v => ?_) ?_
  · obtain ⟨z, h⟩ := exists_type v p
    choose s val' _ using h
    grw [← rk_map_eq (X := G) (f := .snd) fun t m z => by ext (_ | _) <;> simp_all [funext_iff], ← rk_map_le .snd (.map pr _)]
    refine (rk_le_card _).trans (rk_top.ge.trans (rk_mono fun t _ => ?_))
    let A : (Σ j, κ j) ⊕ μ → μ → Entire L := Sum.elim (fun q j => if q.1 = j then y q.1 q.2 else 0) fun i j => if i = j then 1 else 0
    refine ⟨_, ⟨_, HasValue.matrix (X := ⊤) (fun k j => val' (A k j)) (fun t _ => ?_) t (by simp), rfl⟩, ?_⟩
    · simpa [mem, pr, A, apply_ite CSubring.Ty.val, apply_ite φ, DFunLike.ite_apply, app_apply, e] using fun j => m j (t j)
    · have z := (val' 0).unique (by simpa using HasValue.zero); have o := (val' 1).unique (by simpa using HasValue.one)
      simp [pr, A, apply_ite s, z, o, DFunLike.ite_apply]
  · grw [Sheaf.sheaf_mono (Bdl.comap bX) inf_le_left, Sheaf.sheaf_comap _ bX, Sheaf.sheaf_sigma x, map_le_iff, map_le_iff]
    exact fun t m => by simpa [pr, Finset.sum_fn] using sum_mem (t := .univ) fun j _ => l j ⟨_, Lin.Sub.mem_sigma.1 (Lin.Sub.mem_comap.1 m) j, rfl⟩

end QuaternionForms.Global.Export.Crossing
