import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Defs
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

namespace SteinbergRankThree.Separation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter

variable [Datum] {K : Lin} [Tensor K] {M N : K.Map Unit Unit} {X X' Y Y' Z : K.Sub Unit} {x : Unit → K.M} {c c' : Set Addr} {s s' t t' w w' : ℝ}
  {g : Equiv.Perm Site} {P : Type*}

omit [Datum] in
theorem on_compl_copy {ι : Type} [Finite ι] {S : Set Site} {X : K.Sub ι} (o : On Sᶜ X) (f : ∀ s ∈ S, g s = s) : On Sᶜ (perm g X) := by
  simpa only [Set.image_compl_eq g.bijective, Site.image_of_fix f] using On.image o g

omit [Datum] in
theorem hasMap_onMap {C : Class K} (h : C (perm g M.graph)) : C.HasMap ((perm g).onMap M) := by rwa [Hom.map_graph] at h

omit [Datum] in
theorem each_mem_of_indep {ι : Type} [Finite ι] {X : K.Sub ι} (h : Indep M.graph X) {x} (m : x ∈ X) : (fun i => M (fun _ => x i) ()) ∈ X := by
  obtain ⟨v, a, e⟩ := mem_map.1 ((map_tens h Mat.fst).le (x := fun p => x p.2) (by simpa))
  rw [mem_tens] at a
  convert a.2 (.inr ()) with i
  rw [← congrFun (Lin.Map.mem_graph.1 (a.1 i)) ()]
  exact congrArg (M · ()) (funext fun _ => by simpa using (congrFun e ((), i)).symm)

omit [Datum] in
theorem apply_mem_of_indep (h : Indep M.graph X) (m : x ∈ X) : M x ∈ X := each_mem_of_indep h m

omit [Datum] in
theorem image_inf_of_indep (h : Indep M.graph Y) (k : Indep X Y) : M.image (X ⊓ Y) = M.image X ⊓ Y := by
  refine eq_of_le_of_rk_le (le_inf (M.image_mono inf_le_left) (Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (apply_mem_of_indep h m.2))) ?_
  have m : (Apart Y).HasMap M := h
  have a := M.rk_exact (X ⊓ Y)
  rw [inf_right_comm, (k.inf_left (m.preimage (Class.bot _))).rk_inf, k.rk_inf, ← M.rk_exact X] at a
  rw [Indep.rk_inf (m.image k)]; linarith

omit [Datum] in
theorem commute_of_indep (h : Indep M.graph N.graph) : Commute M N := Lin.Map.ext fun x =>
  (Lin.Map.mem_graph.1 (each_mem_of_indep h (x := Sum.elim x (N x)) (Lin.Map.mem_graph.2 rfl))).symm

namespace Jets
variable (𝒥 : Jets K)

@[gcongr] theorem sub_mono (h : c ⊆ c') (l : t ≤ t') : 𝒥.sub c t ≤ 𝒥.sub c' t' := by
  rw [← inf_eq_left, sub_inf, Set.inter_eq_left.2 h, min_eq_left l]

theorem sub_of_nonpos (c) (l : t ≤ 0) : 𝒥.sub c t = ⊥ := le_bot_iff.1 (𝒥.sub_zero c ▸ 𝒥.sub_mono le_rfl l)

theorem sub_biUnion (F : Finset P) (c : P → Set Addr) (t) : 𝒥.sub (⋃ p ∈ F, c p) t = F.sup fun p => 𝒥.sub (c p) t := by
  classical induction F using Finset.induction <;> simp_all [sub_empty, sub_union]

variable {𝒥}

theorem isPoly_const (h : (On 𝒥.sitesᶜ).HasMap M) : 𝒥.IsPoly 0 M :=
  ⟨Subring.subset_closure (.inr h), apply_mem_of_indep (On.indep_compl (𝒥.on_sub ..) h).symm,
    fun _ m => apply_mem_of_indep (On.indep_compl (𝒥.on_null _) h).symm (by simpa using m)⟩

namespace IsPoly

theorem mono (h : 𝒥.IsPoly w M) (l : w ≤ w') : 𝒥.IsPoly w' M := ⟨h.mem, h.sub, fun p m => h.null p (𝒥.null_anti (by linarith) m)⟩
theorem zero : 𝒥.IsPoly w 0 := ⟨zero_mem _, by simp, by simp⟩
theorem one : 𝒥.IsPoly 0 1 := isPoly_const .one
theorem add (h : 𝒥.IsPoly w M) (k : 𝒥.IsPoly w N) : 𝒥.IsPoly w (M + N) :=
  ⟨add_mem h.mem k.mem, fun m => add_mem (h.sub m) (k.sub m), fun p m => add_mem (h.null p m) (k.null p m)⟩
theorem neg (h : 𝒥.IsPoly w M) : 𝒥.IsPoly w (-M) := ⟨neg_mem h.mem, fun m => neg_mem (h.sub m), fun p m => neg_mem (h.null p m)⟩
theorem mul (h : 𝒥.IsPoly w M) (k : 𝒥.IsPoly w' N) (n : 0 ≤ w := by positivity) : 𝒥.IsPoly (w + w') (M * N) := by
  refine ⟨mul_mem h.mem k.mem, fun m => h.sub (k.sub m), fun {v x} p m => h.null p ?_⟩
  exact k.null (by linarith) (by rwa [add_assoc])
theorem mul_const (h : 𝒥.IsPoly w M) (k : (On 𝒥.sitesᶜ).HasMap N) : 𝒥.IsPoly w (M * N) :=
  have p := isPoly_const k
  ⟨mul_mem h.mem p.mem, fun m => h.sub (p.sub m), fun p m => h.null p (apply_mem_of_indep (On.indep_compl (𝒥.on_null _) k).symm m)⟩
theorem copy (h : 𝒥.IsPoly w M) (f : ∀ s ∈ 𝒥.sites, g s = s) : 𝒥.IsPoly w ((perm g).onMap M) := by
  have k {X Y} (x : On 𝒥.sites X) (y : On 𝒥.sites Y) (l : ∀ x ∈ X, M x ∈ Y) : ∀ x ∈ X, (perm g).onMap M x ∈ Y := by
    have := (perm g).mono (X := X) (Y := M.preimage Y) fun x m => Lin.Map.mem_preimage.2 (l x m)
    rw [Hom.map_preimage, On.fixed x f, On.fixed y f] at this
    exact fun x m => Lin.Map.mem_preimage.1 (this m)
  refine ⟨(Subring.closure_le (t := 𝒥.ring.comap ((perm g).onEnd Unit))).2 ?_ h.mem, k (𝒥.on_sub ..) (𝒥.on_sub ..) (fun _ => h.sub) _,
    fun p => k (𝒥.on_null _) (𝒥.on_null _) (fun _ => h.null p) _⟩
  rintro N (n | n)
  · exact Subring.subset_closure (.inl (𝒥.perm_mem f n))
  · exact Subring.subset_closure (.inr (hasMap_onMap (on_compl_copy n f)))

theorem commute (h : 𝒥.IsPoly w M) (k : 𝒥.IsPoly w' N) (i : IndepOver 𝒥.sites M.graph N.graph) : Commute M N := by
  have key : ∀ᶠ g in freshPerms 𝒥.sites, Commute M ((perm g).onMap N) := by
    replace h := h.mem; replace k := k.mem; clear i
    induction h, k using Subring.closure_induction₂ with
    | mem_mem M N m n =>
      have i := eventually_indepOver 𝒥.sites M.graph N.graph
      have j {X Y : K.Sub (Unit ⊕ Unit)} (o : On 𝒥.sitesᶜ Y) : IndepOver 𝒥.sites X Y → Indep X Y
        | ⟨_, a, b⟩ => ⟨_, a, On.mono (On.inter b o) (by grind)⟩
      obtain m | m := m
      · obtain n | n := n
        · exact 𝒥.commute M m N n
        filter_upwards [i, eventually_fix _] with g i f
        exact commute_of_indep (by simpa using j (on_compl_copy n f) i)
      · exact i.mono fun g i => commute_of_indep (by simpa using (j m i.symm).symm)
    | zero_left | zero_right | one_left | one_right => simp
    | neg_left _ _ _ _ h | neg_right _ _ _ _ h => simpa using h
    | add_left _ _ _ _ _ _ h k => filter_upwards [h, k] with g h k using h.add_left k
    | mul_left _ _ _ _ _ _ h k => filter_upwards [h, k] with g h k using h.mul_left k
    | add_right _ _ _ _ _ _ h k => filter_upwards [h, k] with g h k using by simpa using h.add_right k
    | mul_right _ _ _ _ _ _ h k => filter_upwards [h, k] with g h k using by simpa using h.mul_right k
  obtain ⟨g, f, c, j⟩ := exists_freshPerm 𝒥.countable (key.and (eventually_indepOver 𝒥.sites M.graph N.graph))
  obtain ⟨g', -, a, b⟩ := i.exists_conj 𝒥.countable f j
  simp only [Hom.map_graph, Lin.Map.graph_injective.eq_iff] at a b
  exact (perm g').onMap_injective (by simpa only [Hom.onMap_mul, a, b] using c.eq)

theorem excess_image_null_le (h : 𝒥.IsPoly w M) (p : 0 < w') (X) : exc (M.image X) (𝒥.null w') ≤ exc X (𝒥.null (w' + w)) :=
  (excess_mono₃ le_rfl (Lin.Map.image_le_iff.2 fun _ m => Lin.Map.mem_preimage.2 (h.null p m))).trans (M.excess_image_le₄ ..)

end IsPoly

theorem takes_of_le (h : ∀ {c t x}, x ∈ 𝒥.sub c t → M x ∈ 𝒥.sub c t) (o : On 𝒥.sitesᶜ Y)
    (k : ∀ t, ∀ x ∈ X, x ∈ 𝒥.sub c t → M x ∈ Y ⊔ 𝒥.sub c (t - s)) : 𝒥.Takes M c s X Y := by
  intro c' l t x m j
  have e := inf_sup_pow (On.indep_compl (𝒥.on_sub c (t - s)) o) (On.indep_compl (𝒥.on_sub c' t) o)
  simp only [pow_unit] at e
  obtain ⟨a, ha, b, hb, e⟩ := mem_sup.1 (e.ge ⟨sup_comm Y _ ▸ k t x m (𝒥.sub_mono l le_rfl j), le_sup_left (b := Y) (h j)⟩)
  refine Lin.Sub.mem_sup.2 ⟨b, ⟨hb, (add_mem_cancel_left (mem_inf.1 ha).2).1 (e ▸ h j)⟩, a, ?_, by rwa [add_comm]⟩
  exact 𝒥.sub_mono Set.inter_subset_right (min_le_left ..) (𝒥.sub_inf .. ▸ ha)

theorem IsPoly.takes (h : 𝒥.IsPoly w M) (k : ∀ x ∈ X, M x ∈ Y) : 𝒥.Takes M c s X Y :=
  fun _ _ _ x m j => le_sup_left (α := K.Sub Unit) ⟨k x m, h.sub j⟩

namespace Takes

theorem mono (h : 𝒥.Takes M c s X Y) (a : c' ⊆ c) (l : s' ≤ s) (x : X' ≤ X) (y : Y ≤ Y') : 𝒥.Takes M c' s' X' Y' := by
  intro d k t z m j
  exact (show Y ⊓ 𝒥.sub d t ⊔ 𝒥.sub d (t - s) ≤ _ by gcongr) (h d (k.trans a) t z (x m) j)
theorem zero : 𝒥.Takes 0 c s X Y := fun _ _ _ _ _ _ => zero_mem _
theorem add (h : 𝒥.Takes M c s X Y) (k : 𝒥.Takes N c s X Y) : 𝒥.Takes (M + N) c s X Y :=
  fun d l t x m j => add_mem (h d l t x m j) (k d l t x m j)
theorem neg (h : 𝒥.Takes M c s X Y) : 𝒥.Takes (-M) c s X Y := fun d l t x m j => neg_mem (h d l t x m j)
theorem sum {F : Finset P} {M : P → K.Map Unit Unit} (h : ∀ p ∈ F, 𝒥.Takes (M p) c s X Y) : 𝒥.Takes (∑ p ∈ F, M p) c s X Y :=
  F.sum_induction M (𝒥.Takes · c s X Y) (fun _ _ => add) zero h
theorem mul (h : 𝒥.Takes M c s Y Z) (p : 𝒥.IsPoly w M) (k : 𝒥.Takes N c s X Y) : 𝒥.Takes (M * N) c s X Z := by
  intro d l t x m j
  obtain ⟨a, ha, b, hb, e⟩ := mem_sup.1 (k d l t x m j)
  rw [Lin.Map.mul_apply, ← e, map_add]
  exact add_mem (h d l t a ha.1 ha.2) (le_sup_right (α := K.Sub Unit) (p.sub hb))
theorem mul_const (h : 𝒥.Takes M c s Y Z) (k : (On 𝒥.sitesᶜ).HasMap N) (a : ∀ x ∈ X, N x ∈ Y) : 𝒥.Takes (M * N) c s X Z :=
  fun d l t x m j => h d l t _ (a x m) ((isPoly_const k).sub j)
theorem congr (h : 𝒥.Takes M c s X Y) (e : ∀ x ∈ X, M x = N x) : 𝒥.Takes N c s X Y := fun d l t x m j => e x m ▸ h d l t x m j
theorem copy (h : 𝒥.Takes M c s X Y) (f : ∀ s ∈ 𝒥.sites, g s = s) : 𝒥.Takes ((perm g).onMap M) c s (perm g X) (perm g Y) := by
  intro d l t x m j
  have := (perm g).mono (X := X ⊓ 𝒥.sub d t) (Y := M.preimage _) fun x m => Lin.Map.mem_preimage.2 (h d l t x m.1 m.2)
  simp only [Hom.map_preimage, Hom.map_inf, Hom.map_sup, On.fixed (𝒥.on_sub ..) f] at this
  exact Lin.Map.mem_preimage.1 (this ⟨m, j⟩)

theorem eq_zero (h : 𝒥.Takes (M - 1) c s X ⊥) (p : 0 < s) (m : x ∈ X) (j : x ∈ 𝒥.sub c t) (z : M x = 0) : x = 0 := by
  have k (n : ℕ) : x ∈ 𝒥.sub c (t - n * s) := by
    induction n with
    | zero => simpa
    | succ n i => simpa [z, add_mul, sub_sub] using h c le_rfl _ x m i
  obtain ⟨n, l⟩ := exists_nat_ge (t / s)
  simpa [𝒥.sub_of_nonpos c (sub_nonpos.2 ((div_le_iff₀ p).1 l))] using k n

end Takes
end Jets
end SteinbergRankThree.Separation
