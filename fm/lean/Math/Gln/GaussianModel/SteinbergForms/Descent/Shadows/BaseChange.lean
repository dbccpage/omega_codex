import Gln.GaussianModel.SteinbergForms.Descent.Shadows.Uniform
import Gln.GaussianModel.SteinbergForms.Descent.Shadows.TestTransfer

noncomputable section
namespace SteinbergForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass SteinbergRankThree.Picard.Slices Real Finset Weight Shadow

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor Ω'] [Complete Ω'] [IsRich Ω'] {I I' : Type} [DecidableEq I] [Fintype I]
  [DecidableEq I'] [Fintype I'] {w w' : Weight I} {G G' : Cx Ω (Finset I)} {P : Class Ω} {Z : Set Site} {ε : ℝ} {J S₀ : Finset I}

namespace CoinSiteAssignment
variable {C : CoinSiteAssignment Ω I}

theorem rank_map (s : w.IsStable) (g : G.In C.cls) (e : SitedFieldEmbedding Ω Ω') (θ) : (C.map e).rank w θ (G.map e.toHom) = C.rank w θ G := by
  obtain ⟨R, r, o⟩ := Nice.exists_sites G
  choose D h d using exists_nice C (J := univ) (S₀ := ∅) s θ (by simp) (by simp) r
  refine tendsto_nhds_unique ?_ (Nice.tendsto (Nice.approx h s (by simp)) (Nice.isIn_off g o <| d ·))
  simpa only [Nice.h_image] using Nice.tendsto (G := G.map e.toHom) (Nice.approx (h · |>.map e) s (by simp))
    fun i => Nice.isIn_off (fun n S => cls_map (g n S) e) (fun n S => e.on (o n S)) (d i)

theorem rank_copy (s : w.IsStable) (g : G.In C.cls) (σ : Equiv.Perm Site) (θ) : (C.copy σ).rank w θ (G.map (perm σ).toHom) = C.rank w θ G := by
  obtain ⟨R, r, o⟩ := Nice.exists_sites G
  choose D h d using exists_nice C (J := univ) (S₀ := ∅) s θ (by simp) (by simp) r
  refine tendsto_nhds_unique ?_ (Nice.tendsto (Nice.approx h s (by simp)) (Nice.isIn_off g o <| d ·))
  simpa only [Nice.h_image] using Nice.tendsto (G := G.map (perm σ).toHom) (Nice.approx (h · |>.copy σ) s (by simp))
    fun i => Nice.isIn_off (fun n S => cls_copy (g n S) σ) (fun n S => On.image (o n S) σ) ((Set.disjoint_image_iff σ.injective).2 (d i))

theorem rank_transfer {C' : CoinSiteAssignment Ω I'} {u : Weight I'} (f : I' ↪ I) (φ : Finset I' → Finset I) (m : Monotone φ) {J T₀ : Finset I'}
    (a : ∀ k ∈ J, C'.sites k = C.sites (f k) ∧ C'.spare k = C.spare (f k) ∧ C'.swap k = C.swap (f k) ∧ C'.μ k = C.μ (f k))
    (s : w.IsStable) (s' : u.IsStable) (d : Disjoint S₀ (J.map f)) (d' : Disjoint T₀ J)
    (e : ∀ S ⊆ J, φ (S ∪ T₀) = S.map f ∪ S₀ ∧ w (S.map f ∪ S₀) = u (S ∪ T₀)) (z : ∀ S, S \ J.map f ≠ S₀ → (w S).1 = 0) (z' : ∀ S, S \ J ≠ T₀ → (u S).1 = 0)
    (g : G.In C.cls) (g' : (G.comap φ m).In C'.cls) (θ) : C.rank w θ G = C'.unit T₀ / C.unit S₀ * C'.rank u θ (G.comap φ m) := by
  obtain ⟨R, r, o⟩ := Nice.exists_sites G
  choose D h i using exists_nice C s θ d z r
  have p := (div_pos (C'.unit_pos T₀) (C.unit_pos S₀)).le
  have A := Nice.approx h s d
  let E (i) : Datum Ω I' I := ⟨(D i).K.bare I', (D i).s ∘ f, (D i).v, (D i).Q ∘ f, (D i).Z, (D i).ε⟩
  have B : Approx (fun _ => C') (fun _ => u.turn (C'.unit T₀ / C.unit S₀) 0) (fun _ => θ) E 1 J 0 T₀ := by
    refine ⟨fun _ => rfl, fun _ => s'.turn 0 p, (Finite.exists_le _).imp fun _ h _ => h, ⟨f, fun i => ?_⟩,
      ⟨A.natural.large, A.natural.small, fun R => (A.natural.exact R).mono fun _ h j w l => ⟨(h j w l).1, (h j w l).2⟩, A.natural.pure⟩, A.window, d', fun S => ?_⟩
    · have s := (h i).sound
      have n {k} (m : k ∈ J) := mem_map_of_mem f m
      exact ⟨rfl, s.countable, s.on_kernel, fun k m => s.form _ (n m), fun k m => by simp only [a k m]; exact s.rk_eq _ (n m),
        fun k m => by simp only [a k m]; exact s.generic _ (n m), fun k m => by simp only [a k m]; exact s.apart _ (n m), fun k m => s.subset _ (n m),
        fun k m => s.off _ (n m), fun _ x _ y z => s.pairwise (n x) (n y) (f.injective.ne z)⟩
    by_cases c : S \ J = T₀
    swap; · exact Null.zero.congr (by simp [Datum.table, table, c, Weight.turn, z' S c])
    have k : S ∩ J ∪ T₀ = S := by rw [← c, union_comm, sdiff_union_inter]
    have x : ((S ∩ J).map f ∪ S₀) \ J.map f = S₀ := by simp [union_sdiff_distrib, d.sdiff_eq_left, ← Finset.map_sdiff, sdiff_eq_empty_iff_subset.2 inter_subset_right]
    have y : J.map f \ ((S ∩ J).map f ∪ S₀) = (J \ S).map f := by simp [sdiff_union_distrib, d.sdiff_eq_right, ← Finset.map_sdiff]
    have v : C.unit ((S ∩ J).map f ∪ S₀) = C'.unit (S ∩ J) * C.unit S₀ := by
      rw [unit, prod_union (d.symm.mono_left (by simp)), Finset.prod_map]; congr 1; exact prod_congr rfl fun k m => (a k (mem_inter.1 m).2).2.2.2.symm
    refine (A.table ((S ∩ J).map f ∪ S₀)).congr fun i n => ?_
    congr 1
    · simp only [Datum.table, x, y, c, ite_true, Finset.prod_map, sum_map, card_map]; rfl
    · have := C'.unit_pos T₀
      simp only [table, Weight.turn, e _ inter_subset_right, k, v, add_zero, show C'.unit S = C'.unit (S ∩ J) * C'.unit T₀ from c ▸ (prod_inter_mul_prod_sdiff ..).symm]; field
  rw [← sub_zero θ, ← Nice.rank_turn s' g' p, sub_zero]
  refine tendsto_nhds_unique (Nice.tendsto A (Nice.isIn_off g o <| i ·)) ((Nice.tendsto B fun k => Nice.isIn_off g' (fun _ _ => o _ _) (i k)).congr fun i => ?_)
  have c := (h i).sound.coins
  have k (a) : (D i).K.corner a = ∅ := by simpa [c] using (D i).K.corner_subset a
  refine ((Kernel.match_test (K := (D i).K.bare I') (G := G.comap φ m) (K' := (D i).K) (G' := G) (R := fun S S' => ∃ T ⊆ J, S = T ∪ T₀ ∧ S' = T.map f ∪ S₀)
    ?_ f (D i).s J.nodup_toList (by simp [c]) ?_).some.h_eq (S := T₀) (S' := S₀) ⟨∅, by simp⟩ 0 0).trans (congrFun₂ ((((D i).K.test_perm (D i).s (l' := (J.map f).toList)
      (List.perm_of_nodup_nodup_toFinset_eq (J.nodup_toList.map f.injective) (nodup_toList _) (by ext; simp))).some.act G).h_eq 0) ..)
  · exact ⟨1, 1, by simp, by simp, by simp [Test.sign], by simp, fun ⟨T, t, x, y⟩ => by simp [x, y, c, k, e T t]⟩
  · rintro k n _ _ ⟨T, t, rfl, rfl⟩
    rw [mem_toList] at n
    exact ⟨⟨T.erase k, (erase_subset ..).trans t, by simp [erase_union_distrib, disjoint_right.1 d' n, disjoint_right.1 d (mem_map_of_mem f n)]⟩,
      insert k T, insert_subset n t, by simp⟩

theorem rank_agree {C' : CoinSiteAssignment Ω I} (s : w.IsStable) (a : C.Agree C' J) (z : ∀ S, S \ J ≠ S₀ → (w S).1 = 0) (g : G.In C.cls) (g' : G.In C'.cls) (θ) :
    C.rank w θ G = C'.rank w θ G := by
  replace z (S) (n : S \ J ≠ S₀ \ J) := z S (by rintro rfl; simp at n)
  rw [rank_transfer (C' := C') (S₀ := S₀ \ J) (.refl I) id monotone_id (fun k m => by simp [a.1, a.2 k m]) s s (by simp [sdiff_disjoint]) sdiff_disjoint
    (by simp) (by simpa using z) z g g', show C.unit = C'.unit by unfold unit; rw [a.1], div_self (C'.unit_pos _).ne', one_mul]; rfl

theorem rank_comap {u : Weight I'} (f : I' ↪ I) (s : w.IsStable) (s' : u.IsStable) (d : ∀ k, f k ∉ S₀) (e : ∀ S, w (S.map f ∪ S₀) = u S)
    (z : ∀ S, S \ univ.map f ≠ S₀ → (w S).1 = 0) (g : G.In C.cls) (θ) :
    C.rank w θ G = (C.comap f).rank u θ (G.comap (·.map f ∪ S₀) fun _ _ l => union_subset_union_left (map_subset_map.2 l)) / C.unit S₀ := by
  rw [rank_transfer (C' := C.comap f) (T₀ := ∅) f (·.map f ∪ S₀) (fun _ _ l => union_subset_union_left (map_subset_map.2 l)) (by simp) s s'
    (by simpa [disjoint_right]) (by simp) (by simpa) z (by simp) g
    fun n S => (C.comap f).cls_iff.2 fun k => (C.cls_iff.1 (g n _) (f k)).imp id fun h m => h (by simp [m, d]), unit, prod_empty, one_div_mul_eq_div]

theorem rank_cut {X : Ω.Sub Unit} (s : w.IsStable) (g : G.In C.cls) (o : On C.allᶜ X) (i : ∀ n S, Indep (G.sub n S) X) (θ) :
    C.rank w θ (G.cut X) = C.rank w θ G * rk X := by
  obtain ⟨R, r, a⟩ := Nice.exists_sites G
  obtain ⟨U, u, b⟩ := exists_on X
  choose D h d using exists_nice C (J := univ) (S₀ := ∅) s θ (by simp) (by simp) (r.union u)
  have A := Nice.approx h s (by simp)
  refine tendsto_nhds_unique ((Nice.tendsto A fun i => Nice.isIn_off (G := G.cut X) (fun n S => (C.cls S).inf (g n S) ((C.cls S).pow (C.cls_of_off o)))
    (fun n S => (On _).inf (On.inl (a n S)) ((On _).pow (On.inr b))) (d i)).congr fun k => ?_)
    ((Nice.tendsto A fun i => Nice.isIn_off g (fun n S => On.inl (a n S)) (d i)).mul_const _)
  refine Nice.h_act_cut (((D k).test univ).twist 0) G (On.indep (Nice.on_test (h k).sound 0) (On.inter o b) ?_) i 0 ∅
  have : ⋃ k ∈ univ, C.sites k ⊆ C.all := Set.iUnion₂_subset fun k _ => Set.subset_union_left.trans (C.subset_all k)
  have d := d k; clear * - this d; grind

end CoinSiteAssignment
end SteinbergForms.Descent
