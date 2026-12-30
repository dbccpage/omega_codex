import Gln.GaussianModel.MaassForms.RichFields.Stack
import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section

namespace SteinbergRankThree.IsEnergyMinimisingPair
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Function

variable {Ω : Lin} [Tensor Ω] {ι α : Type} [Finite ι] [Fintype α] {k : SubField Ω} {X Y : Ω.Sub ι} {R : Set Site} {θ : Ω.Map Unit Unit}

variable (ι) in
def each (θ : Ω.Map Unit Unit) : Ω.Map ι ι := (Lin.Map.ofMat (.pull (·, ()))).comp ((θ.right ι).comp (.ofMat (.pull Prod.fst)))

omit [Tensor Ω] in
@[simp] theorem each_apply (y) : each ι θ y = fun i => θ (fun _ => y i) () := by simp [each]

theorem image_each (b : Injective θ) (i : Indep Y θ.graph) : Injective (each ι θ) ∧ (each ι θ).image Y = Y := by
  have j : Injective (each ι θ) := fun x y h => funext fun i =>
    congr_fun (@b (fun _ => x i) (fun _ => y i) (funext fun _ => by simpa using congr_fun h i)) ()
  refine ⟨j, eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 fun y m => ?_) ((each ι θ).rk_image_eq Y j).ge⟩
  obtain ⟨x, h, e⟩ := (tens_map i .fst).le (show (fun p => y p.1) ∈ _ by simpa)
  have ⟨h, g⟩ := mem_tens.1 h
  rw [Lin.Map.mem_preimage, each_apply]
  convert h (.inr ()) using 2 with i
  rw [← congr_fun (Lin.Map.mem_graph.1 (g i)) ()]
  exact congrArg (θ · ()) (funext fun _ => by simpa using (congr_fun e (i, ())).symm)

variable [Complete Ω] (r : k.Rich)
include r

theorem exists_label (c : R.Countable) :
    ∃ (u : Label Ω ℝ) (R' : Set Site), u.IsUniform ∧ u.In k.toClass ∧ R'.Countable ∧ Disjoint R R' ∧ u.In (On R') := r.packings.exists_isUniform c

theorem exists_auto_partition {Q Q' : Partition Ω α} (q : Q.In k.toClass) (q' : Q'.In k.toClass) (e : ∀ a, rk (Q a) = rk (Q' a)) (c : R.Countable)
    (o : Q.In (On Rᶜ)) (o' : Q'.In (On Rᶜ)) : ∃ θ : Ω.Map Unit Unit, k θ.graph ∧ On Rᶜ θ.graph ∧ Injective θ ∧ ∀ a, θ.image (Q a) = Q' a := by
  classical
  choose f m ker range using fun a => r.exists_map (E := Finset.sup {a}ᶜ Q) (Class.finsetSup _ fun b _ => q b) (q' a)
    (by simpa [Q.rk_sup, ← e] using Finset.sum_compl_add_sum {a} fun b => rk (Q b))
  have h (a) : (∑ b, f b).image (Q a) = Q' a := by
    have t : Q a ⊔ (f a).ker = ⊤ := by rw [ker, ← Finset.sup_insert, Finset.insert_compl_self]; exact Q.sup_eq
    have s {x} (m : x ∈ Q a) : (∑ b, f b) x = f a x := (Lin.Map.sum_apply ..).trans <| Fintype.sum_eq_single a fun b n => by
      simpa using (ker b).ge (Finset.le_sup (f := Q) (s := {b}ᶜ) (by simpa using n.symm) m)
    rw [← range, Lin.Map.range, ← t, Lin.Map.image_sup, Lin.Map.image_preimage, inf_bot_eq, sup_bot_eq]
    ext; simp only [Lin.Map.mem_image]; exact exists_congr fun x => and_congr_right fun m => by rw [s m]
  obtain ⟨g, x, n⟩ := exists_perm_off_family c (X := Sum.elim Q Q') (Sum.rec o o') fun _ : Unit => (∑ b, f b).graph
  replace h (a) : ((perm g).onMap (∑ b, f b)).image (Q a) = Q' a := by
    have h := congr(perm g $(h a))
    rwa [Hom.map_image, show perm g (Q a) = Q a from x (.inl a), show perm g (Q' a) = Q' a from x (.inr a)] at h
  have s := k.perm_mem g (Class.HasMap.sum (s := .univ) fun a _ => m a)
  rw [Hom.map_graph] at s n
  refine ⟨_, s, n (), ?_, h⟩
  rw [Lin.Map.injective_iff_surjective _ rfl, Lin.Map.surjective_iff]
  exact top_unique (Q'.sup_eq.ge.trans (Finset.sup_le fun a _ => (h a).ge.trans (Lin.Map.image_mono _ le_top)))

theorem exists_auto_fixing (x : k X) (y : k Y) (e : rk X = rk Y) :
    ∃ f : Ω.Map ι ι, k.HasMap f ∧ Bijective f ∧ f.image X = Y ∧ ∀ Z ≤ X ⊓ Y, f.image Z = Z := by
  obtain ⟨f, m, b, i, l, -⟩ := r.exists_auto x y e
  refine ⟨f, m, b, i, fun Z h => eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 fun z n => ?_) (f.rk_image_eq Z b.1).ge⟩
  have : f z = z := by simpa [sub_eq_zero] using l (h n)
  simpa [this]

theorem exists_auto_mix {Q Q' : Partition Ω α} {A : α → Ω.Sub ι} (q : Q.In k.toClass) (q' : Q'.In k.toClass) (e : ∀ a, rk (Q a) = rk (Q' a))
    (o : ∀ a, Q.Off (A a)) (o' : ∀ a, Q'.Off (A a)) (x : k X) (l : ∀ a, A a ≤ X) :
    ∃ f : Ω.Map ι ι, k f.graph ∧ Bijective f ∧ f.image X = X ∧ f.image (Q.mix A) = Q'.mix A := by
  obtain ⟨S, a, s⟩ := Indep.exists_common (X := A) (Y := Sum.elim Q Q') fun a => Sum.rec (o a) (o' a)
  obtain ⟨R, sub, c, a⟩ := On.exists_countable_family a
  replace s (b) := On.mono (s b) (Set.compl_subset_compl.2 sub)
  obtain ⟨θ, m, t, j, h⟩ := exists_auto_partition r q q' e c (s <| .inl ·) (s <| .inr ·)
  obtain ⟨U, d, u, t'⟩ := On.exists_countable t
  obtain ⟨g, V, f, -, -, n, y⟩ := exists_perm_fresh c u X
  have ⟨i, fix⟩ := image_each (Y := perm g X) j (On.indep y t' (Set.disjoint_union_left.2 ⟨Set.subset_compl_iff_disjoint_left.1 d, n.symm⟩))
  obtain ⟨φ, m₁, b₁, i₁, f₁⟩ := exists_auto_fixing r x (k.perm_mem g x) (by simp)
  obtain ⟨ψ, m₂, b₂, i₂, f₂⟩ := exists_auto_fixing r (k.perm_mem g x) x (by simp)
  have le (Q : Partition Ω α) : Q.mix A ≤ X ⊓ perm g X :=
    Q.mix_le_iff'.2 fun b => inf_le_of_left_le (le_inf (l b) (On.fixed (a b) f ▸ (perm g).mono (l b)))
  have mix : (each ι θ).image (Q.mix A) = Q'.mix A := by
    refine eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 <| Q.mix_le_iff'.2 fun b => ?_) (by simp [Lin.Map.rk_image_eq _ _ i, Q.rk_mix o, Q'.rk_mix o', e])
    grw [← Q'.inf_le_mix A b, Lin.Map.preimage_inf]
    refine inf_le_inf (Lin.Map.image_le_iff.1 (image_each j (On.indep_compl (a b) t)).2.le) fun y m => ?_
    simpa only [Lin.Map.mem_preimage, each_apply, mem_pow] using fun i => (h b).le (Lin.Map.mem_image.2 ⟨_, mem_pow.1 m i, rfl⟩)
  exact ⟨ψ.comp ((each ι θ).comp φ), m₂.comp (((Class.HasMap.ofMat _).comp ((Class.HasMap.right m).comp (.ofMat _))).comp m₁),
    b₂.comp (.comp (g := each ι θ) ⟨i, (Lin.Map.injective_iff_surjective _ rfl).1 i⟩ b₁), by simp [i₁, fix, i₂],
    by simp [f₁ _ (le Q), mix, f₂ _ (inf_comm X _ ▸ le Q')]⟩

theorem exists_auto_integral {T : Type*} [MeasurableSpace T] {u u' : Label Ω T} {A : T → Ω.Sub ι} {B B'} (h : u.HasIntegral A B)
    (h' : u'.HasIntegral A B') (e : u'.law = u.law) (c : u.In k.toClass) (c' : u'.In k.toClass) (x : k X) (l : ∀ t, A t ≤ X) {ε : ℝ} (p : 0 < ε) :
    ∃ f : Ω.Map ι ι, k f.graph ∧ Bijective f ∧ f.image X = X ∧ dist (f.image B) B' ≤ ε := by
  obtain ⟨n, g, m, s, i, d⟩ := h.exists_mix (half_pos p)
  obtain ⟨f, a, b, y, z⟩ := exists_auto_mix r (Q := u.partition g m) (Q' := u'.partition g m) c.partition c'.partition
    (fun a => (u.rk_eq (m a)).trans (e ▸ u'.rk_eq (m a)).symm) (fun a => Label.off_partition (h.off (s a)))
    (fun a => Label.off_partition (h'.off (s a))) x fun _ => l _
  refine ⟨f, a, b, y, ?_⟩
  grw [dist_triangle_right _ _ (f.image ((u.partition g m).mix fun a => A (s a))), f.dist_image_le, d, z,
    h'.dist_eq (Label.hasIntegral_mix g m fun a => h'.off (s a)), e, i, add_halves]

end SteinbergRankThree.IsEnergyMinimisingPair
