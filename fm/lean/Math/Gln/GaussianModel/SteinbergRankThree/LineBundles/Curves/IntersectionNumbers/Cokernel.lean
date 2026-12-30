import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.IntersectionNumbers.RegularSequence
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.IntersectionNumbers.HilbertDerivatives

noncomputable section
namespace SteinbergRankThree.Bundles.Curves.Forms
open Filter Topology Multiset
universe u
variable {M : Weights} {R : Type u} [Ring R] [Length R] {c : AddSubmonoid M.Λ} {P Q : NefGradedModule M R} {A B : P.Sub} {Ls : Multiset (Sys c)}

theorem short (p : P.Good) (a) : Short R (P.obj a) := ⟨p.finite a⟩

theorem least_five (p : P.Good) (k : c ∈ M.cones) (e : Ls.card = 5) (A : P.Sub) (a) : least A Ls a = 0 := by
  have := short p
  refine le_antisymm (le_trans (b := least (⊥ : P.Sub) Ls a) (le_ciInf fun xs => (least_le A xs.2 a).trans (cut_anti (bot_le (a := A)) ..)) ?_) (least_nonneg ..)
  induction Ls using Quotient.ind with | _ l
  rw [quot_mk_to_coe, least_bot p.regular, ← List.ofFn_getElem_eq_map, diffs_ofFn]
  exact (p.regular.difference_eq_zero p.finite (p.grows k) e.ge a _ fun _ => (Sys.deg _).2).le

theorem least_zero [∀ a, Short R (P.obj a)] (A : P.Sub) : least A (0 : Multiset (Sys c)) = P.hilbert - A.hilbert := by
  ext a
  have e : cut A 0 a = (P.hilbert - A.hilbert) a := by rw [cut_eq _ a (by simp), colength, ideal_zero]; rfl
  exact e ▸ (least_le A .zero a).antisymm (le_ciInf fun xs => by rw [rel_zero_right.1 xs.2])

theorem cut_range [∀ a, Short R (P.obj a)] [∀ a, Short R (Q.obj a)] (v : Q ⟶ P) (x : Sect M) (xs a) :
    cut (⊥ : P.Sub) xs (a + x.deg) - cut v.range xs (a + x.deg) ≤ cut (⊥ : P.Sub) xs a - cut v.range xs a + cut (⊥ : Q.Sub) (x ::ₘ xs) a := by
  have e : a + total Sect.deg xs + x.deg = a + x.deg + total Sect.deg xs := by abel
  rw [cut_eq _ (xs := x ::ₘ xs) (a + x.deg + total Sect.deg xs) (by simp [add_assoc])]; unfold cut
  generalize a + x.deg + total Sect.deg xs = b at *; generalize a + total Sect.deg xs = a at *
  have i (a) : ideal v.range xs a = LinearMap.range (v.app a) ⊔ ideal ⊥ xs a := by simp [ideal]
  have p := length_map_sup_sub_le _ (map_ideal (⊥ : P.Sub) (xs := xs) e) (LinearMap.range (v.app a))
  have m (x : Sect M) {a} (e : a + x.deg = b) : (LinearMap.range (Q.act a b x.val)).map (v.app b) = (LinearMap.range (v.app a)).map (P.act a b x.val) := by
    ext; simp [v.comm (x.mem_sub e)]
  have q := length_map_sup_sub_le (v.app b) (B := ideal ⊥ (x ::ₘ xs) b) (B' := (LinearMap.range (v.app a)).map (P.act a b x.val) ⊔ ideal ⊥ xs b) (by
    rw [ideal_cons, Submodule.map_sup, mult_eq e, m x e]; gcongr
    simp only [ideal, NefGradedModule.Sub.bot_obj, bot_sup_eq, mult, Submodule.map_iSup]; gcongr with y _ d e
    exact (m y e).trans_le LinearMap.map_le_range) ⊤
  rw [Submodule.map_top, top_sup_eq, sup_left_comm] at q
  grw [← realLength_mono le_sup_right] at q
  simp only [colength, i]; linarith

theorem least_range [∀ a, Short R (P.obj a)] [∀ a, Short R (Q.obj a)] (v : Q ⟶ P) (K : Sys c) (Ls : Multiset (Sys c)) (a : M.nef) :
    least (⊥ : P.Sub) Ls (a + K.deg.1) - least v.range Ls (a + K.deg.1) ≤ least (⊥ : P.Sub) Ls a - least v.range Ls a + least (⊥ : Q.Sub) (K ::ₘ Ls) a := by
  obtain ⟨ι, L, I, l, n, rfl, o⟩ := exists_index Ls [K]
  obtain ⟨i, rfl, rfl⟩ := List.map_eq_singleton_iff.1 o
  have m : (i ::ₘ I).Nodup := by simpa [add_comm I] using n
  have t (a) := (tendsto_cut (⊥ : P.Sub) L m.of_cons a).sub (tendsto_cut v.range L m.of_cons a)
  rw [← map_cons]
  refine le_of_tendsto_of_tendsto' (t _) ((t a).add (tendsto_cut (⊥ : Q.Sub) L m a)) fun x => ?_
  simpa only [map_cons, pick_deg] using cut_range v (pick L x i) (I.map (pick L x)) a

def IsImage (A : P.Sub) : Prop := P.Good ∧ ∃ (Q : NefGradedModule M R) (v : Q ⟶ P), Q.Good ∧ v.range = A

namespace IsImage
variable (h : IsImage A) (k : c ∈ M.cones)
include h k

theorem isCuts : IsCuts Sys.deg (cutting c A) := by
  obtain ⟨p, Q, v, q, rfl⟩ := h
  have := short p; have := short q
  refine ⟨fun _ _ _ => sub_nonneg.2 (least_add_le ..), fun {Ls} e a => le_antisymm ?_ ?_, fun e _ => least_five p k e .., fun Ls a l => ?_⟩
  · simpa [cutting, least_five p k (Ls := .full a ::ₘ Ls) (by simpa)] using least_add_le v.range (.full a) Ls 0
  · have z {P : NefGradedModule M R} (p : P.Good) := least_five p k (Ls := .full a ::ₘ Ls) (by simpa) ⊥ 0
    have b : least (⊥ : P.Sub) Ls (0 + a) = least (⊥ : P.Sub) Ls 0 := by
      have := z p
      rw [← Ls.coe_toList] at this ⊢; simp only [cons_coe, least_bot p.regular] at this ⊢; exact sub_eq_zero.1 this
    have := least_range v (.full a) Ls 0
    rw [z q, Sys.full_deg, b, zero_add] at this; simp only [cutting, ZeroMemClass.coe_zero]; linarith
  · obtain ⟨ι, L, I, l, n, rfl, rfl⟩ := exists_index Ls l
    exact le_of_tendsto_of_tendsto' (tendsto_along _ L n a) ((tendsto_cut _ L (nodup_add.1 n).1 a).add (tendsto_cuts _ L n a)) fun _ => along_cut_le ..

theorem approx : Approx (P.hilbert - A.hilbert) (leading Sys.deg (cutting c A) 0) :=
  have := short h.1
  ⟨leading_poly le_rfl, ((h.isCuts k).negligible (xs := 0) rfl).congr fun _ _ => by simp [cutting, least_zero]⟩

theorem leading_eq (x y z : Sys c) (q) : leading Sys.deg (cutting c A) {x, y, z} q =
    form c (weight q) (P.hilbert - A.hilbert) x.deg y.deg z.deg + top c (P.hilbert - A.hilbert) (x.deg + y.deg + z.deg) x.deg y.deg z.deg / 2 := by
  have e (x : Sys c) : (x.deg : M.Λ) = weight {x} := by simp [weight_eq]
  have a := h.approx k
  simp only [e, ← weight.map_add, a.eq.2, a.top_weight, AddMonoidHom.add_apply, a.third.eq, (a.fourth _).eq, ← diff_three, diff_leading]; rfl

theorem tendsto (x y z : Sys c) (a : Cone c) : Tendsto (fun q : Multiset (Sys c) => least A {x, y, z} (total Sys.deg q + a) -
    (form c (weight q + a) (P.hilbert - A.hilbert) x.deg y.deg z.deg + top c (P.hilbert - A.hilbert) (x.deg + y.deg + z.deg) x.deg y.deg z.deg / 2))
    atTop (𝓝 0) :=
  (((h.isCuts k).tendsto (xs := {x, y, z}) rfl).comp (tendsto_atTop_mono (fun q => le_self_add (b := {Sys.full a})) tendsto_id)).congr fun q => by
    rw [Function.comp, h.leading_eq k]; simp [weight_eq, cutting]

theorem form_le (h' : IsImage B) (l : A ≤ B) (a x y z : Cone c) :
    form c (a + (x + y + z)) (P.hilbert - B.hilbert) x y z ≤ form c (a + (x + y + z)) (P.hilbert - A.hilbert) x y z := by
  have := short h.1
  have u := (h.isCuts k).leading_le (h'.isCuts k) (xs := {.full x, .full y, .full z}) rfl
    (fun Ls => le_ciInf fun xs => (least_le B xs.2 _).trans (cut_anti l ..)) fun p => by
      obtain ⟨ι, L, I, p, n, e, rfl⟩ := exists_index {.full x, .full y, .full z} p
      have t (A : P.Sub) := (tendsto_along A L n 0).sub (tendsto_cut A L (nodup_add.1 n).1 0)
      exact e ▸ le_of_tendsto_of_tendsto' ((t A).sub (tendsto_cuts A L n 0)) (t B) fun _ => along_cut_sub_le l ..
  simp only [h.leading_eq k, h'.leading_eq k] at u
  have p := u {.full a}
  have q := u {.full (a + (x + y + z))}
  simp only [weight_eq, total_singleton, Sys.full_deg, AddSubmonoid.coe_add, form_add c a, AddMonoidHom.add_apply] at p q ⊢; linarith

theorem thin {μ n} {s : Fin n → M.S} (N : M.IsNet μ s) (m : μ ∈ c) : ∃ D : M.nef → ℝ, Thin (pull c D) ∧ ∀ (a) (X : Submodule R (P.obj a)),
    (∀ i, ∀ x ∈ X, P.act a (a + ⟨μ, M.net_nef N⟩) (s i) x ∈ A.obj _) → rlen (X ⊔ A.obj a) - rlen (A.obj a) ≤ D a := by
  have := short h.1
  let L : Sys c := ⟨⟨⟨μ, M.net_nef N⟩, m⟩, .span ℚ (.range s),
    .net N (fun i => Submodule.subset_span ⟨i, rfl⟩) (Submodule.span_le.2 (Set.range_subset_iff.2 (M.net_mem N)))⟩
  refine ⟨fun a => least A (0 : Multiset (Sys c)) a + least A {L} a - least A (0 : Multiset (Sys c)) (a + L.deg), (h.isCuts k).thin L, fun a X e => ?_⟩
  have v : L.space ≤ into P X (A.obj (a + L.deg)) := Submodule.span_le.2 (Set.range_subset_iff.2 fun i =>
    mul_one (s i) ▸ mul_mem_into (c := a + L.deg.1) (by simpa using M.net_mem N i) (by simp [M.one_mem]) (e i))
  rw [le_sub_iff_add_le, ← sub_le_iff_le_add']
  refine le_ciInf fun ⟨xs, r⟩ => ?_
  obtain ⟨_, _, ⟨x, rfl⟩, z, rfl⟩ := rel_cons_right.1 r
  obtain rfl := rel_zero_right.1 z
  have := length_map_sup_sub_le (P.act a (a + L.deg) x) (B := X ⊔ A.obj a) (B' := A.obj _)
    (Submodule.map_le_iff_le_comap.2 (sup_le (v x.2).1.2 fun _ => A.act_mem ((L.free.sect x).mem_sub rfl))) ⊤
  rw [Submodule.map_top, top_sup_eq] at this
  rw [cut_eq _ (a + L.deg.1) (by simp), colength, ideal_cons, ideal_zero, mult_eq (x := L.free.sect x) (a := a) (by rfl), least_zero]
  change _ + (rlen _ - rlen _) - (rlen _ - rlen _) ≤ _; rw [Free.sect_val]; linarith

end IsImage

theorem exists_images (h : A.IsFormula) (p : P.Good) : ∃ (N : NefGradedModule M R) (u : P ⟶ N) (X Y : N.Sub), IsImage X ∧ IsImage Y ∧ X ≤ Y ∧ A = X.comap u ∧
    P.hilbert - A.hilbert = N.hilbert - X.hilbert - (N.hilbert - Y.hilbert) := by
  obtain ⟨Q, N, u, v, q, n, e⟩ := h
  obtain rfl : A = v.range.comap u := NefGradedModule.Sub.ext (funext e)
  open CategoryTheory in
  refine ⟨N, u, v.range, .map u ⊤ ⊔ v.range, ⟨n, Q, v, q, rfl⟩, ⟨n, _, P.fst Q ≫ u + P.snd Q ≫ v, p.prod q, ?_⟩, le_sup_right, rfl, ?_⟩
  · ext; simp [Submodule.mem_sup]
  · rw [NefGradedModule.Sub.hilbert_comap p n]; ring

theorem isImage_bot (p : P.Good) : IsImage (⊥ : P.Sub) := ⟨p, P, 0, p, by ext; simp⟩

theorem hilbert_mem {V : Submodule ℝ (M.nef → ℝ)} (k : ∀ {N : NefGradedModule M R} {X : N.Sub}, IsImage X → N.hilbert - X.hilbert ∈ V) (h : A.IsFormula) (p : P.Good) :
    A.hilbert ∈ V := by
  obtain ⟨N, -, X, Y, x, y, -, -, e⟩ := exists_images h p
  simpa [← e] using sub_mem (k (isImage_bot p)) (sub_mem (k x) (k y))

end SteinbergRankThree.Bundles.Curves.Forms
