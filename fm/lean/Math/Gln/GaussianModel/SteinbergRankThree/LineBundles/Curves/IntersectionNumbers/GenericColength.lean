import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.IntersectionNumbers.GenericInjectivity

noncomputable section
namespace SteinbergRankThree.Bundles.Curves.Forms
open Filter Topology Multiset
universe u
variable {M : Weights} {R : Type u} [Ring R] [Length R] (c : AddSubmonoid M.Λ)

abbrev Cone : AddSubmonoid M.nef := c.comap M.nef.subtype

structure Sys where
  deg : Cone c
  space : Submodule ℚ M.S
  free : Free deg.1 space

variable {c} {P : NefGradedModule M R} (A : P.Sub) {ι : Type} {L : ι → Sys c} {I : Multiset ι} {Ls : Multiset (Sys c)} {xs : Multiset (Sect M)}

@[simps] def Sys.full (a : Cone c) : Sys c := ⟨a, _, free_sec _⟩

def Sect.In (x : Sect M) (L : Sys c) : Prop := ∃ s, L.free.sect s = x

def least (Ls : Multiset (Sys c)) (a : M.nef) : ℝ := ⨅ xs : {xs // Rel Sect.In xs Ls}, cut A xs a

variable (L) in
@[simps!] def pick (x : ∀ i, (L i).space) (i : ι) : Sect M := (L i).free.sect (x i)

theorem rel_pick (x) (I : Multiset ι) : Rel Sect.In (I.map (pick L x)) (I.map L) := rel_map.2 (rel_refl_of_refl_on fun _ _ => ⟨_, rfl⟩)

instance : Nonempty {xs // Rel Sect.In xs Ls} := ⟨_, by simpa using rel_pick (L := id) 0 Ls⟩

theorem total_eq (h : Rel Sect.In xs Ls) : total Sect.deg xs = total Sys.deg Ls := by
  induction h with
  | zero => rfl
  | cons h _ k => obtain ⟨s, rfl⟩ := h; simp [k]

theorem exists_pick (n : I.Nodup) (h : Rel Sect.In xs (I.map L)) : ∃ x, I.map (pick L x) = xs := by
  classical
  induction I using Multiset.induction generalizing xs with
  | empty => exact ⟨0, by simp_all⟩
  | cons i I k =>
    rw [map_cons, rel_cons_right] at h; rw [nodup_cons] at n
    obtain ⟨_, ys, ⟨s, rfl⟩, h, rfl⟩ := h
    obtain ⟨x, rfl⟩ := k n.2 h
    refine ⟨Function.update x i s, ?_⟩
    rw [map_cons]; congr 1
    exacts [by simp [pick], map_congr rfl fun j m => by simp [pick, ne_of_mem_of_not_mem m n.1]]

variable [∀ a, Short R (P.obj a)]

theorem least_nonneg (Ls : Multiset (Sys c)) (a) : 0 ≤ least A Ls a := Real.iInf_nonneg fun _ => colength_nonneg ..

theorem least_le (h : Rel Sect.In xs Ls) (a) : least A Ls a ≤ cut A xs a :=
  ciInf_le (f := fun xs : {xs // Rel Sect.In xs Ls} => cut A xs a) ⟨0, Set.forall_mem_range.2 fun _ => colength_nonneg ..⟩ ⟨_, h⟩

variable (L) in
theorem semi_cut (I : Multiset ι) (a) : Semi fun x => cut A (I.map (pick L x)) a := by
  simp only [fun x => cut_eq A (a := a) _ (congrArg _ (total_eq (rel_pick (L := L) x I)))]
  have (i : {i // i ∈ I}) : ∃ b : M.nef, b + (L i).deg = a + total Sys.deg (I.map L) := by
    obtain ⟨i, m⟩ := i
    obtain ⟨J, rfl⟩ := exists_cons_of_mem m
    exact ⟨a + total Sys.deg (J.map L), by simp; abel⟩
  generalize a + total Sys.deg (I.map L) = d at *
  choose b e using this
  have : Finite {i // i ∈ I} := I.finite_toSet
  convert ((semi_range (W := fun i => P.obj (b i)) (A.obj d)).comp (AddMonoidHom.mk' (fun (x : ∀ i, (L i).space) i => P.act (b i) d (x i))
    fun x y => funext fun i => LinearMap.ext (P.act_add ((pick L x i).mem_sub (e i)) ((pick L y i).mem_sub (e i))))).add_const
      (rlen (⊤ : Submodule R (P.obj d))) with x
  rw [colength, neg_add_eq_sub, ideal]; congr 3
  simp only [AddMonoidHom.mk'_apply]
  refine le_antisymm (iSup₂_le (forall_mem_map_iff.2 fun i m => ?_)) (iSup_le fun i => ?_)
  exacts [le_iSup_of_le ⟨i, m⟩ (mult_eq (e ⟨i, m⟩)).le, le_iSup₂_of_le (pick L x i) (mem_map_of_mem _ i.2) (mult_eq (x := pick L x i) (e i)).ge]

variable (L) in
theorem tendsto_cut (n : I.Nodup) (a) : Tendsto (fun x => cut A (I.map (pick L x)) a) (generic _) (𝓝 (least A (I.map L) a)) := by
  have s := semi_cut A L I a
  convert s.tendsto
  refine le_antisymm (le_ciInf fun x => least_le A (rel_pick ..) a) (le_ciInf fun ⟨xs, h⟩ => ?_)
  obtain ⟨x, rfl⟩ := exists_pick n h
  exact ciInf_le s.bdd x

variable (c) in
abbrev cutting (Ls : Multiset (Sys c)) (a : Cone c) : ℝ := least A Ls a

variable (L)

theorem tendsto_along {p : List ι} (n : (I + p).Nodup) (a : Cone c) :
    Tendsto (fun x => along Sect.deg (cut A) (I.map (pick L x)) a (p.map (pick L x))) (generic _) (𝓝 (along Sys.deg (cutting c A) (I.map L) a (p.map L))) := by
  induction p generalizing a with
  | nil => exact tendsto_const_nhds
  | cons i p k =>
    rw [← cons_coe, add_cons] at n
    have m : (i ::ₘ I).Nodup := nodup_of_le (by simp) n
    simpa [defect, cutting] using (((tendsto_cut A L m.of_cons a).add (tendsto_cut A L m a)).sub (tendsto_cut A L m.of_cons (a + (L i).deg))).add
      (k n.of_cons (a + (L i).deg))

theorem tendsto_cuts {p : List ι} (n : (I + p).Nodup) (a : Cone c) :
    Tendsto (fun x => cuts Sect.deg (cut A) (I.map (pick L x)) a (p.map (pick L x))) (generic _) (𝓝 (cuts Sys.deg (cutting c A) (I.map L) a (p.map L))) := by
  induction p generalizing a with
  | nil => exact tendsto_const_nhds
  | cons i p k =>
    rw [← cons_coe, add_cons] at n
    simpa using (tendsto_along A L (I := i ::ₘ I) (p := p) (by rwa [cons_add]) a).add (k n.of_cons (a + (L i).deg))

theorem exists_index {α : Type} (s : Multiset α) (p : List α) :
    ∃ (ι : Type) (L : ι → α) (I : Multiset ι) (q : List ι), (I + q).Nodup ∧ I.map L = s ∧ q.map L = p := by
  induction s using Quotient.ind with | _ s
  refine ⟨_, Prod.fst, s.zipIdx, p.zipIdx (0 + s.length), ?_, by simp, by simp⟩
  rw [coe_add, ← List.zipIdx_append, coe_nodup]
  exact .of_map Prod.snd (by rw [List.zipIdx_map_snd]; exact List.nodup_range' ..)

theorem least_add_le (L : Sys c) (Ls a) : least A Ls (a + L.deg) ≤ least A Ls a + least A (L ::ₘ Ls) a := by
  obtain ⟨ι, K, I, q, n, rfl, e⟩ := exists_index Ls [L]
  obtain ⟨i, rfl, rfl⟩ := List.map_eq_singleton_iff.1 e
  have m : (i ::ₘ I).Nodup := by simpa [add_comm I] using n
  rw [← map_cons]
  refine le_of_tendsto_of_tendsto' (tendsto_cut A K m.of_cons _) ((tendsto_cut A K m.of_cons a).add (tendsto_cut A K m a)) fun x => ?_
  simpa [defect] using defect_nonneg A (pick K x i) (I.map (pick K x)) a

end SteinbergRankThree.Bundles.Curves.Forms
